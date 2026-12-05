module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v1),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Relation
public import Papers.arxiv_2403_07004.AffineConvergence
public import Papers.arxiv_2403_07004.Defs
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Constructions

/-!
# Max-Marginal Averaging via Reduction to Coordinate Descent

Formalization of Section 3.2 ("Max-marginal Averaging") of Voracek and Werner
(`arXiv:2403.07004v1`): Lagrangian decomposition bounds, max-marginals $F_i(\theta)$ and
their shift property, reparameterization of subproblem weights via pairwise messages
$\delta_{st,i}$, pairwise max-marginal averaging (Algorithm 3), reduction to Algorithm 1 on a
$\{-1, 0, 1\}$ matrix, lower boundedness of subproblem energies (Lemma `lem:mma_bound`), and
$\mathcal{O}(1/\varepsilon)$ termination and iterate convergence to a fixed point.

## Main declarations

- `Papers.arxiv_2403_07004.decompObj`, `IsValidDecomp`, `decompObj_ub`:
  Lagrangian decomposition objective $F(\theta)$ and upper bounds (Equations `\ref{eq:Fdecomp}`,
  `\ref{eq:theta-cons}`, `\ref{eq:UBdecomp}`).
- `Papers.arxiv_2403_07004.maxMarginal`, `maxMarginal_add_single`:
  max-marginals $F_i(\theta)$ and linear shift identity (Equations `\ref{eq:Fi}`,
  `\ref{eq:Fi+delta}`).
- `Papers.arxiv_2403_07004.activeSubproblems`, `ValidEdgeSets`, `MMAMessageIndex`,
  `mmaReparam`, `mmaReparam_isValidDecomp`:
  message space and valid subproblem reparameterization (Equation `\ref{eq:maxmarg-reparam}`).
- `Papers.arxiv_2403_07004.IsMMAFixedPoint`, `isMMAFixedPoint_all_pairs_of_connected`,
  `mmaDelta`, `mmaStep`, `mmaSweep`, `mmaEta`, `mmaIter`:
  fixed-point characterization and Algorithm 3 (`\ref{alg:maxmarg-ave}`).
- `Papers.arxiv_2403_07004.mmaMatrix`, `mmaOffset`, `mmaMatrix_signConsistent`,
  `mmaMatrix_unit_slopes`, `maxAffineObj_mmaMatrix_eq`, `mmaIter_eq_coordDescentIter`:
  reduction of Algorithm 3 to Algorithm 1 (`\ref{alg:maxaff}`).
- `Papers.arxiv_2403_07004.mma_inner_bddBelow`, `mma_energy_bddBelow`,
  `mma_terminates_O_inv_eps`, `mma_isBigO`, `mma_weights_converge_to_fixedPoint`:
  Lemma `\ref{lem:mma_bound}` and convergence of Algorithm 3.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v1`, Section 3.2):
  Equations `\ref{eq:Fdecomp}`, `\ref{eq:theta-cons}`, `\ref{eq:UBdecomp}`, `\ref{eq:Fi}`,
  `\ref{eq:Fi+delta}`, `\ref{eq:maxmarg-ave}`, `\ref{eq:maxmarg-reparam}`,
  Algorithm `\ref{alg:maxmarg-ave}`, Lemma `\ref{lem:mma_bound}`, and the main convergence theorem
  of Section 3.2.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_07004

open scoped Matrix
open Filter Topology

public section

/-! ### Lagrangian Decomposition Objectives and Upper Bounds -/

/-- Decomposition objective `F(θ) = max_{μ ∈ M} ∑ i, θ i * μ i` (Equation `\ref{eq:Fdecomp}`). -/
def decompObj {I : Type*} [Fintype I] (M : Finset (I → ℝ)) (hM : M.Nonempty)
    (θ : I → ℝ) : ℝ :=
  M.sup' hM fun μ ↦ ∑ i : I, θ i * μ i

lemma decompObj_def {I : Type*} [Fintype I] (M : Finset (I → ℝ)) (hM : M.Nonempty)
    (θ : I → ℝ) :
    decompObj M hM θ = M.sup' hM fun μ ↦ ∑ i : I, θ i * μ i := by rfl

lemma dot_le_decompObj {I : Type*} [Fintype I] {M : Finset (I → ℝ)} (hM : M.Nonempty)
    (θ : I → ℝ) {μ : I → ℝ} (hμ : μ ∈ M) :
    ∑ i : I, θ i * μ i ≤ decompObj M hM θ :=
  Finset.le_sup' (fun μ ↦ ∑ i : I, θ i * μ i) hμ

lemma decompObj_le_iff {I : Type*} [Fintype I] {M : Finset (I → ℝ)} (hM : M.Nonempty)
    (θ : I → ℝ) {r : ℝ} :
    decompObj M hM θ ≤ r ↔ ∀ μ ∈ M, ∑ i : I, θ i * μ i ≤ r := by
  simp [decompObj]

/-- Validity of subproblem weights `(θSub s)_{s ∈ S}` decomposing `θ` with supports contained in
`subFeatures s` (Equation `\ref{eq:theta-cons}`). -/
def IsValidDecomp {I S : Type*} [Fintype S] (θ : I → ℝ)
    (subFeatures : S → Finset I) (θSub : S → I → ℝ) : Prop :=
  (∀ i : I, ∑ s : S, θSub s i = θ i) ∧
    (∀ (s : S) (i : I), i ∉ subFeatures s → θSub s i = 0)

lemma isValidDecomp_def {I S : Type*} [Fintype S] (θ : I → ℝ)
    (subFeatures : S → Finset I) (θSub : S → I → ℝ) :
    IsValidDecomp θ subFeatures θSub ↔
      (∀ i : I, ∑ s : S, θSub s i = θ i) ∧
        (∀ (s : S) (i : I), i ∉ subFeatures s → θSub s i = 0) :=
  Iff.rfl

lemma IsValidDecomp.sum_dot_eq {I S : Type*} [Fintype I] [Fintype S] {θ : I → ℝ}
    {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub) (μ : I → ℝ) :
    ∑ s : S, ∑ i : I, θSub s i * μ i = ∑ i : I, θ i * μ i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, hvalid.1 i]

/-- First Lagrangian decomposition upper bound: `F(θ) ≤ ∑ s, F(θ_s)`
(Equation `\ref{eq:UBdecomp}`). -/
theorem decompObj_le_sum_sub {I S : Type*} [Fintype I] [Fintype S]
    {M : Finset (I → ℝ)} (hM : M.Nonempty) {θ : I → ℝ}
    {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub) :
    decompObj M hM θ ≤ ∑ s : S, decompObj M hM (θSub s) := by
  rw [decompObj_le_iff]
  intro μ hμ
  rw [← hvalid.sum_dot_eq μ]
  exact Finset.sum_le_sum fun s _ ↦ dot_le_decompObj hM (θSub s) hμ

/-- Second Lagrangian decomposition upper bound: `∑ s, F(θ_s) ≤ |S| * max_s F(θ_s)`
(Equation `\ref{eq:UBdecomp}`). -/
theorem sum_sub_le_card_mul_sup' {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (M : Finset (I → ℝ)) (hM : M.Nonempty) (θSub : S → I → ℝ) :
    ∑ s : S, decompObj M hM (θSub s) ≤
      (Fintype.card S : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun s ↦ decompObj M hM (θSub s)) := by
  calc
    ∑ s : S, decompObj M hM (θSub s) ≤
        ∑ _s ∈ (Finset.univ : Finset S),
          Finset.univ.sup' Finset.univ_nonempty (fun s ↦ decompObj M hM (θSub s)) :=
      Finset.sum_le_sum fun s hs ↦
        Finset.le_sup' (fun s ↦ decompObj M hM (θSub s)) hs
    _ = (Fintype.card S : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun s ↦ decompObj M hM (θSub s)) := by
      simp

/-- Combined Lagrangian decomposition upper bounds (Equation `\ref{eq:UBdecomp}`). -/
theorem decompObj_ub {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    {M : Finset (I → ℝ)} (hM : M.Nonempty) {θ : I → ℝ}
    {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub) :
    decompObj M hM θ ≤ ∑ s : S, decompObj M hM (θSub s) ∧
      ∑ s : S, decompObj M hM (θSub s) ≤
        (Fintype.card S : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun s ↦ decompObj M hM (θSub s)) :=
  ⟨decompObj_le_sum_sub hM hvalid, sum_sub_le_card_mul_sup' M hM θSub⟩

/-! ### Max-Marginals and Reparameterization -/

/-- Feasible vectors `μ ∈ M` with active feature `μ i = 1`. -/
noncomputable def activeFeasibleSlice {I : Type*} (M : Finset (I → ℝ)) (i : I) :
    Finset (I → ℝ) := by
  classical
  exact M.filter fun μ ↦ μ i = 1

@[simp]
lemma mem_activeFeasibleSlice {I : Type*} (M : Finset (I → ℝ)) (i : I) (μ : I → ℝ) :
    μ ∈ activeFeasibleSlice M i ↔ μ ∈ M ∧ μ i = 1 := by
  classical
  simp [activeFeasibleSlice]

lemma activeFeasibleSlice_nonempty {I : Type*} (M : Finset (I → ℝ))
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1) (i : I) :
    (activeFeasibleSlice M i).Nonempty := by
  obtain ⟨μ, hμM, hμi⟩ := hM_active i
  exact ⟨μ, (mem_activeFeasibleSlice M i μ).mpr ⟨hμM, hμi⟩⟩

/-- Max-marginal `F_i(θ) = max_{μ ∈ M : μ i = 1} ∑ k, θ k * μ k` (Equation `\ref{eq:Fi}`). -/
noncomputable def maxMarginal {I : Type*} [Fintype I] (M : Finset (I → ℝ))
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1) (i : I) (θ : I → ℝ) : ℝ :=
  (activeFeasibleSlice M i).sup' (activeFeasibleSlice_nonempty M hM_active i)
    fun μ ↦ ∑ k : I, θ k * μ k

lemma maxMarginal_def {I : Type*} [Fintype I] (M : Finset (I → ℝ))
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1) (i : I) (θ : I → ℝ) :
    maxMarginal M hM_active i θ =
      (activeFeasibleSlice M i).sup' (activeFeasibleSlice_nonempty M hM_active i)
        fun μ ↦ ∑ k : I, θ k * μ k := by rfl

lemma dot_le_maxMarginal {I : Type*} [Fintype I] (M : Finset (I → ℝ))
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1) (i : I) (θ : I → ℝ)
    {μ : I → ℝ} (hμM : μ ∈ M) (hμi : μ i = 1) :
    ∑ k : I, θ k * μ k ≤ maxMarginal M hM_active i θ :=
  Finset.le_sup' (fun μ ↦ ∑ k : I, θ k * μ k)
    ((mem_activeFeasibleSlice M i μ).mpr ⟨hμM, hμi⟩)

lemma maxMarginal_le_iff {I : Type*} [Fintype I] (M : Finset (I → ℝ))
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1) (i : I) (θ : I → ℝ) {r : ℝ} :
    maxMarginal M hM_active i θ ≤ r ↔ ∀ μ ∈ M, μ i = 1 → ∑ k : I, θ k * μ k ≤ r := by
  simp [maxMarginal]

lemma exists_argmax_maxMarginal {I : Type*} [Fintype I] (M : Finset (I → ℝ))
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1) (i : I) (θ : I → ℝ) :
    ∃ μ ∈ M, μ i = 1 ∧ maxMarginal M hM_active i θ = ∑ k : I, θ k * μ k := by
  obtain ⟨μ, hmem, hmax⟩ := Finset.exists_mem_eq_sup'
    (activeFeasibleSlice_nonempty M hM_active i) (fun μ ↦ ∑ k : I, θ k * μ k)
  obtain ⟨hμM, hμi⟩ := (mem_activeFeasibleSlice M i μ).mp hmem
  exact ⟨μ, hμM, hμi, hmax⟩

private lemma finset_sup'_add_const_mma {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) (c : ℝ) :
    S.sup' hS (fun a ↦ f a + c) = S.sup' hS f + c := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro a ha
    exact add_le_add_left (Finset.le_sup' f ha) c
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hS f
    rw [hmax]
    exact Finset.le_sup' (fun a ↦ f a + c) ha

/-- Linear shift property of max-marginals: `F_i(θ + d e_i) = F_i(θ) + d`
(Equation `\ref{eq:Fi+delta}`). -/
theorem maxMarginal_add_single {I : Type*} [Fintype I] [DecidableEq I]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (i : I) (θ : I → ℝ) (d : ℝ) :
    maxMarginal M hM_active i (θ + (Pi.single i d : I → ℝ)) =
      maxMarginal M hM_active i θ + d := by
  have hcongr : ∀ μ ∈ activeFeasibleSlice M i,
      (∑ k : I, (θ + (Pi.single i d : I → ℝ)) k * μ k) = (∑ k : I, θ k * μ k) + d := by
    intro μ hμ
    have hμi : μ i = 1 := ((mem_activeFeasibleSlice M i μ).mp hμ).2
    have hsum_single : ∑ k : I, (Pi.single i d : I → ℝ) k * μ k = d := by
      rw [Finset.sum_eq_single i]
      · simp [hμi]
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc
      ∑ k : I, (θ + (Pi.single i d : I → ℝ)) k * μ k =
          ∑ k : I, (θ k * μ k + (Pi.single i d : I → ℝ) k * μ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Pi.add_apply, add_mul]
      _ = (∑ k : I, θ k * μ k) + ∑ k : I, (Pi.single i d : I → ℝ) k * μ k :=
        Finset.sum_add_distrib
      _ = (∑ k : I, θ k * μ k) + d := by rw [hsum_single]
  rw [maxMarginal_def, maxMarginal_def]
  have hsup :
      (activeFeasibleSlice M i).sup' (activeFeasibleSlice_nonempty M hM_active i)
        (fun μ ↦ ∑ k : I, (θ + (Pi.single i d : I → ℝ)) k * μ k) =
      (activeFeasibleSlice M i).sup' (activeFeasibleSlice_nonempty M hM_active i)
        (fun μ ↦ (∑ k : I, θ k * μ k) + d) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro μ hμ
      rw [hcongr μ hμ]
      exact Finset.le_sup' (fun μ ↦ (∑ k : I, θ k * μ k) + d) hμ
    · rw [Finset.sup'_le_iff]
      intro μ hμ
      rw [← hcongr μ hμ]
      exact Finset.le_sup' (fun μ ↦ ∑ k : I, (θ + (Pi.single i d : I → ℝ)) k * μ k) hμ
  rw [hsup, finset_sup'_add_const_mma]

/-- Active subproblems `S_i = {s ∈ S | i ∈ I_s}` containing feature `i`. -/
def activeSubproblems {I S : Type*} [Fintype S] [DecidableEq I]
    (subFeatures : S → Finset I) (i : I) : Finset S :=
  Finset.univ.filter fun s ↦ i ∈ subFeatures s

@[simp]
lemma mem_activeSubproblems {I S : Type*} [Fintype S] [DecidableEq I]
    (subFeatures : S → Finset I) (i : I) (s : S) :
    s ∈ activeSubproblems subFeatures i ↔ i ∈ subFeatures s := by
  simp [activeSubproblems]

/-- Validity of pairwise edge sets `E_i ⊆ S_i × S_i` without self-loops. -/
def ValidEdgeSets {I S : Type*} [Fintype S] [DecidableEq I]
    (subFeatures : S → Finset I) (pairEdges : I → Finset (S × S)) : Prop :=
  ∀ (i : I) (e : S × S), e ∈ pairEdges i →
    e.1 ∈ activeSubproblems subFeatures i ∧
      e.2 ∈ activeSubproblems subFeatures i ∧
      e.1 ≠ e.2

/-- Dependent index type `Σ i : I, {e : S × S // e ∈ pairEdges i}` of pairwise messages
`δ_{st,i}`. -/
abbrev MMAMessageIndex {I S : Type*} (pairEdges : I → Finset (S × S)) :=
  Σ i : I, {e : S × S // e ∈ pairEdges i}

/-- Reparameterized subproblem weights `θ^δ_{s,i}` (Equation `\ref{eq:maxmarg-reparam}`). -/
def mmaReparam {I S : Type*} [DecidableEq S]
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) (s : S) (i : I) : ℝ :=
  θSub s i +
    (∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s), δ ⟨i, e⟩) -
    (∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s), δ ⟨i, e⟩)

@[simp]
lemma mmaReparam_apply {I S : Type*} [DecidableEq S]
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) (s : S) (i : I) :
    mmaReparam θSub pairEdges δ s i =
      θSub s i +
        (∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s), δ ⟨i, e⟩) -
        (∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s), δ ⟨i, e⟩) := by rfl

/-- Reparameterization preserves the decomposition constraints `\ref{eq:theta-cons}` for any
message vector `δ`. -/
theorem mmaReparam_isValidDecomp {I S : Type*} [Fintype S] [DecidableEq I] [DecidableEq S]
    {θ : I → ℝ} {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    {pairEdges : I → Finset (S × S)}
    (hvalid : IsValidDecomp θ subFeatures θSub)
    (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) :
    IsValidDecomp θ subFeatures (mmaReparam θSub pairEdges δ) := by
  rw [isValidDecomp_def]
  refine ⟨?_, ?_⟩
  · intro i
    have hsum1 :
        ∑ s : S, ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s), δ ⟨i, e⟩ =
          ∑ e ∈ (pairEdges i).attach, δ ⟨i, e⟩ :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hsum2 :
        ∑ s : S, ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s), δ ⟨i, e⟩ =
          ∑ e ∈ (pairEdges i).attach, δ ⟨i, e⟩ :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    calc
      ∑ s : S, mmaReparam θSub pairEdges δ s i =
          (∑ s : S, θSub s i) +
            (∑ s : S, ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s), δ ⟨i, e⟩) -
            (∑ s : S, ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s), δ ⟨i, e⟩) := by
        simp only [mmaReparam_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = θ i + (∑ e ∈ (pairEdges i).attach, δ ⟨i, e⟩) -
            (∑ e ∈ (pairEdges i).attach, δ ⟨i, e⟩) := by
        rw [hvalid.1 i, hsum1, hsum2]
      _ = θ i := by ring
  · intro s i hi
    rw [mmaReparam_apply]
    have h1 : (pairEdges i).attach.filter (fun e ↦ e.1.1 = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ heq
      have hs : e.1.1 ∈ activeSubproblems subFeatures i := (hE i e.1 e.2).1
      rw [heq, mem_activeSubproblems] at hs
      exact hi hs
    have h2 : (pairEdges i).attach.filter (fun e ↦ e.1.2 = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ heq
      have hs : e.1.2 ∈ activeSubproblems subFeatures i := (hE i e.1 e.2).2.1
      rw [heq, mem_activeSubproblems] at hs
      exact hi hs
    rw [hvalid.2 s i hi, h1, h2]
    simp

private lemma sum_filter_attach_update {I S : Type*} [DecidableEq I] [DecidableEq S]
    (pairEdges : I → Finset (S × S)) (proj : S × S → S)
    (δ : MMAMessageIndex pairEdges → ℝ) (i : I)
    (e₀ : {e : S × S // e ∈ pairEdges i}) (d : ℝ) (s : S) :
    ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ proj e.1 = s),
        Function.update δ ⟨i, e₀⟩ (δ ⟨i, e₀⟩ + d) ⟨i, e⟩ =
      (∑ e ∈ (pairEdges i).attach.filter (fun e ↦ proj e.1 = s), δ ⟨i, e⟩) +
        if s = proj e₀.1 then d else 0 := by
  by_cases hs : s = proj e₀.1
  · have hfilt : e₀ ∈ (pairEdges i).attach.filter (fun e ↦ proj e.1 = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hs.symm⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      ← Finset.add_sum_erase _ _ hfilt, ← Finset.add_sum_erase _ _ hfilt,
      Function.update_self]
    have hrest :
        ∑ e ∈ ((pairEdges i).attach.filter (fun e ↦ proj e.1 = s)).erase e₀,
          Function.update δ ⟨i, e₀⟩ (δ ⟨i, e₀⟩ + d) ⟨i, e⟩ =
        ∑ e ∈ ((pairEdges i).attach.filter (fun e ↦ proj e.1 = s)).erase e₀,
          δ ⟨i, e⟩ := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hm_ne : (⟨i, e⟩ : MMAMessageIndex pairEdges) ≠ ⟨i, e₀⟩ := fun h ↦
        Finset.ne_of_mem_erase he (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [Function.update_of_ne hm_ne]
    rw [hrest]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), add_zero]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hep : proj e.1 = s := (Finset.mem_filter.mp he).2
    have hm_ne : (⟨i, e⟩ : MMAMessageIndex pairEdges) ≠ ⟨i, e₀⟩ := by
      intro h
      have heq : e = e₀ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [heq] at hep
      exact hs hep.symm
    rw [Function.update_of_ne hm_ne]

private lemma mmaReparam_update_add {I S : Type*} [Fintype S] [DecidableEq I] [DecidableEq S]
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) (m : MMAMessageIndex pairEdges)
    (d : ℝ) (s : S) :
    mmaReparam θSub pairEdges (Function.update δ m (δ m + d)) s =
      mmaReparam θSub pairEdges δ s +
        if s = m.2.1.1 then (Pi.single m.1 d : I → ℝ)
        else if s = m.2.1.2 then (Pi.single m.1 (-d) : I → ℝ)
        else 0 := by
  ext i
  simp only [Pi.add_apply]
  by_cases hi : i = m.1
  · subst hi
    have hne : m.2.1.1 ≠ m.2.1.2 := (hE m.1 m.2.1 m.2.2).2.2
    have hm_eq : (⟨m.1, m.2⟩ : MMAMessageIndex pairEdges) = m := rfl
    have hsum1 := sum_filter_attach_update pairEdges Prod.fst δ m.1 m.2 d s
    have hsum2 := sum_filter_attach_update pairEdges Prod.snd δ m.1 m.2 d s
    rw [hm_eq] at hsum1 hsum2
    simp only [mmaReparam_apply, hsum1, hsum2]
    split_ifs with hs1 hs2
    · exact absurd (hs1.symm.trans hs2) hne
    · simp only [Pi.single_eq_same]; ring
    · simp only [Pi.single_eq_same]; ring
    · simp only [Pi.zero_apply]; ring
  · have hne_msg : ∀ e : {e : S × S // e ∈ pairEdges i},
        (⟨i, e⟩ : MMAMessageIndex pairEdges) ≠ m := fun _ h ↦ hi (congrArg Sigma.fst h)
    have hsum1 :
        ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s),
          Function.update δ m (δ m + d) ⟨i, e⟩ =
        ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s), δ ⟨i, e⟩ :=
      Finset.sum_congr rfl fun e _ ↦ Function.update_of_ne (hne_msg e) (δ m + d) δ
    have hsum2 :
        ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s),
          Function.update δ m (δ m + d) ⟨i, e⟩ =
        ∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s), δ ⟨i, e⟩ :=
      Finset.sum_congr rfl fun e _ ↦ Function.update_of_ne (hne_msg e) (δ m + d) δ
    simp only [mmaReparam_apply, hsum1, hsum2]
    split_ifs <;> simp [Pi.single_eq_of_ne hi]

/-! ### Algorithm 3: Max-Marginal Averaging and Fixed Points -/

/-- Fixed-point condition for pairwise max-marginal averaging: `F_i(θ^δ_s) = F_i(θ^δ_t)` along
every edge `(s, t) ∈ E_i`. -/
def IsMMAFixedPoint {I S : Type*} [Fintype I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) : Prop :=
  ∀ (i : I) (e : S × S), e ∈ pairEdges i →
    maxMarginal M hM_active i (mmaReparam θSub pairEdges δ e.1) =
      maxMarginal M hM_active i (mmaReparam θSub pairEdges δ e.2)

lemma isMMAFixedPoint_def {I S : Type*} [Fintype I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    IsMMAFixedPoint M hM_active θSub pairEdges δ ↔
      ∀ (i : I) (e : S × S), e ∈ pairEdges i →
        maxMarginal M hM_active i (mmaReparam θSub pairEdges δ e.1) =
          maxMarginal M hM_active i (mmaReparam θSub pairEdges δ e.2) :=
  Iff.rfl

/-- Weak connectivity of `(verts, edges)`: any two vertices in `verts` are connected by an
undirected path of edges in `edges`. -/
def IsWeaklyConnectedEdgeSet {S : Type*} (verts : Finset S) (edges : Finset (S × S)) : Prop :=
  ∀ s ∈ verts, ∀ t ∈ verts,
    Relation.EqvGen (fun u v : S ↦ (u, v) ∈ edges ∨ (v, u) ∈ edges) s t

private lemma mmaFixedPoint_of_eqvGen {I S : Type*} [Fintype I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    {δ : MMAMessageIndex pairEdges → ℝ}
    (hfp : IsMMAFixedPoint M hM_active θSub pairEdges δ) (i : I) {s t : S}
    (hrel : Relation.EqvGen (fun u v : S ↦ (u, v) ∈ pairEdges i ∨ (v, u) ∈ pairEdges i) s t) :
    maxMarginal M hM_active i (mmaReparam θSub pairEdges δ s) =
      maxMarginal M hM_active i (mmaReparam θSub pairEdges δ t) := by
  induction hrel with
  | rel u v huv =>
    rcases huv with huv | hvu
    · exact hfp i (u, v) huv
    · exact (hfp i (v, u) hvu).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- When `(S_i, E_i)` is weakly connected, any fixed point `δ` of Algorithm 3 equalizes
max-marginals `F_i(θ^δ_s) = F_i(θ^δ_t)` across all pairs `s, t ∈ S_i`. -/
theorem isMMAFixedPoint_all_pairs_of_connected {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (subFeatures : S → Finset I) (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    {δ : MMAMessageIndex pairEdges → ℝ}
    (hfp : IsMMAFixedPoint M hM_active θSub pairEdges δ)
    (i : I) (hconn : IsWeaklyConnectedEdgeSet (activeSubproblems subFeatures i) (pairEdges i))
    {s t : S} (hs : s ∈ activeSubproblems subFeatures i)
    (ht : t ∈ activeSubproblems subFeatures i) :
    maxMarginal M hM_active i (mmaReparam θSub pairEdges δ s) =
      maxMarginal M hM_active i (mmaReparam θSub pairEdges δ t) :=
  mmaFixedPoint_of_eqvGen M hM_active θSub pairEdges hfp i (hconn s hs t ht)

/-- Pairwise max-marginal averaging step size `d = (1 / 2) * (F_i(θ^δ_t) - F_i(θ^δ_s))`
(Equation `\ref{eq:maxmarg-ave}`). -/
noncomputable def mmaDelta {I S : Type*} [Fintype I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) (m : MMAMessageIndex pairEdges) : ℝ :=
  (1 / 2 : ℝ) *
    (maxMarginal M hM_active m.1 (mmaReparam θSub pairEdges δ m.2.1.2) -
      maxMarginal M hM_active m.1 (mmaReparam θSub pairEdges δ m.2.1.1))

lemma mmaDelta_def {I S : Type*} [Fintype I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) (m : MMAMessageIndex pairEdges) :
    mmaDelta M hM_active θSub pairEdges δ m =
      (1 / 2 : ℝ) *
        (maxMarginal M hM_active m.1 (mmaReparam θSub pairEdges δ m.2.1.2) -
          maxMarginal M hM_active m.1 (mmaReparam θSub pairEdges δ m.2.1.1)) := by rfl

/-- Single inner update `δ_{st,i} ↦ δ_{st,i} + d` of Algorithm 3 (`\ref{alg:maxmarg-ave}`). -/
noncomputable def mmaStep {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (m : MMAMessageIndex pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) : MMAMessageIndex pairEdges → ℝ :=
  Function.update δ m (δ m + mmaDelta M hM_active θSub pairEdges δ m)

lemma mmaStep_def {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (m : MMAMessageIndex pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaStep M hM_active θSub pairEdges m δ =
      Function.update δ m (δ m + mmaDelta M hM_active θSub pairEdges δ m) := by rfl

/-- Canonical enumeration of pairwise message indices `MMAMessageIndex pairEdges`. -/
noncomputable def mmaColEquiv {I S : Type*} [Fintype I]
    (pairEdges : I → Finset (S × S)) :
    MMAMessageIndex pairEdges ≃ Fin (Fintype.card (MMAMessageIndex pairEdges)) :=
  Fintype.equivFin (MMAMessageIndex pairEdges)

/-- Partial cyclic sweep over the first `k` message indices in Algorithm 3. -/
noncomputable def mmaSweepPrefix {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S)) :
    (k : ℕ) → k ≤ Fintype.card (MMAMessageIndex pairEdges) →
      (MMAMessageIndex pairEdges → ℝ) → (MMAMessageIndex pairEdges → ℝ)
  | 0, _, δ => δ
  | k + 1, hk, δ =>
    mmaStep M hM_active θSub pairEdges ((mmaColEquiv pairEdges).symm ⟨k, hk⟩)
      (mmaSweepPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ)

@[simp]
lemma mmaSweepPrefix_zero {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (h0 : 0 ≤ Fintype.card (MMAMessageIndex pairEdges))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaSweepPrefix M hM_active θSub pairEdges 0 h0 δ = δ := by rfl

@[simp]
lemma mmaSweepPrefix_succ {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (k : ℕ) (hk : k + 1 ≤ Fintype.card (MMAMessageIndex pairEdges))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaSweepPrefix M hM_active θSub pairEdges (k + 1) hk δ =
      mmaStep M hM_active θSub pairEdges ((mmaColEquiv pairEdges).symm ⟨k, hk⟩)
        (mmaSweepPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ) := by rfl

/-- One full outer cyclic sweep of Algorithm 3 over all `(i, (s, t))` with `(s, t) ∈ E_i`. -/
noncomputable def mmaSweep {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) : MMAMessageIndex pairEdges → ℝ :=
  mmaSweepPrefix M hM_active θSub pairEdges (Fintype.card (MMAMessageIndex pairEdges)) le_rfl δ

lemma mmaSweep_def {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaSweep M hM_active θSub pairEdges δ =
      mmaSweepPrefix M hM_active θSub pairEdges
        (Fintype.card (MMAMessageIndex pairEdges)) le_rfl δ := by rfl

/-- Maximum step magnitude `|d|` accumulated during the first `k` inner updates of a sweep. -/
noncomputable def mmaEtaPrefix {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S)) :
    (k : ℕ) → k ≤ Fintype.card (MMAMessageIndex pairEdges) →
      (MMAMessageIndex pairEdges → ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, hk, δ =>
    let δPrev := mmaSweepPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ
    max |mmaDelta M hM_active θSub pairEdges δPrev ((mmaColEquiv pairEdges).symm ⟨k, hk⟩)|
      (mmaEtaPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ)

@[simp]
lemma mmaEtaPrefix_zero {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (h0 : 0 ≤ Fintype.card (MMAMessageIndex pairEdges))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaEtaPrefix M hM_active θSub pairEdges 0 h0 δ = 0 := by rfl

@[simp]
lemma mmaEtaPrefix_succ {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (k : ℕ) (hk : k + 1 ≤ Fintype.card (MMAMessageIndex pairEdges))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaEtaPrefix M hM_active θSub pairEdges (k + 1) hk δ =
      max |mmaDelta M hM_active θSub pairEdges
            (mmaSweepPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ)
            ((mmaColEquiv pairEdges).symm ⟨k, hk⟩)|
        (mmaEtaPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ) := by rfl

/-- Outer sweep residual `η = max |d|` computed during one pass of Algorithm 3. -/
noncomputable def mmaEta {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) : ℝ :=
  mmaEtaPrefix M hM_active θSub pairEdges (Fintype.card (MMAMessageIndex pairEdges)) le_rfl δ

lemma mmaEta_def {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaEta M hM_active θSub pairEdges δ =
      mmaEtaPrefix M hM_active θSub pairEdges
        (Fintype.card (MMAMessageIndex pairEdges)) le_rfl δ := by rfl

/-- Outer iterate sequence `δ^(t)` generated by Algorithm 3 from initial point `δ₀`. -/
noncomputable def mmaIter {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ₀ : MMAMessageIndex pairEdges → ℝ) : ℕ → (MMAMessageIndex pairEdges → ℝ)
  | 0 => δ₀
  | t + 1 => mmaSweep M hM_active θSub pairEdges (mmaIter M hM_active θSub pairEdges δ₀ t)

@[simp]
lemma mmaIter_zero {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ₀ : MMAMessageIndex pairEdges → ℝ) :
    mmaIter M hM_active θSub pairEdges δ₀ 0 = δ₀ := by rfl

@[simp]
lemma mmaIter_succ {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ₀ : MMAMessageIndex pairEdges → ℝ) (t : ℕ) :
    mmaIter M hM_active θSub pairEdges δ₀ (t + 1) =
      mmaSweep M hM_active θSub pairEdges (mmaIter M hM_active θSub pairEdges δ₀ t) := by rfl

/-! ### Reduction of Algorithm 3 to Section 2 (`\ref{alg:maxaff}`) -/

/-- Canonical enumeration of row indices `(s, μ) ∈ S × M`. -/
noncomputable def mmaRowEquiv {I S : Type*} [Fintype S] (M : Finset (I → ℝ)) :
    S × {μ : I → ℝ // μ ∈ M} ≃ Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) :=
  Fintype.equivFin (S × {μ : I → ℝ // μ ∈ M})

lemma neZero_mmaRows {I S : Type*} [Fintype S] [Nonempty S]
    {M : Finset (I → ℝ)} (hM : M.Nonempty) :
    NeZero (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨μ, hμ⟩ := hM
  have : Nonempty (S × {μ : I → ℝ // μ ∈ M}) := ⟨(s, ⟨μ, hμ⟩)⟩
  exact ⟨Fintype.card_ne_zero⟩

lemma neZero_mmaCols {I S : Type*} [Fintype I]
    {pairEdges : I → Finset (S × S)} [Nonempty (MMAMessageIndex pairEdges)] :
    NeZero (Fintype.card (MMAMessageIndex pairEdges)) :=
  ⟨Fintype.card_ne_zero⟩

/-- Constraint matrix `A ∈ {-1, 0, +1}^{(S × M) × E}` representing `δ ↦ ⟨θ^δ_s, μ⟩`. -/
noncomputable def mmaMatrix {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (M : Finset (I → ℝ)) (pairEdges : I → Finset (S × S)) :
    Matrix (Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})))
      (Fin (Fintype.card (MMAMessageIndex pairEdges))) ℝ :=
  fun r c ↦
    let row := (mmaRowEquiv M).symm r
    let msg := (mmaColEquiv pairEdges).symm c
    ((if msg.2.1.1 = row.1 then (1 : ℝ) else 0) -
      (if msg.2.1.2 = row.1 then (1 : ℝ) else 0)) * row.2.1 msg.1

/-- Offset vector `b ∈ ℝ^{S × M}` with entries `b_{(s, μ)} = ⟨θ_s, μ⟩`. -/
noncomputable def mmaOffset {I S : Type*} [Fintype I] [Fintype S]
    (M : Finset (I → ℝ)) (θSub : S → I → ℝ) :
    Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) → ℝ :=
  fun r ↦
    let row := (mmaRowEquiv M).symm r
    ∑ i : I, θSub row.1 i * row.2.1 i

@[simp]
lemma mmaMatrix_apply {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (M : Finset (I → ℝ)) (pairEdges : I → Finset (S × S))
    (s : S) (μ : {μ : I → ℝ // μ ∈ M}) (msg : MMAMessageIndex pairEdges) :
    mmaMatrix M pairEdges (mmaRowEquiv M (s, μ)) (mmaColEquiv pairEdges msg) =
      ((if msg.2.1.1 = s then (1 : ℝ) else 0) -
        (if msg.2.1.2 = s then (1 : ℝ) else 0)) * μ.1 msg.1 := by
  dsimp [mmaMatrix]
  have hrow : (mmaRowEquiv M).symm (mmaRowEquiv M (s, μ)) = (s, μ) :=
    Equiv.symm_apply_apply _ _
  have hcol : (mmaColEquiv pairEdges).symm (mmaColEquiv pairEdges msg) = msg :=
    Equiv.symm_apply_apply _ _
  rw [hrow, hcol]

@[simp]
lemma mmaOffset_apply {I S : Type*} [Fintype I] [Fintype S]
    (M : Finset (I → ℝ)) (θSub : S → I → ℝ)
    (s : S) (μ : {μ : I → ℝ // μ ∈ M}) :
    mmaOffset M θSub (mmaRowEquiv M (s, μ)) = ∑ i : I, θSub s i * μ.1 i := by
  dsimp [mmaOffset]
  rw [Equiv.symm_apply_apply (mmaRowEquiv M) (s, μ)]

/-- Every entry of `mmaMatrix` belongs to `{-1, 0, 1}`. -/
theorem mmaMatrix_unit_slopes {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    {M : Finset (I → ℝ)} (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    {subFeatures : S → Finset I} {pairEdges : I → Finset (S × S)}
    (hE : ValidEdgeSets subFeatures pairEdges)
    (r : Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})))
    (c : Fin (Fintype.card (MMAMessageIndex pairEdges))) :
    mmaMatrix M pairEdges r c = -1 ∨
      mmaMatrix M pairEdges r c = 0 ∨
      mmaMatrix M pairEdges r c = 1 := by
  let row := (mmaRowEquiv M).symm r
  let msg := (mmaColEquiv pairEdges).symm c
  have hne : msg.2.1.1 ≠ msg.2.1.2 := (hE msg.1 msg.2.1 msg.2.2).2.2
  have hbin : row.2.1 msg.1 = 0 ∨ row.2.1 msg.1 = 1 := hM_binary row.2.1 row.2.2 msg.1
  have hval : mmaMatrix M pairEdges r c =
      ((if msg.2.1.1 = row.1 then (1 : ℝ) else 0) -
        (if msg.2.1.2 = row.1 then (1 : ℝ) else 0)) * row.2.1 msg.1 := rfl
  rw [hval]
  rcases hbin with h0 | h1
  · rw [h0, mul_zero]
    exact Or.inr (Or.inl rfl)
  · rw [h1, mul_one]
    split_ifs with h1' h2'
    · exact absurd (h1'.trans h2'.symm) hne
    · right; right; norm_num
    · left; norm_num
    · right; left; norm_num

/-- Column sign consistency of `mmaMatrix` (Condition `\ref{eq:N-scons}`). -/
theorem mmaMatrix_signConsistent {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    {subFeatures : S → Finset I} {pairEdges : I → Finset (S × S)}
    (hE : ValidEdgeSets subFeatures pairEdges) :
    SignConsistent (mmaMatrix M pairEdges) := by
  rw [signConsistent_def]
  intro c
  let msg := (mmaColEquiv pairEdges).symm c
  obtain ⟨μ₀, hμ₀M, hμ₀i⟩ := hM_active msg.1
  let μ : {μ : I → ℝ // μ ∈ M} := ⟨μ₀, hμ₀M⟩
  have hne : msg.2.1.1 ≠ msg.2.1.2 := (hE msg.1 msg.2.1 msg.2.2).2.2
  refine ⟨⟨mmaRowEquiv M (msg.2.1.2, μ), ?_⟩, ⟨mmaRowEquiv M (msg.2.1.1, μ), ?_⟩⟩
  · have hc : mmaColEquiv pairEdges msg = c := Equiv.apply_symm_apply _ c
    rw [← hc, mmaMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    change (0 - 1) * μ₀ msg.1 < 0
    rw [hμ₀i]
    norm_num
  · have hc : mmaColEquiv pairEdges msg = c := Equiv.apply_symm_apply _ c
    rw [← hc, mmaMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
    change (1 - 0) * μ₀ msg.1 > 0
    rw [hμ₀i]
    norm_num

/-- Each affine component `(mmaMatrix *ᵥ (δ ∘ eCol.symm) + mmaOffset θSub) (eRow (s, μ))`
equals the subproblem inner product `∑ i, mmaReparam θSub pairEdges δ s i * μ.1 i`. -/
theorem mmaMatrix_mulVec_add_mmaOffset {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (M : Finset (I → ℝ)) (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ : MMAMessageIndex pairEdges → ℝ) (s : S) (μ : {μ : I → ℝ // μ ∈ M}) :
    (mmaMatrix M pairEdges *ᵥ (δ ∘ (mmaColEquiv pairEdges).symm) + mmaOffset M θSub)
        (mmaRowEquiv M (s, μ)) =
      ∑ i : I, mmaReparam θSub pairEdges δ s i * μ.1 i := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mmaOffset_apply, Function.comp_apply]
  have hcol_sum :
      ∑ c : Fin (Fintype.card (MMAMessageIndex pairEdges)),
        mmaMatrix M pairEdges (mmaRowEquiv M (s, μ)) c * δ ((mmaColEquiv pairEdges).symm c) =
      ∑ msg : MMAMessageIndex pairEdges,
        ((if msg.2.1.1 = s then (1 : ℝ) else 0) -
          (if msg.2.1.2 = s then (1 : ℝ) else 0)) * μ.1 msg.1 * δ msg := by
    refine Fintype.sum_equiv (mmaColEquiv pairEdges).symm _ _ fun c ↦ ?_
    have hc : mmaColEquiv pairEdges ((mmaColEquiv pairEdges).symm c) = c :=
      Equiv.apply_symm_apply _ c
    conv_lhs => rw [← hc, mmaMatrix_apply]
    simp [hc]
  rw [hcol_sum, add_comm]
  have hsigma :
      ∑ msg : MMAMessageIndex pairEdges,
        ((if msg.2.1.1 = s then (1 : ℝ) else 0) -
          (if msg.2.1.2 = s then (1 : ℝ) else 0)) * μ.1 msg.1 * δ msg =
      ∑ i : I,
        ((∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.1 = s), δ ⟨i, e⟩) -
          (∑ e ∈ (pairEdges i).attach.filter (fun e ↦ e.1.2 = s), δ ⟨i, e⟩)) * μ.1 i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit :
        ∑ e : {e : S × S // e ∈ pairEdges i},
          ((if e.1.1 = s then (1 : ℝ) else 0) -
            (if e.1.2 = s then (1 : ℝ) else 0)) * μ.1 i * δ ⟨i, e⟩ =
        ((∑ e : {e : S × S // e ∈ pairEdges i}, if e.1.1 = s then δ ⟨i, e⟩ else 0) -
          (∑ e : {e : S × S // e ∈ pairEdges i}, if e.1.2 = s then δ ⟨i, e⟩ else 0)) * μ.1 i := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_filter, Finset.sum_filter]
    rfl
  rw [hsigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mmaReparam_apply]
  ring

/-- The pointwise maximum affine objective `maxAffineObj mmaMatrix (mmaOffset θSub)` equals the
maximum subproblem objective `max_{s ∈ S} F(θ^δ_s)`. -/
theorem maxAffineObj_mmaMatrix_eq {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM : M.Nonempty) (θSub : S → I → ℝ)
    (pairEdges : I → Finset (S × S)) (δ : MMAMessageIndex pairEdges → ℝ) :
    let : NeZero (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) := neZero_mmaRows hM
    maxAffineObj (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (δ ∘ (mmaColEquiv pairEdges).symm) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ decompObj M hM (mmaReparam θSub pairEdges δ s)) := by
  let : NeZero (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) := neZero_mmaRows hM
  apply le_antisymm
  · rw [maxAffineObj_le_iff]
    intro r
    let row := (mmaRowEquiv M).symm r
    have hr : mmaRowEquiv M row = r := Equiv.apply_symm_apply _ r
    rw [← hr, affineValue_def, mmaMatrix_mulVec_add_mmaOffset]
    exact le_trans (dot_le_decompObj hM (mmaReparam θSub pairEdges δ row.1) row.2.2)
      (Finset.le_sup' (fun s ↦ decompObj M hM (mmaReparam θSub pairEdges δ s))
        (Finset.mem_univ row.1))
  · rw [Finset.sup'_le_iff]
    intro s _
    rw [decompObj_le_iff]
    intro μ hμ
    have hval := mmaMatrix_mulVec_add_mmaOffset M θSub pairEdges δ s ⟨μ, hμ⟩
    rw [← hval, ← affineValue_def]
    exact affineValue_le_maxAffineObj _ _ _ _

private lemma negSlopeMax_mmaMatrix {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) (msg : MMAMessageIndex pairEdges) :
    negSlopeMax (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (mmaColEquiv pairEdges msg) (δ ∘ (mmaColEquiv pairEdges).symm) =
      maxMarginal M hM_active msg.1 (mmaReparam θSub pairEdges δ msg.2.1.2) := by
  have hA : SignConsistent (mmaMatrix M pairEdges) :=
    mmaMatrix_signConsistent M hM_active hE
  rw [negSlopeMax_eq_sup' hA]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro r hr
    have hneg : mmaMatrix M pairEdges r (mmaColEquiv pairEdges msg) < 0 :=
      (mem_negSlopeFinset _ _ r).mp hr
    let row := (mmaRowEquiv M).symm r
    have hr_eq : mmaRowEquiv M row = r := Equiv.apply_symm_apply _ r
    rw [← hr_eq, mmaMatrix_apply] at hneg
    have hbin : row.2.1 msg.1 = 0 ∨ row.2.1 msg.1 = 1 := hM_binary row.2.1 row.2.2 msg.1
    have hμ1 : row.2.1 msg.1 = 1 := by
      rcases hbin with h0 | h1
      · rw [h0, mul_zero] at hneg
        exact absurd hneg (lt_irrefl 0)
      · exact h1
    have hs2 : row.1 = msg.2.1.2 := by
      by_contra hs2
      have h2 : (if msg.2.1.2 = ((mmaRowEquiv M).symm r).1 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs2)
      rw [h2] at hneg
      split_ifs at hneg <;> linarith
    rw [← hr_eq, affineValue_def, mmaMatrix_mulVec_add_mmaOffset, hs2]
    exact dot_le_maxMarginal M hM_active msg.1 _ row.2.2 hμ1
  · rw [maxMarginal_le_iff]
    intro μ hμM hμi
    have hne : msg.2.1.1 ≠ msg.2.1.2 := (hE msg.1 msg.2.1 msg.2.2).2.2
    let r := mmaRowEquiv M (msg.2.1.2, ⟨μ, hμM⟩)
    have hr_neg : r ∈ negSlopeFinset (mmaMatrix M pairEdges) (mmaColEquiv pairEdges msg) := by
      rw [mem_negSlopeFinset]
      dsimp [r]
      rw [mmaMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      change (0 - 1) * μ msg.1 < 0
      rw [hμi]
      norm_num
    have hval := mmaMatrix_mulVec_add_mmaOffset M θSub pairEdges δ msg.2.1.2 ⟨μ, hμM⟩
    rw [← hval, ← affineValue_def]
    exact Finset.le_sup' (affineValue _ _ _) hr_neg

private lemma posSlopeMax_mmaMatrix {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) (msg : MMAMessageIndex pairEdges) :
    posSlopeMax (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (mmaColEquiv pairEdges msg) (δ ∘ (mmaColEquiv pairEdges).symm) =
      maxMarginal M hM_active msg.1 (mmaReparam θSub pairEdges δ msg.2.1.1) := by
  have hA : SignConsistent (mmaMatrix M pairEdges) :=
    mmaMatrix_signConsistent M hM_active hE
  rw [posSlopeMax_eq_sup' hA]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro r hr
    have hpos : 0 < mmaMatrix M pairEdges r (mmaColEquiv pairEdges msg) :=
      (mem_posSlopeFinset _ _ r).mp hr
    let row := (mmaRowEquiv M).symm r
    have hr_eq : mmaRowEquiv M row = r := Equiv.apply_symm_apply _ r
    rw [← hr_eq, mmaMatrix_apply] at hpos
    have hbin : row.2.1 msg.1 = 0 ∨ row.2.1 msg.1 = 1 := hM_binary row.2.1 row.2.2 msg.1
    have hμ1 : row.2.1 msg.1 = 1 := by
      rcases hbin with h0 | h1
      · rw [h0, mul_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact h1
    have hs1 : row.1 = msg.2.1.1 := by
      by_contra hs1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs1)] at hpos
      split_ifs at hpos <;> linarith
    rw [← hr_eq, affineValue_def, mmaMatrix_mulVec_add_mmaOffset, hs1]
    exact dot_le_maxMarginal M hM_active msg.1 _ row.2.2 hμ1
  · rw [maxMarginal_le_iff]
    intro μ hμM hμi
    have hne : msg.2.1.1 ≠ msg.2.1.2 := (hE msg.1 msg.2.1 msg.2.2).2.2
    let r := mmaRowEquiv M (msg.2.1.1, ⟨μ, hμM⟩)
    have hr_pos : r ∈ posSlopeFinset (mmaMatrix M pairEdges) (mmaColEquiv pairEdges msg) := by
      rw [mem_posSlopeFinset]
      dsimp [r]
      rw [mmaMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
      change (1 - 0) * μ msg.1 > 0
      rw [hμi]
      norm_num
    have hval := mmaMatrix_mulVec_add_mmaOffset M θSub pairEdges δ msg.2.1.1 ⟨μ, hμM⟩
    rw [← hval, ← affineValue_def]
    exact Finset.le_sup' (affineValue _ _ _) hr_pos

private lemma update_comp_colEquiv_symm {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (pairEdges : I → Finset (S × S)) (δ : MMAMessageIndex pairEdges → ℝ)
    (msg : MMAMessageIndex pairEdges) (t : ℝ) :
    Function.update (δ ∘ (mmaColEquiv pairEdges).symm) (mmaColEquiv pairEdges msg) t =
      (Function.update δ msg t) ∘ (mmaColEquiv pairEdges).symm := by
  ext c
  by_cases hc : c = mmaColEquiv pairEdges msg
  · subst hc
    simp [Equiv.symm_apply_apply]
  · have hmsg : (mmaColEquiv pairEdges).symm c ≠ msg := fun h ↦
      hc ((Equiv.symm_apply_eq _).mp h)
    simp only [Function.comp_apply]
    rw [Function.update_of_ne hc, Function.update_of_ne hmsg]
    rfl

private lemma coordMin_mmaMatrix_eq {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) (msg : MMAMessageIndex pairEdges) :
    coordMin (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (δ ∘ (mmaColEquiv pairEdges).symm) (mmaColEquiv pairEdges msg) =
      δ msg + mmaDelta M hM_active θSub pairEdges δ msg := by
  have hA : SignConsistent (mmaMatrix M pairEdges) :=
    mmaMatrix_signConsistent M hM_active hE
  have hunit := mmaMatrix_unit_slopes hM_binary (pairEdges := pairEdges) hE
  rw [coordMin_eq_half_sub_of_unit_slopes hA hunit, update_comp_colEquiv_symm,
    negSlopeMax_mmaMatrix M hM_binary hM_active θSub hE,
    posSlopeMax_mmaMatrix M hM_binary hM_active θSub hE]
  let δ₀ := Function.update δ msg 0
  have hδ₀ : δ₀ = Function.update δ msg (δ msg + (-δ msg)) := by
    dsimp [δ₀]
    ring_nf
  have hne : msg.2.1.1 ≠ msg.2.1.2 := (hE msg.1 msg.2.1 msg.2.2).2.2
  have hrep1 : mmaReparam θSub pairEdges δ₀ msg.2.1.1 =
      mmaReparam θSub pairEdges δ msg.2.1.1 + (Pi.single msg.1 (-δ msg) : I → ℝ) := by
    rw [hδ₀, mmaReparam_update_add θSub hE, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hrep2 : mmaReparam θSub pairEdges δ₀ msg.2.1.2 =
      mmaReparam θSub pairEdges δ msg.2.1.2 + (Pi.single msg.1 (δ msg) : I → ℝ) := by
    rw [hδ₀, mmaReparam_update_add θSub hE,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_neg]
  rw [hrep1, hrep2,
    maxMarginal_add_single M hM_active msg.1 _ (-δ msg),
    maxMarginal_add_single M hM_active msg.1 _ (δ msg),
    mmaDelta_def]
  ring

/-- Single inner update of Algorithm 3 coincides with `coordStep` on `mmaMatrix`. -/
theorem mmaStep_eq_coordStep {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (msg : MMAMessageIndex pairEdges) (δ : MMAMessageIndex pairEdges → ℝ) :
    (mmaStep M hM_active θSub pairEdges msg δ) ∘ (mmaColEquiv pairEdges).symm =
      coordStep (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (mmaColEquiv pairEdges msg) (δ ∘ (mmaColEquiv pairEdges).symm) := by
  rw [mmaStep_def, coordStep_def, coordMin_mmaMatrix_eq M hM_binary hM_active θSub hE,
    update_comp_colEquiv_symm]

private lemma mmaSweepPrefix_eq_coordSweepPrefix {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (k : ℕ) (hk : k ≤ Fintype.card (MMAMessageIndex pairEdges))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    (mmaSweepPrefix M hM_active θSub pairEdges k hk δ) ∘ (mmaColEquiv pairEdges).symm =
      coordSweepPrefix (mmaMatrix M pairEdges) (mmaOffset M θSub) k hk
        (δ ∘ (mmaColEquiv pairEdges).symm) := by
  induction k with
  | zero => rw [mmaSweepPrefix_zero, coordSweepPrefix_zero]
  | succ k ih =>
    rw [mmaSweepPrefix_succ, coordSweepPrefix_succ,
      mmaStep_eq_coordStep M hM_binary hM_active θSub hE,
      Equiv.apply_symm_apply, ih (Nat.le_of_lt hk)]

/-- Full cyclic sweep of Algorithm 3 coincides with `coordSweep` on `mmaMatrix`. -/
theorem mmaSweep_eq_coordSweep {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) :
    (mmaSweep M hM_active θSub pairEdges δ) ∘ (mmaColEquiv pairEdges).symm =
      coordSweep (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (δ ∘ (mmaColEquiv pairEdges).symm) := by
  rw [mmaSweep_def, coordSweep_def]
  exact mmaSweepPrefix_eq_coordSweepPrefix M hM_binary hM_active θSub hE _ le_rfl δ

private lemma mmaEtaPrefix_eq_sweepEtaPrefix {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (k : ℕ) (hk : k ≤ Fintype.card (MMAMessageIndex pairEdges))
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaEtaPrefix M hM_active θSub pairEdges k hk δ =
      sweepEtaPrefix (mmaMatrix M pairEdges) (mmaOffset M θSub) k hk
        (δ ∘ (mmaColEquiv pairEdges).symm) := by
  induction k with
  | zero => rw [mmaEtaPrefix_zero, sweepEtaPrefix_zero]
  | succ k ih =>
    rw [mmaEtaPrefix_succ, sweepEtaPrefix_succ,
      ← mmaSweepPrefix_eq_coordSweepPrefix M hM_binary hM_active θSub hE k (Nat.le_of_lt hk) δ]
    let δPrev := mmaSweepPrefix M hM_active θSub pairEdges k (Nat.le_of_lt hk) δ
    let msg := (mmaColEquiv pairEdges).symm ⟨k, hk⟩
    have hc : mmaColEquiv pairEdges msg = ⟨k, hk⟩ := Equiv.apply_symm_apply _ _
    have hmin :
        coordMin (mmaMatrix M pairEdges) (mmaOffset M θSub)
          (δPrev ∘ (mmaColEquiv pairEdges).symm) ⟨k, hk⟩ =
        δPrev msg + mmaDelta M hM_active θSub pairEdges δPrev msg := by
      rw [← hc]
      exact coordMin_mmaMatrix_eq M hM_binary hM_active θSub hE δPrev msg
    have habs :
        |(δPrev ∘ (mmaColEquiv pairEdges).symm) ⟨k, hk⟩ -
          coordMin (mmaMatrix M pairEdges) (mmaOffset M θSub)
            (δPrev ∘ (mmaColEquiv pairEdges).symm) ⟨k, hk⟩| =
        |mmaDelta M hM_active θSub pairEdges δPrev msg| := by
      simp only [Function.comp_apply, hmin]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
    rw [habs, ih (Nat.le_of_lt hk)]

/-- Outer sweep residual `mmaEta` coincides with `sweepEta` on `mmaMatrix`. -/
theorem mmaEta_eq_sweepEta {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) :
    mmaEta M hM_active θSub pairEdges δ =
      sweepEta (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (δ ∘ (mmaColEquiv pairEdges).symm) := by
  rw [mmaEta_def, sweepEta_def]
  exact mmaEtaPrefix_eq_sweepEtaPrefix M hM_binary hM_active θSub hE _ le_rfl δ

/-- Outer iterate sequence of Algorithm 3 coincides with `coordDescentIter` on `mmaMatrix`. -/
theorem mmaIter_eq_coordDescentIter {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ₀ : MMAMessageIndex pairEdges → ℝ) (t : ℕ) :
    (mmaIter M hM_active θSub pairEdges δ₀ t) ∘ (mmaColEquiv pairEdges).symm =
      coordDescentIter (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (δ₀ ∘ (mmaColEquiv pairEdges).symm) t := by
  induction t with
  | zero => rw [mmaIter_zero, coordDescentIter_zero]
  | succ t ih =>
    rw [mmaIter_succ, coordDescentIter_succ,
      mmaSweep_eq_coordSweep M hM_binary hM_active θSub hE, ih]

/-- Fixed-point equivalence between Algorithm 3 and Algorithm 1 on `mmaMatrix`. -/
theorem isMMAFixedPoint_iff_isCoordFixedPoint {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) {subFeatures : S → Finset I}
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ : MMAMessageIndex pairEdges → ℝ) :
    IsMMAFixedPoint M hM_active θSub pairEdges δ ↔
      IsCoordFixedPoint (mmaMatrix M pairEdges) (mmaOffset M θSub)
        (δ ∘ (mmaColEquiv pairEdges).symm) := by
  rw [isMMAFixedPoint_def, isCoordFixedPoint_def]
  constructor
  · intro hfp c
    let msg := (mmaColEquiv pairEdges).symm c
    have hc : mmaColEquiv pairEdges msg = c := Equiv.apply_symm_apply _ c
    rw [isCoordFixedPointAt_def, ← hc,
      negSlopeMax_mmaMatrix M hM_binary hM_active θSub hE,
      posSlopeMax_mmaMatrix M hM_binary hM_active θSub hE]
    exact (hfp msg.1 msg.2.1 msg.2.2).symm
  · intro hfp i e he
    let msg : MMAMessageIndex pairEdges := ⟨i, ⟨e, he⟩⟩
    have h1 := hfp (mmaColEquiv pairEdges msg)
    rw [isCoordFixedPointAt_def,
      negSlopeMax_mmaMatrix M hM_binary hM_active θSub hE,
      posSlopeMax_mmaMatrix M hM_binary hM_active θSub hE] at h1
    exact h1.symm

/-! ### Lemma `lem:mma_bound` and Convergence of Algorithm 3 -/

/-- Lemma `lem:mma_bound`: for every `s ∈ S` and `μ ∈ M`, the subproblem inner product
`⟨θ^{δ^(t)}_s, μ⟩` is bounded below uniformly along Algorithm 3. -/
theorem mma_inner_bddBelow {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_ne : M.Nonempty) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    {θ : I → ℝ} {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub)
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ₀ : MMAMessageIndex pairEdges → ℝ) (s : S) {μ : I → ℝ} (hμ : μ ∈ M) :
    BddBelow (Set.range fun t : ℕ ↦
      ∑ i : I, mmaReparam θSub pairEdges
        (mmaIter M hM_active θSub pairEdges δ₀ t) s i * μ i) := by
  have : NeZero (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) := neZero_mmaRows hM_ne
  let A := mmaMatrix M pairEdges
  let b := mmaOffset M θSub
  let x₀ := δ₀ ∘ (mmaColEquiv pairEdges).symm
  let U₀ := maxAffineObj A b x₀
  have hA : SignConsistent A := mmaMatrix_signConsistent M hM_active hE
  have hub_all : ∀ (t : ℕ) (s' : S),
      ∑ i : I, mmaReparam θSub pairEdges
        (mmaIter M hM_active θSub pairEdges δ₀ t) s' i * μ i ≤ U₀ := by
    intro t s'
    let δt := mmaIter M hM_active θSub pairEdges δ₀ t
    have hval :
        ∑ i : I, mmaReparam θSub pairEdges δt s' i * μ i =
          affineValue A b (coordDescentIter A b x₀ t) (mmaRowEquiv M (s', ⟨μ, hμ⟩)) := by
      rw [← mmaIter_eq_coordDescentIter M hM_binary hM_active θSub hE,
        affineValue_def, mmaMatrix_mulVec_add_mmaOffset]
    have hanti : maxAffineObj A b (coordDescentIter A b x₀ t) ≤ U₀ := by
      have h := maxAffineObj_coordDescentIter_antitone hA b x₀ (Nat.zero_le t)
      dsimp only at h
      rw [coordDescentIter_zero] at h
      exact h
    rw [hval]
    exact le_trans (affineValue_le_maxAffineObj A b _ _) hanti
  refine ⟨(∑ i : I, θ i * μ i) - ((Finset.univ.erase s).card : ℝ) * U₀, ?_⟩
  rintro _ ⟨t, rfl⟩
  let δt := mmaIter M hM_active θSub pairEdges δ₀ t
  have hvalid_t : IsValidDecomp θ subFeatures (mmaReparam θSub pairEdges δt) :=
    mmaReparam_isValidDecomp hvalid hE δt
  have hsum_eq :
      ∑ s' : S, ∑ i : I, mmaReparam θSub pairEdges δt s' i * μ i =
        ∑ i : I, θ i * μ i :=
    hvalid_t.sum_dot_eq μ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)] at hsum_eq
  have herase_le :
      ∑ s' ∈ Finset.univ.erase s, ∑ i : I, mmaReparam θSub pairEdges δt s' i * μ i ≤
        ((Finset.univ.erase s).card : ℝ) * U₀ := by
    calc
      ∑ s' ∈ Finset.univ.erase s, ∑ i : I, mmaReparam θSub pairEdges δt s' i * μ i ≤
          ∑ _s' ∈ Finset.univ.erase s, U₀ :=
        Finset.sum_le_sum fun s' _ ↦ hub_all t s'
      _ = ((Finset.univ.erase s).card : ℝ) * U₀ := by simp
  linarith

/-- Energy boundedness `IsEnergyBounded mmaMatrix (mmaOffset θSub) (δ₀ ∘ eCol.symm)` deduced
from Lemma `lem:mma_bound`. -/
theorem mma_energy_bddBelow {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_ne : M.Nonempty) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    {θ : I → ℝ} {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub)
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ₀ : MMAMessageIndex pairEdges → ℝ) :
    IsEnergyBounded (mmaMatrix M pairEdges) (mmaOffset M θSub)
      (δ₀ ∘ (mmaColEquiv pairEdges).symm) := by
  classical
  have : NeZero (Fintype.card (S × {μ : I → ℝ // μ ∈ M})) := neZero_mmaRows hM_ne
  let A := mmaMatrix M pairEdges
  let b := mmaOffset M θSub
  let x₀ := δ₀ ∘ (mmaColEquiv pairEdges).symm
  let k : ℝ := 1 + maxSlope A / minNonzeroSlope A
  rw [isEnergyBounded_def]
  rcases isEmpty_or_nonempty (MMAMessageIndex pairEdges) with hemp | hne
  · refine ⟨lexExpEnergy k (A *ᵥ x₀ + b), fun t ↦ ?_⟩
    have hconst : coordDescentIter A b x₀ t = x₀ := by
      ext c
      exact False.elim (IsEmpty.false ((mmaColEquiv pairEdges).symm c))
    rw [hconst]
  · have : NeZero (Fintype.card (MMAMessageIndex pairEdges)) := neZero_mmaCols
    have hA : SignConsistent A := mmaMatrix_signConsistent M hM_active hE
    have hk_nonneg : 0 ≤ k := by
      have hc : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
      have hC : 0 ≤ maxSlope A := le_trans (le_of_lt hc) (minNonzeroSlope_le_maxSlope hA)
      dsimp [k]
      positivity
    have hrow_bdd : ∀ r : Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})),
        ∃ Br : ℝ, ∀ t : ℕ, Br ≤ (A *ᵥ coordDescentIter A b x₀ t + b) r := by
      intro r
      let row := (mmaRowEquiv M).symm r
      obtain ⟨Br, hBr⟩ :=
        mma_inner_bddBelow M hM_binary hM_ne hM_active hvalid hE δ₀ row.1 row.2.2
      refine ⟨Br, fun t ↦ ?_⟩
      have hr : mmaRowEquiv M row = r := Equiv.apply_symm_apply _ r
      rw [← hr, ← mmaIter_eq_coordDescentIter M hM_binary hM_active θSub hE,
        mmaMatrix_mulVec_add_mmaOffset]
      exact hBr ⟨t, rfl⟩
    choose Br hBr using hrow_bdd
    let Brow : ℝ := Finset.univ.inf' Finset.univ_nonempty Br
    refine ⟨∑ i : Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})),
        k ^ ((i : ℕ) + 1) * Brow, fun t ↦ ?_⟩
    have hperm := lexExpEnergyPerm_le_lexExpEnergy k (A *ᵥ coordDescentIter A b x₀ t + b)
      (Equiv.refl _)
    rw [lexExpEnergyPerm_def] at hperm
    have hsum :
        ∑ i : Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})), k ^ ((i : ℕ) + 1) * Brow ≤
          ∑ i : Fin (Fintype.card (S × {μ : I → ℝ // μ ∈ M})),
            k ^ ((i : ℕ) + 1) * (A *ᵥ coordDescentIter A b x₀ t + b) (Equiv.refl _ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (le_trans (Finset.inf'_le Br (Finset.mem_univ i)) (hBr i t))
        (pow_nonneg hk_nonneg _)
    exact le_trans hsum hperm

/-- First outer iteration count `T ≥ 1` at which Algorithm 3 reaches residual `< ε`. -/
noncomputable def mmaFirstStopStep {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    (δ₀ : MMAMessageIndex pairEdges → ℝ) (ε : ℝ) : ℕ :=
  sInf {T : ℕ | 1 ≤ T ∧
    mmaEta M hM_active θSub pairEdges (mmaIter M hM_active θSub pairEdges δ₀ (T - 1)) < ε}

/-- Degenerate message-free case (`IsEmpty (MMAMessageIndex pairEdges)`): `δ₀` is already a
fixed point with zero residual. -/
theorem mma_isEmpty_fixedPoint {I S : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S))
    [IsEmpty (MMAMessageIndex pairEdges)] (δ₀ : MMAMessageIndex pairEdges → ℝ) :
    IsMMAFixedPoint M hM_active θSub pairEdges δ₀ ∧
      mmaEta M hM_active θSub pairEdges δ₀ = 0 ∧
      ∀ t : ℕ, mmaIter M hM_active θSub pairEdges δ₀ t = δ₀ := by
  have hcard : Fintype.card (MMAMessageIndex pairEdges) = 0 := Fintype.card_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · intro i e he
    have hmem : MMAMessageIndex pairEdges := ⟨i, ⟨e, he⟩⟩
    exact False.elim (IsEmpty.false hmem)
  · rw [mmaEta_def]
    have h0 : ∀ (k : ℕ) (hk : k ≤ Fintype.card (MMAMessageIndex pairEdges)),
        k = 0 → mmaEtaPrefix M hM_active θSub pairEdges k hk δ₀ = 0 := by
      rintro _ hk rfl
      rfl
    exact h0 _ le_rfl hcard
  · intro t
    induction t with
    | zero => rw [mmaIter_zero]
    | succ t ih =>
      rw [mmaIter_succ, ih, mmaSweep_def]
      have h0 : ∀ (k : ℕ) (hk : k ≤ Fintype.card (MMAMessageIndex pairEdges)),
          k = 0 → mmaSweepPrefix M hM_active θSub pairEdges k hk δ₀ = δ₀ := by
        rintro _ hk rfl
        rfl
      exact h0 _ le_rfl hcard

/-- Convergence theorem for Algorithm 3 (`\ref{alg:maxmarg-ave}`) with `ε > 0`: finite
termination in `O(1 / ε)` outer iterations. -/
theorem mma_terminates_O_inv_eps {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_ne : M.Nonempty) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    {θ : I → ℝ} {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub)
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ₀ : MMAMessageIndex pairEdges → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (T : ℕ), 0 ≤ C ∧ 1 ≤ T ∧
      (T : ℝ) ≤ C / ε + 1 ∧
      (∀ t < T - 1, ε ≤ mmaEta M hM_active θSub pairEdges
        (mmaIter M hM_active θSub pairEdges δ₀ t)) ∧
      mmaEta M hM_active θSub pairEdges
        (mmaIter M hM_active θSub pairEdges δ₀ (T - 1)) < ε := by
  rcases isEmpty_or_nonempty (MMAMessageIndex pairEdges) with hemp | hne
  · obtain ⟨_, hη0, _⟩ := mma_isEmpty_fixedPoint M hM_active θSub pairEdges δ₀
    refine ⟨0, 1, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · simp
    · intro t ht
      omega
    · simpa [hη0] using hε
  · have : NeZero (Fintype.card (MMAMessageIndex pairEdges)) := neZero_mmaCols
    let A := mmaMatrix M pairEdges
    let b := mmaOffset M θSub
    let x₀ := δ₀ ∘ (mmaColEquiv pairEdges).symm
    have hA : SignConsistent A := mmaMatrix_signConsistent M hM_active hE
    obtain ⟨B, hB⟩ := (isEnergyBounded_def A b x₀).mp
      (mma_energy_bddBelow M hM_binary hM_ne hM_active hvalid hE δ₀)
    obtain ⟨T, hT1, hT_bound, hprev, hlt⟩ :=
      maxAffine_coordDescent_terminates_O_inv_eps hA b x₀ hB hε
    let E0 := lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b)
    let C : ℝ := max 0 ((E0 - B) / minNonzeroSlope A)
    refine ⟨C, T, le_max_left _ _, hT1, ?_, ?_, ?_⟩
    · have hdiv : (E0 - B) / (minNonzeroSlope A * ε) =
          ((E0 - B) / minNonzeroSlope A) / ε := div_mul_eq_div_div _ _ _
      have hC_ge : ((E0 - B) / minNonzeroSlope A) / ε ≤ C / ε :=
        div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hε)
      linarith
    · intro t ht
      rw [mmaEta_eq_sweepEta M hM_binary hM_active θSub hE,
        mmaIter_eq_coordDescentIter M hM_binary hM_active θSub hE]
      exact hprev t ht
    · rw [mmaEta_eq_sweepEta M hM_binary hM_active θSub hE,
        mmaIter_eq_coordDescentIter M hM_binary hM_active θSub hE]
      exact hlt

/-- Asymptotic `O(1 / ε)` outer iteration complexity of Algorithm 3 as `ε → 0⁺`. -/
theorem mma_isBigO {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_ne : M.Nonempty) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    {θ : I → ℝ} {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub)
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ₀ : MMAMessageIndex pairEdges → ℝ) :
    (fun ε : ℝ ↦ (mmaFirstStopStep M hM_active θSub pairEdges δ₀ ε : ℝ))
      =O[𝓝[>] 0] (fun ε : ℝ ↦ ε⁻¹) := by
  rcases isEmpty_or_nonempty (MMAMessageIndex pairEdges) with hemp | hne
  · obtain ⟨_, hη0, _⟩ := mma_isEmpty_fixedPoint M hM_active θSub pairEdges δ₀
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    have hstop : mmaFirstStopStep M hM_active θSub pairEdges δ₀ ε ≤ 1 :=
      Nat.sInf_le ⟨le_rfl, by simpa [hη0] using hε0⟩
    have hstop_real : (mmaFirstStopStep M hM_active θSub pairEdges δ₀ ε : ℝ) ≤ 1 := by
      exact_mod_cast hstop
    have hεinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (le_of_lt hε1)
    have hεinv_nonneg : 0 ≤ ε⁻¹ := inv_nonneg.mpr (le_of_lt hε0)
    rw [Real.norm_natCast, Real.norm_of_nonneg hεinv_nonneg]
    linarith
  · have : NeZero (Fintype.card (MMAMessageIndex pairEdges)) := neZero_mmaCols
    let A := mmaMatrix M pairEdges
    let b := mmaOffset M θSub
    let x₀ := δ₀ ∘ (mmaColEquiv pairEdges).symm
    have hA : SignConsistent A := mmaMatrix_signConsistent M hM_active hE
    obtain ⟨B, hB⟩ := (isEnergyBounded_def A b x₀).mp
      (mma_energy_bddBelow M hM_binary hM_ne hM_active hvalid hE δ₀)
    let E0 := lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b)
    let K : ℝ := max 0 ((E0 - B) / minNonzeroSlope A) + 1
    have hK_nonneg : 0 ≤ K := by
      dsimp [K]
      linarith [le_max_left (0 : ℝ) ((E0 - B) / minNonzeroSlope A)]
    rw [Asymptotics.isBigO_iff]
    refine ⟨K, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    obtain ⟨T, hT1, hT_bound, _, hT_lt⟩ :=
      maxAffine_coordDescent_terminates_O_inv_eps hA b x₀ hB hε0
    have hT_lt' :
        mmaEta M hM_active θSub pairEdges
          (mmaIter M hM_active θSub pairEdges δ₀ (T - 1)) < ε := by
      rw [mmaEta_eq_sweepEta M hM_binary hM_active θSub hE,
        mmaIter_eq_coordDescentIter M hM_binary hM_active θSub hE]
      exact hT_lt
    have hstop : mmaFirstStopStep M hM_active θSub pairEdges δ₀ ε ≤ T :=
      Nat.sInf_le ⟨hT1, hT_lt'⟩
    have hstop_real : (mmaFirstStopStep M hM_active θSub pairEdges δ₀ ε : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr hstop
    have hεinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (le_of_lt hε1)
    have hεinv_nonneg : 0 ≤ ε⁻¹ := inv_nonneg.mpr (le_of_lt hε0)
    have hdiv_eq : (E0 - B) / (minNonzeroSlope A * ε) =
        ((E0 - B) / minNonzeroSlope A) * ε⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv]
    have hbound_K : (T : ℝ) ≤ K * ε⁻¹ := by
      have h1 : (T : ℝ) ≤ ((E0 - B) / minNonzeroSlope A) * ε⁻¹ + 1 := by
        rw [← hdiv_eq]
        exact hT_bound
      have h2 : ((E0 - B) / minNonzeroSlope A) * ε⁻¹ ≤
          max 0 ((E0 - B) / minNonzeroSlope A) * ε⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hεinv_nonneg
      dsimp [K]
      nlinarith
    rw [Real.norm_natCast, Real.norm_of_nonneg hεinv_nonneg]
    exact le_trans hstop_real hbound_K

private lemma continuous_sum_finset_mma {α ι : Type*} [TopologicalSpace α] (S : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous fun x : α ↦ ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have hcongr : (fun x : α ↦ ∑ i ∈ insert a s, f i x) =
        fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mmaReparam {I S : Type*} [DecidableEq S]
    (θSub : S → I → ℝ) (pairEdges : I → Finset (S × S)) (s : S) :
    Continuous fun δ : MMAMessageIndex pairEdges → ℝ ↦ mmaReparam θSub pairEdges δ s :=
  continuous_pi fun _ ↦
    (continuous_const.add (continuous_sum_finset_mma _ _ fun _ _ ↦ continuous_apply _)).sub
      (continuous_sum_finset_mma _ _ fun _ _ ↦ continuous_apply _)

/-- Main convergence theorem for Algorithm 3 (`\ref{alg:maxmarg-ave}`) with `ε = 0`: the message
iterates `δ^(t)` converge to `δStar`, every subproblem weight vector `θ^{δ^(t)}_s` converges to
`θ^{δStar}_s`, and `δStar` is a fixed point of max-marginal averaging. -/
theorem mma_weights_converge_to_fixedPoint {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq I] [DecidableEq S]
    (M : Finset (I → ℝ)) (hM_binary : ∀ μ ∈ M, ∀ i : I, μ i = 0 ∨ μ i = 1)
    (hM_ne : M.Nonempty) (hM_active : ∀ i : I, ∃ μ ∈ M, μ i = 1)
    {θ : I → ℝ} {subFeatures : S → Finset I} {θSub : S → I → ℝ}
    (hvalid : IsValidDecomp θ subFeatures θSub)
    {pairEdges : I → Finset (S × S)} (hE : ValidEdgeSets subFeatures pairEdges)
    (δ₀ : MMAMessageIndex pairEdges → ℝ) :
    ∃ δStar : MMAMessageIndex pairEdges → ℝ,
      Tendsto (mmaIter M hM_active θSub pairEdges δ₀) atTop (𝓝 δStar) ∧
      (∀ s : S, Tendsto
        (fun t : ℕ ↦ mmaReparam θSub pairEdges
          (mmaIter M hM_active θSub pairEdges δ₀ t) s)
        atTop (𝓝 (mmaReparam θSub pairEdges δStar s))) ∧
      IsMMAFixedPoint M hM_active θSub pairEdges δStar := by
  rcases isEmpty_or_nonempty (MMAMessageIndex pairEdges) with hemp | hne
  · obtain ⟨hfp, _, hiter⟩ := mma_isEmpty_fixedPoint M hM_active θSub pairEdges δ₀
    exact ⟨δ₀, by simp [hiter], fun s ↦ by simp [hiter], hfp⟩
  · have : NeZero (Fintype.card (MMAMessageIndex pairEdges)) := neZero_mmaCols
    let A := mmaMatrix M pairEdges
    let b := mmaOffset M θSub
    let x₀ := δ₀ ∘ (mmaColEquiv pairEdges).symm
    have hA : SignConsistent A := mmaMatrix_signConsistent M hM_active hE
    have hbnd := mma_energy_bddBelow M hM_binary hM_ne hM_active hvalid hE δ₀
    obtain ⟨xStar, hxStar, _, hfp_coord⟩ :=
      maxAffine_coordDescent_converges_to_fixedPoint hA b x₀ hbnd
    let δStar : MMAMessageIndex pairEdges → ℝ := xStar ∘ mmaColEquiv pairEdges
    have hxStar_eq : δStar ∘ (mmaColEquiv pairEdges).symm = xStar := by
      ext c; simp [δStar]
    have hδ_conv : Tendsto (mmaIter M hM_active θSub pairEdges δ₀) atTop (𝓝 δStar) := by
      rw [tendsto_pi_nhds]
      intro msg
      have heq :
          (fun t : ℕ ↦ mmaIter M hM_active θSub pairEdges δ₀ t msg) =
          (fun t : ℕ ↦ coordDescentIter A b x₀ t (mmaColEquiv pairEdges msg)) := by
        ext t
        have h1 := congrFun (mmaIter_eq_coordDescentIter M hM_binary hM_active θSub hE δ₀ t)
          (mmaColEquiv pairEdges msg)
        simpa using h1
      rw [heq]
      exact (tendsto_pi_nhds.mp hxStar) (mmaColEquiv pairEdges msg)
    exact ⟨δStar, hδ_conv,
      fun s ↦ (continuous_mmaReparam θSub pairEdges s).continuousAt.tendsto.comp hδ_conv,
      (isMMAFixedPoint_iff_isCoordFixedPoint M hM_binary hM_active θSub hE δStar).mpr
        (hxStar_eq ▸ hfp_coord)⟩

end

end Papers.arxiv_2403_07004
