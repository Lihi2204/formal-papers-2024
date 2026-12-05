module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.MeasureEntropy

/-!
# Specification Gap Predicate and Stage-`k` Subblock Gluing

This module formalizes under standard Lean axioms the strict-interval specification gap predicate,
Bowen-distance shift and Birkhoff-sum splitting lemmas, and single-stage specification gluing of
ergodic separated blocks:
1. Strict-interval Bowen-distance specification gap predicate (`IsSpecGap`) and equivalence with
   `Dynamics.HasSpecification` (`hasSpecification_iff_exists_isSpecGap`).
2. Stage-`k` subblock start times (`moranSubblockStart`), glued block horizon (`moranStageLen`),
   and glued potential partition sum (`moranStagePartSum`).
3. Single-stage ergodic block gluing (`exists_moran_stage_glued_finset`), producing a `9 * ε₀ / 8`-
   separated finite set `S_k` satisfying exact product cardinality, the Birkhoff `φ`-average
   estimate, and both the unglued product and glued `moranStagePartSum` exponential lower bounds.

## Main declarations

- `Papers.arxiv_2407_15027.IsSpecGap`,
  `Papers.arxiv_2407_15027.hasSpecification_iff_exists_isSpecGap`,
  `Papers.arxiv_2407_15027.bowenDist_iterate_le_of_add_le`,
  `Papers.arxiv_2407_15027.isClosed_bowenClosedBall`.
- `Papers.arxiv_2407_15027.moranSubblockStart`, `Papers.arxiv_2407_15027.moranStageLen`,
  `Papers.arxiv_2407_15027.moranStagePartSum`,
  `Papers.arxiv_2407_15027.moranStagePartSum_pos`,
  `Papers.arxiv_2407_15027.exists_moran_stage_glued_finset`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`), §3, lines 727–779:
- Stage-`k` specification gluing (`main.tex` lines 727–739).
- `\label{lem 3.8}` (`main.tex` lines 740–779).

## Formalization Notes

- In `main.tex` line 739 vs. line 961, `M_k` is introduced at line 739 as the product
  `M_{k,1} × ⋯ × M_{k,j(k)}` over unglued subblocks, whereas `\label{lem 3.14}` (line 961) uses the
  glued sum `∑_{x ∈ S_k} exp(S_{n_k} ψ(x) log(1 / (5 ε_0)))` (`moranStagePartSum`); comparing
  `S_{n_k} ψ(x)` with `∑_i S_{len_i} ψ(y_i)` across specification shadowing and `(j - 1) m_k` gap
  steps subtracts `potentialOsc ψ (ε_0 / 2 ^ (k + 6)) * |log(1 / (5 ε_0))|` (absorbed into `- 4 γ`
  for `k ≥ K_0` by uniform continuity of `ψ`).
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology ENNReal MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Section 1: Specification Gap Predicate and Bowen-Distance Shift Helpers -/

section SpecGap

variable {X : Type*} [PseudoMetricSpace X]

/-- Strict-interval Bowen-distance specification gap predicate: `m` is a specification gap for `f`
at shadowing radius `η` if any finite sequence of orbit segments on strict intervals `[a l, b l)`
separated by at least `m` can be simultaneously `η`-shadowed by a single orbit. -/
def IsSpecGap (f : X → X) (η : ℝ) (m : ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (pts : Fin r → X) (a b : Fin r → ℕ),
    (∀ l, a l < b l) →
    (∀ (l : ℕ) (hl : l + 1 < r), b ⟨l, Nat.lt_of_succ_lt hl⟩ + m ≤ a ⟨l + 1, hl⟩) →
    ∃ y : X, ∀ l, Dynamics.bowenDist f (b l - a l) (f^[a l] y) (pts l) < η

/-- Definitional unfolding of `IsSpecGap`. -/
lemma isSpecGap_def (f : X → X) (η : ℝ) (m : ℕ) :
    IsSpecGap f η m =
      (∀ (r : ℕ), 0 < r → ∀ (pts : Fin r → X) (a b : Fin r → ℕ),
        (∀ l, a l < b l) →
        (∀ (l : ℕ) (hl : l + 1 < r), b ⟨l, Nat.lt_of_succ_lt hl⟩ + m ≤ a ⟨l + 1, hl⟩) →
        ∃ y : X, ∀ l, Dynamics.bowenDist f (b l - a l) (f^[a l] y) (pts l) < η) := by
  unfold IsSpecGap; rfl

/-- Characterization of `IsSpecGap`. -/
@[simp] theorem isSpecGap_iff {f : X → X} {η : ℝ} {m : ℕ} :
    IsSpecGap f η m ↔
      ∀ (r : ℕ), 0 < r → ∀ (pts : Fin r → X) (a b : Fin r → ℕ),
        (∀ l, a l < b l) →
        (∀ (l : ℕ) (hl : l + 1 < r), b ⟨l, Nat.lt_of_succ_lt hl⟩ + m ≤ a ⟨l + 1, hl⟩) →
        ∃ y : X, ∀ l, Dynamics.bowenDist f (b l - a l) (f^[a l] y) (pts l) < η := by
  rw [isSpecGap_def]

/-- Monotonicity of `IsSpecGap` in the shadowing radius `η`. -/
theorem IsSpecGap.mono_eps {f : X → X} {η₁ η₂ : ℝ} {m : ℕ} (h : IsSpecGap f η₁ m)
    (hη : η₁ ≤ η₂) : IsSpecGap f η₂ m := fun r hr pts a b hab hsep ↦ by
  obtain ⟨y, hy⟩ := isSpecGap_iff.mp h r hr pts a b hab hsep
  exact ⟨y, fun l ↦ (hy l).trans_le hη⟩

/-- Monotonicity of `IsSpecGap` in the gap length `m`. -/
theorem IsSpecGap.mono_gap {f : X → X} {η : ℝ} {m₁ m₂ : ℕ} (h : IsSpecGap f η m₁)
    (hm : m₁ ≤ m₂) : IsSpecGap f η m₂ := fun r hr pts a b hab hsep ↦
  isSpecGap_iff.mp h r hr pts a b hab fun l hl ↦ (Nat.add_le_add_left hm _).trans (hsep l hl)

/-- `Dynamics.HasSpecification f` is equivalent to the existence of an `IsSpecGap` at
every positive scale. -/
theorem hasSpecification_iff_exists_isSpecGap {f : X → X} :
    Dynamics.HasSpecification f ↔ ∀ ε > 0, ∃ m : ℕ, IsSpecGap f ε m := by
  simpa [isSpecGap_iff] using hasSpecification_iff_strict_interval_bowenDist

/-- Shifted Bowen distance `bowenDist f m (f^[a] x) (f^[a] y)` is bounded by
`bowenDist f n x y` whenever `a + m ≤ n`. -/
theorem bowenDist_iterate_le_of_add_le (f : X → X) {a m n : ℕ} (hmn : a + m ≤ n)
    (x y : X) : Dynamics.bowenDist f m (f^[a] x) (f^[a] y) ≤ Dynamics.bowenDist f n x y := by
  rcases m with _ | m'
  · rw [Dynamics.bowenDist_zero]; exact Dynamics.bowenDist_nonneg f n x y
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Dynamics.bowenDist_succ, Dynamics.bowenDist_succ]
    refine Finset.sup'_le _ _ fun r _ ↦ ?_
    let idx : Fin (n' + 1) := ⟨a + r.1, by omega⟩
    have hiter : dist (f^[r.1] (f^[a] x)) (f^[r.1] (f^[a] y)) =
        dist (f^[idx.1] x) (f^[idx.1] y) := by
      simp only [idx, ← Function.iterate_add_apply, add_comm r.1 a]
    rw [hiter]
    exact Finset.le_sup' (fun q : Fin (n' + 1) ↦ dist (f^[q.1] x) (f^[q.1] y))
      (Finset.mem_univ idx)

/-- Closed Bowen balls `Dynamics.bowenClosedBall f n x r` are closed for continuous `f`. -/
theorem isClosed_bowenClosedBall {f : X → X} (hf : Continuous f) (n : ℕ) (x : X)
    (r : ℝ) : IsClosed (Dynamics.bowenClosedBall f n x r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : Dynamics.bowenClosedBall f 0 x r = if 0 ≤ r then Set.univ else ∅ := by
      ext y; simp only [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_zero]
      split_ifs with hr <;> simp [hr]
    rw [huniv]; split_ifs <;> simp [isClosed_univ, isClosed_empty]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have heq : Dynamics.bowenClosedBall f (n' + 1) x r =
        ⋂ k : Fin (n' + 1), f^[k.1] ⁻¹' Metric.closedBall (f^[k.1] x) r := by
      ext y
      simp only [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_succ,
        Finset.sup'_le_iff, Finset.mem_univ, forall_const, mem_iInter, mem_preimage,
        Metric.mem_closedBall]
    rw [heq]
    exact isClosed_iInter fun k ↦ Metric.isClosed_closedBall.preimage (hf.iterate k.1)

private lemma exists_pos_bound_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {g : Y → ℝ} (hg : Continuous g) : ∃ M : ℝ, 0 < M ∧ ∀ x : Y, |g x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
  have hx := hC x (mem_univ x); rw [Real.norm_eq_abs] at hx; linarith [le_max_left C 0]

private lemma abs_birkhoffSum_le_mul_bound {Y : Type*} (f : Y → Y) {g : Y → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (n : ℕ) (x : Y) :
    |birkhoffSum f g n x| ≤ (n : ℝ) * M := by
  rcases n with _ | n'
  · simp [birkhoffSum]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (n' + 1), |g (f^[k] x)|
        ≤ ∑ _k ∈ Finset.range (n' + 1), M := Finset.sum_le_sum fun k _ ↦ hM _
      _ = ((n' + 1 : ℕ) : ℝ) * M := by simp

private lemma birkhoffSum_sub_const {Y : Type*} (f : Y → Y) (φ : Y → ℝ) (α : ℝ) (n : ℕ) (x : Y) :
    birkhoffSum f (fun y ↦ φ y - α) n x = birkhoffSum f φ n x - (n : ℝ) * α := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

private lemma birkhoffSum_split_add {Y : Type*} (f : Y → Y) (g : Y → ℝ) (a b : ℕ) (x : Y) :
    birkhoffSum f g (a + b) x = birkhoffSum f g a x + birkhoffSum f g b (f^[a] x) := by
  simp only [birkhoffSum, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Function.iterate_add_apply, add_comm k a]

end SpecGap

/-! ## Section 2: Stage-`k` Subblock Gluing and Lemma 3.8 -/

section StageGluing

/-- Start time $a_l = \sum_{i < l} \mathrm{len}_i + l m$ of the `l`-th subblock in a stage-`k`
specification gluing. -/
def moranSubblockStart {j : ℕ} (len : Fin j → ℕ) (m : ℕ) (l : Fin j) : ℕ :=
  (∑ i ∈ Finset.univ.filter (· < l), len i) + l.1 * m

lemma moranSubblockStart_def {j : ℕ} (len : Fin j → ℕ) (m : ℕ) :
    moranSubblockStart len m = fun l ↦ (∑ i ∈ Finset.univ.filter (· < l), len i) + l.1 * m := by
  funext l; unfold moranSubblockStart; rfl

/-- Evaluation of `moranSubblockStart`. -/
@[simp] theorem moranSubblockStart_apply {j : ℕ} (len : Fin j → ℕ) (m : ℕ) (l : Fin j) :
    moranSubblockStart len m l = (∑ i ∈ Finset.univ.filter (· < l), len i) + l.1 * m := by
  unfold moranSubblockStart; rfl

/-- Total horizon $n_k = \sum_{i=0}^{j-1} \mathrm{len}_i + (j - 1) m$ of a glued
stage-`k` block. -/
def moranStageLen {j : ℕ} (len : Fin j → ℕ) (m : ℕ) : ℕ :=
  (∑ i : Fin j, len i) + (j - 1) * m

lemma moranStageLen_def {j : ℕ} (len : Fin j → ℕ) (m : ℕ) :
    moranStageLen len m = (∑ i : Fin j, len i) + (j - 1) * m := by
  unfold moranStageLen; rfl

/-- Evaluation of `moranStageLen`. -/
@[simp] theorem moranStageLen_apply {j : ℕ} (len : Fin j → ℕ) (m : ℕ) :
    moranStageLen len m = (∑ i : Fin j, len i) + (j - 1) * m := by
  unfold moranStageLen; rfl

/-- Stage-`k` potential partition sum
$M_k = \sum_{x \in \mathcal{S}_k} \exp(S_{n_k} \psi(x) \log(1 / (5 \varepsilon_0)))$. -/
noncomputable def moranStagePartSum {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ)
    (S_k : Finset X) : ℝ :=
  ∑ x ∈ S_k, Real.exp (birkhoffSum f ψ n_k x * Real.log (1 / (5 * ε₀)))

lemma moranStagePartSum_def {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ) :
    moranStagePartSum f ψ ε₀ n_k =
      fun S_k ↦ ∑ x ∈ S_k, Real.exp (birkhoffSum f ψ n_k x * Real.log (1 / (5 * ε₀))) := by
  funext S_k; unfold moranStagePartSum; rfl

/-- Evaluation of `moranStagePartSum`. -/
@[simp] theorem moranStagePartSum_apply {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ)
    (S_k : Finset X) :
    moranStagePartSum f ψ ε₀ n_k S_k =
      ∑ x ∈ S_k, Real.exp (birkhoffSum f ψ n_k x * Real.log (1 / (5 * ε₀))) := by
  unfold moranStagePartSum; rfl

/-- When `S_k` is nonempty, `moranStagePartSum f ψ ε₀ n_k S_k` is strictly positive. -/
theorem moranStagePartSum_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ)
    {S_k : Finset X} (hS : S_k.Nonempty) : 0 < moranStagePartSum f ψ ε₀ n_k S_k := by
  rw [moranStagePartSum_apply]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS

private lemma moranSubblockStart_step {j : ℕ} (len : Fin j → ℕ) (m : ℕ) (l : Fin j)
    (hl : l.1 + 1 < j) :
    moranSubblockStart len m l + len l + m = moranSubblockStart len m ⟨l.1 + 1, hl⟩ := by
  let l' : Fin j := ⟨l.1 + 1, hl⟩
  have hflt : Finset.univ.filter (· < l') = insert l (Finset.univ.filter (· < l)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, l']
    omega
  have hnotMem : l ∉ Finset.univ.filter (· < l) := by simp
  rw [moranSubblockStart_apply, moranSubblockStart_apply, hflt, Finset.sum_insert hnotMem]
  change (∑ i ∈ Finset.univ.filter (· < l), len i) + l.1 * m + len l + m =
    len l + (∑ i ∈ Finset.univ.filter (· < l), len i) + (l.1 + 1) * m
  ring

private lemma moranSubblockStart_add_le_moranStageLen {j : ℕ} (len : Fin j → ℕ) (m : ℕ)
    (l : Fin j) : moranSubblockStart len m l + len l ≤ moranStageLen len m := by
  have hj : 1 ≤ j := Nat.one_le_of_lt l.2
  have hsub : insert l (Finset.univ.filter (· < l)) ⊆ Finset.univ := Finset.subset_univ _
  have hnotMem : l ∉ Finset.univ.filter (· < l) := by simp
  have hsum_le : (∑ i ∈ Finset.univ.filter (· < l), len i) + len l ≤ ∑ i : Fin j, len i := by
    rw [add_comm, ← Finset.sum_insert hnotMem]
    exact Finset.sum_le_sum_of_subset hsub
  have hm_le : l.1 * m ≤ (j - 1) * m := Nat.mul_le_mul_right m (by omega)
  simp only [moranSubblockStart_apply, moranStageLen_apply]
  omega

private lemma moranSubblockStart_castSucc {j : ℕ} (len : Fin (j + 1) → ℕ) (m : ℕ) (i : Fin j) :
    moranSubblockStart len m i.castSucc = moranSubblockStart (len ∘ Fin.castSucc) m i := by
  simp only [moranSubblockStart_apply, Fin.val_castSucc, Function.comp_apply]
  congr 1
  refine Finset.sum_bij (fun a ha ↦ ⟨a.1, lt_trans (Finset.mem_filter.mp ha).2 i.2⟩) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b hb
    refine ⟨b.castSucc, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc] at hb ⊢
    exact hb
  · intro a _; rfl

private lemma moranSubblockStart_last {j : ℕ} (hj : 0 < j) (len : Fin (j + 1) → ℕ) (m : ℕ) :
    moranSubblockStart len m (Fin.last j) = moranStageLen (len ∘ Fin.castSucc) m + m := by
  simp only [moranSubblockStart_apply, moranStageLen_apply, Fin.val_last, Function.comp_apply]
  have hsum : ∑ i ∈ Finset.univ.filter (· < Fin.last j), len i = ∑ i : Fin j, len i.castSucc := by
    refine Finset.sum_bij (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last b⟩,
        by ext; rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  have hmul : (j - 1) * m + m = j * m := by
    have : (j - 1) + 1 = j := by omega
    calc (j - 1) * m + m = ((j - 1) + 1) * m := by ring
      _ = j * m := by rw [this]
  omega

private lemma abs_birkhoffSum_moranStageLen_sub_sum_le {X : Type*} (f : X → X) {g : X → ℝ}
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ∀ {j : ℕ}, 0 < j → ∀ (len : Fin j → ℕ) (m : ℕ) (x : X),
      |birkhoffSum f g (moranStageLen len m) x -
          ∑ l : Fin j, birkhoffSum f g (len l) (f^[moranSubblockStart len m l] x)| ≤
        (((j - 1) * m : ℕ) : ℝ) * M
  | 0, hj, _, _, _ => absurd hj (lt_irrefl 0)
  | 1, _, len, m, x => by
    have hlen : moranStageLen len m = len 0 := by simp [moranStageLen_apply]
    have hst : moranSubblockStart len m 0 = 0 := by simp [moranSubblockStart_apply]
    rw [Fin.sum_univ_one, hlen, hst]; simp
  | j' + 2, _, len, m, x => by
    let j : ℕ := j' + 1
    have hj : 0 < j := Nat.succ_pos j'
    let len' : Fin j → ℕ := len ∘ Fin.castSucc
    let A : ℕ := moranStageLen len' m
    have hstage_eq : moranStageLen len m = (A + m) + len (Fin.last j) := by
      have hj_eq : j' + 2 = j + 1 := rfl
      have hlen_sum : ∑ i : Fin (j' + 2), len i =
          (∑ i : Fin j, len i.castSucc) + len (Fin.last j) := by
        simpa only [hj_eq] using Fin.sum_univ_castSucc len
      simp only [moranStageLen_apply, A, len', Function.comp_apply, hlen_sum]
      have hsub1 : (j' + 2) - 1 = j := by omega
      rw [hsub1]
      have hmul : (j - 1) * m + m = j * m := by
        have : (j - 1) + 1 = j := by omega
        calc (j - 1) * m + m = ((j - 1) + 1) * m := by ring
          _ = j * m := by rw [this]
      omega
    have hlast_st : moranSubblockStart len m (Fin.last j) = A + m :=
      moranSubblockStart_last hj len m
    have hsum_split :
        ∑ l : Fin (j + 1), birkhoffSum f g (len l) (f^[moranSubblockStart len m l] x) =
          (∑ i : Fin j, birkhoffSum f g (len' i) (f^[moranSubblockStart len' m i] x)) +
            birkhoffSum f g (len (Fin.last j)) (f^[A + m] x) := by
      rw [Fin.sum_univ_castSucc, hlast_st]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [moranSubblockStart_castSucc]; rfl
    have hbirk : birkhoffSum f g (moranStageLen len m) x =
        birkhoffSum f g A x + birkhoffSum f g m (f^[A] x) +
          birkhoffSum f g (len (Fin.last j)) (f^[A + m] x) := by
      rw [hstage_eq, birkhoffSum_split_add, birkhoffSum_split_add]
    have hdiff : birkhoffSum f g (moranStageLen len m) x -
          ∑ l : Fin (j + 1), birkhoffSum f g (len l) (f^[moranSubblockStart len m l] x) =
        (birkhoffSum f g A x -
          ∑ i : Fin j, birkhoffSum f g (len' i) (f^[moranSubblockStart len' m i] x)) +
          birkhoffSum f g m (f^[A] x) := by
      rw [hbirk, hsum_split]; ring
    change |birkhoffSum f g (moranStageLen len m) x -
        ∑ l : Fin (j + 1), birkhoffSum f g (len l) (f^[moranSubblockStart len m l] x)| ≤
      ((j * m : ℕ) : ℝ) * M
    rw [hdiff]
    have hih := abs_birkhoffSum_moranStageLen_sub_sum_le f hM hj len' m x
    have hgap_b := abs_birkhoffSum_le_mul_bound f hM m (f^[A] x)
    have hnat : (((j - 1) * m : ℕ) : ℝ) + (m : ℝ) = ((j * m : ℕ) : ℝ) := by
      norm_cast
      have : (j - 1) + 1 = j := by omega
      calc (j - 1) * m + m = ((j - 1) + 1) * m := by ring
        _ = j * m := by rw [this]
    calc |(birkhoffSum f g A x -
            ∑ i : Fin j, birkhoffSum f g (len' i) (f^[moranSubblockStart len' m i] x)) +
            birkhoffSum f g m (f^[A] x)|
        ≤ |birkhoffSum f g A x -
            ∑ i : Fin j, birkhoffSum f g (len' i) (f^[moranSubblockStart len' m i] x)| +
            |birkhoffSum f g m (f^[A] x)| := abs_add_le _ _
      _ ≤ (((j - 1) * m : ℕ) : ℝ) * M + (m : ℝ) * M := add_le_add hih hgap_b
      _ = ((j * m : ℕ) : ℝ) * M := by rw [← add_mul, hnat]

private lemma floor_mul_ge_sub_abs {q : ℝ} (hq : 0 ≤ q) (a : ℝ) :
    q * a - |a| ≤ (⌊q⌋₊ : ℝ) * a := by
  have h0 : 0 ≤ q - (⌊q⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hq)
  have h1 : q - (⌊q⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one q]
  have habs : |(q - (⌊q⌋₊ : ℝ)) * a| ≤ |a| := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg a) h1
  have hrew : (⌊q⌋₊ : ℝ) * a = q * a - (q - (⌊q⌋₊ : ℝ)) * a := by ring
  linarith [(abs_le.mp habs).2]

/-- **Single-Stage Ergodic Block Gluing**: given a finite ergodic convex
combination `(w, ν)` approximating `α` within `δ_k < γ / 4` and lower-bounding `C_rate` up to `δ_k`
via Katok lower scale entropies `h i` at scale `5 * ε₀ / 4` and threshold `γ / 4`, together with a
specification gap `m_k` at radius `ε₀ / 2 ^ (k + 6)` and any horizon threshold `N_min`, there exist
`nHat ≥ N_min`, subblock sets `S_sub`, and a glued finite set `S_k` at horizon
`n_k = moranStageLen (fun i ↦ ⌊w i * nHat⌋₊) m_k` satisfying strict `9 * ε₀ / 8`-separation, exact
product cardinality, the Birkhoff `φ`-average bound, and both the unglued product and glued
`moranStagePartSum` exponential lower bounds. -/
theorem exists_moran_stage_glued_finset
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {α ε₀ γ δ_k C_rate : ℝ} (hε₀ : 0 < ε₀) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hδ_pos : 0 < δ_k) (hδ_lt : δ_k < γ / 4) (k m_k : ℕ)
    (hgap : IsSpecGap f (ε₀ / 2 ^ (k + 6)) m_k)
    {j : ℕ} (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure X)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hErg : ∀ i, Ergodic f (ν i : Measure X))
    (hφ_approx : |(∑ i, w i * ∫ y, φ y ∂(ν i : Measure X)) - α| < δ_k)
    (h : Fin j → ℝ)
    (hh : ∀ i, ENNReal.ofReal (h i) ≤
      MeasureTheory.katokLowerScaleEntropy (ν i : Measure X) f (5 * ε₀ / 4)
        (ENNReal.ofReal (γ / 4)))
    (hC : C_rate ≤
      (∑ i, w i * (h i + Real.log (1 / (5 * ε₀)) * ∫ y, ψ y ∂(ν i : Measure X))) + δ_k)
    (N_min : ℕ) :
    ∃ (nHat : ℕ) (S_sub : Fin j → Finset X) (S_k : Finset X),
      let len : Fin j → ℕ := fun i ↦ ⌊w i * (nHat : ℝ)⌋₊
      let n_k : ℕ := moranStageLen len m_k
      (N_min ≤ nHat ∧ 1 ≤ n_k ∧ S_k.Nonempty ∧ ∀ i, 1 ≤ len i) ∧
      (∀ x ∈ S_k, ∀ y ∈ S_k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f n_k x y) ∧
      S_k.card = (∏ i : Fin j, (S_sub i).card) ∧
      (∀ x ∈ S_k,
        |birkhoffAverage ℝ f φ n_k x - α| <
          2 * δ_k + potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
      Real.exp ((n_k : ℝ) * (C_rate - 4 * γ)) ≤
        (∏ i : Fin j,
          ∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * Real.log (1 / (5 * ε₀)))) ∧
      Real.exp ((n_k : ℝ) *
          (C_rate - 3 * γ -
            potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))|)) ≤
        moranStagePartSum f ψ ε₀ n_k S_k ∧
      Real.exp ((n_k : ℝ) *
          (C_rate - 4 * γ -
            potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |Real.log (1 / (5 * ε₀))|)) ≤
        moranStagePartSum f ψ ε₀ n_k S_k := by
  classical
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    subst hj_eq; simp at hw_sum
  obtain ⟨M_φ, hMφ_pos, hMφ⟩ := exists_pos_bound_continuous hφ
  obtain ⟨M_ψ, hMψ_pos, hMψ⟩ := exists_pos_bound_continuous hψ
  let β : ℝ := Real.log (1 / (5 * ε₀))
  let a : Fin j → ℝ := fun i ↦ h i + β * ∫ y, ψ y ∂(ν i : Measure X) - γ / 2
  let E₁ : ℝ := (∑ i : Fin j, |a i|) + ((j : ℝ) + (j : ℝ) * (m_k : ℝ)) * |C_rate - 3 * γ / 4|
  let E₂ : ℝ := (((j - 1) * m_k : ℕ) : ℝ) * M_ψ * |β|
  let M_g : ℝ := M_φ + |α|
  let E₃ : ℝ := (j : ℝ) * δ_k + (j : ℝ) * M_g + (((j - 1) * m_k : ℕ) : ℝ) * M_g
  let N_req : ℕ := max N_min
    (j + 1 + ⌈4 * E₁ / γ⌉₊ + ⌈E₂ / γ⌉₊ + ⌈E₃ * ((k : ℝ) + 1)⌉₊)
  have hγ4 : γ / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨nHat, S_sub, hnHat_ge, hlen_pos, hsub⟩ :=
    exists_ergodic_sep_finset_pot_ge hf ν hErg w hw_pos hφ hψ hε₀ hδ_pos hγ4 N_req h hh
  let len : Fin j → ℕ := fun i ↦ ⌊w i * (nHat : ℝ)⌋₊
  let n_k : ℕ := moranStageLen len m_k
  have hnHat_req : j + 1 + ⌈4 * E₁ / γ⌉₊ + ⌈E₂ / γ⌉₊ + ⌈E₃ * ((k : ℝ) + 1)⌉₊ ≤ nHat :=
    (le_max_right _ _).trans hnHat_ge
  have hsum_len_gt : (nHat : ℝ) - (j : ℝ) < ∑ i : Fin j, (len i : ℝ) := by
    have hlt : ∀ i : Fin j, w i * (nHat : ℝ) - 1 < (len i : ℝ) := fun i ↦ by
      linarith [Nat.lt_floor_add_one (w i * (nHat : ℝ))]
    calc (nHat : ℝ) - (j : ℝ)
        = (∑ i : Fin j, w i) * (nHat : ℝ) - ∑ _i : Fin j, (1 : ℝ) := by simp [hw_sum]
      _ = ∑ i : Fin j, (w i * (nHat : ℝ) - 1) := by
          rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ < ∑ i : Fin j, (len i : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hj_pos⟩⟩)
            fun i _ ↦ hlt i
  have hsum_len_le : ∑ i : Fin j, (len i : ℝ) ≤ (nHat : ℝ) := by
    calc ∑ i : Fin j, (len i : ℝ)
        ≤ ∑ i : Fin j, w i * (nHat : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Nat.floor_le (by positivity [(hw_pos i).le])
      _ = (nHat : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hnk_cast : (n_k : ℝ) = (∑ i : Fin j, (len i : ℝ)) + (((j - 1) * m_k : ℕ) : ℝ) := by
    simp [n_k, moranStageLen_apply]
  have hsum_len_le_nk : ∑ l : Fin j, (len l : ℝ) ≤ (n_k : ℝ) := by
    have hnn : (0 : ℝ) ≤ (((j - 1) * m_k : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hnk_cast]; linarith
  have hnk_gt_sub : (nHat : ℝ) - (j : ℝ) < (n_k : ℝ) := by
    have hnn : (0 : ℝ) ≤ (((j - 1) * m_k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hnk_pos_nat : 1 ≤ n_k := by
    have hj1 : j + 1 ≤ nHat := by omega
    have hpos_r : (0 : ℝ) < (n_k : ℝ) := by
      have : (j : ℝ) + 1 ≤ (nHat : ℝ) := by exact_mod_cast hj1
      linarith
    exact_mod_cast hpos_r
  have hnk_pos : (0 : ℝ) < (n_k : ℝ) := Nat.cast_pos.mpr hnk_pos_nat
  have hnHat_sub_nk_abs : |(nHat : ℝ) - (n_k : ℝ)| ≤ (j : ℝ) + (j : ℝ) * (m_k : ℝ) := by
    have hgap_le : (((j - 1) * m_k : ℕ) : ℝ) ≤ (j : ℝ) * (m_k : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right m_k (Nat.sub_le j 1)
    rw [abs_le]; constructor <;> linarith
  let st : Fin j → ℕ := moranSubblockStart len m_k
  let en : Fin j → ℕ := fun l ↦ st l + len l
  have hst_lt_en : ∀ l : Fin j, st l < en l := fun l ↦ by
    have := hlen_pos l; dsimp only [en, len] at *; omega
  have hsep_ivl : ∀ (l : ℕ) (hl : l + 1 < j),
      en ⟨l, Nat.lt_of_succ_lt hl⟩ + m_k ≤ st ⟨l + 1, hl⟩ := fun l hl ↦
    (moranSubblockStart_step len m_k ⟨l, Nat.lt_of_succ_lt hl⟩ hl).le
  have hex_glue : ∀ u : (∀ i : Fin j, S_sub i),
      ∃ x : X, ∀ l : Fin j,
        Dynamics.bowenDist f (len l) (f^[st l] x) (u l : X) < ε₀ / 2 ^ (k + 6) := fun u ↦ by
    obtain ⟨x, hx⟩ :=
      isSpecGap_iff.mp hgap j hj_pos (fun l ↦ (u l : X)) st en hst_lt_en hsep_ivl
    refine ⟨x, fun l ↦ ?_⟩
    simpa [en] using hx l
  let glue : (∀ i : Fin j, S_sub i) → X := fun u ↦ (hex_glue u).choose
  have hglue_dist : ∀ (u : ∀ i : Fin j, S_sub i) (l : Fin j),
      Dynamics.bowenDist f (len l) (f^[st l] (glue u)) (u l : X) < ε₀ / 2 ^ (k + 6) :=
    fun u l ↦ (hex_glue u).choose_spec l
  have hglue_sep : ∀ u₁ u₂ : (∀ i : Fin j, S_sub i), u₁ ≠ u₂ →
      9 * ε₀ / 8 < Dynamics.bowenDist f n_k (glue u₁) (glue u₂) := fun u₁ u₂ hne ↦ by
    obtain ⟨l, hl_ne⟩ : ∃ l : Fin j, u₁ l ≠ u₂ l := by
      by_contra! hall; exact hne (funext hall)
    have hval_ne : (u₁ l : X) ≠ (u₂ l : X) := Subtype.coe_ne_coe.mpr hl_ne
    have hsep_l := (Dynamics.isMetricSeparated_iff_bowenDist (hlen_pos l)).mp (hsub l).2.1
    have h54 : 5 * ε₀ / 4 ≤ Dynamics.bowenDist f (len l) (u₁ l : X) (u₂ l : X) :=
      hsep_l.2 (u₁ l).2 (u₂ l).2 hval_ne
    have hd1 := hglue_dist u₁ l
    have hd2 := hglue_dist u₂ l
    have htri1 :=
      Dynamics.bowenDist_triangle f (len l) (u₁ l : X) (f^[st l] (glue u₁)) (u₂ l : X)
    have htri2 := Dynamics.bowenDist_triangle f (len l) (f^[st l] (glue u₁))
      (f^[st l] (glue u₂)) (u₂ l : X)
    rw [Dynamics.bowenDist_comm f (len l) (u₁ l : X) (f^[st l] (glue u₁))] at htri1
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 6) := by
      have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (k + 6) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have heps_le : ε₀ / 2 ^ (k + 6) ≤ ε₀ / 16 :=
      div_le_div_of_nonneg_left hε₀.le (by positivity) hpow
    have hle_nk : Dynamics.bowenDist f (len l) (f^[st l] (glue u₁)) (f^[st l] (glue u₂)) ≤
        Dynamics.bowenDist f n_k (glue u₁) (glue u₂) :=
      bowenDist_iterate_le_of_add_le f (moranSubblockStart_add_le_moranStageLen len m_k l) _ _
    linarith
  have hglue_inj : Function.Injective glue := fun u₁ u₂ heq ↦ by
    by_contra hne
    have hlt := hglue_sep u₁ u₂ hne
    rw [heq, Dynamics.bowenDist_self] at hlt
    linarith
  let S_k : Finset X := Finset.univ.image glue
  have hSk_ne : S_k.Nonempty := by
    have : Nonempty (∀ i : Fin j, S_sub i) := ⟨fun i ↦ ⟨(hsub i).1.choose, (hsub i).1.choose_spec⟩⟩
    exact Finset.univ_nonempty.image glue
  have hSk_card : S_k.card = ∏ i : Fin j, (S_sub i).card := by
    rw [Finset.card_image_of_injective _ hglue_inj, Finset.card_univ, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe (S_sub i)
  have hSk_sep : ∀ x ∈ S_k, ∀ y ∈ S_k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f n_k x y := by
    intro x hx y hy hxy
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hy
    exact hglue_sep u₁ u₂ fun h ↦ hxy (congrArg glue h)
  have hSk_birk : ∀ x ∈ S_k,
      |birkhoffAverage ℝ f φ n_k x - α| <
        2 * δ_k + potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1) := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    let gφ : X → ℝ := fun y ↦ φ y - α
    have hgφ_le : ∀ y : X, |gφ y| ≤ M_g := fun y ↦
      (abs_sub (φ y) α).trans (add_le_add (hMφ y) le_rfl)
    have hgap_err :=
      abs_birkhoffSum_moranStageLen_sub_sum_le f hgφ_le hj_pos len m_k (glue u)
    have hA : ∑ l : Fin j,
          |birkhoffSum f φ (len l) (f^[st l] (glue u)) - birkhoffSum f φ (len l) (u l : X)| ≤
        (n_k : ℝ) * potentialOsc φ (ε₀ / 2 ^ (k + 6)) := by
      calc ∑ l : Fin j,
            |birkhoffSum f φ (len l) (f^[st l] (glue u)) - birkhoffSum f φ (len l) (u l : X)|
          ≤ ∑ l : Fin j, (len l : ℝ) * potentialOsc φ (ε₀ / 2 ^ (k + 6)) :=
            Finset.sum_le_sum fun l _ ↦ abs_birkhoffSum_sub_le_potentialOsc hφ
              ((Dynamics.mem_bowenBall_iff_bowenDist_lt (hlen_pos l)).mpr (hglue_dist u l))
        _ = (∑ l : Fin j, (len l : ℝ)) * potentialOsc φ (ε₀ / 2 ^ (k + 6)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (n_k : ℝ) * potentialOsc φ (ε₀ / 2 ^ (k + 6)) :=
            mul_le_mul_of_nonneg_right hsum_len_le_nk (potentialOsc_nonneg _ _)
    have hB : ∑ l : Fin j,
          |birkhoffSum f φ (len l) (u l : X) - (len l : ℝ) * ∫ y, φ y ∂(ν l : Measure X)| ≤
        (n_k : ℝ) * δ_k := by
      calc ∑ l : Fin j,
            |birkhoffSum f φ (len l) (u l : X) - (len l : ℝ) * ∫ y, φ y ∂(ν l : Measure X)|
          ≤ ∑ l : Fin j, (len l : ℝ) * δ_k := Finset.sum_le_sum fun l _ ↦ by
            have havg := ((hsub l).2.2.1 (u l : X) (u l).2).le
            have hlp : (0 : ℝ) < (len l : ℝ) := Nat.cast_pos.mpr (hlen_pos l)
            have hmul := mul_le_mul_of_nonneg_left havg hlp.le
            have hrew : (len l : ℝ) * |birkhoffAverage ℝ f φ (len l) (u l : X) -
                ∫ y, φ y ∂(ν l : Measure X)| =
              |birkhoffSum f φ (len l) (u l : X) -
                (len l : ℝ) * ∫ y, φ y ∂(ν l : Measure X)| := by
              rw [← abs_of_pos hlp, ← abs_mul]
              congr 1
              simp [birkhoffAverage, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hlp.ne']
            linarith
        _ = (∑ l : Fin j, (len l : ℝ)) * δ_k := (Finset.sum_mul _ _ _).symm
        _ ≤ (n_k : ℝ) * δ_k := mul_le_mul_of_nonneg_right hsum_len_le_nk hδ_pos.le
    have hC_int : |∑ l : Fin j, (len l : ℝ) * (∫ y, φ y ∂(ν l : Measure X) - α)| ≤
        (n_k : ℝ) * δ_k + (j : ℝ) * δ_k + (j : ℝ) * M_g := by
      have hid : ∑ l : Fin j, (len l : ℝ) * (∫ y, φ y ∂(ν l : Measure X) - α) =
          (nHat : ℝ) * ((∑ l : Fin j, w l * ∫ y, φ y ∂(ν l : Measure X)) - α) -
            ∑ l : Fin j, (w l * (nHat : ℝ) - (len l : ℝ)) *
              (∫ y, φ y ∂(ν l : Measure X) - α) := by
        have h1 : (nHat : ℝ) * ((∑ l : Fin j, w l * ∫ y, φ y ∂(ν l : Measure X)) - α) =
            ∑ l : Fin j, w l * (nHat : ℝ) * (∫ y, φ y ∂(ν l : Measure X) - α) := by
          have hα : α = ∑ l : Fin j, w l * α := by rw [← Finset.sum_mul, hw_sum, one_mul]
          conv_lhs => rw [hα, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        rw [h1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hterm1 : |(nHat : ℝ) * ((∑ l : Fin j, w l * ∫ y, φ y ∂(ν l : Measure X)) - α)| ≤
          (n_k : ℝ) * δ_k + (j : ℝ) * δ_k := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg nHat)]
        calc (nHat : ℝ) * |(∑ l : Fin j, w l * ∫ y, φ y ∂(ν l : Measure X)) - α|
            ≤ (nHat : ℝ) * δ_k := mul_le_mul_of_nonneg_left hφ_approx.le (Nat.cast_nonneg _)
          _ ≤ ((n_k : ℝ) + (j : ℝ)) * δ_k :=
              mul_le_mul_of_nonneg_right (by linarith [hnk_gt_sub]) hδ_pos.le
          _ = (n_k : ℝ) * δ_k + (j : ℝ) * δ_k := by ring
      have hterm2 : |∑ l : Fin j, (w l * (nHat : ℝ) - (len l : ℝ)) *
            (∫ y, φ y ∂(ν l : Measure X) - α)| ≤ (j : ℝ) * M_g := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l : Fin j, |(w l * (nHat : ℝ) - (len l : ℝ)) *
              (∫ y, φ y ∂(ν l : Measure X) - α)|
            ≤ ∑ _l : Fin j, M_g := Finset.sum_le_sum fun l _ ↦ by
              have h0 : 0 ≤ w l * (nHat : ℝ) - (len l : ℝ) :=
                sub_nonneg.mpr (Nat.floor_le (by positivity [(hw_pos l).le]))
              have h1 : w l * (nHat : ℝ) - (len l : ℝ) ≤ 1 := by
                linarith [Nat.lt_floor_add_one (w l * (nHat : ℝ))]
              have hint_le : |∫ y, φ y ∂(ν l : Measure X) - α| ≤ M_g := by
                refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
                have hφ_int : Integrable φ (ν l : Measure X) :=
                  Integrable.of_bound hφ.measurable.aestronglyMeasurable M_φ
                    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hMφ y)
                exact abs_integral_le_integral_abs.trans
                  ((integral_mono hφ_int.abs (integrable_const M_φ) hMφ).trans_eq
                    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
              rw [abs_mul, abs_of_nonneg h0]
              exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hint_le
          _ = (j : ℝ) * M_g := by simp
      rw [hid]
      exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    have hsum_gφ : |∑ l : Fin j, birkhoffSum f gφ (len l) (f^[st l] (glue u))| ≤
        (n_k : ℝ) * potentialOsc φ (ε₀ / 2 ^ (k + 6)) + 2 * (n_k : ℝ) * δ_k +
          (j : ℝ) * δ_k + (j : ℝ) * M_g := by
      have hsplit : ∑ l : Fin j, birkhoffSum f gφ (len l) (f^[st l] (glue u)) =
          (∑ l : Fin j,
            (birkhoffSum f φ (len l) (f^[st l] (glue u)) - birkhoffSum f φ (len l) (u l : X))) +
          (∑ l : Fin j,
            (birkhoffSum f φ (len l) (u l : X) - (len l : ℝ) * ∫ y, φ y ∂(ν l : Measure X))) +
          ∑ l : Fin j, (len l : ℝ) * (∫ y, φ y ∂(ν l : Measure X) - α) := by
        simp only [gφ, birkhoffSum_sub_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsplit]
      have hab_tri :
          |(∑ l : Fin j,
              (birkhoffSum f φ (len l) (f^[st l] (glue u)) - birkhoffSum f φ (len l) (u l : X))) +
            (∑ l : Fin j,
              (birkhoffSum f φ (len l) (u l : X) - (len l : ℝ) * ∫ y, φ y ∂(ν l : Measure X))) +
            ∑ l : Fin j, (len l : ℝ) * (∫ y, φ y ∂(ν l : Measure X) - α)| ≤
          ∑ l : Fin j,
            |birkhoffSum f φ (len l) (f^[st l] (glue u)) - birkhoffSum f φ (len l) (u l : X)| +
          ∑ l : Fin j,
            |birkhoffSum f φ (len l) (u l : X) - (len l : ℝ) * ∫ y, φ y ∂(ν l : Measure X)| +
          |∑ l : Fin j, (len l : ℝ) * (∫ y, φ y ∂(ν l : Measure X) - α)| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))) le_rfl)
      linarith
    have htot_sum : |birkhoffSum f φ n_k (glue u) - (n_k : ℝ) * α| ≤
        (n_k : ℝ) * (2 * δ_k + potentialOsc φ (ε₀ / 2 ^ (k + 6))) + E₃ := by
      rw [← birkhoffSum_sub_const]
      have htri : |birkhoffSum f gφ n_k (glue u)| ≤
          |birkhoffSum f gφ n_k (glue u) -
            ∑ l : Fin j, birkhoffSum f gφ (len l) (f^[st l] (glue u))| +
          |∑ l : Fin j, birkhoffSum f gφ (len l) (f^[st l] (glue u))| := by
        simpa using abs_add_le
          (birkhoffSum f gφ n_k (glue u) -
            ∑ l : Fin j, birkhoffSum f gφ (len l) (f^[st l] (glue u)))
          (∑ l : Fin j, birkhoffSum f gφ (len l) (f^[st l] (glue u)))
      dsimp only [E₃]; linarith
    have hE₃_lt : E₃ < (n_k : ℝ) * (1 / ((k : ℝ) + 1)) := by
      have hceil : E₃ * ((k : ℝ) + 1) ≤ (⌈E₃ * ((k : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : j + 1 + ⌈E₃ * ((k : ℝ) + 1)⌉₊ ≤ nHat := by omega
      have hnat_le : (j : ℝ) + 1 + (⌈E₃ * ((k : ℝ) + 1)⌉₊ : ℝ) ≤ (nHat : ℝ) := by
        exact_mod_cast hnat
      have hlt_nk : E₃ * ((k : ℝ) + 1) < (n_k : ℝ) := by linarith [hnk_gt_sub]
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      exact hlt_nk
    have havg_eq : birkhoffAverage ℝ f φ n_k (glue u) - α =
        (birkhoffSum f φ n_k (glue u) - (n_k : ℝ) * α) / (n_k : ℝ) := by
      simp [birkhoffAverage, smul_eq_mul, sub_div, inv_mul_eq_div,
        mul_div_cancel_left₀ _ hnk_pos.ne']
    rw [havg_eq, abs_div, abs_of_pos hnk_pos, div_lt_iff₀ hnk_pos]
    linarith
  have hsum_ai_ge : (n_k : ℝ) * (C_rate - γ) ≤ ∑ i : Fin j, (len i : ℝ) * a i := by
    have hfl : ∑ i : Fin j, (w i * (nHat : ℝ) * a i - |a i|) ≤ ∑ i : Fin j, (len i : ℝ) * a i :=
      Finset.sum_le_sum fun i _ ↦ floor_mul_ge_sub_abs (by positivity [(hw_pos i).le]) (a i)
    have hwa_ge : C_rate - 3 * γ / 4 ≤ ∑ i : Fin j, w i * a i := by
      have hrew : ∑ i : Fin j, w i * a i =
          (∑ i : Fin j, w i * (h i + β * ∫ y, ψ y ∂(ν i : Measure X))) - γ / 2 := by
        simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      linarith
    have h1 : (nHat : ℝ) * (C_rate - 3 * γ / 4) - ∑ i : Fin j, |a i| ≤
        ∑ i : Fin j, (len i : ℝ) * a i := by
      have hrew : ∑ i : Fin j, (w i * (nHat : ℝ) * a i - |a i|) =
          (nHat : ℝ) * (∑ i : Fin j, w i * a i) - ∑ i : Fin j, |a i| := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [mul_le_mul_of_nonneg_left hwa_ge (Nat.cast_nonneg nHat)]
    have h2 : |(nHat : ℝ) * (C_rate - 3 * γ / 4) - (n_k : ℝ) * (C_rate - 3 * γ / 4)| ≤
        ((j : ℝ) + (j : ℝ) * (m_k : ℝ)) * |C_rate - 3 * γ / 4| := by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hnHat_sub_nk_abs (abs_nonneg _)
    have hE₁_le : E₁ ≤ (γ / 4) * (n_k : ℝ) := by
      have hle_ceil : 4 * E₁ / γ ≤ (⌈4 * E₁ / γ⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : j + ⌈4 * E₁ / γ⌉₊ ≤ nHat := by omega
      have hnat_le : (j : ℝ) + (⌈4 * E₁ / γ⌉₊ : ℝ) ≤ (nHat : ℝ) := by exact_mod_cast hnat
      have hdiv_le : 4 * E₁ / γ ≤ (n_k : ℝ) := by linarith [hnk_gt_sub]
      have hmul := (div_le_iff₀ hγ.1).mp hdiv_le
      linarith
    dsimp only [E₁] at hE₁_le
    linarith [(abs_le.mp h2).1]
  have hprod_ge_one : Real.exp ((n_k : ℝ) * (C_rate - γ)) ≤
      ∏ i : Fin j, ∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * β) := by
    calc Real.exp ((n_k : ℝ) * (C_rate - γ))
        ≤ Real.exp (∑ i : Fin j, (len i : ℝ) * a i) := Real.exp_le_exp.mpr hsum_ai_ge
      _ = ∏ i : Fin j, Real.exp ((len i : ℝ) * a i) := Real.exp_sum Finset.univ _
      _ ≤ ∏ i : Fin j, ∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * β) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun i _ ↦ by
            have hsub_i := (hsub i).2.2.2
            simpa only [a, β, show 2 * (γ / 4) = γ / 2 by ring] using hsub_i
  have hprod_ge : Real.exp ((n_k : ℝ) * (C_rate - 4 * γ)) ≤
      ∏ i : Fin j, ∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * β) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hγ.1]) hnk_pos.le)).trans
      hprod_ge_one
  have hE₂_le : E₂ ≤ γ * (n_k : ℝ) := by
    have hle_ceil : E₂ / γ ≤ (⌈E₂ / γ⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : j + ⌈E₂ / γ⌉₊ ≤ nHat := by omega
    have hnat_le : (j : ℝ) + (⌈E₂ / γ⌉₊ : ℝ) ≤ (nHat : ℝ) := by exact_mod_cast hnat
    have hdiv_le : E₂ / γ ≤ (n_k : ℝ) := by linarith [hnk_gt_sub]
    linarith [(div_le_iff₀ hγ.1).mp hdiv_le]
  have hword_pot : ∀ u : (∀ i : Fin j, S_sub i),
      (∑ i : Fin j, birkhoffSum f ψ (len i) (u i : X) * β) -
        (n_k : ℝ) * (potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β| + γ) ≤
      birkhoffSum f ψ n_k (glue u) * β := fun u ↦ by
    have hgap_ψ := abs_birkhoffSum_moranStageLen_sub_sum_le f hMψ hj_pos len m_k (glue u)
    have hosc_ψ : ∑ l : Fin j,
          |birkhoffSum f ψ (len l) (f^[st l] (glue u)) - birkhoffSum f ψ (len l) (u l : X)| ≤
        (n_k : ℝ) * potentialOsc ψ (ε₀ / 2 ^ (k + 6)) := by
      calc ∑ l : Fin j,
            |birkhoffSum f ψ (len l) (f^[st l] (glue u)) - birkhoffSum f ψ (len l) (u l : X)|
          ≤ ∑ l : Fin j, (len l : ℝ) * potentialOsc ψ (ε₀ / 2 ^ (k + 6)) :=
            Finset.sum_le_sum fun l _ ↦ abs_birkhoffSum_sub_le_potentialOsc hψ
              ((Dynamics.mem_bowenBall_iff_bowenDist_lt (hlen_pos l)).mpr (hglue_dist u l))
        _ = (∑ l : Fin j, (len l : ℝ)) * potentialOsc ψ (ε₀ / 2 ^ (k + 6)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (n_k : ℝ) * potentialOsc ψ (ε₀ / 2 ^ (k + 6)) :=
            mul_le_mul_of_nonneg_right hsum_len_le_nk (potentialOsc_nonneg _ _)
    have hdiff_ψ : |birkhoffSum f ψ n_k (glue u) -
          ∑ l : Fin j, birkhoffSum f ψ (len l) (u l : X)| ≤
        (n_k : ℝ) * potentialOsc ψ (ε₀ / 2 ^ (k + 6)) + (((j - 1) * m_k : ℕ) : ℝ) * M_ψ := by
      have h1 : birkhoffSum f ψ n_k (glue u) - ∑ l : Fin j, birkhoffSum f ψ (len l) (u l : X) =
          (birkhoffSum f ψ n_k (glue u) -
            ∑ l : Fin j, birkhoffSum f ψ (len l) (f^[st l] (glue u))) +
          ∑ l : Fin j,
            (birkhoffSum f ψ (len l) (f^[st l] (glue u)) -
              birkhoffSum f ψ (len l) (u l : X)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h1]
      have htri := abs_add_le
        (birkhoffSum f ψ n_k (glue u) - ∑ l : Fin j, birkhoffSum f ψ (len l) (f^[st l] (glue u)))
        (∑ l : Fin j, (birkhoffSum f ψ (len l) (f^[st l] (glue u)) -
          birkhoffSum f ψ (len l) (u l : X)))
      have hsum_abs := (Finset.abs_sum_le_sum_abs
        (fun l ↦ birkhoffSum f ψ (len l) (f^[st l] (glue u)) - birkhoffSum f ψ (len l) (u l : X))
        Finset.univ).trans hosc_ψ
      linarith
    have hmul_β : |(birkhoffSum f ψ n_k (glue u) -
          ∑ l : Fin j, birkhoffSum f ψ (len l) (u l : X)) * β| ≤
        (n_k : ℝ) * (potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β| + γ) := by
      rw [abs_mul]
      calc |birkhoffSum f ψ n_k (glue u) - ∑ l : Fin j, birkhoffSum f ψ (len l) (u l : X)| * |β|
          ≤ ((n_k : ℝ) * potentialOsc ψ (ε₀ / 2 ^ (k + 6)) +
              (((j - 1) * m_k : ℕ) : ℝ) * M_ψ) * |β| :=
            mul_le_mul_of_nonneg_right hdiff_ψ (abs_nonneg β)
        _ = (n_k : ℝ) * (potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β|) + E₂ := by dsimp [E₂]; ring
        _ ≤ (n_k : ℝ) * (potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β|) + γ * (n_k : ℝ) :=
            add_le_add le_rfl hE₂_le
        _ = (n_k : ℝ) * (potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β| + γ) := by ring
    rw [sub_mul, Finset.sum_mul] at hmul_β
    linarith [(abs_le.mp hmul_β).1]
  have hglued_three : Real.exp ((n_k : ℝ) *
        (C_rate - 3 * γ - potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β|)) ≤
      moranStagePartSum f ψ ε₀ n_k S_k := by
    let fac : ℝ := Real.exp (-(n_k : ℝ) * (potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β| + γ))
    have hprod_rewrite :
        (∏ i : Fin j, ∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * β)) =
          ∑ u : (∀ i : Fin j, S_sub i),
            Real.exp (∑ i : Fin j, birkhoffSum f ψ (len i) (u i : X) * β) := by
      have hcoe : ∀ i : Fin j,
          (∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * β)) =
            ∑ y : S_sub i, Real.exp (birkhoffSum f ψ (len i) (y : X) * β) :=
        fun i ↦ (Finset.sum_coe_sort (S_sub i) _).symm
      simp_rw [hcoe, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (Real.exp_sum Finset.univ _).symm
    calc Real.exp ((n_k : ℝ) * (C_rate - 3 * γ - potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β|))
        ≤ Real.exp ((n_k : ℝ) * (C_rate - 2 * γ - potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β|)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hγ.1]) hnk_pos.le)
      _ = fac * Real.exp ((n_k : ℝ) * (C_rate - γ)) := by
          dsimp only [fac]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ fac * ∏ i : Fin j, ∑ y ∈ S_sub i, Real.exp (birkhoffSum f ψ (len i) y * β) :=
          mul_le_mul_of_nonneg_left hprod_ge_one (Real.exp_nonneg _)
      _ = ∑ u : (∀ i : Fin j, S_sub i),
            fac * Real.exp (∑ i : Fin j, birkhoffSum f ψ (len i) (u i : X) * β) := by
          rw [hprod_rewrite, Finset.mul_sum]
      _ ≤ ∑ u : (∀ i : Fin j, S_sub i), Real.exp (birkhoffSum f ψ n_k (glue u) * β) :=
          Finset.sum_le_sum fun u _ ↦ by
            dsimp only [fac]
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            linarith [hword_pot u]
      _ = moranStagePartSum f ψ ε₀ n_k S_k := by
          rw [moranStagePartSum_apply]
          have himg : ∑ x ∈ S_k, Real.exp (birkhoffSum f ψ n_k x * β) =
              ∑ u ∈ Finset.univ, Real.exp (birkhoffSum f ψ n_k (glue u) * β) :=
            Finset.sum_image (fun _ _ _ _ h ↦ hglue_inj h)
          exact himg.symm
  have hglued_four : Real.exp ((n_k : ℝ) *
        (C_rate - 4 * γ - potentialOsc ψ (ε₀ / 2 ^ (k + 6)) * |β|)) ≤
      moranStagePartSum f ψ ε₀ n_k S_k :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hγ.1]) hnk_pos.le)).trans
      hglued_three
  exact ⟨nHat, S_sub, S_k, ⟨(le_max_left _ _).trans hnHat_ge, hnk_pos_nat, hSk_ne, hlen_pos⟩,
    hSk_sep, hSk_card, hSk_birk, hprod_ge, hglued_three, hglued_four⟩

end StageGluing

end Papers.arxiv_2407_15027
