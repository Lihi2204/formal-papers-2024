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

public import Papers.arxiv_2411_08295.AlternatingProjections

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Alternating Projection Remarks, Recursive Simulation, and Convergence Rate

Continuation of Section 4 of Choi–Hird–Wang (`arXiv:2411.08295`), establishing extreme-case
characterizations of $R_\infty$, the pairwise commuting involution special case (including a
counterexample to the stated product-set identity), the Section 4.1 recursive
simulation formula, and the Section 4.2 Friedrichs-angle convergence rate via Deutsch's
alternating projection bound. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08295.altProjLimit_eq_self_iff`,
  `Papers.arxiv_2411_08295.altProjLimit_eq_stationaryProj_iff`:
  worst-case ($R_\infty = P$) and ideal-case ($R_\infty = \Pi$) characterizations.
* `Papers.arxiv_2411_08295.matListProd`,
  `Papers.arxiv_2411_08295.commuting_prod_isIsometricInvolution`,
  `Papers.arxiv_2411_08295.altProjSeq_eq_of_commute`,
  `Papers.arxiv_2411_08295.not_commuting_commonPiQSelfAdjoint_eq_prod`:
  pairwise commuting involutions and product-set counterexample.
* `Papers.arxiv_2411_08295.altProjWordPerm`,
  `Papers.arxiv_2411_08295.altProjSeq_eq_avg_permMatrix`,
  `Papers.arxiv_2411_08295.altProjSeq_apply_eq_avg_wordPerm`:
  Section 4.1 recursive random-permutation simulation formula.
* `Papers.arxiv_2411_08295.frobOrthogonal`,
  `Papers.arxiv_2411_08295.frobSubspaceCosine`,
  `Papers.arxiv_2411_08295.altProjAngleCosine`,
  `Papers.arxiv_2411_08295.altProjRate`,
  `Papers.arxiv_2411_08295.weightedFrobeniusNormSq_altProjSeq_cycle_le`,
  `Papers.arxiv_2411_08295.weightedFrobeniusNormSq_le_card_of_reversible`,
  `Papers.arxiv_2411_08295.weightedFrobeniusNormSq_altProjSeq_le_of_steps`:
  Section 4.2 Friedrichs cosine, Deutsch contraction bound, and iteration complexity.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 4 (remarks): extreme-case equivalences and commuting $Q_i$ special case.
* Section 4.1: recursive random-permutation simulation of $R_n$.
* Section 4.2: Friedrichs cosine $\alpha(\mathcal{M}_1, \mathcal{M}_2)$, cycle rate $\alpha$,
  Corollary bounding $\|R_{mn} - R_\infty\|_F \le \alpha^n \|P\|_F$, and step-count bound.

## Formalization notes

* Section 4 (commuting $Q_i$ remark): while pairwise commuting $Q_i \in \mathcal{I}(\pi) \cap
  \mathcal{L}$ satisfy $\mathbf{Q}^2 = I$, $\mathbf{Q}^* = \mathbf{Q}$, and $R_n = R_m = R_\infty$
  for all $n \ge m$ (`commuting_prod_isIsometricInvolution`, `altProjSeq_eq_of_commute`), the
  stated identities $\mathcal{E} = \mathcal{L}(\pi, \mathbf{Q})$ and
  $R_\infty = \overline{P}(\mathbf{Q})$ fail for $m \ge 2$;
  `not_commuting_commonPiQSelfAdjoint_eq_prod` gives an explicit 4-state counterexample.
* Section 4.2 (Equation \eqref{eq:alpha}): the upper index $r - 2$ is a typographical error for
  $m - 2$, repaired in `altProjAngleCosine` and `altProjRate`.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix ENNReal RealInnerProductSpace Topology
open Filter Finset Matrix MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

/-! ### 1. Extreme Cases and Pairwise Commuting Involutions -/

section RemarksAndCommuting

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Remark (worst case, Section 4): $R_\infty = P$ if and only if $P \in \mathcal{E}$. -/
theorem altProjLimit_eq_self_iff {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    altProjLimit π hm Qs P = P ↔ P ∈ commonPiQSelfAdjoint π Qs := by
  constructor
  · intro heq
    rw [← heq]
    exact (altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst).2.2.1
  · intro hPcomm
    have hmin := altProjLimit_isUniqueKLMinimizer hm hπ hP hrev hQ hQst hPcomm
    have hle : weightedKLDiv π P (altProjLimit π hm Qs P) ≤ 0 := by
      have h0 := (weightedKLDiv_eq_zero_iff hπ hP hP).mpr rfl
      rw [← h0]
      exact hmin.1
    have h0 : weightedKLDiv π P (altProjLimit π hm Qs P) = 0 := le_antisymm hle bot_le
    obtain ⟨hL_st, _, _, _⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst
    exact ((weightedKLDiv_eq_zero_iff hπ hP hL_st).mp h0).symm

/-- Remark (ideal case, Section 4): $R_\infty = \Pi$ if and only if
$D^\pi_{KL}(P \| \Pi) = \sum_{j=0}^{\infty} D^\pi_{KL}(R_j \| R_{j+1})$. -/
theorem altProjLimit_eq_stationaryProj_iff {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) :
    altProjLimit π hm Qs P = stationaryProj π ↔
      weightedKLDiv π P (stationaryProj π) =
        ∑' j : ℕ, weightedKLDiv π (altProjSeq π hm Qs P j) (altProjSeq π hm Qs P (j + 1)) := by
  have hStat_comm := stationaryProj_mem_commonPiQSelfAdjoint hπ hQ hQst
  have hpyth := weightedKLDiv_altProjSeq_pythagorean_altProjLimit hm hπ hP hrev hQ hQst
    hStat_comm 0
  have htsum := weightedKLDiv_altProjSeq_altProjLimit_eq_tsum hm hπ hP hrev hQ hQst 0
  simp only [altProjSeq_zero, Nat.zero_add] at hpyth htsum
  rw [htsum] at hpyth
  obtain ⟨hL_st, _, _, _⟩ := altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst
  have hStat_st : IsStochasticMatrix (stationaryProj π) :=
    ((isPiQSelfAdjoint_iff π (Qs ⟨0, hm⟩) (stationaryProj π)).mp
      ((mem_commonPiQSelfAdjoint_iff π Qs _).mp hStat_comm ⟨0, hm⟩)).1
  have hfin : (∑' j : ℕ, weightedKLDiv π (altProjSeq π hm Qs P j)
      (altProjSeq π hm Qs P (j + 1))) ≠ ⊤ := by
    intro htop
    have hstat_top : weightedKLDiv π P (stationaryProj π) = ⊤ := by
      rw [hpyth, htop, top_add]
    exact weightedKLDiv_stationaryProj_ne_top hπ hP hstat_top
  constructor
  · intro heq
    rw [hpyth, heq, (weightedKLDiv_eq_zero_iff hπ hStat_st hStat_st).mpr rfl, add_zero]
  · intro heq
    rw [heq] at hpyth
    have h0 : weightedKLDiv π (altProjLimit π hm Qs P) (stationaryProj π) = 0 :=
      (ENNReal.add_right_inj hfin).mp (by simpa [add_zero] using hpyth.symm)
    exact (weightedKLDiv_eq_zero_iff hπ hL_st hStat_st).mp h0

/-- Ordered product $\mathbf{Q} = \prod_{i=0}^{m-1} Q_i$ of a finite sequence of matrices. -/
def matListProd {m : ℕ} (Qs : Fin m → Matrix S S ℝ) : Matrix S S ℝ :=
  (List.ofFn Qs).prod

lemma matListProd_def {m : ℕ} (Qs : Fin m → Matrix S S ℝ) :
    matListProd Qs = (List.ofFn Qs).prod := by rfl

/-- Special case of pairwise commuting $Q_i \in \mathcal{I}(\pi) \cap \mathcal{L}$ (Section 4):
their product $\mathbf{Q} = \prod_{i=0}^{m-1} Q_i$ satisfies $\mathbf{Q}^2 = I$,
$\mathbf{Q}^* = \mathbf{Q}$, and $\mathbf{Q} \in \mathcal{L}$. -/
theorem commuting_prod_isIsometricInvolution {π : S → ℝ} {m : ℕ}
    {Qs : Fin m → Matrix S S ℝ} (hπ : FullSupportProbDist π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    (hcomm : ∀ i j : Fin m, Qs i * Qs j = Qs j * Qs i) :
    IsIsometricInvolution π (matListProd Qs) ∧ IsStochasticMatrix (matListProd Qs) := by
  have hlist : ∀ l : List (Matrix S S ℝ),
      (∀ A ∈ l, IsIsometricInvolution π A ∧ IsStochasticMatrix A) →
      (∀ A ∈ l, ∀ B ∈ l, A * B = B * A) →
      IsIsometricInvolution π l.prod ∧ IsStochasticMatrix l.prod := by
    intro l
    induction l with
    | nil =>
      intro _ _
      exact isIsometricInvolution_one hπ
    | cons A t ih =>
      intro hmem hAB
      have hA := hmem A (by simp)
      have ht := ih (fun B hB ↦ hmem B (by simp [hB]))
        (fun B hB C hC ↦ hAB B (by simp [hB]) C (by simp [hC]))
      have hcomm_prod : A * t.prod = t.prod * A := by
        have h1 : ∀ B ∈ t, A * B = B * A := fun B hB ↦ hAB A (by simp) B (by simp [hB])
        clear ih hmem hAB ht
        induction t with
        | nil => simp
        | cons B r ihr =>
          simp only [List.prod_cons]
          rw [← Matrix.mul_assoc, h1 B (by simp), Matrix.mul_assoc,
            ihr (fun C hC ↦ h1 C (by simp [hC])), ← Matrix.mul_assoc]
      simp only [List.prod_cons]
      refine ⟨(isIsometricInvolution_iff π _).mpr ⟨?_, ?_⟩, IsStochasticMatrix.mul hA.2 ht.2⟩
      · calc A * t.prod * (A * t.prod) = A * (t.prod * A) * t.prod := by simp [Matrix.mul_assoc]
          _ = A * (A * t.prod) * t.prod := by rw [← hcomm_prod]
          _ = (A * A) * (t.prod * t.prod) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hA.1.mul_self, ht.1.mul_self, Matrix.one_mul]
      · rw [weightedAdjoint_mul hπ.ne_zero, hA.1.weightedAdjoint_eq, ht.1.weightedAdjoint_eq,
          ← hcomm_prod]
  rw [matListProd_def]
  refine hlist (List.ofFn Qs) ?_ ?_
  · intro A hA
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hA
    exact ⟨hQ k, hQst k⟩
  · intro A hA B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hB
    exact hcomm i j

/-- Special case of pairwise commuting $Q_i \in \mathcal{I}(\pi) \cap \mathcal{L}$ (Section 4):
the alternating projection sequence stabilizes after one cycle, $R_n = R_m = R_\infty$ for all
$n \ge m$. -/
theorem altProjSeq_eq_of_commute {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hcomm : ∀ i j : Fin m, Qs i * Qs j = Qs j * Qs i) :
    (∀ n : ℕ, m ≤ n → altProjSeq π hm Qs P n = altProjSeq π hm Qs P m) ∧
      altProjLimit π hm Qs P = altProjSeq π hm Qs P m := by
  have hprefix : ∀ n : ℕ, n ≤ m → ∀ k : Fin m, k.1 < n →
      altProjSeq π hm Qs P n ∈ frobSubspace (Qs k) := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro hn k hk
      rw [altProjSeq_eq_frobProj hm hπ hrev hQ n]
      have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨n % m, Nat.mod_lt n hm⟩ : Fin m) = ⟨n, by omega⟩ := Fin.ext hmod
      rw [hidx]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · have hprev := (mem_frobSubspace_iff _ _).mp (ih (by omega) k hlt)
        have hconj_eq :
            Qs ⟨n, by omega⟩ * altProjSeq π hm Qs P n * Qs ⟨n, by omega⟩ =
              Qs k * (Qs ⟨n, by omega⟩ * altProjSeq π hm Qs P n * Qs ⟨n, by omega⟩) * Qs k := by
          calc Qs ⟨n, by omega⟩ * altProjSeq π hm Qs P n * Qs ⟨n, by omega⟩
              = Qs ⟨n, by omega⟩ * (Qs k * altProjSeq π hm Qs P n * Qs k) *
                  Qs ⟨n, by omega⟩ := by rw [← hprev]
            _ = (Qs ⟨n, by omega⟩ * Qs k) * altProjSeq π hm Qs P n *
                  (Qs k * Qs ⟨n, by omega⟩) := by simp [Matrix.mul_assoc]
            _ = (Qs k * Qs ⟨n, by omega⟩) * altProjSeq π hm Qs P n *
                  (Qs ⟨n, by omega⟩ * Qs k) := by rw [hcomm ⟨n, by omega⟩ k, hcomm k ⟨n, by omega⟩]
            _ = Qs k * (Qs ⟨n, by omega⟩ * altProjSeq π hm Qs P n * Qs ⟨n, by omega⟩) * Qs k := by
                simp [Matrix.mul_assoc]
        rw [mem_frobSubspace_iff, frobProj_def, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.add_mul, ← hprev, ← hconj_eq]
      · have hkeq : k = ⟨n, by omega⟩ := Fin.ext heq
        rw [hkeq]
        exact frobProj_mem_frobSubspace (hQ ⟨n, by omega⟩).mul_self _
  have hRm_frob : altProjSeq π hm Qs P m ∈ commonFrobSubspace Qs := by
    rw [mem_commonFrobSubspace_iff]
    exact fun k ↦ (mem_frobSubspace_iff _ _).mp (hprefix m le_rfl k k.isLt)
  have hstab : ∀ n : ℕ, m ≤ n → altProjSeq π hm Qs P n = altProjSeq π hm Qs P m := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, altProjSeq_eq_frobProj hm hπ hrev hQ (m + d), ih, frobProj_def]
      set k : Fin m := ⟨(m + d) % m, Nat.mod_lt _ hm⟩
      rw [← (mem_commonFrobSubspace_iff Qs _).mp hRm_frob k]
      ext x y; simp; ring
  have hlim : altProjLimit π hm Qs P = altProjSeq π hm Qs P m := by
    have htend : Tendsto (altProjSeq π hm Qs P) atTop (𝓝 (altProjSeq π hm Qs P m)) :=
      tendsto_atTop_of_eventually_const (i₀ := m) hstab
    rw [altProjLimit_def, htend.limUnder_eq]
  exact ⟨hstab, hlim⟩

/-- Counterexample to the pairwise-commuting product-set remark (Section 4):
on `Fin 4` with uniform $\pi$, the pairwise commuting involutions $Q_0 = Q_{(0\,1)}$ and
$Q_1 = Q_{(2\,3)}$ and the primitive reversible chain
$P = \frac{1}{2} Q_{(0\,2)(1\,3)} + \frac{1}{2} \Pi$ satisfy all standing and local hypotheses,
yet $P \in \mathcal{L}(\pi, Q_0 Q_1) \setminus \mathcal{E}$ (refuting
$\mathcal{E} = \mathcal{L}(\pi, \mathbf{Q})$) and
$R_\infty = R_2 \ne \overline{P}(Q_0 Q_1)$. -/
theorem not_commuting_commonPiQSelfAdjoint_eq_prod :
    ∃ (π : Fin 4 → ℝ) (Qs : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ),
      FullSupportProbDist π ∧
      IsStochasticMatrix P ∧
      IsReversibleMeasure P π ∧
      (∀ x y : Fin 4, 0 < P x y) ∧
      (∀ k : Fin 2, IsIsometricInvolution π (Qs k) ∧ IsStochasticMatrix (Qs k)) ∧
      (∀ i j : Fin 2, Qs i * Qs j = Qs j * Qs i) ∧
      IsPiQSelfAdjoint π (matListProd Qs) P ∧
      P ∉ commonPiQSelfAdjoint π Qs ∧
      commonPiQSelfAdjoint π Qs ≠ {E : Matrix (Fin 4) (Fin 4) ℝ |
        IsPiQSelfAdjoint π (matListProd Qs) E} ∧
      altProjLimit π (by norm_num : 0 < 2) Qs P ≠ permutedMixture π (matListProd Qs) P := by
  let π : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let ψ0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let ψ1 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let Qs : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun k ↦
    if k = 0 then ψ0.permMatrix ℝ else ψ1.permMatrix ℝ
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 2 : ℝ) • σ.permMatrix ℝ + (1 / 2 : ℝ) • stationaryProj π
  have hπ : FullSupportProbDist π := by
    rw [fullSupportProbDist_def]
    refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [π], by simp [π]⟩, fun _ ↦ by norm_num [π]⟩
  have hσ_inv : ∀ x : Fin 4, σ (σ x) = x := by
    intro x; fin_cases x <;> decide
  have hσ_symm : ∀ x : Fin 4, σ.symm x = σ x := fun x ↦ by
    have := hσ_inv (σ.symm x); simpa using this.symm
  have hP_st : IsStochasticMatrix P := by
    have h := isStochasticMatrix_convex (α := 1 / 2) (by norm_num) (by norm_num)
      (isStochasticMatrix_permMatrix σ)
      ((isPiQSelfAdjoint_iff π 1 _).mp
        (isPiQSelfAdjoint_stationaryProj hπ (isIsometricInvolution_one hπ).1
          (isIsometricInvolution_one hπ).2)).1
    convert h using 1
    ext x y
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP_rev : IsReversibleMeasure P π := by
    intro x y
    have hσ_rev : σ.permMatrix ℝ x y = σ.permMatrix ℝ y x := by
      rw [permMatrix_apply_eq, permMatrix_apply_eq]
      have hiff : (x = σ y) ↔ (y = σ x) := by fin_cases x <;> fin_cases y <;> decide
      simp only [hiff]
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, stationaryProj_apply, π, hσ_rev]
  have hP_pos : ∀ x y : Fin 4, 0 < P x y := by
    intro x y
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, stationaryProj_apply, π]
    have hnn := (isStochasticMatrix_permMatrix σ).nonneg x y
    linarith
  have hQs : ∀ k : Fin 2, IsIsometricInvolution π (Qs k) ∧ IsStochasticMatrix (Qs k) := by
    intro k
    fin_cases k
    · change IsIsometricInvolution π (ψ0.permMatrix ℝ) ∧ IsStochasticMatrix (ψ0.permMatrix ℝ)
      rw [isIsometricInvolution_and_stochastic_iff_permMatrix hπ]
      exact ⟨ψ0, (isEquiProbInvolution_iff _ _).mpr
        ⟨fun x ↦ Equiv.swap_apply_self 0 1 x, fun _ ↦ rfl⟩, rfl⟩
    · change IsIsometricInvolution π (ψ1.permMatrix ℝ) ∧ IsStochasticMatrix (ψ1.permMatrix ℝ)
      rw [isIsometricInvolution_and_stochastic_iff_permMatrix hπ]
      exact ⟨ψ1, (isEquiProbInvolution_iff _ _).mpr
        ⟨fun x ↦ Equiv.swap_apply_self 2 3 x, fun _ ↦ rfl⟩, rfl⟩
  have hψcomm : ψ0 * ψ1 = ψ1 * ψ0 := by ext x; fin_cases x <;> decide
  have hQcomm : ∀ i j : Fin 2, Qs i * Qs j = Qs j * Qs i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Qs, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ← Matrix.permMatrix_mul]
    · rw [hψcomm]
    · rw [hψcomm]
  have hprod_eq : matListProd Qs = (ψ0 * ψ1).permMatrix ℝ := by
    rw [matListProd_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_nil, Matrix.mul_one]
    simp only [Qs, ↓reduceIte, Fin.succ_zero_eq_one, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ← Matrix.permMatrix_mul]
    rw [hψcomm]
  have hprod_comm_σ : (ψ0 * ψ1) * σ = σ * (ψ0 * ψ1) := by ext x; fin_cases x <;> decide
  have hprod_inv : (ψ0 * ψ1) * (ψ0 * ψ1) = 1 := by ext x; fin_cases x <;> decide
  have hP_in_prod : IsPiQSelfAdjoint π (matListProd Qs) P := by
    rw [isPiQSelfAdjoint_iff]
    refine ⟨hP_st, hP_rev.isStationaryMeasure hP_st, ?_⟩
    rw [(isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hP_rev]
    have hprod_iso := commuting_prod_isIsometricInvolution hπ (fun k ↦ (hQs k).1)
      (fun k ↦ (hQs k).2) hQcomm
    have hconj_stat := conj_stationaryProj_eq hπ hprod_iso.1 hprod_iso.2
    have hconj_σ : matListProd Qs * σ.permMatrix ℝ * matListProd Qs = σ.permMatrix ℝ := by
      rw [hprod_eq, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul, ← mul_assoc, hprod_comm_σ,
        mul_assoc, hprod_inv, mul_one]
    simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hconj_σ, hconj_stat]
  have hP_not_common : P ∉ commonPiQSelfAdjoint π Qs := by
    intro hmem
    have h0 := ((isPiQSelfAdjoint_iff π (Qs 0) P).mp
      ((mem_commonPiQSelfAdjoint_iff π Qs P).mp hmem 0)).2.2
    rw [(isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hP_rev] at h0
    have h03 := congrFun (congrFun h0 0) 3
    have hψ0_symm : ψ0.symm = ψ0 := by ext x; fin_cases x <;> decide
    simp only [Qs, ↓reduceIte, permMatrix_mul_apply, mul_permMatrix_apply, hψ0_symm,
      P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, stationaryProj_apply,
      π, permMatrix_apply_eq] at h03
    have hc1 : (3 : Fin 4) ≠ σ 0 := by decide
    have hc2 : ψ0 3 = σ (ψ0 0) := by decide
    simp only [hc1, hc2, ↓reduceIte] at h03
    norm_num at h03
  have hset_ne : commonPiQSelfAdjoint π Qs ≠
      {E : Matrix (Fin 4) (Fin 4) ℝ | IsPiQSelfAdjoint π (matListProd Qs) E} := by
    intro heq
    exact hP_not_common (heq ▸ hP_in_prod)
  have hlim_ne : altProjLimit π (by norm_num : 0 < 2) Qs P ≠
      permutedMixture π (matListProd Qs) P := by
    have hmix_eq : permutedMixture π (matListProd Qs) P = P := by
      have hprod_iso := commuting_prod_isIsometricInvolution hπ (fun k ↦ (hQs k).1)
        (fun k ↦ (hQs k).2) hQcomm
      rw [permutedMixture_def, ((isPiQSelfAdjoint_iff π _ P).mp hP_in_prod).2.2,
        conj_conj_eq hprod_iso.1.mul_self]
      ext x y; simp; ring
    rw [hmix_eq]
    intro heq
    exact hP_not_common ((altProjLimit_eq_self_iff (by norm_num : 0 < 2) hπ hP_st hP_rev
      (fun k ↦ (hQs k).1) (fun k ↦ (hQs k).2)).mp heq)
  exact ⟨π, Qs, P, hπ, hP_st, hP_rev, hP_pos, hQs, hQcomm, hP_in_prod, hP_not_common,
    hset_ne, hlim_ne⟩

end RemarksAndCommuting

/-! ### 2. Section 4.1: Recursive Simulation Formula -/

section RecursiveSimulation

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Product of random involutions $\sigma_1 \circ \cdots \circ \sigma_n$ for a bitstring
$b : \mathrm{Fin}\, n \to \mathrm{Bool}$, where $\sigma_i = \psi_{i \bmod m}$ if
$b(i) = \mathrm{true}$ and $\sigma_i = \mathrm{id}$ otherwise (Section 4.1). -/
def altProjWordPerm {m : ℕ} (hm : 0 < m) (ψ : Fin m → Equiv.Perm S) :
    ∀ {n : ℕ}, (Fin n → Bool) → Equiv.Perm S
  | 0, _ => 1
  | n + 1, b =>
      altProjWordPerm hm ψ (fun i : Fin n ↦ b i.castSucc) *
        (if b (Fin.last n) then ψ ⟨n % m, Nat.mod_lt n hm⟩ else 1)

omit [Fintype S] [DecidableEq S] in
@[simp]
lemma altProjWordPerm_zero {m : ℕ} (hm : 0 < m) (ψ : Fin m → Equiv.Perm S)
    (b : Fin 0 → Bool) :
    altProjWordPerm hm ψ b = 1 := by rfl

omit [Fintype S] [DecidableEq S] in
lemma altProjWordPerm_succ {m : ℕ} (hm : 0 < m) (ψ : Fin m → Equiv.Perm S)
    {n : ℕ} (b : Fin (n + 1) → Bool) :
    altProjWordPerm hm ψ b =
      altProjWordPerm hm ψ (fun i : Fin n ↦ b i.castSucc) *
        (if b (Fin.last n) then ψ ⟨n % m, Nat.mod_lt n hm⟩ else 1) := by rfl

/-- Section 4.1, matrix form: for $Q_k = Q_{\psi_k}$ with $\psi_k \in \Psi(\pi)$ and
$P \in \mathcal{L}(\pi)$,
$R_n = 2^{-n} \sum_{b \in \{0,1\}^n} Q_{w(b)} P Q_{w(b)^{-1}}$,
where $w(b) = \sigma_1 \circ \cdots \circ \sigma_n$. -/
theorem altProjSeq_eq_avg_permMatrix {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {ψ : Fin m → Equiv.Perm S} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hψ : ∀ k : Fin m, IsEquiProbInvolution π (ψ k)) (n : ℕ) :
    altProjSeq π hm (fun k ↦ (ψ k).permMatrix ℝ) P n =
      (1 / (2 ^ n : ℝ)) • ∑ b : Fin n → Bool,
        (altProjWordPerm hm ψ b).permMatrix ℝ * P * (altProjWordPerm hm ψ b)⁻¹.permMatrix ℝ := by
  have hQ : ∀ k : Fin m, IsIsometricInvolution π ((ψ k).permMatrix ℝ) := fun k ↦
    ((isIsometricInvolution_and_stochastic_iff_permMatrix hπ ((ψ k).permMatrix ℝ)).mpr
      ⟨ψ k, hψ k, rfl⟩).1
  have hψinv : ∀ k : Fin m, (ψ k)⁻¹ = ψ k := fun k ↦ by
    ext x
    have := ((isEquiProbInvolution_iff π (ψ k)).mp (hψ k)).1 ((ψ k)⁻¹ x)
    simpa using this.symm
  induction n with
  | zero =>
    simp [altProjSeq_zero]
  | succ n ih =>
    rw [altProjSeq_eq_frobProj hm hπ hrev hQ n, frobProj_def, ih]
    set Qn := (ψ ⟨n % m, Nat.mod_lt n hm⟩).permMatrix ℝ
    set e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun b ↦ (fun i ↦ b i.castSucc, b (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun b ↦ by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨b, t⟩ ↦ by
          ext i
          · simp
          · simp }
    have hsum_split :
        ∑ b : Fin (n + 1) → Bool,
          (altProjWordPerm hm ψ b).permMatrix ℝ * P * (altProjWordPerm hm ψ b)⁻¹.permMatrix ℝ =
        (∑ b : Fin n → Bool,
          (altProjWordPerm hm ψ b).permMatrix ℝ * P * (altProjWordPerm hm ψ b)⁻¹.permMatrix ℝ) +
        (∑ b : Fin n → Bool,
          Qn * ((altProjWordPerm hm ψ b).permMatrix ℝ * P *
            (altProjWordPerm hm ψ b)⁻¹.permMatrix ℝ) * Qn) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
      congr 1
      · refine sum_congr rfl fun b _ ↦ ?_
        have hsnoc : altProjWordPerm hm ψ (e.symm (b, false)) = altProjWordPerm hm ψ b := by
          rw [altProjWordPerm_succ]
          have h1 : (fun i : Fin n ↦ e.symm (b, false) i.castSucc) = b := by ext i; simp [e]
          have h2 : e.symm (b, false) (Fin.last n) = false := by simp [e]
          rw [h1, h2]; simp
        rw [hsnoc]
      · refine sum_congr rfl fun b _ ↦ ?_
        have hsnoc : altProjWordPerm hm ψ (e.symm (b, true)) =
            altProjWordPerm hm ψ b * ψ ⟨n % m, Nat.mod_lt n hm⟩ := by
          rw [altProjWordPerm_succ]
          have h1 : (fun i : Fin n ↦ e.symm (b, true) i.castSucc) = b := by ext i; simp [e]
          have h2 : e.symm (b, true) (Fin.last n) = true := by simp [e]
          rw [h1, h2]; simp
        rw [hsnoc]
        ext x y
        simp only [Qn, Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply,
          Equiv.Perm.mul_apply, Equiv.symm_symm, Equiv.Perm.inv_def]
        have hinv_k : (ψ ⟨n % m, Nat.mod_lt n hm⟩).symm = ψ ⟨n % m, Nat.mod_lt n hm⟩ :=
          hψinv ⟨n % m, Nat.mod_lt n hm⟩
        rw [hinv_k]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, ← smul_add,
      ← hsum_split, smul_smul]
    congr 1
    rw [pow_succ]; ring

/-- Section 4.1, entrywise simulation identity:
$R_n(x, y) = 2^{-n} \sum_{b \in \{0,1\}^n} P(w(b)(x), w(b)(y))$, where moving from $x$ via
$y' \sim P(w(b)(x), \cdot)$ and setting $y = w(b)^{-1}(y')$ yields distribution $R_n(x, \cdot)$. -/
theorem altProjSeq_apply_eq_avg_wordPerm {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {ψ : Fin m → Equiv.Perm S} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hψ : ∀ k : Fin m, IsEquiProbInvolution π (ψ k)) (n : ℕ) (x y : S) :
    altProjSeq π hm (fun k ↦ (ψ k).permMatrix ℝ) P n x y =
      (1 / (2 ^ n : ℝ)) * ∑ b : Fin n → Bool,
        P (altProjWordPerm hm ψ b x) (altProjWordPerm hm ψ b y) := by
  rw [altProjSeq_eq_avg_permMatrix hm hπ hrev hψ n]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_assoc,
    permMatrix_mul_apply, mul_permMatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm]

end RecursiveSimulation

/-! ### 3. Section 4.2: Friedrichs Angle Between Subspaces and Convergence Rate -/

section ConvergenceRate

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The $\pi$-weighted Frobenius orthogonal complement
$\mathcal{U}^\perp = \{M \mid \forall N \in \mathcal{U}, \langle M, N \rangle_{F,\pi} = 0\}$. -/
def frobOrthogonal (π : S → ℝ) (U : Submodule ℝ (Matrix S S ℝ)) :
    Submodule ℝ (Matrix S S ℝ) where
  carrier := {M : Matrix S S ℝ | ∀ N ∈ U, weightedFrobeniusInner π M N = 0}
  add_mem' {A B} hA hB N hN := by
    change weightedFrobeniusInner π (A + B) N = 0
    rw [weightedFrobeniusInner_add_left, hA N hN, hB N hN, add_zero]
  zero_mem' N _ := by simp [weightedFrobeniusInner_def]
  smul_mem' c A hA N hN := by
    change weightedFrobeniusInner π (c • A) N = 0
    rw [weightedFrobeniusInner_smul_left, hA N hN, mul_zero]

omit [DecidableEq S] in
@[simp]
lemma mem_frobOrthogonal_iff (π : S → ℝ) (U : Submodule ℝ (Matrix S S ℝ)) (M : Matrix S S ℝ) :
    M ∈ frobOrthogonal π U ↔ ∀ N ∈ U, weightedFrobeniusInner π M N = 0 := by rfl

/-- Cosine of the Friedrichs angle between two matrix subspaces $\mathcal{M}_1, \mathcal{M}_2$
under the $\pi$-weighted Frobenius inner product (Section 4.2, Deutsch Definition 9.4). -/
noncomputable def frobSubspaceCosine (π : S → ℝ)
    (M₁ M₂ : Submodule ℝ (Matrix S S ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ A₁ ∈ M₁ ⊓ frobOrthogonal π (M₁ ⊓ M₂),
    ∃ A₂ ∈ M₂ ⊓ frobOrthogonal π (M₁ ⊓ M₂),
    weightedFrobeniusNormSq π A₁ ≤ 1 ∧ weightedFrobeniusNormSq π A₂ ≤ 1 ∧
    r = |weightedFrobeniusInner π A₁ A₂|}

omit [DecidableEq S] in
lemma frobSubspaceCosine_def (π : S → ℝ) (M₁ M₂ : Submodule ℝ (Matrix S S ℝ)) :
    frobSubspaceCosine π M₁ M₂ =
      sSup {r : ℝ | ∃ A₁ ∈ M₁ ⊓ frobOrthogonal π (M₁ ⊓ M₂),
        ∃ A₂ ∈ M₂ ⊓ frobOrthogonal π (M₁ ⊓ M₂),
        weightedFrobeniusNormSq π A₁ ≤ 1 ∧ weightedFrobeniusNormSq π A₂ ≤ 1 ∧
        r = |weightedFrobeniusInner π A₁ A₂|} := by rfl

/-- Cosine $\alpha_i = \alpha(\mathcal{M}(\pi, Q_i), \bigcap_{j=i+1}^{m-1} \mathcal{M}(\pi, Q_j))$
for $0 \le i \le m - 2$ (repairing the source typo $r - 2$ to $m - 2$). -/
noncomputable def altProjAngleCosine (π : S → ℝ) {m : ℕ} (Qs : Fin m → Matrix S S ℝ)
    (i : Fin (m - 1)) : ℝ :=
  frobSubspaceCosine π (frobSubspace (Qs ⟨i.1, by omega⟩))
    (⨅ j : {j : Fin m // i.1 < j.1}, frobSubspace (Qs j.1))

omit [DecidableEq S] in
lemma altProjAngleCosine_def (π : S → ℝ) {m : ℕ} (Qs : Fin m → Matrix S S ℝ)
    (i : Fin (m - 1)) :
    altProjAngleCosine π Qs i =
      frobSubspaceCosine π (frobSubspace (Qs ⟨i.1, by omega⟩))
        (⨅ j : {j : Fin m // i.1 < j.1}, frobSubspace (Qs j.1)) := by rfl

/-- Cycle convergence rate $\alpha = \sqrt{1 - \prod_{i=0}^{m-2} (1 - \alpha_i^2)}$
(Equation \eqref{eq:alpha}, repairing the source typo $r - 2$ to $m - 2$). -/
noncomputable def altProjRate (π : S → ℝ) {m : ℕ} (Qs : Fin m → Matrix S S ℝ) : ℝ :=
  Real.sqrt (1 - ∏ i : Fin (m - 1), (1 - (altProjAngleCosine π Qs i) ^ 2))

omit [DecidableEq S] in
lemma altProjRate_def (π : S → ℝ) {m : ℕ} (Qs : Fin m → Matrix S S ℝ) :
    altProjRate π Qs =
      Real.sqrt (1 - ∏ i : Fin (m - 1), (1 - (altProjAngleCosine π Qs i) ^ 2)) := by rfl

/-- Abstract Friedrichs cosine on a real inner product space $H$. -/
private noncomputable def friedrichsCosine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U V : Submodule ℝ H) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ U ⊓ (U ⊓ V)ᗮ, ∃ v ∈ V ⊓ (U ⊓ V)ᗮ,
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = |⟪u, v⟫|}

private lemma friedrichsCosine_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U V : Submodule ℝ H) :
    0 ≤ friedrichsCosine U V := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, rfl⟩
  exact abs_nonneg _

private lemma friedrichsCosine_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U V : Submodule ℝ H) :
    friedrichsCosine U V ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨u, _, v, _, hu, hv, rfl⟩
  calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ ≤ 1 * 1 := mul_le_mul hu hv (norm_nonneg v) zero_le_one
    _ = 1 := one_mul 1

private lemma abs_inner_le_friedrichsCosine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U V : Submodule ℝ H)
    {u v : H} (hu : u ∈ U ⊓ (U ⊓ V)ᗮ) (hv : v ∈ V ⊓ (U ⊓ V)ᗮ) :
    |⟪u, v⟫| ≤ friedrichsCosine U V * ‖u‖ * ‖v‖ := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hbdd : BddAbove {r : ℝ | ∃ a ∈ U ⊓ (U ⊓ V)ᗮ, ∃ b ∈ V ⊓ (U ⊓ V)ᗮ,
      ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ r = |⟪a, b⟫|} := by
    refine ⟨1, ?_⟩
    rintro r ⟨a, _, b, _, ha, hb, rfl⟩
    calc |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
      _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := one_mul 1
  have hmem : |⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫| ∈
      {r : ℝ | ∃ a ∈ U ⊓ (U ⊓ V)ᗮ, ∃ b ∈ V ⊓ (U ⊓ V)ᗮ,
        ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ r = |⟪a, b⟫|} := by
    refine ⟨‖u‖⁻¹ • u, Submodule.smul_mem _ _ hu, ‖v‖⁻¹ • v, Submodule.smul_mem _ _ hv, ?_, ?_, rfl⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hle : |⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫| ≤ friedrichsCosine U V := le_csSup hbdd hmem
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hnu), abs_of_pos (inv_pos.mpr hnv)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hnu hnv).le
  have hcancel : ‖u‖ * ‖v‖ * (‖u‖⁻¹ * (‖v‖⁻¹ * |⟪u, v⟫|)) = |⟪u, v⟫| := by
    field_simp [hnu.ne', hnv.ne']
  linarith

/-- Composed orthogonal projection $P_{m-1} \circ \cdots \circ P_0$ on a finite-dimensional
real inner product space $H$. -/
private noncomputable def cycleProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : ∀ {m : ℕ}, (Fin m → Submodule ℝ H) → (H →L[ℝ] H)
  | 0, _ => ContinuousLinearMap.id ℝ H
  | _ + 1, M =>
      cycleProj (fun j ↦ M j.succ) ∘L (M 0).starProjection

private lemma starProjection_inner_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (K : Submodule ℝ H) (x y : H) :
    ⟪K.starProjection x, y⟫ = ⟪x, K.starProjection y⟫ :=
  Submodule.starProjection_isSymmetric K x y

private lemma cycleProj_inner_eq_of_mem_iInf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    ∀ {m : ℕ} (M : Fin m → Submodule ℝ H) (x v : H),
      v ∈ (⨅ i : Fin m, M i) → ⟪cycleProj M x, v⟫ = ⟪x, v⟫
  | 0, _, x, v, _ => rfl
  | n + 1, M, x, v, hv => by
    have hv0 : v ∈ M 0 := (Submodule.mem_iInf _).mp hv 0
    have hvtail : v ∈ ⨅ j : Fin n, M j.succ := (Submodule.mem_iInf _).mpr fun j ↦
      (Submodule.mem_iInf _).mp hv j.succ
    simp only [cycleProj, ContinuousLinearMap.comp_apply]
    rw [cycleProj_inner_eq_of_mem_iInf (fun j ↦ M j.succ) _ v hvtail,
      starProjection_inner_left,
      Submodule.starProjection_eq_self_iff.mpr hv0]

private lemma prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    nlinarith

/-- Deutsch's Theorem 9.33: for closed subspaces $M_0, \ldots, M_{m-1}$ of a finite-dimensional
real Hilbert space $H$, letting $F = \bigcap_i M_i$ and $T = P_{m-1} \circ \cdots \circ P_0$,
for every $z \in F^\perp$ we have
$\|T z\|^2 \le \left(1 - \prod_{i=0}^{m-2} (1 - \alpha_i^2)\right) \|z\|^2$. -/
private theorem deutsch_cycle_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    ∀ {m : ℕ} (hm : 0 < m) (M : Fin m → Submodule ℝ H) (z : H),
      z ∈ (⨅ i : Fin m, M i)ᗮ →
      ‖cycleProj M z‖ ^ 2 ≤
        (1 - ∏ i : Fin (m - 1),
          (1 - friedrichsCosine (M ⟨i.1, by omega⟩)
            (⨅ j : {j : Fin m // i.1 < j.1}, M j.1) ^ 2)) * ‖z‖ ^ 2
  | 0, hm, _, _, _ => absurd hm (by omega)
  | 1, _, M, z, hz => by
    have hF : (⨅ i : Fin 1, M i) = M 0 := by simp
    rw [hF] at hz
    have hT : cycleProj M z = (M 0).starProjection z := rfl
    have h0 : (M 0).starProjection z = 0 :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) fun v hv ↦ by
        simpa [real_inner_comm] using (Submodule.mem_orthogonal _ _).mp hz v hv
    simp [hT, h0]
  | n + 2, _, M, z, hz => by
    set Mtail : Fin (n + 1) → Submodule ℝ H := fun j ↦ M j.succ
    set F₁ : Submodule ℝ H := ⨅ j : Fin (n + 1), Mtail j
    set F : Submodule ℝ H := ⨅ i : Fin (n + 2), M i
    have hF_eq : F = M 0 ⊓ F₁ := by
      ext v
      simp only [F, F₁, Mtail, Submodule.mem_inf, Submodule.mem_iInf]
      exact ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨h0, ht⟩ i ↦ Fin.cases h0 ht i⟩
    set y : H := (M 0).starProjection z
    have hy_mem : y ∈ M 0 ⊓ (M 0 ⊓ F₁)ᗮ := by
      refine Submodule.mem_inf.mpr ⟨Submodule.starProjection_apply_mem _ z, ?_⟩
      rw [← hF_eq, Submodule.mem_orthogonal]
      intro v hv
      have hv0 : v ∈ M 0 := (Submodule.mem_iInf _).mp hv 0
      rw [real_inner_comm, show y = (M 0).starProjection z from rfl, starProjection_inner_left,
        Submodule.starProjection_eq_self_iff.mpr hv0, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hz v hv
    set w : H := F₁.starProjection y
    have hw_mem : w ∈ F₁ ⊓ (M 0 ⊓ F₁)ᗮ := by
      refine Submodule.mem_inf.mpr ⟨Submodule.starProjection_apply_mem _ y, ?_⟩
      rw [← hF_eq, Submodule.mem_orthogonal]
      intro v hv
      have hv1 : v ∈ F₁ := (Submodule.mem_inf.mp (hF_eq ▸ hv)).2
      rw [real_inner_comm, show w = F₁.starProjection y from rfl, starProjection_inner_left,
        Submodule.starProjection_eq_self_iff.mpr hv1, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (hF_eq ▸ hy_mem.2) v hv
    set α₀ : ℝ := friedrichsCosine (M 0) F₁
    have hw_le : ‖w‖ ^ 2 ≤ α₀ ^ 2 * ‖y‖ ^ 2 := by
      have hinner : ‖w‖ ^ 2 = ⟪y, w⟫ := by
        rw [← real_inner_self_eq_norm_sq, show w = F₁.starProjection y from rfl,
          starProjection_inner_left,
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ y)]
      have hcs := abs_inner_le_friedrichsCosine (M 0) F₁ hy_mem hw_mem
      have habs : ‖w‖ ^ 2 ≤ α₀ * ‖y‖ * ‖w‖ := by
        calc ‖w‖ ^ 2 = |⟪y, w⟫| := by rw [← hinner, abs_of_nonneg (sq_nonneg _)]
          _ ≤ α₀ * ‖y‖ * ‖w‖ := hcs
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; nlinarith [sq_nonneg α₀, sq_nonneg ‖y‖]
      · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have h1 : ‖w‖ ≤ α₀ * ‖y‖ := by nlinarith
        nlinarith [norm_nonneg w, mul_nonneg (friedrichsCosine_nonneg (M 0) F₁) (norm_nonneg y)]
    have hy_sub_orth : y - w ∈ F₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [inner_sub_right, show w = F₁.starProjection y from rfl,
        ← starProjection_inner_left F₁ v y, Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
    have hT_w : cycleProj Mtail w = w := by
      have hfix : ∀ {k : ℕ} (N : Fin k → Submodule ℝ H) (u : H),
          u ∈ (⨅ i : Fin k, N i) → cycleProj N u = u := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ k ihk =>
          intro N u hu
          simp only [cycleProj, ContinuousLinearMap.comp_apply]
          rw [Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_iInf _).mp hu 0)]
          exact ihk (fun j ↦ N j.succ) u ((Submodule.mem_iInf _).mpr fun j ↦
            (Submodule.mem_iInf _).mp hu j.succ)
      exact hfix Mtail w (Submodule.starProjection_apply_mem _ y)
    have hT_orth : ⟪cycleProj Mtail (y - w), w⟫ = 0 := by
      rw [cycleProj_inner_eq_of_mem_iInf Mtail (y - w) w (Submodule.starProjection_apply_mem _ y),
        real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hy_sub_orth w (Submodule.starProjection_apply_mem _ y)
    have hT_pyth : ‖cycleProj M z‖ ^ 2 = ‖cycleProj Mtail (y - w)‖ ^ 2 + ‖w‖ ^ 2 := by
      have hdecomp : cycleProj M z = cycleProj Mtail (y - w) + w := by
        change cycleProj Mtail y = cycleProj Mtail (y - w) + w
        rw [map_sub, hT_w, sub_add_cancel]
      rw [hdecomp, norm_add_sq_real, hT_orth, mul_zero, add_zero]
    have hy_pyth : ‖y - w‖ ^ 2 = ‖y‖ ^ 2 - ‖w‖ ^ 2 := by
      have hwy : ⟪y - w, w⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hy_sub_orth w
          (Submodule.starProjection_apply_mem _ y)
      have hy_eq : y = (y - w) + w := by abel
      have h := norm_add_sq_real (y - w) w
      rw [← hy_eq, hwy, mul_zero, add_zero] at h
      linarith
    have hih := deutsch_cycle_norm_sq_le (Nat.succ_pos n) Mtail (y - w) hy_sub_orth
    set Ptail : ℝ := ∏ i : Fin n,
      (1 - friedrichsCosine (Mtail ⟨i.1, by omega⟩)
        (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1) ^ 2)
    have hPtail_nn : 0 ≤ Ptail := Finset.prod_nonneg fun i _ ↦ by
      have hle := friedrichsCosine_le_one (Mtail ⟨i.1, by omega⟩)
        (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1)
      have hnn := friedrichsCosine_nonneg (Mtail ⟨i.1, by omega⟩)
        (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1)
      nlinarith
    have hy_le_z : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      have hnorm : ‖y‖ ≤ ‖z‖ := by
        calc ‖(M 0).starProjection z‖ ≤ ‖(M 0).starProjection‖ * ‖z‖ :=
              ContinuousLinearMap.le_opNorm _ z
          _ ≤ 1 * ‖z‖ :=
              mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le (M 0)) (norm_nonneg z)
          _ = ‖z‖ := one_mul _
      nlinarith [norm_nonneg y, norm_nonneg z]
    have hprod_eq :
        ∏ i : Fin (n + 1),
          (1 - friedrichsCosine (M ⟨i.1, by omega⟩)
            (⨅ j : {j : Fin (n + 2) // i.1 < j.1}, M j.1) ^ 2) =
        (1 - α₀ ^ 2) * Ptail := by
      rw [Fin.prod_univ_succ]
      congr 1
      · congr 1; congr 1
        have hF1_eq : (⨅ j : {j : Fin (n + 2) // (0 : Fin (n + 1)).1 < j.1}, M j.1) = F₁ := by
          ext v
          simp only [F₁, Mtail, Submodule.mem_iInf]
          constructor
          · intro h j; exact h ⟨j.succ, Nat.succ_pos _⟩
          · intro h ⟨j, hj⟩
            have h1 := h (j.pred (Fin.pos_iff_ne_zero.mp hj))
            simpa [Fin.succ_pred] using h1
        rw [hF1_eq]; rfl
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1; congr 1
        have hsub_eq : (⨅ j : {j : Fin (n + 2) // i.succ.1 < j.1}, M j.1) =
            (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1) := by
          ext v
          simp only [Mtail, Submodule.mem_iInf]
          constructor
          · intro h ⟨j, hj⟩; exact h ⟨j.succ, Nat.succ_lt_succ hj⟩
          · intro h ⟨j, hj⟩
            have hj0 : j ≠ 0 := by intro h0; subst h0; simp at hj
            have hpred : i.1 < (j.pred hj0).1 := by
              have hval : (j.pred hj0).1 = j.1 - 1 := Fin.val_pred j hj0
              have hjpos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj0
              have hi : i.succ.1 = i.1 + 1 := Fin.val_succ i
              omega
            have h1 := h ⟨j.pred hj0, hpred⟩
            simpa [Fin.succ_pred] using h1
        rw [hsub_eq]; rfl
    have hα0_le : α₀ ^ 2 ≤ 1 := by
      have h1 := friedrichsCosine_le_one (M 0) F₁
      have h2 := friedrichsCosine_nonneg (M 0) F₁
      nlinarith
    have hcoef_nn : 0 ≤ 1 - (1 - α₀ ^ 2) * Ptail := by
      have hPtail_le : Ptail ≤ 1 :=
        prod_le_one_of_mem_Icc Finset.univ _
          (fun i _ ↦ by
            have h1 := friedrichsCosine_le_one (Mtail ⟨i.1, by omega⟩)
              (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1)
            have h2 := friedrichsCosine_nonneg (Mtail ⟨i.1, by omega⟩)
              (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1)
            nlinarith)
          (fun i _ ↦ by
            nlinarith [sq_nonneg (friedrichsCosine (Mtail ⟨i.1, by omega⟩)
              (⨅ j : {j : Fin (n + 1) // i.1 < j.1}, Mtail j.1))])
      nlinarith
    change ‖cycleProj M z‖ ^ 2 ≤
      (1 - ∏ i : Fin (n + 1),
        (1 - friedrichsCosine (M ⟨i.1, by omega⟩)
          (⨅ j : {j : Fin (n + 2) // i.1 < j.1}, M j.1) ^ 2)) * ‖z‖ ^ 2
    rw [hprod_eq]
    have hih' : ‖cycleProj Mtail (y - w)‖ ^ 2 ≤ (1 - Ptail) * ‖y - w‖ ^ 2 := hih
    calc ‖cycleProj M z‖ ^ 2
        = ‖cycleProj Mtail (y - w)‖ ^ 2 + ‖w‖ ^ 2 := hT_pyth
      _ ≤ (1 - Ptail) * (‖y‖ ^ 2 - ‖w‖ ^ 2) + ‖w‖ ^ 2 := by rw [← hy_pyth]; linarith [hih']
      _ = (1 - Ptail) * ‖y‖ ^ 2 + Ptail * ‖w‖ ^ 2 := by ring
      _ ≤ (1 - Ptail) * ‖y‖ ^ 2 + Ptail * (α₀ ^ 2 * ‖y‖ ^ 2) := by
          nlinarith [hw_le, hPtail_nn]
      _ = (1 - (1 - α₀ ^ 2) * Ptail) * ‖y‖ ^ 2 := by ring
      _ ≤ (1 - (1 - α₀ ^ 2) * Ptail) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hy_le_z hcoef_nn

/-- Linear isomorphism identifying `(Matrix S S ℝ, weightedFrobeniusInner π)` with
`EuclideanSpace ℝ (S × S)` via `symmetrizedMarkov`. -/
private noncomputable def frobToEuclid {π : S → ℝ} (hπ : FullSupportProbDist π) :
    Matrix S S ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (S × S) where
  toFun M := WithLp.toLp 2 (fun p : S × S ↦ symmetrizedMarkov M π p.1 p.2)
  invFun v := Matrix.of fun x y ↦ √(π y) * v (x, y) / √(π x)
  map_add' A B := by ext ⟨x, y⟩; simp [symmetrizedMarkov_apply]; ring
  map_smul' c A := by ext ⟨x, y⟩; simp [symmetrizedMarkov_apply]; ring
  left_inv M := by
    ext x y
    simp only [Matrix.of_apply, symmetrizedMarkov_apply]
    have hx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos x)).ne'
    have hy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos y)).ne'
    field_simp [hx, hy]
  right_inv v := by
    ext ⟨x, y⟩
    simp only [symmetrizedMarkov_apply, Matrix.of_apply]
    have hx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos x)).ne'
    have hy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ.pos y)).ne'
    field_simp [hx, hy]

omit [DecidableEq S] in
private lemma inner_frobToEuclid {π : S → ℝ} (hπ : FullSupportProbDist π)
    (A B : Matrix S S ℝ) :
    ⟪frobToEuclid hπ A, frobToEuclid hπ B⟫ = weightedFrobeniusInner π A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type,
    weightedFrobeniusInner_eq_frobenius_symmetrizedMarkov hπ.pos]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
    simp only [frobToEuclid, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    ring

omit [DecidableEq S] in
private lemma norm_sq_frobToEuclid {π : S → ℝ} (hπ : FullSupportProbDist π) (A : Matrix S S ℝ) :
    ‖frobToEuclid hπ A‖ ^ 2 = weightedFrobeniusNormSq π A := by
  rw [← real_inner_self_eq_norm_sq, inner_frobToEuclid hπ A A, weightedFrobeniusNormSq_def]

omit [DecidableEq S] in
private lemma frobSubspaceCosine_eq_friedrichsCosine {π : S → ℝ} (hπ : FullSupportProbDist π)
    (M₁ M₂ : Submodule ℝ (Matrix S S ℝ)) :
    frobSubspaceCosine π M₁ M₂ =
      friedrichsCosine (M₁.map (frobToEuclid hπ).toLinearMap)
        (M₂.map (frobToEuclid hπ).toLinearMap) := by
  set e := frobToEuclid hπ
  have hmap_inf : (M₁ ⊓ M₂).map e.toLinearMap =
      M₁.map e.toLinearMap ⊓ M₂.map e.toLinearMap :=
    Submodule.map_inf e.toLinearMap e.injective
  have hmap_orth : ∀ U : Submodule ℝ (Matrix S S ℝ),
      (frobOrthogonal π U).map e.toLinearMap = (U.map e.toLinearMap)ᗮ := by
    intro U
    ext v
    simp only [Submodule.mem_map, Submodule.mem_orthogonal, mem_frobOrthogonal_iff,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨A, hA, rfl⟩ w ⟨B, hB, rfl⟩
      exact (inner_frobToEuclid hπ B A).trans
        ((weightedFrobeniusInner_comm π B A).trans (hA B hB))
    · intro hv
      refine ⟨e.symm v, fun B hB ↦ ?_, e.apply_symm_apply v⟩
      have h1 := hv (e B) ⟨B, hB, rfl⟩
      rw [← e.apply_symm_apply v, inner_frobToEuclid hπ B (e.symm v),
        weightedFrobeniusInner_comm π B (e.symm v)] at h1
      exact h1
  rw [frobSubspaceCosine_def, friedrichsCosine]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, ← hmap_inf, ← hmap_orth]
  constructor
  · rintro ⟨A₁, ⟨hA₁M, hA₁O⟩, A₂, ⟨hA₂M, hA₂O⟩, h1, h2, rfl⟩
    refine ⟨e A₁, ⟨Submodule.mem_map_of_mem hA₁M, Submodule.mem_map_of_mem hA₁O⟩,
      e A₂, ⟨Submodule.mem_map_of_mem hA₂M, Submodule.mem_map_of_mem hA₂O⟩, ?_, ?_, ?_⟩
    · have hsq : ‖e A₁‖ ^ 2 ≤ 1 := by rw [norm_sq_frobToEuclid hπ A₁]; exact h1
      nlinarith [norm_nonneg (e A₁)]
    · have hsq : ‖e A₂‖ ^ 2 ≤ 1 := by rw [norm_sq_frobToEuclid hπ A₂]; exact h2
      nlinarith [norm_nonneg (e A₂)]
    · rw [inner_frobToEuclid hπ A₁ A₂]
  · rintro ⟨u₁, ⟨hu₁M, hu₁O⟩, u₂, ⟨hu₂M, hu₂O⟩, h1, h2, rfl⟩
    obtain ⟨A₁, hA₁M, rfl⟩ := Submodule.mem_map.mp hu₁M
    obtain ⟨A₂, hA₂M, rfl⟩ := Submodule.mem_map.mp hu₂M
    obtain ⟨A₁', hA₁'O, hA₁eq⟩ := Submodule.mem_map.mp hu₁O
    obtain ⟨A₂', hA₂'O, hA₂eq⟩ := Submodule.mem_map.mp hu₂O
    simp only [LinearEquiv.coe_toLinearMap] at h1 h2 hA₁eq hA₂eq ⊢
    have hA₁O : A₁ ∈ frobOrthogonal π (M₁ ⊓ M₂) := e.injective hA₁eq ▸ hA₁'O
    have hA₂O : A₂ ∈ frobOrthogonal π (M₁ ⊓ M₂) := e.injective hA₂eq ▸ hA₂'O
    refine ⟨A₁, ⟨hA₁M, hA₁O⟩, A₂, ⟨hA₂M, hA₂O⟩, ?_, ?_, ?_⟩
    · rw [← norm_sq_frobToEuclid hπ A₁]; nlinarith [norm_nonneg (e A₁)]
    · rw [← norm_sq_frobToEuclid hπ A₂]; nlinarith [norm_nonneg (e A₂)]
    · rw [inner_frobToEuclid hπ A₁ A₂]

omit [DecidableEq S] in
/-- Non-negativity and upper bound for `frobSubspaceCosine`: $0 \le \alpha(\mathcal{M}_1,
\mathcal{M}_2) \le 1$. -/
theorem frobSubspaceCosine_mem_Icc {π : S → ℝ} (hπ : FullSupportProbDist π)
    (M₁ M₂ : Submodule ℝ (Matrix S S ℝ)) :
    frobSubspaceCosine π M₁ M₂ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [frobSubspaceCosine_eq_friedrichsCosine hπ M₁ M₂]
  exact ⟨friedrichsCosine_nonneg _ _, friedrichsCosine_le_one _ _⟩

omit [DecidableEq S] in
/-- Bounds on the convergence rate: $0 \le \alpha \le 1$. -/
theorem altProjRate_mem_Icc {π : S → ℝ} {m : ℕ} (hπ : FullSupportProbDist π)
    (Qs : Fin m → Matrix S S ℝ) :
    altProjRate π Qs ∈ Set.Icc (0 : ℝ) 1 := by
  rw [altProjRate_def]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hprod_nn : 0 ≤ ∏ i : Fin (m - 1), (1 - (altProjAngleCosine π Qs i) ^ 2) :=
    Finset.prod_nonneg fun i _ ↦ by
      have h := frobSubspaceCosine_mem_Icc hπ (frobSubspace (Qs ⟨i.1, by omega⟩))
        (⨅ j : {j : Fin m // i.1 < j.1}, frobSubspace (Qs j.1))
      rw [← altProjAngleCosine_def] at h
      nlinarith [h.1, h.2]
  exact Real.sqrt_le_one.mpr (by linarith)

/-- Corollary (Section 4.2, Deutsch Theorem 9.33): for $P \in \mathcal{L}(\pi)$ and
$Q_0, \ldots, Q_{m-1} \in \mathcal{I}(\pi) \cap \mathcal{L}$, after $n$ full alternating
projection cycles,
$\|R_{mn} - R_\infty\|_F \le \alpha^n \|P\|_F$. -/
theorem weightedFrobeniusNormSq_altProjSeq_cycle_le {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k)) (n : ℕ) :
    Real.sqrt (weightedFrobeniusNormSq π
        (altProjSeq π hm Qs P (m * n) - altProjLimit π hm Qs P)) ≤
      (altProjRate π Qs) ^ n * Real.sqrt (weightedFrobeniusNormSq π P) := by
  set e := frobToEuclid hπ
  set M : Fin m → Submodule ℝ (EuclideanSpace ℝ (S × S)) :=
    fun k ↦ (frobSubspace (Qs k)).map e.toLinearMap
  set F : Submodule ℝ (EuclideanSpace ℝ (S × S)) := ⨅ k : Fin m, M k
  -- Step 1: (M k).starProjection (e A) = e (frobProj (Qs k) A)
  have hproj_eq : ∀ (k : Fin m) (A : Matrix S S ℝ),
      (M k).starProjection (e A) = e (frobProj (Qs k) A) := by
    intro k A
    have hmem : e (frobProj (Qs k) A) ∈ M k :=
      Submodule.mem_map_of_mem (frobProj_mem_frobSubspace (hQ k).mul_self A)
    have horth : e A - e (frobProj (Qs k) A) ∈ (M k)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨B, hB, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap]
      rw [← map_sub, inner_frobToEuclid hπ B (A - frobProj (Qs k) A),
        weightedFrobeniusInner_comm]
      have hBf : frobProj (Qs k) B = B := by
        rw [frobProj_def, ← (mem_frobSubspace_iff _ B).mp hB]
        ext x y; simp; ring
      have hsub : A - frobProj (Qs k) A = A + (-1 : ℝ) • frobProj (Qs k) A := by
        simp [sub_eq_add_neg]
      rw [hsub, weightedFrobeniusInner_add_left, weightedFrobeniusInner_smul_left,
        weightedFrobeniusInner_frobProj_left hπ (hQ k) A B, hBf]
      ring
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp horth u hu
  -- Step 2: cycleProj M (e (R (m * k))) = e (R (m * (k + 1)))
  have hcycle_step : ∀ (t : ℕ) (A : Matrix S S ℝ),
      IsReversibleMeasure A π →
      e (altProjSeq π hm Qs A m) = cycleProj M (e A) := by
    intro _ A hArev
    have hproj_congr : ∀ {U V : Submodule ℝ (EuclideanSpace ℝ (S × S))} (_ : U = V)
        (x : EuclideanSpace ℝ (S × S)), U.starProjection x = V.starProjection x := by
      rintro U _ rfl x; rfl
    have hgen : ∀ (r d : ℕ) (hdr : d + r ≤ m) (B : Matrix S S ℝ),
        IsReversibleMeasure B π →
        ∀ (Msub : Fin r → Submodule ℝ (EuclideanSpace ℝ (S × S))),
        (∀ j : Fin r, Msub j = M ⟨d + j.1, by omega⟩) →
        cycleProj Msub (e B) =
          e (Nat.rec B (fun j acc ↦ frobProj (Qs ⟨(d + j) % m, Nat.mod_lt _ hm⟩) acc) r) := by
      intro r
      induction r with
      | zero => intro _ _ B _ _ _; rfl
      | succ r ihr =>
        intro d hdr B hBrev Msub hMsub
        simp only [cycleProj, ContinuousLinearMap.comp_apply]
        have hdlt : d < m := by omega
        have hM0 : Msub 0 = M ⟨d, hdlt⟩ := by
          have := hMsub 0; simpa using this
        rw [hproj_congr hM0, hproj_eq ⟨d, hdlt⟩ B]
        have hB1rev : IsReversibleMeasure (frobProj (Qs ⟨d, hdlt⟩) B) π := by
          have h := isReversibleMeasure_piQMix hπ hBrev (hQ ⟨d, hdlt⟩) (1 / 2 : ℝ)
          convert h using 1; rw [frobProj_def, piQMix_def, smul_add]; norm_num
        have hrec := ihr (d + 1) (by omega) (frobProj (Qs ⟨d, hdlt⟩) B) hB1rev
          (fun j ↦ Msub j.succ) (fun j ↦ by
            rw [hMsub j.succ]; congr 1; apply Fin.ext; dsimp; omega)
        rw [hrec]
        congr 1
        have hstep : ∀ (k : ℕ) (X : Matrix S S ℝ),
            Nat.rec (motive := fun _ ↦ Matrix S S ℝ) (frobProj (Qs ⟨d, hdlt⟩) X)
              (fun j acc ↦ frobProj (Qs ⟨(d + 1 + j) % m, Nat.mod_lt _ hm⟩) acc) k =
            Nat.rec (motive := fun _ ↦ Matrix S S ℝ) X
              (fun j acc ↦ frobProj (Qs ⟨(d + j) % m, Nat.mod_lt _ hm⟩) acc) (k + 1) := by
          intro k
          induction k with
          | zero =>
            intro X
            change frobProj (Qs ⟨d, hdlt⟩) X = frobProj (Qs ⟨(d + 0) % m, Nat.mod_lt _ hm⟩) X
            congr 1; congr 1; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt hdlt]
          | succ k ihk =>
            intro X
            simp only [ihk X]
            congr 1; congr 1; apply Fin.ext; dsimp; congr 1; omega
        exact hstep r B
    have h0 := hgen m 0 (by omega) A hArev M (fun j ↦ by congr 1; apply Fin.ext; simp)
    rw [h0]
    congr 1
    have hrec_eq : ∀ k : ℕ, altProjSeq π hm Qs A k =
        Nat.rec A (fun j acc ↦ frobProj (Qs ⟨(0 + j) % m, Nat.mod_lt _ hm⟩) acc) k := by
      intro k
      induction k with
      | zero => simp [altProjSeq_zero]
      | succ k ihk =>
        rw [altProjSeq_eq_frobProj hm hπ hArev hQ k, ihk]
        simp
    exact hrec_eq m
  have hshift_mul : ∀ k : ℕ,
      altProjSeq π hm Qs P (m * (k + 1)) = altProjSeq π hm Qs (altProjSeq π hm Qs P (m * k)) m := by
    intro k
    have hgen : ∀ r : ℕ,
        altProjSeq π hm Qs P (m * k + r) = altProjSeq π hm Qs (altProjSeq π hm Qs P (m * k)) r := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [← Nat.add_assoc, altProjSeq_succ, altProjSeq_succ, ihr]
        congr 1; congr 1; apply Fin.ext; exact Nat.mul_add_mod m k r
    simpa [Nat.mul_succ] using hgen m
  -- Step 3: e (altProjLimit) = F.starProjection (e P)
  have hL_proj : e (altProjLimit π hm Qs P) = F.starProjection (e P) := by
    have hL_frob := (altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst).2.2.2
    have hmem : e (altProjLimit π hm Qs P) ∈ F := by
      rw [Submodule.mem_iInf]
      intro k
      exact Submodule.mem_map_of_mem
        ((mem_frobSubspace_iff _ _).mpr ((mem_commonFrobSubspace_iff Qs _).mp hL_frob k))
    have horth : ∀ u ∈ F, ⟪e P - e (altProjLimit π hm Qs P), u⟫ = 0 := by
      intro u hu
      have hu_frob : e.symm u ∈ commonFrobSubspace Qs := by
        rw [mem_commonFrobSubspace_iff]
        intro k
        obtain ⟨B, hB, hBeq⟩ := Submodule.mem_map.mp ((Submodule.mem_iInf _).mp hu k)
        simp only [LinearEquiv.coe_toLinearMap] at hBeq
        have hBe : e.symm u = B := by rw [← hBeq, e.symm_apply_apply]
        rw [hBe]; exact (mem_frobSubspace_iff _ _).mp hB
      have hL_add : altProjLimit π hm Qs P + e.symm u ∈ commonFrobSubspace Qs :=
        Submodule.add_mem _ hL_frob hu_frob
      have hpyth :=
        weightedFrobeniusNormSq_altProjSeq_pythagorean_altProjLimit hm hπ hP hrev hQ hQst hL_add 0
      simp only [altProjSeq_zero] at hpyth
      rw [← norm_sq_frobToEuclid hπ, ← norm_sq_frobToEuclid hπ, ← norm_sq_frobToEuclid hπ,
        map_sub, map_sub, map_sub, map_add, e.apply_symm_apply] at hpyth
      have hsub1 : e P - (e (altProjLimit π hm Qs P) + u) =
          (e P - e (altProjLimit π hm Qs P)) - u := by abel
      have hsub2 : e (altProjLimit π hm Qs P) - (e (altProjLimit π hm Qs P) + u) = -u := by abel
      rw [hsub1, hsub2, norm_sub_sq_real, norm_neg] at hpyth
      linarith
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm
  -- Step 4: Match the rate constant with Deutsch's bound
  have hrate_sq : (altProjRate π Qs) ^ 2 =
      1 - ∏ i : Fin (m - 1),
        (1 - friedrichsCosine (M ⟨i.1, by omega⟩)
          (⨅ j : {j : Fin m // i.1 < j.1}, M j.1) ^ 2) := by
    have hprod_le : ∏ i : Fin (m - 1), (1 - (altProjAngleCosine π Qs i) ^ 2) ≤ 1 :=
      prod_le_one_of_mem_Icc Finset.univ _
        (fun i _ ↦ by
          have h := frobSubspaceCosine_mem_Icc hπ (frobSubspace (Qs ⟨i.1, by omega⟩))
            (⨅ j : {j : Fin m // i.1 < j.1}, frobSubspace (Qs j.1))
          rw [← altProjAngleCosine_def] at h; nlinarith [h.1, h.2])
        (fun i _ ↦ by nlinarith [sq_nonneg (altProjAngleCosine π Qs i)])
    rw [altProjRate_def, Real.sq_sqrt (by linarith)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; congr 1
    rw [altProjAngleCosine_def, frobSubspaceCosine_eq_friedrichsCosine hπ]
    congr 1
    ext v
    simp only [M, Submodule.mem_map, Submodule.mem_iInf, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨A, hA, rfl⟩ j
      exact ⟨A, hA j, rfl⟩
    · intro h
      refine ⟨e.symm v, fun j ↦ ?_, e.apply_symm_apply v⟩
      obtain ⟨A, hA, hAeq⟩ := h j
      have : e.symm v = A := by rw [← hAeq, e.symm_apply_apply]
      rwa [this]
  -- Step 5: Induct on n to get ‖e (R (m * n) - R_∞)‖ ≤ α^n * ‖e (P - R_∞)‖ ≤ α^n * ‖e P‖
  have hiter : ∀ k : ℕ,
      e (altProjSeq π hm Qs P (m * k) - altProjLimit π hm Qs P) ∈ Fᗮ ∧
      ‖e (altProjSeq π hm Qs P (m * k) - altProjLimit π hm Qs P)‖ ^ 2 ≤
        ((altProjRate π Qs) ^ 2) ^ k * ‖e P - e (altProjLimit π hm Qs P)‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, altProjSeq_zero, pow_zero, one_mul, map_sub]
      refine ⟨?_, le_rfl⟩
      rw [hL_proj, Submodule.mem_orthogonal]
      intro u hu
      rw [inner_sub_right, ← starProjection_inner_left,
        Submodule.starProjection_eq_self_iff.mpr hu, sub_self]
    | succ k ih =>
      have hL_fix : cycleProj M (e (altProjLimit π hm Qs P)) = e (altProjLimit π hm Qs P) := by
        have hL_rev := (altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst).2.1
        have hL_frob := (altProjLimit_mem_reversible_and_common hm hπ hP hrev hQ hQst).2.2.2
        have hR_L : ∀ r : ℕ, altProjSeq π hm Qs (altProjLimit π hm Qs P) r =
            altProjLimit π hm Qs P := by
          intro r
          induction r with
          | zero => exact altProjSeq_zero _ _ _ _
          | succ r ihr =>
            rw [altProjSeq_eq_frobProj hm hπ hL_rev hQ r, ihr, frobProj_def,
              ← (mem_commonFrobSubspace_iff Qs _).mp hL_frob ⟨r % m, Nat.mod_lt r hm⟩]
            ext x y; simp; ring
        rw [← hcycle_step 0 (altProjLimit π hm Qs P) hL_rev, hR_L m]
      have hstep_eq : e (altProjSeq π hm Qs P (m * (k + 1)) - altProjLimit π hm Qs P) =
          cycleProj M (e (altProjSeq π hm Qs P (m * k) - altProjLimit π hm Qs P)) := by
        rw [map_sub, map_sub, hshift_mul k,
          hcycle_step 0 _ (isReversibleMeasure_altProjSeq hm hπ hrev hQ (m * k)),
          map_sub, hL_fix]
      have horth_next : e (altProjSeq π hm Qs P (m * (k + 1)) - altProjLimit π hm Qs P) ∈ Fᗮ := by
        rw [hstep_eq, Submodule.mem_orthogonal]
        intro v hv
        rw [real_inner_comm, cycleProj_inner_eq_of_mem_iInf M _ v hv, real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp ih.1 v hv
      have hdeutsch := deutsch_cycle_norm_sq_le hm M _ ih.1
      rw [← hrate_sq, ← hstep_eq] at hdeutsch
      refine ⟨horth_next, ?_⟩
      calc ‖e (altProjSeq π hm Qs P (m * (k + 1)) - altProjLimit π hm Qs P)‖ ^ 2
          ≤ (altProjRate π Qs) ^ 2 *
              ‖e (altProjSeq π hm Qs P (m * k) - altProjLimit π hm Qs P)‖ ^ 2 := hdeutsch
        _ ≤ (altProjRate π Qs) ^ 2 *
              (((altProjRate π Qs) ^ 2) ^ k * ‖e P - e (altProjLimit π hm Qs P)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
        _ = ((altProjRate π Qs) ^ 2) ^ (k + 1) * ‖e P - e (altProjLimit π hm Qs P)‖ ^ 2 := by
            rw [pow_succ']; ring
  have hP_sub_le : ‖e P - e (altProjLimit π hm Qs P)‖ ^ 2 ≤ ‖e P‖ ^ 2 := by
    have h0_frob : (0 : Matrix S S ℝ) ∈ commonFrobSubspace Qs := Submodule.zero_mem _
    have hpyth := weightedFrobeniusNormSq_altProjSeq_pythagorean_altProjLimit hm hπ hP hrev hQ hQst
      h0_frob 0
    simp only [altProjSeq_zero, sub_zero] at hpyth
    rw [← norm_sq_frobToEuclid hπ, ← norm_sq_frobToEuclid hπ, ← norm_sq_frobToEuclid hπ,
      map_sub] at hpyth
    have hnn := sq_nonneg ‖e (altProjLimit π hm Qs P)‖
    linarith
  have hmain := (hiter n).2
  rw [← norm_sq_frobToEuclid hπ, ← norm_sq_frobToEuclid hπ,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsq_le : ‖e (altProjSeq π hm Qs P (m * n) - altProjLimit π hm Qs P)‖ ^ 2 ≤
      ((altProjRate π Qs) ^ n * ‖e P‖) ^ 2 := by
    have hpow : ((altProjRate π Qs) ^ n * ‖e P‖) ^ 2 =
        ((altProjRate π Qs) ^ 2) ^ n * ‖e P‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
    rw [hpow]
    exact hmain.trans (mul_le_mul_of_nonneg_left hP_sub_le (pow_nonneg (sq_nonneg _) n))
  have hα_nn : 0 ≤ (altProjRate π Qs) ^ n * ‖e P‖ :=
    mul_nonneg (pow_nonneg (altProjRate_mem_Icc hπ Qs).1 n) (norm_nonneg _)
  nlinarith [norm_nonneg (e (altProjSeq π hm Qs P (m * n) - altProjLimit π hm Qs P))]

omit [DecidableEq S] in
/-- Crude Frobenius norm bound (Section 4.2): for any $\pi$-reversible stochastic matrix $P$,
$\|P\|_{F,\pi}^2 \le |\mathcal{X}|$, and hence $\|P\|_{F,\pi} \le \sqrt{|\mathcal{X}|}$. -/
theorem weightedFrobeniusNormSq_le_card_of_reversible {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) :
    weightedFrobeniusNormSq π P ≤ (Fintype.card S : ℝ) := by
  rw [weightedFrobeniusNormSq_eq_sum]
  calc ∑ x : S, ∑ y : S, (π x / π y) * P x y ^ 2
      = ∑ x : S, ∑ y : S, P y x * P x y := by
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        have hdb := hrev x y
        field_simp [hπ.ne_zero y]
        rw [sq, ← mul_assoc, hdb]
        ring
    _ ≤ ∑ x : S, ∑ y : S, P x y := by
        refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
        have hle1 : P y x ≤ 1 := by
          calc P y x ≤ ∑ z : S, P y z := single_le_sum (fun z _ ↦ hP.nonneg y z) (mem_univ x)
            _ = 1 := hP.row_sum y
        nlinarith [hP.nonneg x y]
    _ = (Fintype.card S : ℝ) := by
        simp_rw [hP.row_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Section 4.2, step-count complexity bound: if $0 < \alpha < 1$ and $\varepsilon > 0$, then
after $t = m n$ alternating projection steps with
$t \ge m \frac{\log(\sqrt{|\mathcal{X}|} / \varepsilon)}{\log(1/\alpha)}$, we have
$\|R_t - R_\infty\|_F \le \varepsilon$. -/
theorem weightedFrobeniusNormSq_altProjSeq_le_of_steps {π : S → ℝ} {m : ℕ} (hm : 0 < m)
    {Qs : Fin m → Matrix S S ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hQ : ∀ k : Fin m, IsIsometricInvolution π (Qs k))
    (hQst : ∀ k : Fin m, IsStochasticMatrix (Qs k))
    {ε : ℝ} (hε : 0 < ε) (hα0 : 0 < altProjRate π Qs) (hα1 : altProjRate π Qs < 1)
    {n : ℕ} (hn : (m : ℝ) * (Real.log (Real.sqrt (Fintype.card S : ℝ) / ε) /
      Real.log (1 / altProjRate π Qs)) ≤ (m * n : ℝ)) :
    Real.sqrt (weightedFrobeniusNormSq π
        (altProjSeq π hm Qs P (m * n) - altProjLimit π hm Qs P)) ≤ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_pos : 0 < Real.log (1 / altProjRate π Qs) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hα0 |>.mpr hα1)
  have hn_ge : Real.log (Real.sqrt (Fintype.card S : ℝ) / ε) /
      Real.log (1 / altProjRate π Qs) ≤ (n : ℝ) := by
    exact le_of_mul_le_mul_left hn hm_pos
  have hcard_pos : (0 : ℝ) < Real.sqrt (Fintype.card S : ℝ) := by
    have _ : Nonempty S := hπ.isProbDist.nonempty
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hlog_le : Real.log (Real.sqrt (Fintype.card S : ℝ) / ε) ≤
      (n : ℝ) * Real.log (1 / altProjRate π Qs) := by
    rwa [div_le_iff₀ hlog_pos] at hn_ge
  have hexp : Real.sqrt (Fintype.card S : ℝ) / ε ≤ (1 / altProjRate π Qs) ^ n := by
    have h1 : Real.exp (Real.log (Real.sqrt (Fintype.card S : ℝ) / ε)) ≤
        Real.exp ((n : ℝ) * Real.log (1 / altProjRate π Qs)) := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hcard_pos hε),
      show (n : ℝ) * Real.log (1 / altProjRate π Qs) =
        Real.log ((1 / altProjRate π Qs) ^ n) by rw [Real.log_pow],
      Real.exp_log (pow_pos (div_pos zero_lt_one hα0) n)] at h1
    exact h1
  have hαn : (altProjRate π Qs) ^ n * Real.sqrt (Fintype.card S : ℝ) ≤ ε := by
    rw [one_div, inv_pow] at hexp
    have hpos_pow : 0 < (altProjRate π Qs) ^ n := pow_pos hα0 n
    have hmul := mul_le_mul_of_nonneg_left hexp (mul_pos hpos_pow hε).le
    have hlhs : (altProjRate π Qs) ^ n * ε * (Real.sqrt (Fintype.card S : ℝ) / ε) =
        (altProjRate π Qs) ^ n * Real.sqrt (Fintype.card S : ℝ) := by field_simp [hε.ne']
    have hrhs : (altProjRate π Qs) ^ n * ε * ((altProjRate π Qs) ^ n)⁻¹ = ε := by
      field_simp [hpos_pow.ne']
    linarith
  calc Real.sqrt (weightedFrobeniusNormSq π
          (altProjSeq π hm Qs P (m * n) - altProjLimit π hm Qs P))
      ≤ (altProjRate π Qs) ^ n * Real.sqrt (weightedFrobeniusNormSq π P) :=
        weightedFrobeniusNormSq_altProjSeq_cycle_le hm hπ hP hrev hQ hQst n
    _ ≤ (altProjRate π Qs) ^ n * Real.sqrt (Fintype.card S : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (weightedFrobeniusNormSq_le_card_of_reversible hπ hP hrev))
          (pow_nonneg hα0.le n)
    _ ≤ ε := hαn

end ConvergenceRate

end Papers.arxiv_2411_08295
