module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v1), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2408_04385.Bellman

/-!
# Candidate Action Selection Criteria, Disordering Potential, and Policy KL Divergence

Myopic and farsighted performance criteria (Hausdorff distance between aspiration sets, second
raw moment $M^\pi$, and total variance $\mathrm{Var}$), softmin action selection, disordering
potential via trajectory Shannon entropy and softmax optimality, and expected Kullback–Leibler
divergence from a default Markovian policy, formalizing Section 6 of Dima, Fischer, Heitzig, and
Oliver (`arXiv:2408.04385v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.aspirationHausdorffDist`, `aspirationHausdorffDist_eq_zero_iff`:
  Hausdorff distance $d_{\mathrm{H}}(\mathcal{E}_a, \mathcal{E}_s)$ on compact aspirations.
- `Papers.arxiv_2408_04385.stateSecondMoment`, `actionSecondMoment`, `actionTotalVariance`,
  `actionSecondMoment_eq_bellman`, `actionTotalVariance_eq_sub_norm_sq`: Equations (12)–(13).
- `Papers.arxiv_2408_04385.softminActionPMF`, `toReal_softminActionPMF_apply`: Boltzmann
  softmin candidate action selection.
- `Papers.arxiv_2408_04385.stateTrajEntropy`, `fullTrajEntropy`, `actionTrajEntropy`,
  `exists_stateTrajEntropy_ne_fullTrajEntropy`, `fullTrajEntropy_eq_bellman`,
  `stateTrajEntropy_eq_fullTrajEntropy_iff_injOn`: Equations (14)–(16) and equality criterion.
- `Papers.arxiv_2408_04385.maxDisorderingPolicy`, `toReal_maxDisorderingPolicy_apply`,
  `fullTrajEntropy_maxDisorderingPolicy`, `fullTrajEntropy_le_maxDisorderingPolicy`: softmax
  maximally disordering policy (Equations 17–19) and global optimality.
- `Papers.arxiv_2408_04385.not_exists_unprimed_klDiv_fixedPoint`, `stateKLDiv`,
  `actionKLDivEst`, `stateKLDiv_nonneg`, `stateKLDiv_eq_discreteKLDiv`: counterexample to the
  unprimed-state typo in Equation (20) and repaired Equations (20)–(21).

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`, Section 6, lines 835–899):
- Hausdorff distance (line 849): `aspirationHausdorffDist`, `aspirationHausdorffDist_eq_zero_iff`.
- Second moment & variance (lines 851–857, Equations 12–13): `stateSecondMoment`,
  `actionSecondMoment`, `actionTotalVariance`, `actionSecondMoment_eq_bellman`,
  `actionTotalVariance_eq_sub_norm_sq`, `actionTotalVariance_nonneg`.
- Softmin selection (line 872): `softminActionPMF`, `toReal_softminActionPMF_apply`.
- Disordering potential (lines 873–888, Equations 14–19): `TrajectoryFrom.stateSeq`,
  `stateTrajEntropy`, `fullTrajEntropy`, `actionTrajEntropy`, `fullTrajEntropy_eq_bellman`,
  `maxDisorderingPolicy`, `toReal_maxDisorderingPolicy_apply`,
  `fullTrajEntropy_maxDisorderingPolicy`, `fullTrajEntropy_le_maxDisorderingPolicy`.
- Default-policy KL divergence (lines 890–899, Equations 20–21): `stateKLDiv`, `actionKLDivEst`,
  `actionKLDivEst_eq`, `stateKLDiv_eq_notMem`, `stateKLDiv_nonneg`, `stateKLDiv_eq_discreteKLDiv`.

## Formalization Notes

1. Equation (14) (line 876) defines $H^\pi(s_t)$ on the state sequence $S_{>t}$, whereas
   Equations (15)–(16) compute the full action-state trajectory entropy
   (`exists_stateTrajEntropy_ne_fullTrajEntropy`); they agree iff `TrajectoryFrom.stateSeq` is
   injective on the trajectory support (`stateTrajEntropy_eq_fullTrajEntropy_iff_injOn`).
2. Equation (20) (line 895) writes unprimed $s$ in $\mathrm{KL}(s, g(s, a, \mathcal{E}_a, s'))$,
   admitting no fixed point when single-step KL is positive
   (`not_exists_unprimed_klDiv_fixedPoint`); successor state $s'$ yields `stateKLDiv`.
-/

public section

namespace Papers.arxiv_2408_04385

open Set

private lemma sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  simpa using pmfExpect_const p (1 : ℝ)

/-! ### 1. Myopic Performance Criterion: Hausdorff Distance -/

/-- Myopic Hausdorff distance criterion $d_{\mathrm{H}}(\mathcal{E}_a, \mathcal{E}_s)$ between an
action aspiration set and a state aspiration set in $\mathbb{R}^d$ (`MAIN.tex` line 849). -/
noncomputable def aspirationHausdorffDist {d : ℕ}
    (E_a E_s : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.hausdorffDist E_a E_s

theorem aspirationHausdorffDist_def {d : ℕ}
    (E_a E_s : Set (EuclideanSpace ℝ (Fin d))) :
    aspirationHausdorffDist E_a E_s = Metric.hausdorffDist E_a E_s := by rfl

@[simp]
theorem aspirationHausdorffDist_self {d : ℕ} (E_s : Set (EuclideanSpace ℝ (Fin d))) :
    aspirationHausdorffDist E_s E_s = 0 := by
  rw [aspirationHausdorffDist_def, Metric.hausdorffDist_self_zero]

/-- Symmetry of the aspiration Hausdorff distance. -/
theorem aspirationHausdorffDist_comm {d : ℕ}
    (E_a E_s : Set (EuclideanSpace ℝ (Fin d))) :
    aspirationHausdorffDist E_a E_s = aspirationHausdorffDist E_s E_a := by
  rw [aspirationHausdorffDist_def, aspirationHausdorffDist_def, Metric.hausdorffDist_comm]

/-- Nonnegativity of the aspiration Hausdorff distance. -/
theorem aspirationHausdorffDist_nonneg {d : ℕ}
    (E_a E_s : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ aspirationHausdorffDist E_a E_s := by
  rw [aspirationHausdorffDist_def]; exact Metric.hausdorffDist_nonneg

/-- On nonempty compact aspiration sets in $\mathbb{R}^d$, `aspirationHausdorffDist` vanishes iff
the two aspiration sets are equal. -/
theorem aspirationHausdorffDist_eq_zero_iff {d : ℕ}
    {E_a E_s : Set (EuclideanSpace ℝ (Fin d))}
    (hEa : IsCompact E_a) (hEs : IsCompact E_s)
    (hne_a : E_a.Nonempty) (hne_s : E_s.Nonempty) :
    aspirationHausdorffDist E_a E_s = 0 ↔ E_a = E_s := by
  rw [aspirationHausdorffDist_def]
  exact hEa.isClosed.hausdorffDist_zero_iff_eq hEs.isClosed
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      hne_a hne_s hEa.isBounded hEs.isBounded)

/-! ### 2. Farsighted Performance Criterion: Second Raw Moment and Total Variance -/

section SecondMomentAndVariance

variable {S A M : Type*} {E : Environment S A} {d : ℕ}

/-- State second raw moment $\mathbb{E}_{h \sim P_\pi(\cdot \mid m, s)}[\|\tau(h)\|_2^2]$ of the
cumulative evaluation Total from $(m, s)$. -/
noncomputable def stateSecondMoment [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (m : M) (s : S) : ℝ :=
  pmfExpect (trajPMF π m s) (fun h ↦ ‖h.total f‖ ^ 2)

theorem stateSecondMoment_def [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (m : M) (s : S) :
    stateSecondMoment π f m s = pmfExpect (trajPMF π m s) (fun h ↦ ‖h.total f‖ ^ 2) := by rfl

/-- Action second raw moment $M^\pi(s, a, m) = \mathbb{E}_{s' \sim \mathcal{T}(s, a)}
\mathbb{E}_{h \sim P_\pi(\cdot \mid m, s')}[\|f(s, a, s') + \tau(h)\|_2^2]$ (`MAIN.tex` line
853). -/
noncomputable def actionSecondMoment [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) : ℝ :=
  pmfExpect (E.trans s a) (fun s' ↦
    pmfExpect (trajPMF π m s'.1) (fun h ↦ ‖f s a s' + h.total f‖ ^ 2))

theorem actionSecondMoment_def [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) :
    actionSecondMoment π f s a m =
      pmfExpect (E.trans s a) (fun s' ↦
        pmfExpect (trajPMF π m s'.1) (fun h ↦ ‖f s a s' + h.total f‖ ^ 2)) := by rfl

/-- Total Euclidean variance $\mathrm{Var}(s, a, m)$ of the cumulative Total (`MAIN.tex` line
855). -/
noncomputable def actionTotalVariance [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) : ℝ :=
  pmfExpect (E.trans s a) (fun s' ↦
    pmfExpect (trajPMF π m s'.1) (fun h ↦
      ‖(f s a s' + h.total f) - actionVal π f s a m‖ ^ 2))

theorem actionTotalVariance_def [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) :
    actionTotalVariance π f s a m =
      pmfExpect (E.trans s a) (fun s' ↦
        pmfExpect (trajPMF π m s'.1) (fun h ↦
          ‖(f s a s' + h.total f) - actionVal π f s a m‖ ^ 2)) := by rfl

@[simp]
theorem stateSecondMoment_of_mem_termStates [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (m : M) {s : S} (hs : s ∈ E.termStates) :
    stateSecondMoment π f m s = 0 := by
  rw [stateSecondMoment_def, trajPMF_of_mem_termStates π m hs, pmfExpect_pure,
    TrajectoryFrom.total_terminal, norm_zero, sq, mul_zero]

/-- On a non-terminal state $s$, the state second raw moment equals the policy expectation of the
action second raw moment $M^\pi(s, a, m')$. -/
theorem stateSecondMoment_eq_expect_actionSecondMoment [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (m : M) (s : E.NonTerminal) :
    stateSecondMoment π f m s.1 =
      pmfExpect (π.act m s) (fun am ↦ actionSecondMoment π f s am.1 am.2) := by
  rw [stateSecondMoment_def, trajPMF_of_notMem_termStates, pmfExpect_bind]
  refine pmfExpect_congr_support fun am _ ↦ ?_
  rw [pmfExpect_bind, actionSecondMoment_def]
  refine pmfExpect_pmfSupport (E.trans s am.1) _ _ fun _ _ ↦ ?_
  rw [pmfExpect_map]; simp only [TrajectoryFrom.total_step]

private lemma pmfExpect_inner_right {α : Type*} [Finite α] (p : PMF α)
    (u : EuclideanSpace ℝ (Fin d)) (g : α → EuclideanSpace ℝ (Fin d)) :
    pmfExpect p (fun x ↦ inner ℝ u (g x)) = inner ℝ u (pmfExpect p g) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  simp only [pmfExpect_apply_fintype, smul_eq_mul, inner_sum, inner_smul_right]

private lemma pmfExpect_inner_left {α : Type*} [Finite α] (p : PMF α)
    (g : α → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    pmfExpect p (fun x ↦ inner ℝ (g x) u) = inner ℝ (pmfExpect p g) u := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  simp only [pmfExpect_apply_fintype, smul_eq_mul, sum_inner, inner_smul_left, conj_trivial]

/-- Equation (12) (`MAIN.tex` lines 853–854): Bellman recursion for $M^\pi(s, a, m)$. -/
theorem actionSecondMoment_eq_bellman [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) [DecidablePred (· ∈ E.termStates)]
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    actionSecondMoment π f s a m =
      pmfExpect (E.trans s a) (fun s' ↦
        ‖f s a s'‖ ^ 2 + 2 * inner ℝ (f s a s') (stateVal π f m s'.1) +
          if hs' : s'.1 ∈ E.termStates then 0
          else pmfExpect (π.act m ⟨s'.1, hs'⟩)
            (fun am' ↦ actionSecondMoment π f ⟨s'.1, hs'⟩ am'.1 am'.2)) := by
  rw [actionSecondMoment_def]
  refine pmfExpect_congr_support fun s' _ ↦ ?_
  have hexp : (fun h : TrajectoryFrom E M m s'.1 ↦ ‖f s a s' + h.total f‖ ^ 2) =
      fun h ↦ (‖f s a s'‖ ^ 2 + (2 : ℝ) • inner ℝ (f s a s') (h.total f)) + ‖h.total f‖ ^ 2 := by
    ext h; rw [norm_add_sq_real, smul_eq_mul]
  rw [hexp, pmfExpect_add, pmfExpect_add, pmfExpect_const, pmfExpect_smul, pmfExpect_inner_right,
    ← stateVal_def, ← stateSecondMoment_def, smul_eq_mul]
  congr 1; split_ifs with hs'
  · exact stateSecondMoment_of_mem_termStates π f m hs'
  · exact stateSecondMoment_eq_expect_actionSecondMoment π f m ⟨s'.1, hs'⟩

/-- Nonnegativity of the total Euclidean variance $\mathrm{Var}(s, a, m) \ge 0$. -/
theorem actionTotalVariance_nonneg [Finite S]
    (π : MemoryPolicy E M) (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    0 ≤ actionTotalVariance π f s a m := by
  rw [actionTotalVariance_def, pmfExpect_def]
  refine tsum_nonneg fun _ ↦ smul_nonneg ENNReal.toReal_nonneg ?_
  rw [pmfExpect_def]
  exact tsum_nonneg fun _ ↦ smul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Equation (13) (`MAIN.tex` line 855): $\mathrm{Var}(s, a, m) = M^\pi(s, a, m) -
\|Q^\pi(s, a, m)\|_2^2$. -/
theorem actionTotalVariance_eq_sub_norm_sq [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (s : E.NonTerminal) (a : A) (m : M) :
    actionTotalVariance π f s a m =
      actionSecondMoment π f s a m - ‖actionVal π f s a m‖ ^ 2 := by
  set q := actionVal π f s a m
  have hinner : ∀ s' : E.NonInitial,
      pmfExpect (trajPMF π m s'.1) (fun h ↦ ‖(f s a s' + h.total f) - q‖ ^ 2) =
        pmfExpect (trajPMF π m s'.1) (fun h ↦ ‖f s a s' + h.total f‖ ^ 2) +
          ((-2 : ℝ) • inner ℝ (f s a s' + stateVal π f m s'.1) q + ‖q‖ ^ 2) := fun s' ↦ by
    have hexp : (fun h : TrajectoryFrom E M m s'.1 ↦ ‖(f s a s' + h.total f) - q‖ ^ 2) =
        fun h ↦ ‖f s a s' + h.total f‖ ^ 2 +
          ((-2 : ℝ) • inner ℝ (f s a s' + h.total f) q + ‖q‖ ^ 2) := by
      ext h; rw [norm_sub_sq_real, smul_eq_mul]; ring
    rw [hexp, pmfExpect_add, pmfExpect_add, pmfExpect_smul, pmfExpect_inner_left, pmfExpect_add,
      pmfExpect_const, pmfExpect_const, ← stateVal_def]
  rw [actionTotalVariance_def, funext hinner, pmfExpect_add, pmfExpect_add, pmfExpect_smul,
    pmfExpect_inner_left, pmfExpect_const, ← actionSecondMoment_def, ← actionVal_def,
    real_inner_self_eq_norm_sq q, smul_eq_mul]
  ring

end SecondMomentAndVariance

/-! ### 3. Softmin Candidate Action Selection -/

/-- Boltzmann softmin action-selection distribution $\pi_i(a \in S_i) \propto
\exp(-\beta \sum_j \alpha_j g_j(a))$ on a nonempty finite candidate subset $S_i \subseteq A$
(`MAIN.tex` line 872). -/
noncomputable def softminActionPMF {A : Type*} {k : ℕ} (S_i : Set A)
    [Fintype {a : A // a ∈ S_i}] (hS : S_i.Nonempty) (β : ℝ) (α : Fin k → ℝ)
    (g : Fin k → A → ℝ) : PMF {a : A // a ∈ S_i} :=
  let _ : Nonempty {a : A // a ∈ S_i} := hS.to_subtype
  ProbabilityTheory.gibbsPMF 1 (fun a : {a : A // a ∈ S_i} ↦ -β * ∑ j : Fin k, α j * g j a.1)

/-- Explicit Boltzmann probability mass formula for `softminActionPMF` (`MAIN.tex` line 872). -/
theorem toReal_softminActionPMF_apply {A : Type*} {k : ℕ} (S_i : Set A)
    [Fintype {a : A // a ∈ S_i}] (hS : S_i.Nonempty) (β : ℝ) (α : Fin k → ℝ)
    (g : Fin k → A → ℝ) (a : {a : A // a ∈ S_i}) :
    (softminActionPMF S_i hS β α g a).toReal =
      Real.exp (-β * ∑ j : Fin k, α j * g j a.1) /
        ∑ b : {x : A // x ∈ S_i}, Real.exp (-β * ∑ j : Fin k, α j * g j b.1) := by
  let _ : Nonempty {a : A // a ∈ S_i} := hS.to_subtype
  change (ProbabilityTheory.gibbsPMF 1 _ a).toReal = _
  rw [ProbabilityTheory.toReal_gibbsPMF_apply, ProbabilityTheory.gibbsWeight_def]
  simp only [div_one]

/-- Every adequate action in $S_i$ receives strictly positive probability under
`softminActionPMF`. -/
theorem toReal_softminActionPMF_pos {A : Type*} {k : ℕ} (S_i : Set A)
    [Fintype {a : A // a ∈ S_i}] (hS : S_i.Nonempty) (β : ℝ) (α : Fin k → ℝ)
    (g : Fin k → A → ℝ) (a : {a : A // a ∈ S_i}) :
    0 < (softminActionPMF S_i hS β α g a).toReal := by
  let _ : Nonempty {a : A // a ∈ S_i} := hS.to_subtype
  change 0 < (ProbabilityTheory.gibbsPMF 1 _ a).toReal
  rw [ProbabilityTheory.toReal_gibbsPMF_apply]; exact ProbabilityTheory.gibbsWeight_pos 1 _ a

/-! ### 4. Safety Criterion 1: Disordering Potential and Trajectory Shannon Entropy -/

namespace TrajectoryFrom

variable {S A M : Type*} {E : Environment S A}

/-- Sequence of future states $(s_1, \dots, s_T)$ visited along a trajectory (`MAIN.tex` line
874). -/
def stateSeq : ∀ {m : M} {s : S}, TrajectoryFrom E M m s → List S
  | _, _, .terminal _ => []
  | _, _, .step _ _ _ _ s' _ rest => s'.1 :: rest.stateSeq

@[simp]
theorem stateSeq_terminal {m : M} {s : S} (hs : s ∈ E.termStates) :
    (TrajectoryFrom.terminal hs : TrajectoryFrom E M m s).stateSeq = [] := by rfl

@[simp]
theorem stateSeq_step (m : M) {s : S} (hs : s ∉ E.termStates) (a : A) (m' : M)
    (s' : E.NonInitial) (htr : E.trans ⟨s, hs⟩ a s' ≠ 0) (rest : TrajectoryFrom E M m' s'.1) :
    (TrajectoryFrom.step m hs a m' s' htr rest).stateSeq = s'.1 :: rest.stateSeq := by rfl

@[simp]
theorem length_stateSeq {m : M} {s : S} (h : TrajectoryFrom E M m s) :
    h.stateSeq.length = h.length := by
  induction h with
  | terminal _ => simp
  | step _ _ _ _ _ _ _ ih => simp [ih]

theorem length_stateSeq_le_maxStepsToTerm [Finite S] {m : M} {s : S}
    (h : TrajectoryFrom E M m s) : h.stateSeq.length ≤ E.maxStepsToTerm s :=
  h.length_stateSeq ▸ h.length_le_maxStepsToTerm

end TrajectoryFrom

private def stepTrajTo {S A : Type*} {E : Environment S A} (s : E.NonTerminal)
    (x : Σ (a : A), Σ (v : {v : E.NonInitial // E.trans s a v ≠ 0}),
      TrajectoryFrom E Unit () v.1.1) : TrajectoryFrom E Unit () s.1 :=
  TrajectoryFrom.step () s.2 x.1 () x.2.1.1 x.2.1.2 x.2.2

private def stepTrajInv {S A : Type*} {E : Environment S A} (s : E.NonTerminal) :
    ∀ {m₁ : Unit}, TrajectoryFrom E Unit m₁ s.1 →
      (Σ (a : A), Σ (v : {v : E.NonInitial // E.trans s a v ≠ 0}),
        TrajectoryFrom E Unit () v.1.1)
  | _, .terminal ht => False.elim (s.2 ht)
  | _, .step _ _ a () s' htr rest => ⟨a, ⟨s', htr⟩, rest⟩

private def stepTrajEquiv {S A : Type*} {E : Environment S A} (s : E.NonTerminal) :
    (Σ (a : A), Σ (v : {v : E.NonInitial // E.trans s a v ≠ 0}),
      TrajectoryFrom E Unit () v.1.1) ≃ TrajectoryFrom E Unit () s.1 where
  toFun := stepTrajTo s
  invFun := stepTrajInv s
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := by
    have hgen : ∀ (m₁ : Unit) (h : TrajectoryFrom E Unit m₁ s.1),
        stepTrajTo s (stepTrajInv s h) = h := fun m₁ h ↦ by
      cases h with
      | terminal ht => exact False.elim (s.2 ht)
      | step m₁ _ a m₂ s' htr rest => cases m₁; cases m₂; rfl
    exact hgen ()

section DisorderingPotential

variable {S A : Type*} {E : Environment S A}

/-- Shannon entropy of the future state-sequence distribution $(S_{t+1}, \dots, S_T)$ induced by
Markovian policy `π` from state `s` (Equation 14, `MAIN.tex` line 876). -/
noncomputable def stateTrajEntropy [Finite S] [Finite A] (π : MarkovPolicy E) (s : S) : ℝ :=
  let _ : Fintype (Set.range
      (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := s))) := Fintype.ofFinite _
  InformationTheory.pmfShannonEntropyReal
    ((trajPMF π.toMemoryPolicy () s).map (Set.rangeFactorization TrajectoryFrom.stateSeq))

/-- Shannon entropy $H^\pi(s)$ of the full action-state trajectory distribution
`trajPMF π.toMemoryPolicy () s` induced by Markovian policy `π` from state `s`. -/
noncomputable def fullTrajEntropy [Finite S] [Finite A] (π : MarkovPolicy E) (s : S) : ℝ :=
  let _ : Fintype (TrajectoryFrom E Unit () s) := Fintype.ofFinite _
  InformationTheory.pmfShannonEntropyReal (trajPMF π.toMemoryPolicy () s)

/-- Action trajectory Shannon entropy $H^\pi(s, a) = H(\mathcal{T}(s, a)) +
\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[H^\pi(s')]$ (`MAIN.tex` line 881). -/
noncomputable def actionTrajEntropy [Finite S] [Finite A] (π : MarkovPolicy E)
    (s : E.NonTerminal) (a : A) : ℝ :=
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  InformationTheory.pmfShannonEntropyReal (E.trans s a) +
    pmfExpect (E.trans s a) (fun s' ↦ fullTrajEntropy π s'.1)

private lemma stateTrajEntropy_eq_fintype [Finite S] [Finite A] (π : MarkovPolicy E) (s : S)
    [inst : Fintype (Set.range
      (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := s)))] :
    stateTrajEntropy π s =
      InformationTheory.pmfShannonEntropyReal
        ((trajPMF π.toMemoryPolicy () s).map (Set.rangeFactorization TrajectoryFrom.stateSeq)) := by
  let inst0 : Fintype (Set.range
    (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := s))) := Fintype.ofFinite _
  change @InformationTheory.pmfShannonEntropyReal _ inst0 _ = _
  rw [Subsingleton.elim inst0 inst]

private lemma fullTrajEntropy_eq_fintype [Finite S] [Finite A] (π : MarkovPolicy E) (s : S)
    [inst : Fintype (TrajectoryFrom E Unit () s)] :
    fullTrajEntropy π s =
      InformationTheory.pmfShannonEntropyReal (trajPMF π.toMemoryPolicy () s) := by
  let inst0 : Fintype (TrajectoryFrom E Unit () s) := Fintype.ofFinite _
  change @InformationTheory.pmfShannonEntropyReal _ inst0 _ = _
  rw [Subsingleton.elim inst0 inst]

private lemma actionTrajEntropy_eq_fintype [Finite S] [Finite A] (π : MarkovPolicy E)
    (s : E.NonTerminal) (a : A) [inst : Fintype E.NonInitial] :
    actionTrajEntropy π s a =
      InformationTheory.pmfShannonEntropyReal (E.trans s a) +
        pmfExpect (E.trans s a) (fun s' ↦ fullTrajEntropy π s'.1) := by
  let inst0 : Fintype E.NonInitial := Fintype.ofFinite _
  change @InformationTheory.pmfShannonEntropyReal _ inst0 _ + _ = _
  rw [Subsingleton.elim inst0 inst]

/-- Equation (14) (`MAIN.tex` line 876): `stateTrajEntropy` equals
$\mathbb{E}_{s_{>t} \sim P_\pi}[-\log \Pr(s_{>t} \mid s_t, \pi)]$ on the `List S` pushforward. -/
theorem stateTrajEntropy_eq_expect_neg_log [Finite S] [Finite A]
    (π : MarkovPolicy E) (s : S) :
    stateTrajEntropy π s =
      pmfExpect ((trajPMF π.toMemoryPolicy () s).map TrajectoryFrom.stateSeq)
        (fun l ↦ -Real.log
          (((trajPMF π.toMemoryPolicy () s).map TrajectoryFrom.stateSeq) l).toReal) := by
  classical
  let R := Set.range (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := s))
  let _ : Fintype R := Fintype.ofFinite R
  set p := trajPMF π.toMemoryPolicy () s
  set qR : PMF R := p.map (Set.rangeFactorization TrajectoryFrom.stateSeq)
  set qL : PMF (List S) := p.map TrajectoryFrom.stateSeq
  have hqL : qL = qR.map Subtype.val := by rw [PMF.map_comp]; rfl
  have hval : ∀ y : R, qL y.1 = qR y := fun y ↦ by
    rw [hqL, PMF.map_apply, tsum_eq_single y]
    · simp
    · intro z hz; simp [Subtype.val_injective.ne hz.symm]
  have hsupp : Function.support (fun l : List S ↦ (qL l).toReal • (-Real.log (qL l).toReal)) ⊆
      Set.range (Subtype.val : R → List S) := fun l hl ↦ by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    by_contra hnot
    have h0 : qL l = 0 := by
      rw [hqL, PMF.map_apply]
      refine (tsum_congr fun y ↦ ?_).trans tsum_zero
      have hne : l ≠ y.1 := fun h ↦ hnot (h ▸ y.2)
      simp [hne]
    exact hl (by simp [h0])
  rw [stateTrajEntropy_eq_fintype π s, InformationTheory.pmfShannonEntropyReal_def, pmfExpect_def,
    ← Subtype.val_injective.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hval y, smul_eq_mul, Real.negMulLog_def]; ring

@[simp]
theorem fullTrajEntropy_of_mem_termStates [Finite S] [Finite A] (π : MarkovPolicy E)
    {s : S} (hs : s ∈ E.termStates) :
    fullTrajEntropy π s = 0 := by
  let _ : Fintype (TrajectoryFrom E Unit () s) := Fintype.ofFinite _
  rw [fullTrajEntropy_eq_fintype, trajPMF_of_mem_termStates _ () hs,
    InformationTheory.pmfShannonEntropyReal_pure]

/-- Equation (16) (`MAIN.tex` line 881): $H^\pi(s, a) =
\mathbb{E}_{s' \sim \mathcal{T}(s, a)}[-\log \mathcal{T}(s, a)(s') + H^\pi(s')]$. -/
theorem actionTrajEntropy_eq_expect_neg_log_add [Finite S] [Finite A]
    (π : MarkovPolicy E) (s : E.NonTerminal) (a : A) :
    actionTrajEntropy π s a =
      pmfExpect (E.trans s a)
        (fun s' ↦ -Real.log (E.trans s a s').toReal + fullTrajEntropy π s'.1) := by
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  rw [actionTrajEntropy_eq_fintype, pmfExpect_add]
  refine congrArg (· + _) ?_
  rw [InformationTheory.pmfShannonEntropyReal_def, pmfExpect_apply_fintype]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [smul_eq_mul, Real.negMulLog_def]; ring

private lemma pmfShannonEntropyReal_pmfSupport {X : Type*} [Fintype X] (p : PMF X)
    [Fintype {x : X // p x ≠ 0}] :
    InformationTheory.pmfShannonEntropyReal (pmfSupport p) =
      InformationTheory.pmfShannonEntropyReal p := by
  classical
  rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun x : X ↦ p x ≠ 0)))]
  · exact (Finset.sum_bij (fun (x : {x : X // p x ≠ 0}) _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ by simp)).symm
  · intro x _ hx
    have h0 : p x = 0 := by
      by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [h0]

private lemma pmfShannonEntropyReal_bind_map_of_injective
    {X Z : Type*} {Y : X → Type*} [Fintype X] [∀ x, Fintype (Y x)] [Fintype Z]
    (p : PMF X) (q : ∀ x, PMF (Y x)) (ι : (x : X) → Y x → Z)
    (hinj : Function.Injective (fun xy : Σ x, Y x ↦ ι xy.1 xy.2)) :
    InformationTheory.pmfShannonEntropyReal (p.bind fun x ↦ (q x).map (ι x)) =
      InformationTheory.pmfShannonEntropyReal p +
        pmfExpect p (fun x ↦ InformationTheory.pmfShannonEntropyReal (q x)) := by
  classical
  set w : PMF (Σ x, Y x) := p.bind fun x ↦ (q x).map (Sigma.mk x)
  have hmap : (p.bind fun x ↦ (q x).map (ι x)) = w.map (fun xy ↦ ι xy.1 xy.2) := by
    rw [PMF.map_bind]; congr 1; ext x : 1; rw [PMF.map_comp]; rfl
  have hw : ∀ (x : X) (y : Y x), (w ⟨x, y⟩).toReal = (p x).toReal * (q x y).toReal := fun x y ↦ by
    have h1 : w ⟨x, y⟩ = p x * q x y := by
      rw [PMF.bind_apply, tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp
        · intro y' hy'
          have hne : (⟨x, y⟩ : Σ x, Y x) ≠ ⟨x, y'⟩ :=
            fun h ↦ hy' (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
          simp [hne]
      · intro x' hx'
        have h0 : (q x').map (Sigma.mk x') ⟨x, y⟩ = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun y' ↦ ?_).trans tsum_zero
          have hne : (⟨x, y⟩ : Σ x, Y x) ≠ ⟨x', y'⟩ := fun h ↦ hx' (congrArg Sigma.fst h).symm
          simp [hne]
        rw [h0, mul_zero]
    rw [h1, ENNReal.toReal_mul]
  rw [hmap, InformationTheory.pmfShannonEntropyReal_map_of_injective w hinj,
    InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_sigma]
  have hrow : ∀ x : X, ∑ y : Y x, Real.negMulLog (w ⟨x, y⟩).toReal =
      Real.negMulLog (p x).toReal +
        (p x).toReal * InformationTheory.pmfShannonEntropyReal (q x) := fun x ↦ by
    simp_rw [hw x, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_toReal_pmf, one_mul, ← Finset.mul_sum, ← InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← InformationTheory.pmfShannonEntropyReal_def,
    pmfExpect_apply_fintype]
  rfl

/-- Equation (15) (`MAIN.tex` line 880): on a non-terminal state $s$,
$H^\pi(s) = H(\pi(s)) + \mathbb{E}_{a \sim \pi(s)}[H^\pi(s, a)]$. -/
theorem fullTrajEntropy_eq_bellman [Finite S] [Fintype A]
    (π : MarkovPolicy E) (s : E.NonTerminal) :
    fullTrajEntropy π s.1 =
      InformationTheory.pmfShannonEntropyReal (π s) +
        pmfExpect (π s) (actionTrajEntropy π s) := by
  classical
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  let _ : ∀ a : A, Fintype {u : E.NonInitial // E.trans s a u ≠ 0} := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ u : S, Fintype (TrajectoryFrom E Unit () u) := fun _ ↦ Fintype.ofFinite _
  rw [fullTrajEntropy_eq_fintype]
  have htraj : trajPMF π.toMemoryPolicy () s.1 =
      (π s).bind fun a ↦
        ((pmfSupport (E.trans s a)).bind fun s' ↦
          (trajPMF π.toMemoryPolicy () s'.1.1).map (Sigma.mk s')).map
            (fun sr ↦ stepTrajEquiv s ⟨a, sr⟩) := by
    rw [trajPMF_of_notMem_termStates, MarkovPolicy.toMemoryPolicy_act, PMF.bind_map]
    congr 1; ext a : 1; dsimp only [Function.comp_def]
    rw [PMF.map_bind]; congr 1; ext s' : 1; rw [PMF.map_comp]; rfl
  rw [htraj, pmfShannonEntropyReal_bind_map_of_injective (π s) _ _ (stepTrajEquiv s).injective]
  congr 1; refine pmfExpect_congr_support fun a _ ↦ ?_
  have hinj₂ : Function.Injective
      (fun (xy : Σ (s' : {u : E.NonInitial // E.trans s a u ≠ 0}),
          TrajectoryFrom E Unit () s'.1.1) ↦
        (⟨xy.1, xy.2⟩ : Σ (s' : {u : E.NonInitial // E.trans s a u ≠ 0}),
          TrajectoryFrom E Unit () s'.1.1)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; exact h
  rw [pmfShannonEntropyReal_bind_map_of_injective (pmfSupport (E.trans s a)) _ _ hinj₂,
    pmfShannonEntropyReal_pmfSupport, actionTrajEntropy_eq_fintype]
  congr 1
  exact pmfExpect_pmfSupport (E.trans s a) _ (fun u ↦ fullTrajEntropy π u.1) (fun _ _ ↦ rfl)

/-- Expectation form of Equation (15) (`MAIN.tex` line 880) on non-terminal states:
$H^\pi(s) = \mathbb{E}_{a \sim \pi(s)}[-\log \pi(s)(a) + H^\pi(s, a)]$. -/
theorem fullTrajEntropy_eq_expect_neg_log_add [Finite S] [Finite A]
    (π : MarkovPolicy E) (s : E.NonTerminal) :
    fullTrajEntropy π s.1 =
      pmfExpect (π s) (fun a ↦ -Real.log (π s a).toReal + actionTrajEntropy π s a) := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [fullTrajEntropy_eq_bellman, pmfExpect_add]
  refine congrArg (· + _) ?_
  rw [InformationTheory.pmfShannonEntropyReal_def, pmfExpect_apply_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Real.negMulLog_def]; ring

/-- State-sequence trajectory entropy never exceeds full action-state trajectory entropy. -/
theorem stateTrajEntropy_le_fullTrajEntropy [Finite S] [Finite A]
    (π : MarkovPolicy E) (s : S) :
    stateTrajEntropy π s ≤ fullTrajEntropy π s := by
  let _ : Fintype (TrajectoryFrom E Unit () s) := Fintype.ofFinite _
  let _ : Fintype (Set.range
    (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := s))) := Fintype.ofFinite _
  rw [stateTrajEntropy_eq_fintype, fullTrajEntropy_eq_fintype]
  exact InformationTheory.pmfShannonEntropyReal_map_le _ _

/-- Exact equality characterization between Equation (14) and Equations (15)–(16):
`stateTrajEntropy π s = fullTrajEntropy π s` iff `TrajectoryFrom.stateSeq` is injective on the
positive-probability trajectory support. -/
theorem stateTrajEntropy_eq_fullTrajEntropy_iff_injOn [Finite S] [Finite A]
    (π : MarkovPolicy E) (s : S) :
    stateTrajEntropy π s = fullTrajEntropy π s ↔
      Set.InjOn TrajectoryFrom.stateSeq (trajPMF π.toMemoryPolicy () s).support := by
  let _ : Fintype (TrajectoryFrom E Unit () s) := Fintype.ofFinite _
  let _ : Fintype (Set.range
    (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := s))) := Fintype.ofFinite _
  rw [stateTrajEntropy_eq_fintype, fullTrajEntropy_eq_fintype,
    InformationTheory.pmfShannonEntropyReal_map_eq_iff]
  exact ⟨fun h x₁ hx₁ x₂ hx₂ heq ↦ h hx₁ hx₂ (Subtype.ext heq),
    fun h x₁ hx₁ x₂ hx₂ heq ↦ h hx₁ hx₂ (congrArg Subtype.val heq)⟩

/-- If distinct actions have disjoint transition supports at every non-terminal state, then
`TrajectoryFrom.stateSeq` is globally injective on `TrajectoryFrom E Unit () s`. -/
theorem stateSeq_injective_of_disjoint_support
    (hdisj : ∀ (u : E.NonTerminal) ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ →
      Disjoint (E.trans u a₁).support (E.trans u a₂).support)
    (s : S) :
    Function.Injective (TrajectoryFrom.stateSeq : TrajectoryFrom E Unit () s → List S) := by
  suffices ∀ {m : Unit} {u : S},
      Function.Injective (TrajectoryFrom.stateSeq : TrajectoryFrom E Unit m u → List S) from this
  intro m u h₁
  induction h₁ with
  | terminal ht₁ =>
    intro h₂ _
    cases h₂ with
    | terminal _ => rfl
    | step _ hs₂ _ _ _ _ _ => exact False.elim (hs₂ ht₁)
  | step m₁ hs₁ a₁ m'₁ s'₁ htr₁ rest₁ ih =>
    intro h₂ hseq
    cases h₂ with
    | terminal ht₂ => exact False.elim (hs₁ ht₂)
    | step m₂ _ a₂ m'₂ s'₂ htr₂ rest₂ =>
      cases m'₁; cases m'₂
      simp only [TrajectoryFrom.stateSeq_step, List.cons.injEq] at hseq
      have hs'_eq : s'₁ = s'₂ := Subtype.ext hseq.1
      subst hs'_eq
      have ha_eq : a₁ = a₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj ⟨_, hs₁⟩ hne)
          ((PMF.mem_support_iff _ _).mpr htr₁) ((PMF.mem_support_iff _ _).mpr htr₂)
      subst ha_eq
      rw [ih hseq.2]

/-- Under disjoint transition supports for distinct actions, `stateTrajEntropy` and
`fullTrajEntropy` coincide for every Markovian policy and state. -/
theorem stateTrajEntropy_eq_fullTrajEntropy_of_disjoint_support [Finite S] [Finite A]
    (hdisj : ∀ (u : E.NonTerminal) ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ →
      Disjoint (E.trans u a₁).support (E.trans u a₂).support)
    (π : MarkovPolicy E) (s : S) :
    stateTrajEntropy π s = fullTrajEntropy π s :=
  (stateTrajEntropy_eq_fullTrajEntropy_iff_injOn π s).mpr
    (stateSeq_injective_of_disjoint_support hdisj s).injOn

/-- Canonical 1-step two-action acyclic environment on `Fin 2` (`initState = 0`,
`termStates = {1}`), where both actions `0, 1` transition deterministically to `1`. -/
noncomputable def twoActionOneStepEnv : Environment (Fin 2) (Fin 2) where
  initState := 0
  termStates := {1}
  termStates_nonempty := ⟨1, rfl⟩
  trans _ _ := PMF.pure ⟨1, by decide⟩
  acyclic := by
    have hstep : ∀ u v : Fin 2,
        (∃ (hu : u ∉ ({1} : Set (Fin 2))) (a : Fin 2) (hv : v ≠ (0 : Fin 2)),
          (PMF.pure ⟨1, by decide⟩ : PMF {s' : Fin 2 // s' ≠ 0}) ⟨v, hv⟩ ≠ 0) →
        u = 0 ∧ v = 1 := by
      rintro u v ⟨hu, _, hv, _⟩; fin_cases u <;> fin_cases v <;> simp_all
    have htrans : ∀ u v : Fin 2,
        Relation.TransGen (fun x y ↦ ∃ (hx : x ∉ ({1} : Set (Fin 2))) (a : Fin 2)
          (hy : y ≠ (0 : Fin 2)),
          (PMF.pure ⟨1, by decide⟩ : PMF {s' : Fin 2 // s' ≠ 0}) ⟨y, hy⟩ ≠ 0) u v →
        u = 0 ∧ v = 1 := fun _ _ h ↦ by
      induction h with
      | single h1 => exact hstep _ _ h1
      | tail _ h2 ih => have := (hstep _ _ h2).1; omega
    intro s hs; obtain ⟨_, _⟩ := htrans s s hs; omega

@[simp]
theorem twoActionOneStepEnv_initState : twoActionOneStepEnv.initState = 0 := by rfl

@[simp]
theorem twoActionOneStepEnv_termStates : twoActionOneStepEnv.termStates = {1} := by rfl

@[simp]
theorem twoActionOneStepEnv_trans (s : twoActionOneStepEnv.NonTerminal) (a : Fin 2) :
    twoActionOneStepEnv.trans s a = PMF.pure ⟨1, by decide⟩ := by rfl

/-- Counterexample showing `stateTrajEntropy` (Equation 14) and `fullTrajEntropy` (Equations
15–16) disagree on `twoActionOneStepEnv` under the uniform Markovian policy (`0` vs. `log 2`). -/
theorem exists_stateTrajEntropy_ne_fullTrajEntropy :
    ∃ (E : Environment (Fin 2) (Fin 2)) (π : MarkovPolicy E),
      E.initState = 0 ∧ E.termStates = {1} ∧
        stateTrajEntropy π 0 = 0 ∧
        fullTrajEntropy π 0 = Real.log 2 ∧
        stateTrajEntropy π 0 ≠ fullTrajEntropy π 0 := by
  let E := twoActionOneStepEnv
  let π : MarkovPolicy E := fun _ ↦ PMF.uniformFintype (Fin 2)
  have h0_nt : (0 : Fin 2) ∉ E.termStates := by simp [E]
  have hst : stateTrajEntropy π 0 = 0 := by
    have hconst : ∀ {m : Unit} (h : TrajectoryFrom E Unit m 0), h.stateSeq = [1] := fun h ↦ by
      cases h with
      | terminal hs => simp [E] at hs
      | step _ _ _ _ s' _ rest =>
        have hs' : s'.1 = 1 := by
          rcases s' with ⟨v, hv⟩; fin_cases v <;> [exact False.elim (hv rfl); rfl]
        cases rest with
        | terminal _ => simp [hs']
        | step _ hs_r _ _ _ _ _ => exact False.elim (hs_r (by simp [E, hs']))
    let R := Set.range (TrajectoryFrom.stateSeq (E := E) (M := Unit) (m := ()) (s := 0))
    let _ : Fintype R := Fintype.ofFinite R
    let h₀ : TrajectoryFrom E Unit () 0 :=
      .step () h0_nt 0 () ⟨1, by decide⟩ (by simp [E]) (.terminal (by simp [E]))
    let y₀ : R := ⟨[1], h₀, hconst h₀⟩
    have hsub : ∀ y : R, y = y₀ := fun ⟨_, h, hl⟩ ↦ Subtype.ext (hl ▸ hconst h)
    have hpure : (trajPMF π.toMemoryPolicy () 0).map
        (Set.rangeFactorization TrajectoryFrom.stateSeq) = PMF.pure y₀ := by
      ext y; rcases hsub y with rfl
      have h1 := ((trajPMF π.toMemoryPolicy () 0).map
        (Set.rangeFactorization TrajectoryFrom.stateSeq)).tsum_coe
      rw [tsum_eq_single y₀ (fun z hz ↦ False.elim (hz (hsub z)))] at h1; simp [h1]
    rw [stateTrajEntropy_eq_fintype, hpure, InformationTheory.pmfShannonEntropyReal_pure]
  have hfl : fullTrajEntropy π 0 = Real.log 2 := by
    rw [fullTrajEntropy_eq_bellman π ⟨0, h0_nt⟩]
    have hact0 : ∀ a : Fin 2, actionTrajEntropy π ⟨0, h0_nt⟩ a = 0 := fun a ↦ by
      have hexp0 : pmfExpect (E.trans ⟨0, h0_nt⟩ a) (fun s' ↦ fullTrajEntropy π s'.1) = 0 := by
        rw [twoActionOneStepEnv_trans, pmfExpect_pure]; simp [E]
      let _ : Fintype E.NonInitial := Fintype.ofFinite _
      rw [actionTrajEntropy_eq_fintype, hexp0, add_zero, twoActionOneStepEnv_trans,
        InformationTheory.pmfShannonEntropyReal_pure]
    have hunif := (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
      (PMF.uniformFintype (Fin 2))).mpr rfl
    simpa [π, hact0] using hunif
  exact ⟨E, π, by simp [E], by simp [E], hst, hfl, by linarith [Real.log_pos one_lt_two]⟩

end DisorderingPotential

/-! ### Softmax Maximally Disordering Policy (Equations 17–19) -/

section MaxDisorderingPolicy

variable {S A : Type*} [Fintype S] [Fintype A]

private noncomputable def maxDisorderingVal (E : Environment S A) : S → ℝ :=
  E.wellFounded_inv_step.fix fun s rec ↦ by
    classical
    exact if hs : s ∈ E.termStates then 0
    else
      let _ : Fintype E.NonInitial := Fintype.ofFinite _
      ProbabilityTheory.softMax 1 fun a : A ↦
        InformationTheory.pmfShannonEntropyReal (E.trans ⟨s, hs⟩ a) +
          pmfExpect (pmfSupport (E.trans ⟨s, hs⟩ a))
            (fun s' ↦ rec s'.1.1 (E.step_of_trans_ne_zero ⟨s, hs⟩ a s'.1 s'.2))

private lemma maxDisorderingVal_of_mem_termStates (E : Environment S A) {s : S}
    (hs : s ∈ E.termStates) : maxDisorderingVal E s = 0 := by
  rw [maxDisorderingVal, WellFounded.fix_eq]; simp [hs]

private lemma maxDisorderingVal_of_notMem (E : Environment S A) (s : E.NonTerminal) :
    maxDisorderingVal E s.1 =
      let _ : Fintype E.NonInitial := Fintype.ofFinite _
      ProbabilityTheory.softMax 1 fun a : A ↦
        InformationTheory.pmfShannonEntropyReal (E.trans s a) +
          pmfExpect (E.trans s a) (fun s' ↦ maxDisorderingVal E s'.1) := by
  conv_lhs => rw [maxDisorderingVal, WellFounded.fix_eq]
  simp only [s.2, ↓reduceDIte]; congr 1; ext a : 1; congr 1
  exact pmfExpect_pmfSupport (E.trans s a) _ (fun u ↦ maxDisorderingVal E u.1) (fun _ _ ↦ rfl)

/-- Softmax maximally disordering Markovian policy $\pi^*(s)(a) \propto \exp(H^{\pi^*}(s, a))$
constructed by backwards recursion along `E.wellFounded_inv_step` (`MAIN.tex` lines 883–886). -/
noncomputable def maxDisorderingPolicy [Nonempty A] (E : Environment S A) : MarkovPolicy E :=
  fun s ↦
    let _ : Fintype E.NonInitial := Fintype.ofFinite _
    ProbabilityTheory.gibbsPMF 1 fun a : A ↦
      InformationTheory.pmfShannonEntropyReal (E.trans s a) +
        pmfExpect (E.trans s a) (fun s' ↦ maxDisorderingVal E s'.1)

private lemma fullTrajEntropy_maxDisorderingPolicy_eq_val [Nonempty A] (E : Environment S A)
    (s : S) : fullTrajEntropy (maxDisorderingPolicy E) s = maxDisorderingVal E s := by
  refine E.wellFounded_inv_step.induction
    (C := fun u ↦ fullTrajEntropy (maxDisorderingPolicy E) u = maxDisorderingVal E u)
    s fun u ih ↦ ?_
  by_cases hu : u ∈ E.termStates
  · rw [fullTrajEntropy_of_mem_termStates _ hu, maxDisorderingVal_of_mem_termStates E hu]
  · let su : E.NonTerminal := ⟨u, hu⟩
    let _ : Fintype E.NonInitial := Fintype.ofFinite _
    have hact : actionTrajEntropy (maxDisorderingPolicy E) su = fun a : A ↦
        InformationTheory.pmfShannonEntropyReal (E.trans su a) +
          pmfExpect (E.trans su a) (fun s' ↦ maxDisorderingVal E s'.1) := by
      ext a; rw [actionTrajEntropy_eq_fintype]; congr 1
      exact pmfExpect_congr_support fun s' hs' ↦
        ih s'.1 (E.step_of_trans_ne_zero su a s' hs')
    have hpol : maxDisorderingPolicy E su =
        ProbabilityTheory.gibbsPMF 1 (actionTrajEntropy (maxDisorderingPolicy E) su) := by
      change ProbabilityTheory.gibbsPMF 1 _ = _; rw [hact]
    have hgap := (ProbabilityTheory.softMax_sub_expectation_add_entropy_eq_zero_iff
      zero_lt_one (actionTrajEntropy (maxDisorderingPolicy E) su)
      (maxDisorderingPolicy E su)).mpr hpol
    rw [fullTrajEntropy_eq_bellman (maxDisorderingPolicy E) su,
      InformationTheory.pmfShannonEntropyReal_def, pmfExpect_apply_fintype,
      maxDisorderingVal_of_notMem E su]
    dsimp only; rw [← hact]; simp only [smul_eq_mul, one_mul] at hgap ⊢; linarith

/-- Fixed-point softmax characterization of `maxDisorderingPolicy`. -/
theorem maxDisorderingPolicy_eq_gibbsPMF [Nonempty A] (E : Environment S A)
    (s : E.NonTerminal) :
    maxDisorderingPolicy E s =
      ProbabilityTheory.gibbsPMF 1 (actionTrajEntropy (maxDisorderingPolicy E) s) := by
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  change ProbabilityTheory.gibbsPMF 1 _ = _
  congr 1; ext a; rw [actionTrajEntropy_eq_fintype]; congr 1
  exact pmfExpect_congr_support fun s' _ ↦
    (fullTrajEntropy_maxDisorderingPolicy_eq_val E s'.1).symm

/-- Equations (17)–(18) (`MAIN.tex` lines 885–886): Boltzmann action probabilities of
`maxDisorderingPolicy`, $\pi^*(s)(a) = \exp(H^{\pi^*}(s, a)) / \sum_b \exp(H^{\pi^*}(s, b))$. -/
theorem toReal_maxDisorderingPolicy_apply [Nonempty A] (E : Environment S A)
    (s : E.NonTerminal) (a : A) :
    (maxDisorderingPolicy E s a).toReal =
      Real.exp (actionTrajEntropy (maxDisorderingPolicy E) s a) /
        ∑ b : A, Real.exp (actionTrajEntropy (maxDisorderingPolicy E) s b) := by
  rw [maxDisorderingPolicy_eq_gibbsPMF, ProbabilityTheory.toReal_gibbsPMF_apply,
    ProbabilityTheory.gibbsWeight_def]
  simp only [div_one]

/-- Equation (19) (`MAIN.tex` line 887): optimal state trajectory entropy equals the log-partition
function $H^{\pi^*}(s) = \log \sum_a \exp(H^{\pi^*}(s, a))$. -/
theorem fullTrajEntropy_maxDisorderingPolicy [Nonempty A] (E : Environment S A)
    (s : E.NonTerminal) :
    fullTrajEntropy (maxDisorderingPolicy E) s.1 =
      Real.log (∑ a : A, Real.exp (actionTrajEntropy (maxDisorderingPolicy E) s a)) := by
  let _ : Fintype E.NonInitial := Fintype.ofFinite _
  rw [fullTrajEntropy_maxDisorderingPolicy_eq_val, maxDisorderingVal_of_notMem]
  dsimp only
  have hact : (fun a : A ↦ InformationTheory.pmfShannonEntropyReal (E.trans s a) +
      pmfExpect (E.trans s a) (fun s' ↦ maxDisorderingVal E s'.1)) =
      actionTrajEntropy (maxDisorderingPolicy E) s := by
    ext a; rw [actionTrajEntropy_eq_fintype]; congr 1
    exact pmfExpect_congr_support fun s' _ ↦
      (fullTrajEntropy_maxDisorderingPolicy_eq_val E s'.1).symm
  rw [hact, ProbabilityTheory.softMax_def, one_mul]; simp only [div_one]

/-- Global optimality of `maxDisorderingPolicy`: for every Markovian policy `π` and state `s`,
`fullTrajEntropy π s ≤ fullTrajEntropy (maxDisorderingPolicy E) s`. -/
theorem fullTrajEntropy_le_maxDisorderingPolicy [Nonempty A] (E : Environment S A)
    (π : MarkovPolicy E) (s : S) :
    fullTrajEntropy π s ≤ fullTrajEntropy (maxDisorderingPolicy E) s := by
  refine E.wellFounded_inv_step.induction
    (C := fun u ↦ fullTrajEntropy π u ≤ fullTrajEntropy (maxDisorderingPolicy E) u)
    s fun u ih ↦ ?_
  by_cases hu : u ∈ E.termStates
  · simp [hu]
  · let su : E.NonTerminal := ⟨u, hu⟩
    let _ : Fintype E.NonInitial := Fintype.ofFinite _
    have hact_le : ∀ a : A,
        actionTrajEntropy π su a ≤ actionTrajEntropy (maxDisorderingPolicy E) su a := fun a ↦ by
      rw [actionTrajEntropy_eq_fintype, actionTrajEntropy_eq_fintype,
        pmfExpect_apply_fintype, pmfExpect_apply_fintype]
      have hsum_le : ∑ s' : E.NonInitial, (E.trans su a s').toReal • fullTrajEntropy π s'.1 ≤
          ∑ s' : E.NonInitial,
            (E.trans su a s').toReal • fullTrajEntropy (maxDisorderingPolicy E) s'.1 :=
        Finset.sum_le_sum fun s' _ ↦ by
          by_cases hs' : E.trans su a s' = 0
          · simp [hs']
          · exact smul_le_smul_of_nonneg_left
              (ih s'.1 (E.step_of_trans_ne_zero su a s' hs')) ENNReal.toReal_nonneg
      simp only [smul_eq_mul] at hsum_le ⊢; linarith
    have hexp_le : ∑ a : A, (π su a).toReal * actionTrajEntropy π su a ≤
        ∑ a : A, (π su a).toReal * actionTrajEntropy (maxDisorderingPolicy E) su a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hact_le a) ENNReal.toReal_nonneg
    have hvar := ProbabilityTheory.expectation_add_entropy_le_softMax zero_lt_one
      (actionTrajEntropy (maxDisorderingPolicy E) su) (π su)
    rw [ProbabilityTheory.softMax_def, one_mul, one_mul] at hvar
    simp only [div_one] at hvar
    rw [fullTrajEntropy_eq_bellman π su, InformationTheory.pmfShannonEntropyReal_def,
      pmfExpect_apply_fintype, fullTrajEntropy_maxDisorderingPolicy E su]
    simp only [smul_eq_mul]; linarith

end MaxDisorderingPolicy

/-! ### 5. Safety Criterion 2: Deviation from Default Policy via KL Divergence -/

section DefaultPolicyKL

/-- Counterexample showing that Equation (20) as printed on `MAIN.tex` line 895 (with unprimed `s`
in `\KLdiv(s, g(s, a, \Easp_a, s'))`) admits no fixed point on `twoActionOneStepEnv` when
$\pi(0) = \delta_0$ and $\pi^0(0)$ is uniform. -/
theorem not_exists_unprimed_klDiv_fixedPoint :
    let E := twoActionOneStepEnv
    let π : MarkovPolicy E := fun _ ↦ PMF.pure 0
    let π₀ : MarkovPolicy E := fun _ ↦ PMF.uniformFintype (Fin 2)
    ∀ h0 : (0 : Fin 2) ∉ E.termStates,
      ¬ ∃ K : Fin 2 → Unit → ℝ,
        K 0 () = ∑ a : Fin 2, (π ⟨0, h0⟩ a).toReal *
          (Real.log ((π ⟨0, h0⟩ a).toReal / (π₀ ⟨0, h0⟩ a).toReal) +
            pmfExpect (E.trans ⟨0, h0⟩ a) (fun _ ↦ K 0 ())) := by
  intro E π π₀ h0 ⟨K, hK⟩
  rw [Fin.sum_univ_two] at hK
  have hp0 : (π ⟨0, h0⟩ 0).toReal = 1 := by simp [π]
  have hp1 : (π ⟨0, h0⟩ 1).toReal = 0 := by simp [π]
  have hq0 : (π₀ ⟨0, h0⟩ 0).toReal = 2⁻¹ := by simp [π₀]
  rw [hp0, hp1, hq0, pmfExpect_const] at hK
  have hdiv : (1 : ℝ) / 2⁻¹ = 2 := by norm_num
  rw [hdiv, zero_mul, add_zero, one_mul] at hK
  exact (Real.log_pos one_lt_two).ne' (by linarith)

variable {S A M : Type*} {E : Environment S A}

/-- Repaired state Kullback–Leibler divergence $\mathrm{KL}(s, \mathcal{E})$ (Equation 21,
`MAIN.tex` line 896) from default Markovian policy `π₀` to local policy `π_loc` under
deterministic aspiration propagation `g`, evaluating continuation terms at successor state
`s'.1`. -/
noncomputable def stateKLDiv [Finite S] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A) : S → M → ℝ :=
  E.wellFounded_inv_step.fix (C := fun _ ↦ M → ℝ) fun s rec m ↦ by
    classical
    exact if hs : s ∈ E.termStates then 0
    else
      let u : E.NonTerminal := ⟨s, hs⟩
      pmfExpect (π_loc u m) fun a ↦
        if π_loc u m a = 0 then 0
        else Real.log ((π_loc u m a).toReal / (π₀ u a).toReal) +
          pmfExpect (pmfSupport (E.trans u a))
            (fun s' ↦ rec s'.1.1 (E.step_of_trans_ne_zero u a s'.1 s'.2) (g u a m s'.1))

/-- Repaired action Kullback–Leibler divergence estimate $\mathrm{KL}(s, \hat{p}_a, a,
\mathcal{E}_a)$ (Equation 20 with successor state `s'.1`, `MAIN.tex` lines 894–895). -/
noncomputable def actionKLDivEst [Finite S] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A)
    (s : E.NonTerminal) (p_hat : ℝ) (a : A) (m : M) : ℝ :=
  Real.log (p_hat / (π₀ s a).toReal) +
    pmfExpect (E.trans s a) (fun s' ↦ stateKLDiv π₀ g π_loc s'.1 (g s a m s'))

/-- Equation (20) (`MAIN.tex` lines 894–895, repaired with successor state `s'.1`). -/
theorem actionKLDivEst_eq [Finite S] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A)
    (s : E.NonTerminal) (p_hat : ℝ) (a : A) (m : M) :
    actionKLDivEst π₀ g π_loc s p_hat a m =
      Real.log (p_hat / (π₀ s a).toReal) +
        pmfExpect (E.trans s a) (fun s' ↦ stateKLDiv π₀ g π_loc s'.1 (g s a m s')) := by rfl

@[simp]
theorem stateKLDiv_of_mem_termStates [Finite S] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A) {s : S} (hs : s ∈ E.termStates) (m : M) :
    stateKLDiv π₀ g π_loc s m = 0 := by
  rw [stateKLDiv, WellFounded.fix_eq]; simp [hs]

/-- Expectation form of Equation (21) (`MAIN.tex` line 896) without decidability binders. -/
theorem stateKLDiv_eq_pmfExpect [Finite S] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A) (s : E.NonTerminal) (m : M) :
    stateKLDiv π₀ g π_loc s.1 m =
      pmfExpect (π_loc s m) (fun a ↦ actionKLDivEst π₀ g π_loc s (π_loc s m a).toReal a m) := by
  conv_lhs => rw [stateKLDiv, WellFounded.fix_eq]
  simp only [s.2, ↓reduceDIte]
  refine pmfExpect_congr_support fun a ha ↦ ?_
  simp only [ha, ↓reduceIte, actionKLDivEst_eq]; congr 1
  exact pmfExpect_pmfSupport (E.trans s a) _
    (fun s' ↦ stateKLDiv π₀ g π_loc s'.1 (g s a m s')) (fun _ _ ↦ rfl)

/-- Equation (21) (`MAIN.tex` line 896): on any non-terminal state $s \notin \mathcal{S}_\top$,
$\mathrm{KL}(s, \mathcal{E}) = \sum_a \pi(s, \mathcal{E})(a)\,
\mathrm{KL}(s, \pi(s, \mathcal{E})(a), a, \mathcal{E})$. -/
theorem stateKLDiv_eq_notMem [Finite S] [Fintype A] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A) [∀ u m, DecidablePred fun a ↦ π_loc u m a = 0]
    (s : E.NonTerminal) (m : M) :
    stateKLDiv π₀ g π_loc s.1 m =
      ∑ a : A, (π_loc s m a).toReal *
        if π_loc s m a = 0 then 0
        else actionKLDivEst π₀ g π_loc s (π_loc s m a).toReal a m := by
  rw [stateKLDiv_eq_pmfExpect, pmfExpect_apply_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul]
  by_cases ha : π_loc s m a = 0
  · simp [ha]
  · simp [ha]

/-- Environment trajectory distribution on `TrajectoryFrom E Unit () s` induced by `(g, π_loc)`. -/
noncomputable def propagatedTrajPMF [Finite S]
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A) :
    (s : S) → M → PMF (TrajectoryFrom E Unit () s) :=
  fun s m ↦
    (E.wellFounded_inv_step.fix (C := fun s ↦ M → PMF (TrajectoryFrom E Unit () s))
      (fun u rec m₀ ↦ by
        classical
        exact if hu : u ∈ E.termStates then PMF.pure (.terminal hu)
        else
          let su : E.NonTerminal := ⟨u, hu⟩
          (π_loc su m₀).bind fun a ↦
            (pmfSupport (E.trans su a)).bind fun s' ↦
              (rec s'.1.1 (E.step_of_trans_ne_zero su a s'.1 s'.2) (g su a m₀ s'.1)).map
                (TrajectoryFrom.step () hu a () s'.1 s'.2))
      s) m

@[simp]
theorem propagatedTrajPMF_of_mem_termStates [Finite S]
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M) (π_loc : E.NonTerminal → M → PMF A)
    {s : S} (hs : s ∈ E.termStates) (m : M) :
    propagatedTrajPMF g π_loc s m = PMF.pure (.terminal hs) := by
  unfold propagatedTrajPMF; rw [WellFounded.fix_eq]; simp [hs]

theorem propagatedTrajPMF_of_notMem [Finite S]
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M) (π_loc : E.NonTerminal → M → PMF A)
    (s : E.NonTerminal) (m : M) :
    propagatedTrajPMF g π_loc s.1 m =
      (π_loc s m).bind fun a ↦
        (pmfSupport (E.trans s a)).bind fun s' ↦
          (propagatedTrajPMF g π_loc s'.1.1 (g s a m s'.1)).map
            (TrajectoryFrom.step () s.2 a () s'.1 s'.2) := by
  unfold propagatedTrajPMF; conv_lhs => rw [WellFounded.fix_eq]; simp [s.2]

private lemma discreteKLDiv_bind_map_of_equiv
    {X Z : Type*} {Y : X → Type*} [Fintype X] [∀ x, Fintype (Y x)] [Fintype Z]
    (p₁ p₂ : PMF X) (q₁ q₂ : ∀ x, PMF (Y x)) (e : (Σ x, Y x) ≃ Z)
    (hp : p₁.support ⊆ p₂.support)
    (hq : ∀ x, p₁ x ≠ 0 → (q₁ x).support ⊆ (q₂ x).support) :
    InformationTheory.discreteKLDiv
        (fun z ↦ ((p₁.bind fun x ↦ (q₁ x).map (fun y ↦ e ⟨x, y⟩)) z).toReal)
        (fun z ↦ ((p₂.bind fun x ↦ (q₂ x).map (fun y ↦ e ⟨x, y⟩)) z).toReal) =
      InformationTheory.discreteKLDiv (fun x ↦ (p₁ x).toReal) (fun x ↦ (p₂ x).toReal) +
        pmfExpect p₁ (fun x ↦ InformationTheory.discreteKLDiv
          (fun y ↦ (q₁ x y).toReal) (fun y ↦ (q₂ x y).toReal)) ∧
      ((p₁.bind fun x ↦ (q₁ x).map (fun y ↦ e ⟨x, y⟩)).support ⊆
        (p₂.bind fun x ↦ (q₂ x).map (fun y ↦ e ⟨x, y⟩)).support) := by
  classical
  have happ : ∀ (p : PMF X) (q : ∀ x, PMF (Y x)) (x : X) (y : Y x),
      (p.bind fun x' ↦ (q x').map (fun y' ↦ e ⟨x', y'⟩)) (e ⟨x, y⟩) = p x * q x y := by
    intro p q x y
    rw [PMF.bind_apply, tsum_eq_single x]
    · rw [PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'
        have hne : (⟨x, y⟩ : Σ x, Y x) ≠ ⟨x, y'⟩ :=
          fun h ↦ hy' (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
        simp [e.injective.ne hne]
    · intro x' hx'
      have h0 : (q x').map (fun y' ↦ e ⟨x', y'⟩) (e ⟨x, y⟩) = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun y' ↦ ?_).trans tsum_zero
        have hne : (⟨x, y⟩ : Σ x, Y x) ≠ ⟨x', y'⟩ :=
          fun h ↦ hx' (congrArg Sigma.fst h).symm
        simp [e.injective.ne hne]
      rw [h0, mul_zero]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [InformationTheory.discreteKLDiv_eq_sum, ← Equiv.sum_comp e, Fintype.sum_sigma]
    simp_rw [happ, ENNReal.toReal_mul]
    rw [InformationTheory.discreteKLDiv_eq_sum, pmfExpect_apply_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p₁ x = 0
    · simp [hpx]
    · have hp1 : 0 < (p₁ x).toReal := ENNReal.toReal_pos hpx (p₁.apply_ne_top x)
      have hp2 : 0 < (p₂ x).toReal := ENNReal.toReal_pos
        ((PMF.mem_support_iff _ _).mp (hp ((PMF.mem_support_iff _ _).mpr hpx))) (p₂.apply_ne_top x)
      have hterm : ∀ y : Y x,
          (p₁ x).toReal * (q₁ x y).toReal *
              Real.log (((p₁ x).toReal * (q₁ x y).toReal) /
                ((p₂ x).toReal * (q₂ x y).toReal)) =
            (q₁ x y).toReal * ((p₁ x).toReal * Real.log ((p₁ x).toReal / (p₂ x).toReal)) +
              (p₁ x).toReal * ((q₁ x y).toReal *
                Real.log ((q₁ x y).toReal / (q₂ x y).toReal)) := fun y ↦ by
        by_cases hqy : q₁ x y = 0
        · simp [hqy]
        · have hq1 : 0 < (q₁ x y).toReal := ENNReal.toReal_pos hqy ((q₁ x).apply_ne_top y)
          have hq2 : 0 < (q₂ x y).toReal := ENNReal.toReal_pos
            ((PMF.mem_support_iff _ _).mp (hq x hpx ((PMF.mem_support_iff _ _).mpr hqy)))
            ((q₂ x).apply_ne_top y)
          rw [mul_div_mul_comm, Real.log_mul (div_pos hp1 hp2).ne' (div_pos hq1 hq2).ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul,
        ← Finset.mul_sum, ← InformationTheory.discreteKLDiv_eq_sum, smul_eq_mul]
  · obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    rw [PMF.mem_support_iff, happ] at hz ⊢
    exact mul_ne_zero
      ((PMF.mem_support_iff _ _).mp (hp ((PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul hz))))
      ((PMF.mem_support_iff _ _).mp (hq x (left_ne_zero_of_mul hz)
        ((PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul hz))))

/-- Trajectory Kullback–Leibler identity: under local action-support inclusion, `stateKLDiv`
equals `InformationTheory.discreteKLDiv` between `propagatedTrajPMF` and
`trajPMF π₀.toMemoryPolicy () s`. -/
theorem stateKLDiv_eq_discreteKLDiv [Finite S] [Finite A]
    (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A)
    (hsupp : ∀ (u : E.NonTerminal) (m : M), (π_loc u m).support ⊆ (π₀ u).support)
    (s : S) (m : M) :
    let _ : Fintype (TrajectoryFrom E Unit () s) := Fintype.ofFinite _
    stateKLDiv π₀ g π_loc s m =
      InformationTheory.discreteKLDiv
        (fun h ↦ (propagatedTrajPMF g π_loc s m h).toReal)
        (fun h ↦ (trajPMF π₀.toMemoryPolicy () s h).toReal) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hmain : ∀ (u : S) (m₀ : M),
      (let _ : Fintype (TrajectoryFrom E Unit () u) := Fintype.ofFinite _;
        stateKLDiv π₀ g π_loc u m₀ =
          InformationTheory.discreteKLDiv
            (fun h ↦ (propagatedTrajPMF g π_loc u m₀ h).toReal)
            (fun h ↦ (trajPMF π₀.toMemoryPolicy () u h).toReal)) ∧
        (propagatedTrajPMF g π_loc u m₀).support ⊆
          (trajPMF π₀.toMemoryPolicy () u).support := by
    intro u
    refine E.wellFounded_inv_step.induction
      (C := fun u ↦ ∀ m₀ : M,
        (let _ : Fintype (TrajectoryFrom E Unit () u) := Fintype.ofFinite _;
          stateKLDiv π₀ g π_loc u m₀ =
            InformationTheory.discreteKLDiv
              (fun h ↦ (propagatedTrajPMF g π_loc u m₀ h).toReal)
              (fun h ↦ (trajPMF π₀.toMemoryPolicy () u h).toReal)) ∧
          (propagatedTrajPMF g π_loc u m₀).support ⊆
            (trajPMF π₀.toMemoryPolicy () u).support)
      u fun w ih m₀ ↦ ?_
    let _ : Fintype (TrajectoryFrom E Unit () w) := Fintype.ofFinite _
    by_cases hw : w ∈ E.termStates
    · refine ⟨by dsimp only; simp [hw], by simp [hw]⟩
    · let sw : E.NonTerminal := ⟨w, hw⟩
      let _ : Fintype E.NonInitial := Fintype.ofFinite _
      let _ : ∀ a : A, Fintype {v : E.NonInitial // E.trans sw a v ≠ 0} :=
        fun _ ↦ Fintype.ofFinite _
      let _ : ∀ z : S, Fintype (TrajectoryFrom E Unit () z) := fun _ ↦ Fintype.ofFinite _
      let q₁ (a : A) := (pmfSupport (E.trans sw a)).bind fun v ↦
        (propagatedTrajPMF g π_loc v.1.1 (g sw a m₀ v.1)).map (Sigma.mk v)
      let q₂ (a : A) := (pmfSupport (E.trans sw a)).bind fun v ↦
        (trajPMF π₀.toMemoryPolicy () v.1.1).map (Sigma.mk v)
      have hP₁ : propagatedTrajPMF g π_loc w m₀ =
          (π_loc sw m₀).bind fun a ↦ (q₁ a).map (fun y ↦ stepTrajEquiv sw ⟨a, y⟩) := by
        rw [propagatedTrajPMF_of_notMem g π_loc sw m₀]
        congr 1; ext a : 1; rw [PMF.map_bind]; congr 1; ext v : 1; rw [PMF.map_comp]; rfl
      have hP₂ : trajPMF π₀.toMemoryPolicy () w =
          (π₀ sw).bind fun a ↦ (q₂ a).map (fun y ↦ stepTrajEquiv sw ⟨a, y⟩) := by
        rw [trajPMF_of_notMem_termStates _ () sw, MarkovPolicy.toMemoryPolicy_act, PMF.bind_map]
        congr 1; ext a : 1; dsimp only [Function.comp_def]
        rw [PMF.map_bind]; congr 1; ext v : 1; rw [PMF.map_comp]; rfl
      have hinner : ∀ a : A,
          InformationTheory.discreteKLDiv (fun y ↦ (q₁ a y).toReal) (fun y ↦ (q₂ a y).toReal) =
            pmfExpect (E.trans sw a) (fun s' ↦ stateKLDiv π₀ g π_loc s'.1 (g sw a m₀ s')) ∧
          (q₁ a).support ⊆ (q₂ a).support := fun a ↦ by
        have hstep_kl := discreteKLDiv_bind_map_of_equiv
          (pmfSupport (E.trans sw a)) (pmfSupport (E.trans sw a))
          (fun v ↦ propagatedTrajPMF g π_loc v.1.1 (g sw a m₀ v.1))
          (fun v ↦ trajPMF π₀.toMemoryPolicy () v.1.1) (Equiv.refl _) Subset.rfl
          (fun v _ ↦ (ih v.1.1 (E.step_of_trans_ne_zero sw a v.1 v.2) _).2)
        dsimp only [Equiv.refl_apply] at hstep_kl
        refine ⟨?_, hstep_kl.2⟩
        rw [hstep_kl.1, InformationTheory.discreteKLDiv_self, zero_add]
        refine pmfExpect_pmfSupport (E.trans sw a) _ _ fun s' hs' ↦ ?_
        have hih := (ih s'.1 (E.step_of_trans_ne_zero sw a s' hs') (g sw a m₀ s')).1
        dsimp only at hih; rw [← hih]
      have hout := discreteKLDiv_bind_map_of_equiv (π_loc sw m₀) (π₀ sw) q₁ q₂ (stepTrajEquiv sw)
        (hsupp sw m₀) (fun a _ ↦ (hinner a).2)
      refine ⟨?_, by rw [hP₁, hP₂]; exact hout.2⟩
      dsimp only
      rw [hP₁, hP₂, hout.1, stateKLDiv_eq_notMem π₀ g π_loc sw m₀,
        InformationTheory.discreteKLDiv_eq_sum, pmfExpect_apply_fintype, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(hinner a).1, smul_eq_mul]
      by_cases ha : π_loc sw m₀ a = 0
      · simp [ha]
      · simp only [ha, ↓reduceIte, actionKLDivEst_eq]; ring
  exact (hmain s m).1

/-- Nonnegativity of `stateKLDiv` whenever the local policy's action support is contained in the
default policy's action support. -/
theorem stateKLDiv_nonneg [Finite S] [Finite A] (π₀ : MarkovPolicy E)
    (g : (s : E.NonTerminal) → A → M → E.NonInitial → M)
    (π_loc : E.NonTerminal → M → PMF A)
    (hsupp : ∀ (u : E.NonTerminal) (m : M), (π_loc u m).support ⊆ (π₀ u).support)
    (s : S) (m : M) :
    0 ≤ stateKLDiv π₀ g π_loc s m := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  refine E.wellFounded_inv_step.induction (C := fun u ↦ ∀ m₀ : M, 0 ≤ stateKLDiv π₀ g π_loc u m₀)
    s (fun u ih m₀ ↦ ?_) m
  by_cases hu : u ∈ E.termStates
  · simp [hu]
  · let su : E.NonTerminal := ⟨u, hu⟩
    rw [stateKLDiv_eq_pmfExpect π₀ g π_loc su m₀]
    simp only [actionKLDivEst_eq]
    rw [pmfExpect_add]
    refine add_nonneg ?_ ?_
    · rw [pmfExpect_apply_fintype]
      simp only [smul_eq_mul, ← InformationTheory.discreteKLDiv_eq_sum]
      refine InformationTheory.discreteKLDiv_nonneg
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        (sum_toReal_pmf _) (sum_toReal_pmf _) fun a hqa ↦ ?_
      have hqa0 : π₀ su a = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hqa).resolve_right ((π₀ su).apply_ne_top a)
      have hpa0 : π_loc su m₀ a = 0 := by
        by_contra hne
        exact ((PMF.mem_support_iff _ _).mp
          (hsupp su m₀ ((PMF.mem_support_iff _ _).mpr hne))) hqa0
      simp [hpa0]
    · let _ : Fintype E.NonInitial := Fintype.ofFinite _
      rw [pmfExpect_apply_fintype]
      refine Finset.sum_nonneg fun a _ ↦ smul_nonneg ENNReal.toReal_nonneg ?_
      rw [pmfExpect_apply_fintype]
      refine Finset.sum_nonneg fun s' _ ↦ ?_
      by_cases hs' : E.trans su a s' = 0
      · simp [hs']
      · exact smul_nonneg ENNReal.toReal_nonneg
          (ih s'.1 (E.step_of_trans_ne_zero su a s' hs') (g su a m₀ s'))

end DefaultPolicyKL

end Papers.arxiv_2408_04385
