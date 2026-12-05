module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Braun, Jannis Halbey, Sebastian
   Pokutta, Zev Woodstock, "Flexible block-iterative analysis for the Frank-Wolfe algorithm",
   arXiv:2409.06931 (v3), https://arxiv.org/abs/2409.06931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06931.GenericProgress

/-!
# Adaptive Block-Coordinate Frank–Wolfe Trajectory, Smoothness Bounds, and Progress

Adaptive backtracking block-coordinate Frank–Wolfe (BCFW) updates using co-coercive Bregman
acceptance, finite backtracking termination, coordinate LMO and `(f, ∇f)` evaluation counters,
smoothness-estimate threshold bounds, and single-step and `K`-step Huber perspective primal
progress bounds for smooth convex objectives. All results are proved under standard Lean axioms.

## Main declarations

* `adaptiveCandSmooth`, `AdaptiveAccepts`, `exists_adaptiveAccepts`, `adaptiveStepTrials`,
  `adaptiveStepTrials_eq_find`, `adaptiveStepTrials_eq_zero_of_accepts`, `adaptiveStep`,
  `adaptiveState`, `adaptiveIter`, `adaptiveSmooth`, `adaptiveTrials`: candidate curvature scale,
  Bregman acceptance test, finite termination, and adaptive BCFW trajectory.
* `adaptiveLMOCount`, `adaptiveLMOCount_eq_mul_card_of_disjoint`,
  `adaptiveLMOCount_le_succ_mul_card_of_disjoint_shifted`, `adaptiveStep_congr_lmo`,
  `adaptiveEvalCount`, `adaptiveSmooth_eq_mul_pow`, `adaptiveThreshold`,
  `adaptiveSmooth_eq_and_gt_of_lt_adaptiveThreshold`,
  `adaptiveSmooth_le_of_adaptiveThreshold_le`: oracle evaluation counts, LMO reuse across
  backtracking trials, smoothness product identity, and threshold `τ L` bounds.
* `progressP_le_sub_adaptive`, `antitone_f_adaptiveIter`,
  `huberPerspective_fwGap_le_sub_adaptiveIter`, `huberPerspective_le_sub_adaptiveIter`:
  single-step `P_t` lower bound, objective monotonicity, and `K`-window Huber primal recurrence.

## Source correspondence

Section 2.1 (`\label{sec:flex3}`, `lines 1207–1486`) of Gábor Braun, Jannis Halbey, Sebastian
Pokutta, and Zev Woodstock, *Flexible block-iterative analysis for the Frank-Wolfe algorithm*,
`arXiv:2409.06931v3` (`block-arxiv3.tex`):
* Algorithm 2, Remark 2.1 (`\label{r:Mbound}`, `\eqref{e:Mbound}`), and
  Remark 2.2: `adaptiveCandSmooth`, `AdaptiveAccepts`,
  `exists_adaptiveAccepts`, `adaptiveStepTrials`, `adaptiveStep`, `adaptiveState`, `adaptiveIter`,
  `adaptiveSmooth`, `adaptiveTrials`, `adaptiveLMOCount`, `adaptiveStep_congr_lmo`,
  `adaptiveEvalCount`, `adaptiveThreshold`, `adaptiveSmooth_eq_and_gt_of_lt_adaptiveThreshold`,
  `adaptiveSmooth_le_of_adaptiveThreshold_le`.
* Lemma 2.1 (`\label{lem:rec}`, `\eqref{eq:block-progressb}`): `progressP_le_sub_adaptive`,
  `antitone_f_adaptiveIter`, `huberPerspective_fwGap_le_sub_adaptiveIter`,
  `huberPerspective_le_sub_adaptiveIter`.
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_06931

/-! ### Candidate smoothness, LMO counts, and threshold index -/

section AdaptiveScalars
/-- Candidate smoothness scale `τ ^ j * (η * M)` at backtracking trial `j`. -/
def adaptiveCandSmooth (η τ M : ℝ) (j : ℕ) : ℝ := τ ^ j * (η * M)
/-- Defining formula for `adaptiveCandSmooth`. -/
theorem adaptiveCandSmooth_def (η τ M : ℝ) (j : ℕ) :
    adaptiveCandSmooth η τ M j = τ ^ j * (η * M) := by rfl
/-- Initial backtracking candidate smoothness at `j = 0` equals `η * M`. -/
@[simp, grind =] theorem adaptiveCandSmooth_zero (η τ M : ℝ) :
    adaptiveCandSmooth η τ M 0 = η * M := by simp [adaptiveCandSmooth_def]
/-- Multiplicative backtracking step `adaptiveCandSmooth η τ M (j + 1) = τ * ...`. -/
@[simp, grind =] theorem adaptiveCandSmooth_succ (η τ M : ℝ) (j : ℕ) :
    adaptiveCandSmooth η τ M (j + 1) = τ * adaptiveCandSmooth η τ M j := by
  rw [adaptiveCandSmooth_def, adaptiveCandSmooth_def, pow_succ']; ring
/-- Positivity of `adaptiveCandSmooth η τ M j` when `0 < η`, `0 < τ`, and `0 < M`. -/
theorem adaptiveCandSmooth_pos {η τ M : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hM : 0 < M) (j : ℕ) :
    0 < adaptiveCandSmooth η τ M j := by rw [adaptiveCandSmooth_def]; positivity
/-- Cumulative coordinate LMO invocations across the first `t` outer iterations. -/
def adaptiveLMOCount {I : Type*} (blocks : ℕ → Finset I) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, (blocks s).card
/-- Defining formula for `adaptiveLMOCount`. -/
theorem adaptiveLMOCount_def {I : Type*} (blocks : ℕ → Finset I) (t : ℕ) :
    adaptiveLMOCount blocks t = ∑ s ∈ Finset.range t, (blocks s).card := by rfl
/-- Zero coordinate LMO calls before iteration `0`. -/
@[simp, grind =] theorem adaptiveLMOCount_zero {I : Type*} (blocks : ℕ → Finset I) :
    adaptiveLMOCount blocks 0 = 0 := by simp [adaptiveLMOCount_def]
/-- One-step recursion for `adaptiveLMOCount`. -/
@[simp, grind =] theorem adaptiveLMOCount_succ {I : Type*} (blocks : ℕ → Finset I) (t : ℕ) :
    adaptiveLMOCount blocks (t + 1) = adaptiveLMOCount blocks t + (blocks t).card := by
  rw [adaptiveLMOCount_def, Finset.sum_range_succ, ← adaptiveLMOCount_def]
/-- Without intra-cycle coordinate reactivation, `n` cycles of length `K` under `IsBlockIterative`
invoke the coordinate LMOs exactly `n * Fintype.card I` times. -/
theorem adaptiveLMOCount_eq_mul_card_of_disjoint {I : Type*} [Fintype I]
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hdisj : ∀ p, ∀ i < K, ∀ j < K, i ≠ j → Disjoint (blocks (p * K + i)) (blocks (p * K + j)))
    (n : ℕ) : adaptiveLMOCount blocks (n * K) = n * Fintype.card I := by
  classical
  obtain ⟨_, huniv⟩ := isBlockIterative_iff_biUnion.1 hbi
  induction n with
  | zero => simp
  | succ p ih =>
    rw [adaptiveLMOCount_def, show (p + 1) * K = p * K + K by ring, Finset.sum_range_add,
      ← adaptiveLMOCount_def, ih, ← Finset.card_biUnion (fun i hi j hj hij ↦
        hdisj p i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij), huniv (p * K),
      Finset.card_univ]; ring
/-- Under the unshifted `1`-indexed non-reactivation condition
`Disjoint (blocks (p * K + i)) (blocks (p * K + j))` for `1 ≤ i < j ≤ K`, `n` cycles of length `K`
invoke the coordinate LMOs at most `(n + 1) * Fintype.card I` times. -/
theorem adaptiveLMOCount_le_succ_mul_card_of_disjoint_shifted {I : Type*} [Fintype I]
    {blocks : ℕ → Finset I} {K : ℕ}
    (hdisj : ∀ p, ∀ i j, 1 ≤ i → i < j → j ≤ K →
      Disjoint (blocks (p * K + i)) (blocks (p * K + j)))
    (n : ℕ) : adaptiveLMOCount blocks (n * K) ≤ (n + 1) * Fintype.card I := by
  classical
  have hsucc : adaptiveLMOCount blocks (n * K + 1) ≤ (n + 1) * Fintype.card I := by
    induction n with
    | zero => simpa using Finset.card_le_univ (blocks 0)
    | succ p ih =>
      have hpw : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint
          (fun i ↦ blocks (p * K + 1 + i)) := fun i hi j hj hij ↦ by
        change Disjoint (blocks (p * K + 1 + i)) (blocks (p * K + 1 + j))
        rw [show p * K + 1 + i = p * K + (i + 1) by omega,
          show p * K + 1 + j = p * K + (j + 1) by omega]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hdisj p (i + 1) (j + 1) (by omega) (by omega)
            (by have := Finset.mem_range.1 hj; omega)
        · exact (hij rfl).elim
        · exact (hdisj p (j + 1) (i + 1) (by omega) (by omega)
            (by have := Finset.mem_range.1 hi; omega)).symm
      have hstep : ∑ i ∈ Finset.range K, (blocks (p * K + 1 + i)).card ≤ Fintype.card I := by
        rw [← Finset.card_biUnion hpw]; exact Finset.card_le_univ _
      calc
        adaptiveLMOCount blocks ((p + 1) * K + 1)
          = adaptiveLMOCount blocks (p * K + 1) +
              ∑ i ∈ Finset.range K, (blocks (p * K + 1 + i)).card := by
            rw [adaptiveLMOCount_def, show (p + 1) * K + 1 = (p * K + 1) + K by ring,
              Finset.sum_range_add, ← adaptiveLMOCount_def]
        _ ≤ (p + 1) * Fintype.card I + Fintype.card I := Nat.add_le_add ih hstep
        _ = (p + 1 + 1) * Fintype.card I := by ring
  calc
    adaptiveLMOCount blocks (n * K)
      ≤ adaptiveLMOCount blocks (n * K) + (blocks (n * K)).card := Nat.le_add_right _ _
    _ = adaptiveLMOCount blocks (n * K + 1) := (adaptiveLMOCount_succ _ _).symm
    _ ≤ (n + 1) * Fintype.card I := hsucc
/-- Existence characterization of `t` with `η ^ t * M₀ ≤ τ * L` for `η ≤ 1`. -/
theorem exists_pow_mul_le_iff {η τ L M₀ : ℝ} (hη1 : η ≤ 1) (hτL : 0 < τ * L) (hM₀ : 0 < M₀) :
    (∃ t : ℕ, η ^ t * M₀ ≤ τ * L) ↔ (η = 1 → M₀ ≤ τ * L) := by
  refine ⟨fun ⟨t, ht⟩ h1 ↦ by simpa [h1] using ht, fun h ↦ ?_⟩
  rcases eq_or_lt_of_le hη1 with rfl | hlt
  · exact ⟨0, by simpa using h rfl⟩
  · obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hτL hM₀) hlt
    exact ⟨t, ((lt_div_iff₀ hM₀).1 ht).le⟩
/-- Smallest iteration index `t₀` satisfying `η ^ t₀ * M₀ ≤ τ * L` (or `0` if none exists). -/
def adaptiveThreshold (η τ L M₀ : ℝ) : ℕ := by
  classical exact if h : ∃ t : ℕ, η ^ t * M₀ ≤ τ * L then Nat.find h else 0
/-- Defining formula for `adaptiveThreshold`. -/
theorem adaptiveThreshold_def (η τ L M₀ : ℝ) [DecidablePred fun t : ℕ ↦ η ^ t * M₀ ≤ τ * L]
    [Decidable (∃ t : ℕ, η ^ t * M₀ ≤ τ * L)] :
    adaptiveThreshold η τ L M₀ = if h : ∃ t : ℕ, η ^ t * M₀ ≤ τ * L then Nat.find h else 0 := by
  unfold adaptiveThreshold; congr!
/-- Attainment `η ^ t₀ * M₀ ≤ τ * L` at `t₀ = adaptiveThreshold η τ L M₀` when `∃ t, ...`. -/
theorem pow_adaptiveThreshold_mul_le {η τ L M₀ : ℝ} (hex : ∃ t : ℕ, η ^ t * M₀ ≤ τ * L) :
    η ^ adaptiveThreshold η τ L M₀ * M₀ ≤ τ * L := by
  classical rw [adaptiveThreshold_def]; split_ifs; exact Nat.find_spec hex
/-- Minimality `adaptiveThreshold η τ L M₀ ≤ t` for any `t` with `η ^ t * M₀ ≤ τ * L`. -/
theorem adaptiveThreshold_le_of_pow_mul_le {η τ L M₀ : ℝ} {t : ℕ} (ht : η ^ t * M₀ ≤ τ * L) :
    adaptiveThreshold η τ L M₀ ≤ t := by
  have hex : ∃ s : ℕ, η ^ s * M₀ ≤ τ * L := ⟨t, ht⟩
  classical rw [adaptiveThreshold_def]; split_ifs; exact Nat.find_min' hex ht
/-- Strict lower bound `τ * L < η ^ t * M₀` for every `t < adaptiveThreshold η τ L M₀`. -/
theorem lt_pow_mul_of_lt_adaptiveThreshold {η τ L M₀ : ℝ} {t : ℕ}
    (ht : t < adaptiveThreshold η τ L M₀) : τ * L < η ^ t * M₀ := by
  classical rw [adaptiveThreshold_def] at ht; split_ifs at ht with hex
  · exact not_le.1 (Nat.find_min hex ht)
  · omega
end AdaptiveScalars

/-! ### Bregman acceptance, backtracking trials, and adaptive BCFW trajectory -/

section AdaptiveTrajectory
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Empirical co-coercive Bregman acceptance condition at candidate `(xCand, Mcand)`. -/
def AdaptiveAccepts (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (x xCand : PiLp 2 H)
    (Mcand : ℝ) : Prop :=
  ‖g x - g xCand‖ ^ 2 / (2 * Mcand) ≤ f x - f xCand - ⟪g xCand, x - xCand⟫
/-- Defining formula for `AdaptiveAccepts`. -/
theorem adaptiveAccepts_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (x xCand : PiLp 2 H)
    (Mcand : ℝ) : AdaptiveAccepts f g x xCand Mcand =
      (‖g x - g xCand‖ ^ 2 / (2 * Mcand) ≤ f x - f xCand - ⟪g xCand, x - xCand⟫) := by rfl
/-- Unfolding equivalence for `AdaptiveAccepts`. -/
@[simp, grind =] theorem adaptiveAccepts_iff {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {x xCand : PiLp 2 H} {Mcand : ℝ} : AdaptiveAccepts f g x xCand Mcand ↔
      ‖g x - g xCand‖ ^ 2 / (2 * Mcand) ≤ f x - f xCand - ⟪g xCand, x - xCand⟫ := by rfl
/-- Any candidate scale `Mcand ≥ L` is accepted for convex `L`-smooth objectives on `univ`. -/
theorem adaptiveAccepts_of_le {L Mcand : ℝ} (hL : 0 < L) (hLM : L ≤ Mcand)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (x xCand : PiLp 2 H) : AdaptiveAccepts f g x xCand Mcand := by
  rw [adaptiveAccepts_iff]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
    (norm_grad_sub_sq_div_two_le_bregman hL hf hg hsm x xCand)
/-- Any candidate scale `Mcand` rejected by `AdaptiveAccepts` satisfies `Mcand < L`. -/
theorem lt_of_not_adaptiveAccepts {L Mcand : ℝ} (hL : 0 < L)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) {x xCand : PiLp 2 H}
    (hnot : ¬ AdaptiveAccepts f g x xCand Mcand) : Mcand < L := by
  by_contra! hLM; exact hnot (adaptiveAccepts_of_le hL hLM hf hg hsm x xCand)
/-- Finite termination of the backtracking loop for convex `L`-smooth objectives when `1 < τ`. -/
theorem exists_adaptiveAccepts {L η τ M : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (J : Finset I) (hf : ConvexOn ℝ univ f)
    (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hτ : 1 < τ) (hM : 0 < M)
    (x : PiLp 2 H) : ∃ j : ℕ, AdaptiveAccepts f g x
      (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j) := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (L / (η * M)) hτ
  have hLM : L ≤ adaptiveCandSmooth η τ M j := by
    rw [adaptiveCandSmooth_def]; exact ((div_lt_iff₀ (mul_pos hη hM)).1 hj).le
  exact ⟨j, adaptiveAccepts_of_le hL hLM hf hg hsm x _⟩

/-- Number of backtracking multiplications by `τ` performed from state `(x, M)` on block `J`. -/
def adaptiveStepTrials (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (J : Finset I) (η τ M : ℝ) (x : PiLp 2 H) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, AdaptiveAccepts f g x
      (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j)
    then Nat.find h else 0
/-- Defining formula for `adaptiveStepTrials`. -/
theorem adaptiveStepTrials_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (J : Finset I) (η τ M : ℝ) (x : PiLp 2 H)
    [DecidablePred fun j : ℕ ↦ AdaptiveAccepts f g x
      (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j)]
    [Decidable (∃ j : ℕ, AdaptiveAccepts f g x
      (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j))] :
    adaptiveStepTrials f g lmo J η τ M x =
      if h : ∃ j : ℕ, AdaptiveAccepts f g x
          (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j)
        then Nat.find h else 0 := by
  unfold adaptiveStepTrials; congr!
/-- When an accepted backtracking trial exists, `adaptiveStepTrials` equals `Nat.find hex`. -/
theorem adaptiveStepTrials_eq_find {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {lmo : ∀ i, H i → H i} {J : Finset I} {η τ M : ℝ} {x : PiLp 2 H}
    (hex : ∃ j : ℕ, AdaptiveAccepts f g x
      (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j))
    [DecidablePred fun j : ℕ ↦ AdaptiveAccepts f g x
      (shortStepNext lmo g J (adaptiveCandSmooth η τ M j) x) (adaptiveCandSmooth η τ M j)] :
    adaptiveStepTrials f g lmo J η τ M x = Nat.find hex := by
  classical rw [adaptiveStepTrials_def]; split_ifs; rfl
/-- When the initial candidate `η * M` (`j = 0`) is accepted, `adaptiveStepTrials` equals `0`. -/
theorem adaptiveStepTrials_eq_zero_of_accepts {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    {lmo : ∀ i, H i → H i} {J : Finset I} {η τ M : ℝ} {x : PiLp 2 H}
    (hacc : AdaptiveAccepts f g x (shortStepNext lmo g J (adaptiveCandSmooth η τ M 0) x)
      (adaptiveCandSmooth η τ M 0)) : adaptiveStepTrials f g lmo J η τ M x = 0 := by
  classical
  rw [adaptiveStepTrials_eq_find ⟨0, hacc⟩]
  exact (Nat.find_eq_zero ⟨0, hacc⟩).2 hacc

/-- Single outer step of adaptive BCFW mapping `(x, M)` to `(x', M')`. -/
def adaptiveStep (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (J : Finset I) (η τ : ℝ) (st : PiLp 2 H × ℝ) : PiLp 2 H × ℝ :=
  let M' := adaptiveCandSmooth η τ st.2 (adaptiveStepTrials f g lmo J η τ st.2 st.1)
  (shortStepNext lmo g J M' st.1, M')
/-- Defining formula for `adaptiveStep`. -/
theorem adaptiveStep_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (J : Finset I) (η τ : ℝ) (st : PiLp 2 H × ℝ) : adaptiveStep f g lmo J η τ st =
      (shortStepNext lmo g J
        (adaptiveCandSmooth η τ st.2 (adaptiveStepTrials f g lmo J η τ st.2 st.1)) st.1,
       adaptiveCandSmooth η τ st.2 (adaptiveStepTrials f g lmo J η τ st.2 st.1)) := by rfl
/-- Full state sequence `(x_t, M_t)` generated by adaptive BCFW from `(x₀, M₀)`. -/
def adaptiveState (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) : ℕ → PiLp 2 H × ℝ :=
  fun t ↦ Nat.rec (x₀, M₀) (fun k st ↦ adaptiveStep f g lmo (blocks k) η τ st) t
/-- Defining formula for `adaptiveState`. -/
theorem adaptiveState_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) :
    adaptiveState f g lmo blocks η τ x₀ M₀ =
      fun t ↦ Nat.rec (x₀, M₀) (fun k st ↦ adaptiveStep f g lmo (blocks k) η τ st) t := by rfl
/-- Initial state `(x₀, M₀)` of `adaptiveState`. -/
@[simp, grind =] theorem adaptiveState_zero (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) :
    adaptiveState f g lmo blocks η τ x₀ M₀ 0 = (x₀, M₀) := by rfl
/-- One-step recursion of `adaptiveState`. -/
@[simp, grind =] theorem adaptiveState_succ (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveState f g lmo blocks η τ x₀ M₀ (t + 1) =
      adaptiveStep f g lmo (blocks t) η τ (adaptiveState f g lmo blocks η τ x₀ M₀ t) := by rfl
/-- Primal iterate sequence `x_t` generated by adaptive BCFW. -/
def adaptiveIter (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) : PiLp 2 H :=
  (adaptiveState f g lmo blocks η τ x₀ M₀ t).1
/-- Defining formula for `adaptiveIter`. -/
theorem adaptiveIter_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveIter f g lmo blocks η τ x₀ M₀ t =
      (adaptiveState f g lmo blocks η τ x₀ M₀ t).1 := by rfl
/-- Smoothness estimate sequence `M_t` generated by adaptive BCFW. -/
def adaptiveSmooth (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) : ℝ :=
  (adaptiveState f g lmo blocks η τ x₀ M₀ t).2
/-- Defining formula for `adaptiveSmooth`. -/
theorem adaptiveSmooth_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ t =
      (adaptiveState f g lmo blocks η τ x₀ M₀ t).2 := by rfl
/-- Backtracking trial count `j_t` executed during iteration `t` of adaptive BCFW. -/
def adaptiveTrials (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) : ℕ :=
  adaptiveStepTrials f g lmo (blocks t) η τ (adaptiveSmooth f g lmo blocks η τ x₀ M₀ t)
    (adaptiveIter f g lmo blocks η τ x₀ M₀ t)
/-- Defining formula for `adaptiveTrials`. -/
theorem adaptiveTrials_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveTrials f g lmo blocks η τ x₀ M₀ t =
      adaptiveStepTrials f g lmo (blocks t) η τ (adaptiveSmooth f g lmo blocks η τ x₀ M₀ t)
        (adaptiveIter f g lmo blocks η τ x₀ M₀ t) := by rfl
/-- Initial iterate `adaptiveIter ... 0 = x₀`. -/
@[simp, grind =] theorem adaptiveIter_zero (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) :
    adaptiveIter f g lmo blocks η τ x₀ M₀ 0 = x₀ := by rfl
/-- Initial smoothness estimate `adaptiveSmooth ... 0 = M₀`. -/
@[simp, grind =] theorem adaptiveSmooth_zero (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ 0 = M₀ := by rfl
/-- One-step recursion for `adaptiveSmooth`. -/
@[simp, grind =] theorem adaptiveSmooth_succ (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + 1) =
      adaptiveCandSmooth η τ (adaptiveSmooth f g lmo blocks η τ x₀ M₀ t)
        (adaptiveTrials f g lmo blocks η τ x₀ M₀ t) := by rfl
/-- One-step short-step recursion for `adaptiveIter` with accepted curvature `M (t + 1)`. -/
@[simp, grind =] theorem adaptiveIter_succ (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveIter f g lmo blocks η τ x₀ M₀ (t + 1) =
      shortStepNext lmo g (blocks t) (adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + 1))
        (adaptiveIter f g lmo blocks η τ x₀ M₀ t) := by rfl
/-- For nonempty active blocks, `adaptiveIter` is an instance of `IsBCFWSeq`. -/
theorem isBCFWSeq_adaptiveIter (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) {blocks : ℕ → Finset I} (hblocks : ∀ t, (blocks t).Nonempty)
    (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) : IsBCFWSeq lmo g blocks
      (fun t ↦ coordShortStep lmo g (adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + 1))
        (adaptiveIter f g lmo blocks η τ x₀ M₀ t))
      (adaptiveIter f g lmo blocks η τ x₀ M₀) :=
  isBCFWSeq_iff.2 ⟨hblocks, fun _ ↦ by rw [adaptiveIter_succ, shortStepNext_def]⟩
/-- Every smoothness estimate `M_t` is strictly positive when `0 < η`, `0 < τ`, and `0 < M₀`. -/
theorem adaptiveSmooth_pos (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (x₀ : PiLp 2 H) {M₀ : ℝ}
    (hM₀ : 0 < M₀) (t : ℕ) : 0 < adaptiveSmooth f g lmo blocks η τ x₀ M₀ t := by
  induction t with
  | zero => exact hM₀
  | succ k ih => rw [adaptiveSmooth_succ]; exact adaptiveCandSmooth_pos hη hτ ih _
/-- Feasibility preservation `adaptiveIter ... t ∈ prodSet C` across all iterations `t`. -/
theorem adaptiveIter_mem_prodSet {C : ∀ i, Set (H i)} (f : PiLp 2 H → ℝ)
    (g : PiLp 2 H → PiLp 2 H) {lmo : ∀ i, H i → H i} (blocks : ℕ → Finset I) {η τ : ℝ}
    {x₀ : PiLp 2 H} {M₀ : ℝ} (hC : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hη : 0 < η) (hτ : 0 < τ) (hM₀ : 0 < M₀) (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    adaptiveIter f g lmo blocks η τ x₀ M₀ t ∈ prodSet C := by
  induction t with
  | zero => exact hx₀
  | succ k ih =>
    exact shortStepNext_mem_prodSet (fun i _ ↦ hC i) (fun i _ ↦ hlmo i)
      (adaptiveSmooth_pos f g lmo blocks hη hτ x₀ hM₀ (k + 1)) ih
/-- Exact product formula `M_t = η ^ t * τ ^ (∑ s < t, j_s) * M₀` for `adaptiveSmooth`. -/
theorem adaptiveSmooth_eq_mul_pow (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ t =
      η ^ t * τ ^ (∑ s ∈ Finset.range t, adaptiveTrials f g lmo blocks η τ x₀ M₀ s) * M₀ := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [adaptiveSmooth_succ, adaptiveCandSmooth_def, ih, Finset.sum_range_succ, pow_add, pow_succ]
    ring
omit [Fintype I] in
/-- Independence of `shortStepNext lmo g J M x` from LMO values outside `(g x i)_{i ∈ J}`. -/
theorem shortStepNext_congr_lmo {lmo₁ lmo₂ : ∀ i, H i → H i} (g : PiLp 2 H → PiLp 2 H)
    (J : Finset I) (M : ℝ) (x : PiLp 2 H) (hlmo : ∀ i ∈ J, lmo₁ i (g x i) = lmo₂ i (g x i)) :
    shortStepNext lmo₁ g J M x = shortStepNext lmo₂ g J M x := by
  ext i; by_cases hi : i ∈ J <;> simp [hi, coordShortStep_def, hlmo]
/-- Independence of `adaptiveStep` from LMO values outside `(g st.1 i)_{i ∈ J}`: one coordinate
LMO evaluation per `i ∈ J` suffices across all backtracking trials in the step. -/
theorem adaptiveStep_congr_lmo (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    {lmo₁ lmo₂ : ∀ i, H i → H i} (J : Finset I) (η τ : ℝ) (st : PiLp 2 H × ℝ)
    (hlmo : ∀ i ∈ J, lmo₁ i (g st.1 i) = lmo₂ i (g st.1 i)) :
    adaptiveStep f g lmo₁ J η τ st = adaptiveStep f g lmo₂ J η τ st := by
  have htr : adaptiveStepTrials f g lmo₁ J η τ st.2 st.1 =
      adaptiveStepTrials f g lmo₂ J η τ st.2 st.1 := by
    classical simp only [adaptiveStepTrials_def, shortStepNext_congr_lmo g J _ st.1 hlmo]
  rw [adaptiveStep_def, adaptiveStep_def, htr, shortStepNext_congr_lmo g J _ st.1 hlmo]
/-- Cumulative `(f, ∇f)` evaluation count in the first `t` iterations of adaptive BCFW. -/
def adaptiveEvalCount (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) (lmo : ∀ i, H i → H i)
    (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ∑ s ∈ Finset.range t, adaptiveTrials f g lmo blocks η τ x₀ M₀ s
/-- Defining formula for `adaptiveEvalCount`. -/
theorem adaptiveEvalCount_def (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveEvalCount f g lmo blocks η τ x₀ M₀ t =
      t + 1 + ∑ s ∈ Finset.range t, adaptiveTrials f g lmo blocks η τ x₀ M₀ s := by rfl
/-- Initial evaluation count at `t = 0` (`1` evaluation of `(f x₀, g x₀)`). -/
@[simp, grind =] theorem adaptiveEvalCount_zero (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) :
    adaptiveEvalCount f g lmo blocks η τ x₀ M₀ 0 = 1 := by simp [adaptiveEvalCount_def]
/-- One-step recursion for `adaptiveEvalCount`: iteration `t` adds `1 + j_t` evaluations. -/
@[simp, grind =] theorem adaptiveEvalCount_succ (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H)
    (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I) (η τ : ℝ) (x₀ : PiLp 2 H) (M₀ : ℝ) (t : ℕ) :
    adaptiveEvalCount f g lmo blocks η τ x₀ M₀ (t + 1) =
      adaptiveEvalCount f g lmo blocks η τ x₀ M₀ t +
        (1 + adaptiveTrials f g lmo blocks η τ x₀ M₀ t) := by
  rw [adaptiveEvalCount_def, adaptiveEvalCount_def, Finset.sum_range_succ]; omega
end AdaptiveTrajectory

/-! ### Smoothness-estimate threshold bounds and multi-step Huber progress -/

section SmoothnessAndProgress
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Every accepted iterate `(x (t + 1), M (t + 1))` satisfies `AdaptiveAccepts` at `x t`. -/
theorem adaptiveAccepts_step {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) (t : ℕ) :
    AdaptiveAccepts f g (adaptiveIter f g lmo blocks η τ x₀ M₀ t)
      (adaptiveIter f g lmo blocks η τ x₀ M₀ (t + 1))
      (adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + 1)) := by
  classical
  have hex := exists_adaptiveAccepts hL lmo (blocks t) hf hg hsm hη hτ
    (adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀ t)
    (adaptiveIter f g lmo blocks η τ x₀ M₀ t)
  rw [adaptiveIter_succ, adaptiveSmooth_succ, adaptiveTrials_def, adaptiveStepTrials_eq_find hex]
  exact Nat.find_spec hex
/-- Any trial `j < adaptiveTrials ... t` fails `AdaptiveAccepts`. -/
theorem not_adaptiveAccepts_of_lt_adaptiveTrials {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) {t j : ℕ}
    (hj : j < adaptiveTrials f g lmo blocks η τ x₀ M₀ t) :
    ¬ AdaptiveAccepts f g (adaptiveIter f g lmo blocks η τ x₀ M₀ t)
      (shortStepNext lmo g (blocks t)
        (adaptiveCandSmooth η τ (adaptiveSmooth f g lmo blocks η τ x₀ M₀ t) j)
        (adaptiveIter f g lmo blocks η τ x₀ M₀ t))
      (adaptiveCandSmooth η τ (adaptiveSmooth f g lmo blocks η τ x₀ M₀ t) j) := by
  classical
  have hex := exists_adaptiveAccepts hL lmo (blocks t) hf hg hsm hη hτ
    (adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀ t)
    (adaptiveIter f g lmo blocks η τ x₀ M₀ t)
  rw [adaptiveTrials_def, adaptiveStepTrials_eq_find hex] at hj
  exact Nat.find_min hex hj
/-- Strict overshoot bound: whenever `1 ≤ adaptiveTrials ... t`, `M (t + 1) < τ * L`. -/
theorem adaptiveSmooth_succ_lt_of_trials_pos {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) {t : ℕ}
    (htr : 1 ≤ adaptiveTrials f g lmo blocks η τ x₀ M₀ t) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + 1) < τ * L := by
  set j := adaptiveTrials f g lmo blocks η τ x₀ M₀ t
  have hlt := lt_of_not_adaptiveAccepts hL hf hg hsm
    (not_adaptiveAccepts_of_lt_adaptiveTrials hL lmo blocks hf hg hsm hη hτ hM₀ x₀
      (t := t) (j := j - 1) (by omega))
  rw [adaptiveSmooth_succ, show adaptiveTrials f g lmo blocks η τ x₀ M₀ t = j from rfl,
    show j = j - 1 + 1 by omega, adaptiveCandSmooth_succ]
  exact mul_lt_mul_of_pos_left hlt (zero_lt_one.trans hτ)
/-- Forward invariance of `M_t ≤ τ * L` across one step when `0 < η ≤ 1 < τ`. -/
theorem adaptiveSmooth_succ_le_of_le {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) {t : ℕ}
    (hle : adaptiveSmooth f g lmo blocks η τ x₀ M₀ t ≤ τ * L) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + 1) ≤ τ * L := by
  rcases Nat.eq_zero_or_pos (adaptiveTrials f g lmo blocks η τ x₀ M₀ t) with hj0 | hj_pos
  · rw [adaptiveSmooth_succ, hj0, adaptiveCandSmooth_zero]
    nlinarith [adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀ t]
  · exact (adaptiveSmooth_succ_lt_of_trials_pos hL lmo blocks hf hg hsm hη hτ hM₀ x₀ hj_pos).le
/-- Forward invariance of `M_t ≤ τ * L` across arbitrary future horizons `t₁ ≤ t₂`. -/
theorem adaptiveSmooth_le_of_le {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (hle : adaptiveSmooth f g lmo blocks η τ x₀ M₀ t₁ ≤ τ * L) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ t₂ ≤ τ * L := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht; subst hd; clear ht
  induction d with
  | zero => simpa using hle
  | succ k ih =>
    rw [show t₁ + (k + 1) = (t₁ + k) + 1 by omega]
    exact adaptiveSmooth_succ_le_of_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀ ih
/-- Pre-threshold regime: for every `t < adaptiveThreshold η τ L M₀`, `M_t = η ^ t * M₀` and
`τ * L < M_t`. -/
theorem adaptiveSmooth_eq_and_gt_of_lt_adaptiveThreshold {L η τ M₀ : ℝ} (hL : 0 < L)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hτ : 1 < τ) (x₀ : PiLp 2 H) {t : ℕ} (ht : t < adaptiveThreshold η τ L M₀) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ t = η ^ t * M₀ ∧
      τ * L < adaptiveSmooth f g lmo blocks η τ x₀ M₀ t := by
  have heq : adaptiveSmooth f g lmo blocks η τ x₀ M₀ t = η ^ t * M₀ := by
    induction t with
    | zero => simp
    | succ s ih =>
      have hs_eq := ih (Nat.lt_of_succ_lt ht)
      have hgt : τ * L < η ^ (s + 1) * M₀ := lt_pow_mul_of_lt_adaptiveThreshold ht
      have hcand0 : L ≤ adaptiveCandSmooth η τ (adaptiveSmooth f g lmo blocks η τ x₀ M₀ s) 0 := by
        rw [adaptiveCandSmooth_zero, hs_eq]
        linarith [lt_mul_of_one_lt_left hL hτ,
          show η * (η ^ s * M₀) = η ^ (s + 1) * M₀ by rw [pow_succ']; ring]
      have htr0 : adaptiveTrials f g lmo blocks η τ x₀ M₀ s = 0 := by
        rw [adaptiveTrials_def]
        exact adaptiveStepTrials_eq_zero_of_accepts
          (adaptiveAccepts_of_le hL hcand0 hf hg hsm _ _)
      rw [adaptiveSmooth_succ, htr0, adaptiveCandSmooth_zero, hs_eq, pow_succ']; ring
  exact ⟨heq, heq ▸ lt_pow_mul_of_lt_adaptiveThreshold ht⟩
/-- Post-threshold regime: when `∃ s, η ^ s * M₀ ≤ τ * L` and `t ≥ adaptiveThreshold η τ L M₀`,
one has `M_t ≤ τ * L`. -/
theorem adaptiveSmooth_le_of_adaptiveThreshold_le {L η τ M₀ : ℝ} (hL : 0 < L)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H)
    (hex : ∃ s : ℕ, η ^ s * M₀ ≤ τ * L) {t : ℕ} (ht : adaptiveThreshold η τ L M₀ ≤ t) :
    adaptiveSmooth f g lmo blocks η τ x₀ M₀ t ≤ τ * L := by
  set t₀ := adaptiveThreshold η τ L M₀
  have hp_t₀ : η ^ t₀ * M₀ ≤ τ * L := pow_adaptiveThreshold_mul_le hex
  have ht₀_le : adaptiveSmooth f g lmo blocks η τ x₀ M₀ t₀ ≤ τ * L := by
    rcases Nat.eq_zero_or_pos t₀ with ht₀0 | ht₀_pos
    · rw [ht₀0, adaptiveSmooth_zero]; simpa [ht₀0] using hp_t₀
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_pos.ne'
      rw [hs]
      rcases Nat.eq_zero_or_pos (adaptiveTrials f g lmo blocks η τ x₀ M₀ s) with hj0 | hj_pos
      · have hs_lt : s < adaptiveThreshold η τ L M₀ := by change s < t₀; omega
        have hs_eq := (adaptiveSmooth_eq_and_gt_of_lt_adaptiveThreshold hL lmo blocks hf hg hsm
          hτ x₀ hs_lt).1
        rw [adaptiveSmooth_succ, hj0, adaptiveCandSmooth_zero, hs_eq,
          show η * (η ^ s * M₀) = η ^ (s + 1) * M₀ by rw [pow_succ']; ring]
        simpa [hs, Nat.succ_eq_add_one] using hp_t₀
      · exact (adaptiveSmooth_succ_lt_of_trials_pos hL lmo blocks hf hg hsm hη hτ hM₀ x₀
          hj_pos).le
  exact adaptiveSmooth_le_of_le hL lmo blocks hf hg hsm hη hη1 hτ hM₀ x₀ ht ht₀_le

/-- Single-step progress bound `progressP ... t ≤ f (x t) - f (x (t + 1))` along adaptive BCFW. -/
theorem progressP_le_sub_adaptive {L η τ M₀ : ℝ} (hL : 0 < L) {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (lmo : ∀ i, H i → H i) (blocks : ℕ → Finset I)
    (hf : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ)
    (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀) (x₀ : PiLp 2 H) (t : ℕ) :
    progressP g blocks (adaptiveSmooth f g lmo blocks η τ x₀ M₀)
        (adaptiveIter f g lmo blocks η τ x₀ M₀) t ≤
      f (adaptiveIter f g lmo blocks η τ x₀ M₀ t) -
        f (adaptiveIter f g lmo blocks η τ x₀ M₀ (t + 1)) := by
  classical
  set x := adaptiveIter f g lmo blocks η τ x₀ M₀
  set M := adaptiveSmooth f g lmo blocks η τ x₀ M₀
  set J := blocks t
  set Δx := x t - x (t + 1)
  set Δg := g (x t) - g (x (t + 1))
  have hM₁ : 0 < M (t + 1) := adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀ _
  have hacc : ‖Δg‖ ^ 2 / (2 * M (t + 1)) ≤ f (x t) - f (x (t + 1)) - ⟪g (x (t + 1)), Δx⟫ :=
    adaptiveAccepts_iff.1 (adaptiveAccepts_step hL lmo blocks hf hg hsm hη hτ hM₀ x₀ t)
  have hproj_Δx : blockProj J Δx = Δx :=
    blockProj_sub_shortStepNext lmo g J (M (t + 1)) (x t)
  have hinn_Δg : ⟪blockProj J Δg, Δx⟫ = ⟪g (x t), Δx⟫ - ⟪g (x (t + 1)), Δx⟫ := by
    rw [inner_blockProj_left, ← inner_blockProj_right, hproj_Δx, inner_sub_left]
  have hsq : 0 ≤ ‖blockProj J Δg - M (t + 1) • Δx‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hM₁.le, mul_pow,
    hinn_Δg] at hsq
  have hquad : ⟪g (x t), Δx⟫ - M (t + 1) * ‖Δx‖ ^ 2 / 2 ≤
      ⟪g (x (t + 1)), Δx⟫ + ‖blockProj J Δg‖ ^ 2 / (2 * M (t + 1)) := by
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * M (t + 1))]
    have hlhs : (⟪g (x t), Δx⟫ - M (t + 1) * ‖Δx‖ ^ 2 / 2) * (2 * M (t + 1)) =
        2 * M (t + 1) * ⟪g (x t), Δx⟫ - M (t + 1) ^ 2 * ‖Δx‖ ^ 2 := by ring
    have hrhs : (⟪g (x (t + 1)), Δx⟫ + ‖blockProj J Δg‖ ^ 2 / (2 * M (t + 1))) * (2 * M (t + 1)) =
        2 * M (t + 1) * ⟪g (x (t + 1)), Δx⟫ + ‖blockProj J Δg‖ ^ 2 := by field_simp [hM₁.ne']
    linarith
  have hsplit_div : ‖Δg‖ ^ 2 / (2 * M (t + 1)) =
      ‖blockProj J Δg‖ ^ 2 / (2 * M (t + 1)) +
        ‖blockProj (Finset.univ \ J) Δg‖ ^ 2 / (2 * M (t + 1)) := by
    rw [norm_sq_eq_norm_blockProj_sq_add_compl J Δg, add_div]
  rw [progressP_def]
  change ⟪g (x t), Δx⟫ - M (t + 1) * ‖Δx‖ ^ 2 / 2 +
      ‖blockProj (Finset.univ \ J) Δg‖ ^ 2 / (2 * M (t + 1)) ≤ f (x t) - f (x (t + 1))
  linarith
/-- Objective sequence `t ↦ f (adaptiveIter ... t)` is monotonically nonincreasing. -/
theorem antitone_f_adaptiveIter {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ} (hL : 0 < L)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    (blocks : ℕ → Finset I) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    {x₀ : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C) :
    Antitone (fun t ↦ f (adaptiveIter f g lmo blocks η τ x₀ M₀ t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    have hp_nn := progressP_nonneg rfl
      (adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀ _) hlmo
      (adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη (zero_lt_one.trans hτ) hM₀ hx₀ t)
    linarith [progressP_le_sub_adaptive hL lmo blocks hf hg hsm hη hτ hM₀ x₀ t]
/-- `K`-window full Frank–Wolfe gap Huber progress bound along adaptive BCFW. -/
theorem huberPerspective_fwGap_le_sub_adaptiveIter {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ}
    (hL : 0 < L) {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    {x₀ : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    Optimization.huberPerspective
        (fwGap C g (adaptiveIter f g lmo blocks η τ x₀ M₀ t) +
          extraGap C g blocks K (adaptiveIter f g lmo blocks η τ x₀ M₀) t)
        (∑ k ∈ Finset.Icc 1 K,
          adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + k) * fullDiam C ^ 2) ≤
      f (adaptiveIter f g lmo blocks η τ x₀ M₀ t) -
        f (adaptiveIter f g lmo blocks η τ x₀ M₀ (t + K)) := by
  set x := adaptiveIter f g lmo blocks η τ x₀ M₀
  have hfw := huberPerspective_fwGap_le_sum_progressP hbi
    (fun k _ ↦ adaptiveSmooth_pos f g lmo blocks hη (zero_lt_one.trans hτ) x₀ hM₀ _)
    (fun k _ ↦ rfl) (fun i ↦ ⟨x₀ i, mem_prodSet_iff.1 hx₀ i⟩) hC_bdd hC_conv hlmo
    (adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη (zero_lt_one.trans hτ) hM₀ hx₀ t)
  have hsum_le : ∑ k ∈ Finset.range K,
      progressP g blocks (adaptiveSmooth f g lmo blocks η τ x₀ M₀) x (t + k) ≤
      ∑ k ∈ Finset.range K, (f (x (t + k)) - f (x (t + k + 1))) :=
    Finset.sum_le_sum fun k _ ↦ progressP_le_sub_adaptive hL lmo blocks hf hg hsm hη hτ hM₀ x₀ _
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f (x (t + k)) - f (x (t + k + 1))) =
      f (x t) - f (x (t + m)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, show t + (m + 1) = t + m + 1 by omega]; ring
  exact hfw.trans (hsum_le.trans_eq (htele K))
/-- **`K`-window primal gap Huber progress bound** along adaptive BCFW. -/
theorem huberPerspective_le_sub_adaptiveIter {C : ∀ i, Set (H i)} {L η τ M₀ : ℝ} (hL : 0 < L)
    {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} {lmo : ∀ i, H i → H i}
    {blocks : ℕ → Finset I} {K : ℕ} (hbi : IsBlockIterative K blocks)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hf : ConvexOn ℝ univ f) (hg : HasGrad f g)
    (hsm : IsSmoothOn L f g univ) (hη : 0 < η) (hτ : 1 < τ) (hM₀ : 0 < M₀)
    {x₀ xStar : PiLp 2 H} (hx₀ : x₀ ∈ prodSet C) (hxStar : xStar ∈ prodSet C)
    (hmin : IsMinOn f (prodSet C) xStar) (t : ℕ) :
    Optimization.huberPerspective
        (f (adaptiveIter f g lmo blocks η τ x₀ M₀ t) - f xStar +
          extraGap C g blocks K (adaptiveIter f g lmo blocks η τ x₀ M₀) t)
        (∑ k ∈ Finset.Icc 1 K,
          adaptiveSmooth f g lmo blocks η τ x₀ M₀ (t + k) * fullDiam C ^ 2) ≤
      f (adaptiveIter f g lmo blocks η τ x₀ M₀ t) -
        f (adaptiveIter f g lmo blocks η τ x₀ M₀ (t + K)) := by
  set x := adaptiveIter f g lmo blocks η τ x₀ M₀
  have hx_mem := adaptiveIter_mem_prodSet f g blocks hC_conv hlmo hη
    (zero_lt_one.trans hτ) hM₀ hx₀
  have hsub_nn : 0 ≤ f (x t) - f xStar := sub_nonneg.2 (isMinOn_iff.1 hmin _ (hx_mem t))
  have hextra_nn : 0 ≤ extraGap C g blocks K x t :=
    extraGap_nonneg hC_bdd fun k _ ↦ hx_mem (t + k)
  have hle_fw : f (x t) - f xStar ≤ fwGap C g (x t) :=
    sub_le_fwGap hC_bdd (hf.subset (subset_univ _) (convex_prodSet hC_conv))
      (hg.hasGradOn (prodSet C)) (hx_mem t) hxStar
  exact (Optimization.huberPerspective_mono_left (add_nonneg hsub_nn hextra_nn)
    (show f (x t) - f xStar + extraGap C g blocks K x t ≤
      fwGap C g (x t) + extraGap C g blocks K x t by linarith)).trans
    (huberPerspective_fwGap_le_sub_adaptiveIter hL hbi hC_bdd hC_conv hlmo hf hg hsm hη hτ hM₀
      hx₀ t)
end SmoothnessAndProgress

end Papers.arxiv_2409_06931
end
end
