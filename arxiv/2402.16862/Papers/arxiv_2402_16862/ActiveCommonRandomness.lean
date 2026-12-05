module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Apurva Dhingra, Ankur A. Kulkarni,
"Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control",
arXiv:2402.16862 (v1), https://arxiv.org/abs/2402.16862v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2402_16862/README.md.
-/

public import Papers.arxiv_2402_16862.NoSignalingPolytope

/-!
# No-Signaling with Active Common Randomness

This module formalizes Section 4.1 ("No-signaling with active common randomness"), including
Conjecture 4.1, its explicit 4-state
refutation (`\label{eq:pw2}`, Table 1 `\label{Table:2w3}`),
and full observation encoding via active common randomness (`Section3n4_version2.tex:343-344`) of
Dhingra and Kulkarni, *Revisiting Common Randomness, No-signaling and Information Structure in
Decentralized Control* (`arXiv:2402.16862v1`), proved under standard Lean axioms.

We formalize:
- **Active common randomness framework** (`IsCommonRandomnessKernel`, `jointWAB`,
  `activeCRStrategy`, `IsActiveCRGeneratedWith`, `IsActiveCRGenerated`): a mediator observing
  $(A, B)$ generates common randomness $W$ according to a conditional kernel $P(W \mid A, B)$,
  inducing $P(W, A, B) = P(W \mid A, B) P(A, B)$, and agents locally randomize via
  $P(X \mid A, W)$ and $P(Y \mid B, W)$. Each conditional slice $P(x, y \mid a, b, w)$ is a
  behavioural strategy, and under a strictly positive observation prior $P(A, B)$, `jointWAB` is
  passive if and only if $P(W \mid A, B)$ is independent of $(A, B)$, in which case
  `activeCRStrategy` yields a local strategy.
- **Refutation of Conjecture 4.1** (`ActiveCommonRandomnessConjecture`,
  `ActiveCommonRandomnessConjectureAny`): an explicit active common randomness mechanism on
  $W = \mathrm{Fin}\,4$ (`counterexampleActiveCRKernel`, `counterexampleActiveKernelX`,
  `counterexampleActiveKernelY`) generates `binaryCounterexampleStrategy`
  $\in \mathscr{NS} \setminus \mathscr{L}$, showing that active common randomness is essential and
  can produce non-local no-signaling strategies.
- **Full observation encoding**: when $W = A \times B$, the deterministic encoding kernel
  `fullObservationCRKernel` (defined without decidable equality assumptions) lets arbitrary
  centralized observation-dependent action kernels be realized via active common randomness,
  including genuinely signaling strategies outside $\mathscr{NS}$.

## Main declarations
- `Papers.arxiv_2402_16862.IsCommonRandomnessKernel`, `Papers.arxiv_2402_16862.jointWAB`,
  `Papers.arxiv_2402_16862.activeCRStrategy`,
  `Papers.arxiv_2402_16862.isBipartiteStrategy_activeCRStrategy`,
  `Papers.arxiv_2402_16862.isBehaviouralStrategy_activeCRSlice`,
  `Papers.arxiv_2402_16862.isPassiveCommonRandomness_jointWAB_iff`,
  `Papers.arxiv_2402_16862.isLocalStrategyWith_activeCRStrategy_of_passive`,
  `Papers.arxiv_2402_16862.IsActiveCRGeneratedWith`,
  `Papers.arxiv_2402_16862.IsActiveCRGenerated`,
  `Papers.arxiv_2402_16862.ActiveCommonRandomnessConjecture`,
  `Papers.arxiv_2402_16862.ActiveCommonRandomnessConjectureAny`.
- `Papers.arxiv_2402_16862.counterexampleActiveCRKernel`,
  `Papers.arxiv_2402_16862.counterexampleActiveKernelX`,
  `Papers.arxiv_2402_16862.counterexampleActiveKernelY`,
  `Papers.arxiv_2402_16862.counterexampleActiveSlice`,
  `Papers.arxiv_2402_16862.isActiveCommonRandomness_counterexampleActiveCRKernel`,
  `Papers.arxiv_2402_16862.activeCRStrategy_counterexample_eq_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.isActiveCRGeneratedWith_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.isActiveCRGenerated_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.not_activeCommonRandomnessConjecture_fin4`,
  `Papers.arxiv_2402_16862.not_activeCommonRandomnessConjectureAny_fin2`,
  `Papers.arxiv_2402_16862.exists_noSignaling_activeCR_not_local`.
- `Papers.arxiv_2402_16862.fullObservationCRKernel`,
  `Papers.arxiv_2402_16862.isCommonRandomnessKernel_fullObservationCRKernel`,
  `Papers.arxiv_2402_16862.activeCRStrategy_fullObservationCRKernel`,
  `Papers.arxiv_2402_16862.isActiveCommonRandomness_fullObservationCRKernel`,
  `Papers.arxiv_2402_16862.swapObservationStrategy`,
  `Papers.arxiv_2402_16862.not_isNoSignalingStrategy_swapObservationStrategy`.

## Source correspondence
In `Section3n4_version2.tex` (Section 4.1, lines 156–348) and
`section4_proof2.tex` (Table 1, lines 117–149) of
`arXiv:2402.16862v1`:
- Section 4.1:
  `IsCommonRandomnessKernel`, `jointWAB`, `activeCRStrategy`,
  `isBipartiteStrategy_activeCRStrategy`, `isBehaviouralStrategy_activeCRSlice`,
  `condIndep_and_noSignaling_activeCRSlice`, `isPassiveCommonRandomness_jointWAB_iff`,
  `isActiveCommonRandomness_jointWAB_iff`, `isLocalStrategyWith_activeCRStrategy_of_passive`,
  `IsActiveCRGeneratedWith`, `IsActiveCRGenerated`.
- Section 4.1, Conjecture 4.1: `ActiveCommonRandomnessConjecture`,
  `ActiveCommonRandomnessConjectureAny`, `not_activeCommonRandomnessConjecture_fin4`,
  `not_activeCommonRandomnessConjecture_fin4_uniformBinaryPrior`,
  `not_activeCommonRandomnessConjectureAny_fin2`, `exists_noSignaling_activeCR_not_local`.
- Section 4.1.1 (`\label{eq:pw2}`,
  Table 1 `\label{Table:2w3}`): `counterexampleActiveCRKernel`, `counterexampleActiveKernelX`,
  `counterexampleActiveKernelY`, `counterexampleActiveSlice`,
  `counterexampleActiveSlice_zero`, `counterexampleActiveSlice_one`,
  `counterexampleActiveSlice_two`, `counterexampleActiveSlice_three`,
  `isCommonRandomnessKernel_counterexampleActiveCRKernel`,
  `isLocalActionDist_counterexampleActiveKernelX`,
  `isLocalActionDist_counterexampleActiveKernelY`,
  `isActiveCommonRandomness_counterexampleActiveCRKernel`,
  `activeCRStrategy_counterexample_eq_binaryCounterexampleStrategy`,
  `isActiveCRGeneratedWith_binaryCounterexampleStrategy`,
  `isActiveCRGenerated_binaryCounterexampleStrategy`.
- Section 4.1.2 (`Section3n4_version2.tex:343-344`): `fullObservationCRKernel`,
  `isCommonRandomnessKernel_fullObservationCRKernel`,
  `activeCRStrategy_fullObservationCRKernel`,
  `isActiveCommonRandomness_fullObservationCRKernel`,
  `swapObservationStrategy`, `not_isNoSignalingStrategy_swapObservationStrategy`,
  `not_isPosteriorInvariant_swapObservationStrategy`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16862

open scoped BigOperators
open Set

variable {A B W X Y : Type*}

/-! ### Section 4.1: Active Common Randomness Mechanisms -/

/-- A conditional kernel `pW : A → B → W → ℝ` is a valid **common randomness kernel**
$P(W \mid A, B)$ if all entries are nonnegative and sum to $1$ over `W` for every `(a, b)`. -/
def IsCommonRandomnessKernel [Fintype W] (pW : A → B → W → ℝ) : Prop :=
  (∀ a b w, 0 ≤ pW a b w) ∧ (∀ a b, ∑ w : W, pW a b w = 1)

/-- Definitional unfolding of `IsCommonRandomnessKernel`. -/
lemma isCommonRandomnessKernel_def [Fintype W] (pW : A → B → W → ℝ) :
    IsCommonRandomnessKernel pW =
      ((∀ a b w, 0 ≤ pW a b w) ∧ (∀ a b, ∑ w : W, pW a b w = 1)) := by rfl

/-- Characterization of `IsCommonRandomnessKernel`. -/
@[simp, grind =]
theorem isCommonRandomnessKernel_iff [Fintype W] {pW : A → B → W → ℝ} :
    IsCommonRandomnessKernel pW ↔
      (∀ a b w, 0 ≤ pW a b w) ∧ (∀ a b, ∑ w : W, pW a b w = 1) := by rfl

/-- Every entry of a common randomness kernel is nonnegative. -/
theorem IsCommonRandomnessKernel.nonneg [Fintype W] {pW : A → B → W → ℝ}
    (hpW : IsCommonRandomnessKernel pW) (a : A) (b : B) (w : W) : 0 ≤ pW a b w :=
  hpW.1 a b w

/-- The distribution `pW a b` sums to `1` over `W` for each observation pair `(a, b)`. -/
theorem IsCommonRandomnessKernel.sum_eq_one [Fintype W] {pW : A → B → W → ℝ}
    (hpW : IsCommonRandomnessKernel pW) (a : A) (b : B) : ∑ w : W, pW a b w = 1 :=
  hpW.2 a b

/-- Every entry of a common randomness kernel is at most `1`. -/
theorem IsCommonRandomnessKernel.le_one [Fintype W] {pW : A → B → W → ℝ}
    (hpW : IsCommonRandomnessKernel pW) (a : A) (b : B) (w : W) : pW a b w ≤ 1 :=
  calc
    pW a b w ≤ ∑ w' : W, pW a b w' :=
      Finset.single_le_sum (fun w' _ ↦ hpW.nonneg a b w') (Finset.mem_univ w)
    _ = 1 := hpW.sum_eq_one a b

/-- The 3-variable joint distribution $P(W, A, B) = P(W \mid A, B) P(A, B)$ induced by an
observation prior `pAB` and a common randomness kernel `pW`. -/
def jointWAB (pAB : A → B → ℝ) (pW : A → B → W → ℝ) (w : W) (a : A) (b : B) : ℝ :=
  pW a b w * pAB a b

/-- Definitional unfolding of `jointWAB`. -/
lemma jointWAB_def (pAB : A → B → ℝ) (pW : A → B → W → ℝ) :
    jointWAB pAB pW = fun w a b ↦ pW a b w * pAB a b := by rfl

/-- Pointwise evaluation of `jointWAB`. -/
@[simp, grind =]
theorem jointWAB_apply (pAB : A → B → ℝ) (pW : A → B → W → ℝ) (w : W) (a : A) (b : B) :
    jointWAB pAB pW w a b = pW a b w * pAB a b := by rfl

/-- Summing `jointWAB pAB pW` over `W` recovers the observation prior `pAB`. -/
theorem sum_jointWAB_eq_prior [Fintype W] (pAB : A → B → ℝ) (pW : A → B → W → ℝ)
    (hpW : IsCommonRandomnessKernel pW) (a : A) (b : B) :
    ∑ w : W, jointWAB pAB pW w a b = pAB a b := by
  simp_rw [jointWAB_apply, ← Finset.sum_mul, hpW.sum_eq_one a b, one_mul]

/-- All entries of `jointWAB pAB pW` are nonnegative when `pAB` is a valid observation prior and
`pW` is a common randomness kernel. -/
theorem jointWAB_nonneg [Fintype W] [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hpAB : IsObservationPrior pAB)
    {pW : A → B → W → ℝ} (hpW : IsCommonRandomnessKernel pW) (w : W) (a : A) (b : B) :
    0 ≤ jointWAB pAB pW w a b :=
  mul_nonneg (hpW.nonneg a b w) (hpAB.nonneg a b)

/-- The 3-variable joint distribution `jointWAB pAB pW` sums to `1` over `W × A × B`. -/
theorem sum_jointWAB_eq_one [Fintype W] [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hpAB : IsObservationPrior pAB)
    {pW : A → B → W → ℝ} (hpW : IsCommonRandomnessKernel pW) :
    ∑ w : W, ∑ a : A, ∑ b : B, jointWAB pAB pW w a b = 1 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans ?_
  simp_rw [sum_jointWAB_eq_prior pAB pW hpW]
  exact hpAB.sum_eq_one

/-- Bipartite strategy generated by common randomness kernel $P(W \mid A, B)$ and local action
kernels $P(X \mid A, W)$ and $P(Y \mid B, W)$:
$P(x, y \mid a, b) = \sum_{w \in W} P(w \mid a, b) P(x \mid a, w) P(y \mid b, w)$. -/
def activeCRStrategy [Fintype W] (pW : A → B → W → ℝ) (pX : A → W → X → ℝ)
    (pY : B → W → Y → ℝ) : BipartiteStrategy A B X Y :=
  fun a b x y ↦ ∑ w : W, pW a b w * pX a w x * pY b w y

/-- Definitional unfolding of `activeCRStrategy`. -/
lemma activeCRStrategy_def [Fintype W] (pW : A → B → W → ℝ) (pX : A → W → X → ℝ)
    (pY : B → W → Y → ℝ) :
    activeCRStrategy pW pX pY =
      fun a b x y ↦ ∑ w : W, pW a b w * pX a w x * pY b w y := by rfl

/-- Pointwise evaluation of `activeCRStrategy`. -/
@[simp, grind =]
theorem activeCRStrategy_apply [Fintype W] (pW : A → B → W → ℝ) (pX : A → W → X → ℝ)
    (pY : B → W → Y → ℝ) (a : A) (b : B) (x : X) (y : Y) :
    activeCRStrategy pW pX pY a b x y = ∑ w : W, pW a b w * pX a w x * pY b w y := by rfl

/-- Any strategy `activeCRStrategy pW pX pY` formed from a common randomness kernel and local
action distributions is a valid bipartite strategy. -/
theorem isBipartiteStrategy_activeCRStrategy [Fintype W] [Fintype X] [Fintype Y]
    {pW : A → B → W → ℝ} {pX : A → W → X → ℝ} {pY : B → W → Y → ℝ}
    (hpW : IsCommonRandomnessKernel pW)
    (hpX : ∀ w, IsLocalActionDist (fun a x ↦ pX a w x))
    (hpY : ∀ w, IsLocalActionDist (fun b y ↦ pY b w y)) :
    IsBipartiteStrategy (activeCRStrategy pW pX pY) := by
  refine isBipartiteStrategy_iff.mpr ⟨fun a b x y ↦ ?_, fun a b ↦ ?_⟩
  · rw [activeCRStrategy_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (mul_nonneg (hpW.nonneg a b w) ((hpX w).nonneg a x)) ((hpY w).nonneg b y)
  · simp_rw [activeCRStrategy_apply]
    have hinner : ∀ x : X,
        (∑ y : Y, ∑ w : W, pW a b w * pX a w x * pY b w y) =
          ∑ w : W, pW a b w * pX a w x := fun x ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, (hpY w).sum_eq_one b, mul_one]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have houter : (∑ w : W, ∑ x : X, pW a b w * pX a w x) = ∑ w : W, pW a b w := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, (hpX w).sum_eq_one a, mul_one]
    rw [houter, hpW.sum_eq_one a b]

/-- For each realization `w : W`, the conditional slice $P(x, y \mid a, b, w) =
p_X(x \mid a, w) p_Y(y \mid b, w)$ is a behavioural strategy. -/
theorem isBehaviouralStrategy_activeCRSlice [Fintype X] [Fintype Y]
    (pX : A → W → X → ℝ) (pY : B → W → Y → ℝ)
    (hpX : ∀ w, IsLocalActionDist (fun a x ↦ pX a w x))
    (hpY : ∀ w, IsLocalActionDist (fun b y ↦ pY b w y)) (w : W) :
    IsBehaviouralStrategy (fun a b x y ↦ pX a w x * pY b w y) :=
  isBehaviouralStrategy_iff.mpr ⟨fun a x ↦ pX a w x, fun b y ↦ pY b w y, hpX w, hpY w,
    fun _ _ _ _ ↦ rfl⟩

/-- For each realization `w : W`, the conditional slice $Q_w(x, y \mid a, b) =
p_X(x \mid a, w) p_Y(y \mid b, w)$ satisfies conditional independence $X \perp Y \mid A, B, W$ and
both non-dependence conditions $X \perp B \mid A, W$ and $Y \perp A \mid B, W$. -/
theorem condIndep_and_noSignaling_activeCRSlice [Fintype X] [Fintype Y]
    (pX : A → W → X → ℝ) (pY : B → W → Y → ℝ)
    (hpX : ∀ w, IsLocalActionDist (fun a x ↦ pX a w x))
    (hpY : ∀ w, IsLocalActionDist (fun b y ↦ pY b w y)) (w : W) :
    let Q : BipartiteStrategy A B X Y := fun a b x y ↦ pX a w x * pY b w y
    IsBipartiteStrategy Q ∧
      (∀ a b x y, Q a b x y = marginalX Q a b x * marginalY Q a b y) ∧
      (∀ a b b' x, marginalX Q a b x = marginalX Q a b' x) ∧
      (∀ a a' b y, marginalY Q a b y = marginalY Q a' b y) := by
  intro Q
  have hmX : ∀ a b x, marginalX Q a b x = pX a w x := fun a b x ↦ by
    simp only [Q, marginalX_apply, ← Finset.mul_sum, (hpY w).sum_eq_one b, mul_one]
  have hmY : ∀ a b y, marginalY Q a b y = pY b w y := fun a b y ↦ by
    simp only [Q, marginalY_apply, ← Finset.sum_mul, (hpX w).sum_eq_one a, one_mul]
  refine ⟨(isBehaviouralStrategy_activeCRSlice pX pY hpX hpY w).isBipartiteStrategy,
    fun a b x y ↦ by rw [hmX, hmY],
    fun a b b' x ↦ by rw [hmX, hmX],
    fun a a' b y ↦ by rw [hmY, hmY]⟩

/-- Under a strictly positive observation prior `pAB`, the joint distribution `jointWAB pAB pW`
satisfies passive common randomness if and only if the conditional kernel `pW a b w` is
independent of the observations `(a, b)`. -/
theorem isPassiveCommonRandomness_jointWAB_iff [Fintype W] [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hpAB : IsStrictlyPositivePrior pAB)
    {pW : A → B → W → ℝ} (hpW : IsCommonRandomnessKernel pW) :
    IsPassiveCommonRandomness (jointWAB pAB pW) ↔
      ∀ a a' b b' w, pW a b w = pW a' b' w := by
  rw [isPassiveCommonRandomness_iff]
  constructor
  · intro hpass a a' b b' w
    have h1 := hpass w a b
    have h2 := hpass w a' b'
    simp_rw [sum_jointWAB_eq_prior pAB pW hpW, jointWAB_apply] at h1 h2
    have h1' := mul_right_cancel₀ (hpAB.ne_zero a b) h1
    have h2' := mul_right_cancel₀ (hpAB.ne_zero a' b') h2
    exact h1'.trans h2'.symm
  · intro hind w a b
    rw [sum_jointWAB_eq_prior pAB pW hpW, jointWAB_apply]
    have hmarg : (∑ a' : A, ∑ b' : B, jointWAB pAB pW w a' b') = pW a b w := by
      simp only [jointWAB_apply]
      have hconst : ∀ a' b', pW a' b' w * pAB a' b' = pW a b w * pAB a' b' :=
        fun a' b' ↦ by rw [hind a' a b' b w]
      simp_rw [hconst, ← Finset.mul_sum, hpAB.isObservationPrior.sum_eq_one, mul_one]
    rw [hmarg]

/-- Under a strictly positive observation prior `pAB`, `jointWAB pAB pW` is active common randomness
if and only if `pW a b w` genuinely depends on `(a, b)`. -/
theorem isActiveCommonRandomness_jointWAB_iff [Fintype W] [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hpAB : IsStrictlyPositivePrior pAB)
    {pW : A → B → W → ℝ} (hpW : IsCommonRandomnessKernel pW) :
    IsActiveCommonRandomness (jointWAB pAB pW) ↔
      ∃ a a' b b' w, pW a b w ≠ pW a' b' w := by
  rw [isActiveCommonRandomness_iff_not_passive, isPassiveCommonRandomness_jointWAB_iff hpAB hpW]
  push Not
  rfl

/-- Whenever `jointWAB pAB pW` is passive common randomness under a strictly positive observation
prior, `activeCRStrategy pW pX pY` is a local strategy with shared randomness alphabet `W`. -/
theorem isLocalStrategyWith_activeCRStrategy_of_passive
    [Fintype W] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} (hpAB : IsStrictlyPositivePrior pAB)
    {pW : A → B → W → ℝ} (hpW : IsCommonRandomnessKernel pW)
    (pX : A → W → X → ℝ) (pY : B → W → Y → ℝ)
    (hpX : ∀ w, IsLocalActionDist (fun a x ↦ pX a w x))
    (hpY : ∀ w, IsLocalActionDist (fun b y ↦ pY b w y))
    (hpass : IsPassiveCommonRandomness (jointWAB pAB pW)) :
    IsLocalStrategyWith W (activeCRStrategy pW pX pY) := by
  have hind := (isPassiveCommonRandomness_jointWAB_iff hpAB hpW).mp hpass
  obtain ⟨a₀⟩ := hpAB.nonempty_left
  obtain ⟨b₀⟩ := hpAB.nonempty_right
  refine (isLocalStrategyWith_iff W).mpr
    ⟨fun w ↦ pW a₀ b₀ w, pX, pY, hpW.nonneg a₀ b₀, hpW.sum_eq_one a₀ b₀, hpX, hpY, fun a b x y ↦ ?_⟩
  rw [activeCRStrategy_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [hind a a₀ b b₀ w]

/-- A bipartite strategy `P` is generated by **active common randomness** on alphabet `W` under
observation prior `pAB` if there exist a common randomness kernel `pW` and local action kernels
`pX`, `pY` such that `jointWAB pAB pW` is active common randomness and
`P = activeCRStrategy pW pX pY`. -/
def IsActiveCRGeneratedWith (W : Type*) [Fintype W] [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) : Prop :=
  ∃ (pW : A → B → W → ℝ) (pX : A → W → X → ℝ) (pY : B → W → Y → ℝ),
    IsCommonRandomnessKernel pW ∧
    (∀ w, IsLocalActionDist (fun a x ↦ pX a w x)) ∧
    (∀ w, IsLocalActionDist (fun b y ↦ pY b w y)) ∧
    IsActiveCommonRandomness (jointWAB pAB pW) ∧
    P = activeCRStrategy pW pX pY

/-- Definitional unfolding of `IsActiveCRGeneratedWith`. -/
lemma isActiveCRGeneratedWith_def (W : Type*) [Fintype W] [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    IsActiveCRGeneratedWith W pAB P =
      (∃ (pW : A → B → W → ℝ) (pX : A → W → X → ℝ) (pY : B → W → Y → ℝ),
        IsCommonRandomnessKernel pW ∧
        (∀ w, IsLocalActionDist (fun a x ↦ pX a w x)) ∧
        (∀ w, IsLocalActionDist (fun b y ↦ pY b w y)) ∧
        IsActiveCommonRandomness (jointWAB pAB pW) ∧
        P = activeCRStrategy pW pX pY) := by rfl

/-- Characterization of `IsActiveCRGeneratedWith`. -/
@[simp, grind =]
theorem isActiveCRGeneratedWith_iff (W : Type*) [Fintype W] [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    IsActiveCRGeneratedWith W pAB P ↔
      ∃ (pW : A → B → W → ℝ) (pX : A → W → X → ℝ) (pY : B → W → Y → ℝ),
        IsCommonRandomnessKernel pW ∧
        (∀ w, IsLocalActionDist (fun a x ↦ pX a w x)) ∧
        (∀ w, IsLocalActionDist (fun b y ↦ pY b w y)) ∧
        IsActiveCommonRandomness (jointWAB pAB pW) ∧
        P = activeCRStrategy pW pX pY := by rfl

/-- A bipartite strategy `P` is generated by **active common randomness** on some finite alphabet
`Fin n` under observation prior `pAB`. -/
def IsActiveCRGenerated [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) : Prop :=
  ∃ n : ℕ, IsActiveCRGeneratedWith (Fin n) pAB P

/-- Definitional unfolding of `IsActiveCRGenerated`. -/
lemma isActiveCRGenerated_def [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (pAB : A → B → ℝ) (P : BipartiteStrategy A B X Y) :
    IsActiveCRGenerated pAB P = (∃ n : ℕ, IsActiveCRGeneratedWith (Fin n) pAB P) := by rfl

/-- Characterization of `IsActiveCRGenerated`. -/
@[simp, grind =]
theorem isActiveCRGenerated_iff [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    {pAB : A → B → ℝ} {P : BipartiteStrategy A B X Y} :
    IsActiveCRGenerated pAB P ↔ ∃ n : ℕ, IsActiveCRGeneratedWith (Fin n) pAB P := by rfl

/-- The conjecture asserting that any non-local strategy on `(A, B, X, Y)` generated by active
common randomness on alphabet `W` under prior `pAB` must violate the no-signaling conditions. -/
def ActiveCommonRandomnessConjecture (W A B X Y : Type*) [Fintype W] [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) : Prop :=
  ∀ P : BipartiteStrategy A B X Y,
    IsActiveCRGeneratedWith W pAB P → P ∉ LocalStrategies A B X Y →
      P ∉ NoSignalingStrategies A B X Y

/-- Definitional unfolding of `ActiveCommonRandomnessConjecture`. -/
lemma activeCommonRandomnessConjecture_def (W A B X Y : Type*) [Fintype W] [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) :
    ActiveCommonRandomnessConjecture W A B X Y pAB =
      (∀ P : BipartiteStrategy A B X Y,
        IsActiveCRGeneratedWith W pAB P → P ∉ LocalStrategies A B X Y →
          P ∉ NoSignalingStrategies A B X Y) := by rfl

/-- Characterization of `ActiveCommonRandomnessConjecture`. -/
@[simp, grind =]
theorem activeCommonRandomnessConjecture_iff (W A B X Y : Type*) [Fintype W] [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) :
    ActiveCommonRandomnessConjecture W A B X Y pAB ↔
      ∀ P : BipartiteStrategy A B X Y,
        IsActiveCRGeneratedWith W pAB P → P ∉ LocalStrategies A B X Y →
          P ∉ NoSignalingStrategies A B X Y := by rfl

/-- Alphabet-quantified form of `ActiveCommonRandomnessConjecture` asserting that no finite active
common randomness mechanism can generate a strategy in $\mathscr{NS} \setminus \mathscr{L}$. -/
def ActiveCommonRandomnessConjectureAny (A B X Y : Type*) [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) : Prop :=
  ∀ P : BipartiteStrategy A B X Y,
    IsActiveCRGenerated pAB P → P ∉ LocalStrategies A B X Y →
      P ∉ NoSignalingStrategies A B X Y

/-- Definitional unfolding of `ActiveCommonRandomnessConjectureAny`. -/
lemma activeCommonRandomnessConjectureAny_def (A B X Y : Type*) [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) :
    ActiveCommonRandomnessConjectureAny A B X Y pAB =
      (∀ P : BipartiteStrategy A B X Y,
        IsActiveCRGenerated pAB P → P ∉ LocalStrategies A B X Y →
          P ∉ NoSignalingStrategies A B X Y) := by rfl

/-- Characterization of `ActiveCommonRandomnessConjectureAny`. -/
@[simp, grind =]
theorem activeCommonRandomnessConjectureAny_iff (A B X Y : Type*) [Fintype A] [Fintype B]
    [Fintype X] [Fintype Y] (pAB : A → B → ℝ) :
    ActiveCommonRandomnessConjectureAny A B X Y pAB ↔
      ∀ P : BipartiteStrategy A B X Y,
        IsActiveCRGenerated pAB P → P ∉ LocalStrategies A B X Y →
          P ∉ NoSignalingStrategies A B X Y := by rfl

/-! ### Section 4.1.1: Counterexample Generating `binaryCounterexampleStrategy` via Active CR -/

/-- Active common randomness kernel $P(W \mid A, B)$ on $W = \mathrm{Fin}\,4$ (indexing
$\{1, 2, 3, 4\}$ by `0, 1, 2, 3`):
- for $b = 1$: uniform `1 / 4` on `Fin 4`;
- for $(a, b) = (1, 0)$: `0 ↦ 1/2`, `1 ↦ 1/3`, `2 ↦ 0`, `3 ↦ 1/6`;
- for $(a, b) = (0, 0)$: `0 ↦ 1/3`, `1 ↦ 1/2`, `2 ↦ 1/6`, `3 ↦ 0`. -/
def counterexampleActiveCRKernel : Fin 2 → Fin 2 → Fin 4 → ℝ :=
  fun a b w ↦
    if b = 1 then 1 / 4
    else if a = 1 then
      if w = 0 then 1 / 2 else if w = 1 then 1 / 3 else if w = 2 then 0 else 1 / 6
    else
      if w = 0 then 1 / 3 else if w = 1 then 1 / 2 else if w = 2 then 1 / 6 else 0

/-- Definitional unfolding of `counterexampleActiveCRKernel`. -/
lemma counterexampleActiveCRKernel_def :
    counterexampleActiveCRKernel = fun a b w ↦
      if b = 1 then (1 / 4 : ℝ)
      else if a = 1 then
        if w = 0 then 1 / 2 else if w = 1 then 1 / 3 else if w = 2 then 0 else 1 / 6
      else
        if w = 0 then 1 / 3 else if w = 1 then 1 / 2 else if w = 2 then 1 / 6 else 0 := by rfl

/-- Pointwise evaluation of `counterexampleActiveCRKernel`. -/
@[simp, grind =]
theorem counterexampleActiveCRKernel_apply (a b : Fin 2) (w : Fin 4) :
    counterexampleActiveCRKernel a b w =
      if b = 1 then 1 / 4
      else if a = 1 then
        if w = 0 then 1 / 2 else if w = 1 then 1 / 3 else if w = 2 then 0 else 1 / 6
      else
        if w = 0 then 1 / 3 else if w = 1 then 1 / 2 else if w = 2 then 1 / 6 else 0 := by rfl

/-- First agent's local action kernel $P(X \mid A, W)$ on $W = \mathrm{Fin}\,4$:
`if x = a + 1 then 1 else 0` for `w = 0, 2`, and `if x = a then 1 else 0` for `w = 1, 3`. -/
def counterexampleActiveKernelX : Fin 2 → Fin 4 → Fin 2 → ℝ :=
  fun a w x ↦
    if w = 0 ∨ w = 2 then (if x = a + 1 then 1 else 0)
    else (if x = a then 1 else 0)

/-- Definitional unfolding of `counterexampleActiveKernelX`. -/
lemma counterexampleActiveKernelX_def :
    counterexampleActiveKernelX = fun a w x ↦
      if w = 0 ∨ w = 2 then (if x = a + 1 then (1 : ℝ) else 0)
      else (if x = a then 1 else 0) := by rfl

/-- Pointwise evaluation of `counterexampleActiveKernelX`. -/
@[simp, grind =]
theorem counterexampleActiveKernelX_apply (a : Fin 2) (w : Fin 4) (x : Fin 2) :
    counterexampleActiveKernelX a w x =
      if w = 0 ∨ w = 2 then (if x = a + 1 then 1 else 0)
      else (if x = a then 1 else 0) := by rfl

/-- Second agent's local action kernel $P(Y \mid B, W)$ on $W = \mathrm{Fin}\,4$:
`y = b` (`w = 0`), `y = 0` (`w = 1`), `y = 1` (`w = 2`), and `y = b + 1` (`w = 3`). -/
def counterexampleActiveKernelY : Fin 2 → Fin 4 → Fin 2 → ℝ :=
  fun b w y ↦
    if w = 0 then (if y = b then 1 else 0)
    else if w = 1 then (if y = 0 then 1 else 0)
    else if w = 2 then (if y = 1 then 1 else 0)
    else (if y = b + 1 then 1 else 0)

/-- Definitional unfolding of `counterexampleActiveKernelY`. -/
lemma counterexampleActiveKernelY_def :
    counterexampleActiveKernelY = fun b w y ↦
      if w = 0 then (if y = b then (1 : ℝ) else 0)
      else if w = 1 then (if y = 0 then 1 else 0)
      else if w = 2 then (if y = 1 then 1 else 0)
      else (if y = b + 1 then 1 else 0) := by rfl

/-- Pointwise evaluation of `counterexampleActiveKernelY`. -/
@[simp, grind =]
theorem counterexampleActiveKernelY_apply (b : Fin 2) (w : Fin 4) (y : Fin 2) :
    counterexampleActiveKernelY b w y =
      if w = 0 then (if y = b then 1 else 0)
      else if w = 1 then (if y = 0 then 1 else 0)
      else if w = 2 then (if y = 1 then 1 else 0)
      else (if y = b + 1 then 1 else 0) := by rfl

/-- Conditional strategy slice $P(x, y \mid a, b, w) =
P_X(x \mid a, w) P_Y(y \mid b, w)$ for `w : Fin 4`. -/
def counterexampleActiveSlice (w : Fin 4) : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y ↦ counterexampleActiveKernelX a w x * counterexampleActiveKernelY b w y

/-- Definitional unfolding of `counterexampleActiveSlice`. -/
lemma counterexampleActiveSlice_def (w : Fin 4) :
    counterexampleActiveSlice w =
      fun a b x y ↦ counterexampleActiveKernelX a w x * counterexampleActiveKernelY b w y := by rfl

/-- Pointwise evaluation of `counterexampleActiveSlice`. -/
@[simp, grind =]
theorem counterexampleActiveSlice_apply (w : Fin 4) (a b x y : Fin 2) :
    counterexampleActiveSlice w a b x y =
      counterexampleActiveKernelX a w x * counterexampleActiveKernelY b w y := by rfl

/-- `counterexampleActiveSlice 0` coincides with `localVertex 1 1 1 0`. -/
theorem counterexampleActiveSlice_zero :
    counterexampleActiveSlice 0 = localVertex 1 1 1 0 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- `counterexampleActiveSlice 1` coincides with `localVertex 1 0 0 0`. -/
theorem counterexampleActiveSlice_one :
    counterexampleActiveSlice 1 = localVertex 1 0 0 0 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- `counterexampleActiveSlice 2` coincides with `localVertex 1 1 0 1`. -/
theorem counterexampleActiveSlice_two :
    counterexampleActiveSlice 2 = localVertex 1 1 0 1 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- `counterexampleActiveSlice 3` coincides with `localVertex 1 0 1 1`. -/
theorem counterexampleActiveSlice_three :
    counterexampleActiveSlice 3 = localVertex 1 0 1 1 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- `counterexampleActiveCRKernel` is a valid common randomness kernel. -/
theorem isCommonRandomnessKernel_counterexampleActiveCRKernel :
    IsCommonRandomnessKernel counterexampleActiveCRKernel := by
  refine isCommonRandomnessKernel_iff.mpr ⟨fun a b w ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases w <;> simp
  · fin_cases a <;> fin_cases b
    all_goals simp [Fin.sum_univ_four]
    all_goals norm_num

/-- For every `w : Fin 4`, `counterexampleActiveKernelX · w ·` is a valid local action
distribution. -/
theorem isLocalActionDist_counterexampleActiveKernelX (w : Fin 4) :
    IsLocalActionDist (fun a x ↦ counterexampleActiveKernelX a w x) := by
  refine isLocalActionDist_iff.mpr ⟨fun a x ↦ ?_, fun a ↦ ?_⟩
  · fin_cases w <;> fin_cases a <;> fin_cases x <;> simp
  · fin_cases w <;> fin_cases a <;> simp

/-- For every `w : Fin 4`, `counterexampleActiveKernelY · w ·` is a valid local action
distribution. -/
theorem isLocalActionDist_counterexampleActiveKernelY (w : Fin 4) :
    IsLocalActionDist (fun b y ↦ counterexampleActiveKernelY b w y) := by
  refine isLocalActionDist_iff.mpr ⟨fun b y ↦ ?_, fun b ↦ ?_⟩
  · fin_cases w <;> fin_cases b <;> fin_cases y <;> simp
  · fin_cases w <;> fin_cases b <;> simp

/-- For any strictly positive observation prior `pAB`, `jointWAB pAB counterexampleActiveCRKernel`
is active common randomness. -/
theorem isActiveCommonRandomness_counterexampleActiveCRKernel
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    IsActiveCommonRandomness (jointWAB pAB counterexampleActiveCRKernel) := by
  rw [isActiveCommonRandomness_jointWAB_iff hpAB
    isCommonRandomnessKernel_counterexampleActiveCRKernel]
  refine ⟨0, 1, 0, 0, 0, ?_⟩
  simp

/-- Under `uniformBinaryPrior`, `jointWAB uniformBinaryPrior counterexampleActiveCRKernel` is
active common randomness. -/
theorem isActiveCommonRandomness_counterexampleActiveCRKernel_uniform :
    IsActiveCommonRandomness (jointWAB uniformBinaryPrior counterexampleActiveCRKernel) :=
  isActiveCommonRandomness_counterexampleActiveCRKernel isStrictlyPositivePrior_uniformBinaryPrior

/-- Componentwise verification at `(a, b) = (1, 1)` of the active CR realization of
`binaryCounterexampleStrategy`. -/
theorem activeCRStrategy_counterexample_one_one (x y : Fin 2) :
    activeCRStrategy counterexampleActiveCRKernel counterexampleActiveKernelX
      counterexampleActiveKernelY 1 1 x y = binaryCounterexampleStrategy 1 1 x y := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Componentwise verification at `(a, b) = (0, 1)` of the active CR realization of
`binaryCounterexampleStrategy`. -/
theorem activeCRStrategy_counterexample_zero_one (x y : Fin 2) :
    activeCRStrategy counterexampleActiveCRKernel counterexampleActiveKernelX
      counterexampleActiveKernelY 0 1 x y = binaryCounterexampleStrategy 0 1 x y := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Componentwise verification at `(a, b) = (0, 0)` of the active CR realization of
`binaryCounterexampleStrategy`. -/
theorem activeCRStrategy_counterexample_zero_zero (x y : Fin 2) :
    activeCRStrategy counterexampleActiveCRKernel counterexampleActiveKernelX
      counterexampleActiveKernelY 0 0 x y = binaryCounterexampleStrategy 0 0 x y := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_four]

/-- Componentwise verification at `(a, b) = (1, 0)` of the active CR realization of
`binaryCounterexampleStrategy`. -/
theorem activeCRStrategy_counterexample_one_zero (x y : Fin 2) :
    activeCRStrategy counterexampleActiveCRKernel counterexampleActiveKernelX
      counterexampleActiveKernelY 1 0 x y = binaryCounterexampleStrategy 1 0 x y := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_four]

/-- The active common randomness strategy built from `counterexampleActiveCRKernel`,
`counterexampleActiveKernelX`, and `counterexampleActiveKernelY` equals
`binaryCounterexampleStrategy`. -/
theorem activeCRStrategy_counterexample_eq_binaryCounterexampleStrategy :
    activeCRStrategy counterexampleActiveCRKernel counterexampleActiveKernelX
      counterexampleActiveKernelY = binaryCounterexampleStrategy := by
  funext a b x y
  fin_cases a <;> fin_cases b
  · exact activeCRStrategy_counterexample_zero_zero x y
  · exact activeCRStrategy_counterexample_zero_one x y
  · exact activeCRStrategy_counterexample_one_zero x y
  · exact activeCRStrategy_counterexample_one_one x y

/-- Under any strictly positive observation prior `pAB`, `binaryCounterexampleStrategy` is
generated by active common randomness on `Fin 4`. -/
theorem isActiveCRGeneratedWith_binaryCounterexampleStrategy
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    IsActiveCRGeneratedWith (Fin 4) pAB binaryCounterexampleStrategy :=
  (isActiveCRGeneratedWith_iff (Fin 4) pAB binaryCounterexampleStrategy).mpr
    ⟨counterexampleActiveCRKernel, counterexampleActiveKernelX, counterexampleActiveKernelY,
      isCommonRandomnessKernel_counterexampleActiveCRKernel,
      isLocalActionDist_counterexampleActiveKernelX,
      isLocalActionDist_counterexampleActiveKernelY,
      isActiveCommonRandomness_counterexampleActiveCRKernel hpAB,
      activeCRStrategy_counterexample_eq_binaryCounterexampleStrategy.symm⟩

/-- Under any strictly positive observation prior `pAB`, `binaryCounterexampleStrategy` satisfies
`IsActiveCRGenerated pAB`. -/
theorem isActiveCRGenerated_binaryCounterexampleStrategy
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    IsActiveCRGenerated pAB binaryCounterexampleStrategy :=
  isActiveCRGenerated_iff.mpr ⟨4, isActiveCRGeneratedWith_binaryCounterexampleStrategy hpAB⟩

/-- For any strictly positive observation prior `pAB`,
`ActiveCommonRandomnessConjecture (Fin 4) (Fin 2) (Fin 2) (Fin 2) (Fin 2) pAB` is false. -/
theorem not_activeCommonRandomnessConjecture_fin4
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    ¬ ActiveCommonRandomnessConjecture (Fin 4) (Fin 2) (Fin 2) (Fin 2) (Fin 2) pAB := by
  intro hconj
  exact (activeCommonRandomnessConjecture_iff _ _ _ _ _ pAB).mp hconj binaryCounterexampleStrategy
    (isActiveCRGeneratedWith_binaryCounterexampleStrategy hpAB)
    (fun hL ↦ not_isLocalStrategy_binaryCounterexampleStrategy (mem_localStrategies_iff.mp hL))
    (mem_noSignalingStrategies_iff.mpr isNoSignalingStrategy_binaryCounterexampleStrategy)

/-- `ActiveCommonRandomnessConjecture (Fin 4) (Fin 2) (Fin 2) (Fin 2) (Fin 2) uniformBinaryPrior`
is false. -/
theorem not_activeCommonRandomnessConjecture_fin4_uniformBinaryPrior :
    ¬ ActiveCommonRandomnessConjecture (Fin 4) (Fin 2) (Fin 2) (Fin 2) (Fin 2)
      uniformBinaryPrior :=
  not_activeCommonRandomnessConjecture_fin4 isStrictlyPositivePrior_uniformBinaryPrior

/-- For any strictly positive observation prior `pAB`, the alphabet-quantified conjecture
`ActiveCommonRandomnessConjectureAny (Fin 2) (Fin 2) (Fin 2) (Fin 2) pAB` is false. -/
theorem not_activeCommonRandomnessConjectureAny_fin2
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    ¬ ActiveCommonRandomnessConjectureAny (Fin 2) (Fin 2) (Fin 2) (Fin 2) pAB := by
  intro hconj
  exact (activeCommonRandomnessConjectureAny_iff _ _ _ _ pAB).mp hconj binaryCounterexampleStrategy
    (isActiveCRGenerated_binaryCounterexampleStrategy hpAB)
    (fun hL ↦ not_isLocalStrategy_binaryCounterexampleStrategy (mem_localStrategies_iff.mp hL))
    (mem_noSignalingStrategies_iff.mpr isNoSignalingStrategy_binaryCounterexampleStrategy)

/-- Under any strictly positive observation prior `pAB`, there exists a strategy in
$\mathscr{NS} \setminus \mathscr{L}$ that is generated with active common randomness on `Fin 4`
and cannot be generated with any passive common randomness. -/
theorem exists_noSignaling_activeCR_not_local
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    ∃ P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      IsNoSignalingStrategy P ∧ IsActiveCRGeneratedWith (Fin 4) pAB P ∧ ¬ IsLocalStrategy P :=
  ⟨binaryCounterexampleStrategy,
    isNoSignalingStrategy_binaryCounterexampleStrategy,
    isActiveCRGeneratedWith_binaryCounterexampleStrategy hpAB,
    not_isLocalStrategy_binaryCounterexampleStrategy⟩

/-! ### Section 4.1.2: Full Observation Encoding via Active Common Randomness -/

/-- Full-observation encoding kernel on `W = A × B`, setting $P(w \mid a, b) = \mathbf{1}_{w =
(a, b)}$ via `Set.indicator`. -/
def fullObservationCRKernel (a : A) (b : B) (w : A × B) : ℝ :=
  Set.indicator {(a, b)} (fun _ ↦ 1) w

/-- Definitional unfolding of `fullObservationCRKernel`. -/
lemma fullObservationCRKernel_def :
    (fullObservationCRKernel : A → B → A × B → ℝ) =
      fun a b w ↦ Set.indicator {(a, b)} (fun _ ↦ 1) w := by rfl

/-- Pointwise evaluation of `fullObservationCRKernel`. -/
@[simp, grind =]
theorem fullObservationCRKernel_apply (a : A) (b : B) (w : A × B) :
    fullObservationCRKernel a b w = Set.indicator {(a, b)} (fun _ ↦ 1) w := by rfl

/-- Diagonal evaluation `fullObservationCRKernel a b (a, b) = 1`. -/
theorem fullObservationCRKernel_self (a : A) (b : B) :
    fullObservationCRKernel a b (a, b) = 1 := by
  simp

/-- Off-diagonal evaluation `fullObservationCRKernel a b w = 0` when `w ≠ (a, b)`. -/
theorem fullObservationCRKernel_of_ne {a : A} {b : B} {w : A × B} (hw : w ≠ (a, b)) :
    fullObservationCRKernel a b w = 0 := by
  simp [fullObservationCRKernel_apply, hw]

/-- `fullObservationCRKernel` is a valid common randomness kernel on `A × B`. -/
theorem isCommonRandomnessKernel_fullObservationCRKernel [Fintype A] [Fintype B] :
    IsCommonRandomnessKernel (fullObservationCRKernel : A → B → A × B → ℝ) := by
  classical
  refine isCommonRandomnessKernel_iff.mpr ⟨fun a b w ↦ ?_, fun a b ↦ ?_⟩
  · rw [fullObservationCRKernel_apply]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
  · rw [Finset.sum_eq_single (a, b)]
    · exact fullObservationCRKernel_self a b
    · intro w _ hw
      exact fullObservationCRKernel_of_ne hw
    · intro hab
      exact (hab (Finset.mem_univ (a, b))).elim

/-- Encoding the full observation pair `(a, b)` into `W = A × B` allows arbitrary centralized
action kernels `qX : A → B → X → ℝ` and `qY : A → B → Y → ℝ` to be realized as
`activeCRStrategy`. -/
theorem activeCRStrategy_fullObservationCRKernel [Fintype A] [Fintype B]
    (qX : A → B → X → ℝ) (qY : A → B → Y → ℝ) :
    activeCRStrategy (fullObservationCRKernel : A → B → A × B → ℝ)
      (fun a w x ↦ qX a w.2 x) (fun b w y ↦ qY w.1 b y) =
      fun a b x y ↦ qX a b x * qY a b y := by
  classical
  funext a b x y
  rw [activeCRStrategy_apply, Finset.sum_eq_single (a, b)]
  · simp
  · intro w _ hw
    rw [fullObservationCRKernel_of_ne hw, zero_mul, zero_mul]
  · intro hab
    exact (hab (Finset.mem_univ (a, b))).elim

/-- Whenever `A × B` is nontrivial and `pAB` is strictly positive, `fullObservationCRKernel`
yields active common randomness. -/
theorem isActiveCommonRandomness_fullObservationCRKernel [Fintype A] [Fintype B]
    [Nontrivial (A × B)] {pAB : A → B → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    IsActiveCommonRandomness (jointWAB pAB (fullObservationCRKernel : A → B → A × B → ℝ)) := by
  rw [isActiveCommonRandomness_jointWAB_iff hpAB isCommonRandomnessKernel_fullObservationCRKernel]
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne⟩ := exists_pair_ne (A × B)
  refine ⟨a₁, a₂, b₁, b₂, (a₁, b₁), ?_⟩
  rw [fullObservationCRKernel_self, fullObservationCRKernel_of_ne hne]
  exact one_ne_zero

/-- Explicit centralized observation-swapping strategy $P(x, y \mid a, b) = \mathbf{1}_{x = b,\,
y = a}$ realized via `fullObservationCRKernel` on `Fin 2 × Fin 2`. -/
def swapObservationStrategy : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  activeCRStrategy (fullObservationCRKernel : Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ)
    (fun _ w x ↦ if x = w.2 then 1 else 0)
    (fun _ w y ↦ if y = w.1 then 1 else 0)

/-- Definitional unfolding of `swapObservationStrategy`. -/
lemma swapObservationStrategy_def :
    swapObservationStrategy =
      activeCRStrategy (fullObservationCRKernel : Fin 2 → Fin 2 → Fin 2 × Fin 2 → ℝ)
        (fun _ w x ↦ if x = w.2 then 1 else 0)
        (fun _ w y ↦ if y = w.1 then 1 else 0) := by rfl

/-- Pointwise evaluation of `swapObservationStrategy`. -/
@[simp, grind =]
theorem swapObservationStrategy_apply (a b x y : Fin 2) :
    swapObservationStrategy a b x y =
      (if x = b then 1 else 0) * (if y = a then 1 else 0) := by
  rw [swapObservationStrategy_def]
  exact congrFun (congrFun (congrFun (congrFun (activeCRStrategy_fullObservationCRKernel
    (fun _ b' x' ↦ if x' = b' then (1 : ℝ) else 0)
    (fun a' _ y' ↦ if y' = a' then (1 : ℝ) else 0)) a) b) x) y

/-- `swapObservationStrategy` is a valid bipartite strategy. -/
theorem isBipartiteStrategy_swapObservationStrategy :
    IsBipartiteStrategy swapObservationStrategy :=
  isBipartiteStrategy_activeCRStrategy isCommonRandomnessKernel_fullObservationCRKernel
    (fun _ ↦ isLocalActionDist_iff.mpr ⟨fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by simp⟩)
    (fun _ ↦ isLocalActionDist_iff.mpr ⟨fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by simp⟩)

/-- Unlike `binaryCounterexampleStrategy`, `swapObservationStrategy` violates the no-signaling
conditions because agent 1's action $X = B$ signals agent 2's observation. -/
theorem not_isNoSignalingStrategy_swapObservationStrategy :
    ¬ IsNoSignalingStrategy swapObservationStrategy := by
  intro hNS
  have heq := hNS.marginalX_eq 0 0 1 0
  simp [marginalX_apply] at heq

/-- Consequently, `swapObservationStrategy` violates `IsPosteriorInvariant` under any strictly
positive observation prior `pAB`. -/
theorem not_isPosteriorInvariant_swapObservationStrategy
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    ¬ IsPosteriorInvariant pAB swapObservationStrategy := by
  rw [← isNoSignalingStrategy_iff_isPosteriorInvariant hpAB
    isBipartiteStrategy_swapObservationStrategy]
  exact not_isNoSignalingStrategy_swapObservationStrategy

end Papers.arxiv_2402_16862
