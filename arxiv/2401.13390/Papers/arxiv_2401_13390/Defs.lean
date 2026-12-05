module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kiefer, Richard Mayr, Mahsa
   Shirmohammadi, Patrick Totzke, "Memoryless Strategies in Stochastic Reachability Games",
   arXiv:2401.13390 (v1), https://arxiv.org/abs/2401.13390v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Concurrent Stochastic Games, Histories, Strategies, and Expectations

Core definitions and basic API for Section 2 (Preliminaries) of *Memoryless Strategies in
Stochastic Reachability Games* (`arXiv:2401.13390v1`):

- **Expectation pairing** `expect`: real expectation $\langle \alpha, v \rangle =
  \sum_{s \in S} \alpha(s) v(s)$ against a probability mass function `PMF`, with summability,
  linearity, monotonicity, and `PMF.bind` identities.
- **Concurrent games** `ConcurrentGame`: countable state spaces $S$ with nonempty countable action
  sets $A(s)$ for Max and $B(s)$ for Min and transition kernels $p(s, a, b) \in \mathcal{D}(S)$,
  together with mixed transitions `mixedTrans`, sink predicates `IsSink`, and player duality
  `ConcurrentGame.dual`.
- **Steps, histories, and strategies**: step triples `Step`, finite histories `History`, general
  history-dependent strategies `StrategyMax`/`StrategyMin`, suffix shifts `shiftMax`/`shiftMin`,
  memoryless strategies `memorylessMax`/`memorylessMin` (`IsMemorylessMax`/`IsMemorylessMin`), and
  Markov (step-counter) strategies `markovMax`/`markovMin` (`IsMarkovMax`/`IsMarkovMin`).

## Main declarations

- `Papers.arxiv_2401_13390.expect`
- `Papers.arxiv_2401_13390.ConcurrentGame`
- `Papers.arxiv_2401_13390.ConcurrentGame.mixedTrans`
- `Papers.arxiv_2401_13390.ConcurrentGame.IsSink`
- `Papers.arxiv_2401_13390.ConcurrentGame.dual`
- `Papers.arxiv_2401_13390.Step`, `Papers.arxiv_2401_13390.History`
- `Papers.arxiv_2401_13390.StrategyMax`, `Papers.arxiv_2401_13390.StrategyMin`
- `Papers.arxiv_2401_13390.IsMemorylessMax`, `Papers.arxiv_2401_13390.IsMemorylessMin`
- `Papers.arxiv_2401_13390.IsMarkovMax`, `Papers.arxiv_2401_13390.IsMarkovMin`

## Source correspondence

Corresponds to Section 2 (*Preliminaries: Stochastic Games, Strategies and Probability Measures*) of
`esparza.tex` (`arXiv:2401.13390v1`, lines 260--323).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal

section Expectation

variable {α β : Type*}

/-- Real-valued expectation $\langle \mu, f \rangle = \sum_{x \in \alpha} \mu(x) f(x)$ of a
real function $f$ with respect to a probability mass function $\mu : \mathrm{PMF}\,\alpha$. -/
noncomputable def expect (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' x : α, (μ x).toReal * f x

lemma expect_def (μ : PMF α) (f : α → ℝ) :
    expect μ f = ∑' x : α, (μ x).toReal * f x :=
  rfl

lemma summable_toReal_pmf (μ : PMF α) : Summable fun x : α ↦ (μ x).toReal := by
  change Summable fun x : α ↦ ((μ x).toNNReal : ℝ)
  rw [NNReal.summable_coe, ← ENNReal.tsum_coe_ne_top_iff_summable]
  simpa only [ENNReal.coe_toNNReal (μ.apply_ne_top _)] using μ.tsum_coe_ne_top

@[simp]
lemma tsum_toReal_pmf (μ : PMF α) : ∑' x : α, (μ x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

lemma toReal_pmf_le_one (μ : PMF α) (x : α) : (μ x).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)

lemma summable_expect_of_bdd (μ : PMF α) {f : α → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    Summable fun x : α ↦ (μ x).toReal * f x := by
  refine ((summable_toReal_pmf μ).mul_right (max C 0)).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left ((hf x).trans (le_max_left C 0)) ENNReal.toReal_nonneg

lemma summable_expect_unit (μ : PMF α) {f : α → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    Summable fun x : α ↦ (μ x).toReal * f x :=
  summable_expect_of_bdd μ (C := 1) fun x ↦ abs_le.mpr ⟨by linarith [hf₀ x], hf₁ x⟩

@[simp]
lemma expect_pure (x : α) (f : α → ℝ) : expect (PMF.pure x) f = f x := by
  classical
  rw [expect_def, tsum_eq_single x]
  · simp
  · intro y hy
    simp [PMF.pure_apply_of_ne x y hy]

@[simp]
lemma expect_const (μ : PMF α) (c : ℝ) : expect μ (fun _ ↦ c) = c := by
  simp [expect_def, tsum_mul_right, tsum_toReal_pmf]

lemma expect_nonneg (μ : PMF α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expect μ f :=
  tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)

lemma expect_le_const (μ : PMF α) {f : α → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    expect μ f ≤ C := by
  calc
    expect μ f ≤ expect μ (fun _ ↦ C) :=
      (summable_expect_of_bdd μ hf).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf x)) ENNReal.toReal_nonneg)
        ((summable_toReal_pmf μ).mul_right C)
    _ = C := expect_const μ C

lemma expect_le_of_le (μ : PMF α) {f g : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) (hle : ∀ x, f x ≤ g x) :
    expect μ f ≤ expect μ g :=
  (summable_expect_of_bdd μ hf).tsum_le_tsum
    (fun x ↦ mul_le_mul_of_nonneg_left (hle x) ENNReal.toReal_nonneg)
    (summable_expect_of_bdd μ hg)

lemma abs_expect_le (μ : PMF α) {f : α → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |expect μ f| ≤ C := by
  rw [abs_le]
  refine ⟨?_, expect_le_const μ hf⟩
  have hneg : -expect μ f = expect μ (fun x ↦ -f x) := by
    simp [expect_def, mul_neg, tsum_neg]
  linarith [expect_le_const μ (f := fun x ↦ -f x) (C := C) fun x ↦ by simpa using hf x]

lemma expect_add (μ : PMF α) {f g : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) :
    expect μ (fun x ↦ f x + g x) = expect μ f + expect μ g := by
  simp only [expect_def, mul_add]
  exact (summable_expect_of_bdd μ hf).tsum_add (summable_expect_of_bdd μ hg)

lemma expect_sub (μ : PMF α) {f g : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) :
    expect μ (fun x ↦ f x - g x) = expect μ f - expect μ g := by
  simp only [expect_def, mul_sub]
  exact (summable_expect_of_bdd μ hf).tsum_sub (summable_expect_of_bdd μ hg)

lemma expect_smul (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    expect μ (fun x ↦ c * f x) = c * expect μ f := by
  simp only [expect_def, mul_left_comm (μ _).toReal c (f _)]
  exact tsum_mul_left

private lemma summable_prod_pmf_mul_bound (μ : PMF α) (κ : α → PMF β) {C : ℝ} (hC : 0 ≤ C) :
    Summable fun p : α × β ↦ (μ p.1).toReal * (κ p.1 p.2).toReal * C := by
  have hrow : ∀ x : α, Summable (fun y : β ↦ (μ x).toReal * (κ x y).toReal * C) := by
    intro x
    simp_rw [mul_assoc]
    exact ((summable_toReal_pmf (κ x)).mul_right C).mul_left _
  have hsum_rows : Summable (fun x : α ↦ ∑' y : β, (μ x).toReal * (κ x y).toReal * C) := by
    have hcalc : (fun x : α ↦ ∑' y : β, (μ x).toReal * (κ x y).toReal * C) =
        fun x ↦ (μ x).toReal * C := by
      ext x
      simp_rw [mul_assoc, tsum_mul_left, tsum_mul_right, tsum_toReal_pmf, one_mul]
    rw [hcalc]
    exact (summable_toReal_pmf μ).mul_right C
  exact summable_prod_of_nonneg (fun p ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) hC) |>.mpr ⟨hrow, hsum_rows⟩

lemma expect_bind (μ : PMF α) (κ : α → PMF β) {f : β → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) :
    expect (μ.bind κ) f = expect μ (fun x ↦ expect (κ x) f) := by
  obtain ⟨x₀, _⟩ := μ.support_nonempty
  obtain ⟨y₀, _⟩ := (κ x₀).support_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf y₀)
  have hsplit : ∀ y : β, ((μ.bind κ) y).toReal * f y =
      ∑' x : α, ((μ x).toReal * (κ x y).toReal) * f y := by
    intro y
    rw [PMF.bind_apply,
      ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (μ.apply_ne_top x) ((κ x).apply_ne_top y)),
      ← tsum_mul_right]
    congr 1 with x
    rw [ENNReal.toReal_mul]
  simp_rw [expect_def, hsplit]
  have hprod_sum : Summable fun p : α × β ↦ (μ p.1).toReal * (κ p.1 p.2).toReal * f p.2 := by
    refine Summable.of_norm_bounded (summable_prod_pmf_mul_bound μ κ hC) fun ⟨x, y⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    gcongr
    exact hf y
  have hprod_swap : Summable fun q : β × α ↦ (μ q.2).toReal * (κ q.2 q.1).toReal * f q.1 :=
    (Equiv.prodComm β α).summable_iff.mpr hprod_sum
  have hcomm : ∑' x : α, ∑' y : β, (μ x).toReal * (κ x y).toReal * f y =
      ∑' y : β, ∑' x : α, (μ x).toReal * (κ x y).toReal * f y := by
    rw [← hprod_sum.tsum_prod' fun x ↦ hprod_sum.comp_injective (Prod.mk_right_injective x),
      ← hprod_swap.tsum_prod' fun y ↦ hprod_swap.comp_injective (Prod.mk_right_injective y)]
    exact ((Equiv.prodComm β α).tsum_eq fun p : α × β ↦
      (μ p.1).toReal * (κ p.1 p.2).toReal * f p.2).symm
  rw [← hcomm]
  congr 1 with x
  simp_rw [mul_assoc, tsum_mul_left]

lemma expect_map (μ : PMF α) (g : α → β) {f : β → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) :
    expect (μ.map g) f = expect μ (fun x ↦ f (g x)) := by
  rw [← PMF.bind_pure_comp, expect_bind μ _ hf]
  congr 1 with x
  exact expect_pure (g x) f

lemma expect_congr_support {μ : PMF α} {f g : α → ℝ}
    (h : ∀ x ∈ μ.support, f x = g x) : expect μ f = expect μ g := by
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · have h0 : μ x = 0 := (μ.apply_eq_zero_iff x).mpr hx
    simp [h0]

end Expectation

section GameStructure

universe u v w

/-- A two-player perfect-information concurrent stochastic game over a countable state space `S`
with nonempty countable action sets `ActMax s` and `ActMin s` at each state `s`, and transition
distributions `trans s a b : PMF S`. -/
structure ConcurrentGame (S : Type u) where
  /-- Max's available actions at state `s`. -/
  ActMax : S → Type v
  /-- Min's available actions at state `s`. -/
  ActMin : S → Type w
  /-- Nonemptiness of Max's action set at each state. -/
  actMax_nonempty : ∀ s, Nonempty (ActMax s)
  /-- Nonemptiness of Min's action set at each state. -/
  actMin_nonempty : ∀ s, Nonempty (ActMin s)
  /-- Countability of Max's action set at each state. -/
  actMax_countable : ∀ s, Countable (ActMax s)
  /-- Countability of Min's action set at each state. -/
  actMin_countable : ∀ s, Countable (ActMin s)
  /-- One-step transition distribution $p(s, a, b) \in \mathcal{D}(S)$. -/
  trans : (s : S) → ActMax s → ActMin s → PMF S

scoped instance instNonemptyActMax {S : Type u} (G : ConcurrentGame.{u, v, w} S) (s : S) :
    Nonempty (G.ActMax s) :=
  G.actMax_nonempty s

scoped instance instNonemptyActMin {S : Type u} (G : ConcurrentGame.{u, v, w} S) (s : S) :
    Nonempty (G.ActMin s) :=
  G.actMin_nonempty s

scoped instance instCountableActMax {S : Type u} (G : ConcurrentGame.{u, v, w} S) (s : S) :
    Countable (G.ActMax s) :=
  G.actMax_countable s

scoped instance instCountableActMin {S : Type u} (G : ConcurrentGame.{u, v, w} S) (s : S) :
    Countable (G.ActMin s) :=
  G.actMin_countable s

namespace ConcurrentGame

variable {S : Type u} (G : ConcurrentGame.{u, v, w} S)

/-- Mixed-action transition distribution
$p(s, \alpha, \beta) = \sum_{a \in A(s)} \sum_{b \in B(s)} \alpha(a)\beta(b) p(s, a, b)$. -/
noncomputable def mixedTrans (s : S) (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s)) : PMF S :=
  α.bind fun a ↦ β.bind fun b ↦ G.trans s a b

lemma mixedTrans_def (s : S) (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s)) :
    G.mixedTrans s α β = α.bind fun a ↦ β.bind fun b ↦ G.trans s a b :=
  rfl

lemma mixedTrans_pure_pure (s : S) (a : G.ActMax s) (b : G.ActMin s) :
    G.mixedTrans s (PMF.pure a) (PMF.pure b) = G.trans s a b := by
  simp [mixedTrans]

@[simp]
lemma mixedTrans_pure_left (s : S) (a : G.ActMax s) (β : PMF (G.ActMin s)) :
    G.mixedTrans s (PMF.pure a) β = β.bind (G.trans s a) := by
  simp [mixedTrans]

lemma mixedTrans_pure_right (s : S) (α : PMF (G.ActMax s)) (b : G.ActMin s) :
    G.mixedTrans s α (PMF.pure b) = α.bind fun a ↦ G.trans s a b := by
  simp [mixedTrans]

lemma expect_mixedTrans_eq (s : S) (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s))
    {f : S → ℝ} {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    expect (G.mixedTrans s α β) f =
      expect α (fun a ↦ expect β (fun b ↦ expect (G.trans s a b) f)) := by
  rw [mixedTrans, expect_bind _ _ hf]
  congr 1 with a
  exact expect_bind _ _ hf

lemma expect_mixedTrans_eq_swap (s : S) (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s))
    {f : S → ℝ} {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    expect (G.mixedTrans s α β) f =
      expect β (fun b ↦ expect α (fun a ↦ expect (G.trans s a b) f)) := by
  rw [expect_mixedTrans_eq G s α β hf]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf s)
  have hprod : Summable fun p : G.ActMax s × G.ActMin s ↦
      (α p.1).toReal * (β p.2).toReal * expect (G.trans s p.1 p.2) f := by
    refine Summable.of_norm_bounded (summable_prod_pmf_mul_bound α (fun _ ↦ β) hC) fun ⟨a, b⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_expect_le _ hf)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hprod_swap : Summable fun q : G.ActMin s × G.ActMax s ↦
      (α q.2).toReal * (β q.1).toReal * expect (G.trans s q.2 q.1) f :=
    (Equiv.prodComm (G.ActMin s) (G.ActMax s)).summable_iff.mpr hprod
  have hcomm : ∑' a : G.ActMax s, ∑' b : G.ActMin s,
      (α a).toReal * (β b).toReal * expect (G.trans s a b) f =
      ∑' b : G.ActMin s, ∑' a : G.ActMax s,
        (α a).toReal * (β b).toReal * expect (G.trans s a b) f := by
    rw [← hprod.tsum_prod' fun a ↦ hprod.comp_injective (Prod.mk_right_injective a),
      ← hprod_swap.tsum_prod' fun b ↦ hprod_swap.comp_injective (Prod.mk_right_injective b)]
    exact ((Equiv.prodComm (G.ActMin s) (G.ActMax s)).tsum_eq fun p : G.ActMax s × G.ActMin s ↦
      (α p.1).toReal * (β p.2).toReal * expect (G.trans s p.1 p.2) f).symm
  rw [expect_def α, expect_def β]
  simp_rw [expect_def β, expect_def α, ← tsum_mul_left, ← mul_assoc]
  rw [hcomm]
  refine tsum_congr fun b ↦ tsum_congr fun a ↦ by ring

/-- A state $s \in S$ is a *sink* if $p(s, a, b) = \delta_s$ for all actions $a, b$. -/
def IsSink (s : S) : Prop :=
  ∀ a : G.ActMax s, ∀ b : G.ActMin s, G.trans s a b = PMF.pure s

lemma isSink_def (s : S) :
    G.IsSink s = (∀ a : G.ActMax s, ∀ b : G.ActMin s, G.trans s a b = PMF.pure s) :=
  rfl

@[simp]
lemma isSink_iff (s : S) :
    G.IsSink s ↔ ∀ a : G.ActMax s, ∀ b : G.ActMin s, G.trans s a b = PMF.pure s :=
  Iff.rfl

lemma IsSink.mixedTrans {s : S} (hs : G.IsSink s) (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s)) :
    G.mixedTrans s α β = PMF.pure s := by
  simp only [ConcurrentGame.mixedTrans]
  have h : (fun a ↦ β.bind fun b ↦ G.trans s a b) = fun _ ↦ PMF.pure s := by
    funext a
    simp_rw [hs a, PMF.bind_const]
  rw [h, PMF.bind_const]

lemma IsSink.expect_mixedTrans {s : S} (hs : G.IsSink s) (α : PMF (G.ActMax s))
    (β : PMF (G.ActMin s)) (f : S → ℝ) :
    expect (G.mixedTrans s α β) f = f s := by
  rw [hs.mixedTrans, expect_pure]

/-- Swap the roles of Max and Min in a concurrent game. -/
def dual : ConcurrentGame.{u, w, v} S where
  ActMax := G.ActMin
  ActMin := G.ActMax
  actMax_nonempty := G.actMin_nonempty
  actMin_nonempty := G.actMax_nonempty
  actMax_countable := G.actMin_countable
  actMin_countable := G.actMax_countable
  trans s b a := G.trans s a b

lemma dual_isSink_iff (s : S) : G.dual.IsSink s ↔ G.IsSink s :=
  ⟨fun h a b ↦ h b a, fun h b a ↦ h a b⟩

end ConcurrentGame

end GameStructure

section HistoriesAndStrategies

universe u v w

variable {S : Type u}

/-- A single round triple $(s, a, b) \in Z = \{(s, a, b) \mid s \in S, a \in A(s), b \in B(s)\}$. -/
@[ext]
structure Step (G : ConcurrentGame.{u, v, w} S) where
  /-- Current state $s \in S$. -/
  state : S
  /-- Max's action $a \in A(s)$. -/
  actMax : G.ActMax state
  /-- Min's action $b \in B(s)$. -/
  actMin : G.ActMin state

scoped instance instCountableStep [Countable S] (G : ConcurrentGame.{u, v, w} S) :
    Countable (Step G) := by
  let f : Step G → Σ s : S, G.ActMax s × G.ActMin s := fun z ↦ ⟨z.state, z.actMax, z.actMin⟩
  refine Function.Injective.countable (f := f) fun z₁ z₂ h ↦ ?_
  cases z₁
  cases z₂
  injection h with hs hp
  subst hs
  cases hp
  rfl

/-- A finite play history $h \in H_n = Z^n \times S$, storing the prefix of step triples and the
final state $s_h$. -/
@[ext]
structure History {S : Type u} (G : ConcurrentGame.{u, v, w} S) where
  /-- Sequence of completed steps $(s_0, a_0, b_0) \cdots (s_{n-1}, a_{n-1}, b_{n-1})$. -/
  prefixSteps : List (Step G)
  /-- Final (current) state $s_h$. -/
  lastState : S

namespace History

variable {G : ConcurrentGame.{u, v, w} S}

/-- The length-$0$ history consisting of initial state $s \in H_0$. -/
def single (s : S) : History G :=
  ⟨[], s⟩

lemma single_def (s : S) : single (G := G) s = ⟨[], s⟩ :=
  rfl

@[simp]
lemma single_prefixSteps (s : S) : (single (G := G) s).prefixSteps = [] :=
  rfl

@[simp]
lemma single_lastState (s : S) : (single (G := G) s).lastState = s :=
  rfl

/-- Prepending a step $z \in Z$ to the front of a history $h \in H$. -/
def consStep (z : Step G) (h : History G) : History G :=
  ⟨z :: h.prefixSteps, h.lastState⟩

lemma consStep_def (z : Step G) (h : History G) :
    consStep z h = ⟨z :: h.prefixSteps, h.lastState⟩ :=
  rfl

@[simp]
lemma consStep_prefixSteps (z : Step G) (h : History G) :
    (consStep z h).prefixSteps = z :: h.prefixSteps :=
  rfl

@[simp]
lemma consStep_lastState (z : Step G) (h : History G) :
    (consStep z h).lastState = h.lastState :=
  rfl

/-- Appending a step `(h.lastState, a, b)` and next state `s'` to the end of a history `h`. -/
def snocStep (h : History G) (a : G.ActMax h.lastState) (b : G.ActMin h.lastState)
    (s' : S) : History G :=
  ⟨h.prefixSteps ++ [⟨h.lastState, a, b⟩], s'⟩

@[simp]
lemma snocStep_lastState (h : History G) (a : G.ActMax h.lastState) (b : G.ActMin h.lastState)
    (s' : S) : (snocStep h a b s').lastState = s' :=
  rfl

@[simp]
lemma snocStep_length (h : History G) (a : G.ActMax h.lastState) (b : G.ActMin h.lastState)
    (s' : S) : (snocStep h a b s').prefixSteps.length = h.prefixSteps.length + 1 := by
  simp [snocStep]

end History

scoped instance instCountableHistory [Countable S] (G : ConcurrentGame.{u, v, w} S) :
    Countable (History G) :=
  Function.Injective.countable (f := fun h : History G ↦ (h.prefixSteps, h.lastState))
    fun h₁ h₂ hh ↦ by
      cases h₁
      cases h₂
      cases hh
      rfl

/-- A general strategy for Max assigning a mixed action $\sigma(h) \in \mathcal{D}(A(s_h))$ to
each history $h \in H$. -/
def StrategyMax (G : ConcurrentGame.{u, v, w} S) : Type (max u v w) :=
  (h : History G) → PMF (G.ActMax h.lastState)

/-- A general strategy for Min assigning a mixed action $\pi(h) \in \mathcal{D}(B(s_h))$ to
each history $h \in H$. -/
def StrategyMin (G : ConcurrentGame.{u, v, w} S) : Type (max u v w) :=
  (h : History G) → PMF (G.ActMin h.lastState)

variable {G : ConcurrentGame.{u, v, w} S}

/-- Shift a Max strategy after observing first step $(s_0, a_0, b_0)$. -/
def shiftMax (σ : StrategyMax G) (z : Step G) : StrategyMax G :=
  fun h ↦ σ (History.consStep z h)

/-- Shift a Min strategy after observing first step $(s_0, a_0, b_0)$. -/
def shiftMin (π : StrategyMin G) (z : Step G) : StrategyMin G :=
  fun h ↦ π (History.consStep z h)

@[simp]
lemma shiftMax_apply (σ : StrategyMax G) (z : Step G) (h : History G) :
    shiftMax σ z h = σ (History.consStep z h) :=
  rfl

@[simp]
lemma shiftMin_apply (π : StrategyMin G) (z : Step G) (h : History G) :
    shiftMin π z h = π (History.consStep z h) :=
  rfl

/-- Prepending one initial choice $\alpha \in \mathcal{D}(A(s_0))$ and continuation family
$\sigma_{z}$ indexed by the first step $z$. -/
noncomputable def prepMax [DecidableEq S] (s₀ : S) (α : PMF (G.ActMax s₀))
    (cont : Step G → StrategyMax G) : StrategyMax G
  | ⟨[], s⟩ => if h : s = s₀ then h ▸ α else PMF.pure (G.actMax_nonempty s).some
  | ⟨z :: zs, s⟩ => cont z ⟨zs, s⟩

/-- Prepending one initial choice $\beta \in \mathcal{D}(B(s_0))$ and continuation family
$\pi_{z}$ indexed by the first step $z$. -/
noncomputable def prepMin [DecidableEq S] (s₀ : S) (β : PMF (G.ActMin s₀))
    (cont : Step G → StrategyMin G) : StrategyMin G
  | ⟨[], s⟩ => if h : s = s₀ then h ▸ β else PMF.pure (G.actMin_nonempty s).some
  | ⟨z :: zs, s⟩ => cont z ⟨zs, s⟩

@[simp]
lemma prepMax_single [DecidableEq S] (s₀ : S) (α : PMF (G.ActMax s₀))
    (cont : Step G → StrategyMax G) :
    prepMax s₀ α cont (History.single s₀) = α := by
  simp [prepMax, History.single]

@[simp]
lemma shiftMax_prepMax [DecidableEq S] (s₀ : S) (α : PMF (G.ActMax s₀))
    (cont : Step G → StrategyMax G) (z : Step G) :
    shiftMax (prepMax s₀ α cont) z = cont z := by
  funext ⟨zs, s⟩
  rfl

@[simp]
lemma prepMin_single [DecidableEq S] (s₀ : S) (β : PMF (G.ActMin s₀))
    (cont : Step G → StrategyMin G) :
    prepMin s₀ β cont (History.single s₀) = β := by
  simp [prepMin, History.single]

@[simp]
lemma shiftMin_prepMin [DecidableEq S] (s₀ : S) (β : PMF (G.ActMin s₀))
    (cont : Step G → StrategyMin G) (z : Step G) :
    shiftMin (prepMin s₀ β cont) z = cont z := by
  funext ⟨zs, s⟩
  rfl

/-- Convert a Max strategy in `G` to a Min strategy in `G.dual`. -/
def StrategyMax.toDual (σ : StrategyMax G) : StrategyMin G.dual :=
  fun h ↦ σ ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩

/-- Convert a Min strategy in `G` to a Max strategy in `G.dual`. -/
def StrategyMin.toDual (π : StrategyMin G) : StrategyMax G.dual :=
  fun h ↦ π ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩

/-- Convert a Max strategy in `G.dual` back to a Min strategy in `G`. -/
def StrategyMax.ofDual (σ : StrategyMax G.dual) : StrategyMin G :=
  fun h ↦ σ ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩

/-- Convert a Min strategy in `G.dual` back to a Max strategy in `G`. -/
def StrategyMin.ofDual (π : StrategyMin G.dual) : StrategyMax G :=
  fun h ↦ π ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩

@[simp]
lemma StrategyMax.toDual_apply (σ : StrategyMax G) (h : History G.dual) :
    σ.toDual h = σ ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩ :=
  rfl

@[simp]
lemma StrategyMin.toDual_apply (π : StrategyMin G) (h : History G.dual) :
    π.toDual h = π ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩ :=
  rfl

@[simp]
lemma StrategyMax.ofDual_apply (σ : StrategyMax G.dual) (h : History G) :
    σ.ofDual h = σ ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩ :=
  rfl

@[simp]
lemma StrategyMin.ofDual_apply (π : StrategyMin G.dual) (h : History G) :
    π.ofDual h = π ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMin, z.actMax⟩, h.lastState⟩ :=
  rfl

private lemma map_swapStep_twice (zs : List (Step G)) :
    (zs.map fun z ↦ (⟨z.state, z.actMin, z.actMax⟩ : Step G.dual)).map
      (fun z ↦ (⟨z.state, z.actMin, z.actMax⟩ : Step G)) = zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [ih]

@[simp]
lemma StrategyMax.ofDual_toDual (σ : StrategyMax G) : σ.toDual.ofDual = σ := by
  funext ⟨zs, s⟩
  dsimp only [StrategyMax.toDual, StrategyMin.ofDual]
  rw [map_swapStep_twice]

@[simp]
lemma StrategyMin.ofDual_toDual (π : StrategyMin G) : π.toDual.ofDual = π := by
  funext ⟨zs, s⟩
  dsimp only [StrategyMin.toDual, StrategyMax.ofDual]
  rw [map_swapStep_twice]

/-- Construct a memoryless Max strategy from a state-indexed family of mixed actions. -/
def memorylessMax (α : (s : S) → PMF (G.ActMax s)) : StrategyMax G :=
  fun h ↦ α h.lastState

/-- Construct a memoryless Min strategy from a state-indexed family of mixed actions. -/
def memorylessMin (β : (s : S) → PMF (G.ActMin s)) : StrategyMin G :=
  fun h ↦ β h.lastState

@[simp]
lemma memorylessMax_apply (α : (s : S) → PMF (G.ActMax s)) (h : History G) :
    memorylessMax α h = α h.lastState :=
  rfl

@[simp]
lemma memorylessMin_apply (β : (s : S) → PMF (G.ActMin s)) (h : History G) :
    memorylessMin β h = β h.lastState :=
  rfl

@[simp]
lemma shiftMax_memorylessMax (α : (s : S) → PMF (G.ActMax s)) (z : Step G) :
    shiftMax (memorylessMax α) z = memorylessMax α :=
  rfl

@[simp]
lemma shiftMin_memorylessMin (β : (s : S) → PMF (G.ActMin s)) (z : Step G) :
    shiftMin (memorylessMin β) z = memorylessMin β :=
  rfl

/-- A Max strategy $\sigma$ is *memoryless* (positional) if $\sigma(h)$ depends only on $s_h$. -/
def IsMemorylessMax (σ : StrategyMax G) : Prop :=
  ∃ α : (s : S) → PMF (G.ActMax s), σ = memorylessMax α

/-- A Min strategy $\pi$ is *memoryless* (positional) if $\pi(h)$ depends only on $s_h$. -/
def IsMemorylessMin (π : StrategyMin G) : Prop :=
  ∃ β : (s : S) → PMF (G.ActMin s), π = memorylessMin β

lemma isMemorylessMax_memorylessMax (α : (s : S) → PMF (G.ActMax s)) :
    IsMemorylessMax (memorylessMax α) :=
  ⟨α, rfl⟩

lemma isMemorylessMin_memorylessMin (β : (s : S) → PMF (G.ActMin s)) :
    IsMemorylessMin (memorylessMin β) :=
  ⟨β, rfl⟩

lemma isMemorylessMax_iff_eq_of_lastState (σ : StrategyMax G) :
    IsMemorylessMax σ ↔ ∀ h : History G, σ h = σ (History.single h.lastState) := by
  constructor
  · rintro ⟨α, rfl⟩ h
    rfl
  · intro h
    refine ⟨fun s ↦ σ (History.single s), ?_⟩
    funext hist
    exact h hist

/-- Construct a Markov (step-counter) Max strategy from a clock-and-state indexed family. -/
def markovMax (α : ℕ → (s : S) → PMF (G.ActMax s)) : StrategyMax G :=
  fun h ↦ α h.prefixSteps.length h.lastState

/-- Construct a Markov (step-counter) Min strategy from a clock-and-state indexed family. -/
def markovMin (β : ℕ → (s : S) → PMF (G.ActMin s)) : StrategyMin G :=
  fun h ↦ β h.prefixSteps.length h.lastState

@[simp]
lemma markovMax_apply (α : ℕ → (s : S) → PMF (G.ActMax s)) (h : History G) :
    markovMax α h = α h.prefixSteps.length h.lastState :=
  rfl

@[simp]
lemma markovMin_apply (β : ℕ → (s : S) → PMF (G.ActMin s)) (h : History G) :
    markovMin β h = β h.prefixSteps.length h.lastState :=
  rfl

@[simp]
lemma shiftMax_markovMax (α : ℕ → (s : S) → PMF (G.ActMax s)) (z : Step G) :
    shiftMax (markovMax α) z = markovMax (fun n ↦ α (n + 1)) := by
  funext h
  simp [shiftMax, markovMax]

@[simp]
lemma shiftMin_markovMin (β : ℕ → (s : S) → PMF (G.ActMin s)) (z : Step G) :
    shiftMin (markovMin β) z = markovMin (fun n ↦ β (n + 1)) := by
  funext h
  simp [shiftMin, markovMin]

/-- A Max strategy $\sigma$ is a *Markov* (step-counter) strategy if $\sigma(h)$ depends only on
the stage $|h|$ and the current state $s_h$. -/
def IsMarkovMax (σ : StrategyMax G) : Prop :=
  ∃ α : ℕ → (s : S) → PMF (G.ActMax s), σ = markovMax α

/-- A Min strategy $\pi$ is a *Markov* (step-counter) strategy if $\pi(h)$ depends only on the
stage $|h|$ and the current state $s_h$. -/
def IsMarkovMin (π : StrategyMin G) : Prop :=
  ∃ β : ℕ → (s : S) → PMF (G.ActMin s), π = markovMin β

lemma IsMemorylessMax.isMarkovMax {σ : StrategyMax G} (hσ : IsMemorylessMax σ) : IsMarkovMax σ := by
  rcases hσ with ⟨α, rfl⟩
  exact ⟨fun _ ↦ α, rfl⟩

lemma IsMemorylessMin.isMarkovMin {π : StrategyMin G} (hπ : IsMemorylessMin π) : IsMarkovMin π := by
  rcases hπ with ⟨β, rfl⟩
  exact ⟨fun _ ↦ β, rfl⟩

end HistoriesAndStrategies

end Papers.arxiv_2401_13390
