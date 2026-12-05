module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.ProximalSubproblem

import Mathlib.Topology.UniformSpace.Compact

/-!
# Nonmonotone Proximal Gradient Method with Max Line Search

Formalizes Section 4 of `NMG.tex` (`arXiv:2411.19256`, lines
1682–1853) under standard Lean axioms: Algorithm 4.1 (`\label{Alg:maxNonMonotoneProxGrad}`),
well-definedness, Assumption 4.2 (`\label{Ass:Cont}`), Proposition 4.3 (`\label{Pro:maxprevious}`),
Lemma 4.4 (`\label{Lem:maxboundedgamma}`), repaired Proposition 4.5 (`\label{Prop:Cons}`), and
Lemma 4.7 (`\label{LemNon:maxDistanceSubgrad}`).

## Main declarations

- **Algorithm 4.1 & Assumption 4.2**: `MaxNPGSeq`, `MaxNPGSeq.γ`, `MaxNPGSeq.γ_def`,
  `MaxNPGSeq.γ_apply`, `MaxNPGSeq.γMin_le_γ`, `MaxNPGSeq.γ_pos`, `MaxNPGSeq.x_mem_effDom_g`,
  `MaxNPGSeq.x_min`, `MaxNPGSeq.q_le_q_maxIdx`, `MaxNPGSeq.haccept_γ`, `exists_maxNPGSeq`,
  `ContinuousOnEffDom`, `continuousOnEffDom_def`, `continuousOnEffDom_iff`.
- **Proposition 4.3, window lemma & Lemma 4.4**: `MaxNPGSeq.q_maxIdx_antitone`,
  `MaxNPGSeq.mem_sublevelSet`, `MaxNPGSeq.maxIdx_mem_sublevelSet`,
  `MaxNPGSeq.exists_limit_q_maxIdx`, `MaxNPGSeq.norm_step_uniform_bound`,
  `MaxNPGSeq.tendsto_maxIdx_step_zero`, `MaxNPGSeq.exists_window_step_le_of_mem_ball`,
  `MaxNPGSeq.tendsto_norm_sub_zero_of_uniformContinuousOn`,
  `MaxNPGSeq.tendsto_norm_sub_zero_of_isBounded`, `MaxNPGSeq.exists_gamma_bound_on_ball`,
  `MaxNPGSeq.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero`.
- **Repaired Proposition 4.5 & Lemma 4.7**: `MaxNPGSeq.norm_maxIdx_sub_le_of_convex`,
  `MaxNPGSeq.extInfDist_subdiff_le`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Algorithm 4.1 (`\label{Alg:maxNonMonotoneProxGrad}`, lines 1682–1713): `MaxNPGSeq`,
  `exists_maxNPGSeq`.
- Assumption 4.2 (`\label{Ass:Cont}`, lines 1715–1718): `ContinuousOnEffDom`.
- Proposition 4.3 (`\label{Pro:maxprevious}`, lines 1719–1727): `MaxNPGSeq.q_maxIdx_antitone`,
  `MaxNPGSeq.mem_sublevelSet`, `MaxNPGSeq.maxIdx_mem_sublevelSet`,
  `MaxNPGSeq.exists_limit_q_maxIdx`, `MaxNPGSeq.tendsto_norm_sub_zero_of_uniformContinuousOn`,
  `MaxNPGSeq.tendsto_norm_sub_zero_of_isBounded`,
  `MaxNPGSeq.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero`.
- Lemma 4.4 (`\label{Lem:maxboundedgamma}`, lines 1729–1740):
  `MaxNPGSeq.exists_gamma_bound_on_ball`.
- Proposition 4.5 (`\label{Prop:Cons}`, lines 1779–1807): `MaxNPGSeq.norm_maxIdx_sub_le_of_convex`.
- Lemma 4.7 (`\label{LemNon:maxDistanceSubgrad}`, lines 1836–1853):
  `MaxNPGSeq.extInfDist_subdiff_le`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Algorithm 4.1 (`MaxNPGSeq`) and Well-Definedness -/

section MaxAlgorithm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Execution trace of the nonmonotone proximal gradient method with max line search on
`compositeObj f g`. -/
structure MaxNPGSeq (f : X → ℝ) (g : X → EReal) where
  /-- Backtracking growth factor `τ > 1`. -/
  τ : ℝ
  /-- Strict growth `1 < τ`. -/
  hτ : 1 < τ
  /-- Lower bound on initial stepsize choices. -/
  γMin : ℝ
  /-- Upper bound on initial stepsize choices. -/
  γMax : ℝ
  /-- Positivity of `γMin`. -/
  hγMin : 0 < γMin
  /-- Ordering `γMin ≤ γMax`. -/
  hγLe : γMin ≤ γMax
  /-- Nonmonotonicity window size `m : ℕ`. -/
  m : ℕ
  /-- Sufficient decrease parameter `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Membership `δ ∈ Set.Ioo 0 1`. -/
  hδ : δ ∈ Set.Ioo 0 1
  /-- Sequence of iterates `x^k`. -/
  x : ℕ → X
  /-- Initial iterate lies in `effDom (compositeObj f g)`. -/
  hx0 : x 0 ∈ effDom (compositeObj f g)
  /-- Window maximizing index `l(k) ∈ {k - min k m, ..., k}`. -/
  maxIdx : ℕ → ℕ
  /-- Lower window bound `k - min k m ≤ maxIdx k`. -/
  hmaxIdx_lo : ∀ k, k - min k m ≤ maxIdx k
  /-- Upper window bound `maxIdx k ≤ k`. -/
  hmaxIdx_hi : ∀ k, maxIdx k ≤ k
  /-- Maximality of `maxIdx k` over `{k - j | j ≤ min k m}`. -/
  hmaxIdx_max : ∀ k j, j ≤ min k m →
    (compositeObj f g (x (k - j))).toReal ≤ (compositeObj f g (x (maxIdx k))).toReal
  /-- Initial trial stepsizes `γ_k^0 ∈ [γMin, γMax]`. -/
  γ0 : ℕ → ℝ
  /-- Bounds on `γ0 k`. -/
  hγ0 : ∀ k, γ0 k ∈ Set.Icc γMin γMax
  /-- Trial subproblem minimizers `x^{k, i}`. -/
  trial : ℕ → ℕ → X
  /-- Global optimality of each trial point `trial k i` for `proxLinearModel`. -/
  htrial_min : ∀ k i, IsMinOn (proxLinearModel f g (x k) (τ ^ i * γ0 k)) Set.univ (trial k i)
  /-- Terminal backtracking count `i_k`. -/
  backtrack : ℕ → ℕ
  /-- Next iterate equals the accepted trial point `trial k (backtrack k)`. -/
  hx_succ : ∀ k, x (k + 1) = trial k (backtrack k)
  /-- Max-type sufficient decrease acceptance criterion at step `k`. -/
  haccept : ∀ k, (compositeObj f g (x (k + 1))).toReal ≤
    (compositeObj f g (x (maxIdx k))).toReal -
      δ * ((τ ^ backtrack k * γ0 k) / 2) * ‖x (k + 1) - x k‖ ^ 2
  /-- Minimality of `backtrack k`: every earlier trial `i < backtrack k` failed acceptance. -/
  hreject : ∀ k i, i < backtrack k →
    (compositeObj f g (x (maxIdx k))).toReal -
      δ * ((τ ^ i * γ0 k) / 2) * ‖trial k i - x k‖ ^ 2 < (compositeObj f g (trial k i)).toReal

namespace MaxNPGSeq

variable {f : X → ℝ} {g : X → EReal}

/-- Accepted proximal stepsize `γ_k = τ ^ (backtrack k) * γ0 k` at iteration `k`. -/
def γ (S : MaxNPGSeq f g) (k : ℕ) : ℝ := S.τ ^ S.backtrack k * S.γ0 k

/-- Definitional unfolding of `MaxNPGSeq.γ`. -/
theorem γ_def (S : MaxNPGSeq f g) : S.γ = fun k ↦ S.τ ^ S.backtrack k * S.γ0 k := by rfl

/-- Pointwise evaluation of `MaxNPGSeq.γ`. -/
@[simp, grind =]
theorem γ_apply (S : MaxNPGSeq f g) (k : ℕ) : S.γ k = S.τ ^ S.backtrack k * S.γ0 k := by rfl

/-- Every accepted stepsize satisfies `γMin ≤ S.γ k`. -/
theorem γMin_le_γ (S : MaxNPGSeq f g) (k : ℕ) : S.γMin ≤ S.γ k := by
  rw [S.γ_apply]
  have h1 : (1 : ℝ) ≤ S.τ ^ S.backtrack k := one_le_pow₀ S.hτ.le
  calc S.γMin = 1 * S.γMin := (one_mul _).symm
    _ ≤ S.τ ^ S.backtrack k * S.γ0 k := mul_le_mul h1 (S.hγ0 k).1 S.hγMin.le (zero_le_one.trans h1)

/-- Every accepted stepsize `S.γ k` is strictly positive. -/
theorem γ_pos (S : MaxNPGSeq f g) (k : ℕ) : 0 < S.γ k := S.hγMin.trans_le (S.γMin_le_γ k)

/-- Every iterate `S.x k` belongs to `effDom g`. -/
theorem x_mem_effDom_g (S : MaxNPGSeq f g) (k : ℕ) : S.x k ∈ effDom g := by
  induction k with
  | zero => exact mem_effDom_compositeObj_iff.1 S.hx0
  | succ k ih =>
    rw [S.hx_succ k]
    exact mem_effDom_of_isMinOn_proxLinearModel ih (S.htrial_min k (S.backtrack k))

/-- Each next iterate `S.x (k + 1)` minimizes `proxLinearModel f g (S.x k) (S.γ k)` globally. -/
theorem x_min (S : MaxNPGSeq f g) (k : ℕ) :
    IsMinOn (proxLinearModel f g (S.x k) (S.γ k)) Set.univ (S.x (k + 1)) := by
  rw [S.hx_succ k, S.γ_apply]; exact S.htrial_min k (S.backtrack k)

/-- Objective value at `S.x k` is bounded above by the window maximum at `S.x (S.maxIdx k)`. -/
theorem q_le_q_maxIdx (S : MaxNPGSeq f g) (k : ℕ) :
    (compositeObj f g (S.x k)).toReal ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal := by
  simpa using S.hmaxIdx_max k 0 (Nat.zero_le _)

/-- Max-type sufficient decrease acceptance inequality written in terms of `S.γ k`. -/
theorem haccept_γ (S : MaxNPGSeq f g) (k : ℕ) :
    (compositeObj f g (S.x (k + 1))).toReal ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal -
      S.δ * (S.γ k / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 := by
  simpa only [S.γ_apply] using S.haccept k

end MaxNPGSeq

/-- Well-definedness of the max-line-search nonmonotone proximal gradient method: under
`ProxGradAssumptions f g` in finite dimensions, any admissible parameter choice and initial point
`x0 ∈ effDom (compositeObj f g)` admits an execution trace `S : MaxNPGSeq f g` matching all
supplied parameters. -/
theorem exists_maxNPGSeq [FiniteDimensional ℝ X] {f : X → ℝ} {g : X → EReal}
    (hAss : ProxGradAssumptions f g) {τ γMin γMax δ : ℝ} (hτ : 1 < τ) (hγMin : 0 < γMin)
    (hγLe : γMin ≤ γMax) (m : ℕ) (hδ : δ ∈ Set.Ioo 0 1) {γ0 : ℕ → ℝ}
    (hγ0 : ∀ k, γ0 k ∈ Set.Icc γMin γMax) {x0 : X} (hx0 : x0 ∈ effDom (compositeObj f g)) :
    ∃ S : MaxNPGSeq f g, S.τ = τ ∧ S.γMin = γMin ∧ S.γMax = γMax ∧
      S.m = m ∧ S.δ = δ ∧ S.γ0 = γ0 ∧ S.x 0 = x0 := by
  classical
  have hγ0_pos (k : ℕ) : 0 < γ0 k := hγMin.trans_le (hγ0 k).1
  let lEx (k : ℕ) (u : ℕ → X) :=
    Finset.exists_max_image (Finset.Icc (k - min k m) k) (fun r ↦ (compositeObj f g (u r)).toReal)
      ⟨k, Finset.mem_Icc.2 ⟨Nat.sub_le _ _, le_rfl⟩⟩
  let trialEx (k : ℕ) (xk : X) (hxk : xk ∈ effDom (compositeObj f g)) (i : ℕ) :=
    exists_isMinOn_proxLinearModel hAss (mem_effDom_compositeObj_iff.1 hxk)
      (mul_pos (pow_pos (zero_lt_one.trans hτ) i) (hγ0_pos k))
  have hbtEx (k : ℕ) (u : ℕ → X) (hu : u k ∈ effDom (compositeObj f g)) :
      ∃ i : ℕ, (compositeObj f g (Classical.choose (trialEx k (u k) hu i))).toReal ≤
        (compositeObj f g (u (Classical.choose (lEx k u)))).toReal -
          δ * ((τ ^ i * γ0 k) / 2) * ‖Classical.choose (trialEx k (u k) hu i) - u k‖ ^ 2 :=
    exists_backtracking_step hAss hτ (hγ0_pos k) hδ hu
      ((Classical.choose_spec (lEx k u)).2 k (Finset.mem_Icc.2 ⟨Nat.sub_le _ _, le_rfl⟩))
      (fun i ↦ (Classical.choose_spec (trialEx k (u k) hu i)).2)
  let states : (k : ℕ) → { u : ℕ → X // u k ∈ effDom (compositeObj f g) } :=
    Nat.rec ⟨fun _ ↦ x0, hx0⟩ fun k st ↦
      ⟨fun r ↦ if r = k + 1 then
          Classical.choose (trialEx k (st.1 k) st.2 (Nat.find (hbtEx k st.1 st.2)))
        else st.1 r, by
        change (if k + 1 = k + 1 then _ else _) ∈ _; simp only [↓reduceIte]
        exact mem_effDom_compositeObj_iff.2
          (Classical.choose_spec (trialEx k (st.1 k) st.2 (Nat.find (hbtEx k st.1 st.2)))).1⟩
  let xSeq (k : ℕ) : X := (states k).1 k
  have hagree : ∀ k r, r ≤ k → (states k).1 r = xSeq r := fun k ↦ by
    induction k with
    | zero => intro r hr; obtain rfl := Nat.le_zero.1 hr; rfl
    | succ k ih =>
      intro r hr; by_cases hreq : r = k + 1
      · subst hreq; rfl
      · exact (show (states (k + 1)).1 r = (states k).1 r by simp [states, hreq]).trans
          (ih r (by omega))
  let maxIdxSeq (k : ℕ) : ℕ := Classical.choose (lEx k (states k).1)
  let trialSeq (k i : ℕ) : X := Classical.choose (trialEx k (xSeq k) (states k).2 i)
  let btSeq (k : ℕ) : ℕ := Nat.find (hbtEx k (states k).1 (states k).2)
  have hl_mem (k : ℕ) := Finset.mem_Icc.1 (Classical.choose_spec (lEx k (states k).1)).1
  have hl_eq (k : ℕ) : (states k).1 (maxIdxSeq k) = xSeq (maxIdxSeq k) :=
    hagree k (maxIdxSeq k) (hl_mem k).2
  have hx1_eq (k : ℕ) : xSeq (k + 1) = trialSeq k (btSeq k) := by
    change (states (k + 1)).1 (k + 1) = _; simp [states, trialSeq, btSeq, xSeq]
  refine ⟨{
    τ := τ, hτ := hτ, γMin := γMin, γMax := γMax, hγMin := hγMin, hγLe := hγLe, m := m, δ := δ,
    hδ := hδ, x := xSeq, hx0 := hx0, maxIdx := maxIdxSeq,
    hmaxIdx_lo := fun k ↦ (hl_mem k).1, hmaxIdx_hi := fun k ↦ (hl_mem k).2,
    hmaxIdx_max := fun k j hj ↦ by
      have h := (Classical.choose_spec (lEx k (states k).1)).2 (k - j)
        (Finset.mem_Icc.2 ⟨Nat.sub_le_sub_left hj k, Nat.sub_le k j⟩)
      rwa [hagree k (k - j) (Nat.sub_le k j), hl_eq k] at h,
    γ0 := γ0, hγ0 := hγ0, trial := trialSeq,
    htrial_min := fun k i ↦ (Classical.choose_spec (trialEx k (xSeq k) (states k).2 i)).2,
    backtrack := btSeq, hx_succ := hx1_eq,
    haccept := fun k ↦ by
      have hspec : (compositeObj f g (trialSeq k (btSeq k))).toReal ≤
          (compositeObj f g ((states k).1 (maxIdxSeq k))).toReal -
            δ * ((τ ^ btSeq k * γ0 k) / 2) * ‖trialSeq k (btSeq k) - xSeq k‖ ^ 2 :=
        Nat.find_spec (hbtEx k (states k).1 (states k).2)
      rwa [← hx1_eq k, hl_eq k] at hspec,
    hreject := fun k i hi ↦ by
      have hlt : ¬ (compositeObj f g (trialSeq k i)).toReal ≤
          (compositeObj f g ((states k).1 (maxIdxSeq k))).toReal -
            δ * ((τ ^ i * γ0 k) / 2) * ‖trialSeq k i - xSeq k‖ ^ 2 :=
        Nat.find_min (hbtEx k (states k).1 (states k).2) hi
      rw [hl_eq k] at hlt; exact lt_of_not_ge hlt }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MaxAlgorithm

/-! ### 2. Assumption 4.2 (`ContinuousOnEffDom`) -/

section ContinuityAssumption

/-- Continuity of the real-valued composite objective `x ↦ (compositeObj f g x).toReal` on the
effective domain `effDom g`. -/
def ContinuousOnEffDom {X : Type*} [TopologicalSpace X] (f : X → ℝ) (g : X → EReal) : Prop :=
  ContinuousOn (fun x ↦ (compositeObj f g x).toReal) (effDom g)

/-- Definitional unfolding of `ContinuousOnEffDom`. -/
theorem continuousOnEffDom_def {X : Type*} [TopologicalSpace X] (f : X → ℝ) (g : X → EReal) :
    ContinuousOnEffDom f g = ContinuousOn (fun x ↦ (compositeObj f g x).toReal) (effDom g) := by
  rfl

/-- Simplification characterization of `ContinuousOnEffDom`. -/
@[simp, grind =]
theorem continuousOnEffDom_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → EReal} :
    ContinuousOnEffDom f g ↔ ContinuousOn (fun x ↦ (compositeObj f g x).toReal) (effDom g) := by
  rfl

end ContinuityAssumption

/-! ### 3. Proposition 4.3, Local Window Lemma, and Lemma 4.4 -/

section MaxConvergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

namespace MaxNPGSeq

private lemma maxIdx_zero (S : MaxNPGSeq f g) : S.maxIdx 0 = 0 := Nat.le_zero.1 (S.hmaxIdx_hi 0)

/-- The window-maximum sequence `k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal` is
monotonically decreasing (`Antitone`). -/
theorem q_maxIdx_antitone (S : MaxNPGSeq f g) :
    Antitone (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hhi := S.hmaxIdx_hi (k + 1); have hlo := S.hmaxIdx_lo (k + 1)
  by_cases heq : S.maxIdx (k + 1) = k + 1
  · rw [heq]
    linarith [S.haccept_γ k,
      mul_nonneg (mul_nonneg S.hδ.1.le (half_pos (S.γ_pos k)).le) (sq_nonneg ‖S.x (k + 1) - S.x k‖)]
  · simpa only [show k - (k - S.maxIdx (k + 1)) = S.maxIdx (k + 1) by omega] using
      S.hmaxIdx_max k (k - S.maxIdx (k + 1)) (by omega)

private lemma q_toReal_le_q0 (S : MaxNPGSeq f g) (k : ℕ) :
    (compositeObj f g (S.x k)).toReal ≤ (compositeObj f g (S.x 0)).toReal :=
  (S.q_le_q_maxIdx k).trans (by simpa [S.maxIdx_zero] using S.q_maxIdx_antitone (Nat.zero_le k))

private lemma compositeObj_eq_bot_of_zero (S : MaxNPGSeq f g)
    (h0 : compositeObj f g (S.x 0) = ⊥) (k : ℕ) : compositeObj f g (S.x k) = ⊥ := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h1 := isMinOn_univ_iff.1 (S.x_min k) (S.x k); rw [proxLinearModel_self, ih] at h1
    have hg_bot : g (S.x (k + 1)) = ⊥ := by
      by_contra hne; exact proxLinearModel_ne_bot_of_ne_bot hne (le_bot_iff.1 h1)
    rw [compositeObj_apply, hg_bot]; simp

/-- Every iterate `S.x k` remains in the initial sublevel set
`sublevelSet (compositeObj f g) (S.x 0)`. -/
theorem mem_sublevelSet (S : MaxNPGSeq f g) (k : ℕ) :
    S.x k ∈ sublevelSet (compositeObj f g) (S.x 0) := by
  refine mem_sublevelSet_iff.2 ⟨mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g k), ?_⟩
  by_cases h0 : compositeObj f g (S.x 0) = ⊥
  · rw [S.compositeObj_eq_bot_of_zero h0 k, h0]
  · by_cases hk : compositeObj f g (S.x k) = ⊥
    · rw [hk]; exact bot_le
    · rw [← EReal.coe_toReal
          (mem_effDom_iff_ne_top.1 (mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g k))) hk,
        ← EReal.coe_toReal (mem_effDom_iff_ne_top.1 S.hx0) h0, EReal.coe_le_coe_iff]
      exact S.q_toReal_le_q0 k

/-- Every window-maximum iterate `S.x (S.maxIdx k)` remains in the initial sublevel set
`sublevelSet (compositeObj f g) (S.x 0)`. -/
theorem maxIdx_mem_sublevelSet (S : MaxNPGSeq f g) (k : ℕ) :
    S.x (S.maxIdx k) ∈ sublevelSet (compositeObj f g) (S.x 0) := S.mem_sublevelSet (S.maxIdx k)

/-- Under `ProxGradAssumptions f g`, `(compositeObj f g (S.x (S.maxIdx k))).toReal` converges from
above to a finite limit `qStar`. -/
theorem exists_limit_q_maxIdx (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g) :
    ∃ qStar : ℝ,
      Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) atTop (𝓝 qStar) ∧
      ∀ k, qStar ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal := by
  obtain ⟨qInf, hqInf⟩ := hAss.exists_lower_bound_q
  have hbdd : BddBelow (Set.range fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) :=
    ⟨qInf, by rintro _ ⟨k, rfl⟩; exact hqInf _ (S.x_mem_effDom_g (S.maxIdx k))⟩
  exact ⟨⨅ k, (compositeObj f g (S.x (S.maxIdx k))).toReal,
    tendsto_atTop_ciInf S.q_maxIdx_antitone hbdd, fun k ↦ ciInf_le hbdd k⟩

private lemma step_sq_le_q_diff (S : MaxNPGSeq f g) (p : ℕ) :
    (S.δ * (S.γMin / 2)) * ‖S.x (p + 1) - S.x p‖ ^ 2 ≤
      (compositeObj f g (S.x (S.maxIdx p))).toReal - (compositeObj f g (S.x (p + 1))).toReal := by
  have h1 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (S.γMin_le_γ p) zero_le_two) S.hδ.1.le
  linarith [S.haccept_γ p, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖S.x (p + 1) - S.x p‖)]

/-- Uniform upper bound on all step lengths `‖S.x (k + 1) - S.x k‖` under `ProxGradAssumptions`. -/
theorem norm_step_uniform_bound (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g) :
    ∃ Rmax > (0 : ℝ), ∀ k, ‖S.x (k + 1) - S.x k‖ ≤ Rmax := by
  obtain ⟨qInf, hqInf⟩ := hAss.exists_lower_bound_q
  have hc_pos : 0 < S.δ * (S.γMin / 2) := mul_pos S.hδ.1 (half_pos S.hγMin)
  let qDiff : ℝ := ((compositeObj f g (S.x 0)).toReal - qInf) / (S.δ * (S.γMin / 2))
  refine ⟨Real.sqrt (max qDiff 0 + 1),
    Real.sqrt_pos.2 (by linarith [le_max_right qDiff 0]), fun k ↦ ?_⟩
  have hq_hi : (compositeObj f g (S.x (S.maxIdx k))).toReal ≤ (compositeObj f g (S.x 0)).toReal :=
    by simpa [S.maxIdx_zero] using S.q_maxIdx_antitone (Nat.zero_le k)
  have hdiv : ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ qDiff :=
    (le_div_iff₀ hc_pos).2 (by linarith [S.step_sq_le_q_diff k, hqInf _ (S.x_mem_effDom_g (k + 1))])
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt
    (show ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ max qDiff 0 + 1 by linarith [le_max_left qDiff 0])

/-- Step lengths at the window-maximum indices converge to zero unconditionally under
`ProxGradAssumptions f g`: `‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ → 0`. -/
theorem tendsto_maxIdx_step_zero (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g) :
    Tendsto (fun k ↦ ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖) atTop (𝓝 0) := by
  obtain ⟨qStar, hqStar, _⟩ := S.exists_limit_q_maxIdx hAss
  have hc_pos : 0 < S.δ * (S.γMin / 2) := mul_pos S.hδ.1 (half_pos S.hγMin)
  have hsub : Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx (k - (S.m + 1))))).toReal -
      (compositeObj f g (S.x (S.maxIdx k))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hqStar.comp
      (tendsto_atTop_atTop.2 fun b ↦ ⟨b + (S.m + 1), fun k hk ↦ by omega⟩)).sub hqStar
  have hsq : Tendsto (fun k ↦ ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa only [mul_zero] using hsub.const_mul (S.δ * (S.γMin / 2))⁻¹)
    filter_upwards [eventually_ge_atTop (S.m + 1)] with k hk
    have hlo := S.hmaxIdx_lo k; have hstep := S.step_sq_le_q_diff (S.maxIdx k - 1)
    rw [show S.maxIdx k - 1 + 1 = S.maxIdx k by omega] at hstep
    have hanti := S.q_maxIdx_antitone (show k - (S.m + 1) ≤ S.maxIdx k - 1 by omega)
    dsimp only at hanti
    have hinv := mul_le_mul_of_nonneg_left (show (S.δ * (S.γMin / 2)) *
        ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ ^ 2 ≤
        (compositeObj f g (S.x (S.maxIdx (k - (S.m + 1))))).toReal -
          (compositeObj f g (S.x (S.maxIdx k))).toReal by linarith) (inv_pos.2 hc_pos).le
    rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hinv
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private lemma norm_sub_le_of_step_bound {x : ℕ → X} {Rmax : ℝ}
    (hstep : ∀ i, ‖x (i + 1) - x i‖ ≤ Rmax) {a b : ℕ} (hab : a ≤ b) :
    ‖x b - x a‖ ≤ ((b - a : ℕ) : ℝ) * Rmax := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]; push_cast
    linarith [norm_sub_le_norm_sub_add_norm_sub (x (a + d + 1)) (x (a + d)) (x a), hstep (a + d)]

private lemma exists_window_step_le_of_uniformContinuousOn (S : MaxNPGSeq f g) {qStar : ℝ}
    (hqStar : Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) atTop (𝓝 qStar))
    {K : Set X} (huc : UniformContinuousOn (fun x ↦ (compositeObj f g x).toReal) K)
    {P : ℕ → Prop} (W : ℕ)
    (hmemK : ∀ k r, W + S.m + 1 ≤ k → P k → k - W - S.m ≤ r → r ≤ k + W + S.m + 1 → S.x r ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, W + S.m + 1 ≤ N ∧ ∀ k ≥ N, P k → ∀ j, k - W ≤ j → j ≤ k + W →
      ‖S.x (j + 1) - S.x j‖ ≤ ε ∧ |(compositeObj f g (S.x j)).toReal - qStar| ≤ ε := by
  have hc_pos : 0 < S.δ * (S.γMin / 2) := mul_pos S.hδ.1 (half_pos S.hγMin)
  let L (k : ℕ) : ℕ := S.maxIdx (k + W + S.m + 1)
  have hL_bounds (k : ℕ) : k + W + 1 ≤ L k ∧ L k ≤ k + W + S.m + 1 :=
    ⟨by have := S.hmaxIdx_lo (k + W + S.m + 1); dsimp only [L]; omega, S.hmaxIdx_hi _⟩
  let D : ℕ := 2 * W + S.m
  have hback : ∀ d ≤ D + 1, ∀ η > (0 : ℝ), ∃ N : ℕ, W + S.m + 1 ≤ N ∧ ∀ k ≥ N, P k →
      |(compositeObj f g (S.x (L k - d))).toReal - qStar| ≤ η ∧
      (d > 0 → ‖S.x (L k - (d - 1)) - S.x (L k - d)‖ ≤ η) := by
    intro d; induction d with
    | zero =>
      intro _ η hη
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hqStar.comp
        ((tendsto_atTop_atTop (f := fun k : ℕ ↦ k + W + S.m + 1)).2
          fun b ↦ ⟨b, fun k hk ↦ by omega⟩)) η hη
      refine ⟨max (W + S.m + 1) N₀, le_max_left _ _, fun k hk _ ↦ ?_⟩
      have hd := hN₀ k ((le_max_right _ _).trans hk); rw [Function.comp_apply, Real.dist_eq] at hd
      exact ⟨by simpa only [Nat.sub_zero, L] using hd.le, fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
    | succ d ih =>
      intro hd η hη
      obtain ⟨σ₁, hσ₁_pos, hσ₁⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
      let σ : ℝ := min (σ₁ / 2) η
      have hσ_pos : 0 < σ := lt_min (half_pos hσ₁_pos) hη
      let η' : ℝ := min (η / 2) ((S.δ * (S.γMin / 2)) * σ ^ 2 / 2)
      have hη'_pos : 0 < η' :=
        lt_min (half_pos hη) (half_pos (mul_pos hc_pos (sq_pos_of_pos hσ_pos)))
      obtain ⟨N₁, hN₁_lo, hN₁⟩ := ih (Nat.le_of_succ_le hd) η' hη'_pos
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hqStar.comp
        ((tendsto_atTop_atTop (f := fun k : ℕ ↦ k - W - S.m)).2
          fun b ↦ ⟨b + W + S.m, fun k hk ↦ by omega⟩)) η' hη'_pos
      refine ⟨max N₁ N₂, hN₁_lo.trans (le_max_left _ _), fun k hk hPk ↦ ?_⟩
      have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
      have hk_lo : W + S.m + 1 ≤ k := hN₁_lo.trans hk1
      have ⟨hL_lo, hL_hi⟩ := hL_bounds k
      let p : ℕ := L k - (d + 1)
      have hp1 : p + 1 = L k - d := by dsimp [p, D] at hd ⊢; omega
      have hp_lo : k - W - S.m ≤ p := by dsimp [p, D] at hd ⊢; omega
      have hq_prev : |(compositeObj f g (S.x (p + 1))).toReal - qStar| ≤ η' := by
        rw [hp1]; exact (hN₁ k hk1 hPk).1
      have hq_max : |(compositeObj f g (S.x (S.maxIdx (k - W - S.m)))).toReal - qStar| ≤ η' := by
        have h := hN₂ k ((le_max_right _ _).trans hk)
        rw [Function.comp_apply, Real.dist_eq] at h; exact h.le
      have hstep_le_σ : ‖S.x (p + 1) - S.x p‖ ≤ σ := by
        have h2 := S.q_maxIdx_antitone hp_lo; dsimp only at h2
        have hsq : (S.δ * (S.γMin / 2)) * ‖S.x (p + 1) - S.x p‖ ^ 2 ≤
            (S.δ * (S.γMin / 2)) * σ ^ 2 := by
          linarith [S.step_sq_le_q_diff p, (abs_le.1 hq_max).2, (abs_le.1 hq_prev).1,
            show η' ≤ (S.δ * (S.γMin / 2)) * σ ^ 2 / 2 from min_le_right _ _]
        simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hσ_pos.le] using
          Real.sqrt_le_sqrt (le_of_mul_le_mul_left hsq hc_pos)
      have hq_diff : |(compositeObj f g (S.x (p + 1))).toReal -
          (compositeObj f g (S.x p)).toReal| < η / 2 := by
        simpa only [Real.dist_eq] using hσ₁ (S.x (p + 1))
          (hmemK k (p + 1) hk_lo hPk (by omega) (by omega))
          (S.x p) (hmemK k p hk_lo hPk hp_lo (by dsimp [p]; omega))
          (by rw [dist_eq_norm]
              exact hstep_le_σ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hσ₁_pos)))
      have hq_curr : |(compositeObj f g (S.x p)).toReal - qStar| ≤ η := by
        have htri := abs_sub_le (compositeObj f g (S.x p)).toReal
          (compositeObj f g (S.x (p + 1))).toReal qStar
        rw [abs_sub_comm (compositeObj f g (S.x p)).toReal
          (compositeObj f g (S.x (p + 1))).toReal] at htri
        linarith [show η' ≤ η / 2 from min_le_left _ _]
      exact ⟨hq_curr, fun _ ↦ by
        simpa only [Nat.add_sub_cancel, ← hp1] using hstep_le_σ.trans (min_le_right _ _)⟩
  choose N_of _ hN_spec using fun d : Fin (D + 2) ↦ hback d.1 (Nat.le_of_lt_succ d.2) ε hε
  refine ⟨max (W + S.m + 1) (Finset.univ.sup N_of), le_max_left _ _,
    fun k hk hPk j hj_lo hj_hi ↦ ?_⟩
  have hk_lo : W + S.m + 1 ≤ k := (le_max_left _ _).trans hk
  have ⟨hL_lo, hL_hi⟩ := hL_bounds k; let d : ℕ := L k - j
  have hd_lt : d < D + 2 := by dsimp [d, D]; omega
  have ⟨hq_j, hstep_j⟩ := hN_spec ⟨d, hd_lt⟩ k
    ((Finset.le_sup (f := N_of) (Finset.mem_univ ⟨d, hd_lt⟩)).trans ((le_max_right _ _).trans hk))
    hPk
  have hLj : L k - d = j := by dsimp [d]; omega
  rw [hLj] at hq_j; rw [hLj, show L k - (d - 1) = j + 1 by dsimp [d]; omega] at hstep_j
  exact ⟨hstep_j (by dsimp [d]; omega), hq_j⟩

/-- Local uniform-continuity window lemma: whenever an iterate `S.x k` (`k ≥ N`) enters a closed
ball `Metric.closedBall xBar R`, every step `‖S.x (j + 1) - S.x j‖` and objective residual
`|(compositeObj f g (S.x j)).toReal - qStar|` across the window `k - W ≤ j ≤ k + W` is bounded
by `ε`. -/
theorem exists_window_step_le_of_mem_ball [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g) {qStar : ℝ}
    (hqStar : Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) atTop (𝓝 qStar))
    (xBar : X) (R : ℝ) (W : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, W + S.m + 1 ≤ N ∧ ∀ k ≥ N, S.x k ∈ Metric.closedBall xBar R →
      ∀ j, k - W ≤ j → j ≤ k + W →
        ‖S.x (j + 1) - S.x j‖ ≤ ε ∧ |(compositeObj f g (S.x j)).toReal - qStar| ≤ ε := by
  obtain ⟨Rmax, hRmax_pos, hRmax⟩ := S.norm_step_uniform_bound hAss
  let Rbig : ℝ := R + ((W + S.m + 1 : ℕ) : ℝ) * Rmax
  have huc : UniformContinuousOn (fun x ↦ (compositeObj f g x).toReal)
      (Metric.closedBall xBar Rbig ∩ sublevelSet (compositeObj f g) (S.x 0)) :=
    ((isCompact_closedBall xBar Rbig).inter_right
      (isClosed_sublevelSet_of_lsc S.hx0 hAss.lsc_q)).uniformContinuousOn_of_continuous
      (hCont.mono (Set.inter_subset_right.trans
        (sublevelSet_compositeObj_subset_effDom f g (S.x 0))))
  refine S.exists_window_step_le_of_uniformContinuousOn hqStar huc W (fun k r hk hxkB hr_lo hr_hi ↦
    ⟨?_, S.mem_sublevelSet r⟩) hε
  rw [mem_closedBall_iff_norm_sub_le] at hxkB ⊢
  have hdiff : ‖S.x r - S.x k‖ ≤ ((W + S.m + 1 : ℕ) : ℝ) * Rmax := by
    by_cases hle : k ≤ r
    · exact (norm_sub_le_of_step_bound hRmax hle).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show r - k ≤ W + S.m + 1 by omega)) hRmax_pos.le)
    · have h1 := norm_sub_le_of_step_bound hRmax (Nat.le_of_not_ge hle); rw [norm_sub_rev] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k - r ≤ W + S.m + 1 by omega)) hRmax_pos.le)
  dsimp [Rbig]; linarith [norm_sub_le_norm_sub_add_norm_sub (S.x r) (S.x k) xBar]

/-- Step lengths converge to zero when `x ↦ (compositeObj f g x).toReal` is uniformly continuous
on `sublevelSet (compositeObj f g) (S.x 0)`: `‖S.x (k + 1) - S.x k‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_uniformContinuousOn (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g)
    (huc : UniformContinuousOn (fun x ↦ (compositeObj f g x).toReal)
      (sublevelSet (compositeObj f g) (S.x 0))) :
    Tendsto (fun k ↦ ‖S.x (k + 1) - S.x k‖) atTop (𝓝 0) := by
  obtain ⟨qStar, hqStar, _⟩ := S.exists_limit_q_maxIdx hAss
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, _, hN⟩ := S.exists_window_step_le_of_uniformContinuousOn (P := fun _ ↦ True) hqStar
    huc 0 (fun _ r _ _ _ _ ↦ S.mem_sublevelSet r) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [(hN k hk trivial k (Nat.sub_le _ _) le_rfl).1]

/-- Step lengths converge to zero for bounded trajectories: in finite dimensions, under
`ProxGradAssumptions f g`, `ContinuousOnEffDom f g`, and `Bornology.IsBounded (Set.range S.x)`,
we have `‖S.x (k + 1) - S.x k‖ → 0`. -/
theorem tendsto_norm_sub_zero_of_isBounded [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    (hbdd : Bornology.IsBounded (Set.range S.x)) :
    Tendsto (fun k ↦ ‖S.x (k + 1) - S.x k‖) atTop (𝓝 0) := by
  obtain ⟨R, _, hR⟩ := hbdd.exists_pos_norm_le
  obtain ⟨qStar, hqStar, _⟩ := S.exists_limit_q_maxIdx hAss
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, _, hN⟩ := S.exists_window_step_le_of_mem_ball hAss hCont hqStar 0 R 0 (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hxkB : S.x k ∈ Metric.closedBall (0 : X) R := by
    rw [mem_closedBall_iff_norm_sub_le, sub_zero]; exact hR _ ⟨k, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [(hN k hk hxkB k (Nat.sub_le _ _) le_rfl).1]

/-- Local stepsize upper bound: on any closed ball `Metric.closedBall xBar ρ` (`ρ > 0`), the
accepted stepsizes `S.γ k` for iterates `S.x k ∈ Metric.closedBall xBar ρ` are uniformly bounded
above by a constant `γBar > 0`. -/
theorem exists_gamma_bound_on_ball [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (xBar : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γBar > (0 : ℝ), ∀ k, S.x k ∈ Metric.closedBall xBar ρ → S.γ k ≤ γBar := by
  obtain ⟨Γ, _, hΓ⟩ := exists_rejected_stepsize_bound_on_ball hAss xBar hρ S.hδ.2
    (q₀ := (compositeObj f g (S.x 0)).toReal)
  refine ⟨max S.γMax (S.τ * Γ), (S.hγMin.trans_le S.hγLe).trans_le (le_max_left _ _),
    fun k hxkB ↦ ?_⟩
  cases hbt : S.backtrack k with
  | zero => rw [S.γ_apply, hbt, pow_zero, one_mul]; exact (S.hγ0 k).2.trans (le_max_left _ _)
  | succ i =>
    have hle_Γ := hΓ (S.x k) (S.trial k i) (S.τ ^ i * S.γ0 k) hxkB (S.x_mem_effDom_g k)
      (S.q_toReal_le_q0 k) (S.htrial_min k i)
      (by linarith [S.hreject k i (by rw [hbt]; exact Nat.lt_succ_self i), S.q_le_q_maxIdx k])
    rw [S.γ_apply, hbt, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hle_Γ (zero_lt_one.trans S.hτ).le).trans (le_max_right _ _)

/-- Subsequential M-stationarity and limit identification: if a subsequence `S.x ∘ φ`
(`StrictMono φ`) converges to `xBar`, then `xBar` is an M-stationary point of `compositeObj f g`,
`S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖ → 0`, and the full window-maximum value sequence
`(compositeObj f g (S.x (S.maxIdx k))).toReal` converges to `(compositeObj f g xBar).toReal`. -/
theorem isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero [FiniteDimensional ℝ X]
    (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {φ : ℕ → ℕ} {xBar : X} (hφ : StrictMono φ) (hxBar : Tendsto (S.x ∘ φ) atTop (𝓝 xBar)) :
    IsMStationaryPoint f g xBar ∧
      Tendsto (fun j ↦ S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal) atTop
        (𝓝 (compositeObj f g xBar).toReal) := by
  have hxBar_dom : xBar ∈ effDom g :=
    sublevelSet_compositeObj_subset_effDom f g (S.x 0)
      ((isClosed_sublevelSet_of_lsc S.hx0 hAss.lsc_q).mem_of_tendsto hxBar
        (Eventually.of_forall fun j ↦ S.mem_sublevelSet (φ j)))
  obtain ⟨qStar, hqStar, _⟩ := S.exists_limit_q_maxIdx hAss
  have hball_ev : ∀ᶠ j in atTop, S.x (φ j) ∈ Metric.closedBall xBar 1 :=
    hxBar.eventually (Metric.closedBall_mem_nhds xBar zero_lt_one)
  have hwin_sub : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop,
      ‖S.x (φ j + 1) - S.x (φ j)‖ ≤ ε ∧ |(compositeObj f g (S.x (φ j))).toReal - qStar| ≤ ε := by
    intro ε hε
    obtain ⟨N, _, hN⟩ := S.exists_window_step_le_of_mem_ball hAss hCont hqStar xBar 1 0 hε
    filter_upwards [hball_ev, hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hmem hge
    exact hN (φ j) hge hmem (φ j) (Nat.sub_le _ _) le_rfl
  have hstep_sub : Tendsto (fun j ↦ ‖S.x (φ j + 1) - S.x (φ j)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hwin_sub (ε / 2) (half_pos hε))
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; linarith [(hJ j hj).1]
  have hq_sub_qStar : Tendsto (fun j ↦ (compositeObj f g (S.x (φ j))).toReal) atTop (𝓝 qStar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hwin_sub (ε / 2) (half_pos hε))
    exact ⟨J, fun j hj ↦ by rw [Real.dist_eq]; linarith [(hJ j hj).2]⟩
  have hq_sub_xBar := (hCont.continuousWithinAt hxBar_dom).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxBar
      (Eventually.of_forall fun j ↦ S.x_mem_effDom_g (φ j)))
  have hq_maxIdx_lim : Tendsto (fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal)
      atTop (𝓝 (compositeObj f g xBar).toReal) := by
    rwa [← tendsto_nhds_unique hq_sub_qStar hq_sub_xBar]
  obtain ⟨γBar, _, hγBar⟩ := S.exists_gamma_bound_on_ball hAss xBar zero_lt_one
  have hγ_step : Tendsto (fun j ↦ S.γ (φ j) * ‖S.x (φ j + 1) - S.x (φ j)‖) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun j ↦ mul_nonneg (S.γ_pos (φ j)).le (norm_nonneg _)) ?_
      (by simpa [mul_zero] using hstep_sub.const_mul γBar)
    filter_upwards [hball_ev] with j hj
    exact mul_le_mul_of_nonneg_right (hγBar (φ j) hj) (norm_nonneg _)
  have hx_succ_lim : Tendsto (fun j ↦ S.x (φ j + 1)) atTop (𝓝 xBar) := by
    simpa [sub_add_cancel, zero_add] using
      (tendsto_zero_iff_norm_tendsto_zero.2 hstep_sub).add hxBar
  have hg_succ_lim : Tendsto (fun j ↦ (g (S.x (φ j + 1))).toReal) atTop (𝓝 (g xBar).toReal) := by
    have hq_succ := (hCont.continuousWithinAt hxBar_dom).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_succ_lim
        (Eventually.of_forall fun j ↦ S.x_mem_effDom_g (φ j + 1)))
    have hsub := hq_succ.sub ((hAss.continuous_f.tendsto xBar).comp hx_succ_lim)
    have h_eq : ∀ x ∈ effDom g, (compositeObj f g x).toReal - f x = (g x).toReal := fun x hx ↦ by
      rw [toReal_compositeObj (hAss.g_ne_bot x) (mem_effDom_iff_ne_top.1 hx), add_sub_cancel_left]
    rw [h_eq xBar hxBar_dom] at hsub
    exact hsub.congr fun j ↦ h_eq (S.x (φ j + 1)) (S.x_mem_effDom_g (φ j + 1))
  have hsubgrad_lim : Tendsto (fun j ↦
      -(gradient f (S.x (φ j)) + S.γ (φ j) • (S.x (φ j + 1) - S.x (φ j))))
      atTop (𝓝 (-gradient f xBar)) := by
    have hsmul : Tendsto (fun j ↦ S.γ (φ j) • (S.x (φ j + 1) - S.x (φ j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hγ_step.congr fun j ↦ by rw [norm_smul, Real.norm_of_nonneg (S.γ_pos (φ j)).le]
    simpa [add_zero] using (((hAss.continuous_gradient.tendsto xBar).comp hxBar).add hsmul).neg
  refine ⟨isMStationaryPoint_of_neg_gradient_mem ?_, hγ_step, hq_maxIdx_lim⟩
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
  exact ⟨hAss.g_ne_bot xBar, mem_effDom_iff_ne_top.1 hxBar_dom, fun j ↦ S.x (φ j + 1),
    fun j ↦ -(gradient f (S.x (φ j)) + S.γ (φ j) • (S.x (φ j + 1) - S.x (φ j))),
    fun j ↦ subproblem_mem_innerFrechetSubdiff hAss.g_ne_bot (S.x_mem_effDom_g (φ j))
      (S.x_min (φ j)), hx_succ_lim, hg_succ_lim, hsubgrad_lim⟩

/-! ### 4. Repaired Proposition 4.5 and Lemma 4.7 -/

/-- Window-maximum iterate displacement bound under convex nonsmooth penalty and bounded iterates:
when `VariationalAnalysis.epigraph g` is convex and `Set.range S.x` is bounded, there exists
`c > 0` such that for all `k ≥ S.m + 1`,
`‖S.x (S.maxIdx (k + 1)) - S.x (k + 1)‖ ≤
  c * ‖S.x (S.maxIdx (k + 1)) - S.x (S.maxIdx (k + 1) - 1)‖`. -/
theorem norm_maxIdx_sub_le_of_convex [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hconv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hbdd : Bornology.IsBounded (Set.range S.x)) :
    ∃ c > (0 : ℝ), ∀ k ≥ S.m + 1,
      ‖S.x (S.maxIdx (k + 1)) - S.x (k + 1)‖ ≤
        c * ‖S.x (S.maxIdx (k + 1)) - S.x (S.maxIdx (k + 1) - 1)‖ := by
  obtain ⟨R, hR_pos, hR⟩ := hbdd.exists_pos_norm_le
  have hxB (j : ℕ) : S.x j ∈ Metric.closedBall (0 : X) R := by
    rw [mem_closedBall_iff_norm_sub_le, sub_zero]; exact hR _ ⟨j, rfl⟩
  obtain ⟨L, hL_pos, hlip⟩ :=
    lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad (0 : X) R
  obtain ⟨γBar, _, hγBar⟩ := S.exists_gamma_bound_on_ball hAss (0 : X) hR_pos
  let M : ℝ := max ((L + γBar) / S.γMin) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hratio (j : ℕ) : ‖S.x (j + 2) - S.x (j + 1)‖ ≤ M * ‖S.x (j + 1) - S.x j‖ := by
    let d : X := S.x (j + 2) - S.x (j + 1)
    let w : X := gradient f (S.x j) - gradient f (S.x (j + 1)) + S.γ j • (S.x (j + 1) - S.x j)
    have hv₁ := subproblem_mem_innerLimitingSubdiff hAss.g_ne_bot (S.x_mem_effDom_g j) (S.x_min j)
    have hv₂ := subproblem_mem_innerLimitingSubdiff hAss.g_ne_bot (S.x_mem_effDom_g (j + 1))
      (S.x_min (j + 1))
    rw [innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv hAss.g_ne_bot
      (S.x_mem_effDom_g (j + 1)), Set.mem_ofPred_eq] at hv₁
    rw [innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv hAss.g_ne_bot
      (S.x_mem_effDom_g (j + 2)), Set.mem_ofPred_eq] at hv₂
    have h1 := hv₁ (S.x (j + 2)) (S.x_mem_effDom_g (j + 2))
    have h2 := hv₂ (S.x (j + 1)) (S.x_mem_effDom_g (j + 1))
    rw [show S.x (j + 1) - S.x (j + 2) = -d by dsimp [d]; abel, inner_neg_right] at h2
    have hmono : 0 ≤ ⟪w - S.γ (j + 1) • d, d⟫ := by
      rw [show w - S.γ (j + 1) • d = -(gradient f (S.x (j + 1)) + S.γ (j + 1) • d) -
        -(gradient f (S.x j) + S.γ j • (S.x (j + 1) - S.x j)) by dsimp [w]; abel, inner_sub_left]
      linarith
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real] at hmono
    have hgrad_lip : ‖gradient f (S.x j) - gradient f (S.x (j + 1))‖ ≤
        L * ‖S.x (j + 1) - S.x j‖ := by
      have h := hlip.dist_le_mul (S.x j) (hxB j) (S.x (j + 1)) (hxB (j + 1))
      rwa [Real.coe_toNNReal L hL_pos.le, dist_eq_norm, dist_eq_norm, norm_sub_rev (S.x j)] at h
    have hw_le : ‖w‖ ≤ (L + γBar) * ‖S.x (j + 1) - S.x j‖ := by
      have htri := norm_add_le (gradient f (S.x j) - gradient f (S.x (j + 1)))
        (S.γ j • (S.x (j + 1) - S.x j))
      rw [norm_smul, Real.norm_of_nonneg (S.γ_pos j).le] at htri
      dsimp [w]
      linarith [mul_le_mul_of_nonneg_right (hγBar j (hxB j)) (norm_nonneg (S.x (j + 1) - S.x j))]
    have hsq_le : S.γMin * ‖d‖ ^ 2 ≤ (L + γBar) * ‖S.x (j + 1) - S.x j‖ * ‖d‖ := by
      linarith [(le_abs_self _).trans (abs_real_inner_le_norm w d),
        mul_le_mul_of_nonneg_right (S.γMin_le_γ (j + 1)) (sq_nonneg ‖d‖),
        mul_le_mul_of_nonneg_right hw_le (norm_nonneg d)]
    by_cases hd0 : ‖d‖ = 0
    · rw [show ‖S.x (j + 2) - S.x (j + 1)‖ = 0 from hd0]; exact mul_nonneg hM_pos.le (norm_nonneg _)
    · have hlin := le_of_mul_le_mul_right
        (show (S.γMin * ‖d‖) * ‖d‖ ≤ ((L + γBar) * ‖S.x (j + 1) - S.x j‖) * ‖d‖ by
          linarith [show (S.γMin * ‖d‖) * ‖d‖ = S.γMin * ‖d‖ ^ 2 by ring])
        (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0))
      have hdiv : ‖d‖ ≤ ((L + γBar) / S.γMin) * ‖S.x (j + 1) - S.x j‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ S.hγMin]; linarith
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hpow (p t : ℕ) : ‖S.x (p + 1 + t) - S.x (p + t)‖ ≤ M ^ t * ‖S.x (p + 1) - S.x p‖ := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : ‖S.x (p + 1 + (t + 1)) - S.x (p + (t + 1))‖ ≤
          M * ‖S.x (p + 1 + t) - S.x (p + t)‖ := by
        simpa only [show p + 1 + (t + 1) = (p + t) + 2 by omega,
          show p + (t + 1) = (p + t) + 1 by omega,
          show p + 1 + t = (p + t) + 1 by omega] using hratio (p + t)
      calc _ ≤ M * (M ^ t * ‖S.x (p + 1) - S.x p‖) :=
            h1.trans (mul_le_mul_of_nonneg_left ih hM_pos.le)
        _ = M ^ (t + 1) * ‖S.x (p + 1) - S.x p‖ := by rw [pow_succ', mul_assoc]
  refine ⟨((S.m : ℝ) + 1) * M ^ S.m, by positivity, fun k hk ↦ ?_⟩
  let l : ℕ := S.maxIdx (k + 1)
  have hl_hi : l ≤ k + 1 := S.hmaxIdx_hi (k + 1)
  have hl_lo : k + 1 - min (k + 1) S.m ≤ l := S.hmaxIdx_lo (k + 1)
  let n : ℕ := k + 1 - l; have hn_le : n ≤ S.m := by dsimp [n]; omega
  have htele : ∀ r ≤ S.m, ‖S.x (l + r) - S.x l‖ ≤ (r : ℝ) * M ^ S.m * ‖S.x l - S.x (l - 1)‖ := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hstep_r : ‖S.x (l + r + 1) - S.x (l + r)‖ ≤ M ^ S.m * ‖S.x l - S.x (l - 1)‖ := by
        have h := hpow (l - 1) (r + 1)
        rw [show l - 1 + 1 + (r + 1) = l + r + 1 by omega, show l - 1 + (r + 1) = l + r by omega,
          show l - 1 + 1 = l by omega] at h
        exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 hr) (norm_nonneg _))
      have ih' := ih (Nat.le_of_succ_le hr)
      rw [← Nat.add_assoc]; push_cast
      linarith [norm_sub_le_norm_sub_add_norm_sub (S.x (l + r + 1)) (S.x (l + r)) (S.x l)]
  have hbound := htele n hn_le
  rw [show l + n = k + 1 by dsimp [n]; omega, norm_sub_rev] at hbound
  have hn_real : (n : ℝ) ≤ (S.m : ℝ) + 1 :=
    (show (n : ℝ) ≤ S.m by exact_mod_cast hn_le).trans (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn_real (pow_nonneg hM_pos.le S.m)) (norm_nonneg _))

/-- Local relative-error bound for the limiting subdifferential: given a local Lipschitz constant
`Lρ > 0` for `gradient f` and a stepsize bound `γBar` on
`Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0)`, there exists `K : ℕ`
such that for all `k ≥ K` with `S.x k ∈ Metric.closedBall xBar ρ`,
`extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
((γBar + Lρ) * ‖S.x (k + 1) - S.x k‖ : EReal)`. -/
theorem extInfDist_subdiff_le [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    (xBar : X) {ρ Lρ γBar : ℝ} (hρ : 0 < ρ) (hLρ : 0 < Lρ)
    (hlip : LipschitzOnWith Lρ.toNNReal (gradient f)
      (Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0)))
    (hγ_le : ∀ k, S.x k ∈ Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0) →
      S.γ k ≤ γBar) :
    ∃ K : ℕ, ∀ k ≥ K, S.x k ∈ Metric.closedBall xBar ρ →
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
        (((γBar + Lρ) * ‖S.x (k + 1) - S.x k‖ : ℝ) : EReal) := by
  obtain ⟨qStar, hqStar, _⟩ := S.exists_limit_q_maxIdx hAss
  obtain ⟨K, _, hK⟩ := S.exists_window_step_le_of_mem_ball hAss hCont hqStar xBar ρ 0 hρ
  refine ⟨K, fun k hk hxkB ↦ ?_⟩
  have hstep_le : ‖S.x (k + 1) - S.x k‖ ≤ ρ := (hK k hk hxkB k (Nat.sub_le _ _) le_rfl).1
  have hxk_C : S.x k ∈ Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0) :=
    ⟨Metric.closedBall_subset_closedBall (by linarith) hxkB, S.mem_sublevelSet k⟩
  have hxk1_C : S.x (k + 1) ∈
      Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0) :=
    ⟨by rw [mem_closedBall_iff_norm_sub_le] at hxkB ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub (S.x (k + 1)) (S.x k) xBar],
      S.mem_sublevelSet (k + 1)⟩
  refine (extInfDist_le_coe_norm_sub_of_mem (subproblem_residual_mem_innerLimitingSubdiff
    hAss.contDiff_f hAss.g_ne_bot (S.x_mem_effDom_g k) (S.x_min k))).trans
    (EReal.coe_le_coe_iff.2 ?_)
  rw [sub_zero]
  have hgrad_le : ‖gradient f (S.x (k + 1)) - gradient f (S.x k)‖ ≤
      Lρ * ‖S.x (k + 1) - S.x k‖ := by
    have h1 := hlip.dist_le_mul (S.x (k + 1)) hxk1_C (S.x k) hxk_C
    rwa [Real.coe_toNNReal Lρ hLρ.le, dist_eq_norm, dist_eq_norm] at h1
  have htri := norm_add_le (S.γ k • (S.x k - S.x (k + 1)))
    (gradient f (S.x (k + 1)) - gradient f (S.x k))
  rw [norm_smul, Real.norm_of_nonneg (S.γ_pos k).le, norm_sub_rev (S.x k)] at htri
  linarith [mul_le_mul_of_nonneg_right (hγ_le k hxk_C) (norm_nonneg (S.x (k + 1) - S.x k))]

end MaxNPGSeq

end MaxConvergence

end Papers.arxiv_2411_19256
