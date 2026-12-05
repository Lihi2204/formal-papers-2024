module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Mathlib.Probability.Kernel.Composition.Comp
public import Papers.arxiv_2403_18875.Semigroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Two-Dimensional Marginal Semigroup (Eq. (2.1)), Reachability Positivity, and Canonical Kernels

This module derives the two-dimensional marginal transition probabilities `eiTransitionProb` of
$(E_t, I_t)_{t \ge 0}$ from the honest minimal semigroup `eiyTransitionProb` of `Semigroup.lean`,
proves row normalization, Chapman–Kolmogorov, and the forward Kolmogorov ODE (Section 2.1,
Eq. (2.1)), establishes strict positivity along reachable trajectories, and lifts both
`eiyTransitionProb` and `eiTransitionProb` to canonical `ProbabilityTheory.Kernel` realizations
satisfying the Markov semigroup laws (Markov property, identity at $t = 0$, Chapman–Kolmogorov).

## Main declarations

* `Papers.«arxiv-2403.18875».eiTransitionProb`: two-dimensional marginal transition probability
  $p_{(e,i),(e',i')}(t) = \sum_{y=0}^\infty p_t((e,i,0), (e',i',y))$.
* `Papers.«arxiv-2403.18875».tsum_eiTransitionProb_eq_one` and
  `Papers.«arxiv-2403.18875».eiTransitionProb_add`: honesty and Chapman–Kolmogorov for
  $(E_t, I_t)_{t \ge 0}$.
* `Papers.«arxiv-2403.18875».isEIForwardKolmogorovSolution_eiTransitionProb`: Section 2.1,
  Eq. (2.1) forward Kolmogorov differential equation for $(E_t, I_t)_{t \ge 0}$.
* `Papers.«arxiv-2403.18875».eiyTransitionProb_exposed_to_isolated_pos` and
  `Papers.«arxiv-2403.18875».eiTransitionProb_to_one_zero_pos`: strict positivity along reachable
  trajectories for all $t > 0$ and $\alpha, \mu, \nu > 0$.
* `Papers.«arxiv-2403.18875».eiyKernel`, `Papers.«arxiv-2403.18875».eiKernel`,
  `Papers.«arxiv-2403.18875».isMarkovSemigroup_eiyKernel`, and
  `Papers.«arxiv-2403.18875».isMarkovSemigroup_eiKernel`: canonical `ProbabilityTheory.Kernel`
  realizations satisfying the Markov semigroup axioms.
-/

public section

namespace Papers.arxiv_2403_18875

open Filter MeasureTheory ProbabilityTheory Topology intervalIntegral

/-! ### Private Analysis Helpers -/

private theorem continuousOn_finset_sum_m {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t : ℝ ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) S)
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum_m {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun v ↦ ∑ i ∈ s, f i v) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_m {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ v in a..b, ∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum_m s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem continuousOn_primitive_Ici_m {g : ℝ → ℝ}
    (hg : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun t : ℝ ↦ ∫ v in (0 : ℝ)..t, g v) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t)
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v) (Set.uIcc 0 (t + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' (hg (t + 1) ht1) Set.left_mem_uIcc
  have hsub : Set.uIcc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [Set.uIcc_of_le ht1]
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun x ⟨hx1, (hx2 : 0 ≤ x)⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hcont t (Set.mem_uIcc_of_le ht (by linarith))).mono_of_mem_nhdsWithin hsub

private theorem hasDerivAt_primitive_pos {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    ((hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hg.continuousAt (Ici_mem_nhds ht))

private theorem hasDerivAt_exp_neg_mul_m (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(c * u))) (-c * Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(c * u)) (-c) t := by
    simpa [Pi.neg_apply, mul_one] using ((hasDerivAt_id t).const_mul c).fun_neg
  simpa [mul_comm] using h1.exp

/-! ### Two-Dimensional Marginal `eiTransitionProb` -/

/-- Two-dimensional marginal transition probability
$p_{(e,i),(e',i')}(t) = \sum_{y=0}^\infty p_t((e, i, 0), (e', i', y))$ of $(E_t, I_t)_{t \ge 0}$. -/
noncomputable def eiTransitionProb (lam mu alpha nu t : ℝ) (s s' : ℕ × ℕ) : ℝ :=
  ∑' y : ℕ, eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y)

theorem eiTransitionProb_def (lam mu alpha nu t : ℝ) (s s' : ℕ × ℕ) :
    eiTransitionProb lam mu alpha nu t s s' =
      ∑' y : ℕ, eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y) := by rfl

theorem summable_eiyTransitionProb_isolated {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ) :
    Summable (fun y : ℕ ↦ eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y)) :=
  (summable_eiyTransitionProb hlam hmu halpha hnu ht (s.1, s.2, 0)).comp_injective
    fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact h.2.2

theorem eiTransitionProb_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ) :
    0 ≤ eiTransitionProb lam mu alpha nu t s s' :=
  tsum_nonneg fun y ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu ht (s.1, s.2, 0) (s'.1, s'.2, y)

theorem eiyTransitionProb_le_eiTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ) (y : ℕ) :
    eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y) ≤
      eiTransitionProb lam mu alpha nu t s s' :=
  (summable_eiyTransitionProb_isolated hlam hmu halpha hnu ht s s').le_tsum y
    fun m _ ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu ht (s.1, s.2, 0) (s'.1, s'.2, m)

@[simp]
theorem eiTransitionProb_zero (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ) :
    eiTransitionProb lam mu alpha nu 0 s s' = if s' = s then 1 else 0 := by
  rw [eiTransitionProb_def, tsum_eq_single 0]
  · rw [eiyTransitionProb_zero]
    rcases s with ⟨e, i⟩; rcases s' with ⟨e', i'⟩
    simp
  · intro y hy
    rw [eiyTransitionProb_zero]
    simp [hy]

theorem summable_and_tsum_eiTransitionProb_eq_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ) :
    Summable (fun s' : ℕ × ℕ ↦ eiTransitionProb lam mu alpha nu t s s') ∧
      ∑' s' : ℕ × ℕ, eiTransitionProb lam mu alpha nu t s s' = 1 := by
  let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ := Equiv.prodAssoc ℕ ℕ ℕ
  have hsum_e : Summable (fun p : (ℕ × ℕ) × ℕ ↦
      eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p)) :=
    (summable_eiyTransitionProb hlam hmu halpha hnu ht (s.1, s.2, 0)).comp_injective e.injective
  have hnonneg_ei : ∀ s' : ℕ × ℕ, 0 ≤ eiTransitionProb lam mu alpha nu t s s' :=
    fun s' ↦ eiTransitionProb_nonneg hlam hmu halpha hnu ht s s'
  have hfin : ∀ F : Finset (ℕ × ℕ),
      ∑ s' ∈ F, eiTransitionProb lam mu alpha nu t s s' ≤ 1 := by
    intro F
    have hprod_sum : Summable (fun p : (ℕ × ℕ) × ℕ ↦
        if p.1 ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p) else 0) :=
      hsum_e.of_nonneg_of_le
        (fun p ↦ by split_ifs <;> [exact eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _;
          exact le_rfl])
        (fun p ↦ by split_ifs <;> [exact le_rfl;
          exact eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _])
    have htsum_eq : ∑ s' ∈ F, eiTransitionProb lam mu alpha nu t s s' =
        ∑' p : (ℕ × ℕ) × ℕ,
          if p.1 ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p) else 0 := by
      have hf : ∀ s' ∈ F, Summable (fun y : ℕ ↦
          eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y))) :=
        fun s' _ ↦ summable_eiyTransitionProb_isolated hlam hmu halpha hnu ht s s'
      have h_lhs : ∑ s' ∈ F, eiTransitionProb lam mu alpha nu t s s' =
          ∑' y : ℕ, ∑ s' ∈ F, eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y)) := by
        simp_rw [eiTransitionProb_def]
        exact (Summable.tsum_finsetSum hf).symm
      rw [h_lhs]
      have h_inner : ∀ y : ℕ, (∑ s' ∈ F,
          eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y))) =
          ∑' s' : ℕ × ℕ,
            if s' ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y))
            else 0 := fun y ↦ by
        rw [tsum_eq_sum (s := F)]
        · refine Finset.sum_congr rfl fun s' hs' ↦ by simp [hs']
        · intro s' hs'; simp [hs']
      have h_swap : (∑' y : ℕ, ∑' s' : ℕ × ℕ,
          if s' ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y)) else 0) =
          ∑' s' : ℕ × ℕ, ∑' y : ℕ,
            if s' ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y)) else 0 :=
        Summable.tsum_comm (hprod_sum.comp_injective fun p q h ↦ by
          rcases p with ⟨y₁, s₁⟩; rcases q with ⟨y₂, s₂⟩
          simp only [Prod.mk.injEq] at h; simp [h.1, h.2])
      have h_prod : (∑' p : (ℕ × ℕ) × ℕ,
          if p.1 ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p) else 0) =
          ∑' s' : ℕ × ℕ, ∑' y : ℕ,
            if s' ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e (s', y)) else 0 :=
        hprod_sum.tsum_prod' fun s' ↦ by
          by_cases hs' : s' ∈ F
          · simp only [hs', ↓reduceIte]
            exact summable_eiyTransitionProb_isolated hlam hmu halpha hnu ht s s'
          · simp [hs', summable_zero]
      rw [h_prod]
      conv_lhs =>
        arg 1; ext y
        rw [h_inner y]
      exact h_swap
    rw [htsum_eq]
    calc
      ∑' p : (ℕ × ℕ) × ℕ,
          (if p.1 ∈ F then eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p) else 0)
          ≤ ∑' p : (ℕ × ℕ) × ℕ, eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p) :=
        hprod_sum.tsum_le_tsum
          (fun p ↦ by split_ifs <;> [exact le_rfl;
            exact eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _]) hsum_e
      _ = ∑' r : ℕ × ℕ × ℕ, eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) r :=
        e.tsum_eq _
      _ = 1 := tsum_eiyTransitionProb_eq_one hlam hmu halpha hnu ht (s.1, s.2, 0)
  have hsum_ei : Summable (fun s' : ℕ × ℕ ↦ eiTransitionProb lam mu alpha nu t s s') :=
    summable_of_sum_le hnonneg_ei hfin
  have htsum : ∑' s' : ℕ × ℕ, eiTransitionProb lam mu alpha nu t s s' = 1 := by
    have hprod_eq : ∑' p : (ℕ × ℕ) × ℕ, eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (e p) =
        ∑' s' : ℕ × ℕ, eiTransitionProb lam mu alpha nu t s s' :=
      hsum_e.tsum_prod' fun s' ↦ summable_eiyTransitionProb_isolated hlam hmu halpha hnu ht s s'
    rw [← hprod_eq, e.tsum_eq _, tsum_eiyTransitionProb_eq_one hlam hmu halpha hnu ht (s.1, s.2, 0)]
  exact ⟨hsum_ei, htsum⟩

theorem summable_eiTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ) :
    Summable (fun s' : ℕ × ℕ ↦ eiTransitionProb lam mu alpha nu t s s') :=
  (summable_and_tsum_eiTransitionProb_eq_one hlam hmu halpha hnu ht s).1

theorem tsum_eiTransitionProb_eq_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ) :
    ∑' s' : ℕ × ℕ, eiTransitionProb lam mu alpha nu t s s' = 1 :=
  (summable_and_tsum_eiTransitionProb_eq_one hlam hmu halpha hnu ht s).2

theorem eiTransitionProb_le_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ) :
    eiTransitionProb lam mu alpha nu t s s' ≤ 1 := by
  rw [← tsum_eiTransitionProb_eq_one hlam hmu halpha hnu ht s]
  exact (summable_eiTransitionProb hlam hmu halpha hnu ht s).le_tsum s'
    fun r _ ↦ eiTransitionProb_nonneg hlam hmu halpha hnu ht s r

/-- Chapman–Kolmogorov semigroup identity for the 2D marginal `eiTransitionProb`. -/
theorem eiTransitionProb_add {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (x z : ℕ × ℕ) :
    eiTransitionProb lam mu alpha nu (t + u) x z =
      ∑' y : ℕ × ℕ,
        eiTransitionProb lam mu alpha nu t x y * eiTransitionProb lam mu alpha nu u y z := by
  have henn : ENNReal.ofReal (eiTransitionProb lam mu alpha nu (t + u) x z) =
      ∑' y : ℕ × ℕ,
        ENNReal.ofReal (eiTransitionProb lam mu alpha nu t x y *
          eiTransitionProb lam mu alpha nu u y z) := by
    rw [eiTransitionProb_def, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu (add_nonneg ht hu) _ _)
      (summable_eiyTransitionProb_isolated hlam hmu halpha hnu (add_nonneg ht hu) x z)]
    have hstep : ∀ m : ℕ,
        ENNReal.ofReal (eiyTransitionProb lam mu alpha nu (t + u) (x.1, x.2, 0) (z.1, z.2, m)) =
          ∑' r : ℕ × ℕ, ∑' k : ℕ,
            ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t (x.1, x.2, 0) (r.1, r.2, k)) *
              ENNReal.ofReal (eiyTransitionProb lam mu alpha nu u (r.1, r.2, k) (z.1, z.2, m)) := by
      intro m
      rw [eiyTransitionProb_add hlam hmu halpha hnu ht hu]
      have hsum_ck : Summable (fun p : ℕ × ℕ × ℕ ↦
          eiyTransitionProb lam mu alpha nu t (x.1, x.2, 0) p *
            eiyTransitionProb lam mu alpha nu u p (z.1, z.2, m)) :=
        Summable.of_nonneg_of_le
          (fun p ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _)
            (eiyTransitionProb_nonneg hlam hmu halpha hnu hu _ _))
          (fun p ↦ mul_le_of_le_one_right (eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _)
            (eiyTransitionProb_le_one hlam hmu halpha hnu hu _ _))
          (summable_eiyTransitionProb hlam hmu halpha hnu ht _)
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun p ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _)
          (eiyTransitionProb_nonneg hlam hmu halpha hnu hu _ _)) hsum_ck]
      let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ := Equiv.prodAssoc ℕ ℕ ℕ
      rw [← e.tsum_eq, tsum_prod']
      refine tsum_congr fun r ↦ tsum_congr fun k ↦ ?_
      exact ENNReal.ofReal_mul (eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _)
    simp_rw [hstep]
    rw [tsum_comm]
    refine tsum_congr fun r ↦ ?_
    rw [tsum_comm]
    have hsplit_nat : ∀ (k : ℕ) (g : ℕ → ENNReal),
        ∑' m : ℕ, g m = ∑ m ∈ Finset.range k, g m + ∑' d : ℕ, g (d + k) := by
      intro k
      induction k with
      | zero => intro g; simp
      | succ k ih =>
        intro g
        rw [ih g, Finset.sum_range_succ, add_assoc]
        congr 1
        have hz : (∑' d : ℕ, g (d + k)) = g (0 + k) + ∑' d : ℕ, g ((d + 1) + k) :=
          tsum_eq_zero_add' CompleteLattice.summable
        simpa [zero_add, add_assoc, add_comm, add_left_comm] using hz
    have hshift : ∀ k : ℕ,
        (∑' m : ℕ,
          ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t (x.1, x.2, 0) (r.1, r.2, k)) *
            ENNReal.ofReal (eiyTransitionProb lam mu alpha nu u (r.1, r.2, k) (z.1, z.2, m))) =
        ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t (x.1, x.2, 0) (r.1, r.2, k)) *
          (∑' d : ℕ, ENNReal.ofReal
            (eiyTransitionProb lam mu alpha nu u (r.1, r.2, 0) (z.1, z.2, d))) := by
      intro k
      rw [ENNReal.tsum_mul_left]
      congr 1
      let g : ℕ → ENNReal := fun m ↦
        ENNReal.ofReal (eiyTransitionProb lam mu alpha nu u (r.1, r.2, k) (z.1, z.2, m))
      have hsplit : ∑' m : ℕ, g m = ∑ m ∈ Finset.range k, g m + ∑' d : ℕ, g (d + k) :=
        hsplit_nat k g
      have hzero : ∑ m ∈ Finset.range k, g m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          dsimp only [g]
          rw [eiyTransitionProb_eq_zero_of_isolated_gt lam mu alpha nu u (Finset.mem_range.mp hm),
            ENNReal.ofReal_zero]
      rw [show (∑' m : ℕ, ENNReal.ofReal
          (eiyTransitionProb lam mu alpha nu u (r.1, r.2, k) (z.1, z.2, m))) = ∑' m : ℕ, g m
        from rfl, hsplit, hzero, zero_add]
      refine tsum_congr fun d ↦ ?_
      have hs := eiyTransitionProb_add_isolated lam mu alpha nu u r.1 r.2 0 z.1 z.2 d k
      simp only [zero_add] at hs
      simp only [g, hs]
    simp_rw [hshift]
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu ht _ _)
        (summable_eiyTransitionProb_isolated hlam hmu halpha hnu ht x r),
      ← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hu _ _)
        (summable_eiyTransitionProb_isolated hlam hmu halpha hnu hu r z),
      ← eiTransitionProb_def, ← eiTransitionProb_def,
      ← ENNReal.ofReal_mul (eiTransitionProb_nonneg hlam hmu halpha hnu ht x r)]
  have hsum_rhs : Summable (fun y : ℕ × ℕ ↦
      eiTransitionProb lam mu alpha nu t x y * eiTransitionProb lam mu alpha nu u y z) :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (eiTransitionProb_nonneg hlam hmu halpha hnu ht x y)
        (eiTransitionProb_nonneg hlam hmu halpha hnu hu y z))
      (fun y ↦ mul_le_of_le_one_right (eiTransitionProb_nonneg hlam hmu halpha hnu ht x y)
        (eiTransitionProb_le_one hlam hmu halpha hnu hu y z))
      (summable_eiTransitionProb hlam hmu halpha hnu ht x)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ mul_nonneg (eiTransitionProb_nonneg hlam hmu halpha hnu ht x y)
      (eiTransitionProb_nonneg hlam hmu halpha hnu hu y z)) hsum_rhs] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (eiTransitionProb_nonneg hlam hmu halpha hnu (add_nonneg ht hu) x z)
    (tsum_nonneg fun y ↦ mul_nonneg (eiTransitionProb_nonneg hlam hmu halpha hnu ht x y)
      (eiTransitionProb_nonneg hlam hmu halpha hnu hu y z))).mp henn

/-! ### Forward Kolmogorov Differential Equation (Section 2.1, Eq. (2.1)) -/

private theorem sum_eiyInSupport_mul_offRate_eq (lam mu alpha nu : ℝ)
    (p : (ℕ × ℕ × ℕ) → ℝ) (e' i' y : ℕ) :
    ∑ r ∈ eiyInSupport (e', i', y), p r * eiyOffRate lam mu alpha nu r (e', i', y) =
      (if 0 < e' then (lam * (i' : ℝ) + nu) * p (e' - 1, i', y) else 0) +
        (if 0 < i' then alpha * ((e' + 1 : ℕ) : ℝ) * p (e' + 1, i' - 1, y) else 0) +
        (if 0 < y then mu * ((i' + 1 : ℕ) : ℝ) * p (e', i' + 1, y - 1) else 0) := by
  have h1 : ∀ a b c : ℕ, eiyOffRate lam mu alpha nu (a, b, c) (e', i', y) =
      if (a, b, c) = (e', i', y) then 0
      else eiyRateMatrix lam mu alpha nu (a, b, c) (e', i', y) := fun a b c ↦ by
    rw [eiyOffRate_def]; simp only [eq_comm]
  rcases e' with _ | e' <;> rcases i' with _ | i' <;> rcases y with _ | y
  · rw [eiyInSupport_def]
    have hdup : ({(0, 0, 0), (0 - 1, 0, 0), (0 + 1, 0 - 1, 0), (0, 0 + 1, 0 - 1)} :
        Finset (ℕ × ℕ × ℕ)) = {(0, 0, 0), (1, 0, 0), (0, 1, 0)} := by ext x; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [h1, eiyRateMatrix_def]
  · rw [eiyInSupport_def]
    have hdup : ({(0, 0, y + 1), (0 - 1, 0, y + 1), (0 + 1, 0 - 1, y + 1),
        (0, 0 + 1, y + 1 - 1)} : Finset (ℕ × ℕ × ℕ)) =
        {(0, 0, y + 1), (1, 0, y + 1), (0, 1, y)} := by ext x; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, lt_self_iff_false,
      Nat.add_sub_cancel]
    have h10 : eiyRateMatrix lam mu alpha nu (1, 0, y + 1) (0, 0, y + 1) = 0 := by
      rw [eiyRateMatrix_def]; simp
    have h01 : eiyRateMatrix lam mu alpha nu (0, 1, y) (0, 0, y + 1) = mu * ((0 + 1 : ℕ) : ℝ) :=
      eiyRateMatrix_isolate_succ lam mu alpha nu 0 0 y
    simp only [Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, h10, mul_zero, zero_add,
      and_false, h01]
    ring
  · rw [eiyInSupport_def]
    have hdup : ({(0, i' + 1, 0), (0 - 1, i' + 1, 0), (0 + 1, i' + 1 - 1, 0),
        (0, i' + 1 + 1, 0 - 1)} : Finset (ℕ × ℕ × ℕ)) =
        {(0, i' + 1, 0), (1, i', 0), (0, i' + 2, 0)} := by ext x; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, lt_self_iff_false,
      Nat.add_sub_cancel]
    have h1i : eiyRateMatrix lam mu alpha nu (1, i', 0) (0, i' + 1, 0) =
        alpha * ((0 + 1 : ℕ) : ℝ) := eiyRateMatrix_incubate_succ lam mu alpha nu 0 i' 0
    have h02 : eiyRateMatrix lam mu alpha nu (0, i' + 2, 0) (0, i' + 1, 0) = 0 := by
      rw [eiyRateMatrix_def]; simp
    simp only [Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, h1i, Nat.succ_ne_self,
      and_false, h02, mul_zero, add_zero]
    ring
  · rw [eiyInSupport_def]
    have hdup : ({(0, i' + 1, y + 1), (0 - 1, i' + 1, y + 1), (0 + 1, i' + 1 - 1, y + 1),
        (0, i' + 1 + 1, y + 1 - 1)} : Finset (ℕ × ℕ × ℕ)) =
        {(0, i' + 1, y + 1), (1, i', y + 1), (0, i' + 2, y)} := by ext x; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, lt_self_iff_false,
      Nat.add_sub_cancel]
    have h1i : eiyRateMatrix lam mu alpha nu (1, i', y + 1) (0, i' + 1, y + 1) =
        alpha * ((0 + 1 : ℕ) : ℝ) := eiyRateMatrix_incubate_succ lam mu alpha nu 0 i' (y + 1)
    have h02 : eiyRateMatrix lam mu alpha nu (0, i' + 2, y) (0, i' + 1, y + 1) =
        mu * ((i' + 2 : ℕ) : ℝ) := eiyRateMatrix_isolate_succ lam mu alpha nu 0 (i' + 1) y
    simp only [Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, h1i, Nat.succ_ne_self,
      and_false, h02]
    ring
  · rw [eiyInSupport_def]
    have hdup : ({(e' + 1, 0, 0), (e' + 1 - 1, 0, 0), (e' + 1 + 1, 0 - 1, 0),
        (e' + 1, 0 + 1, 0 - 1)} : Finset (ℕ × ℕ × ℕ)) =
        {(e' + 1, 0, 0), (e', 0, 0), (e' + 2, 0, 0), (e' + 1, 1, 0)} := by
      ext ⟨a, b, c⟩; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, lt_self_iff_false,
      Nat.add_sub_cancel]
    have hle : eiyRateMatrix lam mu alpha nu (e', 0, 0) (e' + 1, 0, 0) = lam * (0 : ℝ) + nu := by
      simp [eiyRateMatrix_expose]
    have h2 : eiyRateMatrix lam mu alpha nu (e' + 2, 0, 0) (e' + 1, 0, 0) = 0 :=
      eiyRateMatrix_eq_zero_of_other lam mu alpha nu (e' + 2) 0 0 (e' + 1, 0, 0)
        (by simp) (by simp) (by simp) (by simp)
    have h3 : eiyRateMatrix lam mu alpha nu (e' + 1, 1, 0) (e' + 1, 0, 0) = 0 :=
      eiyRateMatrix_eq_zero_of_other lam mu alpha nu (e' + 1) 1 0 (e' + 1, 0, 0)
        (by simp) (by simp) (by simp) (by simp)
    have hne1 : (e', 0, 0) ≠ (e' + 1, 0, 0) := by simp
    have hne2 : (e' + 2, 0, 0) ≠ (e' + 1, 0, 0) := by simp
    have hne3 : (e' + 1, 1, 0) ≠ (e' + 1, 0, 0) := by simp
    simp only [hne1, hne2, hne3, ↓reduceIte, hle, h2, h3, mul_zero, add_zero]
    ring
  · rw [eiyInSupport_def]
    have hdup : ({(e' + 1, 0, y + 1), (e' + 1 - 1, 0, y + 1), (e' + 1 + 1, 0 - 1, y + 1),
        (e' + 1, 0 + 1, y + 1 - 1)} : Finset (ℕ × ℕ × ℕ)) =
        {(e' + 1, 0, y + 1), (e', 0, y + 1), (e' + 2, 0, y + 1), (e' + 1, 1, y)} := by
      ext ⟨a, b, c⟩; simp
    rw [hdup, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, lt_self_iff_false,
      Nat.add_sub_cancel]
    have hle : eiyRateMatrix lam mu alpha nu (e', 0, y + 1) (e' + 1, 0, y + 1) =
        lam * (0 : ℝ) + nu := by
      simp [eiyRateMatrix_expose]
    have h2 : eiyRateMatrix lam mu alpha nu (e' + 2, 0, y + 1) (e' + 1, 0, y + 1) = 0 :=
      eiyRateMatrix_eq_zero_of_other lam mu alpha nu (e' + 2) 0 (y + 1) (e' + 1, 0, y + 1)
        (by simp) (by simp) (by simp) (by simp)
    have h3 : eiyRateMatrix lam mu alpha nu (e' + 1, 1, y) (e' + 1, 0, y + 1) =
        mu * ((0 + 1 : ℕ) : ℝ) := eiyRateMatrix_isolate_succ lam mu alpha nu (e' + 1) 0 y
    have hne1 : (e', 0, y + 1) ≠ (e' + 1, 0, y + 1) := by simp
    have hne2 : (e' + 2, 0, y + 1) ≠ (e' + 1, 0, y + 1) := by simp
    have hne3 : (e' + 1, 1, y) ≠ (e' + 1, 0, y + 1) := by simp
    simp only [hne1, hne2, hne3, ↓reduceIte, hle, h2, h3, mul_zero]
    ring
  · rw [eiyInSupport_def]
    simp only [Nat.add_sub_cancel, Nat.zero_sub]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, lt_self_iff_false, add_zero]
    have hle : eiyRateMatrix lam mu alpha nu (e', i' + 1, 0) (e' + 1, i' + 1, 0) =
        lam * ((i' + 1 : ℕ) : ℝ) + nu := eiyRateMatrix_expose lam mu alpha nu e' (i' + 1) 0
    have h2 : eiyRateMatrix lam mu alpha nu (e' + 2, i', 0) (e' + 1, i' + 1, 0) =
        alpha * ((e' + 2 : ℕ) : ℝ) := eiyRateMatrix_incubate_succ lam mu alpha nu (e' + 1) i' 0
    have h3 : eiyRateMatrix lam mu alpha nu (e' + 1, i' + 2, 0) (e' + 1, i' + 1, 0) = 0 :=
      eiyRateMatrix_eq_zero_of_other lam mu alpha nu (e' + 1) (i' + 2) 0 (e' + 1, i' + 1, 0)
        (by simp) (by simp) (by simp) (by simp)
    have hne1 : (e', i' + 1, 0) ≠ (e' + 1, i' + 1, 0) := by simp
    have hne2 : (e' + 2, i', 0) ≠ (e' + 1, i' + 1, 0) := by simp
    have hne3 : (e' + 1, i' + 2, 0) ≠ (e' + 1, i' + 1, 0) := by simp
    simp only [hne1, hne2, hne3, ↓reduceIte, hle, h2, h3, mul_zero, add_zero]
    ring
  · rw [eiyInSupport_def]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    simp only [h1, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ]
    have hle : eiyRateMatrix lam mu alpha nu (e', i' + 1, y + 1) (e' + 1, i' + 1, y + 1) =
        lam * ((i' + 1 : ℕ) : ℝ) + nu := eiyRateMatrix_expose lam mu alpha nu e' (i' + 1) (y + 1)
    have h2 : eiyRateMatrix lam mu alpha nu (e' + 2, i', y + 1) (e' + 1, i' + 1, y + 1) =
        alpha * ((e' + 2 : ℕ) : ℝ) :=
      eiyRateMatrix_incubate_succ lam mu alpha nu (e' + 1) i' (y + 1)
    have h3 : eiyRateMatrix lam mu alpha nu (e' + 1, i' + 2, y) (e' + 1, i' + 1, y + 1) =
        mu * ((i' + 2 : ℕ) : ℝ) :=
      eiyRateMatrix_isolate_succ lam mu alpha nu (e' + 1) (i' + 1) y
    have hne1 : (e', i' + 1, y + 1) ≠ (e' + 1, i' + 1, y + 1) := by simp
    have hne2 : (e' + 2, i', y + 1) ≠ (e' + 1, i' + 1, y + 1) := by simp
    have hne3 : (e' + 1, i' + 2, y) ≠ (e' + 1, i' + 1, y + 1) := by simp
    simp only [hne1, hne2, hne3, ↓reduceIte, hle, h2, h3]
    ring

private noncomputable def eiForwardIntegrand (lam mu alpha nu : ℝ)
    (s s' : ℕ × ℕ) (v : ℝ) : ℝ :=
  Real.exp (eiyExitRate lam mu alpha nu (s'.1, s'.2, 0) * v) *
    ((if 0 < s'.1 then
        (lam * (s'.2 : ℝ) + nu) * eiTransitionProb lam mu alpha nu v s (s'.1 - 1, s'.2)
      else 0) +
     (if 0 < s'.2 then
        alpha * ((s'.1 + 1 : ℕ) : ℝ) *
          eiTransitionProb lam mu alpha nu v s (s'.1 + 1, s'.2 - 1)
      else 0) +
     mu * ((s'.2 + 1 : ℕ) : ℝ) * eiTransitionProb lam mu alpha nu v s (s'.1, s'.2 + 1))

private theorem eiTransitionProb_forward_integral {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ) :
    eiTransitionProb lam mu alpha nu t s s' =
      (if s' = s then Real.exp (-(eiyExitRate lam mu alpha nu (s'.1, s'.2, 0) * t)) else 0) +
        Real.exp (-(eiyExitRate lam mu alpha nu (s'.1, s'.2, 0) * t)) *
          ∫ v in (0 : ℝ)..t, eiForwardIntegrand lam mu alpha nu s s' v := by
  set q' := eiyExitRate lam mu alpha nu (s'.1, s'.2, 0)
  have hq' : 0 ≤ q' := eiyExitRate_nonneg hlam hmu halpha hnu (s'.1, s'.2, 0)
  set fpart : ℕ → ℝ → ℝ := fun N v ↦ Real.exp (q' * v) *
    ((if 0 < s'.1 then (lam * (s'.2 : ℝ) + nu) *
        ∑ y ∈ Finset.range (N + 1),
          eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1 - 1, s'.2, y) else 0) +
     (if 0 < s'.2 then alpha * ((s'.1 + 1 : ℕ) : ℝ) *
        ∑ y ∈ Finset.range (N + 1),
          eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1 + 1, s'.2 - 1, y) else 0) +
     mu * ((s'.2 + 1 : ℕ) : ℝ) *
        ∑ y ∈ Finset.range N, eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1, s'.2 + 1, y))
  have hpart_eq : ∀ N : ℕ,
      ∑ y ∈ Finset.range (N + 1),
        eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y) =
        (if s' = s then Real.exp (-(q' * t)) else 0) +
          Real.exp (-(q' * t)) * ∫ v in (0 : ℝ)..t, fpart N v := by
    intro N
    have hq_y : ∀ y : ℕ, eiyExitRate lam mu alpha nu (s'.1, s'.2, y) = q' := fun y ↦ by
      simp [q', eiyExitRate_apply]
    simp_rw [eiyTransitionProb_forward_integral hlam hmu halpha hnu ht, hq_y,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · simp only [eiyJumpProb_zero]
        by_cases h : s' = s
        · subst h; simp [q', eiyExitRate_apply]
        · have hne : (s'.1, s'.2, 0) ≠ (s.1, s.2, 0) := by
            intro eq; simp only [Prod.mk.injEq] at eq
            exact h (Prod.ext eq.1 eq.2.1)
          simp [h, hne]
      · intro y _ hy; simp [eiyJumpProb_zero, hy]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    · rw [← Finset.mul_sum]
      congr 1
      have hint : ∀ y ∈ Finset.range (N + 1), IntervalIntegrable (fun v ↦ Real.exp (q' * v) *
          ∑ r ∈ eiyInSupport (s'.1, s'.2, y),
            eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) r *
              eiyOffRate lam mu alpha nu r (s'.1, s'.2, y)) volume 0 t := fun y _ ↦
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (continuousOn_finset_sum_m _ fun r _ ↦
            (continuousOn_eiyTransitionProb hlam hmu halpha hnu _ r).mul
              continuousOn_const)).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      rw [← intervalIntegral_finset_sum_m (Finset.range (N + 1)) hint]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      dsimp only [fpart]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [sum_eiyInSupport_mul_offRate_eq, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · split_ifs
          · rw [← Finset.mul_sum]
          · simp
        · split_ifs
          · rw [← Finset.mul_sum]
          · simp
      · rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
        rw [← Finset.mul_sum]
  set flim : ℝ → ℝ := eiForwardIntegrand lam mu alpha nu s s'
  set C := Real.exp (q' * t) * ((lam * (s'.2 : ℝ) + nu) + alpha * ((s'.1 + 1 : ℕ) : ℝ) +
    mu * ((s'.2 + 1 : ℕ) : ℝ))
  have hint_tend : Tendsto (fun N ↦ ∫ v in (0 : ℝ)..t, fpart N v) atTop
      (𝓝 (∫ v in (0 : ℝ)..t, flim v)) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun N ↦ ?_) (integrable_const C) (fun N ↦ ?_) ?_
    · have hc : ContinuousOn (fpart N) (Set.Ici 0) := by
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
        refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
        · split_ifs
          · exact continuousOn_const.mul (continuousOn_finset_sum_m _ fun y _ ↦
              continuousOn_eiyTransitionProb hlam hmu halpha hnu _ _)
          · exact continuousOn_const
        · split_ifs
          · exact continuousOn_const.mul (continuousOn_finset_sum_m _ fun y _ ↦
              continuousOn_eiyTransitionProb hlam hmu halpha hnu _ _)
          · exact continuousOn_const
        · exact continuousOn_const.mul (continuousOn_finset_sum_m _ fun y _ ↦
            continuousOn_eiyTransitionProb hlam hmu halpha hnu _ _)
      exact (hc.mono fun _ (hx : _ ∈ Set.Ioc 0 t) ↦ hx.1.le).aestronglyMeasurable
        measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ ?_)
      have hv0 : 0 ≤ v := hv.1.le
      have hsub_le : ∀ a b M : ℕ,
          ∑ y ∈ Finset.range M,
            eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (a, b, y) ≤ 1 := fun a b M ↦
        ((summable_eiyTransitionProb_isolated hlam hmu halpha hnu hv0 s (a, b)).sum_le_tsum _
          (fun y _ ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hv0 _ _)).trans
          (eiTransitionProb_le_one hlam hmu halpha hnu hv0 s (a, b))
      have hsub_nn : ∀ a b M : ℕ,
          0 ≤ ∑ y ∈ Finset.range M,
            eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (a, b, y) := fun a b M ↦
        Finset.sum_nonneg fun y _ ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hv0 _ _
      have h1_nn : 0 ≤ lam * (s'.2 : ℝ) + nu := by positivity
      have h2_nn : 0 ≤ alpha * ((s'.1 + 1 : ℕ) : ℝ) := by positivity
      have h3_nn : 0 ≤ mu * ((s'.2 + 1 : ℕ) : ℝ) := by positivity
      have hterm1 : 0 ≤ (if 0 < s'.1 then (lam * (s'.2 : ℝ) + nu) *
          ∑ y ∈ Finset.range (N + 1),
            eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1 - 1, s'.2, y) else 0) ∧
          (if 0 < s'.1 then (lam * (s'.2 : ℝ) + nu) *
            ∑ y ∈ Finset.range (N + 1),
              eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1 - 1, s'.2, y) else 0) ≤
            lam * (s'.2 : ℝ) + nu := by
        split_ifs
        · exact ⟨mul_nonneg h1_nn (hsub_nn _ _ _),
            mul_le_of_le_one_right h1_nn (hsub_le _ _ _)⟩
        · exact ⟨le_rfl, h1_nn⟩
      have hterm2 : 0 ≤ (if 0 < s'.2 then alpha * ((s'.1 + 1 : ℕ) : ℝ) *
          ∑ y ∈ Finset.range (N + 1),
            eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1 + 1, s'.2 - 1, y) else 0) ∧
          (if 0 < s'.2 then alpha * ((s'.1 + 1 : ℕ) : ℝ) *
            ∑ y ∈ Finset.range (N + 1),
              eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1 + 1, s'.2 - 1, y) else 0) ≤
            alpha * ((s'.1 + 1 : ℕ) : ℝ) := by
        split_ifs
        · exact ⟨mul_nonneg h2_nn (hsub_nn _ _ _),
            mul_le_of_le_one_right h2_nn (hsub_le _ _ _)⟩
        · exact ⟨le_rfl, h2_nn⟩
      have hterm3 : 0 ≤ mu * ((s'.2 + 1 : ℕ) : ℝ) *
          ∑ y ∈ Finset.range N,
            eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1, s'.2 + 1, y) ∧
          mu * ((s'.2 + 1 : ℕ) : ℝ) *
            ∑ y ∈ Finset.range N,
              eiyTransitionProb lam mu alpha nu v (s.1, s.2, 0) (s'.1, s'.2 + 1, y) ≤
            mu * ((s'.2 + 1 : ℕ) : ℝ) :=
        ⟨mul_nonneg h3_nn (hsub_nn _ _ _), mul_le_of_le_one_right h3_nn (hsub_le _ _ _)⟩
      have hfnn : 0 ≤ fpart N v := mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
      rw [Real.norm_of_nonneg hfnn]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hq'))
        (by linarith) (by linarith) (le_of_lt (Real.exp_pos _))
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ ?_)
      have hv0 : 0 ≤ v := hv.1.le
      refine tendsto_const_nhds.mul (Tendsto.add (Tendsto.add ?_ ?_) ?_)
      · split_ifs
        · exact tendsto_const_nhds.mul
            (((summable_eiyTransitionProb_isolated hlam hmu halpha hnu hv0 s
              _).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
        · exact tendsto_const_nhds
      · split_ifs
        · exact tendsto_const_nhds.mul
            (((summable_eiyTransitionProb_isolated hlam hmu halpha hnu hv0 s
              _).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
        · exact tendsto_const_nhds
      · exact tendsto_const_nhds.mul
          (summable_eiyTransitionProb_isolated hlam hmu halpha hnu hv0 s _).hasSum.tendsto_sum_nat
  have hlhs : Tendsto (fun N ↦ ∑ y ∈ Finset.range (N + 1),
      eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y)) atTop
      (𝓝 (eiTransitionProb lam mu alpha nu t s s')) := by
    have h :=
      ((summable_eiyTransitionProb_isolated hlam hmu halpha hnu ht s
        s').hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← eiTransitionProb_def] using h
  have hrhs := (tendsto_const_nhds (x := if s' = s then Real.exp (-(q' * t)) else 0)).add
    ((tendsto_const_nhds (x := Real.exp (-(q' * t)))).mul hint_tend)
  have heq : (fun N ↦ ∑ y ∈ Finset.range (N + 1),
      eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) (s'.1, s'.2, y)) =
      fun N ↦ (if s' = s then Real.exp (-(q' * t)) else 0) +
        Real.exp (-(q' * t)) * ∫ v in (0 : ℝ)..t, fpart N v := by
    ext N; exact hpart_eq N
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Continuity of $t \mapsto p_{(e,i),(e',i')}(t)$ on $[0, \infty)$. -/
theorem continuousOn_eiTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (s s' : ℕ × ℕ) :
    ContinuousOn (fun t : ℝ ↦ eiTransitionProb lam mu alpha nu t s s') (Set.Ici 0) := by
  set q' := eiyExitRate lam mu alpha nu (s'.1, s'.2, 0)
  have hei_int : ∀ r : ℕ × ℕ, ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun v ↦ eiTransitionProb lam mu alpha nu v s r) volume 0 T := by
    intro r T hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    have hm : AEStronglyMeasurable (fun v ↦ eiTransitionProb lam mu alpha nu v s r)
        (volume.restrict (Set.Ioc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ ((continuousOn_finset_sum_m (Finset.range N) fun y _ ↦
          continuousOn_eiyTransitionProb hlam hmu halpha hnu (s.1, s.2, 0) (r.1, r.2, y)).mono
          fun _ (hx : _ ∈ Set.Ioc 0 T) ↦ hx.1.le).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ by
          simpa only [← eiTransitionProb_def] using
            (summable_eiyTransitionProb_isolated hlam hmu halpha hnu hv.1.le s
              r).hasSum.tendsto_sum_nat))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ by
      rw [Real.norm_of_nonneg (eiTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s r)]
      exact eiTransitionProb_le_one hlam hmu halpha hnu hv.1.le s r)
  have hg_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (eiForwardIntegrand lam mu alpha nu s s') volume 0 T := by
    intro T hT
    have hsum : IntervalIntegrable (fun v ↦
        (if 0 < s'.1 then
          (lam * (s'.2 : ℝ) + nu) * eiTransitionProb lam mu alpha nu v s (s'.1 - 1, s'.2) else 0) +
        (if 0 < s'.2 then
          alpha * ((s'.1 + 1 : ℕ) : ℝ) *
            eiTransitionProb lam mu alpha nu v s (s'.1 + 1, s'.2 - 1) else 0) +
        mu * ((s'.2 + 1 : ℕ) : ℝ) * eiTransitionProb lam mu alpha nu v s (s'.1, s'.2 + 1))
        volume 0 T := by
      refine IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_
      · split_ifs
        · exact (hei_int _ T hT).const_mul _
        · exact intervalIntegrable_const
      · split_ifs
        · exact (hei_int _ T hT).const_mul _
        · exact intervalIntegrable_const
      · exact (hei_int _ T hT).const_mul _
    exact hsum.continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hprim := continuousOn_primitive_Ici_m hg_int
  have hrhs : ContinuousOn (fun t : ℝ ↦
      (if s' = s then Real.exp (-(q' * t)) else 0) +
        Real.exp (-(q' * t)) * ∫ v in (0 : ℝ)..t, eiForwardIntegrand lam mu alpha nu s s' v)
      (Set.Ici 0) := by
    refine ContinuousOn.add ?_
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hprim)
    split_ifs
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    · exact continuousOn_const
  exact hrhs.congr fun t ht ↦ eiTransitionProb_forward_integral hlam hmu halpha hnu ht s s'

/-- **Section 2.1, Eq. (2.1)**: The two-dimensional marginal transition probabilities
`eiTransitionProb` satisfy the forward Kolmogorov differential equation
`IsEIForwardKolmogorovSolution`. -/
theorem isEIForwardKolmogorovSolution_eiTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    IsEIForwardKolmogorovSolution lam mu alpha nu (eiTransitionProb lam mu alpha nu) := by
  rw [isEIForwardKolmogorovSolution_iff]
  refine ⟨fun s s' ↦ eiTransitionProb_zero lam mu alpha nu s s', fun t ht s s' ↦ ?_⟩
  set q' := eiyExitRate lam mu alpha nu (s'.1, s'.2, 0)
  set g : ℝ → ℝ := eiForwardIntegrand lam mu alpha nu s s'
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · split_ifs
      · exact continuousOn_const.mul (continuousOn_eiTransitionProb hlam hmu halpha hnu s _)
      · exact continuousOn_const
    · split_ifs
      · exact continuousOn_const.mul (continuousOn_eiTransitionProb hlam hmu halpha hnu s _)
      · exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_eiTransitionProb hlam hmu halpha hnu s _)
  have hprim := hasDerivAt_primitive_pos hg_cont ht
  have h0 : HasDerivAt (fun u : ℝ ↦ if s' = s then Real.exp (-(q' * u)) else 0)
      (-q' * (if s' = s then Real.exp (-(q' * t)) else 0)) t := by
    split_ifs
    · exact hasDerivAt_exp_neg_mul_m q' t
    · simpa using hasDerivAt_const t (0 : ℝ)
  have hcomb := h0.add ((hasDerivAt_exp_neg_mul_m q' t).mul hprim)
  have hev : (fun u ↦ eiTransitionProb lam mu alpha nu u s s') =ᶠ[𝓝 t]
      fun u ↦ (if s' = s then Real.exp (-(q' * u)) else 0) +
        Real.exp (-(q' * u)) * ∫ v in (0 : ℝ)..u, g v :=
    Filter.mem_of_superset (Ici_mem_nhds ht) fun u hu ↦
      eiTransitionProb_forward_integral hlam hmu halpha hnu hu s s'
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  have hfwd := eiTransitionProb_forward_integral hlam hmu halpha hnu ht.le s s'
  have hcancel : Real.exp (-(q' * t)) * g t =
      (if 0 < s'.1 then
        (lam * (s'.2 : ℝ) + nu) * eiTransitionProb lam mu alpha nu t s (s'.1 - 1, s'.2) else 0) +
      (if 0 < s'.2 then
        alpha * ((s'.1 + 1 : ℕ) : ℝ) *
          eiTransitionProb lam mu alpha nu t s (s'.1 + 1, s'.2 - 1) else 0) +
      mu * ((s'.2 + 1 : ℕ) : ℝ) * eiTransitionProb lam mu alpha nu t s (s'.1, s'.2 + 1) := by
    dsimp only [g, eiForwardIntegrand, q']
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [eiForwardKolmogorovRHS_def, hfwd]
  have hq'_val : q' = (lam + mu) * (s'.2 : ℝ) + alpha * (s'.1 : ℝ) + nu := by
    simp [q', eiyExitRate_apply]
  rw [← hq'_val, ← hcancel]; ring

/-! ### Strict Positivity Along Reachable Paths -/

theorem eiyTransitionProb_self_pos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    0 < eiyTransitionProb lam mu alpha nu t s s := by
  have h0 : 0 < eiyJumpProb lam mu alpha nu 0 t s s := by
    simp [eiyJumpProb_zero, Real.exp_pos]
  exact h0.trans_le (eiyJumpProb_le_eiyTransitionProb hlam hmu halpha hnu 0 ht s s)

theorem eiyTransitionProb_pos_of_offRate_pos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 < t) {s s' : ℕ × ℕ × ℕ}
    (hrate : 0 < eiyOffRate lam mu alpha nu s s') :
    0 < eiyTransitionProb lam mu alpha nu t s s' :=
  (eiyJumpProb_one_pos hlam hmu halpha hnu ht hrate).trans_le
    (eiyJumpProb_le_eiyTransitionProb hlam hmu halpha hnu 1 ht.le s s')

theorem eiyTransitionProb_pos_of_step {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {x y z : ℕ × ℕ × ℕ}
    (h1 : 0 < eiyTransitionProb lam mu alpha nu t x y)
    (h2 : 0 < eiyTransitionProb lam mu alpha nu u y z) :
    0 < eiyTransitionProb lam mu alpha nu (t + u) x z := by
  rw [eiyTransitionProb_add hlam hmu halpha hnu ht hu x z]
  have hsum : Summable (fun r : ℕ × ℕ × ℕ ↦
      eiyTransitionProb lam mu alpha nu t x r * eiyTransitionProb lam mu alpha nu u r z) :=
    Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x r)
        (eiyTransitionProb_nonneg hlam hmu halpha hnu hu r z))
      (fun r ↦ mul_le_of_le_one_right (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x r)
        (eiyTransitionProb_le_one hlam hmu halpha hnu hu r z))
      (summable_eiyTransitionProb hlam hmu halpha hnu ht x)
  exact (mul_pos h1 h2).trans_le (hsum.le_tsum y fun r _ ↦
    mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x r)
      (eiyTransitionProb_nonneg hlam hmu halpha hnu hu r z))

/-- Strictly positive probability of transitioning from $(1, 0, 0)$ to $(0, 0, 1)$ in any positive
time $t > 0$ whenever $\alpha > 0$ and $\mu > 0$. -/
theorem eiyTransitionProb_exposed_to_isolated_pos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (halpha : 0 < alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 < t) :
    0 < eiyTransitionProb lam mu alpha nu t (1, 0, 0) (0, 0, 1) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have h1 : 0 < eiyTransitionProb lam mu alpha nu (t / 2) (1, 0, 0) (0, 1, 0) := by
    refine eiyTransitionProb_pos_of_offRate_pos hlam hmu.le halpha.le hnu ht2 ?_
    rw [eiyOffRate_def]; simp [eiyRateMatrix_incubate_succ, halpha]
  have h2 : 0 < eiyTransitionProb lam mu alpha nu (t / 2) (0, 1, 0) (0, 0, 1) := by
    refine eiyTransitionProb_pos_of_offRate_pos hlam hmu.le halpha.le hnu ht2 ?_
    rw [eiyOffRate_def]; simp [eiyRateMatrix_isolate_succ, hmu]
  simpa [add_halves] using
    eiyTransitionProb_pos_of_step hlam hmu.le halpha.le hnu ht2.le ht2.le h1 h2

/-- From every initial state $(e, i) \in \mathbb{N}^2$, the state $(1, 0)$ is reachable with
strictly positive probability in any positive time $t > 0$ whenever $\alpha, \mu, \nu > 0$. -/
theorem exists_eiyTransitionProb_to_one_zero_pos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (halpha : 0 < alpha) (hnu : 0 < nu) :
    ∀ (m : ℕ) (e i : ℕ), 2 * e + i ≤ m → ∀ {t : ℝ}, 0 < t →
      ∃ y : ℕ, 0 < eiyTransitionProb lam mu alpha nu t (e, i, 0) (1, 0, y)
  | 0, e, i, hm, t, ht => by
    have he : e = 0 := by omega
    have hi : i = 0 := by omega
    subst he; subst hi
    refine ⟨0, eiyTransitionProb_pos_of_offRate_pos hlam hmu.le halpha.le hnu.le ht ?_⟩
    rw [eiyOffRate_def]; simp [eiyRateMatrix_expose, hnu]
  | m + 1, e, i, hm, t, ht => by
    have ht2 : 0 < t / 2 := half_pos ht
    rcases i with _ | i
    · rcases e with _ | _ | e
      · refine ⟨0, eiyTransitionProb_pos_of_offRate_pos hlam hmu.le halpha.le hnu.le ht ?_⟩
        rw [eiyOffRate_def]; simp [eiyRateMatrix_expose, hnu]
      · exact ⟨0, eiyTransitionProb_self_pos hlam hmu.le halpha.le hnu.le ht.le (1, 0, 0)⟩
      · obtain ⟨y, hy⟩ := exists_eiyTransitionProb_to_one_zero_pos hlam hmu halpha hnu m (e + 1) 1
          (by omega) ht2
        have hstep : 0 < eiyTransitionProb lam mu alpha nu (t / 2) (e + 2, 0, 0) (e + 1, 1, 0) := by
          refine eiyTransitionProb_pos_of_offRate_pos hlam hmu.le halpha.le hnu.le ht2 ?_
          rw [eiyOffRate_def]
          have hne : (e + 1, 1, 0) ≠ (e + 2, 0, 0) := by simp
          simp only [hne, ↓reduceIte]
          rw [eiyRateMatrix_incubate_succ lam mu alpha nu (e + 1) 0 0]
          positivity
        refine ⟨y, ?_⟩
        simpa [add_halves] using
          eiyTransitionProb_pos_of_step hlam hmu.le halpha.le hnu.le ht2.le ht2.le hstep hy
    · obtain ⟨y, hy⟩ := exists_eiyTransitionProb_to_one_zero_pos hlam hmu halpha hnu m e i
        (by omega) ht2
      have hstep : 0 < eiyTransitionProb lam mu alpha nu (t / 2) (e, i + 1, 0) (e, i, 1) := by
        refine eiyTransitionProb_pos_of_offRate_pos hlam hmu.le halpha.le hnu.le ht2 ?_
        rw [eiyOffRate_def]
        have hne : (e, i, 1) ≠ (e, i + 1, 0) := by simp
        simp only [hne, ↓reduceIte]
        rw [eiyRateMatrix_isolate_succ lam mu alpha nu e i 0]
        positivity
      have hy_shift : 0 < eiyTransitionProb lam mu alpha nu (t / 2) (e, i, 1) (1, 0, y + 1) := by
        have hs := eiyTransitionProb_add_isolated lam mu alpha nu (t / 2) e i 0 1 0 y 1
        simpa using hs.symm ▸ hy
      refine ⟨y + 1, ?_⟩
      simpa [add_halves] using
        eiyTransitionProb_pos_of_step hlam hmu.le halpha.le hnu.le ht2.le ht2.le hstep hy_shift

/-- Strict positivity of the 2D marginal transition probability `eiTransitionProb t s (1, 0)` from
every starting state $s \in \mathbb{N}^2$ for $t > 0$ and $\alpha, \mu, \nu > 0$. -/
theorem eiTransitionProb_to_one_zero_pos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (halpha : 0 < alpha) (hnu : 0 < nu)
    {t : ℝ} (ht : 0 < t) (s : ℕ × ℕ) :
    0 < eiTransitionProb lam mu alpha nu t s (1, 0) := by
  obtain ⟨y, hy⟩ := exists_eiyTransitionProb_to_one_zero_pos hlam hmu halpha hnu
    (2 * s.1 + s.2) s.1 s.2 le_rfl ht
  exact hy.trans_le
    (eiyTransitionProb_le_eiTransitionProb hlam hmu.le halpha.le hnu.le ht.le s (1, 0) y)

/-! ### Canonical Markov Kernels and Semigroup Laws (`ProbabilityTheory.Kernel`)
Note: upstream `PaperLib.Probability.MarkovProcess.WeightedErgodicity` fails to compile on
`HEAD` inside `PaperLib.Probability.MarkovChain.PositiveRecurrence`, so the semigroup
properties are stated directly on `Mathlib`'s `ProbabilityTheory.Kernel`. -/

/-- Canonical transition Markov kernel $P^{\mathrm{EIY}}_t$ on $\mathbb{N}^3$ for the joint
exposed-infected-isolated process $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$. -/
noncomputable def eiyKernel (lam mu alpha nu : ℝ) (t : ℝ) :
    Kernel (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  Kernel.ofFunOfCountable fun s ↦
    if 0 ≤ t then
      Measure.sum fun s' : ℕ × ℕ × ℕ ↦
        ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t s s') • Measure.dirac s'
    else Measure.dirac s

theorem eiyKernel_apply_of_nonneg (lam mu alpha nu : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    eiyKernel lam mu alpha nu t s =
      Measure.sum fun s' : ℕ × ℕ × ℕ ↦
        ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t s s') • Measure.dirac s' := by
  change (if 0 ≤ t then _ else _) = _
  simp [ht]

theorem eiyKernel_apply_singleton {lam mu alpha nu : ℝ}
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyKernel lam mu alpha nu t s {s'} =
      ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t s s') := by
  rw [eiyKernel_apply_of_nonneg lam mu alpha nu ht s, Measure.sum_smul_dirac_singleton]

/-- Canonical transition Markov kernel $P^{\mathrm{EI}}_t$ on $\mathbb{N}^2$ for the
exposed-infected process $(E_t, I_t)_{t \ge 0}$. -/
noncomputable def eiKernel (lam mu alpha nu : ℝ) (t : ℝ) : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  Kernel.ofFunOfCountable fun s ↦
    if 0 ≤ t then
      Measure.sum fun s' : ℕ × ℕ ↦
        ENNReal.ofReal (eiTransitionProb lam mu alpha nu t s s') • Measure.dirac s'
    else Measure.dirac s

theorem eiKernel_apply_of_nonneg (lam mu alpha nu : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ) :
    eiKernel lam mu alpha nu t s =
      Measure.sum fun s' : ℕ × ℕ ↦
        ENNReal.ofReal (eiTransitionProb lam mu alpha nu t s s') • Measure.dirac s' := by
  change (if 0 ≤ t then _ else _) = _
  simp [ht]

theorem eiKernel_apply_singleton {lam mu alpha nu : ℝ}
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ) :
    eiKernel lam mu alpha nu t s {s'} =
      ENNReal.ofReal (eiTransitionProb lam mu alpha nu t s s') := by
  rw [eiKernel_apply_of_nonneg lam mu alpha nu ht s, Measure.sum_smul_dirac_singleton]

/-- `eiyKernel` satisfies the Markov semigroup laws on $\mathbb{N}^3$ (Markov kernels for all
$t \ge 0$, identity kernel at $t = 0$, and Chapman–Kolmogorov composition). -/
theorem isMarkovSemigroup_eiyKernel {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    (∀ t ≥ 0, IsMarkovKernel (eiyKernel lam mu alpha nu t)) ∧
      eiyKernel lam mu alpha nu 0 = Kernel.id ∧
      ∀ s ≥ 0, ∀ t ≥ 0,
        eiyKernel lam mu alpha nu (s + t) =
          eiyKernel lam mu alpha nu t ∘ₖ eiyKernel lam mu alpha nu s := by
  have hmk : ∀ t ≥ 0, IsMarkovKernel (eiyKernel lam mu alpha nu t) := by
    intro t ht
    refine ⟨fun s ↦ ⟨?_⟩⟩
    rw [eiyKernel_apply_of_nonneg lam mu alpha nu ht s,
      Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s' ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s')
      (summable_eiyTransitionProb hlam hmu halpha hnu ht s),
      tsum_eiyTransitionProb_eq_one hlam hmu halpha hnu ht s, ENNReal.ofReal_one]
  refine ⟨hmk, ?_, ?_⟩
  · ext s A hA
    rw [eiyKernel_apply_of_nonneg lam mu alpha nu le_rfl s, Measure.sum_apply _ hA, Kernel.id_apply]
    rw [tsum_eq_single s]
    · simp [eiyTransitionProb_zero]
    · intro s' hs'; simp [eiyTransitionProb_zero, hs']
  · intro t ht u hu
    have _ : IsMarkovKernel (eiyKernel lam mu alpha nu t) := hmk t ht
    have _ : IsMarkovKernel (eiyKernel lam mu alpha nu u) := hmk u hu
    ext s A hA
    rw [Kernel.comp_apply' _ _ _ hA, eiyKernel_apply_of_nonneg lam mu alpha nu (add_nonneg ht hu) s,
      eiyKernel_apply_of_nonneg lam mu alpha nu ht s, Measure.sum_apply _ hA,
      lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hA),
      eiyKernel_apply_of_nonneg lam mu alpha nu hu, Measure.sum_apply _ hA,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun z ↦ ?_
    rw [eiyTransitionProb_add hlam hmu halpha hnu ht hu s z]
    have hsum_ck : Summable (fun y : ℕ × ℕ × ℕ ↦
        eiyTransitionProb lam mu alpha nu t s y * eiyTransitionProb lam mu alpha nu u y z) :=
      Summable.of_nonneg_of_le
        (fun y ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s y)
          (eiyTransitionProb_nonneg hlam hmu halpha hnu hu y z))
        (fun y ↦ mul_le_of_le_one_right (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s y)
          (eiyTransitionProb_le_one hlam hmu halpha hnu hu y z))
        (summable_eiyTransitionProb hlam hmu halpha hnu ht s)
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s y)
        (eiyTransitionProb_nonneg hlam hmu halpha hnu hu y z)) hsum_ck,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s y), mul_assoc]

/-- `eiKernel` satisfies the Markov semigroup laws on $\mathbb{N}^2$ (Markov kernels for all
$t \ge 0$, identity kernel at $t = 0$, and Chapman–Kolmogorov composition). -/
theorem isMarkovSemigroup_eiKernel {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    (∀ t ≥ 0, IsMarkovKernel (eiKernel lam mu alpha nu t)) ∧
      eiKernel lam mu alpha nu 0 = Kernel.id ∧
      ∀ s ≥ 0, ∀ t ≥ 0,
        eiKernel lam mu alpha nu (s + t) =
          eiKernel lam mu alpha nu t ∘ₖ eiKernel lam mu alpha nu s := by
  have hmk : ∀ t ≥ 0, IsMarkovKernel (eiKernel lam mu alpha nu t) := by
    intro t ht
    refine ⟨fun s ↦ ⟨?_⟩⟩
    rw [eiKernel_apply_of_nonneg lam mu alpha nu ht s, Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s' ↦ eiTransitionProb_nonneg hlam hmu halpha hnu ht s s')
      (summable_eiTransitionProb hlam hmu halpha hnu ht s),
      tsum_eiTransitionProb_eq_one hlam hmu halpha hnu ht s, ENNReal.ofReal_one]
  refine ⟨hmk, ?_, ?_⟩
  · ext s A hA
    rw [eiKernel_apply_of_nonneg lam mu alpha nu le_rfl s, Measure.sum_apply _ hA, Kernel.id_apply]
    rw [tsum_eq_single s]
    · simp [eiTransitionProb_zero]
    · intro s' hs'; simp [eiTransitionProb_zero, hs']
  · intro t ht u hu
    have _ : IsMarkovKernel (eiKernel lam mu alpha nu t) := hmk t ht
    have _ : IsMarkovKernel (eiKernel lam mu alpha nu u) := hmk u hu
    ext s A hA
    rw [Kernel.comp_apply' _ _ _ hA, eiKernel_apply_of_nonneg lam mu alpha nu (add_nonneg ht hu) s,
      eiKernel_apply_of_nonneg lam mu alpha nu ht s, Measure.sum_apply _ hA,
      lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hA),
      eiKernel_apply_of_nonneg lam mu alpha nu hu, Measure.sum_apply _ hA,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun z ↦ ?_
    rw [eiTransitionProb_add hlam hmu halpha hnu ht hu s z]
    have hsum_ck : Summable (fun y : ℕ × ℕ ↦
        eiTransitionProb lam mu alpha nu t s y * eiTransitionProb lam mu alpha nu u y z) :=
      Summable.of_nonneg_of_le
        (fun y ↦ mul_nonneg (eiTransitionProb_nonneg hlam hmu halpha hnu ht s y)
          (eiTransitionProb_nonneg hlam hmu halpha hnu hu y z))
        (fun y ↦ mul_le_of_le_one_right (eiTransitionProb_nonneg hlam hmu halpha hnu ht s y)
          (eiTransitionProb_le_one hlam hmu halpha hnu hu y z))
        (summable_eiTransitionProb hlam hmu halpha hnu ht s)
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ mul_nonneg (eiTransitionProb_nonneg hlam hmu halpha hnu ht s y)
        (eiTransitionProb_nonneg hlam hmu halpha hnu hu y z)) hsum_ck,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (eiTransitionProb_nonneg hlam hmu halpha hnu ht s y), mul_assoc]

end Papers.arxiv_2403_18875

end
