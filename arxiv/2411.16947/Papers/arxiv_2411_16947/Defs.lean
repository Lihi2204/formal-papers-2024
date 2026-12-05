module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, Sebastian Schubert, "Online
   $b$-Matching with Stochastic Rewards", arXiv:2411.16947, https://arxiv.org/abs/2411.16947.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.Product.Split
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core model for online $b$-matching with stochastic rewards

This module defines the bipartite online $b$-matching problem with stochastic rewards studied in
Susanne Albers and Sebastian Schubert, *Online $b$-Matching with Stochastic Rewards*
(`arXiv:2411.16947`), including variable server capacities and vertex weights (Appendix A).

## Main definitions

* `BMatchingInstance`: a finite bipartite instance with servers `S`, `T` arriving requests,
  server capacities `cap`, nonnegative vertex weights `weight`, revealed neighborhoods `neighbors`,
  and edge success probabilities `prob s r ∈ [0, 1]`.
* `BMatchingInstance.edgePMF`, `BMatchingInstance.restPMF`, `BMatchingInstance.serverPMF`,
  `combineZ`: the independent Bernoulli product distribution over edge realizations
  `Z : S × Fin T → Bool` and its `(Z_{-s}, Z_s)` factorization.
* `DetOfflineAlg`, `DetOnlineAlg`, `RandOnlineAlg`: deterministic clairvoyant offline algorithms,
  causal deterministic online algorithms, and randomized online algorithms.
* `DetOfflineAlg.runHistory`, `DetOfflineAlg.runHistoryDist`, `DetOfflineAlg.expectedReward`:
  realization-level and step-by-step `PMF` execution semantics.

## Main results

* `BMatchingInstance.pmfExpect_edgePMF_split`: tower property splitting expectation over `Z` into
  `Z_{-s}` and `Z_s`.
* `DetOfflineAlg.edgePMF_map_runHistoryUpTo`: exact equivalence between realization-level execution
  and step-by-step sequential coin-flip execution.
* `DetOfflineAlg.expected_matchCount_eq_sum_assignProb`: linearity identity connecting expected
  matches to assignment probabilities.
* `RandOnlineAlg.exists_expectedReward_le`: Yao's minimax principle for finite instance families.
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Papers.arxiv_2411_16947

open Cslib.Probability.PMF

/-! ### Finite expectations and Bernoulli product measures -/

/-- Bernoulli distribution on `Bool` parameterized by a real probability `p ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliReal (p : ℝ) (hp : p ∈ Set.Icc 0 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2),
      add_sub_cancel, ENNReal.ofReal_one])

@[simp] theorem toReal_bernoulliReal_true (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernoulliReal p hp true).toReal = p := by
  simp [bernoulliReal, ENNReal.toReal_ofReal hp.1]

@[simp] theorem toReal_bernoulliReal_false (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernoulliReal p hp false).toReal = 1 - p := by
  simp [bernoulliReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

theorem toReal_bernoulliReal (p : ℝ) (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    (bernoulliReal p hp b).toReal = if b then p else 1 - p := by
  cases b <;> simp

theorem bernoulliReal_congr {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : p = q) : bernoulliReal p hp = bernoulliReal q hq := by
  subst h; rfl

/-- Expectation of a real-valued function under a `PMF` on a finite type. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (μ a).toReal * f a

theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ a, (μ a).toReal * f a := rfl

theorem pmfExpect_congr {α : Type*} [Fintype α] {μ : PMF α} {f g : α → ℝ}
    (h : ∀ a, f a = g a) : pmfExpect μ f = pmfExpect μ g := by
  simp only [pmfExpect, h]

theorem pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  have hsum : ∑ a, (μ a).toReal = 1 := by
    have h1 : ∑ a, μ a = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), h1, ENNReal.toReal_one]
  simp only [pmfExpect, ← Finset.sum_mul, hsum, one_mul]

theorem pmfExpect_zero {α : Type*} [Fintype α] (μ : PMF α) :
    pmfExpect μ (fun _ ↦ 0) = 0 := by
  simp [pmfExpect]

theorem pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a ↦ f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

theorem pmfExpect_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a ↦ f a - g a) = pmfExpect μ f - pmfExpect μ g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

theorem pmfExpect_const_mul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a ↦ c * f a) = c * pmfExpect μ f := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem pmfExpect_mul_const {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfExpect μ (fun a ↦ f a * c) = pmfExpect μ f * c := by
  simp only [pmfExpect, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem pmfExpect_sum {α ι : Type*} [Fintype α] (μ : PMF α) (s : Finset ι)
    (f : ι → α → ℝ) :
    pmfExpect μ (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect μ (f i) := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_comm

theorem pmfExpect_mono {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : pmfExpect μ f ≤ pmfExpect μ g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem pmfExpect_nonneg {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ pmfExpect μ f := by
  simpa only [pmfExpect_zero] using pmfExpect_mono μ h

theorem pmfExpect_pure {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  simp only [pmfExpect, PMF.pure_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α)
    (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (fun a ↦ f (g a)) :=
  Cslib.Probability.PMF.sum_map_mul μ g f

theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α)
    (k : α → PMF β) (f : β → ℝ) :
    pmfExpect (μ.bind k) f = pmfExpect μ (fun a ↦ pmfExpect (k a) f) :=
  Cslib.Probability.PMF.sum_bind_mul μ k f

theorem pmfExpect_bernoulliReal (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    pmfExpect (bernoulliReal p hp) f = p * f true + (1 - p) * f false := by
  simp [pmfExpect]

/-- Change of variables for expectations under `PMF.map` when the source `PMF` has finite
support. -/
theorem tsum_map_toReal_mul {α β : Type*} {μ : PMF α} (hfin : μ.support.Finite)
    (g : α → β) (f : β → ℝ) :
    ∑' b, (μ.map g b).toReal * f b = ∑' a, (μ a).toReal * f (g a) := by
  classical
  let sA : Finset α := hfin.toFinset
  let sB : Finset β := sA.image g
  have hLHS : ∑' b, (μ.map g b).toReal * f b = ∑ b ∈ sB, (μ.map g b).toReal * f b := by
    refine tsum_eq_sum fun b hb ↦ ?_
    have h0 : μ.map g b = 0 := by
      by_contra hne
      have hmem : b ∈ (μ.map g).support := (PMF.mem_support_iff (μ.map g) b).mpr hne
      rw [PMF.support_map] at hmem
      rcases hmem with ⟨a, ha, rfl⟩
      exact hb (Finset.mem_image.mpr ⟨a, hfin.mem_toFinset.mpr ha, rfl⟩)
    simp [h0]
  have hRHS : ∑' a, (μ a).toReal * f (g a) = ∑ a ∈ sA, (μ a).toReal * f (g a) := by
    refine tsum_eq_sum fun a ha ↦ ?_
    have h0 : μ a = 0 := by
      by_contra hne
      exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff μ a).mpr hne))
    simp [h0]
  rw [hLHS, hRHS]
  have hmap_apply (b : β) : (μ.map g b).toReal = ∑ a ∈ sA with g a = b, (μ a).toReal := by
    rw [PMF.map_apply, tsum_eq_sum (s := sA) (fun a ha ↦ by
      have h0 : μ a = 0 := by
        by_contra hne
        exact ha (hfin.mem_toFinset.mpr ((PMF.mem_support_iff μ a).mpr hne))
      simp [h0]),
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : g a = b
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hmap_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := sA) (t := sB) (g := g)
    (fun a ha ↦ Finset.mem_image.mpr ⟨a, ha, rfl⟩)]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2]

theorem pmfExpect_pi_coord_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (i : ι) (f : (ι → Bool) → ℝ)
    (hind : ∀ z b, f (Function.update z i b) = f z) :
    pmfExpect (pi p) (fun z ↦ (if z i then (1 : ℝ) else 0) * f z) =
      (p i true).toReal * pmfExpect (pi p) f := by
  have h1 := pmfExpect_bind (p i) (fun b ↦ pi (Function.update p i (PMF.pure b)))
    (fun z ↦ (if z i then (1 : ℝ) else 0) * f z)
  rw [Cslib.Probability.PMF.pi_bind_update] at h1
  rw [h1]
  have hupd (b : Bool) :
      pmfExpect (pi (Function.update p i (PMF.pure b)))
        (fun z ↦ (if z i then (1 : ℝ) else 0) * f z) =
      (if b then (1 : ℝ) else 0) * pmfExpect (pi (Function.update p i (PMF.pure b))) f := by
    rw [← pmfExpect_const_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only
    by_cases hz : z i = b
    · rw [hz]
    · have hzero : pi (Function.update p i (PMF.pure b)) z = 0 := by
        rw [pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Function.update_self, PMF.pure_apply, hz]
      simp [hzero]
  simp_rw [hupd]
  have hconst (b : Bool) :
      pmfExpect (pi (Function.update p i (PMF.pure b))) f = pmfExpect (pi p) f := by
    have hmap : pi (Function.update p i (PMF.pure b)) =
        (pi p).map (fun z ↦ Function.update z i b) := by
      ext z
      rw [PMF.map_apply]
      by_cases hz : z i = b
      · have hpi : pi (Function.update p i (PMF.pure b)) z =
            ∏ j ∈ Finset.univ.erase i, p j (z j) := by
          rw [pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [Function.update_self, PMF.pure_apply, hz, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hpi, tsum_fintype]
        have hfib : (∑ a : ι → Bool,
              @ite ℝ≥0∞ (z = Function.update a i b) (Classical.propDecidable _) (pi p a) 0) =
            pi p (Function.update z i true) + pi p (Function.update z i false) := by
          classical
          have hsupp : (Finset.univ.filter fun a : ι → Bool ↦ z = Function.update a i b) =
              {Function.update z i true, Function.update z i false} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro ha
              cases hbi : a i
              · right
                ext j
                by_cases hji : j = i
                · subst hji; simp [hbi]
                · have := congrFun ha j
                  simp only [Function.update_of_ne hji] at this ⊢
                  exact this.symm
              · left
                ext j
                by_cases hji : j = i
                · subst hji; simp [hbi]
                · have := congrFun ha j
                  simp only [Function.update_of_ne hji] at this ⊢
                  exact this.symm
            · rintro (rfl | rfl) <;> ext j <;> by_cases hji : j = i
              · subst hji; simp [hz]
              · simp [Function.update_of_ne hji]
              · subst hji; simp [hz]
              · simp [Function.update_of_ne hji]
          have hsum_eq : (∑ a : ι → Bool,
                @ite ℝ≥0∞ (z = Function.update a i b) (Classical.propDecidable _) (pi p a) 0) =
              ∑ a ∈ Finset.univ.filter (fun a : ι → Bool ↦ z = Function.update a i b), pi p a := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
          rw [hsum_eq, hsupp]
          have hne : Function.update z i true ≠ Function.update z i false := by
            intro h
            have := congrFun h i
            simp at this
          rw [Finset.sum_pair hne]
        rw [hfib]
        have hterm (c : Bool) :
            pi p (Function.update z i c) =
              p i c * ∏ j ∈ Finset.univ.erase i, p j (z j) := by
          rw [pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hterm true, hterm false, ← add_mul]
        have hsum1 : p i true + p i false = 1 := by
          have := (p i).tsum_coe
          rw [tsum_fintype, Fintype.sum_bool] at this
          exact this
        rw [hsum1, one_mul]
      · have hpi : pi (Function.update p i (PMF.pure b)) z = 0 := by
          rw [pi_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [Function.update_self, PMF.pure_apply, hz]
        rw [hpi]
        symm
        rw [tsum_eq_zero_iff]
        intro a
        split_ifs with h
        · exfalso
          have := congrFun h i
          simp only [Function.update_self] at this
          exact hz this
        · rfl
    rw [hmap, pmfExpect_map]
    exact pmfExpect_congr fun z ↦ hind z b
  simp_rw [hconst]
  simp [pmfExpect]

/-! ### Bipartite instances of online $b$-matching with stochastic rewards -/

/-- An instance of the (vertex-weighted, variable-capacity) online $b$-matching problem with
stochastic rewards (`arXiv:2411.16947`, §1 and Appendix A). -/
@[ext] structure BMatchingInstance (S : Type*) (T : ℕ) where
  /-- Individual capacity `b_s` of each server `s ∈ S`. -/
  cap : S → ℕ
  /-- Vertex weight `w_s ≥ 0` of each server `s ∈ S`. -/
  weight : S → ℝ
  /-- Server weights are nonnegative. -/
  weight_nonneg : ∀ s, 0 ≤ weight s
  /-- For each arriving request `r : Fin T`, its set of adjacent servers. -/
  neighbors : Fin T → Finset S
  /-- Success probability `p_{s, r} ∈ [0, 1]` of edge `(s, r)`. -/
  prob : S → Fin T → ℝ
  /-- Every edge success probability lies in `[0, 1]`. -/
  prob_mem_Icc : ∀ s r, prob s r ∈ Set.Icc 0 1

namespace BMatchingInstance

/-- Construct an unweighted instance with uniform server capacity `b`. -/
@[expose] def unweightedUniform {S : Type*} {T : ℕ} (b : ℕ) (neighbors : Fin T → Finset S)
    (prob : S → Fin T → ℝ) (hprob : ∀ s r, prob s r ∈ Set.Icc 0 1) :
    BMatchingInstance S T where
  cap := fun _ ↦ b
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  neighbors := neighbors
  prob := prob
  prob_mem_Icc := hprob

@[simp] theorem unweightedUniform_cap {S : Type*} {T : ℕ} (b : ℕ) (neighbors : Fin T → Finset S)
    (prob : S → Fin T → ℝ) (hprob : ∀ s r, prob s r ∈ Set.Icc 0 1) (s : S) :
    (unweightedUniform b neighbors prob hprob).cap s = b := rfl

@[simp] theorem unweightedUniform_weight {S : Type*} {T : ℕ} (b : ℕ) (neighbors : Fin T → Finset S)
    (prob : S → Fin T → ℝ) (hprob : ∀ s r, prob s r ∈ Set.Icc 0 1) (s : S) :
    (unweightedUniform b neighbors prob hprob).weight s = 1 := rfl

@[simp] theorem unweightedUniform_neighbors {S : Type*} {T : ℕ} (b : ℕ)
    (neighbors : Fin T → Finset S) (prob : S → Fin T → ℝ)
    (hprob : ∀ s r, prob s r ∈ Set.Icc 0 1) (r : Fin T) :
    (unweightedUniform b neighbors prob hprob).neighbors r = neighbors r := rfl

@[simp] theorem unweightedUniform_prob {S : Type*} {T : ℕ} (b : ℕ) (neighbors : Fin T → Finset S)
    (prob : S → Fin T → ℝ) (hprob : ∀ s r, prob s r ∈ Set.Icc 0 1) (s : S) (r : Fin T) :
    (unweightedUniform b neighbors prob hprob).prob s r = prob s r := rfl

theorem prob_nonneg {S : Type*} {T : ℕ} (G : BMatchingInstance S T) (s : S) (r : Fin T) :
    0 ≤ G.prob s r :=
  (G.prob_mem_Icc s r).1

theorem prob_le_one {S : Type*} {T : ℕ} (G : BMatchingInstance S T) (s : S) (r : Fin T) :
    G.prob s r ≤ 1 :=
  (G.prob_mem_Icc s r).2

/-- Independent Bernoulli product distribution over all edge realizations
`Z : S × Fin T → Bool`. -/
@[expose] noncomputable def edgePMF {S : Type*} [Fintype S] {T : ℕ}
    (G : BMatchingInstance S T) : PMF (S × Fin T → Bool) :=
  pi fun e : S × Fin T ↦ bernoulliReal (G.prob e.1 e.2) (G.prob_mem_Icc e.1 e.2)

theorem edgePMF_eq_pi {S : Type*} [Fintype S] {T : ℕ} (G : BMatchingInstance S T) :
    G.edgePMF = pi fun e : S × Fin T ↦ bernoulliReal (G.prob e.1 e.2) (G.prob_mem_Icc e.1 e.2) :=
  rfl

theorem edgePMF_apply {S : Type*} [Fintype S] {T : ℕ} (G : BMatchingInstance S T)
    (Z : S × Fin T → Bool) :
    G.edgePMF Z = ∏ e : S × Fin T, bernoulliReal (G.prob e.1 e.2) (G.prob_mem_Icc e.1 e.2) (Z e) :=
  Cslib.Probability.PMF.pi_apply _ Z

theorem edgePMF_congr {S : Type*} [Fintype S] {T : ℕ} {G₁ G₂ : BMatchingInstance S T}
    (h : ∀ s r, G₁.prob s r = G₂.prob s r) : G₁.edgePMF = G₂.edgePMF := by
  ext Z
  rw [edgePMF_apply, edgePMF_apply]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [bernoulliReal_congr (G₁.prob_mem_Icc e.1 e.2) (G₂.prob_mem_Icc e.1 e.2) (h e.1 e.2)]

/-- Edges not incident to a fixed server `s`. -/
abbrev OtherEdges (S : Type*) (T : ℕ) (s : S) := { e : S × Fin T // e.1 ≠ s }

/-- Combine realizations `Z_{-s}` on `E \ E_s` and `Z_s` on `E_s` into a full realization `Z`. -/
@[expose] def combineZ {S : Type*} [DecidableEq S] {T : ℕ} (s : S)
    (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) : S × Fin T → Bool :=
  fun e ↦ if h : e.1 = s then zS e.2 else zRest ⟨e, h⟩

@[simp] theorem combineZ_self {S : Type*} [DecidableEq S] {T : ℕ} (s : S)
    (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) (r : Fin T) :
    combineZ s zRest zS (s, r) = zS r := by
  simp [combineZ]

theorem combineZ_ne {S : Type*} [DecidableEq S] {T : ℕ} {s s' : S} (h : s' ≠ s)
    (zRest : OtherEdges S T s → Bool) (zS : Fin T → Bool) (r : Fin T) :
    combineZ s zRest zS (s', r) = zRest ⟨(s', r), h⟩ := by
  simp [combineZ, h]

/-- Marginal product distribution of `Z_{-s}` on edges not incident to `s`. -/
@[expose] noncomputable def restPMF {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) : PMF (OtherEdges S T s → Bool) :=
  pi fun e : OtherEdges S T s ↦
    bernoulliReal (G.prob e.1.1 e.1.2) (G.prob_mem_Icc e.1.1 e.1.2)

/-- Marginal product distribution of `Z_s` on edges incident to `s`. -/
@[expose] noncomputable def serverPMF {S : Type*} {T : ℕ}
    (G : BMatchingInstance S T) (s : S) : PMF (Fin T → Bool) :=
  pi fun r : Fin T ↦ bernoulliReal (G.prob s r) (G.prob_mem_Icc s r)

/-- Tower property for the `(Z_{-s}, Z_s)` factorization of `edgePMF`. -/
theorem pmfExpect_edgePMF_split {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (f : (S × Fin T → Bool) → ℝ) :
    pmfExpect G.edgePMF f =
      pmfExpect (G.restPMF s) fun zRest ↦
        pmfExpect (G.serverPMF s) fun zS ↦ f (combineZ s zRest zS) := by
  let P : S × Fin T → Prop := fun e ↦ e.1 ≠ s
  let p : S × Fin T → PMF Bool :=
    fun e ↦ bernoulliReal (G.prob e.1 e.2) (G.prob_mem_Icc e.1 e.2)
  let eInc : Fin T ≃ { e : S × Fin T // ¬ P e } :=
    { toFun := fun r ↦ ⟨(s, r), by simp [P]⟩
      invFun := fun e ↦ e.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨s', r⟩, h⟩ ↦ by
        simp only [P, not_not] at h
        subst h
        rfl }
  have hcomb : ∀ z : S × Fin T → Bool,
      combineZ s (fun e : OtherEdges S T s ↦ z e.1) (fun r ↦ z (eInc r).1) = z := by
    intro z
    ext ⟨s', r⟩
    by_cases hs : s' = s
    · subst hs; simp [combineZ, eInc]
    · simp [combineZ, hs]
  have h1 : pmfExpect G.edgePMF f =
      pmfExpect ((pi p).map (Equiv.piEquivPiSubtypeProd P (fun _ ↦ Bool)))
        (fun pair ↦ f (combineZ s pair.1 (fun r ↦ pair.2 (eInc r)))) := by
    rw [pmfExpect_map]
    exact pmfExpect_congr fun z ↦ by
      simp only [Equiv.piEquivPiSubtypeProd_apply]
      rw [hcomb z]
  rw [h1, Cslib.Probability.PMF.pi_map_piEquivPiSubtypeProd, pmfExpect_bind]
  refine pmfExpect_congr fun zRest ↦ ?_
  rw [pmfExpect_map]
  have hmap : (pi fun e : { e : S × Fin T // ¬ P e } ↦ p e.1).map
      (fun g (r : Fin T) ↦ g (eInc r)) = G.serverPMF s := by
    have hcomp := Cslib.Probability.PMF.pi_map_comp_injective
      (p := fun e : { e : S × Fin T // ¬ P e } ↦ p e.1) eInc.injective
    exact hcomp.trans (by
      ext zS
      simp [serverPMF, pi_apply, p, eInc])
  have h2 := pmfExpect_map (pi fun e : { e : S × Fin T // ¬ P e } ↦ p e.1)
    (fun g (r : Fin T) ↦ g (eInc r)) (fun zS ↦ f (combineZ s zRest zS))
  rw [hmap] at h2
  exact h2.symm

end BMatchingInstance

/-! ### Execution semantics for offline and online algorithms -/

/-- Count how many successful matches server `s` has accumulated in a history of
`(assignedServer, succeeded)` pairs. -/
@[expose] def matchesOfHist {S : Type*} [DecidableEq S]
    (hist : List (Option S × Bool)) (s : S) : ℕ :=
  hist.countP (fun entry ↦ decide (entry.1 = some s ∧ entry.2 = true))

theorem matchesOfHist_eq_countP {S : Type*} [DecidableEq S]
    (hist : List (Option S × Bool)) (s : S) :
    matchesOfHist hist s = hist.countP (fun entry ↦ decide (entry.1 = some s ∧ entry.2 = true)) :=
  rfl

@[simp] theorem matchesOfHist_nil {S : Type*} [DecidableEq S] (s : S) :
    matchesOfHist ([] : List (Option S × Bool)) s = 0 := rfl

theorem matchesOfHist_append {S : Type*} [DecidableEq S]
    (h₁ h₂ : List (Option S × Bool)) (s : S) :
    matchesOfHist (h₁ ++ h₂) s = matchesOfHist h₁ s + matchesOfHist h₂ s := by
  simp [matchesOfHist, List.countP_append]

theorem matchesOfHist_singleton {S : Type*} [DecidableEq S]
    (c : Option S) (b : Bool) (s : S) :
    matchesOfHist [(c, b)] s = if c = some s ∧ b = true then 1 else 0 := by
  by_cases h : c = some s ∧ b = true <;> simp [matchesOfHist, h]

/-- Enforce admissibility of a proposed server assignment against adjacency and remaining
capacity. -/
@[expose] def admissibleStep {S : Type*} [DecidableEq S]
    (cap : S → ℕ) (N : Finset S) (matched : S → ℕ) : Option S → Option S
  | some s => if s ∈ N ∧ matched s < cap s then some s else none
  | none => none

theorem admissibleStep_eq_some_iff {S : Type*} [DecidableEq S]
    {cap : S → ℕ} {N : Finset S} {matched : S → ℕ} {o : Option S} {s : S} :
    admissibleStep cap N matched o = some s ↔
      o = some s ∧ s ∈ N ∧ matched s < cap s := by
  cases o with
  | none => simp [admissibleStep]
  | some s' =>
    by_cases h : s' = s
    · subst h; simp [admissibleStep]
    · simp [admissibleStep, h]

@[simp] theorem admissibleStep_none {S : Type*} [DecidableEq S]
    (cap : S → ℕ) (N : Finset S) (matched : S → ℕ) :
    admissibleStep cap N matched none = none := rfl

theorem admissibleStep_some {S : Type*} [DecidableEq S]
    (cap : S → ℕ) (N : Finset S) (matched : S → ℕ) (s : S) :
    admissibleStep cap N matched (some s) =
      if s ∈ N ∧ matched s < cap s then some s else none := rfl

theorem admissibleStep_some_of_mem {S : Type*} [DecidableEq S]
    {cap : S → ℕ} {N : Finset S} {matched : S → ℕ} {s : S}
    (hs : s ∈ N) (hlt : matched s < cap s) :
    admissibleStep cap N matched (some s) = some s := by
  simp [admissibleStep, hs, hlt]

theorem admissibleStep_some_of_not {S : Type*} [DecidableEq S]
    {cap : S → ℕ} {N : Finset S} {matched : S → ℕ} {s : S}
    (h : ¬ (s ∈ N ∧ matched s < cap s)) :
    admissibleStep cap N matched (some s) = none := by
  simp [admissibleStep, h]

/-- A deterministic clairvoyant offline algorithm for a fixed horizon `T`: it may depend on the
entire graph in advance, processes requests in arrival order `0, ..., T - 1`, and at step `t`
sees only the past assignments and realized outcomes. -/
structure DetOfflineAlg (S : Type*) (T : ℕ) where
  /-- Assignment rule at request `t : Fin T` given the history of prior steps. -/
  choose : Fin T → List (Option S × Bool) → Option S

namespace DetOfflineAlg

/-- Execute `A` on instance `G` under edge realization `Z` for the first `t ≤ T` requests,
returning the length-`t` list of `(admissibleAssignment, succeeded)` outcomes. -/
@[expose] def runHistoryUpTo {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    (t : ℕ) → t ≤ T → List (Option S × Bool)
  | 0, _ => []
  | t + 1, ht =>
    let prev := runHistoryUpTo A G Z t (Nat.le_of_succ_le ht)
    let r : Fin T := ⟨t, ht⟩
    let c := admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev)
    let succ := match c with
      | some s => Z (s, r)
      | none => false
    prev ++ [(c, succ)]

/-- Complete execution history of `A` on `G` under realization `Z`. -/
@[expose] def runHistory {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    List (Option S × Bool) :=
  A.runHistoryUpTo G Z T le_rfl

/-- Admissible server assigned to request `r : Fin T` by `A` on `G` under realization `Z`. -/
@[expose] def assignmentAt {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (r : Fin T) : Option S :=
  let prev := A.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)
  admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev)

/-- Number of successful matches received by server `s` during the full execution of `A`. -/
@[expose] def matchCount {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (s : S) : ℕ :=
  matchesOfHist (A.runHistory G Z) s

/-- Total weighted reward (equals total matches when all weights are `1`) under realization `Z`. -/
@[expose] def totalReward {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) : ℝ :=
  ∑ s, G.weight s * (A.matchCount G Z s : ℝ)

/-- Expected total weighted reward of `A` on `G`. -/
@[expose] noncomputable def expectedReward {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) : ℝ :=
  pmfExpect G.edgePMF (fun Z ↦ A.totalReward G Z)

@[simp] theorem runHistoryUpTo_zero {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    A.runHistoryUpTo G Z 0 (Nat.zero_le T) = [] := rfl

theorem runHistory_eq_runHistoryUpTo {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    A.runHistory G Z = A.runHistoryUpTo G Z T le_rfl := rfl

theorem assignmentAt_eq_admissibleStep {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (r : Fin T) :
    A.assignmentAt G Z r =
      admissibleStep G.cap (G.neighbors r)
        (matchesOfHist (A.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)))
        (A.choose r (A.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2))) := rfl

theorem matchCount_eq_matchesOfHist {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    A.matchCount G Z s = matchesOfHist (A.runHistory G Z) s := rfl

theorem totalReward_eq_sum {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    A.totalReward G Z = ∑ s, G.weight s * (A.matchCount G Z s : ℝ) := rfl

theorem expectedReward_eq_pmfExpect {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    A.expectedReward G = pmfExpect G.edgePMF (fun Z ↦ A.totalReward G Z) := rfl

@[simp] theorem length_runHistoryUpTo {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (t : ℕ) (ht : t ≤ T) :
    (A.runHistoryUpTo G Z t ht).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runHistoryUpTo, ih]

theorem runHistoryUpTo_succ {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (t : ℕ) (ht : t + 1 ≤ T) :
    A.runHistoryUpTo G Z (t + 1) ht =
      A.runHistoryUpTo G Z t (Nat.le_of_succ_le ht) ++
        [(A.assignmentAt G Z ⟨t, ht⟩,
          match A.assignmentAt G Z ⟨t, ht⟩ with | some s => Z (s, ⟨t, ht⟩) | none => false)] :=
  rfl

/-- Causality of `runHistoryUpTo`: the prefix history of length `t` depends only on realizations
of requests strictly before `t`. -/
theorem runHistoryUpTo_congr_lt {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T)
    {Z₁ Z₂ : S × Fin T → Bool} {t : ℕ} (ht : t ≤ T)
    (hZ : ∀ s (r : Fin T), r.1 < t → Z₁ (s, r) = Z₂ (s, r)) :
    A.runHistoryUpTo G Z₁ t ht = A.runHistoryUpTo G Z₂ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : A.runHistoryUpTo G Z₁ t (Nat.le_of_succ_le ht) =
        A.runHistoryUpTo G Z₂ t (Nat.le_of_succ_le ht) :=
      ih (Nat.le_of_succ_le ht) (fun s r hr ↦ hZ s r (Nat.lt_succ_of_lt hr))
    simp only [runHistoryUpTo, hprev]
    congr 2
    cases h : admissibleStep G.cap (G.neighbors ⟨t, ht⟩)
        (matchesOfHist (A.runHistoryUpTo G Z₂ t (Nat.le_of_succ_le ht)))
        (A.choose ⟨t, ht⟩ (A.runHistoryUpTo G Z₂ t (Nat.le_of_succ_le ht))) with
    | none => rfl
    | some s =>
      simp only [hZ s ⟨t, ht⟩ (Nat.lt_succ_self t)]

theorem assignmentAt_congr_lt {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T)
    {Z₁ Z₂ : S × Fin T → Bool} (r : Fin T)
    (hZ : ∀ s (r' : Fin T), r'.1 < r.1 → Z₁ (s, r') = Z₂ (s, r')) :
    A.assignmentAt G Z₁ r = A.assignmentAt G Z₂ r := by
  simp only [assignmentAt, A.runHistoryUpTo_congr_lt G (Nat.le_of_lt r.2) hZ]

theorem matchesOfHist_runHistoryUpTo_le_cap {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (t : ℕ) (ht : t ≤ T) (s : S) :
    matchesOfHist (A.runHistoryUpTo G Z t ht) s ≤ G.cap s := by
  induction t with
  | zero => simp [runHistoryUpTo]
  | succ t ih =>
    rw [runHistoryUpTo_succ, matchesOfHist_append, matchesOfHist_singleton]
    have hprev := ih (Nat.le_of_succ_le ht)
    split_ifs with h
    · rcases h with ⟨hc, _⟩
      have hlt := (admissibleStep_eq_some_iff.mp hc).2.2
      change matchesOfHist (A.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) s < G.cap s at hlt
      omega
    · omega

theorem matchCount_le_cap {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    A.matchCount G Z s ≤ G.cap s :=
  A.matchesOfHist_runHistoryUpTo_le_cap G Z T le_rfl s

theorem assignmentAt_mem_neighbors {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    {r : Fin T} {s : S} (h : A.assignmentAt G Z r = some s) :
    s ∈ G.neighbors r :=
  (admissibleStep_eq_some_iff.mp h).2.1

theorem matchesOfHist_runHistoryUpTo_eq_sum {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool)
    (t : ℕ) (ht : t ≤ T) (s : S) :
    matchesOfHist (A.runHistoryUpTo G Z t ht) s =
      ∑ i : Fin t,
        if A.assignmentAt G Z ⟨i.1, lt_of_lt_of_le i.2 ht⟩ = some s ∧
            Z (s, ⟨i.1, lt_of_lt_of_le i.2 ht⟩) = true
        then 1 else 0 := by
  induction t with
  | zero => simp [runHistoryUpTo]
  | succ t ih =>
    rw [runHistoryUpTo_succ, matchesOfHist_append, matchesOfHist_singleton,
      ih (Nat.le_of_succ_le ht), Fin.sum_univ_castSucc]
    congr 1
    by_cases hc : A.assignmentAt G Z ⟨t, ht⟩ = some s
    · simp [hc]
    · simp [hc]

theorem matchCount_eq_sum {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) (s : S) :
    A.matchCount G Z s =
      ∑ r : Fin T, if A.assignmentAt G Z r = some s ∧ Z (s, r) = true then 1 else 0 :=
  A.matchesOfHist_runHistoryUpTo_eq_sum G Z T le_rfl s

/-- **Master linearity identity**: the expected number of matches of server `s` equals
`∑ r, p_{s, r} · Pr[A assigns r to s]`. -/
theorem expected_matchCount_eq_sum_assignProb {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (s : S) :
    pmfExpect G.edgePMF (fun Z ↦ (A.matchCount G Z s : ℝ)) =
      ∑ r : Fin T, G.prob s r *
        pmfExpect G.edgePMF (fun Z ↦ if A.assignmentAt G Z r = some s then (1 : ℝ) else 0) := by
  have hcast (Z : S × Fin T → Bool) :
      (A.matchCount G Z s : ℝ) =
        ∑ r : Fin T, (if Z (s, r) then (1 : ℝ) else 0) *
          (if A.assignmentAt G Z r = some s then (1 : ℝ) else 0) := by
    rw [A.matchCount_eq_sum G Z s, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases ha : A.assignmentAt G Z r = some s <;> cases hZ : Z (s, r) <;> simp [ha]
  simp_rw [hcast]
  rw [pmfExpect_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hind : ∀ (z : S × Fin T → Bool) (b : Bool),
      (if A.assignmentAt G (Function.update z (s, r) b) r = some s then (1 : ℝ) else 0) =
      (if A.assignmentAt G z r = some s then (1 : ℝ) else 0) := by
    intro z b
    have hEq := A.assignmentAt_congr_lt G r (Z₁ := Function.update z (s, r) b) (Z₂ := z)
      (fun s' r' hr' ↦ by
        have hne : (s', r') ≠ (s, r) := fun h ↦ by
          have := congrArg Prod.snd h
          exact (ne_of_lt hr') (congrArg Fin.val this)
        exact Function.update_of_ne hne b z)
    rw [hEq]
  have hcoord := pmfExpect_pi_coord_mul
    (p := fun e : S × Fin T ↦ bernoulliReal (G.prob e.1 e.2) (G.prob_mem_Icc e.1 e.2))
    (s, r) (fun Z ↦ if A.assignmentAt G Z r = some s then (1 : ℝ) else 0) hind
  simpa only [BMatchingInstance.edgePMF, toReal_bernoulliReal_true] using hcoord

theorem expectedReward_eq_sum_assignProb {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    A.expectedReward G =
      ∑ r : Fin T, ∑ s : S, G.weight s * G.prob s r *
        pmfExpect G.edgePMF (fun Z ↦ if A.assignmentAt G Z r = some s then (1 : ℝ) else 0) := by
  unfold expectedReward totalReward
  rw [pmfExpect_sum]
  simp_rw [pmfExpect_const_mul, A.expected_matchCount_eq_sum_assignProb G, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

theorem totalReward_nonneg {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    0 ≤ A.totalReward G Z :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (G.weight_nonneg s) (Nat.cast_nonneg _)

theorem totalReward_le_sum_weight_cap {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (Z : S × Fin T → Bool) :
    A.totalReward G Z ≤ ∑ s, G.weight s * (G.cap s : ℝ) :=
  Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.matchCount_le_cap G Z s)) (G.weight_nonneg s)

theorem expectedReward_nonneg {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    0 ≤ A.expectedReward G :=
  pmfExpect_nonneg G.edgePMF (fun Z ↦ A.totalReward_nonneg G Z)

theorem expectedReward_le_sum_weight_cap {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    A.expectedReward G ≤ ∑ s, G.weight s * (G.cap s : ℝ) := by
  calc A.expectedReward G
      ≤ pmfExpect G.edgePMF (fun _ ↦ ∑ s, G.weight s * (G.cap s : ℝ)) :=
        pmfExpect_mono G.edgePMF (fun Z ↦ A.totalReward_le_sum_weight_cap G Z)
    _ = ∑ s, G.weight s * (G.cap s : ℝ) := pmfExpect_const _ _

/-! ### Step-by-step sequential `PMF` execution semantics -/

/-- One sequential transition step of `A` on `G` at request `r`, flipping an independent
Bernoulli coin with probability `G.prob s r` when assigning to `s`. -/
@[expose] noncomputable def stepPMF {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (r : Fin T)
    (prev : List (Option S × Bool)) : PMF (List (Option S × Bool)) :=
  let c := admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev)
  match c with
  | some s => (bernoulliReal (G.prob s r) (G.prob_mem_Icc s r)).map
      (fun b ↦ prev ++ [(some s, b)])
  | none => PMF.pure (prev ++ [(none, false)])

/-- Sequential `PMF` distribution of the length-`t` execution history of `A` on `G`. -/
@[expose] noncomputable def runHistoryDist {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    (t : ℕ) → t ≤ T → PMF (List (Option S × Bool))
  | 0, _ => PMF.pure []
  | t + 1, ht => (runHistoryDist A G t (Nat.le_of_succ_le ht)).bind (A.stepPMF G ⟨t, ht⟩)

theorem stepPMF_eq_match {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (r : Fin T)
    (prev : List (Option S × Bool)) :
    A.stepPMF G r prev =
      match admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev) with
      | some s => (bernoulliReal (G.prob s r) (G.prob_mem_Icc s r)).map
          (fun b ↦ prev ++ [(some s, b)])
      | none => PMF.pure (prev ++ [(none, false)]) := rfl

theorem stepPMF_eq_pure_of_none {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (r : Fin T)
    (prev : List (Option S × Bool))
    (hc : admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev) = none) :
    A.stepPMF G r prev = PMF.pure (prev ++ [(none, false)]) := by
  simp [stepPMF, hc]

theorem stepPMF_eq_map_of_some {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (r : Fin T)
    (prev : List (Option S × Bool)) {s : S}
    (hc : admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev) = some s) :
    A.stepPMF G r prev =
      (bernoulliReal (G.prob s r) (G.prob_mem_Icc s r)).map (fun b ↦ prev ++ [(some s, b)]) := by
  simp [stepPMF, hc]

@[simp] theorem runHistoryDist_zero {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    A.runHistoryDist G 0 (Nat.zero_le T) = PMF.pure [] := rfl

theorem runHistoryDist_succ {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (t : ℕ) (ht : t + 1 ≤ T) :
    A.runHistoryDist G (t + 1) ht =
      (A.runHistoryDist G t (Nat.le_of_succ_le ht)).bind (A.stepPMF G ⟨t, ht⟩) := rfl

/-- **Equivalence of static realization and sequential coin-flip semantics**:
pushing `G.edgePMF` forward along `runHistoryUpTo` gives `runHistoryDist`. -/
theorem edgePMF_map_runHistoryUpTo {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) (t : ℕ) (ht : t ≤ T) :
    G.edgePMF.map (fun Z ↦ A.runHistoryUpTo G Z t ht) = A.runHistoryDist G t ht := by
  induction t with
  | zero =>
    change G.edgePMF.map (Function.const _ ([] : List (Option S × Bool))) = PMF.pure []
    exact PMF.map_const G.edgePMF []
  | succ t ih =>
    let P : S × Fin T → Prop := fun e ↦ e.2.1 < t
    let p : S × Fin T → PMF Bool :=
      fun e ↦ bernoulliReal (G.prob e.1 e.2) (G.prob_mem_Icc e.1 e.2)
    let r : Fin T := ⟨t, ht⟩
    let combineT : ({ e : S × Fin T // P e } → Bool) → ({ e : S × Fin T // ¬ P e } → Bool) →
        (S × Fin T → Bool) :=
      fun zPre zPost e ↦ if h : P e then zPre ⟨e, h⟩ else zPost ⟨e, h⟩
    have hsplit : G.edgePMF =
        (pi fun e : { e : S × Fin T // P e } ↦ p e.1).bind fun zPre ↦
          (pi fun e : { e : S × Fin T // ¬ P e } ↦ p e.1).map (combineT zPre) := by
      have h1 := Cslib.Probability.PMF.pi_map_piEquivPiSubtypeProd P p
      have h2 := congrArg (PMF.map fun pair ↦ combineT pair.1 pair.2) h1
      rw [PMF.map_comp, PMF.map_bind] at h2
      have hid : (fun pair : ({ e : S × Fin T // P e } → Bool) ×
          ({ e : S × Fin T // ¬ P e } → Bool) ↦ combineT pair.1 pair.2) ∘
          Equiv.piEquivPiSubtypeProd P (fun _ ↦ Bool) = id := by
        ext z e
        simp only [Function.comp_apply, Equiv.piEquivPiSubtypeProd_apply, id_eq, combineT]
        split_ifs <;> rfl
      rw [hid, PMF.map_id] at h2
      simpa only [BMatchingInstance.edgePMF, p, PMF.map_comp, Function.comp_def] using h2
    have hpre_eq : ∀ zPre zPost₁ zPost₂,
        A.runHistoryUpTo G (combineT zPre zPost₁) t (Nat.le_of_succ_le ht) =
        A.runHistoryUpTo G (combineT zPre zPost₂) t (Nat.le_of_succ_le ht) := by
      intro zPre zPost₁ zPost₂
      exact A.runHistoryUpTo_congr_lt G (Nat.le_of_succ_le ht) fun s r' hr' ↦ by
        simp [combineT, P, hr']
    have hstep_map : ∀ zPre,
        ((pi fun e : { e : S × Fin T // ¬ P e } ↦ p e.1).map (combineT zPre)).map
          (fun Z ↦ A.runHistoryUpTo G Z (t + 1) ht) =
        A.stepPMF G r (A.runHistoryUpTo G (combineT zPre (fun _ ↦ false)) t
          (Nat.le_of_succ_le ht)) := by
      intro zPre
      rw [PMF.map_comp]
      set prev := A.runHistoryUpTo G (combineT zPre (fun _ ↦ false)) t (Nat.le_of_succ_le ht)
      have hfun : ((fun Z ↦ A.runHistoryUpTo G Z (t + 1) ht) ∘ combineT zPre) =
          fun zPost ↦
            let c := admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev)
            prev ++ [(c, match c with
              | some s => zPost ⟨(s, r), by simp [P, r]⟩
              | none => false)] := by
        funext zPost
        have hp' : A.runHistoryUpTo G (combineT zPre zPost) t (Nat.le_of_succ_le ht) = prev :=
          hpre_eq zPre zPost (fun _ ↦ false)
        simp only [Function.comp_apply, runHistoryUpTo, hp', r]
        cases h : admissibleStep G.cap (G.neighbors ⟨t, ht⟩) (matchesOfHist prev)
            (A.choose ⟨t, ht⟩ prev) with
        | none => rfl
        | some s =>
          have hnot : ¬ P (s, ⟨t, ht⟩) := by simp [P]
          simp [combineT, hnot]
      rw [hfun]
      unfold stepPMF
      dsimp only
      cases h : admissibleStep G.cap (G.neighbors r) (matchesOfHist prev) (A.choose r prev) with
      | none =>
        change PMF.map (Function.const _ (prev ++ [(none, false)])) _ = PMF.pure _
        exact PMF.map_const _ _
      | some s =>
        have hcomp : (fun zPost : { e : S × Fin T // ¬ P e } → Bool ↦
              prev ++ [(some s, zPost ⟨(s, r), by simp [P, r]⟩)]) =
            (fun b ↦ prev ++ [(some s, b)]) ∘
              (fun zPost : { e : S × Fin T // ¬ P e } → Bool ↦
                zPost ⟨(s, r), by simp [P, r]⟩) := rfl
        rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.pi_map_eval]
    have hpre_dist : (pi fun e : { e : S × Fin T // P e } ↦ p e.1).map
        (fun zPre ↦ A.runHistoryUpTo G (combineT zPre (fun _ ↦ false)) t
          (Nat.le_of_succ_le ht)) = A.runHistoryDist G t (Nat.le_of_succ_le ht) := by
      rw [← ih (Nat.le_of_succ_le ht)]
      conv_rhs => rw [hsplit]
      rw [PMF.map_bind]
      have hconst (zPre : { e : S × Fin T // P e } → Bool) :
          ((pi fun e : { e : S × Fin T // ¬ P e } ↦ p e.1).map (combineT zPre)).map
            (fun Z ↦ A.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) =
          PMF.pure (A.runHistoryUpTo G (combineT zPre (fun _ ↦ false)) t
            (Nat.le_of_succ_le ht)) := by
        rw [PMF.map_comp]
        have heq : ((fun Z ↦ A.runHistoryUpTo G Z t (Nat.le_of_succ_le ht)) ∘ combineT zPre) =
            Function.const _ (A.runHistoryUpTo G (combineT zPre (fun _ ↦ false)) t
              (Nat.le_of_succ_le ht)) := by
          funext zPost
          exact hpre_eq zPre zPost (fun _ ↦ false)
        rw [heq]
        exact PMF.map_const _ _
      simp_rw [hconst]
      rw [← PMF.bind_pure_comp]
      rfl
    conv_lhs => rw [hsplit]
    rw [PMF.map_bind]
    simp_rw [hstep_map]
    rw [runHistoryDist, ← hpre_dist, PMF.bind_map]
    rfl

/-- Expected reward expressed directly as a `tsum` over the sequential distribution
`runHistoryDist`. -/
theorem expectedReward_eq_tsum_runHistoryDist {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOfflineAlg S T) (G : BMatchingInstance S T) :
    A.expectedReward G =
      ∑' h : List (Option S × Bool),
        (A.runHistoryDist G T le_rfl h).toReal *
          ∑ s, G.weight s * (matchesOfHist h s : ℝ) := by
  rw [← A.edgePMF_map_runHistoryUpTo G T le_rfl]
  rw [tsum_map_toReal_mul (Set.toFinite _) (fun Z ↦ A.runHistoryUpTo G Z T le_rfl)
    (fun h ↦ ∑ s, G.weight s * (matchesOfHist h s : ℝ))]
  rw [tsum_fintype]
  rfl

end DetOfflineAlg

/-! ### Causal deterministic and randomized online algorithms -/

/-- A deterministic online algorithm on server set `S`: knowing capacities and weights in advance,
when each request arrives it sees only the history of previously revealed neighborhoods,
probabilities, assignments, and success outcomes, together with the current request's
neighborhood and probabilities. -/
structure DetOnlineAlg (S : Type*) where
  /-- Online assignment rule for the newly arrived request. -/
  choose : (cap : S → ℕ) → (weight : S → ℝ) →
    (hist : List (Finset S × (S → ℝ) × Option S × Bool)) →
    (curN : Finset S) → (curP : S → ℝ) → Option S

namespace DetOnlineAlg

/-- Enrich an offline execution history of length `≤ T` with the revealed neighborhoods and
probabilities of the corresponding prefix of `G`. -/
@[expose] def enrichHist {S : Type*} {T : ℕ} (G : BMatchingInstance S T)
    (hist : List (Option S × Bool)) :
    List (Finset S × (S → ℝ) × Option S × Bool) :=
  (List.range hist.length).zipWith
    (fun i ao ↦
      if h : i < T then (G.neighbors ⟨i, h⟩, fun s ↦ G.prob s ⟨i, h⟩, ao.1, ao.2)
      else (∅, fun _ ↦ 0, ao.1, ao.2))
    hist

/-- View a deterministic online algorithm as an offline algorithm on any concrete instance `G`. -/
@[expose] def toOffline {S : Type*} {T : ℕ} (A : DetOnlineAlg S)
    (G : BMatchingInstance S T) : DetOfflineAlg S T where
  choose t hist := A.choose G.cap G.weight (enrichHist G hist) (G.neighbors t) (fun s ↦ G.prob s t)

/-- Expected total weighted reward of a deterministic online algorithm `A` on `G`. -/
@[expose] noncomputable def expectedReward {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOnlineAlg S) (G : BMatchingInstance S T) : ℝ :=
  (A.toOffline G).expectedReward G

@[simp] theorem enrichHist_nil {S : Type*} {T : ℕ} (G : BMatchingInstance S T) :
    enrichHist G [] = [] := rfl

@[simp] theorem enrichHist_length {S : Type*} {T : ℕ} (G : BMatchingInstance S T)
    (hist : List (Option S × Bool)) :
    (enrichHist G hist).length = hist.length := by
  simp [enrichHist]

theorem enrichHist_map_outcome {S : Type*} {T : ℕ} (G : BMatchingInstance S T)
    (hist : List (Option S × Bool)) :
    (enrichHist G hist).map (fun e ↦ e.2.2) = hist := by
  unfold enrichHist
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
  split_ifs <;> rfl

theorem enrichHist_congr_prefix {S : Type*} {T₁ T₂ : ℕ}
    (G₁ : BMatchingInstance S T₁) (G₂ : BMatchingInstance S T₂)
    (hist : List (Option S × Bool)) (hT₁ : hist.length ≤ T₁) (hT₂ : hist.length ≤ T₂)
    (hN : ∀ (i : ℕ) (h₁ : i < T₁) (h₂ : i < T₂), i < hist.length →
      G₁.neighbors ⟨i, h₁⟩ = G₂.neighbors ⟨i, h₂⟩)
    (hP : ∀ s (i : ℕ) (h₁ : i < T₁) (h₂ : i < T₂), i < hist.length →
      G₁.prob s ⟨i, h₁⟩ = G₂.prob s ⟨i, h₂⟩) :
    enrichHist G₁ hist = enrichHist G₂ hist := by
  unfold enrichHist
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < hist.length := by simpa using hi₁
  have h₁ : i < T₁ := lt_of_lt_of_le hi hT₁
  have h₂ : i < T₂ := lt_of_lt_of_le hi hT₂
  simp only [List.getElem_zipWith, List.getElem_range, dite_eq_left h₁, dite_eq_left h₂]
  exact Prod.ext (hN i h₁ h₂ hi) (Prod.ext (funext fun s ↦ hP s i h₁ h₂ hi) rfl)

theorem enrichHist_append_singleton {S : Type*} {T : ℕ} (G : BMatchingInstance S T)
    (h : List (Option S × Bool)) (hlen : h.length < T) (ao : Option S × Bool) :
    enrichHist G (h ++ [ao]) =
      enrichHist G h ++
        [(G.neighbors ⟨h.length, hlen⟩, (fun s ↦ G.prob s ⟨h.length, hlen⟩), ao.1, ao.2)] := by
  unfold enrichHist
  rw [List.length_append, List.length_singleton, List.range_succ, List.zipWith_append (by simp)]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, dite_eq_left hlen]

theorem toOffline_choose {S : Type*} {T : ℕ} (A : DetOnlineAlg S)
    (G : BMatchingInstance S T) (r : Fin T) (hist : List (Option S × Bool)) :
    (A.toOffline G).choose r hist =
      A.choose G.cap G.weight (enrichHist G hist) (G.neighbors r) (fun s ↦ G.prob s r) := rfl

theorem expectedReward_eq_toOffline {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOnlineAlg S) (G : BMatchingInstance S T) :
    A.expectedReward G = (A.toOffline G).expectedReward G := rfl

/-- **Online causality**: if two instances agree on capacities, weights, and all requests
`0, ..., t - 1`, and realizations agree on requests `< t`, then `A` produces identical prefix
histories of length `t`. -/
theorem runHistoryUpTo_congr_prefix {S : Type*} [DecidableEq S] {T : ℕ}
    (A : DetOnlineAlg S) {G₁ G₂ : BMatchingInstance S T}
    (hcap : G₁.cap = G₂.cap) (hweight : G₁.weight = G₂.weight)
    {Z₁ Z₂ : S × Fin T → Bool} {t : ℕ} (ht : t ≤ T)
    (hN : ∀ (r : Fin T), r.1 < t → G₁.neighbors r = G₂.neighbors r)
    (hP : ∀ s (r : Fin T), r.1 < t → G₁.prob s r = G₂.prob s r)
    (hZ : ∀ s (r : Fin T), r.1 < t → Z₁ (s, r) = Z₂ (s, r)) :
    (A.toOffline G₁).runHistoryUpTo G₁ Z₁ t ht =
      (A.toOffline G₂).runHistoryUpTo G₂ Z₂ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : (A.toOffline G₁).runHistoryUpTo G₁ Z₁ t (Nat.le_of_succ_le ht) =
        (A.toOffline G₂).runHistoryUpTo G₂ Z₂ t (Nat.le_of_succ_le ht) :=
      ih (Nat.le_of_succ_le ht)
        (fun r hr ↦ hN r (Nat.lt_succ_of_lt hr))
        (fun s r hr ↦ hP s r (Nat.lt_succ_of_lt hr))
        (fun s r hr ↦ hZ s r (Nat.lt_succ_of_lt hr))
    set prev := (A.toOffline G₂).runHistoryUpTo G₂ Z₂ t (Nat.le_of_succ_le ht)
    have hlen : prev.length = t := (A.toOffline G₂).length_runHistoryUpTo G₂ Z₂ t _
    have henrich : enrichHist G₁ prev = enrichHist G₂ prev := by
      unfold enrichHist
      rw [hlen]
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_zipWith, List.getElem_range]
      have hiT : i < T := lt_of_lt_of_le (by simpa [hlen] using hi₁) (Nat.le_of_succ_le ht)
      have hit : i < t + 1 := Nat.lt_succ_of_lt (by simpa [hlen] using hi₁)
      simp only [dite_eq_left hiT]
      refine Prod.ext (hN ⟨i, hiT⟩ hit) (Prod.ext (funext fun s ↦ hP s ⟨i, hiT⟩ hit) rfl)
    have hcurN : G₁.neighbors ⟨t, ht⟩ = G₂.neighbors ⟨t, ht⟩ := hN ⟨t, ht⟩ (Nat.lt_succ_self t)
    have hcurP : (fun s ↦ G₁.prob s ⟨t, ht⟩) = (fun s ↦ G₂.prob s ⟨t, ht⟩) :=
      funext fun s ↦ hP s ⟨t, ht⟩ (Nat.lt_succ_self t)
    change (A.toOffline G₁).runHistoryUpTo G₁ Z₁ t (Nat.le_of_succ_le ht) ++
        [(admissibleStep G₁.cap (G₁.neighbors ⟨t, ht⟩)
            (matchesOfHist ((A.toOffline G₁).runHistoryUpTo G₁ Z₁ t (Nat.le_of_succ_le ht)))
            ((A.toOffline G₁).choose ⟨t, ht⟩
              ((A.toOffline G₁).runHistoryUpTo G₁ Z₁ t (Nat.le_of_succ_le ht))),
          match admissibleStep G₁.cap (G₁.neighbors ⟨t, ht⟩)
              (matchesOfHist ((A.toOffline G₁).runHistoryUpTo G₁ Z₁ t (Nat.le_of_succ_le ht)))
              ((A.toOffline G₁).choose ⟨t, ht⟩
                ((A.toOffline G₁).runHistoryUpTo G₁ Z₁ t (Nat.le_of_succ_le ht))) with
          | some s => Z₁ (s, ⟨t, ht⟩)
          | none => false)] =
      prev ++
        [(admissibleStep G₂.cap (G₂.neighbors ⟨t, ht⟩) (matchesOfHist prev)
            ((A.toOffline G₂).choose ⟨t, ht⟩ prev),
          match admissibleStep G₂.cap (G₂.neighbors ⟨t, ht⟩) (matchesOfHist prev)
              ((A.toOffline G₂).choose ⟨t, ht⟩ prev) with
          | some s => Z₂ (s, ⟨t, ht⟩)
          | none => false)]
    have hc_eq :
        admissibleStep G₁.cap (G₁.neighbors ⟨t, ht⟩) (matchesOfHist prev)
          ((A.toOffline G₁).choose ⟨t, ht⟩ prev) =
        admissibleStep G₂.cap (G₂.neighbors ⟨t, ht⟩) (matchesOfHist prev)
          ((A.toOffline G₂).choose ⟨t, ht⟩ prev) := by
      rw [hcap, hcurN]
      simp only [toOffline, hcap, hweight, henrich, hcurN, hcurP]
    rw [hprev, hc_eq]
    cases admissibleStep G₂.cap (G₂.neighbors ⟨t, ht⟩) (matchesOfHist prev)
        ((A.toOffline G₂).choose ⟨t, ht⟩ prev) with
    | none => rfl
    | some s =>
      simp only [hZ s ⟨t, ht⟩ (Nat.lt_succ_self t)]

end DetOnlineAlg

/-- Number of successful matches of server `s` recorded in an enriched online history. -/
@[expose] def matchesOfEnrichedHist {S : Type*} [DecidableEq S]
    (hist : List (Finset S × (S → ℝ) × Option S × Bool)) (s : S) : ℕ :=
  hist.countP (fun e ↦ decide (e.2.2.1 = some s ∧ e.2.2.2 = true))

@[simp] theorem matchesOfEnrichedHist_nil {S : Type*} [DecidableEq S] (s : S) :
    matchesOfEnrichedHist ([] : List (Finset S × (S → ℝ) × Option S × Bool)) s = 0 := rfl

/-- Current load `l_s` (sum of edge probabilities of requests assigned to `s`) recorded in an
enriched online history. -/
@[expose] def loadOfEnrichedHist {S : Type*} [DecidableEq S]
    (hist : List (Finset S × (S → ℝ) × Option S × Bool)) (s : S) : ℝ :=
  (hist.map fun e ↦ if e.2.2.1 = some s then e.2.1 s else 0).sum

@[simp] theorem loadOfEnrichedHist_nil {S : Type*} [DecidableEq S] (s : S) :
    loadOfEnrichedHist ([] : List (Finset S × (S → ℝ) × Option S × Bool)) s = 0 := rfl

theorem loadOfEnrichedHist_append {S : Type*} [DecidableEq S]
    (h₁ h₂ : List (Finset S × (S → ℝ) × Option S × Bool)) (s : S) :
    loadOfEnrichedHist (h₁ ++ h₂) s = loadOfEnrichedHist h₁ s + loadOfEnrichedHist h₂ s := by
  simp [loadOfEnrichedHist, List.map_append, List.sum_append]

theorem loadOfEnrichedHist_singleton {S : Type*} [DecidableEq S]
    (N : Finset S) (p : S → ℝ) (ao : Option S × Bool) (s : S) :
    loadOfEnrichedHist [(N, p, ao)] s = if ao.1 = some s then p s else 0 := by
  simp [loadOfEnrichedHist]

theorem matchesOfEnrichedHist_enrichHist {S : Type*} [DecidableEq S] {T : ℕ}
    (G : BMatchingInstance S T) (hist : List (Option S × Bool)) (s : S) :
    matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) s = matchesOfHist hist s := by
  unfold matchesOfEnrichedHist matchesOfHist
  conv_rhs => rw [← DetOnlineAlg.enrichHist_map_outcome G hist, List.countP_map]
  rfl

/-- A randomized online algorithm against an oblivious adversary: a discrete distribution (`PMF`)
over deterministic online algorithms. -/
abbrev RandOnlineAlg (S : Type*) := PMF (DetOnlineAlg S)

namespace RandOnlineAlg

/-- Expected total weighted reward of a randomized online algorithm `μ` on `G`. -/
@[expose] noncomputable def expectedReward {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (μ : RandOnlineAlg S) (G : BMatchingInstance S T) : ℝ :=
  ∑' A, (μ A).toReal * A.expectedReward G

theorem summable_expectedReward {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (μ : RandOnlineAlg S) (G : BMatchingInstance S T) :
    Summable fun A ↦ (μ A).toReal * A.expectedReward G := by
  let B : ℝ := ∑ s, G.weight s * (G.cap s : ℝ)
  have hsum : Summable fun A ↦ (μ A).toReal * B :=
    (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).mul_right B
  refine Summable.of_nonneg_of_le (fun A ↦ mul_nonneg ENNReal.toReal_nonneg
    ((A.toOffline G).expectedReward_nonneg G)) (fun A ↦ ?_) hsum
  exact mul_le_mul_of_nonneg_left ((A.toOffline G).expectedReward_le_sum_weight_cap G)
    ENNReal.toReal_nonneg

theorem expectedReward_pure {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (A : DetOnlineAlg S) (G : BMatchingInstance S T) :
    expectedReward (PMF.pure A) G = A.expectedReward G := by
  classical
  unfold expectedReward
  rw [tsum_eq_single A]
  · simp [PMF.pure_apply]
  · intro B hBA
    simp [PMF.pure_apply, hBA]

theorem expectedReward_nonneg {S : Type*} [Fintype S] [DecidableEq S] {T : ℕ}
    (μ : RandOnlineAlg S) (G : BMatchingInstance S T) :
    0 ≤ μ.expectedReward G :=
  tsum_nonneg fun A ↦ mul_nonneg ENNReal.toReal_nonneg ((A.toOffline G).expectedReward_nonneg G)

/-- **Yao's minimax principle (easy direction)**: if every deterministic online algorithm has
average expected reward at most `B` over a finite family of instances `G i` weighted by `ν`,
then every randomized online algorithm has average expected reward at most `B` and hence
expected reward at most `B` on some instance in the support of `ν`. -/
theorem avg_expectedReward_le {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] {T : ℕ}
    (ν : PMF ι) (G : ι → BMatchingInstance S T) {B : ℝ}
    (hdet : ∀ A : DetOnlineAlg S, pmfExpect ν (fun i ↦ A.expectedReward (G i)) ≤ B)
    (μ : RandOnlineAlg S) :
    pmfExpect ν (fun i ↦ μ.expectedReward (G i)) ≤ B := by
  unfold pmfExpect expectedReward
  have hswap : ∑ i, (ν i).toReal * (∑' A, (μ A).toReal * A.expectedReward (G i)) =
      ∑' A, (μ A).toReal * ∑ i, (ν i).toReal * A.expectedReward (G i) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ (μ.summable_expectedReward (G i)).mul_left _)]
    refine tsum_congr fun A ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]
  have htsum1 : ∑' A, (μ A).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun A ↦ PMF.apply_ne_top μ A), μ.tsum_coe, ENNReal.toReal_one]
  have hsumB : Summable fun A ↦ (μ A).toReal * B :=
    (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).mul_right B
  have hsumLHS : Summable fun A ↦ (μ A).toReal * ∑ i, (ν i).toReal * A.expectedReward (G i) := by
    have heq : (fun A ↦ (μ A).toReal * ∑ i, (ν i).toReal * A.expectedReward (G i)) =
        fun A ↦ ∑ i, (ν i).toReal * ((μ A).toReal * A.expectedReward (G i)) := by
      ext A
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact summable_sum fun i _ ↦ (μ.summable_expectedReward (G i)).mul_left _
  calc ∑' A, (μ A).toReal * ∑ i, (ν i).toReal * A.expectedReward (G i)
      ≤ ∑' A, (μ A).toReal * B :=
        hsumLHS.tsum_le_tsum (fun A ↦ mul_le_mul_of_nonneg_left (hdet A) ENNReal.toReal_nonneg)
          hsumB
    _ = (∑' A, (μ A).toReal) * B := tsum_mul_right
    _ = B := by rw [htsum1, one_mul]

theorem exists_expectedReward_le {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [Nonempty ι] {T : ℕ} (G : ι → BMatchingInstance S T) {B : ℝ}
    (hdet : ∀ A : DetOnlineAlg S, (∑ i, A.expectedReward (G i)) / (Fintype.card ι : ℝ) ≤ B)
    (μ : RandOnlineAlg S) :
    ∃ i : ι, μ.expectedReward (G i) ≤ B := by
  have hcard_ne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ν : PMF ι := PMF.ofFintype (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard_ne
      (ENNReal.natCast_ne_top _)])
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hν (f : ι → ℝ) : pmfExpect ν f = (∑ i, f i) / (Fintype.card ι : ℝ) := by
    simp only [pmfExpect, ν, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, ← Finset.sum_div]
  have havg : (∑ i, μ.expectedReward (G i)) / (Fintype.card ι : ℝ) ≤ B := by
    rw [← hν]
    exact avg_expectedReward_le ν G (fun A ↦ by rw [hν]; exact hdet A) μ
  by_contra hall
  push Not at hall
  have hgt : B * (Fintype.card ι : ℝ) < ∑ i, μ.expectedReward (G i) := by
    calc B * (Fintype.card ι : ℝ)
        = ∑ _i : ι, B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ i : ι, μ.expectedReward (G i) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
  have : B < (∑ i, μ.expectedReward (G i)) / (Fintype.card ι : ℝ) :=
    (lt_div_iff₀ hcard_pos).mpr hgt
  linarith

end RandOnlineAlg

end Papers.arxiv_2411_16947
