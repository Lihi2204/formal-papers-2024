module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.MWU
public import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Universe Subsampling, Bounded-Frequency Reduction, and MPC Greedy

This file formalizes the three reduction primitives used to assemble the main theorems of Bui and
Vu (`main.tex:127, 140, 290-301`):

1. **Tag-dispatched MPC composition (`dispatchSteps`)**: executes a data-dependent sub-protocol
   indexed by a shared finite tag `t : Fin K` stored in every machine's memory, preserving exact
   distributions and `WithinStrictBandwidth` bounds.
2. **McGregor–Vu universe subsampling (`main.tex:290-297`)**: proves an additive Chernoff bound
   via `CslibFrontier.Probability.Chernoff` and shows that independent `Bernoulli(p)` sampling
   reduces the active universe to `O((m + d log m) / (c_k ε²))` elements while preserving every
   `β`-approximation up to `-2ε` with probability `≥ 1 - m^(-d)`, plus a constructive `O(log m)`-
   round MPC implementation using uniform coins.
3. **McGregor–Tench–Vu bounded-frequency top-sets reduction (`main.tex:298-301`)**: proves from
   scratch that restricting to the `min m (k + ⌈k f / η⌉)` largest sets preserves `(1 - η) OPT_k`,
   with a constructive `O(log m)`-round MPC protocol.
4. **Constructive MPC greedy simulation (`main.tex:140`)**: simulates
   `Cslib.Algorithms.Lean.Submodular.submodularGreedy` deterministically in `O(k log m)` rounds
   under `WithinStrictBandwidth`, giving `(1 - e⁻¹) OPT_k` whenever `1 / ε ≥ N / 10`.

## Main definitions

* `dispatchRound`, `dispatchSteps`: state-tagged MPC protocol dispatcher.
* `bernoulliPMF`, `subsamplePMF`, `subsampledSet`, `subsampleFamily`, `reindexedSubsample`:
  independent universe subsampling distribution and reindexed sub-instance.
* `subsampleTargetBound`, `subsampleSteps`: constructive `O(log m)`-round MPC subsampling stage.
* `boundedFreqKeepCount`, `selectTopSetsProtocol`: bounded-frequency reduction and MPC protocol.
* `mpcGreedyProtocol`: deterministic `O(k log m)`-round MPC simulation of `submodularGreedy`.

## Main results

* `dispatchSteps_spec`: exact distribution and `WithinStrictBandwidth` theorem for `dispatchSteps`.
* `subsample_preserves_approx`, `approx_of_subsample_good`, `subsampleSteps_spec`: McGregor–Vu
  subsampling concentration and MPC protocol correctness.
* `bounded_freq_top_sets_opt`, `selectTopSetsProtocol_spec`: McGregor–Tench–Vu top-sets theorem
  and MPC selection protocol.
* `mpcGreedyProtocol_spec`: deterministic `(1 - e⁻¹) OPT_k` MPC greedy guarantee via
  `Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Tag-Dispatched MPC Protocol Combinator -/

/-- Execute one round of a tag-indexed family `r : Fin K → MPCRound m`, dispatching on the `wTag`-
bit natural tag stored at the head of each machine's memory while preserving that tag prefix. -/
@[expose] noncomputable def dispatchRound {m : ℕ} (K wTag : ℕ) (r : Fin K → MPCRound m) :
    MPCRound m where
  Coin := fun u ↦ (t : Fin K) → (r t).Coin u
  coinDist := fun u ↦ pi (fun t : Fin K ↦ (r t).coinDist u)
  send := fun u mem c v ↦
    let tag := decodeNat (mem.take wTag)
    if ht : tag < K then (r ⟨tag, ht⟩).send u (mem.drop wTag) (c ⟨tag, ht⟩) v else []
  update := fun v mem c inbox ↦
    let tagBits := mem.take wTag
    let tag := decodeNat tagBits
    if ht : tag < K then
      tagBits ++ (r ⟨tag, ht⟩).update v (mem.drop wTag) (c ⟨tag, ht⟩) inbox
    else mem

/-- Execute a `R`-round tag-indexed family of MPC protocols `steps : Fin K → List (MPCRound m)`
(each of length `R`), reading the shared tag `t : Fin K` from the leading `wTag` bits of memory. -/
@[expose] noncomputable def dispatchSteps {m : ℕ} (K wTag R : ℕ)
    (steps : Fin K → List (MPCRound m)) : List (MPCRound m) :=
  (List.finRange R).map fun idx ↦
    dispatchRound K wTag fun t ↦
      if h : idx.val < (steps t).length then (steps t)[idx.val]'h
      else MPCRound.det (fun _ _ _ ↦ []) (fun _ mem _ ↦ mem)

/-- Exact round count of `dispatchSteps`. -/
@[simp] theorem length_dispatchSteps {m : ℕ} (K wTag R : ℕ)
    (steps : Fin K → List (MPCRound m)) :
    (dispatchSteps K wTag R steps).length = R := by
  simp [dispatchSteps]

/-- Marginal projection identity: projecting a product of products onto one coordinate `t₀` gives
the product of the `t₀`-th distributions. -/
private theorem pi_pi_map_eval {m K : ℕ} {α : Fin m → Fin K → Type*}
    [∀ u t, Finite (α u t)] (p : ∀ u t, PMF (α u t)) (t₀ : Fin K) :
    (pi (fun u : Fin m ↦ pi (fun t : Fin K ↦ p u t))).map (fun c u ↦ c u t₀) =
      pi (fun u : Fin m ↦ p u t₀) := by
  have : ∀ u : Fin m, Finite ((t : Fin K) → α u t) := fun _ ↦ inferInstance
  have : ∀ u : Fin m, Finite (α u t₀) := fun _ ↦ inferInstance
  rw [← pi_map (f := fun (u : Fin m) (g : (t : Fin K) → α u t) ↦ g t₀)]
  congr 1; funext u
  exact pi_map_eval (fun t ↦ p u t) t₀

/-- Single-round execution for `dispatchRound`. -/
theorem dispatchRound_spec {m K wTag : ℕ} (r : Fin K → MPCRound m) (t₀ : Fin K)
    (ht₀ : t₀.val < 2 ^ wTag) (pay : Fin m → List Bool) :
    let tagBits := encodeNat wTag t₀.val
    (dispatchRound K wTag r).step (fun u ↦ tagBits ++ pay u) =
      ((r t₀).step pay).map (fun pay' u ↦ tagBits ++ pay' u) := by
  intro tagBits
  have htag_len : tagBits.length = wTag := length_encodeNat wTag t₀.val
  have htag_dec : decodeNat tagBits = t₀.val := decodeNat_encodeNat ht₀
  have hsend_eq_t : ∀ (u v : Fin m) (t : Fin K) (q : List Bool)
      (c' : (k : Fin K) → (r k).Coin u),
      t = t₀ → (r t).send u q (c' t) v = (r t₀).send u q (c' t₀) v := by
    rintro _ _ _ _ _ rfl; rfl
  have hupd_eq_t : ∀ (v : Fin m) (t : Fin K) (q : List Bool)
      (c' : (k : Fin K) → (r k).Coin v) (inbox : Fin m → List Bool),
      t = t₀ → (r t).update v q (c' t) inbox = (r t₀).update v q (c' t₀) inbox := by
    rintro _ _ _ _ _ rfl; rfl
  have htd : ∀ q : List Bool, decodeNat ((tagBits ++ q).take wTag) = t₀.val := fun q ↦ by
    rw [List.take_left' htag_len, htag_dec]
  have hfn :
      (dispatchRound K wTag r).nextMem (fun u ↦ tagBits ++ pay u) =
      (fun c : (u : Fin m) → (t : Fin K) → (r t).Coin u ↦ fun v : Fin m ↦
        tagBits ++ (r t₀).update v (pay v) (c v t₀) (fun u ↦ (r t₀).send u (pay u) (c u t₀) v))
          := by
    funext c v
    rw [show (dispatchRound K wTag r).nextMem (fun u ↦ tagBits ++ pay u) c v =
        (dispatchRound K wTag r).update v (tagBits ++ pay v) (c v)
          (fun u ↦ (dispatchRound K wTag r).send u (tagBits ++ pay u) (c u) v) from
        MPCRound.nextMem_apply _ _ _ _]
    dsimp only [dispatchRound]
    have hlt_v : decodeNat ((tagBits ++ pay v).take wTag) < K := by
      rw [htd]; exact t₀.isLt
    simp only [hlt_v, ↓reduceDIte]
    refine congrArg₂ (· ++ ·) (List.take_left' htag_len) ?_
    rw [hupd_eq_t v ⟨decodeNat ((tagBits ++ pay v).take wTag), hlt_v⟩
      ((tagBits ++ pay v).drop wTag) (c v) _ (Fin.ext (htd (pay v)))]
    rw [List.drop_left' htag_len]
    congr 1; funext u
    have hlt_u : decodeNat ((tagBits ++ pay u).take wTag) < K := by
      rw [htd]; exact t₀.isLt
    simp only [hlt_u, ↓reduceDIte]
    rw [hsend_eq_t u v ⟨decodeNat ((tagBits ++ pay u).take wTag), hlt_u⟩
      ((tagBits ++ pay u).drop wTag) (c u) (Fin.ext (htd (pay u)))]
    rw [List.drop_left' htag_len]
  have hcomp :
      (fun c : (u : Fin m) → (t : Fin K) → (r t).Coin u ↦ fun v : Fin m ↦
        tagBits ++ (r t₀).update v (pay v) (c v t₀)
          (fun u ↦ (r t₀).send u (pay u) (c u t₀) v)) =
      (fun pay' v ↦ tagBits ++ pay' v) ∘
        (fun c' : (u : Fin m) → (r t₀).Coin u ↦ (r t₀).nextMem pay c') ∘
        (fun c : (u : Fin m) → (t : Fin K) → (r t).Coin u ↦ fun u ↦ c u t₀) := rfl
  have : ∀ u t, Finite ((r t).Coin u) := fun u t ↦
    @Finite.of_fintype _ ((r t).fintypeCoin u)
  rw [MPCRound.step_eq_map, MPCRound.step_eq_map, hfn, hcomp]
  dsimp only [dispatchRound]
  rw [← PMF.map_comp, ← PMF.map_comp, pi_pi_map_eval]

/-- `PMF.bind` depends on its continuation only on the support of the base `PMF`. -/
private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- Multi-round correctness and strict symmetric bandwidth preservation for `dispatchSteps`. -/
theorem dispatchSteps_spec {m K wTag R B : ℕ} (steps : Fin K → List (MPCRound m))
    (hlen : ∀ t : Fin K, (steps t).length = R) (t₀ : Fin K) (ht₀ : t₀.val < 2 ^ wTag)
    (pay : Fin m → List Bool)
    (hbw : WithinStrictBandwidth B (steps t₀) pay) :
    let tagBits := encodeNat wTag t₀.val
    runSteps (dispatchSteps K wTag R steps) (fun u ↦ tagBits ++ pay u) =
      (runSteps (steps t₀) pay).map (fun pay' u ↦ tagBits ++ pay' u) ∧
    WithinStrictBandwidth (wTag + B) (dispatchSteps K wTag R steps) (fun u ↦ tagBits ++ pay u) := by
  intro tagBits
  have htag_len : tagBits.length = wTag := length_encodeNat wTag t₀.val
  have htag_dec : decodeNat tagBits = t₀.val := decodeNat_encodeNat ht₀
  have hsuff : ∀ (s : ℕ) (hs : s ≤ R) (p : Fin m → List Bool),
      WithinStrictBandwidth B ((steps t₀).drop (R - s)) p →
      runSteps ((dispatchSteps K wTag R steps).drop (R - s)) (fun u ↦ tagBits ++ p u) =
        (runSteps ((steps t₀).drop (R - s)) p).map (fun p' u ↦ tagBits ++ p' u) ∧
      WithinStrictBandwidth (wTag + B) ((dispatchSteps K wTag R steps).drop (R - s))
        (fun u ↦ tagBits ++ p u) := by
    intro s
    induction s with
    | zero =>
      intro _ p hbw0
      have hd1 : (dispatchSteps K wTag R steps).drop R = [] :=
        List.drop_of_length_le (by simp)
      have hd2 : (steps t₀).drop R = [] := List.drop_of_length_le (by rw [hlen t₀])
      rw [Nat.sub_zero, hd2] at hbw0
      simp only [Nat.sub_zero, hd1, hd2, runSteps_nil]
      refine ⟨by simp [PMF.map, PMF.pure_bind], fun u ↦ ?_⟩
      simp only [List.length_append, htag_len]
      have := hbw0 u
      omega
    | succ s ih =>
      intro hs p hbw_s
      let idx : ℕ := R - (s + 1)
      have hidx_lt : idx < R := by omega
      have hidx_succ : idx + 1 = R - s := by omega
      have hdrop_disp :
          (dispatchSteps K wTag R steps).drop idx =
            dispatchRound K wTag (fun t ↦ (steps t)[idx]'(by rw [hlen t]; exact hidx_lt)) ::
              (dispatchSteps K wTag R steps).drop (R - s) := by
        have hlt_d : idx < (dispatchSteps K wTag R steps).length := by simp [hidx_lt]
        rw [List.drop_eq_getElem_cons hlt_d, hidx_succ]
        congr 1
        have hget : (dispatchSteps K wTag R steps)[idx]'hlt_d =
            dispatchRound K wTag (fun t ↦
              if h : idx < (steps t).length then (steps t)[idx]'h
              else MPCRound.det (fun _ _ _ ↦ []) (fun _ mem _ ↦ mem)) := by
          simp [dispatchSteps]
        rw [hget]
        congr 1; funext t
        have ht : idx < (steps t).length := by rw [hlen t]; exact hidx_lt
        simp only [ht, ↓reduceDIte]
      have hdrop_t0 :
          (steps t₀).drop idx =
            ((steps t₀)[idx]'(by rw [hlen t₀]; exact hidx_lt)) :: (steps t₀).drop (R - s) := by
        have hlt_t : idx < (steps t₀).length := by rw [hlen t₀]; exact hidx_lt
        rw [List.drop_eq_getElem_cons hlt_t, hidx_succ]
      rw [hdrop_disp, hdrop_t0]
      rw [hdrop_t0] at hbw_s
      rcases hbw_s with ⟨hmem_le, hstep_bw⟩
      let rFam : Fin K → MPCRound m := fun t ↦ (steps t)[idx]'(by rw [hlen t]; exact hidx_lt)
      have hstep_eq : (dispatchRound K wTag rFam).step (fun u ↦ tagBits ++ p u) =
          ((rFam t₀).step p).map (fun p' u ↦ tagBits ++ p' u) :=
        dispatchRound_spec rFam t₀ ht₀ p
      refine ⟨?_, ?_⟩
      · rw [runSteps_cons, runSteps_cons, hstep_eq, PMF.bind_map, PMF.map_bind]
        refine pmf_bind_congr_support ((rFam t₀).step p) _ _ fun p' hp' ↦ ?_
        rw [MPCRound.step_eq_map] at hp'
        rw [PMF.mem_support_map_iff] at hp'
        obtain ⟨c₀, hc₀, rfl⟩ := hp'
        have hc₀' : ∀ u, c₀ u ∈ ((rFam t₀).coinDist u).support := (mem_support_pi_iff _ _).mp hc₀
        exact (ih (Nat.le_of_succ_le hs) _ (hstep_bw c₀ hc₀').2.2).1
      · refine ⟨fun u ↦ by simp only [List.length_append, htag_len]; have := hmem_le u; omega,
          fun c hc ↦ ?_⟩
        let c₀ : (u : Fin m) → (rFam t₀).Coin u := fun u ↦ c u t₀
        have hc₀ : ∀ u, c₀ u ∈ ((rFam t₀).coinDist u).support := fun u ↦
          (mem_support_pi_iff _ _).mp (hc u) t₀
        obtain ⟨hsend, hrecv, hnext⟩ := hstep_bw c₀ hc₀
        have hsend_eq_t : ∀ (u v : Fin m) (t : Fin K) (q : List Bool)
            (c' : (k : Fin K) → (rFam k).Coin u),
            t = t₀ → (rFam t).send u q (c' t) v = (rFam t₀).send u q (c' t₀) v := by
          rintro _ _ _ _ _ rfl; rfl
        have hupd_eq_t : ∀ (v : Fin m) (t : Fin K) (q : List Bool)
            (c' : (k : Fin K) → (rFam k).Coin v) (inbox : Fin m → List Bool),
            t = t₀ → (rFam t).update v q (c' t) inbox = (rFam t₀).update v q (c' t₀) inbox := by
          rintro _ _ _ _ _ rfl; rfl
        have htd : ∀ q : List Bool, decodeNat ((tagBits ++ q).take wTag) = t₀.val := fun q ↦ by
          rw [List.take_left' htag_len, htag_dec]
        have hsend_eq : ∀ u v,
            (dispatchRound K wTag rFam).send u (tagBits ++ p u) (c u) v =
              (rFam t₀).send u (p u) (c₀ u) v := fun u v ↦ by
          dsimp only [dispatchRound, c₀]
          have hlt_u : decodeNat ((tagBits ++ p u).take wTag) < K := by rw [htd]; exact t₀.isLt
          simp only [hlt_u, ↓reduceDIte, List.drop_left' htag_len]
          exact hsend_eq_t u v ⟨decodeNat ((tagBits ++ p u).take wTag), hlt_u⟩ (p u) (c u)
            (Fin.ext (htd (p u)))
        have hnext_eq :
            (dispatchRound K wTag rFam).nextMem (fun u ↦ tagBits ++ p u) c =
              fun v ↦ tagBits ++ (rFam t₀).nextMem p c₀ v := by
          funext v
          rw [show (dispatchRound K wTag rFam).nextMem (fun u ↦ tagBits ++ p u) c v =
              (dispatchRound K wTag rFam).update v (tagBits ++ p v) (c v)
                (fun u ↦ (dispatchRound K wTag rFam).send u (tagBits ++ p u) (c u) v) from
              MPCRound.nextMem_apply _ _ _ _, MPCRound.nextMem_apply]
          dsimp only [dispatchRound, c₀]
          have hlt_v : decodeNat ((tagBits ++ p v).take wTag) < K := by rw [htd]; exact t₀.isLt
          simp only [hlt_v, ↓reduceDIte]
          refine congrArg₂ (· ++ ·) (List.take_left' htag_len) ?_
          rw [hupd_eq_t v ⟨decodeNat ((tagBits ++ p v).take wTag), hlt_v⟩
            ((tagBits ++ p v).drop wTag) (c v) _ (Fin.ext (htd (p v)))]
          rw [List.drop_left' htag_len]
          congr 1; funext u
          have hlt_u : decodeNat ((tagBits ++ p u).take wTag) < K := by rw [htd]; exact t₀.isLt
          simp only [hlt_u, ↓reduceDIte]
          rw [hsend_eq_t u v ⟨decodeNat ((tagBits ++ p u).take wTag), hlt_u⟩
            ((tagBits ++ p u).drop wTag) (c u) (Fin.ext (htd (p u)))]
          rw [List.drop_left' htag_len]
        refine ⟨fun u ↦ by
            have : ∑ v : Fin m,
              ((dispatchRound K wTag rFam).send u (tagBits ++ p u) (c u) v).length =
                ∑ v : Fin m, ((rFam t₀).send u (p u) (c₀ u) v).length :=
              Finset.sum_congr rfl fun v _ ↦ by rw [hsend_eq u v]
            rw [this]; exact (hsend u).trans (Nat.le_add_left B wTag),
          fun v ↦ by
            have : ∑ u : Fin m,
              ((dispatchRound K wTag rFam).send u (tagBits ++ p u) (c u) v).length =
                ∑ u : Fin m, ((rFam t₀).send u (p u) (c₀ u) v).length :=
              Finset.sum_congr rfl fun u _ ↦ by rw [hsend_eq u v]
            rw [this]; exact (hrecv v).trans (Nat.le_add_left B wTag), ?_⟩
        rw [hnext_eq]
        exact (ih (Nat.le_of_succ_le hs) _ hnext).2
  have h0 := hsuff R le_rfl pay (by simpa using hbw)
  simpa using h0

/-! ### Additive Chernoff Bound and McGregor–Vu Subsampling (`main.tex:290-297`) -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p),
    by
      have hsum : (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hp0 (by linarith : 0 ≤ 1 - p), add_sub_cancel, ENNReal.ofReal_one]
      rw [← hsum]
      exact hasSum_fintype _⟩

/-- Evaluation of `bernoulliPMF` on `true`. -/
theorem bernoulliPMF_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((bernoulliPMF p hp0 hp1) true).toReal = p :=
  ENNReal.toReal_ofReal hp0

/-- Independent `Bernoulli(p)` mask over `Fin n`. -/
noncomputable def subsamplePMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → Bool) :=
  pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)

/-- When `p = 1`, `subsamplePMF n 1` is the point mass on the all-`true` mask. -/
theorem subsamplePMF_one (n : ℕ) :
    subsamplePMF n 1 (by norm_num) (le_refl 1) = PMF.pure (fun _ : Fin n ↦ true) := by
  ext h
  rw [subsamplePMF, pi_apply, PMF.pure_apply]
  by_cases hh : h = fun _ ↦ true
  · subst hh
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun _ _ ↦ by change ENNReal.ofReal 1 = 1; simp
  · simp only [hh, ↓reduceIte]
    have hex : ∃ i : Fin n, h i = false := by
      by_contra hall; push Not at hall
      exact hh (funext fun i ↦ by cases hhi : h i <;> [exact absurd hhi (hall i); rfl])
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hi₀]; change ENNReal.ofReal (1 - 1) = 0; simp

/-- Subset of `Fin n` selected by a Boolean mask `h : Fin n → Bool`. -/
@[expose] def subsampledSet {n : ℕ} (h : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ h i = true)

/-- Family restricted to elements selected by mask `h` (still typed over `Fin n`). -/
@[expose] def subsampleFamily {n m : ℕ} (S : Fin m → Finset (Fin n)) (h : Fin n → Bool) :
    Fin m → Finset (Fin n) :=
  fun j ↦ S j ∩ subsampledSet h

/-- Reindexed subsampled family over `Fin H.card` via the order embedding `H.orderEmbOfFin rfl`. -/
@[expose] def reindexedSubsample {n m : ℕ} (S : Fin m → Finset (Fin n)) (H : Finset (Fin n)) :
    Fin m → Finset (Fin H.card) :=
  let e := H.orderEmbOfFin rfl
  fun j ↦ Finset.univ.filter (fun idx : Fin H.card ↦ e idx ∈ S j)

/-- Reindexing onto `Fin H.card` preserves exact coverage of every sub-collection `I`. -/
theorem coverage_reindexedSubsample {n m : ℕ} (S : Fin m → Finset (Fin n)) (H : Finset (Fin n))
    (I : Finset (Fin m)) :
    coverage (reindexedSubsample S H) I = (covered S I ∩ H).card := by
  let e := H.orderEmbOfFin rfl
  rw [coverage_eq_card_covered]
  refine Finset.card_bij (fun idx _ ↦ e idx) ?_ ?_ ?_
  · intro idx hidx
    rw [mem_covered_iff] at hidx
    obtain ⟨j, hjI, hmem⟩ := hidx
    simp only [reindexedSubsample, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact Finset.mem_inter.mpr ⟨(mem_covered_iff ..).mpr ⟨j, hjI, hmem⟩,
      Finset.orderEmbOfFin_mem H rfl idx⟩
  · intro a _ b _ h
    exact e.injective h
  · intro x hx
    obtain ⟨hxCov, hxH⟩ := Finset.mem_inter.mp hx
    have hmem_range : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxH
    obtain ⟨idx, rfl⟩ := hmem_range
    obtain ⟨j, hjI, hxj⟩ := (mem_covered_iff ..).mp hxCov
    refine ⟨idx, (mem_covered_iff ..).mpr ⟨j, hjI, by simp [reindexedSubsample, e, hxj]⟩, rfl⟩

/-- Reindexing onto `Fin H.card` preserves exact `optCoverage`. -/
theorem optCoverage_reindexedSubsample {n m : ℕ} (S : Fin m → Finset (Fin n)) (H : Finset (Fin n))
    (k : ℕ) :
    optCoverage (reindexedSubsample S H) k =
      optCoverage (fun j ↦ S j ∩ H) k := by
  have hcov_eq : ∀ I : Finset (Fin m),
      coverage (reindexedSubsample S H) I = coverage (fun j ↦ S j ∩ H) I := by
    intro I
    rw [coverage_reindexedSubsample, coverage_eq_card_covered, covered_eq_biUnion,
      covered_eq_biUnion]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨j, hj, hxj⟩, hxH⟩ ↦ ⟨j, hj, hxj, hxH⟩,
      fun ⟨j, hj, hxj, hxH⟩ ↦ ⟨⟨j, hj, hxj⟩, hxH⟩⟩
  apply le_antisymm
  · obtain ⟨I, hIk, hIeq⟩ := exists_optCoverage (reindexedSubsample S H) k
    rw [← hIeq, hcov_eq I]
    exact coverage_le_optCoverage _ hIk
  · obtain ⟨I, hIk, hIeq⟩ := exists_optCoverage (fun j ↦ S j ∩ H) k
    rw [← hIeq, ← hcov_eq I]
    exact coverage_le_optCoverage _ hIk

/-- If `H ⊆ activeUniverse S`, then `reindexedSubsample S H` satisfies `AllCovered`. -/
theorem allCovered_reindexedSubsample {n m : ℕ} (S : Fin m → Finset (Fin n)) {H : Finset (Fin n)}
    (hsub : H ⊆ activeUniverse S) :
    AllCovered (reindexedSubsample S H) := by
  intro idx
  let e := H.orderEmbOfFin rfl
  have heH : e idx ∈ activeUniverse S := hsub (Finset.orderEmbOfFin_mem H rfl idx)
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp heH
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [reindexedSubsample, e, hj]⟩⟩

/-- Additive Chernoff upper tail from `Cslib.Probability.PMF.pi_sum_ge_le_exp`:
for independent `[0, 1]`-valued scores with mean `E ≤ μ` and `0 ≤ ε ≤ 1`,
`Pr[∑ score ≥ E + ε * μ] ≤ exp (- ε² * μ / 3)`. -/
theorem pi_sum_ge_mean_add_mul {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ ε : ℝ} (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let E := ∑ i, ∑ a, (p i a).toReal * score i a
    ((pi p).toOuterMeasure {outcome | E + ε * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(ε ^ 2 * μ / 3)) := by
  intro E
  have hpos : 0 < 1 + ε := by linarith
  have ht0 : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
  have hbase := pi_sum_ge_le_exp p score hscore ht0 (E + ε * μ)
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log hpos, add_sub_cancel_left]
  have hlog_le : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog_ge : 2 * ε / (ε + 2) ≤ Real.log (1 + ε) := Real.le_log_one_add_of_nonneg hε0
  have hE_nn : 0 ≤ E := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  have hμ0 : 0 ≤ μ := hE_nn.trans hμ
  have hstep1 :
      -Real.log (1 + ε) * (E + ε * μ) + E * ε ≤ μ * (ε - (1 + ε) * Real.log (1 + ε)) := by
    have hdiff_nn : 0 ≤ ε - Real.log (1 + ε) := by linarith
    have hmul : E * (ε - Real.log (1 + ε)) ≤ μ * (ε - Real.log (1 + ε)) :=
      mul_le_mul_of_nonneg_right hμ hdiff_nn
    linarith
  have hstep2 : μ * (ε - (1 + ε) * Real.log (1 + ε)) ≤ -(ε ^ 2 * μ / (2 + ε)) := by
    calc
      μ * (ε - (1 + ε) * Real.log (1 + ε))
          ≤ μ * (ε - (1 + ε) * (2 * ε / (ε + 2))) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left
              (mul_le_mul_of_nonneg_left hlog_ge (by linarith)) ε) hμ0
      _ = -(ε ^ 2 * μ / (2 + ε)) := by
            have h2e : (0 : ℝ) < 2 + ε := by linarith
            field_simp [h2e.ne']
            ring
  have hstep3 : -(ε ^ 2 * μ / (2 + ε)) ≤ -(ε ^ 2 * μ / 3) := by
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact hstep1.trans (hstep2.trans hstep3)

/-- Binary union bound for `PMF.toOuterMeasure.toReal` on finite types. -/
private theorem toOuterMeasure_union_toReal_le {α : Type*} [Finite α] (p : PMF α)
    (A B : Set α) :
    (p.toOuterMeasure (A ∪ B)).toReal ≤
      (p.toOuterMeasure A).toReal + (p.toOuterMeasure B).toReal := by
  classical
  have := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;>
    simp [Set.mem_union, ha, hb, ENNReal.toReal_nonneg]

/-- Finite union bound for `PMF.toOuterMeasure` in `ℝ`. -/
private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} [Finite α] (p : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext x; simp
    rw [hunion]
    exact (toOuterMeasure_union_toReal_le p _ _).trans (by linarith)

/-- McGregor–Vu subsampling concentration (`main.tex:294`):
if `2 ≤ m`, `0 < optCoverage S k`, `0 < ε ≤ 1 / 2`, and
`6 * (m + d * log m) / (ε² * optCoverage S k) ≤ p ≤ 1`, then with probability `≥ 1 - m^(-d)`:
1. The subsampled active universe has size at most `2 * p * |activeUniverse S|`.
2. `optCoverage (subsampleFamily S h) k ≥ (1 - ε) * p * optCoverage S k`.
3. Every `I` with `I.card ≤ k` satisfies `coverage (subsampleFamily S h) I ≤
  p * coverage S I + ε * p * optCoverage S k`. -/
theorem subsample_preserves_approx {n m k : ℕ} (S : Fin m → Finset (Fin n))
    (hm : 2 ≤ m) (hopt_pos : 0 < optCoverage S k) (d : ℕ)
    {ε p : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hp_lo : 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) /
      (ε ^ 2 * (optCoverage S k : ℝ)) ≤ p)
    (hp1 : p ≤ 1) :
    have hp0 : 0 ≤ p := by
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have _ : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
      have _ : (0 : ℝ) < (optCoverage S k : ℝ) := Nat.cast_pos.mpr hopt_pos
      have hnum : 0 ≤ 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) := by positivity
      exact (div_nonneg hnum (by positivity)).trans hp_lo
    1 - ((m : ℝ) ^ d)⁻¹ ≤
      ((subsamplePMF n p hp0 hp1).toOuterMeasure
        {h | ((activeUniverse S ∩ subsampledSet h).card : ℝ) ≤
              2 * p * ((activeUniverse S).card : ℝ) ∧
            (1 - ε) * p * (optCoverage S k : ℝ) ≤ (optCoverage (subsampleFamily S h) k : ℝ) ∧
            ∀ I : Finset (Fin m), I.card ≤ k →
              (coverage (subsampleFamily S h) I : ℝ) ≤
                p * (coverage S I : ℝ) + ε * p * (optCoverage S k : ℝ)}).toReal := by
  intro hp0
  let μ := subsamplePMF n p hp0 hp1
  let opt := optCoverage S k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hoptR : (0 : ℝ) < (opt : ℝ) := Nat.cast_pos.mpr hopt_pos
  have hp_opt : 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / ε ^ 2 ≤ p * (opt : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hp_lo hoptR.le
    have hsimp :
        6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (ε ^ 2 * (opt : ℝ)) * (opt : ℝ) =
          6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / ε ^ 2 := by
      field_simp [hε_pos.ne', hoptR.ne']
    linarith
  have hε2_p_opt : 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) ≤ ε ^ 2 * (p * (opt : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hp_opt (by positivity : 0 ≤ ε ^ 2)
    rw [mul_div_cancel₀ _ (by positivity : ε ^ 2 ≠ 0)] at hmul
    exact hmul
  -- Helper: expected value and indicator representation for any subset A ⊆ Fin n
  have hcard_score : ∀ (A : Finset (Fin n)) (h : Fin n → Bool),
      ((A ∩ subsampledSet h).card : ℝ) =
        ∑ i : Fin n, (if i ∈ A ∧ h i = true then (1 : ℝ) else 0) := by
    intro A h
    rw [Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by ext i; simp [subsampledSet, Finset.mem_inter])
  have hmean_score : ∀ (A : Finset (Fin n)),
      ∑ i : Fin n, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal *
        (if i ∈ A ∧ b = true then (1 : ℝ) else 0) = (A.card : ℝ) * p := by
    intro A
    have hinner : ∀ i : Fin n,
        ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal *
          (if i ∈ A ∧ b = true then (1 : ℝ) else 0) = if i ∈ A then p else 0 := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ A
      · simp [hi, bernoulliPMF_true_toReal]
      · simp [hi]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hexp_inv : Real.exp (-((d : ℝ) * Real.log (m : ℝ))) = ((m : ℝ) ^ d)⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
  have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    have he := Real.exp_one_gt_d9
    rw [Real.exp_neg, one_div]
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    exact inv_anti₀ (by norm_num) h2
  -- Event 1: |activeUniverse S ∩ H| > 2 * p * |activeUniverse S|
  let E1 : Set (Fin n → Bool) :=
    {h | 2 * p * ((activeUniverse S).card : ℝ) < ((activeUniverse S ∩ subsampledSet h).card : ℝ)}
  have hE1 : (μ.toOuterMeasure E1).toReal ≤ (1 / 3 : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
    let score : Fin n → Bool → ℝ := fun i b ↦ if i ∈ activeUniverse S ∧ b = true then 1 else 0
    have hsc : ∀ i b, b ∈ (bernoulliPMF p hp0 hp1).support → score i b ∈ Set.Icc 0 1 := by
      intro i b _; simp only [score]; split_ifs <;> norm_num
    have hsub : E1 ⊆ {h | (1 + 1) * (((activeUniverse S).card : ℝ) * p) ≤ ∑ i, score i (h i)} := by
      intro h hh
      simp only [E1, Set.mem_ofPred_eq] at hh
      simp only [Set.mem_ofPred_eq]
      rw [← hcard_score (activeUniverse S) h]
      linarith
    have hch := pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)
      score hsc (hmean_score (activeUniverse S)).le zero_le_one le_rfl
    have hact_ge_opt : (opt : ℝ) ≤ ((activeUniverse S).card : ℝ) := by
      obtain ⟨Istar0, _, hIstar0⟩ := exists_optCoverage S k
      have hsubA : covered S Istar0 ⊆ activeUniverse S := by
        intro i hi
        obtain ⟨j, _, hji⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hji⟩
      have hle_nat : opt ≤ (activeUniverse S).card := by
        change optCoverage S k ≤ (activeUniverse S).card
        rw [← hIstar0]
        exact Finset.card_le_card hsubA
      exact_mod_cast hle_nat
    have hp_act : 6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) ≤
      ((activeUniverse S).card : ℝ) * p := by
      have h1 : p * (opt : ℝ) ≤ ((activeUniverse S).card : ℝ) * p := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hact_ge_opt hp0
      have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
      have h2 : ε ^ 2 * (p * (opt : ℝ)) ≤ p * (opt : ℝ) := by
        nlinarith [mul_nonneg hp0 hoptR.le]
      linarith
    have hexp1 : Real.exp (-(1 ^ 2 * (((activeUniverse S).card : ℝ) * p) / 3)) ≤
        (1 / 3 : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
      rw [← hexp_inv]
      calc
        Real.exp (-(1 ^ 2 * (((activeUniverse S).card : ℝ) * p) / 3))
            ≤ Real.exp (-2 + -((d : ℝ) * Real.log (m : ℝ))) :=
              Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-2) * Real.exp (-((d : ℝ) * Real.log (m : ℝ))) := Real.exp_add _ _
        _ ≤ (1 / 3 : ℝ) * Real.exp (-((d : ℝ) * Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_right hexp_neg2 (Real.exp_pos _).le
    exact (toOuterMeasure_toReal_mono μ hsub).trans (hch.trans hexp1)
  -- Event 2: OPT lower tail on fixed optimal I*
  obtain ⟨Istar, hIstar_card, hIstar_cov⟩ := exists_optCoverage S k
  let E2 : Set (Fin n → Bool) :=
    {h | (optCoverage (subsampleFamily S h) k : ℝ) < (1 - ε) * p * (opt : ℝ)}
  have hE2 : (μ.toOuterMeasure E2).toReal ≤ (1 / 3 : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
    let score : Fin n → Bool → ℝ := fun i b ↦ if i ∈ covered S Istar ∧ b = true then 1 else 0
    have hsc : ∀ i b, b ∈ (bernoulliPMF p hp0 hp1).support → score i b ∈ Set.Icc 0 1 := by
      intro i b _; simp only [score]; split_ifs <;> norm_num
    have hsub : E2 ⊆ {h | ∑ i, score i (h i) ≤ (1 - ε) * (p * (opt : ℝ))} := by
      intro h hh
      simp only [E2, Set.mem_ofPred_eq] at hh
      simp only [Set.mem_ofPred_eq]
      rw [← hcard_score (covered S Istar) h]
      have hcov_eq : (covered S Istar ∩ subsampledSet h).card =
          coverage (subsampleFamily S h) Istar := by
        rw [coverage_eq_card_covered, covered_eq_biUnion, covered_eq_biUnion]
        congr 1; ext i; simp only [subsampleFamily, Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨j, hj, hij⟩, hih⟩ ↦ ⟨j, hj, hij, hih⟩,
          fun ⟨j, hj, hij, hih⟩ ↦ ⟨⟨j, hj, hij⟩, hih⟩⟩
      have hle_opt : (coverage (subsampleFamily S h) Istar : ℝ) ≤
          (optCoverage (subsampleFamily S h) k : ℝ) := by
        exact_mod_cast coverage_le_optCoverage (subsampleFamily S h) hIstar_card
      rw [hcov_eq]; linarith
    have hmean2 : p * (opt : ℝ) ≤ ∑ i, ∑ b, (bernoulliPMF p hp0 hp1 b).toReal * score i b := by
      rw [hmean_score (covered S Istar)]
      have hc : ((covered S Istar).card : ℝ) = (opt : ℝ) := by exact_mod_cast hIstar_cov
      rw [hc, mul_comm]
    have hch := pi_sum_le_one_sub_mul (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)
      score hsc hmean2 hε_pos.le
    have hexp2 : Real.exp (-(ε ^ 2 * (p * (opt : ℝ)) / 2)) ≤ (1 / 3 : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
      rw [← hexp_inv]
      calc
        Real.exp (-(ε ^ 2 * (p * (opt : ℝ)) / 2))
            ≤ Real.exp (-2 + -((d : ℝ) * Real.log (m : ℝ))) :=
              Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-2) * Real.exp (-((d : ℝ) * Real.log (m : ℝ))) := Real.exp_add _ _
        _ ≤ (1 / 3 : ℝ) * Real.exp (-((d : ℝ) * Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_right hexp_neg2 (Real.exp_pos _).le
    exact (toOuterMeasure_toReal_mono μ hsub).trans (hch.trans hexp2)
  -- Event 3: Union bound over all I : Finset (Fin m) with I.card ≤ k
  let cands : Finset (Finset (Fin m)) := Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ k)
  let E3_of : Finset (Fin m) → Set (Fin n → Bool) := fun I ↦
    {h | p * (coverage S I : ℝ) + ε * p * (opt : ℝ) < (coverage (subsampleFamily S h) I : ℝ)}
  let E3 : Set (Fin n → Bool) := ⋃ I ∈ cands, E3_of I
  have hE3 : (μ.toOuterMeasure E3).toReal ≤ (1 / 3 : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
    have hterm : ∀ I ∈ cands, (μ.toOuterMeasure (E3_of I)).toReal ≤
        Real.exp (-(ε ^ 2 * (p * (opt : ℝ)) / 3)) := by
      intro I hI
      have hIk : I.card ≤ k := (Finset.mem_filter.mp hI).2
      let score : Fin n → Bool → ℝ := fun i b ↦ if i ∈ covered S I ∧ b = true then 1 else 0
      have hsc : ∀ i b, b ∈ (bernoulliPMF p hp0 hp1).support → score i b ∈ Set.Icc 0 1 := by
        intro i b _; simp only [score]; split_ifs <;> norm_num
      have hmean_le : ∑ i, ∑ b, (bernoulliPMF p hp0 hp1 b).toReal * score i b ≤ p * (opt : ℝ) := by
        rw [hmean_score (covered S I), mul_comm]
        have hle : ((covered S I).card : ℝ) ≤ (opt : ℝ) := by
          exact_mod_cast coverage_le_optCoverage S hIk
        exact mul_le_mul_of_nonneg_left hle hp0
      have hsub : E3_of I ⊆
          {h | (∑ i, ∑ b, (bernoulliPMF p hp0 hp1 b).toReal * score i b) + ε * (p * (opt : ℝ)) ≤
            ∑ i, score i (h i)} := by
        intro h hh
        simp only [E3_of, Set.mem_ofPred_eq] at hh
        simp only [Set.mem_ofPred_eq]
        rw [hmean_score (covered S I), ← hcard_score (covered S I) h]
        have hcov_eq : (covered S I ∩ subsampledSet h).card = coverage (subsampleFamily S h) I := by
          rw [coverage_eq_card_covered, covered_eq_biUnion, covered_eq_biUnion]
          congr 1; ext i; simp only [subsampleFamily, Finset.mem_inter, Finset.mem_biUnion]
          exact ⟨fun ⟨⟨j, hj, hij⟩, hih⟩ ↦ ⟨j, hj, hij, hih⟩,
            fun ⟨j, hj, hij, hih⟩ ↦ ⟨⟨j, hj, hij⟩, hih⟩⟩
        rw [hcov_eq]
        change (coverage S I : ℝ) * p + ε * (p * (opt : ℝ)) ≤ _
        linarith
      exact (toOuterMeasure_toReal_mono μ hsub).trans
        (pi_sum_ge_mean_add_mul (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)
          score hsc hmean_le hε_pos.le (by linarith))
    have hunion := toOuterMeasure_biUnion_toReal_le μ cands E3_of
    have hcard_le : (cands.card : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : cands.card ≤ (Finset.univ : Finset (Finset (Fin m))).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
      exact_mod_cast h1
    have h2m_le : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
      have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      calc
        (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
    calc
      (μ.toOuterMeasure E3).toReal
          ≤ ∑ I ∈ cands, (μ.toOuterMeasure (E3_of I)).toReal := hunion
      _ ≤ ∑ _I ∈ cands, Real.exp (-(ε ^ 2 * (p * (opt : ℝ)) / 3)) := Finset.sum_le_sum hterm
      _ = (cands.card : ℝ) * Real.exp (-(ε ^ 2 * (p * (opt : ℝ)) / 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (m : ℝ) * Real.exp (-(2 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)))) := by
            refine mul_le_mul (hcard_le.trans h2m_le) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(m : ℝ) + -(2 * (d : ℝ) * Real.log (m : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 + -((d : ℝ) * Real.log (m : ℝ))) :=
            Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-2) * Real.exp (-((d : ℝ) * Real.log (m : ℝ))) := Real.exp_add _ _
      _ ≤ (1 / 3 : ℝ) * ((m : ℝ) ^ d)⁻¹ := by
            rw [hexp_inv]
            exact mul_le_mul_of_nonneg_right hexp_neg2 (by positivity)
  -- Combine E1, E2, E3 via complement
  let good : Set (Fin n → Bool) :=
    {h | ((activeUniverse S ∩ subsampledSet h).card : ℝ) ≤
          2 * p * ((activeUniverse S).card : ℝ) ∧
        (1 - ε) * p * (opt : ℝ) ≤ (optCoverage (subsampleFamily S h) k : ℝ) ∧
        ∀ I : Finset (Fin m), I.card ≤ k →
          (coverage (subsampleFamily S h) I : ℝ) ≤ p * (coverage S I : ℝ) + ε * p * (opt : ℝ)}
  have hcompl_sub : goodᶜ ⊆ E1 ∪ (E2 ∪ E3) := by
    intro h hh
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_and_or, not_le, not_forall] at hh
    rcases hh with h1 | h2 | ⟨I, hIk, hlt⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hIk⟩) hlt))
  have hbad_le : (μ.toOuterMeasure goodᶜ).toReal ≤ ((m : ℝ) ^ d)⁻¹ := by
    have h1 := toOuterMeasure_toReal_mono μ hcompl_sub
    have hu1 := toOuterMeasure_union_toReal_le μ E1 (E2 ∪ E3)
    have hu2 := toOuterMeasure_union_toReal_le μ E2 E3
    linarith
  have hadd := toOuterMeasure_toReal_add_compl μ good
  linarith

/-- Deterministic transfer of any `β`-approximation on a good subsampled instance back to the
original instance with additive loss at most `2ε` (`main.tex:294`). -/
theorem approx_of_subsample_good {n m k : ℕ} {S : Fin m → Finset (Fin n)} {h : Fin n → Bool}
    {ε p β : ℝ} (hp : 0 < p) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε)
    (hopt_sub : (1 - ε) * p * (optCoverage S k : ℝ) ≤ (optCoverage (subsampleFamily S h) k : ℝ))
    (hupper : ∀ I : Finset (Fin m), I.card ≤ k →
      (coverage (subsampleFamily S h) I : ℝ) ≤
        p * (coverage S I : ℝ) + ε * p * (optCoverage S k : ℝ))
    {I : Finset (Fin m)} (hIk : I.card ≤ k)
    (happrox : β * (optCoverage (subsampleFamily S h) k : ℝ) ≤
      (coverage (subsampleFamily S h) I : ℝ)) :
    (β - 2 * ε) * (optCoverage S k : ℝ) ≤ (coverage S I : ℝ) := by
  have h1 : β * ((1 - ε) * p * (optCoverage S k : ℝ)) ≤
      p * (coverage S I : ℝ) + ε * p * (optCoverage S k : ℝ) :=
    (mul_le_mul_of_nonneg_left hopt_sub hβ0).trans (happrox.trans (hupper I hIk))
  have h2 : p * ((β - 2 * ε) * (optCoverage S k : ℝ)) ≤ p * (coverage S I : ℝ) := by
    have hopt_nn : 0 ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
    have hβε : 0 ≤ (1 - β) * (ε * p * (optCoverage S k : ℝ)) := by
      have : 0 ≤ 1 - β := by linarith
      positivity
    nlinarith
  exact le_of_mul_le_mul_left h2 hp

/-- Target subsampled universe size bound `N_sub = O((m + d log m) / (c_k * ε_s²))`, independent
of the ambient universe size `n` (`main.tex:294-296`). -/
@[expose] noncomputable def subsampleTargetBound (m d : ℕ) (c_k ε_s : ℝ) : ℕ :=
  max (max m 2) (Nat.ceil (12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2)) + 2)

/-- Discretized uniform-coin threshold for sampling probability
`p = min 1 (6 * (m + d log m) / (ε_s² * c_k * n'))` on denominator `D = max 1 (2 * n)`. -/
@[expose] noncomputable def subsampleThresh (n m d n' : ℕ) (c_k ε_s : ℝ) : ℕ :=
  let D := max 1 (2 * n)
  if n' = 0 then 0
  else
    let p := min 1 (6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (ε_s ^ 2 * c_k * (n' : ℝ)))
    min D (Nat.ceil (p * (D : ℝ)))

/-- Uniform threshold indicator maps `uniformOfFintype (Fin D)` to `bernoulliPMF (t / D)`. -/
private theorem map_uniform_lt_eq_bernoulli {D t : ℕ} (hD : 0 < D) (ht : t ≤ D) :
    have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    have hp0 : 0 ≤ (t : ℝ) / (D : ℝ) := by positivity
    have hp1 : (t : ℝ) / (D : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast ht)
    (uniformOfFintype (Fin D)).map (fun u : Fin D ↦ decide (u.val < t)) =
      bernoulliPMF ((t : ℝ) / (D : ℝ)) hp0 hp1 := by
  intro _ hp0 hp1
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  ext b
  rw [uniformOfFintype_map_apply, Fintype.card_fin]
  cases b
  · have hcard : Nat.card {u : Fin D // decide (u.val < t) = false} = D - t := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hbij : (Finset.univ.filter (fun u : Fin D ↦ decide (u.val < t) = false)).card =
          (Finset.univ : Finset (Fin (D - t))).card :=
        Finset.card_bij
          (fun u hu ↦ ⟨u.val - t, by have := (Finset.mem_filter.mp hu).2; simp at this; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            simp at ha' hb'
            have hv : a.val - t = b.val - t := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun x _ ↦ ⟨⟨t + x.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
      simpa using hbij
    rw [hcard]
    have hval : (bernoulliPMF ((t : ℝ) / (D : ℝ)) hp0 hp1) false =
        ENNReal.ofReal (1 - (t : ℝ) / (D : ℝ)) := rfl
    rw [hval, show (1 : ℝ) - (t : ℝ) / (D : ℝ) = ((D - t : ℕ) : ℝ) / (D : ℝ) by
      rw [Nat.cast_sub ht, sub_div, div_self hD_pos.ne']]
    rw [ENNReal.ofReal_div_of_pos hD_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · have hcard : Nat.card {u : Fin D // decide (u.val < t) = true} = t := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hbij : (Finset.univ.filter (fun u : Fin D ↦ decide (u.val < t) = true)).card =
          (Finset.univ : Finset (Fin t)).card :=
        Finset.card_bij
          (fun u hu ↦ ⟨u.val, by have := (Finset.mem_filter.mp hu).2; simpa using this⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt ht⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x.isLt]⟩, Fin.ext rfl⟩)
      simpa using hbij
    rw [hcard]
    have hval : (bernoulliPMF ((t : ℝ) / (D : ℝ)) hp0 hp1) true =
        ENNReal.ofReal ((t : ℝ) / (D : ℝ)) := rfl
    rw [hval, ENNReal.ofReal_div_of_pos hD_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Constructive `3 * Nat.clog 2 m + 2`-round MPC universe subsampling stage (`main.tex:292-296`):
starting from `mem u = encodeFinset (S u)`, computes `freq S` in `2 * Nat.clog 2 m` rounds,
samples `H = activeUniverse S ∩ subsampledSet h` on machine `0` using data-independent uniform
coins on `Fin (max 1 (2 * n))`, and broadcasts `H` (`n` bits) to all machines. -/
@[expose] noncomputable def subsampleSteps (n m d : ℕ) (c_k ε_s : ℝ) : List (MPCRound m) :=
  let wF := Nat.clog 2 (m + 1) + 1
  let D := max 1 (2 * n)
  let hD : 0 < D := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let combineFreq : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec wF (fun i ↦ decodeNatVec n wF a i + decodeNatVec n wF b i)
  let rInit := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n mem
    mem ++ encodeNatVec wF (fun i ↦ if i ∈ setU then 1 else 0)
  let rFreq := carryStateSteps n (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
  let rSample : MPCRound m :=
    { Coin := fun _ ↦ Fin n → Fin D
      coinDist := fun _ ↦ pi (fun _ : Fin n ↦ uniformOfFintype (Fin D))
      send := fun _ _ _ _ ↦ []
      update := fun v mem c _ ↦
        let setBits := mem.take n
        if v.val = 0 then
          let freqs := decodeNatVec n wF (mem.drop n)
          let active := Finset.univ.filter (fun i : Fin n ↦ 0 < freqs i)
          let t := subsampleThresh n m d active.card c_k ε_s
          let H := Finset.univ.filter (fun i : Fin n ↦ i ∈ active ∧ (c i).val < t)
          setBits ++ encodeFinset H
        else setBits }
  let rBcast := carryStateSteps n (broadcastTreeSteps m)
  [rInit] ++ rFreq ++ [rSample] ++ rBcast

/-- Exact round count of `subsampleSteps`: `3 * Nat.clog 2 m + 2`. -/
@[simp] theorem length_subsampleSteps (n m d : ℕ) (c_k ε_s : ℝ) :
    (subsampleSteps n m d c_k ε_s).length = 3 * Nat.clog 2 m + 2 := by
  simp only [subsampleSteps, List.length_append, List.length_singleton, length_carryStateSteps,
    length_convergeCastSteps, length_broadcastTreeSteps]
  omega

/-- Strict symmetric bandwidth bound for `subsampleSteps`: `n * (Nat.clog 2 (m + 1) + 2) + n`. -/
@[expose] def subsampleBandwidth (n m : ℕ) : ℕ :=
  n + n * (Nat.clog 2 (m + 1) + 1)

/-- Exact output distribution and strict bandwidth specification for `subsampleSteps`. -/
theorem subsampleSteps_spec {n m d : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n)) (c_k ε_s : ℝ) :
    let D := max 1 (2 * n)
    let t := subsampleThresh n m d (activeUniverse S).card c_k ε_s
    let pHat : ℝ := (t : ℝ) / (D : ℝ)
    have hD : 0 < D := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have ht_le : t ≤ D := by
      dsimp only [t, subsampleThresh]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.min_le_left _ _
    have hp0 : 0 ≤ pHat := by positivity
    have hp1 : pHat ≤ 1 := (div_le_one (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast ht_le)
    runSteps (subsampleSteps n m d c_k ε_s) (fun u ↦ encodeFinset (S u)) =
      (subsamplePMF n pHat hp0 hp1).map (fun h u ↦
        encodeFinset (S u) ++ encodeFinset (activeUniverse S ∩ subsampledSet h)) ∧
    WithinStrictBandwidth (subsampleBandwidth n m) (subsampleSteps n m d c_k ε_s)
      (fun u ↦ encodeFinset (S u)) := by
  intro D t pHat hD ht_le hp0 hp1
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let wF := Nat.clog 2 (m + 1) + 1
  let B := subsampleBandwidth n m
  let combineFreq : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec wF (fun i ↦ decodeNatVec n wF a i + decodeNatVec n wF b i)
  let rInit := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n mem
    mem ++ encodeNatVec wF (fun i ↦ if i ∈ setU then 1 else 0)
  let rFreq := carryStateSteps n (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
  let rSample : MPCRound m :=
    { Coin := fun _ ↦ Fin n → Fin D
      coinDist := fun _ ↦ pi (fun _ : Fin n ↦ uniformOfFintype (Fin D))
      send := fun _ _ _ _ ↦ []
      update := fun v mem c _ ↦
        let setBits := mem.take n
        if v.val = 0 then
          let freqs := decodeNatVec n wF (mem.drop n)
          let active := Finset.univ.filter (fun i : Fin n ↦ 0 < freqs i)
          let th := subsampleThresh n m d active.card c_k ε_s
          let H := Finset.univ.filter (fun i : Fin n ↦ i ∈ active ∧ (c i).val < th)
          setBits ++ encodeFinset H
        else setBits }
  let rBcast := carryStateSteps n (broadcastTreeSteps m)
  have hm_lt : m < 2 ^ wF := by
    have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ wF :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hfreq_run :
      runSteps (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
        (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) =
        PMF.pure (fun _ ↦ encodeNatVec wF (freq S)) ∧
      WithinStrictBandwidth (n * wF) (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
        (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) := by
    have hpos2w : 0 < 2 ^ wF := Nat.two_pow_pos wF
    have : NeZero (2 ^ wF) := ⟨ne_of_gt hpos2w⟩
    let enc : (Fin n → Fin (2 ^ wF)) → List Bool := fun v ↦ encodeNatVec wF (fun i ↦ (v i).val)
    have hcomb : ∀ a b : Fin n → Fin (2 ^ wF), combineFreq (enc a) (enc b) = enc (a + b) := by
      intro a b
      simp only [combineFreq, enc]
      rw [decodeNatVec_encodeNatVec (fun i ↦ (a i).isLt),
        decodeNatVec_encodeNatVec (fun i ↦ (b i).isLt)]
      exact encodeNatVec_congr fun i ↦ by
        simpa [Fin.val_add] using encodeNat_mod wF ((a i).val + (b i).val)
    let vals : Fin m → (Fin n → Fin (2 ^ wF)) :=
      fun j i ↦ ⟨if i ∈ S j then 1 else 0, by split_ifs <;> omega⟩
    obtain ⟨mem₁, hrun₁, hmem₁0, hbw₁⟩ := convergeCastSteps_spec (B := n * wF) hm enc combineFreq
      vals hcomb (fun a ↦ by simp [enc])
    have hsum_eq :
        ∑ j : Fin m, vals j = fun i ↦ ⟨freq S i, lt_of_le_of_lt (freq_le_m S i) hm_lt⟩ := by
      funext i
      apply Fin.ext
      have hval : ∀ (s : Finset (Fin m)),
          (∑ j ∈ s, vals j i).val = (∑ j ∈ s, (vals j i).val) % 2 ^ wF := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih, Nat.add_mod_mod]
      rw [Finset.sum_apply, hval Finset.univ]
      have hsum_f : ∑ j : Fin m, (vals j i).val = freq S i := by
        simpa only [vals] using sum_ite_mem_eq_freq S i
      rw [hsum_f, Nat.mod_eq_of_lt (lt_of_le_of_lt (freq_le_m S i) hm_lt)]
    have hmem₁0' : mem₁ ⟨0, hm⟩ = encodeNatVec wF (freq S) := by rw [hmem₁0, hsum_eq]
    have hmem₁_len : ∀ u, (mem₁ u).length ≤ n * wF :=
      final_length_le_of_withinStrictBandwidth hbw₁ (by rw [hrun₁]; simp)
    obtain ⟨hrun₂, hbw₂⟩ :=
      broadcastTreeSteps_spec hm (encodeNatVec wF (freq S)) mem₁ hmem₁0' hmem₁_len
    have hinit_eq : (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) =
        fun u ↦ enc (vals u) := by funext u; simp [enc, vals]
    rw [hinit_eq]
    refine ⟨by rw [runSteps_append, hrun₁, PMF.pure_bind, hrun₂],
      withinStrictBandwidth_append hbw₁ fun m' hm' ↦ ?_⟩
    rw [hrun₁, PMF.support_pure, Set.mem_singleton_iff] at hm'
    subst hm'
    exact hbw₂
  let mem0 : Fin m → List Bool := fun u ↦ encodeFinset (S u)
  let mem1 : Fin m → List Bool := fun u ↦
    encodeFinset (S u) ++ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)
  let mem2 : Fin m → List Bool := fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (freq S)
  have hrun1 : runSteps [rInit] mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u
    simp [mem0, mem1, decodeFinset_encodeFinset]
  have hbw1 : WithinStrictBandwidth B [rInit] mem0 := by
    refine withinStrictBandwidth_localComputeRound _ mem0
      (fun u ↦ by simp [mem0, B, subsampleBandwidth])
      (fun u ↦ by simp [mem0, B, subsampleBandwidth, wF])
  have hrun2 : runSteps rFreq mem1 = PMF.pure mem2 := by
    change runSteps (carryStateSteps n _)
      (fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) = _
    rw [runSteps_carryStateSteps _ (fun u ↦ encodeFinset (S u))
      (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0))
      (fun u ↦ length_encodeFinset _), hfreq_run.1]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem2]
  have hbw2 : WithinStrictBandwidth B rFreq mem1 :=
    withinStrictBandwidth_carryStateSteps _ (fun u ↦ encodeFinset (S u))
      (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0))
      (fun u ↦ length_encodeFinset _) hfreq_run.2
  -- Step 3: rSample
  have hactive_eq : Finset.univ.filter (fun i : Fin n ↦ 0 < freq S i) = activeUniverse S :=
    filter_freq_pos_eq_activeUniverse S
  let mem3Of : (Fin n → Bool) → Fin m → List Bool := fun h v ↦
    if v.val = 0 then encodeFinset (S v) ++ encodeFinset (activeUniverse S ∩ subsampledSet h)
    else encodeFinset (S v)
  have hstep3 : rSample.step mem2 = (subsamplePMF n pHat hp0 hp1).map mem3Of := by
    have hfn :
        rSample.nextMem mem2 =
        mem3Of ∘ (fun u : Fin n → Fin D ↦ fun i : Fin n ↦ decide ((u i).val < t)) ∘
          (fun c : Fin m → Fin n → Fin D ↦ c ⟨0, hm⟩) := by
      funext c v
      rw [show rSample.nextMem mem2 c v =
          rSample.update v (mem2 v) (c v) (fun u ↦ rSample.send u (mem2 u) (c u) v) from
          MPCRound.nextMem_apply _ _ _ _]
      dsimp only [rSample, Function.comp_apply, mem3Of, mem2]
      rw [List.take_left' (length_encodeFinset (S v)), List.drop_left' (length_encodeFinset (S v))]
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv
        subst hv0
        simp only [↓reduceIte,
          decodeNatVec_encodeNatVec (fun i ↦ lt_of_le_of_lt (freq_le_m S i) hm_lt), hactive_eq]
        congr 2
        ext i
        simp [subsampledSet, Finset.mem_inter, t]
      · simp [hv]
    rw [MPCRound.step_eq_map, hfn, ← PMF.map_comp, ← PMF.map_comp]
    dsimp only [rSample]
    rw [pi_map_eval (fun _ : Fin m ↦ pi (fun _ : Fin n ↦ uniformOfFintype (Fin D))) ⟨0, hm⟩]
    have hbern :
        (pi (fun _ : Fin n ↦ uniformOfFintype (Fin D))).map
          (fun u i ↦ decide ((u i).val < t)) = subsamplePMF n pHat hp0 hp1 := by
      rw [← pi_map (f := fun (_ : Fin n) (x : Fin D) ↦ decide (x.val < t))]
      congr 1; funext _
      exact map_uniform_lt_eq_bernoulli hD ht_le
    exact congrArg (PMF.map mem3Of) hbern
  have hbw3 : WithinStrictBandwidth B [rSample] mem2 := by
    refine ⟨fun u ↦ by simp [mem2, B, subsampleBandwidth, wF],
      fun c _ ↦ ⟨fun _ ↦ by simp [rSample], fun _ ↦ by simp [rSample], fun v ↦ ?_⟩⟩
    rw [MPCRound.nextMem_apply]
    simp only [rSample, mem2, List.take_left' (length_encodeFinset (S v))]
    have hwF_ge1 : 1 ≤ wF := by simp [wF]
    split_ifs
    · simp only [List.length_append, length_encodeFinset, B, subsampleBandwidth]
      nlinarith
    · simp only [length_encodeFinset, B, subsampleBandwidth]; omega
  -- Step 4: broadcast H
  have hstep4 : ∀ h : Fin n → Bool,
      runSteps rBcast (mem3Of h) =
        PMF.pure (fun u ↦ encodeFinset (S u) ++ encodeFinset (activeUniverse S ∩ subsampledSet h)) ∧
      WithinStrictBandwidth B rBcast (mem3Of h) := by
    intro h
    let H := activeUniverse S ∩ subsampledSet h
    let scr : Fin m → List Bool := fun v ↦ if v.val = 0 then encodeFinset H else []
    have hm3 : mem3Of h = fun v ↦ encodeFinset (S v) ++ scr v := by
      funext v; dsimp only [mem3Of, scr]; split_ifs <;> simp [H]
    obtain ⟨hb_run, hb_bw⟩ := broadcastTreeSteps_spec (B := n) hm (encodeFinset H) scr
      (by simp [scr]) (fun u ↦ by dsimp only [scr]; split_ifs <;> simp)
    refine ⟨?_, ?_⟩
    · rw [hm3, runSteps_carryStateSteps _ (fun u ↦ encodeFinset (S u)) scr
        (fun u ↦ length_encodeFinset _), hb_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, H]
    · rw [hm3]
      have hbw_raw := withinStrictBandwidth_carryStateSteps _ (fun u ↦ encodeFinset (S u)) scr
        (fun u ↦ length_encodeFinset _) hb_bw
      have hwF_ge1 : 1 ≤ wF := by simp [wF]
      exact withinStrictBandwidth_mono (by unfold B subsampleBandwidth; nlinarith) hbw_raw
  have hsteps_eq : subsampleSteps n m d c_k ε_s = [rInit] ++ rFreq ++ [rSample] ++ rBcast := rfl
  have hrun3 : runSteps [rSample] mem2 = (subsamplePMF n pHat hp0 hp1).map mem3Of := by
    rw [runSteps_cons, hstep3, show runSteps [] = PMF.pure from funext runSteps_nil, PMF.bind_pure]
  have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  rw [hsteps_eq]
  refine ⟨?_, ?_⟩
  · rw [runSteps_append, runSteps_append, runSteps_append, hrun1, PMF.pure_bind,
      hrun2, PMF.pure_bind, hrun3, PMF.bind_map]
    have hfn : (fun h ↦ runSteps rBcast (mem3Of h)) =
        fun h ↦ PMF.pure (fun u ↦ encodeFinset (S u) ++
          encodeFinset (activeUniverse S ∩ subsampledSet h)) :=
      funext fun h ↦ (hstep4 h).1
    change (subsamplePMF n pHat hp0 hp1).bind (fun h ↦ runSteps rBcast (mem3Of h)) = _
    rw [hfn]
    rfl
  · refine withinStrictBandwidth_append (withinStrictBandwidth_append
      (withinStrictBandwidth_append hbw1 ?_) ?_) ?_
    · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
    · intro m2 hm2
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
      have := hsupp hm2; subst this; exact hbw3
    · intro m3 hm3
      rw [runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind,
        hrun3, PMF.mem_support_map_iff] at hm3
      obtain ⟨h, _, rfl⟩ := hm3
      exact (hstep4 h).2

/-! ### McGregor–Tench–Vu Bounded-Frequency Top-Sets Reduction (`main.tex:298-301`) -/

/-- Number of largest sets retained by the McGregor–Tench–Vu bounded-frequency reduction:
`min m (k + ⌈k * f / η⌉) = O(k * f / η)`. -/
@[expose] noncomputable def boundedFreqKeepCount (m k f : ℕ) (η : ℝ) : ℕ :=
  min m (k + Nat.ceil ((k : ℝ) * (f : ℝ) / η))

/-- McGregor–Tench–Vu bounded-frequency lemma (`main.tex:298`):
if every element has frequency at most `f`, then the `r = boundedFreqKeepCount m k f η` largest
sets contain a `k`-subset covering at least `(1 - η) * optCoverage S k` elements. -/
theorem bounded_freq_top_sets_opt {n m k f : ℕ} (S : Fin m → Finset (Fin n))
    (hfreq : ∀ i : Fin n, freq S i ≤ f) (hk_pos : 0 < k) (hf : 0 < f)
    {η : ℝ} (hη_pos : 0 < η) :
    let r := boundedFreqKeepCount m k f η
    let top := topKIndices (fun j ↦ (S j).card) r
    ∃ J : Finset (Fin m), J ⊆ top ∧ J.card ≤ k ∧
      (1 - η) * (optCoverage S k : ℝ) ≤ (coverage S J : ℝ) := by
  intro r top
  obtain ⟨Istar, hIstar_card, hIstar_cov⟩ := exists_optCoverage S k
  by_cases hrm : r = m
  · have htop_univ : top = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_topKIndices, hrm, Nat.min_self, Fintype.card_fin]
    refine ⟨Istar, htop_univ ▸ Finset.subset_univ _, hIstar_card, ?_⟩
    rw [hIstar_cov]
    have hnn : (0 : ℝ) ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hr_lt : r < m := lt_of_le_of_ne (Nat.min_le_left _ _) hrm
    have hr_eq : r = k + Nat.ceil ((k : ℝ) * (f : ℝ) / η) := by
      unfold r boundedFreqKeepCount at hr_lt ⊢
      exact Nat.min_eq_right (by omega)
    have htop_card : top.card = r := by rw [card_topKIndices, Nat.min_eq_left hr_lt.le]
    let d := r - k
    have hd_eq : d = Nat.ceil ((k : ℝ) * (f : ℝ) / η) := by omega
    have hd_ge : (k : ℝ) * (f : ℝ) / η ≤ (d : ℝ) := by rw [hd_eq]; exact Nat.le_ceil _
    have hd_pos : 0 < d := by
      have hposR : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
      exact_mod_cast hposR
    let Iin := Istar ∩ top
    let Iout := Istar \ top
    by_cases hout : Iout = ∅
    · have hsub : Istar ⊆ top := Finset.sdiff_eq_empty_iff_subset.mp hout
      refine ⟨Istar, hsub, hIstar_card, ?_⟩
      rw [hIstar_cov]
      have hnn : (0 : ℝ) ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hout_ne : Iout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hout
      let sMax := Iout.sup (fun j ↦ (S j).card)
      have hsMax_ge_out : ∀ j ∈ Iout, (S j).card ≤ sMax :=
        fun j hj ↦ Finset.le_sup (f := fun j ↦ (S j).card) hj
      have hsMax_le_top : ∀ t ∈ top, sMax ≤ (S t).card := by
        intro t ht
        refine Finset.sup_le fun j hj ↦ ?_
        exact topKIndices_ge_outside (fun u ↦ (S u).card) r ht (Finset.mem_sdiff.mp hj).2
      have hcard_split : Iin.card + Iout.card = Istar.card :=
        Finset.card_inter_add_card_sdiff Istar top
      have hcov_split : optCoverage S k ≤ coverage S Iin + Iout.card * sMax := by
        rw [← hIstar_cov]
        have hunion : covered S Istar = covered S Iin ∪ covered S Iout := by
          rw [covered_eq_biUnion, covered_eq_biUnion, covered_eq_biUnion]
          dsimp only [Iin, Iout]
          rw [← Finset.union_biUnion]
          congr 1
          ext x
          by_cases hx : x ∈ top <;> simp
        have h1 : coverage S Istar ≤ coverage S Iin + coverage S Iout := by
          rw [coverage_eq_card_covered, coverage_eq_card_covered, coverage_eq_card_covered, hunion]
          exact Finset.card_union_le _ _
        have h2 : coverage S Iout ≤ ∑ j ∈ Iout, (S j).card := Finset.card_biUnion_le
        have h3 : ∑ j ∈ Iout, (S j).card ≤ Iout.card * sMax := by
          calc
            ∑ j ∈ Iout, (S j).card ≤ ∑ _j ∈ Iout, sMax := Finset.sum_le_sum hsMax_ge_out
            _ = Iout.card * sMax := by rw [Finset.sum_const, smul_eq_mul]
        omega
      -- Construct J_a ⊆ top of size Iin.card + a for 0 ≤ a ≤ Iout.card
      have hbuild : ∀ a ≤ Iout.card,
          ∃ J : Finset (Fin m), J ⊆ top ∧ J.card = Iin.card + a ∧
            d * (coverage S Iin + a * sMax) ≤ d * coverage S J + a * f * optCoverage S k := by
        intro a
        induction a with
        | zero =>
          intro _
          exact ⟨Iin, Finset.inter_subset_right, by simp, by simp⟩
        | succ a ih =>
          intro ha
          obtain ⟨J, hJsub, hJcard, hJcov⟩ := ih (Nat.le_of_succ_le ha)
          let R := top \ J
          have hRcard : R.card = r - (Iin.card + a) := by
            rw [Finset.card_sdiff_of_subset hJsub, htop_card, hJcard]
          have hd_le_R : d ≤ R.card := by omega
          have hRpos : 0 < R.card := lt_of_lt_of_le hd_pos hd_le_R
          have hRne : R.Nonempty := Finset.card_pos.mp hRpos
          have hsum_split :
              ∑ t ∈ R, (S t \ covered S J).card + ∑ t ∈ R, (S t ∩ covered S J).card =
                ∑ t ∈ R, (S t).card := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [add_comm]
            exact Finset.card_inter_add_card_sdiff (S t) (covered S J)
          have hsum_all : R.card * sMax ≤ ∑ t ∈ R, (S t).card := by
            calc
              R.card * sMax = ∑ _t ∈ R, sMax := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ t ∈ R, (S t).card :=
                Finset.sum_le_sum fun t ht ↦ hsMax_le_top t (Finset.mem_sdiff.mp ht).1
          have hsum_inter : ∑ t ∈ R, (S t ∩ covered S J).card ≤ f * optCoverage S k := by
            have hdouble :
                ∑ t ∈ R, (S t ∩ covered S J).card =
                  ∑ i ∈ covered S J, (R.filter (fun t ↦ i ∈ S t)).card := by
              have h1 : ∀ t ∈ R, (S t ∩ covered S J).card =
                  ∑ i ∈ covered S J, if i ∈ S t then 1 else 0 := by
                intro t _
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext i; simp [Finset.mem_inter, and_comm]
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
            rw [hdouble]
            have hterm : ∀ i ∈ covered S J, (R.filter (fun t ↦ i ∈ S t)).card ≤ f := by
              intro i _
              have hsub_f : R.filter (fun t ↦ i ∈ S t) ⊆ Finset.univ.filter (fun t ↦ i ∈ S t) :=
                Finset.filter_subset_filter _ (Finset.subset_univ R)
              exact (Finset.card_le_card hsub_f).trans (hfreq i)
            calc
              ∑ i ∈ covered S J, (R.filter (fun t ↦ i ∈ S t)).card
                  ≤ ∑ _i ∈ covered S J, f := Finset.sum_le_sum hterm
              _ = coverage S J * f := by rw [Finset.sum_const, smul_eq_mul]; rfl
              _ ≤ optCoverage S k * f :=
                    Nat.mul_le_mul_right f (coverage_le_optCoverage S (by omega))
              _ = f * optCoverage S k := Nat.mul_comm _ _
          obtain ⟨tStar, htStar_R, htStar_max⟩ :=
            Finset.exists_max_image R (fun t ↦ (S t \ covered S J).card) hRne
          have hmax_sum : ∑ t ∈ R, (S t \ covered S J).card ≤
              R.card * (S tStar \ covered S J).card := by
            calc
              ∑ t ∈ R, (S t \ covered S J).card
                  ≤ ∑ _t ∈ R, (S tStar \ covered S J).card := Finset.sum_le_sum htStar_max
              _ = R.card * (S tStar \ covered S J).card := by rw [Finset.sum_const, smul_eq_mul]
          have hstep_R : R.card * sMax ≤
              R.card * (S tStar \ covered S J).card + f * optCoverage S k := by omega
          have hstep_d : d * sMax ≤ d * (S tStar \ covered S J).card + f * optCoverage S k := by
            have hmul : R.card * (d * sMax) ≤
                R.card * (d * (S tStar \ covered S J).card + f * optCoverage S k) := by
              have h1 : d * (R.card * sMax) ≤
                  d * (R.card * (S tStar \ covered S J).card + f * optCoverage S k) :=
                Nat.mul_le_mul_left d hstep_R
              have h2 : d * (f * optCoverage S k) ≤ R.card * (f * optCoverage S k) :=
                Nat.mul_le_mul_right _ hd_le_R
              calc
                R.card * (d * sMax) = d * (R.card * sMax) := by ring
                _ ≤ d * (R.card * (S tStar \ covered S J).card) + d * (f * optCoverage S k) := by
                      simpa [Nat.mul_add] using h1
                _ ≤ d * (R.card * (S tStar \ covered S J).card) + R.card * (f * optCoverage S k) :=
                      Nat.add_le_add_left h2 _
                _ = R.card * (d * (S tStar \ covered S J).card + f * optCoverage S k) := by ring
            exact Nat.le_of_mul_le_mul_left hmul hRpos
          have htStar_top : tStar ∈ top := (Finset.mem_sdiff.mp htStar_R).1
          have htStar_notJ : tStar ∉ J := (Finset.mem_sdiff.mp htStar_R).2
          have hcov_ins :
              coverage S (insert tStar J) = coverage S J + (S tStar \ covered S J).card :=
            coverage_insert_sdiff S J tStar
          refine ⟨insert tStar J, Finset.insert_subset htStar_top hJsub,
            by rw [Finset.card_insert_of_notMem htStar_notJ, hJcard]; omega, ?_⟩
          rw [hcov_ins]
          calc
            d * (coverage S Iin + (a + 1) * sMax)
                = d * (coverage S Iin + a * sMax) + d * sMax := by ring
            _ ≤ (d * coverage S J + a * f * optCoverage S k) +
                  (d * (S tStar \ covered S J).card + f * optCoverage S k) :=
                Nat.add_le_add hJcov hstep_d
            _ = d * (coverage S J + (S tStar \ covered S J).card) +
                  (a + 1) * f * optCoverage S k := by ring
      obtain ⟨J, hJsub, hJcard, hJcov⟩ := hbuild Iout.card le_rfl
      refine ⟨J, hJsub, by omega, ?_⟩
      have hcomb_nat : d * optCoverage S k ≤ d * coverage S J + k * f * optCoverage S k := by
        have h1 : d * optCoverage S k ≤ d * (coverage S Iin + Iout.card * sMax) :=
          Nat.mul_le_mul_left d hcov_split
        have h2 : Iout.card * f * optCoverage S k ≤ k * f * optCoverage S k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right f (by omega))
        omega
      have hcombR : (d : ℝ) * (optCoverage S k : ℝ) ≤
          (d : ℝ) * (coverage S J : ℝ) + (k : ℝ) * (f : ℝ) * (optCoverage S k : ℝ) := by
        exact_mod_cast hcomb_nat
      have hkf_le : (k : ℝ) * (f : ℝ) ≤ η * (d : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hd_ge
        linarith
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hmul : (d : ℝ) * ((1 - η) * (optCoverage S k : ℝ)) ≤ (d : ℝ) * (coverage S J : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (optCoverage S k)]
      exact le_of_mul_le_mul_left hmul hd_posR

/-- Constructive `O(log m)`-round MPC protocol identifying the `r` largest sets
`topKIndices (fun j ↦ (S j).card) r` (`main.tex:298`). -/
@[expose] noncomputable def selectTopSetsProtocol (n m r : ℕ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  let wSize := Nat.clog 2 (n + 1) + 1
  let combineSize : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec wSize (fun j ↦ decodeNatVec m wSize a j + decodeNatVec m wSize b j)
  let rInit := localComputeRound m fun u mem ↦
    let setU := decodeFinset n mem
    encodeNatVec wSize (fun j : Fin m ↦ if j = u then setU.card else 0)
  let rAgg := convergeCastSteps m combineSize
  let rPick := localComputeRound m fun v mem ↦
    if v.val = 0 then
      let sizes := decodeNatVec m wSize mem
      encodeFinset (topKIndices sizes r)
    else []
  let rBcast := broadcastTreeSteps m
  { init := fun _ setJ ↦ encodeFinset setJ
    steps := [rInit] ++ rAgg ++ [rPick] ++ rBcast
    output := fun _ mem ↦ decodeFinset m mem }

/-- Correctness, round count (`2 * Nat.clog 2 m + 2`), and strict symmetric bandwidth
(`max n (max (m * (Nat.clog 2 (n + 1) + 1)) m)`) for `selectTopSetsProtocol`. -/
theorem selectTopSetsProtocol_spec {n m r : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n)) :
    let wSize := Nat.clog 2 (n + 1) + 1
    let proto := selectTopSetsProtocol n m r
    proto.rounds = 2 * Nat.clog 2 m + 2 ∧
    proto.WithinStrictBandwidth (max n (max (m * wSize) m)) S ∧
    proto.run S = PMF.pure (fun _ ↦ topKIndices (fun j ↦ (S j).card) r) ∧
    runSteps proto.steps (fun u ↦ encodeFinset (S u)) =
      PMF.pure (fun _ ↦ encodeFinset (topKIndices (fun j ↦ (S j).card) r)) := by
  intro wSize proto
  let B := max n (max (m * wSize) m)
  let combineSize : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec wSize (fun j ↦ decodeNatVec m wSize a j + decodeNatVec m wSize b j)
  let rInit := localComputeRound m fun u mem ↦
    let setU := decodeFinset n mem
    encodeNatVec wSize (fun j : Fin m ↦ if j = u then setU.card else 0)
  let rAgg := convergeCastSteps m combineSize
  let rPick := localComputeRound m fun v mem ↦
    if v.val = 0 then
      let sizes := decodeNatVec m wSize mem
      encodeFinset (topKIndices sizes r)
    else []
  let rBcast := broadcastTreeSteps m
  have hwSize_gt : ∀ j : Fin m, (S j).card < 2 ^ wSize := fun j ↦ by
    have h1 : (S j).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have h2 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h3 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ wSize :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hpos2w : 0 < 2 ^ wSize := Nat.two_pow_pos wSize
  have : NeZero (2 ^ wSize) := ⟨ne_of_gt hpos2w⟩
  let enc : (Fin m → Fin (2 ^ wSize)) → List Bool := fun v ↦ encodeNatVec wSize (fun j ↦ (v j).val)
  have hcomb : ∀ a b : Fin m → Fin (2 ^ wSize), combineSize (enc a) (enc b) = enc (a + b) := by
    intro a b
    simp only [combineSize, enc]
    rw [decodeNatVec_encodeNatVec (fun j ↦ (a j).isLt),
      decodeNatVec_encodeNatVec (fun j ↦ (b j).isLt)]
    exact encodeNatVec_congr fun j ↦ by
      simpa [Fin.val_add] using encodeNat_mod wSize ((a j).val + (b j).val)
  let vals : Fin m → (Fin m → Fin (2 ^ wSize)) :=
    fun u j ↦ if j = u then ⟨(S u).card, hwSize_gt u⟩ else ⟨0, hpos2w⟩
  have hsum_vals : ∑ u : Fin m, vals u = fun j ↦ ⟨(S j).card, hwSize_gt j⟩ := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [vals]
    · intro u _ hne; simp [vals, hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  let mem0 : Fin m → List Bool := fun u ↦ encodeFinset (S u)
  let mem1 : Fin m → List Bool := fun u ↦ enc (vals u)
  have hrun1 : runSteps [rInit] mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u
    simp only [mem0, mem1, decodeFinset_encodeFinset, enc, vals]
    congr 1; funext j; split_ifs <;> rfl
  have hbw1 : WithinStrictBandwidth B [rInit] mem0 := by
    refine withinStrictBandwidth_localComputeRound _ mem0
      (fun u ↦ by simp [mem0, B])
      (fun u ↦ by simp [B])
  obtain ⟨mem2, hrun2, hmem2_0, hbw2_raw⟩ :=
    convergeCastSteps_spec (B := m * wSize) hm enc combineSize vals hcomb (fun a ↦ by simp [enc])
  have hbw2 : WithinStrictBandwidth B rAgg mem1 :=
    withinStrictBandwidth_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hbw2_raw
  have hmem2_0' : mem2 ⟨0, hm⟩ = encodeNatVec wSize (fun j ↦ (S j).card) := by
    rw [hmem2_0, hsum_vals]
  have hmem2_len : ∀ u, (mem2 u).length ≤ m * wSize :=
    final_length_le_of_withinStrictBandwidth hbw2_raw (by rw [hrun2]; simp)
  let topMask := encodeFinset (topKIndices (fun j ↦ (S j).card) r)
  let mem3 : Fin m → List Bool := fun v ↦ if v.val = 0 then topMask else []
  have hrun3 : runSteps [rPick] mem2 = PMF.pure mem3 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext v
    by_cases hv : v.val = 0
    · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv; subst hv0
      simp only [↓reduceIte, hmem2_0', decodeNatVec_encodeNatVec hwSize_gt, mem3, topMask]
    · simp [hv, mem3]
  have hbw3 : WithinStrictBandwidth B [rPick] mem2 := by
    refine withinStrictBandwidth_localComputeRound _ mem2
      (fun u ↦ (hmem2_len u).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
      (fun v ↦ ?_)
    split_ifs
    · simp only [length_encodeFinset, B]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    · simp
  obtain ⟨hrun4, hbw4_raw⟩ := broadcastTreeSteps_spec (B := m) hm topMask mem3 (by simp [mem3])
    (fun u ↦ by dsimp only [mem3]; split_ifs <;> simp [topMask])
  have hbw4 : WithinStrictBandwidth B rBcast mem3 :=
    withinStrictBandwidth_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hbw4_raw
  have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  have hrun_steps : runSteps proto.steps (fun u ↦ encodeFinset (S u)) =
      PMF.pure (fun _ ↦ topMask) := by
    unfold proto selectTopSetsProtocol
    dsimp only
    rw [runSteps_append, runSteps_append, runSteps_append, hrun1, PMF.pure_bind,
      hrun2, PMF.pure_bind, hrun3, PMF.pure_bind, hrun4]
  refine ⟨?_, ?_, ?_, hrun_steps⟩
  · rw [MPCProtocol.rounds_eq_length]
    simp only [proto, selectTopSetsProtocol, List.length_append,
      List.length_singleton, length_convergeCastSteps, length_broadcastTreeSteps]
    omega
  · rw [MPCProtocol.withinStrictBandwidth_iff]
    dsimp only [proto, selectTopSetsProtocol]
    refine withinStrictBandwidth_append (withinStrictBandwidth_append
      (withinStrictBandwidth_append hbw1 ?_) ?_) ?_
    · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
    · intro m2 hm2
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
      have := hsupp hm2; subst this; exact hbw3
    · intro m3 hm3
      rw [runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind,
        hrun3] at hm3
      have := hsupp hm3; subst this; exact hbw4
  · rw [MPCProtocol.run_eq_map]
    rw [show (fun u ↦ proto.init u (S u)) = fun u ↦ encodeFinset (S u) from rfl, hrun_steps]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1; funext u
    exact decodeFinset_encodeFinset _

/-! ### Semantic API Lemmas for Subsampling and Tag Dispatch -/

/-- `dispatchSteps` preserves round-by-round determinism (`Subsingleton` coin types). -/
theorem dispatchSteps_det {m K wTag R : ℕ} (steps : Fin K → List (MPCRound m))
    (hdet : ∀ t r, r ∈ steps t → ∀ u, Subsingleton (r.Coin u)) :
    ∀ r ∈ dispatchSteps K wTag R steps, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  unfold dispatchSteps at hr
  simp only [List.mem_map, List.mem_finRange, true_and] at hr
  rcases hr with ⟨idx, rfl⟩
  change Subsingleton ((t : Fin K) → _)
  have hsub : ∀ t : Fin K,
      Subsingleton ((if h : idx.val < (steps t).length then (steps t)[idx.val]'h
        else MPCRound.det (fun _ _ _ ↦ []) (fun _ mem _ ↦ mem)).Coin u) := fun t ↦ by
    by_cases h : idx.val < (steps t).length
    · simp only [h, ↓reduceDIte]
      exact hdet t ((steps t)[idx.val]'h) (List.getElem_mem h) u
    · simp only [h, ↓reduceDIte]
      exact MPCRound.det_subsingleton _ _ u
  exact ⟨fun f g ↦ funext fun t ↦ @Subsingleton.elim _ (hsub t) (f t) (g t)⟩

/-- Membership characterization for `subsampledSet`. -/
theorem mem_subsampledSet {n : ℕ} (h : Fin n → Bool) (i : Fin n) :
    i ∈ subsampledSet h ↔ h i = true := by
  simp [subsampledSet]

/-- Coordinate evaluation of `subsampleFamily`. -/
theorem subsampleFamily_apply {n m : ℕ} (S : Fin m → Finset (Fin n)) (h : Fin n → Bool)
    (j : Fin m) :
    subsampleFamily S h j = S j ∩ subsampledSet h := rfl

/-- Coordinate evaluation of `reindexedSubsample`. -/
theorem reindexedSubsample_apply {n m : ℕ} (S : Fin m → Finset (Fin n)) (H : Finset (Fin n))
    (j : Fin m) :
    reindexedSubsample S H j =
      Finset.univ.filter (fun idx : Fin H.card ↦ (H.orderEmbOfFin rfl) idx ∈ S j) := rfl

/-- Positive-active-count evaluation of `subsampleThresh`. -/
theorem subsampleThresh_eq_of_pos {n m d n' : ℕ} (hn' : n' ≠ 0) (c_k ε_s : ℝ) :
    subsampleThresh n m d n' c_k ε_s =
      min (max 1 (2 * n)) (Nat.ceil (min 1 (6 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) /
        (ε_s ^ 2 * c_k * (n' : ℝ))) * ((max 1 (2 * n) : ℕ) : ℝ))) := by
  simp [subsampleThresh, hn']

/-- `subsampleThresh` is always at most `max 1 (2 * n)`. -/
theorem subsampleThresh_le_denom (n m d n' : ℕ) (c_k ε_s : ℝ) :
    subsampleThresh n m d n' c_k ε_s ≤ max 1 (2 * n) := by
  unfold subsampleThresh; split_ifs; · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- Formula characterization of `subsampleTargetBound`. -/
theorem subsampleTargetBound_eq (m d : ℕ) (c_k ε_s : ℝ) :
    subsampleTargetBound m d c_k ε_s =
      max (max m 2)
        (Nat.ceil (12 * ((m : ℝ) + (d : ℝ) * Real.log (m : ℝ)) / (c_k * ε_s ^ 2)) + 2) := rfl

/-- Ambient universe bit-length `n` is bounded by `subsampleBandwidth n m`. -/
theorem n_le_subsampleBandwidth (n m : ℕ) : n ≤ subsampleBandwidth n m :=
  Nat.le_add_right _ _

/-- Formula characterization of `boundedFreqKeepCount`. -/
theorem boundedFreqKeepCount_eq (m k f : ℕ) (η : ℝ) :
    boundedFreqKeepCount m k f η = min m (k + Nat.ceil ((k : ℝ) * (f : ℝ) / η)) := rfl

end Papers.arxiv_2411_11277

end
