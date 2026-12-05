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
public import Papers.arxiv_2411_11277.MWUSolver
import Cslib.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# MPC Composition Combinators and Pruning Stage (`arxiv-2411.11277`)

This module provides reusable bitstring-MPC composition primitives used to assemble Theorem 1,
the bounded-frequency reduction, the space-round tradeoff, and the deterministic value
approximation algorithm (`main.tex:123-131, 271-301`).

## Main definitions

* `padSteps`: pads any MPC step list to exact length `R` via identity no-op local rounds.
* `embedOnSubsetRound`, `embedOnSubsetSteps`: executes an `r`-machine MPC protocol dynamically on
  a subset `top ⊆ Fin m` of cardinality `r` encoded in every machine's memory.
* `computeFreqSteps`: `2 * Nat.clog 2 m + 1`-round frequency vector broadcast preserving `S u`.
* `pruneMaskedSteps`, `pruneMaskedBandwidth`: `≤ 2 * Nat.log 2 m + 3`-round MPC pruning of an
  arbitrary sub-collection `I_round ⊆ Fin m` to `≤ k` sets via `prefixCoverageProtocol`.

## Main results

* `padSteps_spec`: exact output distribution and strict bandwidth preservation for `padSteps`.
* `embedOnSubsetSteps_spec`: exact output distribution and strict bandwidth preservation for
  `embedOnSubsetSteps`.
* `computeFreqSteps_spec`: deterministic frequency broadcast preserving `S u`.
* `pruneMaskedSteps_spec`: deterministic `O(log m)`-round Lemma 3 pruning on masked collections.
* `lpNumBatches_le_uniform`: `n`-independent `O(1/ε)` upper bound on `lpNumBatches n ε`.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-- `PMF.bind` depends on its continuation only on the base support. -/
private theorem pmf_bind_congr_support' {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-! ### Round Padding Combinator (`padSteps`) -/

/-- Pad a list of MPC rounds to length `R` by appending `R - steps.length` identity local rounds. -/
@[expose] noncomputable def padSteps {m : ℕ} (R : ℕ) (steps : List (MPCRound m)) :
    List (MPCRound m) :=
  steps ++ List.replicate (R - steps.length) (localComputeRound m (fun _ mem ↦ mem))

/-- Exact length of `padSteps` whenever `steps.length ≤ R`. -/
theorem length_padSteps {m : ℕ} {R : ℕ} {steps : List (MPCRound m)} (h : steps.length ≤ R) :
    (padSteps R steps).length = R := by
  simp only [padSteps, List.length_append, List.length_replicate]
  omega

/-- No-op identity padding preserves exact output distributions and strict symmetric bandwidth. -/
theorem padSteps_spec {m R B : ℕ} (steps : List (MPCRound m)) (mem : Fin m → List Bool)
    (hbw : WithinStrictBandwidth B steps mem) :
    runSteps (padSteps R steps) mem = runSteps steps mem ∧
    WithinStrictBandwidth B (padSteps R steps) mem := by
  have hrep : ∀ (t : ℕ) (mem' : Fin m → List Bool), (∀ u, (mem' u).length ≤ B) →
      runSteps (List.replicate t (localComputeRound m (fun _ x ↦ x))) mem' = PMF.pure mem' ∧
      WithinStrictBandwidth B (List.replicate t (localComputeRound m (fun _ x ↦ x))) mem' := by
    intro t
    induction t with
    | zero =>
      intro mem' hlen
      exact ⟨runSteps_nil mem', hlen⟩
    | succ t ih =>
      intro mem' hlen
      rw [List.replicate_succ]
      have h1 : (localComputeRound m (fun _ x ↦ x)).step mem' = PMF.pure mem' :=
        step_localComputeRound _ mem'
      have hb1 : WithinStrictBandwidth B [localComputeRound m (fun _ x ↦ x)] mem' :=
        withinStrictBandwidth_localComputeRound _ mem' hlen hlen
      obtain ⟨h2, hb2⟩ := ih mem' hlen
      refine ⟨?_, ?_⟩
      · rw [runSteps_cons, h1, PMF.pure_bind]
        exact h2
      · rw [show localComputeRound m (fun _ x ↦ x) ::
            List.replicate t (localComputeRound m (fun _ x ↦ x)) =
            [localComputeRound m (fun _ x ↦ x)] ++
              List.replicate t (localComputeRound m (fun _ x ↦ x)) from rfl]
        refine withinStrictBandwidth_append hb1 fun m'' hm'' ↦ ?_
        rw [runSteps_cons, h1, PMF.pure_bind, runSteps_nil, PMF.support_pure,
          Set.mem_singleton_iff] at hm''
        subst hm''
        exact hb2
  unfold padSteps
  refine ⟨?_, ?_⟩
  · rw [runSteps_append]
    have hbind : (runSteps steps mem).bind
        (fun m' ↦ runSteps (List.replicate (R - steps.length)
          (localComputeRound m (fun _ x ↦ x))) m') =
        (runSteps steps mem).bind PMF.pure :=
      pmf_bind_congr_support' _ _ _ fun m' hm' ↦
        (hrep _ m' (final_length_le_of_withinStrictBandwidth hbw hm')).1
    rw [hbind, PMF.bind_pure]
  · refine withinStrictBandwidth_append hbw fun m' hm' ↦ ?_
    exact (hrep _ m' (final_length_le_of_withinStrictBandwidth hbw hm')).2

/-! ### Dynamic Subset Embedding Combinator (`embedOnSubsetSteps`) -/

/-- Marginal of an i.i.d. product distribution on `Fin m` restricted along an embedding
`emb : Fin r ↪ Fin m`. -/
private theorem pi_map_comp_emb {m r : ℕ} {β : Type*} [Finite β]
    (q : PMF β) (emb : Fin r ↪ Fin m) :
    (pi (fun _ : Fin m ↦ q)).map (fun c (i : Fin r) ↦ c (emb i)) =
      pi (fun _ : Fin r ↦ q) := by
  classical
  have := Fintype.ofFinite β
  let Rng : Finset (Fin m) := Finset.univ.image emb
  let Compl := {u : Fin m // u ∉ Rng}
  let extFn : (Fin r → β) → (Compl → β) → (Fin m → β) := fun y z u ↦
    if hu : u ∈ Rng then y (Classical.choose (Finset.mem_image.mp hu)) else z ⟨u, hu⟩
  have hext_emb : ∀ (y : Fin r → β) (z : Compl → β) (i : Fin r), extFn y z (emb i) = y i := by
    intro y z i
    have hmem : emb i ∈ Rng := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp only [extFn, hmem, ↓reduceDIte]
    congr 1
    exact emb.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  have hext_not : ∀ (y : Fin r → β) (z : Compl → β) (u : Compl), extFn y z u.val = z u := by
    intro y z ⟨u, hu⟩
    simp only [extFn, hu, ↓reduceDIte]
  let eAll : (Fin m → β) ≃ (Fin r → β) × (Compl → β) :=
    { toFun := fun c ↦ (fun i ↦ c (emb i), fun u ↦ c u.val)
      invFun := fun p ↦ extFn p.1 p.2
      left_inv := fun c ↦ by
        funext u
        by_cases hu : u ∈ Rng
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact hext_emb (fun j ↦ c (emb j)) (fun v ↦ c v.val) i
        · exact hext_not (fun j ↦ c (emb j)) (fun v ↦ c v.val) ⟨u, hu⟩
      right_inv := fun ⟨y, z⟩ ↦ Prod.ext (funext (hext_emb y z)) (funext (hext_not y z)) }
  have hpi_eAll :
      (pi (fun _ : Fin m ↦ q)).map eAll =
        (pi (fun _ : Fin r ↦ q)).bind (fun y ↦ (pi (fun _ : Compl ↦ q)).map (fun z ↦ (y, z))) := by
    ext ⟨y, z⟩
    rw [map_equiv_apply, bind_map_prodMk_apply, pi_apply, pi_apply, pi_apply]
    have hsplit : (Finset.univ : Finset (Fin m)) = Rng ∪ Rngᶜ := (Finset.union_compl Rng).symm
    rw [hsplit, Finset.prod_union disjoint_compl_right]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ h ↦ emb.injective h)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change q (extFn y z (emb i)) = q (y i)
      rw [hext_emb]
    · refine Finset.prod_bij (fun u hu ↦ ⟨u, Finset.mem_compl.mp hu⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.val, Finset.mem_compl.mpr v.property, Subtype.eta v _⟩)
        (fun u hu ↦ ?_)
      change q (extFn y z u) = q (z ⟨u, Finset.mem_compl.mp hu⟩)
      exact congrArg q (hext_not y z ⟨u, Finset.mem_compl.mp hu⟩)
  have hfst : (fun c : Fin m → β ↦ fun i : Fin r ↦ c (emb i)) = Prod.fst ∘ eAll := rfl
  rw [hfst, ← PMF.map_comp, hpi_eAll, PMF.map_bind]
  have hinner : ∀ y : Fin r → β,
      ((pi (fun _ : Compl ↦ q)).map (fun z ↦ (y, z))).map Prod.fst = PMF.pure y := by
    intro y
    rw [PMF.map_comp]
    ext y'
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hy : y' = y
    · subst hy
      simp only [Function.comp_apply, ↓reduceIte, PMF.tsum_coe]
    · simp [hy]
  simp_rw [hinner]
  exact PMF.bind_pure _

/-- Diagonal projection of independent product coins along an embedding `emb : Fin r ↪ Fin m`. -/
private theorem pi_map_emb_diag {m r : ℕ} {α : Fin r → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (emb : Fin r ↪ Fin m) :
    (pi (fun _ : Fin m ↦ pi p)).map (fun c (i : Fin r) ↦ c (emb i) i) = pi p := by
  have : Finite ((i : Fin r) → α i) := inferInstance
  have hcomp :
      (fun c : Fin m → (i : Fin r) → α i ↦ fun i : Fin r ↦ c (emb i) i) =
        (fun g : Fin r → (i : Fin r) → α i ↦ fun i : Fin r ↦ g i i) ∘
          (fun c : Fin m → (i : Fin r) → α i ↦ fun i : Fin r ↦ c (emb i)) := rfl
  rw [hcomp, ← PMF.map_comp, pi_map_comp_emb (pi p) emb,
    ← pi_map (f := fun (i : Fin r) (g : (j : Fin r) → α j) ↦ g i)]
  congr 1; funext i
  exact pi_map_eval p i

/-- Embed a single `r`-machine MPC round onto a dynamic subset `top ⊆ Fin m` of cardinality `r`
encoded as the leading `m`-bit mask in every machine's memory (`main.tex:298`). -/
noncomputable def embedOnSubsetRound (m r : ℕ) (step : MPCRound r) : MPCRound m where
  Coin := fun _ ↦ (i : Fin r) → step.Coin i
  fintypeCoin := fun _ ↦ Pi.instFintype
  coinDist := fun _ ↦ pi step.coinDist
  send := fun u mem c v ↦
    let top := decodeFinset m (mem.take m)
    if htop : top.card = r then
      if hu : u ∈ top then
        if hv : v ∈ top then
          let e := top.orderIsoOfFin htop
          step.send (e.symm ⟨u, hu⟩) (mem.drop m) (c (e.symm ⟨u, hu⟩)) (e.symm ⟨v, hv⟩)
        else []
      else []
    else []
  update := fun v mem c inbox ↦
    let tb := mem.take m
    let top := decodeFinset m tb
    if htop : top.card = r then
      if hv : v ∈ top then
        let e := top.orderIsoOfFin htop
        tb ++ step.update (e.symm ⟨v, hv⟩) (mem.drop m) (c (e.symm ⟨v, hv⟩))
          (fun j : Fin r ↦ inbox (e j).val)
      else mem
    else mem

/-- Embed a multi-round `r`-machine MPC step list onto a dynamic `r`-element subset of `Fin m`. -/
noncomputable def embedOnSubsetSteps (m r : ℕ) (steps : List (MPCRound r)) : List (MPCRound m) :=
  steps.map (embedOnSubsetRound m r)

/-- Exact round count of `embedOnSubsetSteps`. -/
@[simp] theorem length_embedOnSubsetSteps (m r : ℕ) (steps : List (MPCRound r)) :
    (embedOnSubsetSteps m r steps).length = steps.length := by
  simp [embedOnSubsetSteps]

/-- Generalized multi-round specification for `embedOnSubsetSteps` supporting any per-machine
`m`-bit tag `tagOf u` that decodes to `top` on `u ∈ top` and either to `top` or to a set of
cardinality `≠ r` on `u ∉ top`. -/
private theorem embedOnSubsetSteps_spec_gen {m r B : ℕ} (steps : List (MPCRound r))
    (top : Finset (Fin m)) (htop : top.card = r)
    (tagOf pay : Fin m → List Bool)
    (htag_len : ∀ u, (tagOf u).length = m)
    (htag_in : ∀ u ∈ top, decodeFinset m (tagOf u) = top)
    (htag_out : ∀ u ∉ top, (decodeFinset m (tagOf u)).card ≠ r ∨ decodeFinset m (tagOf u) = top)
    (hpay_out : ∀ u ∉ top, (pay u).length ≤ B)
    (hbw : WithinStrictBandwidth B steps (fun i : Fin r ↦ pay ((top.orderIsoOfFin htop) i).val)) :
    let e := top.orderIsoOfFin htop
    let liftMem : (Fin r → List Bool) → Fin m → List Bool := fun memR u ↦
      tagOf u ++ (if hu : u ∈ top then memR (e.symm ⟨u, hu⟩) else pay u)
    runSteps (embedOnSubsetSteps m r steps) (fun u ↦ tagOf u ++ pay u) =
      (runSteps steps (fun i : Fin r ↦ pay (e i).val)).map liftMem ∧
    WithinStrictBandwidth (m + B) (embedOnSubsetSteps m r steps) (fun u ↦ tagOf u ++ pay u) := by
  intro e liftMem
  let emb : Fin r ↪ Fin m := ⟨fun i ↦ (e i).val, fun a b h ↦ e.injective (Subtype.ext h)⟩
  have hinit_lift : (fun u ↦ tagOf u ++ pay u) = liftMem (fun i ↦ pay (e i).val) := by
    funext u
    dsimp only [liftMem]
    by_cases hu : u ∈ top
    · simp only [hu, ↓reduceDIte]
      have heq : (e (e.symm ⟨u, hu⟩)).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
      rw [heq]
    · simp only [hu, ↓reduceDIte]
  have haux : ∀ (st : List (MPCRound r)) (memR : Fin r → List Bool),
      WithinStrictBandwidth B st memR →
      runSteps (embedOnSubsetSteps m r st) (liftMem memR) =
        (runSteps st memR).map liftMem ∧
      WithinStrictBandwidth (m + B) (embedOnSubsetSteps m r st) (liftMem memR) := by
    intro st
    induction st with
    | nil =>
      intro memR hbw0
      refine ⟨by simp [embedOnSubsetSteps, runSteps_nil, PMF.map, PMF.pure_bind], fun u ↦ ?_⟩
      dsimp only [embedOnSubsetSteps, List.map_nil, liftMem]
      rw [List.length_append, htag_len u]
      split_ifs with hu
      · have := hbw0 (e.symm ⟨u, hu⟩); omega
      · have := hpay_out u hu; omega
    | cons r0 rest ih =>
      intro memR hbw_c
      rcases hbw_c with ⟨hmem_le, hstep_bw⟩
      have hsend_eq : ∀ (c : Fin m → (i : Fin r) → r0.Coin i) (u v : Fin m),
          (embedOnSubsetRound m r r0).send u (liftMem memR u) (c u) v =
            if hu : u ∈ top then
              if hv : v ∈ top then
                r0.send (e.symm ⟨u, hu⟩) (memR (e.symm ⟨u, hu⟩))
                  (c u (e.symm ⟨u, hu⟩)) (e.symm ⟨v, hv⟩)
              else []
            else [] := by
        intro c u v
        dsimp only [embedOnSubsetRound, liftMem]
        rw [List.take_left' (htag_len u), List.drop_left' (htag_len u)]
        by_cases hu : u ∈ top
        · rw [htag_in u hu]
          simp only [htop, hu, ↓reduceDIte]
          by_cases hv : v ∈ top
          · simp only [hv, ↓reduceDIte]; rfl
          · simp only [hv, ↓reduceDIte]
        · simp only [hu, ↓reduceDIte]
          rcases htag_out u hu with hne | heq
          · simp only [hne, ↓reduceDIte]
          · rw [heq]; simp only [htop, hu, ↓reduceDIte]
      have hnext_eq : ∀ (c : Fin m → (i : Fin r) → r0.Coin i),
          (embedOnSubsetRound m r r0).nextMem (liftMem memR) c =
            liftMem (r0.nextMem memR (fun i ↦ c (emb i) i)) := by
        intro c
        funext v
        rw [show (embedOnSubsetRound m r r0).nextMem (liftMem memR) c v =
            (embedOnSubsetRound m r r0).update v (liftMem memR v) (c v)
              (fun u ↦ (embedOnSubsetRound m r r0).send u (liftMem memR u) (c u) v) from
            MPCRound.nextMem_apply _ _ _ _]
        dsimp only [embedOnSubsetRound, liftMem]
        simp only [MPCRound.nextMem_apply]
        rw [List.take_left' (htag_len v), List.drop_left' (htag_len v)]
        by_cases hv : v ∈ top
        · rw [htag_in v hv]
          simp only [htop, hv, ↓reduceDIte]
          congr 1
          have hev : emb (e.symm ⟨v, hv⟩) = v :=
            congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
          rw [hev]
          congr 1; funext j
          have hj_mem : (e j).val ∈ top := (e j).property
          have hsym_j : e.symm ⟨(e j).val, hj_mem⟩ = j := by
            apply e.injective; exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _))
          have hsend_j_eq : ∀ (a : Fin r) (c' : (i : Fin r) → r0.Coin i) (b : Fin r),
              a = j → r0.send a (memR a) (c' a) b = r0.send j (memR j) (c' j) b := by
            rintro _ _ _ rfl; rfl
          have hsend_j := hsend_eq c (e j).val v
          dsimp only [embedOnSubsetRound, liftMem] at hsend_j
          rw [hsend_j]
          simp only [hj_mem, hv, ↓reduceDIte]
          exact hsend_j_eq (e.symm ⟨(e j).val, hj_mem⟩) (c (e j).val) (e.symm ⟨v, hv⟩) hsym_j
        · simp only [hv, ↓reduceDIte]
          rcases htag_out v hv with hne | heq
          · simp only [hne, ↓reduceDIte]
          · rw [heq]; simp only [htop, hv, ↓reduceDIte]
      have hstep_dist :
          (embedOnSubsetRound m r r0).step (liftMem memR) =
            (r0.step memR).map liftMem := by
        have hcomp :
            (embedOnSubsetRound m r r0).nextMem (liftMem memR) =
            liftMem ∘ (fun c' : (i : Fin r) → r0.Coin i ↦ r0.nextMem memR c') ∘
              (fun c : Fin m → (i : Fin r) → r0.Coin i ↦ fun i : Fin r ↦ c (emb i) i) := by
          funext c; exact hnext_eq c
        have : ∀ i : Fin r, Finite (r0.Coin i) := fun i ↦ @Finite.of_fintype _ (r0.fintypeCoin i)
        have hstep_lhs :
            (embedOnSubsetRound m r r0).step (liftMem memR) =
              (pi (fun _ : Fin m ↦ pi r0.coinDist)).map
                (liftMem ∘ (fun c' : (i : Fin r) → r0.Coin i ↦ r0.nextMem memR c') ∘
                  (fun c : Fin m → (i : Fin r) → r0.Coin i ↦ fun i : Fin r ↦ c (emb i) i)) :=
          congrArg (fun fn ↦ (pi (fun _ : Fin m ↦ pi r0.coinDist)).map fn) hcomp
        rw [hstep_lhs, ← PMF.map_comp, ← PMF.map_comp, pi_map_emb_diag r0.coinDist emb]
        rfl
      refine ⟨?_, ?_⟩
      · simp only [embedOnSubsetSteps, List.map_cons, runSteps_cons]
        rw [hstep_dist, PMF.bind_map, PMF.map_bind]
        refine pmf_bind_congr_support' (r0.step memR) _ _ fun memR' hmemR' ↦ ?_
        rw [MPCRound.step_eq_map] at hmemR'
        rw [PMF.mem_support_map_iff] at hmemR'
        obtain ⟨c0, hc0, rfl⟩ := hmemR'
        have hc0' : ∀ i, c0 i ∈ (r0.coinDist i).support := (mem_support_pi_iff _ _).mp hc0
        exact (ih _ (hstep_bw c0 hc0').2.2).1
      · simp only [embedOnSubsetSteps, List.map_cons]
        refine ⟨fun u ↦ ?_, fun c hc ↦ ?_⟩
        · dsimp only [liftMem]
          rw [List.length_append, htag_len u]
          split_ifs with hu
          · have := hmem_le (e.symm ⟨u, hu⟩); omega
          · have := hpay_out u hu; omega
        · let c0 : (i : Fin r) → r0.Coin i := fun i ↦ c (emb i) i
          have hc0 : ∀ i, c0 i ∈ (r0.coinDist i).support := fun i ↦
            (mem_support_pi_iff _ _).mp (hc (emb i)) i
          obtain ⟨hsend, hrecv, hnext⟩ := hstep_bw c0 hc0
          refine ⟨fun u ↦ ?_, fun v ↦ ?_, ?_⟩
          · by_cases hu : u ∈ top
            · let i := e.symm ⟨u, hu⟩
              have heu : emb i = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
              have hsum :
                  ∑ v : Fin m,
                      ((embedOnSubsetRound m r r0).send u (liftMem memR u) (c u) v).length =
                    ∑ j : Fin r, (r0.send i (memR i) (c0 i) j).length := by
                rw [← Finset.sum_subset (Finset.subset_univ top) (fun v _ hv ↦ by
                  rw [hsend_eq c u v]; simp [hu, hv])]
                refine Finset.sum_bij (fun v hv ↦ e.symm ⟨v, hv⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a ha b hb h ↦ by
                    have := congrArg (fun x ↦ (e x).val) h
                    simpa [e.apply_symm_apply] using this)
                  (fun j _ ↦ ⟨(e j).val, (e j).property, by
                    apply e.injective
                    exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _))⟩)
                  (fun v hv ↦ by
                    rw [hsend_eq c u v]
                    simp only [hu, hv, ↓reduceDIte, i, c0, heu])
              rw [hsum]
              exact (hsend i).trans (Nat.le_add_left B m)
            · have hz : ∀ v : Fin m,
                  ((embedOnSubsetRound m r r0).send u (liftMem memR u) (c u) v).length = 0 :=
                fun v ↦ by rw [hsend_eq c u v]; simp [hu]
              simp [hz]
          · by_cases hv : v ∈ top
            · let j := e.symm ⟨v, hv⟩
              have hsum :
                  ∑ u : Fin m,
                      ((embedOnSubsetRound m r r0).send u (liftMem memR u) (c u) v).length =
                    ∑ i : Fin r, (r0.send i (memR i) (c0 i) j).length := by
                rw [← Finset.sum_subset (Finset.subset_univ top) (fun u _ hu ↦ by
                  rw [hsend_eq c u v]; simp [hu])]
                refine Finset.sum_bij (fun u hu ↦ e.symm ⟨u, hu⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun a ha b hb h ↦ by
                    have := congrArg (fun x ↦ (e x).val) h
                    simpa [e.apply_symm_apply] using this)
                  (fun i _ ↦ ⟨(e i).val, (e i).property, by
                    apply e.injective
                    exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _))⟩)
                  (fun u hu ↦ by
                    rw [hsend_eq c u v]
                    have heu : emb (e.symm ⟨u, hu⟩) = u :=
                      congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
                    simp only [hu, hv, ↓reduceDIte, j, c0, heu])
              rw [hsum]
              exact (hrecv j).trans (Nat.le_add_left B m)
            · have hz : ∀ u : Fin m,
                  ((embedOnSubsetRound m r r0).send u (liftMem memR u) (c u) v).length = 0 :=
                fun u ↦ by rw [hsend_eq c u v]; simp [hv]
              simp [hz]
          · rw [hnext_eq c]
            exact (ih _ hnext).2
  rw [hinit_lift]
  exact haux steps (fun i ↦ pay (e i).val) hbw

/-- Multi-round exact distribution and strict bandwidth preservation for `embedOnSubsetSteps` when
every machine holds `encodeFinset top ++ pay u`. -/
theorem embedOnSubsetSteps_spec {m r B : ℕ} (steps : List (MPCRound r))
    (top : Finset (Fin m)) (htop : top.card = r)
    (pay : Fin m → List Bool)
    (hpay_out : ∀ u ∉ top, (pay u).length ≤ B)
    (hbw : WithinStrictBandwidth B steps (fun i : Fin r ↦ pay ((top.orderIsoOfFin htop) i).val)) :
    let e := top.orderIsoOfFin htop
    let tagBits := encodeFinset top
    let liftMem : (Fin r → List Bool) → Fin m → List Bool := fun memR u ↦
      tagBits ++ (if hu : u ∈ top then memR (e.symm ⟨u, hu⟩) else pay u)
    runSteps (embedOnSubsetSteps m r steps) (fun u ↦ tagBits ++ pay u) =
      (runSteps steps (fun i : Fin r ↦ pay (e i).val)).map liftMem ∧
    WithinStrictBandwidth (m + B) (embedOnSubsetSteps m r steps) (fun u ↦ tagBits ++ pay u) :=
  embedOnSubsetSteps_spec_gen steps top htop (fun _ ↦ encodeFinset top) pay
    (fun _ ↦ length_encodeFinset top)
    (fun _ _ ↦ decodeFinset_encodeFinset top)
    (fun _ _ ↦ Or.inr (decodeFinset_encodeFinset top))
    hpay_out hbw

/-- Multi-round exact distribution and strict bandwidth preservation for `embedOnSubsetSteps` when
only machines in `top` hold `encodeFinset top` and machines outside `top` hold `encodeFinset ∅`
(`0 < r`). This avoids broadcasting `top` to the `m - r` inactive machines. -/
theorem embedOnSubsetSteps_masked_spec {m r B : ℕ} (hr : 0 < r) (steps : List (MPCRound r))
    (top : Finset (Fin m)) (htop : top.card = r)
    (pay : Fin m → List Bool)
    (hpay_out : ∀ u ∉ top, (pay u).length ≤ B)
    (hbw : WithinStrictBandwidth B steps (fun i : Fin r ↦ pay ((top.orderIsoOfFin htop) i).val)) :
    let e := top.orderIsoOfFin htop
    let tagOf : Fin m → List Bool := fun u ↦
      if u ∈ top then encodeFinset top else encodeFinset (∅ : Finset (Fin m))
    let liftMem : (Fin r → List Bool) → Fin m → List Bool := fun memR u ↦
      tagOf u ++ (if hu : u ∈ top then memR (e.symm ⟨u, hu⟩) else pay u)
    runSteps (embedOnSubsetSteps m r steps) (fun u ↦ tagOf u ++ pay u) =
      (runSteps steps (fun i : Fin r ↦ pay (e i).val)).map liftMem ∧
    WithinStrictBandwidth (m + B) (embedOnSubsetSteps m r steps) (fun u ↦ tagOf u ++ pay u) :=
  embedOnSubsetSteps_spec_gen steps top htop
    (fun u ↦ if u ∈ top then encodeFinset top else encodeFinset (∅ : Finset (Fin m))) pay
    (fun u ↦ by split_ifs <;> exact length_encodeFinset _)
    (fun u hu ↦ by simp [hu, decodeFinset_encodeFinset])
    (fun u hu ↦ Or.inl (by simp [hu, decodeFinset_encodeFinset]; omega))
    hpay_out hbw

/-! ### Frequency Vector Broadcast Stage (`computeFreqSteps`) -/

/-- Constructive `2 * Nat.clog 2 m + 1`-round MPC stage that, starting from `encodeFinset (S u)`
on each machine `u`, computes and broadcasts `freq S` while preserving `S u`: ends with
`encodeFinset (S u) ++ encodeNatVec (Nat.clog 2 (m + 1) + 1) (freq S)`. -/
noncomputable def computeFreqSteps (n m : ℕ) : List (MPCRound m) :=
  let wF := Nat.clog 2 (m + 1) + 1
  let combineFreq : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec wF (fun i ↦ decodeNatVec n wF a i + decodeNatVec n wF b i)
  let rInit := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n mem
    mem ++ encodeNatVec wF (fun i ↦ if i ∈ setU then 1 else 0)
  [rInit] ++ carryStateSteps n (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)

/-- Exact round count of `computeFreqSteps`: `2 * Nat.clog 2 m + 1`. -/
@[simp] theorem length_computeFreqSteps (n m : ℕ) :
    (computeFreqSteps n m).length = 2 * Nat.clog 2 m + 1 := by
  simp only [computeFreqSteps, List.length_append, List.length_singleton, length_carryStateSteps,
    length_convergeCastSteps, length_broadcastTreeSteps]
  omega

/-- Every round of `computeFreqSteps` is deterministic (`Subsingleton` coin type). -/
theorem computeFreqSteps_det (n m : ℕ) :
    ∀ r ∈ computeFreqSteps n m, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  unfold computeFreqSteps at hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with rfl | hcs
  · exact localComputeRound_det _ u
  · refine carryStateSteps_det n (fun r' hr' v ↦ ?_) r hcs u
    simp only [List.mem_append] at hr'
    rcases hr' with h1 | h2
    · exact convergeCastSteps_det m _ r' h1 v
    · exact broadcastTreeSteps_det m r' h2 v

/-- Exact deterministic execution and strict bandwidth `n + n * (Nat.clog 2 (m + 1) + 1)` for
`computeFreqSteps`. -/
theorem computeFreqSteps_spec {n m : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n)) :
    let wF := Nat.clog 2 (m + 1) + 1
    runSteps (computeFreqSteps n m) (fun u ↦ encodeFinset (S u)) =
      PMF.pure (fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (freq S)) ∧
    WithinStrictBandwidth (n + n * wF) (computeFreqSteps n m) (fun u ↦ encodeFinset (S u)) := by
  intro wF
  let combineFreq : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec wF (fun i ↦ decodeNatVec n wF a i + decodeNatVec n wF b i)
  let rInit := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n mem
    mem ++ encodeNatVec wF (fun i ↦ if i ∈ setU then 1 else 0)
  let rFreq := carryStateSteps n (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
  have hm_lt : m < 2 ^ wF := by
    have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ wF :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hpos2w : 0 < 2 ^ wF := Nat.two_pow_pos wF
  have : NeZero (2 ^ wF) := ⟨ne_of_gt hpos2w⟩
  let enc : (Fin n → Fin (2 ^ wF)) → List Bool := fun v ↦ encodeNatVec wF (fun i ↦ (v i).val)
  have hcomb : ∀ a b : Fin n → Fin (2 ^ wF), combineFreq (enc a) (enc b) = enc (a + b) := by
    intro a b
    simp only [combineFreq, enc]
    rw [decodeNatVec_encodeNatVec (fun i ↦ (a i).isLt),
      decodeNatVec_encodeNatVec (fun i ↦ (b i).isLt)]
    refine encodeNatVec_congr fun i ↦ ?_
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
      simpa [vals] using sum_ite_mem_eq_freq S i
    rw [hsum_f, Nat.mod_eq_of_lt (lt_of_le_of_lt (freq_le_m S i) hm_lt)]
  have hmem₁0' : mem₁ ⟨0, hm⟩ = encodeNatVec wF (freq S) := by rw [hmem₁0, hsum_eq]
  have hmem₁_len : ∀ u, (mem₁ u).length ≤ n * wF :=
    final_length_le_of_withinStrictBandwidth hbw₁ (by rw [hrun₁]; simp)
  obtain ⟨hrun₂, hbw₂⟩ :=
    broadcastTreeSteps_spec hm (encodeNatVec wF (freq S)) mem₁ hmem₁0' hmem₁_len
  have hfreq_run :
      runSteps (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
        (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) =
        PMF.pure (fun _ ↦ encodeNatVec wF (freq S)) ∧
      WithinStrictBandwidth (n * wF) (convergeCastSteps m combineFreq ++ broadcastTreeSteps m)
        (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) := by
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
  have hrun_init : runSteps [rInit] mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u
    simp [mem0, mem1, decodeFinset_encodeFinset]
  have hbw_init : WithinStrictBandwidth (n + n * wF) [rInit] mem0 :=
    withinStrictBandwidth_localComputeRound _ mem0 (fun u ↦ by simp [mem0])
      (fun u ↦ by simp [mem0])
  have hrun_f : runSteps rFreq mem1 =
      PMF.pure (fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (freq S)) := by
    change runSteps (carryStateSteps n _)
      (fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0)) = _
    rw [runSteps_carryStateSteps _ (fun u ↦ encodeFinset (S u))
      (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0))
      (fun u ↦ length_encodeFinset _), hfreq_run.1]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply]
  have hbw_f : WithinStrictBandwidth (n + n * wF) rFreq mem1 :=
    withinStrictBandwidth_carryStateSteps _ (fun u ↦ encodeFinset (S u))
      (fun u ↦ encodeNatVec wF (fun i ↦ if i ∈ S u then 1 else 0))
      (fun u ↦ length_encodeFinset _) hfreq_run.2
  have hsteps_eq : computeFreqSteps n m = [rInit] ++ rFreq := rfl
  rw [hsteps_eq]
  refine ⟨by rw [runSteps_append, hrun_init, PMF.pure_bind, hrun_f],
    withinStrictBandwidth_append hbw_init fun m' hm' ↦ ?_⟩
  rw [hrun_init, PMF.support_pure, Set.mem_singleton_iff] at hm'
  subst hm'
  exact hbw_f

/-! ### Masked Parallel-Prefix Pruning Stage (`pruneMaskedSteps`) -/

/-- Bandwidth bound for `pruneMaskedSteps n m k`. -/
@[expose] def pruneMaskedBandwidth (n m : ℕ) : ℕ :=
  m + max (max n (Nat.clog 2 (n + 1) + 1)) (m * (Nat.clog 2 (n + 1) + 1))

/-- Constructive `≤ 2 * Nat.log 2 m + 3`-round MPC pruning stage (`main.tex:271-286`):
starting from `encodeFinset (S u) ++ encodeFinset I_round` on every machine `u`, masks out sets
outside `I_round`, runs `prefixCoverageProtocol n m`, gathers marginal coverages to machine `0`,
and outputs `encodeFinset A` on machine `0` (and `encodeFinset ∅` elsewhere) with `A ⊆ I_round`
and `A.card ≤ k`. -/
noncomputable def pruneMaskedSteps (n m k : ℕ) : List (MPCRound m) :=
  let rMask := localComputeRound m fun u mem ↦
    let setU := decodeFinset n (mem.take n)
    let mask := mem.drop n
    let iRound := decodeFinset m mask
    mask ++ encodeFinset (if u ∈ iRound then setU else ∅)
  let rPref := carryStateSteps m (prefixCoverageProtocol n m).steps
  let rGather : MPCRound m :=
    MPCRound.det
      (fun _ mem v ↦ if v.val = 0 then mem.drop m else [])
      (fun v mem inbox ↦
        if v.val = 0 then
          let iRound := decodeFinset m (mem.take m)
          if iRound.card ≤ k then encodeFinset iRound
          else
            let s := iRound.card
            let e := iRound.orderIsoOfFin rfl
            let phi : Fin s → ℕ := fun t ↦ decodeNat (inbox (e t).val)
            let chosen := (topKIndices phi k).image (fun t ↦ (e t).val)
            encodeFinset chosen
        else encodeFinset (∅ : Finset (Fin m)))
  [rMask] ++ rPref ++ [rGather]

/-- Round count bound for `pruneMaskedSteps`: at most `2 * Nat.log 2 m + 3`. -/
theorem length_pruneMaskedSteps_le (n m k : ℕ) :
    (pruneMaskedSteps n m k).length ≤ 2 * Nat.log 2 m + 3 := by
  have hpref := (lem_prefix_coverage (fun _ : Fin m ↦ (∅ : Finset (Fin n)))).1
  rw [MPCProtocol.rounds_eq_length] at hpref
  simp only [pruneMaskedSteps, List.length_append, List.length_singleton, length_carryStateSteps]
  omega

/-- Deterministic correctness, strict bandwidth, and Lemma 3 coverage retention for
`pruneMaskedSteps`. -/
theorem pruneMaskedSteps_spec {n m k : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (iRound : Finset (Fin m)) :
    ∃ A : Finset (Fin m),
      runSteps (pruneMaskedSteps n m k) (fun u ↦ encodeFinset (S u) ++ encodeFinset iRound) =
        PMF.pure (fun v ↦ if v.val = 0 then encodeFinset A
          else encodeFinset (∅ : Finset (Fin m))) ∧
      WithinStrictBandwidth (pruneMaskedBandwidth n m) (pruneMaskedSteps n m k)
        (fun u ↦ encodeFinset (S u) ++ encodeFinset iRound) ∧
      A ⊆ iRound ∧
      A.card ≤ k ∧
      ∀ {γ : ℝ}, 0 ≤ γ → (iRound.card : ℝ) ≤ (1 + γ) * (k : ℝ) →
        (1 - γ) * (coverage S iRound : ℝ) ≤ (coverage S A : ℝ) := by
  let w := Nat.clog 2 (n + 1) + 1
  let B := pruneMaskedBandwidth n m
  let Smask : Fin m → Finset (Fin n) := fun u ↦ if u ∈ iRound then S u else ∅
  have hn_lt : n < 2 ^ w := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hB_ge : m + max n w ≤ B := by
    unfold B pruneMaskedBandwidth; exact Nat.add_le_add_left (le_max_left _ _) m
  have hB_mw : m + m * w ≤ B := by
    unfold B pruneMaskedBandwidth; exact Nat.add_le_add_left (le_max_right _ _) m
  have hB_nm : n + m ≤ B := by
    have : n ≤ max n w := le_max_left n w
    omega
  have hB_w : w ≤ m * w := by
    have := Nat.mul_le_mul_right w hm; simpa using this
  let rMask := localComputeRound m fun u mem ↦
    let setU := decodeFinset n (mem.take n)
    let mask := mem.drop n
    let iR := decodeFinset m mask
    mask ++ encodeFinset (if u ∈ iR then setU else ∅)
  let rPref := carryStateSteps m (prefixCoverageProtocol n m).steps
  let rGather : MPCRound m :=
    MPCRound.det
      (fun _ mem v ↦ if v.val = 0 then mem.drop m else [])
      (fun v mem inbox ↦
        if v.val = 0 then
          let iR := decodeFinset m (mem.take m)
          if iR.card ≤ k then encodeFinset iR
          else
            let s := iR.card
            let e := iR.orderIsoOfFin rfl
            let phi : Fin s → ℕ := fun t ↦ decodeNat (inbox (e t).val)
            let chosen := (topKIndices phi k).image (fun t ↦ (e t).val)
            encodeFinset chosen
        else encodeFinset (∅ : Finset (Fin m)))
  let mem0 : Fin m → List Bool := fun u ↦ encodeFinset (S u) ++ encodeFinset iRound
  let mem1 : Fin m → List Bool := fun u ↦ encodeFinset iRound ++ encodeFinset (Smask u)
  let mem2 : Fin m → List Bool := fun u ↦
    encodeFinset iRound ++ encodeNat w (marginalCover Smask u)
  have hrun1 : runSteps [rMask] mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u
    simp only [mem0, mem1, List.take_left' (length_encodeFinset (S u)),
      List.drop_left' (length_encodeFinset (S u)), decodeFinset_encodeFinset, Smask]
  have hbw1 : WithinStrictBandwidth B [rMask] mem0 :=
    withinStrictBandwidth_localComputeRound _ mem0
      (fun u ↦ by simp only [mem0, List.length_append, length_encodeFinset]; omega)
      (fun u ↦ by
        simp only [mem0, List.take_left' (length_encodeFinset (S u)),
          List.drop_left' (length_encodeFinset (S u)), List.length_append, length_encodeFinset]
        omega)
  obtain ⟨hpref_run, hpref_bw⟩ := prefixCoverageProtocol_runSteps Smask
  have hrun2 : runSteps rPref mem1 = PMF.pure mem2 := by
    rw [runSteps_carryStateSteps _ (fun _ ↦ encodeFinset iRound) (fun u ↦ encodeFinset (Smask u))
      (fun _ ↦ length_encodeFinset iRound), hpref_run]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem2, w]
  have hbw2 : WithinStrictBandwidth B rPref mem1 :=
    withinStrictBandwidth_mono hB_ge
      (withinStrictBandwidth_carryStateSteps _ (fun _ ↦ encodeFinset iRound)
        (fun u ↦ encodeFinset (Smask u)) (fun _ ↦ length_encodeFinset iRound) hpref_bw)
  let s := iRound.card
  let e : Fin s ≃o iRound := iRound.orderIsoOfFin rfl
  let Ssub : Fin s → Finset (Fin n) := fun t ↦ S (e t).val
  have hmarg_eq : ∀ t : Fin s, marginalCover Smask (e t).val = marginalCover Ssub t := by
    intro t
    rw [marginalCover_eq_card_sdiff, marginalCover_eq_card_sdiff]
    have hsm : Smask (e t).val = Ssub t := by simp [Smask, Ssub, (e t).property]
    rw [hsm]
    congr 2
    ext x
    simp only [strictPrefixUnion_eq_biUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨l, hl, hxl⟩
      by_cases hlm : l ∈ iRound
      · simp only [Smask, hlm, ↓reduceIte] at hxl
        refine ⟨e.symm ⟨l, hlm⟩, ?_, ?_⟩
        · have heq : (e (e.symm ⟨l, hlm⟩)).val = l :=
            congrArg Subtype.val (e.apply_symm_apply ⟨l, hlm⟩)
          have hlt : e (e.symm ⟨l, hlm⟩) < e t := by
            change (e (e.symm ⟨l, hlm⟩)).val < (e t).val
            rwa [heq]
          exact e.lt_iff_lt.mp hlt
        · have heq : (e (e.symm ⟨l, hlm⟩)).val = l :=
            congrArg Subtype.val (e.apply_symm_apply ⟨l, hlm⟩)
          simpa [Ssub, heq] using hxl
      · simp [Smask, hlm] at hxl
    · rintro ⟨u, hu, hxu⟩
      refine ⟨(e u).val, ?_, ?_⟩
      · exact e.lt_iff_lt.mpr hu
      · simp only [Smask, (e u).property, ↓reduceIte]
        exact hxu
  let A : Finset (Fin m) :=
    if iRound.card ≤ k then iRound
    else (topKIndices (marginalCover Ssub) k).image (fun t ↦ (e t).val)
  have hgather_step : rGather.step mem2 =
      PMF.pure (fun v ↦ if v.val = 0 then encodeFinset A
        else encodeFinset (∅ : Finset (Fin m))) := by
    unfold rGather
    rw [MPCRound.step_det]
    congr 1; funext v
    by_cases hv : v.val = 0
    · dsimp only [mem2]
      have hiR_eq :
          decodeFinset m ((encodeFinset iRound ++ encodeNat w (marginalCover Smask v)).take m) =
            iRound := by
        rw [List.take_left' (length_encodeFinset iRound), decodeFinset_encodeFinset]
      simp only [hv, ↓reduceIte]
      generalize decodeFinset m
        ((encodeFinset iRound ++ encodeNat w (marginalCover Smask v)).take m) = jR at hiR_eq ⊢
      subst jR
      dsimp only [A]
      split_ifs
      · rfl
      · congr 1
        refine congrArg (Finset.image (fun t ↦ (e t).val))
          (congrArg (fun (f : Fin s → ℕ) ↦ topKIndices f k) (funext fun t ↦ ?_))
        rw [List.drop_left' (length_encodeFinset iRound)]
        have hlt : marginalCover Smask (e t).val < 2 ^ w :=
          lt_of_le_of_lt (by
            rw [marginalCover_eq_card_sdiff]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hn_lt
        rw [decodeNat_encodeNat hlt, hmarg_eq t]
    · simp only [hv, ↓reduceIte]
  have hrGather_send : ∀ u mem c v, rGather.send u mem c v =
      if v.val = 0 then mem.drop m else [] := fun u mem c v ↦ MPCRound.det_send_eq rfl u mem c v
  have hbw3 : WithinStrictBandwidth B [rGather] mem2 := by
    refine ⟨fun u ↦ by
        simp only [mem2, List.length_append, length_encodeFinset, length_encodeNat]; omega,
      fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro u
      let z : Fin m := ⟨0, hm⟩
      have hsum : ∑ v : Fin m, (rGather.send u (mem2 u) (c u) v).length = w := by
        rw [Finset.sum_eq_single z]
        · simp [hrGather_send, z, mem2, List.drop_left' (length_encodeFinset iRound)]
        · intro v _ hne
          have hv : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hrGather_send, hv]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hsum]; omega
    · intro v
      by_cases hv : v.val = 0
      · have hsum : ∑ u : Fin m, (rGather.send u (mem2 u) (c u) v).length = m * w := by
          calc
            ∑ u : Fin m, (rGather.send u (mem2 u) (c u) v).length
                = ∑ _u : Fin m, w := Finset.sum_congr rfl fun u _ ↦ by
                    simp [hrGather_send, hv, mem2,
                      List.drop_left' (length_encodeFinset iRound)]
            _ = m * w := by simp
        rw [hsum]; omega
      · have hz : ∀ u : Fin m, (rGather.send u (mem2 u) (c u) v).length = 0 := fun u ↦ by
          simp [hrGather_send, hv]
        simp [hz]
    · intro v
      have hst : rGather.nextMem mem2 c =
          fun u ↦ if u.val = 0 then encodeFinset A else encodeFinset (∅ : Finset (Fin m)) := by
        apply pmf_pure_inj
        rw [← hgather_step]
        unfold rGather; rw [MPCRound.step_det]; rfl
      rw [congrFun hst v]
      split_ifs <;> simp only [length_encodeFinset] <;> omega
  have hsteps_eq : pruneMaskedSteps n m k = [rMask] ++ rPref ++ [rGather] := rfl
  have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsteps_eq, runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind,
      runSteps_cons, hgather_step, PMF.pure_bind, runSteps_nil]
  · rw [hsteps_eq]
    refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw1 ?_) ?_
    · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
    · intro m2 hm2
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
      have := hsupp hm2; subst this; exact hbw3
  · dsimp only [A]
    split_ifs
    · exact Finset.Subset.refl _
    · intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e t).property
  · dsimp only [A]
    split_ifs with hle
    · exact hle
    · refine (Finset.card_image_le).trans ?_
      rw [card_topKIndices]
      exact Nat.min_le_left k s
  · intro γ hγ hcard_le
    dsimp only [A]
    split_ifs with hle
    · have h1 : (1 - γ) * (coverage S iRound : ℝ) ≤ 1 * (coverage S iRound : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    · have hks : k ≤ s := by omega
      obtain ⟨_, hcomb⟩ := lemma_fraction_of_a_collection_combinatorial Ssub hγ hks hcard_le
      have hcov_univ : coverage Ssub Finset.univ = coverage S iRound := by
        rw [coverage_eq_card_covered, coverage_eq_card_covered, covered_eq_biUnion,
          covered_eq_biUnion]
        dsimp only [Ssub]
        congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, hxt⟩; exact ⟨(e t).val, (e t).property, hxt⟩
        · rintro ⟨j, hj, hxj⟩
          refine ⟨e.symm ⟨j, hj⟩, ?_⟩
          have heq : (e (e.symm ⟨j, hj⟩)).val = j :=
            congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
          rwa [heq]
      have hcov_img : coverage S ((topKIndices (marginalCover Ssub) k).image (fun t ↦ (e t).val)) =
          coverage Ssub (topKIndices (marginalCover Ssub) k) := by
        rw [coverage_eq_card_covered, coverage_eq_card_covered, covered_eq_biUnion,
          covered_eq_biUnion]
        dsimp only [Ssub]
        congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨j, ⟨t, ht, rfl⟩, hxj⟩; exact ⟨t, ht, hxj⟩
        · rintro ⟨t, ht, hxt⟩; exact ⟨(e t).val, ⟨t, ht, rfl⟩, hxt⟩
      rw [hcov_img, ← hcov_univ]
      exact hcomb

/-! ### Uniform (`n`-Independent) Upper Bound on `lpNumBatches` -/

/-- Uniform (`n`-independent) `O(1/ε)` upper bound on `lpNumBatches n ε` for all `n : ℕ` and
`0 < ε`. -/
theorem lpNumBatches_le_uniform (n : ℕ) {ε : ℝ} (hε_pos : 0 < ε) :
    lpNumBatches n ε ≤ Nat.ceil (4 / ε) + 2 := by
  let G := lpBatchSize n
  let Q := lpNumGuesses n ε
  have hG_pos : 0 < G := lpBatchSize_pos n
  have hG_ge2 : 2 ≤ G := lpBatchSize_ge_two n
  have hlog_n : Real.log ((n : ℝ) + 2) ≤ (G : ℝ) := by
    have hpow : (n : ℝ) + 2 ≤ (2 : ℝ) ^ G := by
      have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
      have h2 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ G :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      exact_mod_cast (show n + 2 ≤ 2 ^ G by omega)
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    calc
      Real.log ((n : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ G) :=
        Real.log_le_log (by positivity) hpow
      _ = (G : ℝ) * Real.log 2 := Real.log_pow 2 G
      _ ≤ (G : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ = (G : ℝ) := mul_one _
  let K := Nat.ceil (4 / ε)
  have hQ_le : Q ≤ G * (K + 1) := by
    have hceil : Nat.ceil (4 * Real.log ((n : ℝ) + 2) / ε) ≤ G * K := by
      refine Nat.ceil_le.mpr ?_
      have hK : 4 / ε ≤ (K : ℝ) := Nat.le_ceil _
      have hdiv : 4 * Real.log ((n : ℝ) + 2) / ε ≤ (G : ℝ) * (4 / ε) := by
        have h1 : 4 * Real.log ((n : ℝ) + 2) / ε = Real.log ((n : ℝ) + 2) * (4 / ε) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hlog_n (by positivity)
      calc
        4 * Real.log ((n : ℝ) + 2) / ε ≤ (G : ℝ) * (4 / ε) := hdiv
        _ ≤ (G : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg G)
        _ = ((G * K : ℕ) : ℝ) := by push_cast; rfl
    change Nat.ceil (4 * Real.log ((n : ℝ) + 2) / ε) + 2 ≤ G * (K + 1)
    rw [Nat.mul_add, mul_one]
    omega
  change (Q + G - 1) / G ≤ K + 2
  rw [Nat.div_le_iff_le_mul_add_pred hG_pos]
  have h1 : G * (K + 1) = G * K + G := by ring
  have h2 : G * (K + 2) = G * K + 2 * G := by ring
  omega


/-! ### Determinism and Monotonicity API for `padSteps` and `pruneMaskedBandwidth` -/

/-- `padSteps` preserves round-by-round determinism (`Subsingleton` coin types). -/
theorem padSteps_det {m : ℕ} (R : ℕ) {steps : List (MPCRound m)}
    (hdet : ∀ r ∈ steps, ∀ u, Subsingleton (r.Coin u)) :
    ∀ r ∈ padSteps R steps, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  unfold padSteps at hr
  simp only [List.mem_append, List.mem_replicate] at hr
  rcases hr with h1 | ⟨_, rfl⟩
  · exact hdet r h1 u
  · exact localComputeRound_det _ u

/-- `pruneMaskedBandwidth` is monotone in `n`. -/
theorem pruneMaskedBandwidth_mono_n {n₁ n₂ m : ℕ} (hn : n₁ ≤ n₂) :
    pruneMaskedBandwidth n₁ m ≤ pruneMaskedBandwidth n₂ m := by
  unfold pruneMaskedBandwidth
  have hcl := Nat.clog_mono_right 2 (show n₁ + 1 ≤ n₂ + 1 by omega)
  have hmw := Nat.mul_le_mul_left m (show Nat.clog 2 (n₁ + 1) + 1 ≤ Nat.clog 2 (n₂ + 1) + 1
    by omega)
  exact Nat.add_le_add_left (max_le_max (max_le_max hn (by omega)) hmw) m

end Papers.arxiv_2411_11277

end
