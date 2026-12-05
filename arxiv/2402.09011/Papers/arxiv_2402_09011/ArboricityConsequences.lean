module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.ArboricityTemplate
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Bounded-Arboricity MWIS Bounds (Theorems 4.7, 4.8, 4.9, 4.10)

This module proves all four main consequences of Algorithm 4 (`lemma_template`) in Section 4.2
(`main.tex:561-585`), together with a self-contained `CONGEST` formalization of the local-ratio
amplification lemma (`[FaourGGKR22]`, Lemma 4.6) and the `α = 1` lower bound explaining the
threshold `α ≥ 2 ^ (3 / τ)` in Theorem 4.9:

1. **Theorem 4.7 / 1.5 (`theorem:linear-in-alpha`)**: `k = ⌈1 / τ⌉` gives an
   `(8 ^ ⌈1 / τ⌉ * α) = O_τ(α)`-approximation in `O_τ(α ^ τ * log n + log* N)` `CONGEST` rounds.
2. **Local-Ratio Amplification (`localRatioAmplifyProtocol`, `localRatioAmplify_spec`) &
   Theorem 4.8 / 1.6 (`theorem:delta-epsilon`)**: iterating any `(C * Δ)`-approximation protocol
   `r = ⌈C * log(1 + 1 / ε)⌉` times with residual weights `w_{t+1} = w_t - d_t` followed by `r`
   1-bit backward greedy rounds produces a `Δ * (1 + ε)`-approximation in `r * (T + 2)` `CONGEST`
   rounds; plugging in Theorem 4.7 gives a `Δ * (1 + ε)`-approximation in
   `O_τ((α ^ τ * log n + log* N) * log(1 + 1 / ε))` `CONGEST` rounds.
3. **Theorem 4.9 / 1.7 (`theorem:one-plus-tau`)**: setting `k = ⌊(τ / 3) * log₂ α⌋` achieves an
   exact `α ^ (1 + τ)`-approximation for all `α ≥ 2 ^ (3 / τ)` (and `8 * α ^ (1 + τ)` for all
   `α ≥ 1` with `k = max 1 ⌊(τ / 3) * log₂ α⌋`) in `O_τ((log α + 1) * log n + log* N)` `CONGEST`
   rounds; moreover, `not_exists_exact_mwis_tree_local` proves that an exact `1`-approximation
   (`α ^ (1 + τ) = 1` at `α = 1`) is impossible in `T` rounds on `(2T + 5)`-vertex path graphs.
4. **Theorem 4.10 / 1.8 (`theorem:delta-conditional`)**: whenever `α ≤ Δ ^ (1 - c)` (`0 < c < 1`),
   Theorem 4.9 with `τ = c / (2 * (1 - c))` yields a `Δ ^ (1 - c / 2)`-approximation (for
   `α ≥ 2 ^ (6 * (1 - c) / c)`, and `8 * Δ ^ (1 - c / 2)` for all `α ≥ 1`) in
   `O_c((log α + 1) * log n + log* N)` `CONGEST` rounds.

## Main definitions

* `localRatioForwardProtocol`, `localRatioBackwardProtocol`, `localRatioAmplifyProtocol`,
  `localRatioAmplifyRounds`: `CONGEST` local-ratio amplification (`[FaourGGKR22]`, Lemma 4.6).
* `pathGraph`: path graph on `Fin m` used for the `α = 1` impossibility witness.

## Main results

* `theorem_linear_in_alpha`: Theorem 4.7 / 1.5 (`theorem:linear-in-alpha`).
* `localRatioAmplify_spec`, `theorem_delta_epsilon`: Theorem 4.8 / 1.6 (`theorem:delta-epsilon`).
* `theorem_one_plus_tau_exact`, `theorem_one_plus_tau_all`, `not_exists_exact_mwis_tree_local`:
  Theorem 4.9 / 1.7 (`theorem:one-plus-tau`) and `α = 1` impossibility witness.
* `theorem_delta_conditional`: Theorem 4.10 / 1.8 (`theorem:delta-conditional`).
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

/-! ### 1. Theorem 4.7 / 1.5 (`theorem:linear-in-alpha`, `main.tex:202-204, 562-567`) -/

section LinearInAlpha

/-- **Theorem 4.7 / Theorem 1.5 (`theorem:linear-in-alpha`, `main.tex:202-204, 562-567`)**:
for any constant `τ > 0` and any graph `G` of arboricity at most `α` (`1 ≤ α`), running
Algorithm 4 with `k = ⌈1 / τ⌉` computes an `(8 ^ ⌈1 / τ⌉ * α)`-approximation for MWIS in
`O_τ(α ^ τ * log n + log* N)` synchronous `CONGEST` rounds (since `α ^ (1 / ⌈1 / τ⌉) ≤ α ^ τ`). -/
theorem theorem_linear_in_alpha {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) {τ : ℝ} (hτ : 0 < τ)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let n := Fintype.card V
    let k := Nat.ceil (1 / τ)
    let X := Finset.univ.filter fun v =>
      (templateProtocol n N α k).run G (fun u => (uid u, w u))
        (templateRounds n N α k) v = true
    1 ≤ k ∧
    (α : ℝ) ^ (1 / (k : ℝ)) ≤ (α : ℝ) ^ τ ∧
    IsApproxMWIS G w ((8 : ℝ) ^ k * (α : ℝ)) X ∧
    weightSum w Finset.univ ≤ (8 : ℝ) ^ k * (α : ℝ) * weightSum w X := by
  intro n k X
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
  have h1τ : 1 / (k : ℝ) ≤ τ := by
    have hk_ge : 1 / τ ≤ (k : ℝ) := Nat.le_ceil (1 / τ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_le_iff₀ hk_pos]
    have hmul := (div_le_iff₀ hτ).1 hk_ge
    linarith
  have hrpow_le : (α : ℝ) ^ (1 / (k : ℝ)) ≤ (α : ℝ) ^ τ :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hα) h1τ
  have htmpl := lemma_template G hα harb hk1 uid huid w hw
  exact ⟨hk1, hrpow_le, htmpl.2.2.1, htmpl.2.2.2⟩

end LinearInAlpha

/-! ### 2. Local-Ratio Amplification (`[FaourGGKR22]`, Lemma 4.6) & Theorem 4.8 / 1.6 -/

section LocalRatioAmplify

/-- Forward stage of local-ratio amplification (`[FaourGGKR22]`, Lemma 4.6): executes `r` iterations
of `T_A + 1` rounds each. In each iteration `t`, runs `A` for `T_A` rounds on `(uid v, max 0 curW)`,
then spends 1 round broadcasting `(sel_t, curW v)` so every node subtracts
`d_t(v) = (if sel_t then curW v else 0) + ∑_{u ∈ N(v), sel_t u} curW u` from `curW v` and pushes
`sel_t` onto its local selection history. -/
@[expose] noncomputable def localRatioForwardProtocol {N : ℕ} {S_A M_A : Type*}
    (A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool) (T_A : ℕ) :
    BroadcastProtocol (Fin N × ℝ) ((Fin N × ℝ × List Bool) × S_A) (M_A ⊕ (Bool × ℝ)) (List Bool)
    where
  init x := ((x.1, x.2, []), A.init (x.1, max 0 x.2))
  send r st :=
    if r % (T_A + 1) < T_A then
      Sum.inl (A.send (r % (T_A + 1)) st.2)
    else
      let sel := A.output st.2 && decide (0 < st.1.2.1)
      Sum.inr (sel, st.1.2.1)
  recv r st ms :=
    if r % (T_A + 1) < T_A then
      (st.1, A.recv (r % (T_A + 1)) st.2 (ms.filterMap Sum.getLeft?))
    else
      let sel := A.output st.2 && decide (0 < st.1.2.1)
      let nbrSum := (ms.map fun m =>
        match m with
        | Sum.inr (true, wu) => wu
        | _ => 0).sum
      let d := (if sel then st.1.2.1 else 0) + nbrSum
      let newW := st.1.2.1 - d
      let newHist := sel :: st.1.2.2
      ((st.1.1, newW, newHist), A.init (st.1.1, max 0 newW))
  output st := st.1.2.2

theorem protocolHasCongestBandwidth_localRatioForward {N : ℕ} {S_A M_A : Type*}
    {A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool} (T_A : ℕ) {w_A b_A r_A : ℕ}
    (hA : ProtocolHasCongestBandwidth A w_A b_A r_A) :
    ProtocolHasCongestBandwidth (localRatioForwardProtocol A T_A)
      (max w_A 4 + 1) (max 4 b_A) (max r_A 1) := by
  have h1 : HasCongestBandwidth (Bool × ℝ) (1 + 0 + 2) (max (max 2 1) (max 2 1)) (0 + 1) :=
    hasCongestBandwidth_prod (hasCongestBandwidth_bool le_rfl) hasCongestBandwidth_real
  have hsum := hasCongestBandwidth_sum hA h1
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  omega

/-- Backward greedy stage of local-ratio amplification: in `r` 1-bit `CONGEST` rounds, pops the
selection history `(I_{r-1}, ..., I_0)` and adds `v` to `S` iff `v ∈ I_t` and no neighbor is
already in `S`. -/
@[expose] def localRatioBackwardProtocol :
    BroadcastProtocol (List Bool) (Bool × List Bool) Bool Bool where
  init hist := (false, hist)
  send _ st := st.1
  recv _ st ms :=
    match st.2 with
    | [] => (st.1, [])
    | h :: tail =>
      let join := h && decide (ms.count true = 0)
      (st.1 || join, tail)
  output st := st.1

theorem protocolHasCongestBandwidth_localRatioBackward :
    ProtocolHasCongestBandwidth localRatioBackwardProtocol 1 2 0 :=
  hasCongestBandwidth_bool le_rfl

/-- Full local-ratio amplification `CONGEST` protocol (`[FaourGGKR22]`, Lemma 4.6): `r` forward
iterations of `T_A + 1` rounds followed by `r` 1-bit backward greedy rounds. -/
@[expose] noncomputable def localRatioAmplifyProtocol {N : ℕ} {S_A M_A : Type*}
    (A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool) (T_A r : ℕ) :=
  (localRatioForwardProtocol A T_A).seq (r * (T_A + 1)) localRatioBackwardProtocol

/-- Total synchronous `CONGEST` round count `r * (T_A + 1) + r` of `localRatioAmplifyProtocol`. -/
@[expose] def localRatioAmplifyRounds (T_A r : ℕ) : ℕ :=
  r * (T_A + 1) + r

theorem protocolHasCongestBandwidth_localRatioAmplify {N : ℕ} {S_A M_A : Type*}
    {A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool} (T_A r : ℕ) {w_A b_A r_A : ℕ}
    (hA : ProtocolHasCongestBandwidth A w_A b_A r_A) :
    ProtocolHasCongestBandwidth (localRatioAmplifyProtocol A T_A r)
      (max w_A 4 + 2) (max 4 b_A) (max r_A 1) := by
  have h1 := protocolHasCongestBandwidth_localRatioForward T_A hA
  have h2 := protocolHasCongestBandwidth_localRatioBackward
  have hsum := hasCongestBandwidth_sum h1 h2
  refine hasCongestBandwidth_mono hsum (by omega) ?_ (by omega)
  omega

/-- Inductive residual weight, selection history, and chosen independent set `I_t` of the forward
local-ratio stage. -/
private noncomputable def lrForwardStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} {S_A M_A : Type*}
    (A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool) (T_A : ℕ)
    (uid : V → Fin N) (w : V → ℝ) : ℕ → V → ℝ × List Bool
  | 0 => fun v => (w v, [])
  | t + 1 => fun v =>
      let prev := lrForwardStep G A T_A uid w t
      let sel : V → Bool := fun u =>
        A.run G (fun z => (uid z, max 0 (prev z).1)) T_A u && decide (0 < (prev u).1)
      let d := (if sel v then (prev v).1 else 0) +
        ∑ u ∈ G.neighborFinset v, if sel u then (prev u).1 else 0
      ((prev v).1 - d, sel v :: (prev v).2)

private theorem lrForward_state_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} {S_A M_A : Type*}
    (A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool) (T_A : ℕ)
    (uid : V → Fin N) (w : V → ℝ) :
    ∀ t : ℕ,
      (∀ v : V,
        (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z)) (t * (T_A + 1)) v =
          ((uid v, lrForwardStep G A T_A uid w t v),
            A.init (uid v, max 0 (lrForwardStep G A T_A uid w t v).1))) ∧
      ∀ j ≤ T_A, ∀ v : V,
        (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z)) (t * (T_A + 1) + j) v =
          ((uid v, lrForwardStep G A T_A uid w t v),
            A.state G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w t z).1)) j v) := by
  intro t
  have hTpos : 0 < T_A + 1 := Nat.succ_pos T_A
  have hstep_inner :
      ∀ (m : ℕ),
        (∀ v : V,
          (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z)) (m * (T_A + 1)) v =
            ((uid v, lrForwardStep G A T_A uid w m v),
              A.init (uid v, max 0 (lrForwardStep G A T_A uid w m v).1))) →
        ∀ j ≤ T_A, ∀ v : V,
          (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
              (m * (T_A + 1) + j) v =
            ((uid v, lrForwardStep G A T_A uid w m v),
              A.state G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w m z).1)) j v) := by
    intro m hbase j hj
    induction j with
    | zero => intro v; simpa using hbase v
    | succ j ihj =>
      intro v
      have hmod : (m * (T_A + 1) + j) % (T_A + 1) = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hlt : j < T_A := by omega
      rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
      change (if (m * (T_A + 1) + j) % (T_A + 1) < T_A then
        (((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
            (m * (T_A + 1) + j) v).1,
          A.recv ((m * (T_A + 1) + j) % (T_A + 1))
            ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
              (m * (T_A + 1) + j) v).2
            (((G.neighborFinset v).val.map fun u =>
              (localRatioForwardProtocol A T_A).send (m * (T_A + 1) + j)
                ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
                  (m * (T_A + 1) + j) u)).filterMap Sum.getLeft?))
        else _) = _
      simp only [hmod, hlt, ↓reduceIte]
      have hsend :
          (((G.neighborFinset v).val.map fun u =>
            (localRatioForwardProtocol A T_A).send (m * (T_A + 1) + j)
              ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
                (m * (T_A + 1) + j) u)).filterMap Sum.getLeft?) =
          (G.neighborFinset v).val.map fun u =>
            A.send j (A.state G
              (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w m z).1)) j u) := by
        have hmap :
            ((G.neighborFinset v).val.map fun u =>
              (localRatioForwardProtocol A T_A).send (m * (T_A + 1) + j)
                ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
                  (m * (T_A + 1) + j) u)) =
            (G.neighborFinset v).val.map fun u =>
              (Sum.inl (A.send j
                (A.state G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w m z).1)) j u)) :
                  M_A ⊕ (Bool × ℝ)) := by
          refine Multiset.map_congr rfl fun u _ => ?_
          change (if (m * (T_A + 1) + j) % (T_A + 1) < T_A then
            Sum.inl (A.send ((m * (T_A + 1) + j) % (T_A + 1)) _) else _) = _
          simp only [hmod, hlt, ↓reduceIte]
          rw [ihj (by omega) u]
        rw [hmap, Multiset.filterMap_map]
        exact congrFun (Multiset.filterMap_eq_map _) _
      rw [ihj (by omega) v, hsend, BroadcastProtocol.state_succ]
  induction t with
  | zero =>
    have h0 : ∀ v : V,
        (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z)) (0 * (T_A + 1)) v =
          ((uid v, lrForwardStep G A T_A uid w 0 v),
            A.init (uid v, max 0 (lrForwardStep G A T_A uid w 0 v).1)) := by
      intro v; rw [Nat.zero_mul]; rfl
    exact ⟨h0, hstep_inner 0 h0⟩
  | succ t iht =>
    obtain ⟨_, ih_in⟩ := iht
    have hnext : ∀ v : V,
        (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
            ((t + 1) * (T_A + 1)) v =
          ((uid v, lrForwardStep G A T_A uid w (t + 1) v),
            A.init (uid v, max 0 (lrForwardStep G A T_A uid w (t + 1) v).1)) := by
      intro v
      have hrew : (t + 1) * (T_A + 1) = t * (T_A + 1) + T_A + 1 := by ring
      have hmod : (t * (T_A + 1) + T_A) % (T_A + 1) = T_A := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self T_A)]
      have hnlt : ¬ T_A < T_A := Nat.lt_irrefl T_A
      rw [hrew, BroadcastProtocol.state_succ]
      change (if (t * (T_A + 1) + T_A) % (T_A + 1) < T_A then _ else
        let st := (localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
          (t * (T_A + 1) + T_A) v
        let sel := A.output st.2 && decide (0 < st.1.2.1)
        let nbrSum := (((G.neighborFinset v).val.map fun u =>
          (localRatioForwardProtocol A T_A).send (t * (T_A + 1) + T_A)
            ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
              (t * (T_A + 1) + T_A) u)).map fun m =>
          match m with | Sum.inr (true, wu) => wu | _ => 0).sum
        let d := (if sel then st.1.2.1 else 0) + nbrSum
        let newW := st.1.2.1 - d
        ((st.1.1, newW, sel :: st.1.2.2), A.init (st.1.1, max 0 newW))) = _
      simp only [hmod, hnlt, ↓reduceIte]
      have hstT := ih_in T_A le_rfl
      have hsum_eq :
          (((G.neighborFinset v).val.map fun u =>
            (localRatioForwardProtocol A T_A).send (t * (T_A + 1) + T_A)
              ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
                (t * (T_A + 1) + T_A) u)).map fun m =>
            match m with | Sum.inr (true, wu) => wu | _ => 0).sum =
          ∑ u ∈ G.neighborFinset v,
            if (A.run G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w t z).1)) T_A u &&
              decide (0 < (lrForwardStep G A T_A uid w t u).1)) = true
            then (lrForwardStep G A T_A uid w t u).1 else 0 := by
        rw [Multiset.map_map]
        rw [Finset.sum_eq_multiset_sum]
        congr 1
        refine Multiset.map_congr rfl fun u _ => ?_
        dsimp only [Function.comp_def]
        change (match ((if (t * (T_A + 1) + T_A) % (T_A + 1) < T_A then
            Sum.inl (A.send ((t * (T_A + 1) + T_A) % (T_A + 1))
              ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
                (t * (T_A + 1) + T_A) u).2)
          else Sum.inr (A.output ((localRatioForwardProtocol A T_A).state G
                (fun z => (uid z, w z)) (t * (T_A + 1) + T_A) u).2 &&
              decide (0 < ((localRatioForwardProtocol A T_A).state G
                (fun z => (uid z, w z)) (t * (T_A + 1) + T_A) u).1.2.1),
            ((localRatioForwardProtocol A T_A).state G
              (fun z => (uid z, w z)) (t * (T_A + 1) + T_A) u).1.2.1)) : M_A ⊕ (Bool × ℝ)) with
          | Sum.inr (true, wu) => wu
          | _ => 0) = _
        simp only [hmod, hnlt, ↓reduceIte, hstT u]
        change (match ((Sum.inr (A.run G
            (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w t z).1)) T_A u &&
            decide (0 < (lrForwardStep G A T_A uid w t u).1),
            (lrForwardStep G A T_A uid w t u).1)) : M_A ⊕ (Bool × ℝ)) with
          | Sum.inr (true, wu) => wu
          | _ => 0) = _
        cases hsel : (A.run G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w t z).1)) T_A u &&
            decide (0 < (lrForwardStep G A T_A uid w t u).1)) <;> rfl
      rw [hsum_eq, hstT v]
      rfl
    exact ⟨hnext, hstep_inner (t + 1) hnext⟩

/-- **Local-Ratio Amplification Specification (`[FaourGGKR22]`, Lemma 4.6, `main.tex:568-571`)**:
given any deterministic `(C * Δ)`-approximation `CONGEST` protocol `A` (`1 ≤ C`, `1 ≤ Δ`,
`G.maxDegree ≤ Δ`) taking `T_A` rounds, running `localRatioAmplifyProtocol A T_A r` with
`r = ⌈C * log(1 + 1 / ε)⌉` computes a `(Δ * (1 + ε))`-approximation for MWIS in `r * (T_A + 2)`
synchronous `CONGEST` rounds. -/
theorem localRatioAmplify_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ)
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    {S_A M_A : Type*} (A : BroadcastProtocol (Fin N × ℝ) S_A M_A Bool) (T_A : ℕ)
    {w_A b_A r_A : ℕ} (hA_bw : ProtocolHasCongestBandwidth A w_A b_A r_A)
    (uid : V → Fin N)
    (hA_corr : ∀ w' : V → ℝ, (∀ v, 0 ≤ w' v) →
      IsApproxMWIS G w' (C * (Δ : ℝ))
        (Finset.univ.filter fun v => A.run G (fun u => (uid u, w' u)) T_A v = true))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let r := Nat.ceil (C * Real.log (1 + 1 / ε))
    let S := Finset.univ.filter fun v =>
      (localRatioAmplifyProtocol A T_A r).run G (fun u => (uid u, w u))
        (localRatioAmplifyRounds T_A r) v = true
    ProtocolHasCongestBandwidth (localRatioAmplifyProtocol A T_A r)
      (max w_A 4 + 2) (max 4 b_A) (max r_A 1) ∧
    IsApproxMWIS G w ((Δ : ℝ) * (1 + ε)) S := by
  classical
  intro r S
  refine ⟨protocolHasCongestBandwidth_localRatioAmplify T_A r hA_bw, ?_⟩
  let wt : ℕ → V → ℝ := fun t v => (lrForwardStep G A T_A uid w t v).1
  let hist : ℕ → V → List Bool := fun t v => (lrForwardStep G A T_A uid w t v).2
  let wpos : ℕ → V → ℝ := fun t v => max 0 (wt t v)
  let I : ℕ → Finset V := fun t =>
    Finset.univ.filter fun v =>
      (A.run G (fun u => (uid u, wpos t u)) T_A v && decide (0 < wt t v)) = true
  let d : ℕ → V → ℝ := fun t v =>
    (if v ∈ I t then wt t v else 0) + ∑ u ∈ G.neighborFinset v, if u ∈ I t then wt t u else 0
  have hwt0 : ∀ v, wt 0 v = w v := fun _ => rfl
  have hwt_succ : ∀ t v, wt (t + 1) v = wt t v - d t v := by
    intro t v
    change (lrForwardStep G A T_A uid w t v).1 -
      ((if (A.run G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w t z).1)) T_A v &&
            decide (0 < (lrForwardStep G A T_A uid w t v).1)) = true
        then (lrForwardStep G A T_A uid w t v).1 else 0) +
        ∑ u ∈ G.neighborFinset v,
          if (A.run G (fun z => (uid z, max 0 (lrForwardStep G A T_A uid w t z).1)) T_A u &&
              decide (0 < (lrForwardStep G A T_A uid w t u).1)) = true
          then (lrForwardStep G A T_A uid w t u).1 else 0) = _
    simp only [d, I, wt, wpos, Finset.mem_filter, Finset.mem_univ, true_and]
  have hI_spec : ∀ t, G.IsIndepSet (I t : Set V) ∧ (∀ v ∈ I t, 0 < wt t v) ∧
      optMWIS G (wpos t) ≤ (C * (Δ : ℝ)) * weightSum (wt t) (I t) := by
    intro t
    have hA := hA_corr (wpos t) (fun v => le_max_left 0 _)
    let J := Finset.univ.filter fun v => A.run G (fun u => (uid u, wpos t u)) T_A v = true
    have hsub : I t ⊆ J := fun v hv => by
      simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv ⊢
      exact hv.1
    have hind : G.IsIndepSet (I t : Set V) := fun u hu v hv => hA.1 (hsub hu) (hsub hv)
    have hpos : ∀ v ∈ I t, 0 < wt t v := fun v hv => by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hv
      exact hv.2
    have hwt_eq : weightSum (wt t) (I t) = weightSum (wpos t) J := by
      have h1 : weightSum (wpos t) J = ∑ v ∈ J, if 0 < wt t v then wt t v else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [wpos]
        by_cases hlt : 0 < wt t v
        · simp only [hlt, ↓reduceIte, max_eq_right hlt.le]
        · simp only [hlt, ↓reduceIte, max_eq_left (le_of_not_gt hlt)]
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
    exact ⟨hind, hpos, hwt_eq.symm ▸ hA.2⟩
  -- For `v ∈ I t`, `wt (t + 1) v = 0`.
  have hwt_zero_on_I : ∀ t v, v ∈ I t → wt (t + 1) v = 0 := by
    intro t v hv
    rw [hwt_succ t v]
    have hsum0 : (∑ u ∈ G.neighborFinset v, if u ∈ I t then wt t u else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have hnot : u ∉ I t := fun huI =>
          (hI_spec t).1 hv huI ((G.mem_neighborFinset v u).1 hu).ne
            ((G.mem_neighborFinset v u).1 hu)
        simp [hnot]
    dsimp only [d]
    simp only [hv, ↓reduceIte]
    rw [hsum0]
    ring
  -- Double-counting identity for `weightSum (d t) T`.
  have hd_sum_eq : ∀ t (T : Finset V),
      weightSum (d t) T =
        ∑ u ∈ I t, wt t u *
          ((if u ∈ T then (1 : ℝ) else 0) + ((G.neighborFinset u ∩ T).card : ℝ)) := by
    intro t T
    calc
      weightSum (d t) T
        = (∑ v ∈ T, if v ∈ I t then wt t v else 0) +
            ∑ v ∈ T, ∑ u ∈ G.neighborFinset v, if u ∈ I t then wt t u else 0 := by
              rw [weightSum_eq_sum]; unfold d; rw [Finset.sum_add_distrib]
      _ = (∑ u ∈ I t, if u ∈ T then wt t u else 0) +
            ∑ u ∈ I t, wt t u * ((G.neighborFinset u ∩ T).card : ℝ) := by
          congr 1
          · rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x; simp [and_comm]
          · trans ∑ v ∈ T, ∑ u ∈ I t, if G.Adj u v then wt t u else 0
            · refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext u
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨fun ⟨huv, huI⟩ => ⟨huI, huv.symm⟩, fun ⟨huI, huv⟩ => ⟨huv.symm, huI⟩⟩
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              have hcard_eq : (T.filter fun v => G.Adj u v) = G.neighborFinset u ∩ T := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
                exact ⟨fun ⟨hvT, huv⟩ => ⟨huv, hvT⟩, fun ⟨huv, hvT⟩ => ⟨hvT, huv⟩⟩
              rw [hcard_eq]
      _ = ∑ u ∈ I t, wt t u *
            ((if u ∈ T then (1 : ℝ) else 0) + ((G.neighborFinset u ∩ T).card : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
  -- For any independent set `I*`, `d_t(I*) ≤ Δ * w_t(I_t)`.
  have hd_indep_le : ∀ t (J : Finset V), G.IsIndepSet (J : Set V) →
      weightSum (d t) J ≤ (Δ : ℝ) * weightSum (wt t) (I t) := by
    intro t J hJ
    rw [hd_sum_eq t J, weightSum_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hwu : 0 < wt t u := (hI_spec t).2.1 u hu
    by_cases huJ : u ∈ J
    · have hinter : G.neighborFinset u ∩ J = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨huv, hvJ⟩ := Finset.mem_inter.1 hv
        have hadj := (G.mem_neighborFinset u v).1 huv
        exact hJ huJ hvJ hadj.ne hadj
      simp only [huJ, ↓reduceIte, hinter, Finset.card_empty, Nat.cast_zero, add_zero, mul_one]
      have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.2 hΔ1
      nlinarith
    · simp only [huJ, ↓reduceIte, zero_add]
      have hcard : (G.neighborFinset u ∩ J).card ≤ Δ :=
        (Finset.card_le_card Finset.inter_subset_left).trans
          (G.card_neighborFinset_eq_degree u ▸ (G.degree_le_maxDegree u).trans hΔ)
      have hcardR : ((G.neighborFinset u ∩ J).card : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.2 hcard
      nlinarith
  -- Backward stage characterization.
  have hhist_len : ∀ t v, (hist t v).length = t := by
    intro t
    induction t with
    | zero => intro v; rfl
    | succ t ih => intro v; simp [hist, lrForwardStep, ih v]
  let backSet : ℕ → Finset V := fun j =>
    Finset.univ.filter fun v =>
      (localRatioBackwardProtocol.state G (hist r) j v).1 = true
  have hback_rem : ∀ j ≤ r, ∀ v : V,
      (localRatioBackwardProtocol.state G (hist r) j v).2 = hist (r - j) v := by
    intro j
    induction j with
    | zero => intro _ v; simp [BroadcastProtocol.state, localRatioBackwardProtocol]
    | succ j ih =>
      intro hj v
      have hprev := ih (by omega) v
      have hsub : r - j = (r - (j + 1)) + 1 := by omega
      rw [hsub] at hprev
      rw [BroadcastProtocol.state_succ]
      change (match (localRatioBackwardProtocol.state G (hist r) j v).2 with
        | [] => (_, [])
        | _ :: tail => (_, tail)).2 = hist (r - (j + 1)) v
      rw [hprev]
      rfl
  have hback_inv : ∀ j ≤ r,
      G.IsIndepSet (backSet j : Set V) ∧
      (∑ m ∈ Finset.Ico (r - j) r, weightSum (wt m) (I m)) ≤
        weightSum (wt (r - j)) (backSet j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : backSet 0 = ∅ := by
        ext v; simp [backSet, BroadcastProtocol.state, localRatioBackwardProtocol]
      rw [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, h0, weightSum_empty]
      exact ⟨by simp [SimpleGraph.IsIndepSet], le_rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨ih_ind, ih_wt⟩ := ih (by omega)
      set t := r - (j + 1)
      have ht_eq : r - j = t + 1 := by omega
      have hmem_succ : ∀ v : V, v ∈ backSet (j + 1) ↔
          v ∈ backSet j ∨ (v ∈ I t ∧ G.neighborFinset v ∩ backSet j = ∅) := by
        intro v
        simp only [backSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [BroadcastProtocol.state_succ]
        have hrem := hback_rem j (by omega) v
        rw [ht_eq] at hrem
        have hhead : hist (t + 1) v =
            ((A.run G (fun z => (uid z, wpos t z)) T_A v && decide (0 < wt t v)) :: hist t v) := rfl
        have hrecv_fst :
            (localRatioBackwardProtocol.recv j
              (localRatioBackwardProtocol.state G (hist r) j v)
              ((G.neighborFinset v).val.map fun u =>
                localRatioBackwardProtocol.send j
                  (localRatioBackwardProtocol.state G (hist r) j u))).1 =
            ((localRatioBackwardProtocol.state G (hist r) j v).1 ||
              ((A.run G (fun z => (uid z, wpos t z)) T_A v && decide (0 < wt t v)) &&
                decide ((((G.neighborFinset v).val.map fun u =>
                  (localRatioBackwardProtocol.state G (hist r) j u).1).count true) = 0))) := by
          have hpair : localRatioBackwardProtocol.state G (hist r) j v =
              ((localRatioBackwardProtocol.state G (hist r) j v).1,
                (A.run G (fun z => (uid z, wpos t z)) T_A v && decide (0 < wt t v)) :: hist t v) :=
            Prod.ext rfl (hrem.trans hhead)
          rw [hpair]
          rfl
        rw [hrecv_fst]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Multiset.count_eq_zero,
          Multiset.mem_map, not_exists, not_and]
        have hcnt_iff :
            (∀ u ∈ (G.neighborFinset v).val,
              ¬ (localRatioBackwardProtocol.state G (hist r) j u).1 = true) ↔
            G.neighborFinset v ∩ backSet j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          constructor
          · intro h u hu
            obtain ⟨huv, hub⟩ := Finset.mem_inter.1 hu
            exact h u huv (Finset.mem_filter.1 hub).2
          · intro h u hu hst
            exact h u (Finset.mem_inter.2 ⟨hu, Finset.mem_filter.2 ⟨Finset.mem_univ u, hst⟩⟩)
        have hmem_I :
            (A.run G (fun z => (uid z, wpos t z)) T_A v = true ∧ 0 < wt t v) ↔ v ∈ I t := by
          simp [I]
        rw [hmem_I, hcnt_iff]
      have hind_succ : G.IsIndepSet (backSet (j + 1) : Set V) := by
        intro u hu v hv hne huv
        rcases (hmem_succ u).1 hu with hu0 | ⟨huI, huN⟩ <;>
          rcases (hmem_succ v).1 hv with hv0 | ⟨hvI, hvN⟩
        · exact ih_ind hu0 hv0 hne huv
        · have hmem : u ∈ G.neighborFinset v ∩ backSet j :=
            Finset.mem_inter.2 ⟨(G.mem_neighborFinset v u).2 huv.symm, hu0⟩
          rw [hvN] at hmem; exact Finset.notMem_empty u hmem
        · have hmem : v ∈ G.neighborFinset u ∩ backSet j :=
            Finset.mem_inter.2 ⟨(G.mem_neighborFinset u v).2 huv, hv0⟩
          rw [huN] at hmem; exact Finset.notMem_empty v hmem
        · exact (hI_spec t).1 huI hvI hne huv
      have hwt_t1_eq : weightSum (wt (t + 1)) (backSet (j + 1)) =
          weightSum (wt (t + 1)) (backSet j) := by
        have hsub : backSet j ⊆ backSet (j + 1) := fun v hv => (hmem_succ v).2 (Or.inl hv)
        rw [weightSum_eq_sum, weightSum_eq_sum, ← Finset.sum_subset hsub]
        intro v hv hvnot
        rcases (hmem_succ v).1 hv with hv0 | ⟨hvI, _⟩
        · exact absurd hv0 hvnot
        · exact hwt_zero_on_I t v hvI
      have hd_ge : weightSum (wt t) (I t) ≤ weightSum (d t) (backSet (j + 1)) := by
        rw [hd_sum_eq t (backSet (j + 1)), weightSum_eq_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have hwu : 0 < wt t u := (hI_spec t).2.1 u hu
        have hge1 : (1 : ℝ) ≤ (if u ∈ backSet (j + 1) then (1 : ℝ) else 0) +
            ((G.neighborFinset u ∩ backSet (j + 1)).card : ℝ) := by
          by_cases huS : u ∈ backSet (j + 1)
          · simp only [huS, ↓reduceIte]
            linarith [Nat.cast_nonneg (α := ℝ) ((G.neighborFinset u ∩ backSet (j + 1)).card)]
          · have hne_emp : (G.neighborFinset u ∩ backSet j).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              exact huS ((hmem_succ u).2 (Or.inr ⟨hu, hemp⟩))
            obtain ⟨v, hv⟩ := hne_emp
            obtain ⟨huv, hvj⟩ := Finset.mem_inter.1 hv
            have hv1 : v ∈ G.neighborFinset u ∩ backSet (j + 1) :=
              Finset.mem_inter.2 ⟨huv, (hmem_succ v).2 (Or.inl hvj)⟩
            have hcard1 : (1 : ℝ) ≤ ((G.neighborFinset u ∩ backSet (j + 1)).card : ℝ) :=
              Nat.one_le_cast.2 (Finset.card_pos.2 ⟨v, hv1⟩)
            simp only [huS, ↓reduceIte, zero_add]
            exact hcard1
        nlinarith
      have hdecomp : weightSum (wt t) (backSet (j + 1)) =
          weightSum (d t) (backSet (j + 1)) + weightSum (wt (t + 1)) (backSet (j + 1)) := by
        simp only [weightSum_eq_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        linarith [hwt_succ t v]
      have hico : ∑ m ∈ Finset.Ico t r, weightSum (wt m) (I m) =
          weightSum (wt t) (I t) + ∑ m ∈ Finset.Ico (t + 1) r, weightSum (wt m) (I m) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t < r)]
      refine ⟨hind_succ, ?_⟩
      rw [hico, hdecomp, hwt_t1_eq]
      rw [ht_eq] at ih_wt
      linarith
  -- Identify `S` with `backSet r`.
  have hS_eq : S = backSet r := by
    ext v
    simp only [S, backSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [localRatioAmplifyProtocol, localRatioAmplifyRounds, BroadcastProtocol.seq_run]
    have hpre : (localRatioForwardProtocol A T_A).run G (fun u => (uid u, w u)) (r * (T_A + 1)) =
        hist r := by
      funext u
      change ((localRatioForwardProtocol A T_A).state G (fun z => (uid z, w z))
        (r * (T_A + 1)) u).1.2.2 = _
      rw [(lrForward_state_eq G A T_A uid w r).1 u]
    rw [hpre]
    rfl
  obtain ⟨hS_ind, hS_wt_raw⟩ := hback_inv r le_rfl
  rw [← hS_eq] at hS_ind hS_wt_raw
  rw [Nat.sub_self] at hS_wt_raw
  have hwt0_fn : wt 0 = w := funext hwt0
  have hS_wt : (∑ m ∈ Finset.range r, weightSum (wt m) (I m)) ≤ weightSum w S := by
    simpa [Nat.Ico_zero_eq_range, hwt0_fn] using hS_wt_raw
  -- Geometric decay of residual gap for every independent set `I*`.
  refine ⟨hS_ind, optMWIS_le_iff.2 fun J hJ => ?_⟩
  let B : ℕ → ℝ := fun t => ∑ m ∈ Finset.range t, weightSum (wt m) (I m)
  let R : ℕ → ℝ := fun t => weightSum w J - (Δ : ℝ) * B t
  have htele : ∀ t v, w v = wt t v + ∑ m ∈ Finset.range t, d m v := by
    intro t v
    induction t with
    | zero => simp [hwt0]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      linarith [ih, hwt_succ t v]
  have hR_step : ∀ t, R (t + 1) ≤ (1 - 1 / C) * R t := by
    intro t
    have hJ_le : R t ≤ optMWIS G (wpos t) := by
      have hsum_w : weightSum w J = weightSum (wt t) J +
          ∑ m ∈ Finset.range t, weightSum (d m) J := by
        simp only [weightSum_eq_sum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => htele t v
      have hwt_le_pos : weightSum (wt t) J ≤ weightSum (wpos t) J :=
        Finset.sum_le_sum fun v _ => le_max_right 0 (wt t v)
      have hd_le_B : (∑ m ∈ Finset.range t, weightSum (d m) J) ≤ (Δ : ℝ) * B t := by
        dsimp only [B]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m _ => hd_indep_le m J hJ
      have hpos_opt : weightSum (wpos t) J ≤ optMWIS G (wpos t) := weightSum_le_optMWIS hJ
      dsimp only [R]
      linarith
    have hopt_le : optMWIS G (wpos t) ≤ (C * (Δ : ℝ)) * weightSum (wt t) (I t) := (hI_spec t).2.2
    have hCpos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
    have hstep_div : (1 / C) * R t ≤ (Δ : ℝ) * weightSum (wt t) (I t) := by
      have h1 : R t ≤ C * ((Δ : ℝ) * weightSum (wt t) (I t)) := by
        linarith [hJ_le.trans hopt_le]
      rw [one_div, inv_mul_le_iff₀ hCpos]
      exact h1
    have hR_succ : R (t + 1) = R t - (Δ : ℝ) * weightSum (wt t) (I t) := by
      dsimp only [R, B]
      rw [Finset.sum_range_succ]
      ring
    linarith
  have hR_decay : ∀ t, R t ≤ (1 - 1 / C) ^ t * R 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1C_nn : (0 : ℝ) ≤ 1 - 1 / C := by
        have hCpos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
        have : 1 / C ≤ 1 := (div_le_one hCpos).2 hC
        linarith
      calc
        R (t + 1) ≤ (1 - 1 / C) * R t := hR_step t
        _ ≤ (1 - 1 / C) * ((1 - 1 / C) ^ t * R 0) := mul_le_mul_of_nonneg_left ih h1C_nn
        _ = (1 - 1 / C) ^ (t + 1) * R 0 := by rw [pow_succ']; ring
  have hpow_le : (1 - 1 / C) ^ r ≤ ε / (1 + ε) := by
    have hCpos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
    have h1C_nn : (0 : ℝ) ≤ 1 - 1 / C := by
      have : 1 / C ≤ 1 := (div_le_one hCpos).2 hC
      linarith
    have hexp1 : 1 - 1 / C ≤ Real.exp (-(1 / C)) := by
      have := Real.add_one_le_exp (-(1 / C))
      linarith
    have hexp2 : (1 - 1 / C) ^ r ≤ Real.exp (-(r : ℝ) / C) := by
      calc
        (1 - 1 / C) ^ r ≤ (Real.exp (-(1 / C))) ^ r := pow_le_pow_left₀ h1C_nn hexp1 r
        _ = Real.exp ((r : ℝ) * -(1 / C)) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-(r : ℝ) / C) := by congr 1; ring
    have hr_ge : C * Real.log (1 + 1 / ε) ≤ (r : ℝ) := Nat.le_ceil _
    have hdiv_le : -(r : ℝ) / C ≤ -Real.log (1 + 1 / ε) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hCpos]
      linarith
    have hexp3 : Real.exp (-(r : ℝ) / C) ≤ (1 + 1 / ε)⁻¹ := by
      calc
        Real.exp (-(r : ℝ) / C) ≤ Real.exp (-Real.log (1 + 1 / ε)) := Real.exp_le_exp.2 hdiv_le
        _ = (Real.exp (Real.log (1 + 1 / ε)))⁻¹ := Real.exp_neg _
        _ = (1 + 1 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
    have hrat : (1 + 1 / ε)⁻¹ = ε / (1 + ε) := by
      field_simp [hε.ne', (show (1 + ε : ℝ) ≠ 0 by linarith)]
      ring
    exact hexp2.trans (hexp3.trans_eq hrat)
  have hR0 : R 0 = weightSum w J := by simp [R, B]
  have hwJ_nn : 0 ≤ weightSum w J := weightSum_nonneg hw J
  have hRr : weightSum w J - (Δ : ℝ) * B r ≤ (ε / (1 + ε)) * weightSum w J := by
    calc
      weightSum w J - (Δ : ℝ) * B r = R r := rfl
      _ ≤ (1 - 1 / C) ^ r * weightSum w J := hR0 ▸ hR_decay r
      _ ≤ (ε / (1 + ε)) * weightSum w J := mul_le_mul_of_nonneg_right hpow_le hwJ_nn
  have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  have hB_le : (Δ : ℝ) * B r ≤ (Δ : ℝ) * weightSum w S :=
    mul_le_mul_of_nonneg_left hS_wt hΔ_nn
  have hfrac : (1 : ℝ) - ε / (1 + ε) = 1 / (1 + ε) := by
    field_simp [(show (1 + ε : ℝ) ≠ 0 by linarith)]
    ring
  have h1 : (1 / (1 + ε)) * weightSum w J ≤ (Δ : ℝ) * weightSum w S := by
    linarith [show (1 - ε / (1 + ε)) * weightSum w J = (1 / (1 + ε)) * weightSum w J by rw [hfrac]]
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 h1ε_pos.le
  have hcancel : (1 + ε) * ((1 / (1 + ε)) * weightSum w J) = weightSum w J := by
    field_simp [h1ε_pos.ne']
  linarith

/-- **Theorem 4.8 / Theorem 1.6 (`theorem:delta-epsilon`, `main.tex:205-207, 568-571`)**:
for any parameters `τ > 0` and `ε > 0`, and any graph `G` with `1 ≤ α`, `arboricity G ≤ α`,
`G.maxDegree ≤ Δ`, and `α ≤ Δ` (e.g. `Δ = G.maxDegree` when `G` has an edge, or any upper bound
`Δ ≥ α`), amplifying Theorem 4.7 via `localRatioAmplifyProtocol` yields a
`Δ * (1 + ε)`-approximation for MWIS in `O_τ((α ^ τ * log n + log* N) * log(1 + 1 / ε))`
synchronous `CONGEST` rounds. -/
theorem theorem_delta_epsilon {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α Δ N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) (hΔ : G.maxDegree ≤ Δ) (hαΔ : α ≤ Δ)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let n := Fintype.card V
    let k := Nat.ceil (1 / τ)
    let C : ℝ := (8 : ℝ) ^ k
    let T_A := templateRounds n N α k
    let r := Nat.ceil (C * Real.log (1 + 1 / ε))
    let P := localRatioAmplifyProtocol (templateProtocol n N α k) T_A r
    let S := Finset.univ.filter fun v =>
      P.run G (fun u => (uid u, w u)) (localRatioAmplifyRounds T_A r) v = true
    (α : ℝ) ^ (1 / (k : ℝ)) ≤ (α : ℝ) ^ τ ∧
    IsApproxMWIS G w ((Δ : ℝ) * (1 + ε)) S := by
  intro n k C T_A r P S
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
  have h1τ : 1 / (k : ℝ) ≤ τ := by
    have hk_ge : 1 / τ ≤ (k : ℝ) := Nat.le_ceil (1 / τ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_le_iff₀ hk_pos]
    linarith [(div_le_iff₀ hτ).1 hk_ge]
  have hrpow_le : (α : ℝ) ^ (1 / (k : ℝ)) ≤ (α : ℝ) ^ τ :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hα) h1τ
  have hC1 : (1 : ℝ) ≤ C := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
  have hΔ1 : 1 ≤ Δ := le_trans hα hαΔ
  have hamp := localRatioAmplify_spec G hΔ1 hΔ hC1 hε (templateProtocol n N α k) T_A
    (protocolHasCongestBandwidth_template n N α k) uid
    (fun w' hw' => by
      have htmpl := lemma_template G hα harb hk1 uid huid w' hw'
      let X' := Finset.univ.filter fun v =>
        (templateProtocol n N α k).run G (fun u => (uid u, w' u)) T_A v = true
      refine ⟨htmpl.2.2.1.1, ?_⟩
      have hαΔR : (α : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.2 hαΔ
      have hwt_nn : 0 ≤ weightSum w' X' := weightSum_nonneg hw' X'
      have hC_nn : (0 : ℝ) ≤ C := by positivity
      calc
        optMWIS G w' ≤ C * (α : ℝ) * weightSum w' X' := htmpl.2.2.1.2
        _ ≤ C * (Δ : ℝ) * weightSum w' X' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαΔR hC_nn) hwt_nn)
    w hw
  exact ⟨hrpow_le, hamp.2⟩

end LocalRatioAmplify

/-! ### 3. Theorem 4.9 / 1.7 (`theorem:one-plus-tau`) & `α = 1` Impossibility Witness -/

section OnePlusTau

/-- **Theorem 4.9 / Theorem 1.7 (`theorem:one-plus-tau`, exact `α ^ (1 + τ)` regime,
`main.tex:208-210, 574-579`)**: for any constant `τ > 0` and any graph `G` with `arboricity G ≤ α`
and `2 ^ (3 / τ) ≤ α`, running Algorithm 4 with `k = ⌊(τ / 3) * log₂ α⌋` computes an exact
`α ^ (1 + τ)`-approximation for MWIS in `O_τ(log α * log n + log* N)` synchronous `CONGEST`
rounds (with `k ≤ (τ / 3) * log₂ α` and `α ^ (1 / k) ≤ 2 ^ (6 / τ)`). -/
theorem theorem_one_plus_tau_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N : ℕ} (harb : arboricity G ≤ α) {τ : ℝ} (hτ : 0 < τ)
    (hα_large : (2 : ℝ) ^ (3 / τ) ≤ (α : ℝ))
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let n := Fintype.card V
    let k := Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ))
    let X := Finset.univ.filter fun v =>
      (templateProtocol n N α k).run G (fun u => (uid u, w u))
        (templateRounds n N α k) v = true
    1 ≤ k ∧
    (k : ℝ) ≤ (τ / 3) * Real.logb 2 (α : ℝ) ∧
    (α : ℝ) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ (6 / τ) ∧
    IsApproxMWIS G w ((α : ℝ) ^ (1 + τ)) X := by
  intro n k X
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (3 / τ) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hαR_gt1 : (1 : ℝ) < (α : ℝ) := lt_of_lt_of_le h2pow_gt1 hα_large
  have hα1 : 1 ≤ α := by
    by_contra h0
    have : α = 0 := by omega
    subst this; norm_num at hαR_gt1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_ge : 3 / τ ≤ Real.logb 2 (α : ℝ) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (3 / τ)) ≤ Real.logb 2 (α : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hα_large
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    exact h1
  have hprod_ge1 : (1 : ℝ) ≤ (τ / 3) * Real.logb 2 (α : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlogb_ge (by positivity : (0 : ℝ) ≤ τ / 3)
    have hcancel : (τ / 3) * (3 / τ) = 1 := by field_simp [hτ.ne']
    linarith
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hprod_ge1)
  have hk_le : (k : ℝ) ≤ (τ / 3) * Real.logb 2 (α : ℝ) := Nat.floor_le (by linarith)
  have hrpow_bound : (α : ℝ) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ (6 / τ) := by
    have hlt_succ : (τ / 3) * Real.logb 2 (α : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkR1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk1
    have h2k : (τ / 3) * Real.logb 2 (α : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have hlogb_div : Real.logb 2 (α : ℝ) / (k : ℝ) ≤ 6 / τ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hkR1
      rw [div_le_div_iff₀ hk_pos hτ]
      linarith
    have hα_eq : (α : ℝ) = (2 : ℝ) ^ Real.logb 2 (α : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    conv_lhs => rw [hα_eq]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogb_div
  have happrox_le : (8 : ℝ) ^ k * (α : ℝ) ≤ (α : ℝ) ^ (1 + τ) := by
    have h8eq : (8 : ℝ) ^ k = (2 : ℝ) ^ (3 * (k : ℝ)) := by
      calc
        (8 : ℝ) ^ k = ((2 : ℝ) ^ (3 : ℕ)) ^ k := by norm_num
        _ = (2 : ℝ) ^ (3 * k) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ ((3 * k : ℕ) : ℝ) := (Real.rpow_natCast 2 (3 * k)).symm
        _ = (2 : ℝ) ^ (3 * (k : ℝ)) := by push_cast; rfl
    have h3k_le : 3 * (k : ℝ) ≤ τ * Real.logb 2 (α : ℝ) := by linarith
    have h2pow_le : (2 : ℝ) ^ (3 * (k : ℝ)) ≤ (α : ℝ) ^ τ := by
      have h1 : (2 : ℝ) ^ (3 * (k : ℝ)) ≤ (2 : ℝ) ^ (τ * Real.logb 2 (α : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3k_le
      have h2 : (2 : ℝ) ^ (τ * Real.logb 2 (α : ℝ)) = (α : ℝ) ^ τ := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      exact h1.trans_eq h2
    have hsplit : (α : ℝ) ^ (1 + τ) = (α : ℝ) ^ τ * (α : ℝ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
    rw [h8eq, hsplit]
    exact mul_le_mul_of_nonneg_right h2pow_le (by linarith)
  have htmpl := lemma_template G hα1 harb hk1 uid huid w hw
  refine ⟨hk1, hk_le, hrpow_bound, htmpl.2.2.1.1, ?_⟩
  have hwt_nn : 0 ≤ weightSum w X := weightSum_nonneg hw X
  exact htmpl.2.2.1.2.trans (mul_le_mul_of_nonneg_right happrox_le hwt_nn)

/-- **Theorem 4.9 (all `α ≥ 1` companion)**: for every `α ≥ 1` and `τ > 0`, clamping
`k = max 1 ⌊(τ / 3) * log₂ α⌋` yields an `(8 * α ^ (1 + τ))`-approximation for MWIS in
`O_τ((log α + 1) * log n + log* N)` synchronous `CONGEST` rounds. -/
theorem theorem_one_plus_tau_all {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α) {τ : ℝ} (hτ : 0 < τ)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let n := Fintype.card V
    let k := max 1 (Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)))
    let X := Finset.univ.filter fun v =>
      (templateProtocol n N α k).run G (fun u => (uid u, w u))
        (templateRounds n N α k) v = true
    (α : ℝ) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ (6 / τ) ∧
    IsApproxMWIS G w (8 * (α : ℝ) ^ (1 + τ)) X := by
  intro n k X
  by_cases hbig : (2 : ℝ) ^ (3 / τ) ≤ (α : ℝ)
  · have h := theorem_one_plus_tau_exact G harb hτ hbig uid huid w hw
    have hk_eq : k = Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)) := max_eq_right h.1
    let Xex := Finset.univ.filter fun v =>
      (templateProtocol n N α (Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)))).run G
        (fun u => (uid u, w u))
        (templateRounds n N α (Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)))) v = true
    have hX_eq : X = Xex := by
      dsimp only [X, Xex]; rw [hk_eq]
    rw [hk_eq, hX_eq]
    refine ⟨h.2.2.1, h.2.2.2.1, ?_⟩
    have hwt_nn : 0 ≤ weightSum w Xex := weightSum_nonneg hw Xex
    have hr_nn : (0 : ℝ) ≤ (α : ℝ) ^ (1 + τ) := by positivity
    nlinarith [h.2.2.2.2]
  · have hlt : (α : ℝ) < (2 : ℝ) ^ (3 / τ) := lt_of_not_ge hbig
    have hlogb_lt : Real.logb 2 (α : ℝ) < 3 / τ := by
      have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.2 (by omega)
      have h1 : Real.logb 2 (α : ℝ) < Real.logb 2 ((2 : ℝ) ^ (3 / τ)) :=
        Real.logb_lt_logb (by norm_num) hα_pos hlt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have hprod_lt : (τ / 3) * Real.logb 2 (α : ℝ) < 1 := by
      have h1 := mul_lt_mul_of_pos_left hlogb_lt (by positivity : (0 : ℝ) < τ / 3)
      have hcancel : (τ / 3) * (3 / τ) = 1 := by field_simp [hτ.ne']
      linarith
    have hfl0 : Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)) = 0 :=
      Nat.floor_eq_zero.2 hprod_lt
    have hk_eq : k = 1 := by dsimp only [k]; rw [hfl0]; rfl
    have htmpl := lemma_template G hα harb (k := 1) le_rfl uid huid w hw
    have hX_eq : X = Finset.univ.filter fun v =>
        (templateProtocol n N α 1).run G (fun u => (uid u, w u))
          (templateRounds n N α 1) v = true := by
      dsimp only [X]; rw [hk_eq]
    rw [hk_eq, hX_eq]
    have hpow_le : (α : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (6 / τ) := by
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      have h2le : (2 : ℝ) ^ (3 / τ) ≤ (2 : ℝ) ^ (6 / τ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (3 : ℝ) / τ ≤ 6 / τ := div_le_div_of_nonneg_right (by norm_num) hτ.le
          exact this)
      exact hlt.le.trans h2le
    refine ⟨hpow_le, htmpl.2.2.1.1, ?_⟩
    have hα_le : (α : ℝ) ≤ (α : ℝ) ^ (1 + τ) := by
      conv_lhs => rw [← Real.rpow_one (α : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hα) (by linarith)
    let X1 := Finset.univ.filter fun v =>
      (templateProtocol n N α 1).run G (fun u => (uid u, w u)) (templateRounds n N α 1) v = true
    have hwt_nn : 0 ≤ weightSum w X1 := weightSum_nonneg hw X1
    have h1 : optMWIS G w ≤ (8 : ℝ) ^ 1 * (α : ℝ) * weightSum w X1 := htmpl.2.2.1.2
    rw [pow_one] at h1
    change optMWIS G w ≤ 8 * (α : ℝ) ^ (1 + τ) * weightSum w X1
    nlinarith

/-- Path graph `P_m` on `Fin m` with edges between `i` and `i + 1`. -/
@[expose] def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem pathGraph_adj {m : ℕ} {u v : Fin m} :
    (pathGraph m).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 :=
  Iff.rfl

instance instDecidableRelPathGraph (m : ℕ) : DecidableRel (pathGraph m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem arboricity_pathGraph_le_one (m : ℕ) : arboricity (pathGraph m) ≤ 1 := by
  refine arboricity_le_of_acyclic_outdeg (c := fun v : Fin m => v.1)
    (fun u v huv hEq => by dsimp only at hEq; rcases huv with h | h <;> omega) fun v => ?_
  refine Finset.card_le_one.2 fun u₁ hu₁ u₂ hu₂ => ?_
  obtain ⟨hadj₁, hlt₁⟩ := mem_largerNeighbors.1 hu₁
  obtain ⟨hadj₂, hlt₂⟩ := mem_largerNeighbors.1 hu₂
  apply Fin.ext
  rcases hadj₁ with h1 | h1 <;> rcases hadj₂ with h2 | h2 <;> omega

/-- **Impossibility of exact (`1`-approximation) MWIS on trees (`α = 1`) in `T` local rounds**:
for every `T : ℕ`, there is NO deterministic `T`-round `BroadcastProtocol` that computes a
`1`-approximation (`α ^ (1 + τ) = 1` at `α = 1`) for MWIS on the `(2T + 5)`-vertex path graph
(arboricity `≤ 1`) with injective UIDs and nonnegative `{0, 1}` weights. This witnesses why the
exact `α ^ (1 + τ)` guarantee of Theorem 4.9 requires `α ≥ 2 ^ (3 / τ)` (i.e. `k ≥ 1`). -/
theorem not_exists_exact_mwis_tree_local (T : ℕ) {S M : Type*}
    (P : BroadcastProtocol (Fin (2 * T + 5) × ℝ) S M Bool) :
    ¬ (∀ (w : Fin (2 * T + 5) → ℝ), (∀ v, 0 ≤ w v) →
      IsApproxMWIS (pathGraph (2 * T + 5)) w 1
        (Finset.univ.filter fun v =>
          P.run (pathGraph (2 * T + 5)) (fun u => (u, w u)) T v = true)) := by
  intro hall
  let G := pathGraph (2 * T + 5)
  let w₁ : Fin (2 * T + 5) → ℝ := fun _ => 1
  let w₂ : Fin (2 * T + 5) → ℝ := fun v => if v.1 = 0 ∨ v.1 = 2 * T + 4 then 0 else 1
  have hw₁ : ∀ v, 0 ≤ w₁ v := fun _ => by norm_num
  have hw₂ : ∀ v, 0 ≤ w₂ v := fun v => by dsimp only [w₂]; split_ifs <;> norm_num
  -- Local indistinguishability on `G`: within distance `T` of midpoint `mid = T + 2`, `w₁ = w₂`.
  have hlocal : ∀ r ≤ T, ∀ v : Fin (2 * T + 5),
      (T + 2 - (T - r) ≤ v.1 ∧ v.1 ≤ T + 2 + (T - r)) →
      P.state G (fun u => (u, w₁ u)) r v = P.state G (fun u => (u, w₂ u)) r v := by
    intro r
    induction r with
    | zero =>
      intro _ v ⟨hlo, hhi⟩
      have hneq0 : v.1 ≠ 0 := by omega
      have hneqLast : v.1 ≠ 2 * T + 4 := by omega
      have hw_eq : w₁ v = w₂ v := by
        dsimp only [w₁, w₂]
        simp only [hneq0, hneqLast, or_self, ↓reduceIte]
      simp [BroadcastProtocol.state, hw_eq]
    | succ r ih =>
      intro hr v ⟨hlo, hhi⟩
      rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
      have hv_eq := ih (by omega) v ⟨by omega, by omega⟩
      rw [hv_eq]
      congr 1
      refine Multiset.map_congr rfl fun u hu => ?_
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).1 hu
      have hu_rng : T + 2 - (T - r) ≤ u.1 ∧ u.1 ≤ T + 2 + (T - r) := by
        rcases hadj with h | h <;> omega
      rw [ih (by omega) u hu_rng]
  let mid : Fin (2 * T + 5) := ⟨T + 2, by omega⟩
  have hmid_eq :
      P.run G (fun u => (u, w₁ u)) T mid = P.run G (fun u => (u, w₂ u)) T mid :=
    congrArg P.output (hlocal T le_rfl mid ⟨by simp [mid], by simp [mid]⟩)
  -- Helper: on an odd block `{a, a+1, ..., a + 2L}` of weight 1, any independent set `S` has
  -- `w(S ∩ block) ≤ L + 1`, with equality forcing `a + 2j ∈ S` and `a + 2j + 1 ∉ S`.
  have hodd_block : ∀ (a L : ℕ) (hbound : a + 2 * L < 2 * T + 5) (S : Finset (Fin (2 * T + 5))),
      G.IsIndepSet (S : Set (Fin (2 * T + 5))) →
      ((Finset.univ.filter fun v : Fin (2 * T + 5) =>
          a ≤ v.1 ∧ v.1 ≤ a + 2 * L ∧ v ∈ S).card ≤ L + 1) ∧
      ((Finset.univ.filter fun v : Fin (2 * T + 5) =>
          a ≤ v.1 ∧ v.1 ≤ a + 2 * L ∧ v ∈ S).card = L + 1 →
        ∀ v : Fin (2 * T + 5), a ≤ v.1 → v.1 ≤ a + 2 * L → (v ∈ S ↔ (v.1 - a) % 2 = 0)) := by
    intro a L
    induction L with
    | zero =>
      intro hbound S _
      have hsub : (Finset.univ.filter fun v : Fin (2 * T + 5) =>
          a ≤ v.1 ∧ v.1 ≤ a + 2 * 0 ∧ v ∈ S) ⊆ {⟨a, by omega⟩} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
        exact Fin.ext (by dsimp only; omega)
      have hcard : (Finset.univ.filter fun v : Fin (2 * T + 5) =>
          a ≤ v.1 ∧ v.1 ≤ a + 2 * 0 ∧ v ∈ S).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      refine ⟨hcard, fun heq v hva hvhi => ?_⟩
      have hv_eq : v = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hmem_a : ⟨a, by omega⟩ ∈ S := by
        have hpos : (Finset.univ.filter fun u : Fin (2 * T + 5) =>
            a ≤ u.1 ∧ u.1 ≤ a + 2 * 0 ∧ u ∈ S).Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨u, hu⟩ := hpos
        have hu' := Finset.mem_filter.1 hu
        have hu_eq : u = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hu_eq ▸ hu'.2.2.2
      rw [hv_eq]
      simp [hmem_a]
    | succ L ih =>
      intro hbound S hS
      let F_all := Finset.univ.filter fun v : Fin (2 * T + 5) =>
        a ≤ v.1 ∧ v.1 ≤ a + 2 * (L + 1) ∧ v ∈ S
      let F_prev := Finset.univ.filter fun v : Fin (2 * T + 5) =>
        a ≤ v.1 ∧ v.1 ≤ a + 2 * L ∧ v ∈ S
      let v1 : Fin (2 * T + 5) := ⟨a + 2 * L + 1, by omega⟩
      let v2 : Fin (2 * T + 5) := ⟨a + 2 * L + 2, by omega⟩
      let F_tail := Finset.univ.filter fun v : Fin (2 * T + 5) => (v = v1 ∨ v = v2) ∧ v ∈ S
      have hdisj : Disjoint F_prev F_tail := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.1 hv1).2
        have h2 := (Finset.mem_filter.1 hv2).2.1
        rcases h2 with rfl | rfl <;> simp [v1, v2] at h1
      have hunion : F_all = F_prev ∪ F_tail := by
        ext v
        simp only [F_all, F_prev, F_tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, v1, v2]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hle : v.1 ≤ a + 2 * L
          · exact Or.inl ⟨h1, hle, h3⟩
          · exact Or.inr ⟨by omega, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1 | h1, h3⟩) <;> refine ⟨by omega, by omega, h3⟩
      have htail_le1 : F_tail.card ≤ 1 := by
        refine Finset.card_le_one.2 fun x hx y hy => ?_
        have hx' := (Finset.mem_filter.1 hx).2
        have hy' := (Finset.mem_filter.1 hy).2
        have hadj12 : G.Adj v1 v2 := Or.inl rfl
        rcases hx'.1 with rfl | rfl <;> rcases hy'.1 with rfl | rfl
        · rfl
        · exact absurd hadj12
            (hS hx'.2 hy'.2 (by intro h; have := congrArg Fin.val h; simp [v1, v2] at this))
        · exact absurd hadj12.symm
            (hS hx'.2 hy'.2 (by intro h; have := congrArg Fin.val h; simp [v1, v2] at this))
        · rfl
      obtain ⟨hprev_le, hprev_eq⟩ := ih (by omega) S hS
      change F_prev.card ≤ L + 1 at hprev_le
      have hcard_union : F_all.card = F_prev.card + F_tail.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      refine ⟨show F_all.card ≤ L + 1 + 1 by omega, fun heq v hva hvhi => ?_⟩
      change F_all.card = L + 1 + 1 at heq
      have hprev_full : F_prev.card = L + 1 := by omega
      have htail_full : F_tail.card = 1 := by omega
      have hprev_iff := hprev_eq hprev_full
      let v0 : Fin (2 * T + 5) := ⟨a + 2 * L, by omega⟩
      have hv0_in : v0 ∈ S := (hprev_iff v0 (by simp [v0]) (by simp [v0])).2 (by simp [v0])
      have hv1_not : v1 ∉ S := fun hv1S => by
        have hadj : G.Adj v0 v1 := Or.inl rfl
        exact hS hv0_in hv1S (by intro h; have := congrArg Fin.val h; simp [v0, v1] at this) hadj
      have hv2_in : v2 ∈ S := by
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < F_tail.card)
        have hu' := (Finset.mem_filter.1 hu).2
        rcases hu'.1 with rfl | rfl
        · exact absurd hu'.2 hv1_not
        · exact hu'.2
      by_cases hle : v.1 ≤ a + 2 * L
      · exact hprev_iff v hva hle
      · by_cases h1 : v.1 = a + 2 * L + 1
        · have hv_eq : v = v1 := Fin.ext h1
          rw [hv_eq]
          have hmod : (v1.1 - a) % 2 = 1 := by simp [v1]; omega
          simp [hv1_not, hmod]
        · have hv_eq : v = v2 := Fin.ext (by dsimp only [v2]; omega)
          rw [hv_eq]
          have hmod : (v2.1 - a) % 2 = 0 := by simp [v2]; omega
          simp [hv2_in, hmod]
  -- Apply `hall` to `w₁` (block `[0, 2T + 4]` has `OPT ≥ T + 3`).
  let S₁ := Finset.univ.filter fun v => P.run G (fun u => (u, w₁ u)) T v = true
  obtain ⟨hS₁_ind, hS₁_opt⟩ := hall w₁ hw₁
  let evens : Finset (Fin (2 * T + 5)) := Finset.univ.filter fun v : Fin (2 * T + 5) => v.1 % 2 = 0
  have hevens_ind : G.IsIndepSet (evens : Set (Fin (2 * T + 5))) := by
    intro u hu v hv _ huv
    have hu' : u.1 % 2 = 0 := (Finset.mem_filter.1 hu).2
    have hv' : v.1 % 2 = 0 := (Finset.mem_filter.1 hv).2
    rcases huv with h | h <;> omega
  have hevens_card : evens.card = T + 3 := by
    let embEven : Fin (T + 3) ↪ Fin (2 * T + 5) :=
      ⟨fun i => ⟨2 * i.1, by omega⟩, fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hbij : evens = (Finset.univ : Finset (Fin (T + 3))).map embEven := by
      ext v
      simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hmod
        refine ⟨⟨v.1 / 2, by omega⟩, ?_⟩
        exact Fin.ext (by change 2 * (v.1 / 2) = v.1; omega)
      · rintro ⟨i, hi⟩
        have hval : 2 * i.1 = v.1 := congrArg Fin.val hi
        omega
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hS₁_card : S₁.card = T + 3 := by
    have h1 : (T + 3 : ℝ) ≤ weightSum w₁ S₁ := by
      have hopt := weightSum_le_optMWIS (G := G) (w := w₁) hevens_ind
      have hev_wt : weightSum w₁ evens = (T + 3 : ℝ) := by
        simp [weightSum_const, w₁, hevens_card]
      linarith
    have hS₁_wt : weightSum w₁ S₁ = (S₁.card : ℝ) := by simp [weightSum_const, w₁]
    have hge : T + 3 ≤ S₁.card := by exact_mod_cast (hS₁_wt ▸ h1)
    have hblk := (hodd_block 0 (T + 2) (by omega) S₁ hS₁_ind).1
    have hfilt : (Finset.univ.filter fun v : Fin (2 * T + 5) =>
        0 ≤ v.1 ∧ v.1 ≤ 0 + 2 * (T + 2) ∧ v ∈ S₁) = S₁ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2.2,
        fun h => ⟨Nat.zero_le _, by have := v.2; omega, h⟩⟩
    rw [hfilt] at hblk
    omega
  have hmid₁ : mid ∈ S₁ ↔ (T + 2) % 2 = 0 := by
    have hblk := (hodd_block 0 (T + 2) (by omega) S₁ hS₁_ind).2
    have hfilt : (Finset.univ.filter fun v : Fin (2 * T + 5) =>
        0 ≤ v.1 ∧ v.1 ≤ 0 + 2 * (T + 2) ∧ v ∈ S₁) = S₁ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2.2,
        fun h => ⟨Nat.zero_le _, by have := v.2; omega, h⟩⟩
    rw [hfilt] at hblk
    simpa [mid] using hblk hS₁_card mid (Nat.zero_le _) (by simp [mid])
  -- Apply `hall` to `w₂` (block `[1, 2T + 3]` has `OPT ≥ T + 2`).
  let S₂ := Finset.univ.filter fun v => P.run G (fun u => (u, w₂ u)) T v = true
  obtain ⟨hS₂_ind, hS₂_opt⟩ := hall w₂ hw₂
  let odds : Finset (Fin (2 * T + 5)) := Finset.univ.filter fun v : Fin (2 * T + 5) => v.1 % 2 = 1
  have hodds_ind : G.IsIndepSet (odds : Set (Fin (2 * T + 5))) := by
    intro u hu v hv _ huv
    have hu' : u.1 % 2 = 1 := (Finset.mem_filter.1 hu).2
    have hv' : v.1 % 2 = 1 := (Finset.mem_filter.1 hv).2
    rcases huv with h | h <;> omega
  have hodds_card : odds.card = T + 2 := by
    let embOdd : Fin (T + 2) ↪ Fin (2 * T + 5) :=
      ⟨fun i => ⟨2 * i.1 + 1, by omega⟩, fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hbij : odds = (Finset.univ : Finset (Fin (T + 2))).map embOdd := by
      ext v
      simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hmod
        refine ⟨⟨v.1 / 2, by omega⟩, ?_⟩
        exact Fin.ext (by change 2 * (v.1 / 2) + 1 = v.1; omega)
      · rintro ⟨i, hi⟩
        have hval : 2 * i.1 + 1 = v.1 := congrArg Fin.val hi
        omega
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hS₂_mid_card :
      (Finset.univ.filter fun v : Fin (2 * T + 5) =>
        1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1) ∧ v ∈ S₂).card = T + 2 := by
    have hodds_wt : weightSum w₂ odds = (T + 2 : ℝ) := by
      have h1 : weightSum w₂ odds = ∑ _v ∈ odds, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv => by
          have hmod : v.1 % 2 = 1 := (Finset.mem_filter.1 hv).2
          have h0 : v.1 ≠ 0 := by omega
          have hlast : v.1 ≠ 2 * T + 4 := by omega
          dsimp only [w₂]
          simp only [h0, hlast, or_self, ↓reduceIte]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hodds_card]
      push_cast; rfl
    have hS₂_wt : weightSum w₂ S₂ =
        ((Finset.univ.filter fun v : Fin (2 * T + 5) =>
          1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1) ∧ v ∈ S₂).card : ℝ) := by
      rw [weightSum_eq_sum]
      have hsplit : ∑ v ∈ S₂, w₂ v =
          ∑ v ∈ S₂.filter (fun v : Fin (2 * T + 5) => 1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1)),
            (1 : ℝ) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [w₂]
        have hvlt := v.2
        by_cases h0 : v.1 = 0 ∨ v.1 = 2 * T + 4
        · have hnot : ¬ (1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1)) := by omega
          simp only [h0, hnot, ↓reduceIte]
        · have hok : 1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1) := by omega
          simp only [h0, hok, and_self, ↓reduceIte]
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hfeq : S₂.filter (fun v : Fin (2 * T + 5) => 1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1)) =
          Finset.univ.filter (fun v : Fin (2 * T + 5) =>
            1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1) ∧ v ∈ S₂) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [hfeq]
    have hgeR : (T + 2 : ℝ) ≤
        ((Finset.univ.filter fun v : Fin (2 * T + 5) =>
          1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1) ∧ v ∈ S₂).card : ℝ) := by
      have hopt := weightSum_le_optMWIS (G := G) (w := w₂) hodds_ind
      linarith
    have hge : T + 2 ≤
        (Finset.univ.filter fun v : Fin (2 * T + 5) =>
          1 ≤ v.1 ∧ v.1 ≤ 1 + 2 * (T + 1) ∧ v ∈ S₂).card := by
      exact_mod_cast hgeR
    have hle := (hodd_block 1 (T + 1) (by omega) S₂ hS₂_ind).1
    omega
  have hmid₂ : mid ∈ S₂ ↔ (T + 1) % 2 = 0 := by
    have hblk := (hodd_block 1 (T + 1) (by omega) S₂ hS₂_ind).2 hS₂_mid_card mid
      (by simp [mid]) (by simp [mid]; omega)
    simpa [mid] using hblk
  have hmid_same : mid ∈ S₁ ↔ mid ∈ S₂ := by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, hmid_eq]
  have hpar : (T + 2) % 2 = 0 ↔ (T + 1) % 2 = 0 := hmid₁.symm.trans (hmid_same.trans hmid₂)
  omega

end OnePlusTau

/-! ### 4. Theorem 4.10 / 1.8 (`theorem:delta-conditional`, `main.tex:211-213, 581-585`) -/

section DeltaConditional

/-- **Theorem 4.10 / Theorem 1.8 (`theorem:delta-conditional`, `main.tex:211-213, 581-585`)**:
for any constant `c ∈ (0, 1)` and any graph `G` with `1 ≤ α`, `arboricity G ≤ α`, and
`α ≤ Δ ^ (1 - c)`, applying Theorem 4.9 with `τ = c / (2 * (1 - c))` computes:
1. an exact `Δ ^ (1 - c / 2)`-approximation whenever `2 ^ (6 * (1 - c) / c) ≤ α`; and
2. an `8 * Δ ^ (1 - c / 2)`-approximation for ALL `α ≥ 1`;
both in `O_c((log α + 1) * log n + log* N)` synchronous `CONGEST` rounds. -/
theorem theorem_delta_conditional {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {α Δ N : ℕ} (hα : 1 ≤ α) (harb : arboricity G ≤ α)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hαΔ : (α : ℝ) ≤ (Δ : ℝ) ^ (1 - c))
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let n := Fintype.card V
    let τ := c / (2 * (1 - c))
    let k := max 1 (Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)))
    let X := Finset.univ.filter fun v =>
      (templateProtocol n N α k).run G (fun u => (uid u, w u))
        (templateRounds n N α k) v = true
    (α : ℝ) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ (12 * (1 - c) / c) ∧
    IsApproxMWIS G w (8 * (Δ : ℝ) ^ (1 - c / 2)) X ∧
    ((2 : ℝ) ^ (6 * (1 - c) / c) ≤ (α : ℝ) →
      IsApproxMWIS G w ((Δ : ℝ) ^ (1 - c / 2)) X) := by
  intro n τ k X
  have h1c_pos : (0 : ℝ) < 1 - c := by linarith
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hexp_eq : (1 - c) * (1 + τ) = 1 - c / 2 := by
    dsimp only [τ]
    field_simp [h1c_pos.ne']
    ring
  have h6τ : 6 / τ = 12 * (1 - c) / c := by
    dsimp only [τ]
    field_simp [h1c_pos.ne', hc0.ne']
    ring
  have h3τ : 3 / τ = 6 * (1 - c) / c := by
    dsimp only [τ]
    field_simp [h1c_pos.ne', hc0.ne']
    ring
  have hα_rpow_le : (α : ℝ) ^ (1 + τ) ≤ (Δ : ℝ) ^ (1 - c / 2) := by
    calc
      (α : ℝ) ^ (1 + τ)
        ≤ ((Δ : ℝ) ^ (1 - c)) ^ (1 + τ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg α) hαΔ (by linarith)
      _ = (Δ : ℝ) ^ ((1 - c) * (1 + τ)) := (Real.rpow_mul (Nat.cast_nonneg Δ) _ _).symm
      _ = (Δ : ℝ) ^ (1 - c / 2) := by rw [hexp_eq]
  have hall := theorem_one_plus_tau_all G hα harb hτ_pos uid huid w hw
  have hwt_nn : 0 ≤ weightSum w X := weightSum_nonneg hw X
  refine ⟨h6τ ▸ hall.1, ⟨hall.2.1, ?_⟩, fun hbig => ?_⟩
  · exact hall.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hwt_nn)
  · have hbig' : (2 : ℝ) ^ (3 / τ) ≤ (α : ℝ) := h3τ.symm ▸ hbig
    have hex := theorem_one_plus_tau_exact G harb hτ_pos hbig' uid huid w hw
    have hk_eq : k = Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)) := max_eq_right hex.1
    have hX_eq : X = Finset.univ.filter fun v =>
        (templateProtocol n N α (Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)))).run G
          (fun u => (uid u, w u))
          (templateRounds n N α (Nat.floor ((τ / 3) * Real.logb 2 (α : ℝ)))) v = true := by
      dsimp only [X]; rw [hk_eq]
    rw [hX_eq]
    refine ⟨hex.2.2.2.1, ?_⟩
    exact hex.2.2.2.2.trans (mul_le_mul_of_nonneg_right hα_rpow_le (weightSum_nonneg hw _))

end DeltaConditional

end Papers.arxiv_2402_09011
