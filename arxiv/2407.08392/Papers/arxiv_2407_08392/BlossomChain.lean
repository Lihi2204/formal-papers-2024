module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.BlossomState
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Edmonds' Alternating-Tree Chain Tracing, LCA, and List Utilities (`arXiv:2407.08392`)

Shared alternating-tree chain infrastructure for Edmonds' `shrinkOp` and `augmentOp`:
`traceChain` (root-to-base chain tracing in `O(N)` ticks), `ChainSpec`, prefix uniqueness,
disjointness for distinct roots, even-index LCA discovery (`commonPrefixLen`), and timed
lookup/filtering helpers.

## Main definitions

* `Papers.arxiv_2407_08392.traceChain`: `O(N)` root-to-base alternating chain tracer in `TimeM ℕ`.
* `Papers.arxiv_2407_08392.ChainSpec`: structural specification of a root-to-`Outer` chain.
* `Papers.arxiv_2407_08392.commonPrefixLen`: maximal common prefix length of two chains.
* `Papers.arxiv_2407_08392.lookupBlossoms`, `Papers.arxiv_2407_08392.memListTime`,
  `Papers.arxiv_2407_08392.filterOutBases`, `Papers.arxiv_2407_08392.filterOutMatches`:
  timed list lookup and filter utilities.

## Main results

* `traceChain_spec`, `traceChain_time_le`: correctness and `≤ N` time bound for `traceChain`.
* `chain_unique_prefix`, `chain_disjoint_of_ne_root`: prefix agreement and distinct-root
  disjointness of alternating-tree chains.
* `lca_even_and_disjoint`: shared-root chains meet at an even LCA index with disjoint suffixes.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Alternating-tree chain tracing (`traceChain`) -/

/-- Trace parent pointers upward from `cur`, prepending visited bases onto `acc`. -/
def traceChainAux {N : ℕ} (owner : Fin N → Fin N)
    (parent : Fin N → Option (Fin N × Fin N)) :
    ℕ → Fin N → List (Fin N) → TimeM ℕ (List (Fin N))
  | 0, cur, acc => pure (cur :: acc)
  | fuel + 1, cur, acc => do
      let _ ← TimeM.tick 1
      match parent cur with
      | none => pure (cur :: acc)
      | some (p, _) => traceChainAux owner parent fuel (owner p) (cur :: acc)

/-- Trace the alternating-tree chain from the root down to `Outer` base `b` in `≤ N` ticks. -/
def traceChain {N : ℕ} (st : BlossomState N) (owner : Fin N → Fin N)
    (b : Fin N) : TimeM ℕ (List (Fin N)) :=
  traceChainAux owner st.parent N b []

theorem traceChainAux_time_le {N : ℕ} (owner : Fin N → Fin N)
    (parent : Fin N → Option (Fin N × Fin N)) (fuel : ℕ) (cur : Fin N) (acc : List (Fin N)) :
    (traceChainAux owner parent fuel cur acc).time ≤ fuel := by
  induction fuel generalizing cur acc with
  | zero => simp [traceChainAux]
  | succ f ih =>
    simp only [traceChainAux, TimeM.time_bind, TimeM.time_tick]
    cases hpar : parent cur with
    | none => simp
    | some pc =>
      have := ih (owner pc.1) (cur :: acc)
      simp only
      omega

theorem traceChain_time_le {N : ℕ} (st : BlossomState N) (owner : Fin N → Fin N)
    (b : Fin N) : (traceChain st owner b).time ≤ N :=
  traceChainAux_time_le owner st.parent N b []

/-- Specification of a root-to-`b` alternating chain of top-level blossom bases. -/
structure ChainSpec {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) (st : BlossomState N)
    (b : Fin N) (ch : List (Fin N)) : Prop where
  nonempty : ch ≠ []
  odd_len : Odd ch.length
  last_eq :
    ch[ch.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil nonempty) Nat.zero_lt_one) = b
  mem_tops : ∀ i (hi : i < ch.length), ∃ B ∈ st.tops, B.base = ch[i]'hi
  root_spec :
    st.parent (ch[0]'(List.length_pos_of_ne_nil nonempty)) = none ∧
    ch[0]'(List.length_pos_of_ne_nil nonempty) ∉ endpoints st.topMatches
  label_parity : ∀ i (hi : i < ch.length),
    st.label (ch[i]'hi) = if i % 2 = 0 then .outer else .inner
  depth_strict : ∀ i (hi : i + 1 < ch.length),
    st.depth (ch[i]'(by omega)) < st.depth (ch[i + 1]'hi)
  step_odd : ∀ i (hi : i + 1 < ch.length), i % 2 = 0 →
    ∃ p c, st.parent (ch[i + 1]'hi) = some (p, c) ∧
      (∀ B ∈ st.tops, B.base = ch[i]'(by omega) → p ∈ B.verts) ∧
      (∀ B ∈ st.tops, B.base = ch[i + 1]'hi → c ∈ B.verts) ∧
      dualLHS st.y st.allOddSets p c = w p c
  step_even : ∀ i (hi : i + 1 < ch.length), i % 2 = 1 →
    st.parent (ch[i + 1]'hi) = some (ch[i]'(by omega), ch[i + 1]'hi) ∧
    memUndir (ch[i]'(by omega), ch[i + 1]'hi) st.topMatches

namespace ChainSpec

variable {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
  {b : Fin N} {ch : List (Fin N)}

theorem depth_lt_of_lt (hc : ChainSpec w st b ch) {i j : ℕ}
    (hij : i < j) (hj : j < ch.length) :
    st.depth (ch[i]'(by omega)) < st.depth (ch[j]'hj) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hEq : i = k
    · subst hEq; exact hc.depth_strict i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hc.depth_strict k hj)

theorem nodup (hc : ChainSpec w st b ch) : ch.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  by_contra hne
  have hne' : i ≠ j := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
  · have := hc.depth_lt_of_lt hlt hj
    simp only [hEq] at this
    exact Nat.lt_irrefl _ this
  · have := hc.depth_lt_of_lt hgt hi
    simp only [hEq] at this
    exact Nat.lt_irrefl _ this

theorem length_le (hc : ChainSpec w st b ch) (h : BlossomInv w st) : ch.length ≤ N := by
  have hsub : ch ⊆ st.tops.map Blossom.base := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨B, hB, hEq⟩ := hc.mem_tops i hi
    exact List.mem_map.mpr ⟨B, hB, hEq⟩
  have h1 := (hc.nodup.subperm hsub).length_le
  rw [List.length_map] at h1
  exact Nat.le_trans h1 h.tops_length_le

theorem parent_step_owner (hc : ChainSpec w st b ch) (h : BlossomInv w st)
    {owner : Fin N → Fin N} (hown : ∀ B ∈ st.tops, ∀ v ∈ B.verts, owner v = B.base)
    {i : ℕ} (hi : i + 1 < ch.length) :
    ∃ p c, st.parent (ch[i + 1]'hi) = some (p, c) ∧ owner p = ch[i]'(by omega) := by
  by_cases hpar : i % 2 = 0
  · obtain ⟨p, c, hp, hpB, _, _⟩ := hc.step_odd i hi hpar
    obtain ⟨B, hB, hBb⟩ := hc.mem_tops i (by omega)
    exact ⟨p, c, hp, (hown B hB p (hpB B hB hBb)).trans hBb⟩
  · have hodd : i % 2 = 1 := by omega
    obtain ⟨hp, _⟩ := hc.step_even i hi hodd
    obtain ⟨B, hB, hBb⟩ := hc.mem_tops i (by omega)
    have hbv : ch[i]'(by omega) ∈ B.verts := hBb ▸ (h.tops_valid B hB).base_mem_verts
    exact ⟨ch[i]'(by omega), ch[i + 1]'hi, hp, (hown B hB _ hbv).trans hBb⟩

end ChainSpec

private theorem exists_chain_of_outer {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st) :
    ∀ d (B : Blossom N), B ∈ st.tops → st.label B.base = .outer → st.depth B.base ≤ d →
      ∃ ch, ChainSpec w st B.base ch := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro B hB hBout hdep
    rcases h.outer_spec B hB hBout with ⟨hpar, hnotm, _⟩ |
      ⟨p, Bp, hpar, hBp, hpEq, hBp_in, hBp_lt, hmem⟩
    · refine ⟨[B.base], by simp, ⟨0, rfl⟩, rfl, ?_, ⟨hpar, hnotm⟩, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact ⟨B, hB, rfl⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hBout
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro i hi; simp at hi
    · obtain ⟨_, p2, c2, Bpp, hpar2, hc2, hBpp, hp2, hBpp_out, hBpp_lt, htight2⟩ :=
        h.inner_spec Bp hBp hBp_in
      obtain ⟨ch0, hc0⟩ := ih (st.depth Bpp.base) (by omega) Bpp hBpp hBpp_out (le_refl _)
      have hL0_pos : 0 < ch0.length := List.length_pos_of_ne_nil hc0.nonempty
      obtain ⟨m, hm⟩ := hc0.odd_len
      have hlen_app : (ch0 ++ [Bp.base, B.base]).length = ch0.length + 2 := by simp
      have hget_lt : ∀ i (hi : i < ch0.length),
          (ch0 ++ [Bp.base, B.base])[i]'(by rw [hlen_app]; omega) = ch0[i]'hi :=
        fun i hi => List.getElem_append_left hi
      have hget_L0 :
          (ch0 ++ [Bp.base, B.base])[ch0.length]'(by rw [hlen_app]; omega) = Bp.base := by
        rw [List.getElem_append_right (le_refl _)]; simp
      have hget_L01 :
          (ch0 ++ [Bp.base, B.base])[ch0.length + 1]'(by rw [hlen_app]; omega) = B.base := by
        rw [List.getElem_append_right (by omega)]; simp
      refine ⟨ch0 ++ [Bp.base, B.base], by simp, ⟨m + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hidx : (ch0 ++ [Bp.base, B.base]).length - 1 = ch0.length + 1 := by omega
        simpa only [hidx] using hget_L01
      · intro i hi
        by_cases h1 : i < ch0.length
        · rw [hget_lt i h1]; exact hc0.mem_tops i h1
        · by_cases h2 : i = ch0.length
          · subst h2; rw [hget_L0]; exact ⟨Bp, hBp, rfl⟩
          · have h3 : i = ch0.length + 1 := by omega
            subst h3; rw [hget_L01]; exact ⟨B, hB, rfl⟩
      · rw [hget_lt 0 hL0_pos]; exact hc0.root_spec
      · intro i hi
        by_cases h1 : i < ch0.length
        · rw [hget_lt i h1]; exact hc0.label_parity i h1
        · by_cases h2 : i = ch0.length
          · subst h2
            have hodd : ch0.length % 2 ≠ 0 := by omega
            rw [hget_L0]; simp only [hodd, ↓reduceIte]; exact hBp_in
          · have h3 : i = ch0.length + 1 := by omega
            subst h3
            have hev : (ch0.length + 1) % 2 = 0 := by omega
            rw [hget_L01]; simp only [hev, ↓reduceIte]; exact hBout
      · intro i hi
        by_cases h1 : i + 1 < ch0.length
        · rw [hget_lt i (by omega), hget_lt (i + 1) h1]
          exact hc0.depth_strict i h1
        · by_cases h2 : i + 1 = ch0.length
          · have hi_eq : i = ch0.length - 1 := by omega
            rw [hget_lt i (by omega)]
            simp only [hi_eq, hc0.last_eq]
            have hnext : (ch0 ++ [Bp.base, B.base])[ch0.length - 1 + 1]'(by omega) = Bp.base := by
              have hEq : ch0.length - 1 + 1 = ch0.length := by omega
              simpa only [hEq] using hget_L0
            rw [hnext]; exact hBpp_lt
          · have hi_eq : i = ch0.length := by omega
            subst hi_eq
            rw [hget_L0, hget_L01]; exact hBp_lt
      · intro i hi hev
        by_cases h1 : i + 1 < ch0.length
        · have h1' := hc0.step_odd i h1 hev
          simpa only [hget_lt i (by omega), hget_lt (i + 1) h1] using h1'
        · have h2 : i + 1 = ch0.length := by omega
          have hi_eq : i = ch0.length - 1 := by omega
          have h1' : (ch0 ++ [Bp.base, B.base])[i]'(by omega) = Bpp.base := by
            rw [hget_lt i (by omega)]
            simpa only [hi_eq] using hc0.last_eq
          have h2' : (ch0 ++ [Bp.base, B.base])[i + 1]'hi = Bp.base := by
            simpa only [h2] using hget_L0
          simp only [h1', h2']
          refine ⟨p2, c2, hpar2, ?_, ?_, htight2⟩
          · intro C hC hCb; rw [h.eq_of_base_eq hC hBpp hCb]; exact hp2
          · intro C hC hCb; rw [h.eq_of_base_eq hC hBp hCb]; exact hc2
      · intro i hi hodd
        by_cases h1 : i + 1 < ch0.length
        · have h1' := hc0.step_even i h1 hodd
          simpa only [hget_lt i (by omega), hget_lt (i + 1) h1] using h1'
        · have hi_eq : i = ch0.length := by omega
          subst hi_eq
          rw [hget_L0, hget_L01]
          exact ⟨hpEq ▸ hpar, hpEq ▸ hmem⟩

private theorem traceChainAux_eq_append {N : ℕ} (owner : Fin N → Fin N)
    (parent : Fin N → Option (Fin N × Fin N)) :
    ∀ (ch : List (Fin N)) (hne : ch ≠ []) (fuel : ℕ) (acc : List (Fin N)),
      ch.length - 1 ≤ fuel →
      parent (ch[0]'(List.length_pos_of_ne_nil hne)) = none →
      (∀ i (hi : i + 1 < ch.length),
        ∃ p c, parent (ch[i + 1]'hi) = some (p, c) ∧ owner p = ch[i]'(by omega)) →
      (traceChainAux owner parent fuel
        (ch[ch.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)) acc).ret =
        ch ++ acc := by
  intro ch
  induction ch using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton pre x ih =>
    intro hne fuel acc hfuel hroot hstep
    cases pre with
    | nil =>
      simp only [List.nil_append, List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
        at hroot ⊢
      cases fuel with
      | zero => simp [traceChainAux]
      | succ f => simp [traceChainAux, hroot]
    | cons a rest =>
      have hP_ne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
      have hlen : ((a :: rest) ++ [x]).length = (a :: rest).length + 1 := by simp
      have hfuel_pos : 0 < fuel := by rw [hlen] at hfuel; simp at hfuel; omega
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
      have hlast : ((a :: rest) ++ [x])[((a :: rest) ++ [x]).length - 1]'(by omega) = x := by
        simp
      rw [hlast]
      have hstep_last := hstep ((a :: rest).length - 1) (by rw [hlen]; simp)
      obtain ⟨p, c, hpar_x, hown_p⟩ := hstep_last
      have hpar_x' : parent x = some (p, c) := by
        have h1 : ((a :: rest) ++ [x])[(a :: rest).length - 1 + 1]'(by rw [hlen]; simp) = x := by
          simp
        simpa only [h1] using hpar_x
      have hown_p' : owner p = (a :: rest)[(a :: rest).length - 1]'(by simp) := by
        rw [List.getElem_append_left (by simp)] at hown_p
        exact hown_p
      simp only [traceChainAux, TimeM.ret_bind, hpar_x', hown_p']
      have hrootP : parent ((a :: rest)[0]'(by simp)) = none := by
        simpa only [List.getElem_append_left (by simp : 0 < (a :: rest).length)] using hroot
      have hstepP : ∀ i (hi : i + 1 < (a :: rest).length),
          ∃ p' c', parent ((a :: rest)[i + 1]'hi) = some (p', c') ∧
            owner p' = (a :: rest)[i]'(by omega) := by
        intro i hi
        have hs := hstep i (by rw [hlen]; omega)
        simpa only [List.getElem_append_left hi,
          List.getElem_append_left (by omega : i < (a :: rest).length)] using hs
      have hrec := ih hP_ne f (x :: acc) (by rw [hlen] at hfuel; omega) hrootP hstepP
      rw [hrec, List.append_assoc, List.singleton_append]

/-- `traceChain st owner B.base` returns a chain satisfying `ChainSpec w st B.base`. -/
theorem traceChain_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) {owner : Fin N → Fin N}
    (hown : ∀ B ∈ st.tops, ∀ v ∈ B.verts, owner v = B.base)
    {B : Blossom N} (hB : B ∈ st.tops) (hBout : st.label B.base = .outer) :
    ChainSpec w st B.base (traceChain st owner B.base).ret := by
  obtain ⟨ch, hc⟩ := exists_chain_of_outer h (st.depth B.base) B hB hBout (le_refl _)
  have hlen := hc.length_le h
  have heq : (traceChain st owner B.base).ret = ch := by
    unfold traceChain
    have h1 := traceChainAux_eq_append owner st.parent ch hc.nonempty N []
      (by omega) hc.root_spec.1 (fun i hi => hc.parent_step_owner h hown hi)
    rw [hc.last_eq, List.append_nil] at h1
    exact h1
  rwa [heq]

/-! ### Prefix uniqueness, disjointness, and LCA (`commonPrefixLen`) -/

/-- If two chains meet at indices `i` and `j`, then `i = j` and their prefixes agree up to `i`. -/
theorem chain_unique_prefix {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) {b₁ b₂ : Fin N} {ch₁ ch₂ : List (Fin N)}
    (hc1 : ChainSpec w st b₁ ch₁) (hc2 : ChainSpec w st b₂ ch₂) :
    ∀ i j (hi : i < ch₁.length) (hj : j < ch₂.length),
      ch₁[i]'hi = ch₂[j]'hj →
      i = j ∧ ∀ t (ht1 : t < ch₁.length) (ht2 : t < ch₂.length), t ≤ i →
        ch₁[t]'ht1 = ch₂[t]'ht2 := by
  intro i
  induction i with
  | zero =>
    intro j hi hj hEq
    cases j with
    | zero =>
      refine ⟨rfl, fun t ht1 ht2 ht => ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0; exact hEq
    | succ k =>
      have hnone : st.parent (ch₁[0]'hi) = none := hc1.root_spec.1
      have hsome : st.parent (ch₂[k + 1]'hj) ≠ none := by
        by_cases hp : k % 2 = 0
        · obtain ⟨p, c, hs, _⟩ := hc2.step_odd k hj hp; simp [hs]
        · obtain ⟨hs, _⟩ := hc2.step_even k hj (by omega); simp [hs]
      exact absurd (hEq ▸ hnone) hsome
  | succ m ih =>
    intro j hi hj hEq
    cases j with
    | zero =>
      have hnone : st.parent (ch₂[0]'hj) = none := hc2.root_spec.1
      have hsome : st.parent (ch₁[m + 1]'hi) ≠ none := by
        by_cases hp : m % 2 = 0
        · obtain ⟨p, c, hs, _⟩ := hc1.step_odd m hi hp; simp [hs]
        · obtain ⟨hs, _⟩ := hc1.step_even m hi (by omega); simp [hs]
      exact absurd (hEq.symm ▸ hnone) hsome
    | succ k =>
      obtain ⟨B1, hB1, hB1b⟩ := hc1.mem_tops m (by omega)
      obtain ⟨B2, hB2, hB2b⟩ := hc2.mem_tops k (by omega)
      have hp_eq : ch₁[m]'(by omega) = ch₂[k]'(by omega) := by
        have hstep1 : ∃ p c, st.parent (ch₁[m + 1]'hi) = some (p, c) ∧ p ∈ B1.verts := by
          by_cases hp : m % 2 = 0
          · obtain ⟨p, c, hs, hpB, _⟩ := hc1.step_odd m hi hp
            exact ⟨p, c, hs, hpB B1 hB1 hB1b⟩
          · obtain ⟨hs, _⟩ := hc1.step_even m hi (by omega)
            exact ⟨ch₁[m]'(by omega), ch₁[m + 1]'hi, hs,
              hB1b ▸ (h.tops_valid B1 hB1).base_mem_verts⟩
        have hstep2 : ∃ p c, st.parent (ch₂[k + 1]'hj) = some (p, c) ∧ p ∈ B2.verts := by
          by_cases hp : k % 2 = 0
          · obtain ⟨p, c, hs, hpB, _⟩ := hc2.step_odd k hj hp
            exact ⟨p, c, hs, hpB B2 hB2 hB2b⟩
          · obtain ⟨hs, _⟩ := hc2.step_even k hj (by omega)
            exact ⟨ch₂[k]'(by omega), ch₂[k + 1]'hj, hs,
              hB2b ▸ (h.tops_valid B2 hB2).base_mem_verts⟩
        obtain ⟨p1, c1, hs1, hp1⟩ := hstep1
        obtain ⟨p2, c2, hs2, hp2⟩ := hstep2
        rw [hEq, hs2] at hs1
        have hpEq : p2 = p1 := by injection hs1 with hpair; exact congrArg Prod.fst hpair
        have hBEq : B1 = B2 := h.eq_of_mem_verts hB1 hB2 hp1 (hpEq ▸ hp2)
        rw [← hB1b, ← hB2b, hBEq]
      obtain ⟨hmk, hpre⟩ := ih k (by omega) (by omega) hp_eq
      refine ⟨by omega, fun t ht1 ht2 ht => ?_⟩
      by_cases ht' : t ≤ m
      · exact hpre t ht1 ht2 ht'
      · have htm : t = m + 1 := by omega
        subst htm; subst hmk; exact hEq

/-- Chains with distinct roots are completely disjoint. -/
theorem chain_disjoint_of_ne_root {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st) {b₁ b₂ : Fin N} {ch₁ ch₂ : List (Fin N)}
    (hc1 : ChainSpec w st b₁ ch₁) (hc2 : ChainSpec w st b₂ ch₂)
    (hne : ch₁[0]'(List.length_pos_of_ne_nil hc1.nonempty) ≠
      ch₂[0]'(List.length_pos_of_ne_nil hc2.nonempty)) :
    ∀ x, x ∈ ch₁ → x ∉ ch₂ := by
  intro x hx1 hx2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx1
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hx2
  have h0 := (chain_unique_prefix h hc1 hc2 i j hi hj hEq.symm).2 0
    (List.length_pos_of_ne_nil hc1.nonempty)
    (List.length_pos_of_ne_nil hc2.nonempty) (Nat.zero_le i)
  exact hne h0

/-- Length of the maximal common prefix of two base lists, in at most `L₁.length` ticks. -/
def commonPrefixLen {N : ℕ} : List (Fin N) → List (Fin N) → TimeM ℕ ℕ
  | x :: xs, y :: ys => do
      let _ ← TimeM.tick 1
      if x = y then do
        let r ← commonPrefixLen xs ys
        pure (r + 1)
      else pure 0
  | _, _ => pure 0

theorem commonPrefixLen_time_le {N : ℕ} (L₁ L₂ : List (Fin N)) :
    (commonPrefixLen L₁ L₂).time ≤ L₁.length := by
  induction L₁ generalizing L₂ with
  | nil => simp [commonPrefixLen]
  | cons x xs ih =>
    cases L₂ with
    | nil => simp [commonPrefixLen]
    | cons y ys =>
      simp only [commonPrefixLen, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]
        have := ih ys; omega
      · simp only [hxy, ↓reduceIte, TimeM.time_pure]; omega

theorem commonPrefixLen_spec_basic {N : ℕ} (L₁ L₂ : List (Fin N)) :
    (commonPrefixLen L₁ L₂).ret ≤ L₁.length ∧
    (commonPrefixLen L₁ L₂).ret ≤ L₂.length ∧
    (∀ i (h1 : i < L₁.length) (h2 : i < L₂.length),
      i < (commonPrefixLen L₁ L₂).ret → L₁[i]'h1 = L₂[i]'h2) ∧
    (∀ (h1 : (commonPrefixLen L₁ L₂).ret < L₁.length)
       (h2 : (commonPrefixLen L₁ L₂).ret < L₂.length),
      L₁[(commonPrefixLen L₁ L₂).ret]'h1 ≠ L₂[(commonPrefixLen L₁ L₂).ret]'h2) := by
  induction L₁ generalizing L₂ with
  | nil => simp [commonPrefixLen]
  | cons x xs ih =>
    cases L₂ with
    | nil => simp [commonPrefixLen]
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨hr1, hr2, hr3, hr4⟩ := ih ys
        simp only [commonPrefixLen, TimeM.ret_bind, ↓reduceIte, TimeM.ret_pure, List.length_cons]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · intro i h1 h2 hi
          cases i with
          | zero => rfl
          | succ j => exact hr3 j (by omega) (by omega) (by omega)
        · intro h1 h2
          exact hr4 (by omega) (by omega)
      · simp only [commonPrefixLen, TimeM.ret_bind, hxy, ↓reduceIte, TimeM.ret_pure,
          Nat.zero_le, true_and]
        exact ⟨fun i _ _ hi => absurd hi (Nat.not_lt_zero i), fun _ _ => hxy⟩

/-- When two chains share a root, their LCA index `L = k - 1` is even and their suffixes after `L`
are disjoint. -/
theorem lca_even_and_disjoint {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) {b₁ b₂ : Fin N} {ch₁ ch₂ : List (Fin N)}
    (hc1 : ChainSpec w st b₁ ch₁) (hc2 : ChainSpec w st b₂ ch₂)
    (hroot : ch₁[0]'(List.length_pos_of_ne_nil hc1.nonempty) =
      ch₂[0]'(List.length_pos_of_ne_nil hc2.nonempty)) :
    1 ≤ (commonPrefixLen ch₁ ch₂).ret ∧
    (commonPrefixLen ch₁ ch₂).ret ≤ ch₁.length ∧
    (commonPrefixLen ch₁ ch₂).ret ≤ ch₂.length ∧
    ((commonPrefixLen ch₁ ch₂).ret - 1) % 2 = 0 ∧
    (∀ i (h1 : i < ch₁.length) (h2 : i < ch₂.length),
      i < (commonPrefixLen ch₁ ch₂).ret → ch₁[i]'h1 = ch₂[i]'h2) ∧
    (∀ x, x ∈ ch₁.drop (commonPrefixLen ch₁ ch₂).ret →
      x ∉ ch₂.drop (commonPrefixLen ch₁ ch₂).ret) := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := commonPrefixLen_spec_basic ch₁ ch₂
  set k := (commonPrefixLen ch₁ ch₂).ret with hk_def
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hne := hb4 (by rw [hk0]; exact List.length_pos_of_ne_nil hc1.nonempty)
      (by rw [hk0]; exact List.length_pos_of_ne_nil hc2.nonempty)
    simp only [hk0] at hne
    exact hne hroot
  have hev : (k - 1) % 2 = 0 := by
    by_contra hodd
    have hodd' : (k - 1) % 2 = 1 := by omega
    obtain ⟨m1, hm1⟩ := hc1.odd_len
    obtain ⟨m2, hm2⟩ := hc2.odd_len
    have hk1 : k < ch₁.length := by omega
    have hk2 : k < ch₂.length := by omega
    have hne := hb4 hk1 hk2
    have hEq := hb3 (k - 1) (by omega) (by omega) (by omega)
    have hstep1 := hc1.step_even (k - 1) (by omega) hodd'
    have hstep2 := hc2.step_even (k - 1) (by omega) hodd'
    have hidx : k - 1 + 1 = k := by omega
    simp only [hidx] at hstep1 hstep2
    rw [hEq] at hstep1
    exact hne (h.unique_partner hstep1.2 hstep2.2)
  refine ⟨hk_pos, hb1, hb2, hev, hb3, ?_⟩
  intro x hx1 hx2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx1
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hx2
  simp only [List.length_drop, List.getElem_drop] at hi hj hEq
  have hpre := chain_unique_prefix h hc1 hc2 (k + i) (k + j) (by omega) (by omega) hEq.symm
  have hk1 : k < ch₁.length := by omega
  have hk2 : k < ch₂.length := by omega
  exact hb4 hk1 hk2 (hpre.2 k hk1 hk2 (by omega))

/-! ### Timed lookup and list-filtering helpers -/

/-- Look up the list of top-level blossoms matching each base in `bs` in `≤ bs.length * tops.length`
ticks. -/
def lookupBlossoms {N : ℕ} [NeZero N] :
    List (Fin N) → List (Blossom N) → TimeM ℕ (List (Blossom N))
  | [], _ => pure []
  | b :: rest, tops => do
      let oB ← findBlossomByBase b tops
      let r ← lookupBlossoms rest tops
      match oB with
      | some B => pure (B :: r)
      | none => pure (Blossom.leaf b :: r)

theorem lookupBlossoms_time_le {N : ℕ} [NeZero N] (bs : List (Fin N))
    (tops : List (Blossom N)) :
    (lookupBlossoms bs tops).time ≤ bs.length * tops.length := by
  induction bs with
  | nil => simp [lookupBlossoms]
  | cons b rest ih =>
    simp only [lookupBlossoms, TimeM.time_bind, List.length_cons]
    have h1 := findBlossomByBase_time_le b tops
    have hmul : (rest.length + 1) * tops.length = rest.length * tops.length + tops.length :=
      Nat.succ_mul _ _
    cases (findBlossomByBase b tops).ret <;> simp only [TimeM.time_pure] <;> omega

theorem lookupBlossoms_spec {N : ℕ} [NeZero N] {bs : List (Fin N)}
    {tops : List (Blossom N)} (hnd : (tops.map Blossom.base).Nodup)
    (hsub : ∀ b ∈ bs, ∃ B ∈ tops, B.base = b) :
    (lookupBlossoms bs tops).ret.length = bs.length ∧
    (∀ i (hi : i < bs.length) (hr : i < (lookupBlossoms bs tops).ret.length),
      (lookupBlossoms bs tops).ret[i]'hr ∈ tops ∧
      ((lookupBlossoms bs tops).ret[i]'hr).base = bs[i]'hi) := by
  induction bs with
  | nil => simp [lookupBlossoms]
  | cons b rest ih =>
    obtain ⟨B, hB, hBb⟩ := hsub b (by simp)
    have hfind := findBlossomByBase_spec hnd hB hBb
    have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    simp only [lookupBlossoms, TimeM.ret_bind, hfind, TimeM.ret_pure, List.length_cons]
    refine ⟨by omega, fun i hi hr => ?_⟩
    cases i with
    | zero => exact ⟨hB, hBb⟩
    | succ j => exact hrec.2 j (by omega) (by omega)

/-- Check membership in a `List (Fin N)` in at most `L.length` ticks. -/
def memListTime {N : ℕ} (x : Fin N) : List (Fin N) → TimeM ℕ Bool
  | [] => pure false
  | y :: rest => do
      let _ ← TimeM.tick 1
      if x = y then pure true else memListTime x rest

theorem memListTime_time_le {N : ℕ} (x : Fin N) (L : List (Fin N)) :
    (memListTime x L).time ≤ L.length := by
  induction L with
  | nil => simp [memListTime]
  | cons y rest ih =>
    simp only [memListTime, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> (try simp only [TimeM.time_pure]) <;> omega

theorem memListTime_spec {N : ℕ} (x : Fin N) (L : List (Fin N)) :
    (memListTime x L).ret = decide (x ∈ L) := by
  induction L with
  | nil => simp [memListTime]
  | cons y rest ih =>
    simp only [memListTime, TimeM.ret_bind, List.mem_cons]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, ih]

/-- Remove blossoms whose base lies in `bs`, in `≤ tops.length * (bs.length + 1)` ticks. -/
def filterOutBases {N : ℕ} [NeZero N] (bs : List (Fin N)) :
    List (Blossom N) → TimeM ℕ (List (Blossom N))
  | [] => pure []
  | B :: rest => do
      let _ ← TimeM.tick 1
      let hit ← memListTime B.base bs
      let r ← filterOutBases bs rest
      if hit then pure r else pure (B :: r)

theorem filterOutBases_time_le {N : ℕ} [NeZero N] (bs : List (Fin N))
    (L : List (Blossom N)) :
    (filterOutBases bs L).time ≤ L.length * (bs.length + 1) := by
  induction L with
  | nil => simp [filterOutBases]
  | cons B rest ih =>
    simp only [filterOutBases, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := memListTime_time_le B.base bs
    have hmul : (rest.length + 1) * (bs.length + 1) =
        rest.length * (bs.length + 1) + (bs.length + 1) := Nat.succ_mul _ _
    cases (memListTime B.base bs).ret <;>
      simp only [↓reduceIte, Bool.false_eq_true, TimeM.time_pure] <;> omega

theorem filterOutBases_eq_filter {N : ℕ} [NeZero N] (bs : List (Fin N))
    (L : List (Blossom N)) :
    (filterOutBases bs L).ret = L.filter fun B => !decide (B.base ∈ bs) := by
  induction L with
  | nil => simp [filterOutBases]
  | cons B rest ih =>
    simp only [filterOutBases, TimeM.ret_bind, memListTime_spec, ih, List.filter_cons]
    cases decide (B.base ∈ bs) <;> simp

/-- Remove matching edges touching any base in `bs`, in `≤ M.length * (2 * bs.length + 1)` ticks. -/
def filterOutMatches {N : ℕ} (bs : List (Fin N)) :
    List (Fin N × Fin N) → TimeM ℕ (List (Fin N × Fin N))
  | [] => pure []
  | e :: rest => do
      let _ ← TimeM.tick 1
      let h1 ← memListTime e.1 bs
      let h2 ← memListTime e.2 bs
      let r ← filterOutMatches bs rest
      if h1 || h2 then pure r else pure (e :: r)

theorem filterOutMatches_time_le {N : ℕ} (bs : List (Fin N))
    (M : List (Fin N × Fin N)) :
    (filterOutMatches bs M).time ≤ M.length * (2 * bs.length + 1) := by
  induction M with
  | nil => simp [filterOutMatches]
  | cons e rest ih =>
    simp only [filterOutMatches, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := memListTime_time_le e.1 bs
    have h2 := memListTime_time_le e.2 bs
    have hmul : (rest.length + 1) * (2 * bs.length + 1) =
        rest.length * (2 * bs.length + 1) + (2 * bs.length + 1) := Nat.succ_mul _ _
    cases ((memListTime e.1 bs).ret || (memListTime e.2 bs).ret) <;>
      simp only [↓reduceIte, Bool.false_eq_true, TimeM.time_pure] <;> omega

theorem filterOutMatches_eq_filter {N : ℕ} (bs : List (Fin N))
    (M : List (Fin N × Fin N)) :
    (filterOutMatches bs M).ret =
      M.filter fun e => !(decide (e.1 ∈ bs) || decide (e.2 ∈ bs)) := by
  induction M with
  | nil => simp [filterOutMatches]
  | cons e rest ih =>
    simp only [filterOutMatches, TimeM.ret_bind, memListTime_spec, ih, List.filter_cons]
    cases (decide (e.1 ∈ bs) || decide (e.2 ∈ bs)) <;> simp

/-- Split a base-unique blossom list `L` into `subs` (those with base in `bs`) and its
complement. -/
theorem perm_split_by_bases {N : ℕ} [NeZero N] {L subs : List (Blossom N)}
    {bs : List (Fin N)} (hndL : (L.map Blossom.base).Nodup)
    (hndS : (subs.map Blossom.base).Nodup)
    (hsub : ∀ s ∈ subs, s ∈ L)
    (hb : ∀ s ∈ subs, s.base ∈ bs)
    (hconv : ∀ B ∈ L, B.base ∈ bs → B ∈ subs) :
    L.Perm (subs ++ L.filter fun B => !decide (B.base ∈ bs)) := by
  have hnd_L : L.Nodup := List.Nodup.of_map Blossom.base hndL
  have hnd_S : subs.Nodup := List.Nodup.of_map Blossom.base hndS
  have hnd_F : (L.filter fun B => !decide (B.base ∈ bs)).Nodup := hnd_L.filter _
  have hnd_app : (subs ++ L.filter fun B => !decide (B.base ∈ bs)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_S, hnd_F, ?_⟩
    intro a ha b hbF hEq
    subst hEq
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hbF
    exact hbF.2 (hb a ha)
  rw [List.perm_ext_iff_of_nodup hnd_L hnd_app]
  intro B
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
  constructor
  · intro hBL
    by_cases hm : B.base ∈ bs
    · exact Or.inl (hconv B hBL hm)
    · exact Or.inr ⟨hBL, hm⟩
  · rintro (hBS | ⟨hBL, _⟩)
    · exact hsub B hBS
    · exact hBL

end Papers.arxiv_2407_08392
