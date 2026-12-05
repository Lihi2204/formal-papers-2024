module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghada Almashaqbeh, Sixia Chen, Alexander
   Russell, "Competitive Policies for Online Collateral Maintenance", arXiv:2406.17121,
   https://arxiv.org/abs/2406.17121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2406_17121.Defs
public import Papers.arxiv_2406_17121.GroupRoundRobin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_17121.Embedding

/-!
# The `FlushWhenFull` (`FWF`) and `FlushTwoWhenFull` (`FTWF`) Policies

Formalizes the round-robin single-wallet (`FlushWhenFull`) and paired-wallet (`FlushTwoWhenFull`)
policies from Sections 3–4 of Ghada Almashaqbeh, Sixia Chen, and Alexander Russell,
*"Competitive Policies for Online Collateral Maintenance"* (`arXiv:2406.17121`).

## Main definitions

- `flushWhenFullAlg`: the `FlushWhenFull` (`\FWF`) online `k`-wallet policy (`main.tex:630-636`),
  instantiated as `groupRRAlg` with `m = k`, `d = 1`.
- `fwfRatio`: the continuous competitive-ratio function `(x + 1) / (x * (1 - x * T / C))`
  (`main.tex:709-714`).
- `flushTwoWhenFullAlg`: the `FlushTwoWhenFull` (`\FTWF`) online `k`-wallet policy for even `k`
  (`main.tex:804-810`), instantiated as `groupRRAlg` with `m = k / 2`, `d = 2`.

## Main results

- `flushWhenFull_competitive`, `flushWhenFull_competitive_general`: Theorem 2
  (`theorem: FWF in general case`, `main.tex:638-642`) and Corollary 1
  (`corollary: FWF is competitive in general model`, `main.tex:840-846`) — `FWF` is
  `(k + 1) / (k * (1 - r))`-competitive against both `OPT[Disc^{C,k}_T]` and `OPT[Gen^C_T]` for
  `r = k * T / C < 1` (with zero additive constant).
- `hasDerivAt_fwfRatio_optimal`, `fwfRatio_optimal_min`, `fwfRatio_sqrt_eq`: optimal wallet
  count `k* = √(1 + C / T) - 1` and approximate choice `k = √(C / T)` (`main.tex:705-720`).
- `flushWhenFull_profit_competitive`: `k`-wallet profit-margin bound for `FWF`
  (`main.tex:722-727`).
- `flushTwoWhenFull_extreme_competitive`, `flushTwoWhenFull_extreme_competitive_general`:
  Theorem 5 (`theorem: FTWF in extreme case`, `main.tex:807-810`) — for even `k > 1` and
  `r ≤ 1`, `FTWF` is `2 * (k + 1) / k`-competitive against both `OPT[Disc^{C,k}_T]` and
  `OPT[Gen^C_T]` (with zero additive constant).
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### Master Competitive-Ratio and Flush-Count Analysis for `groupRR` -/

section GroupRRMaster

variable {C T : ℝ} {m d k F : ℕ} (hm : 0 < m) (hd : 0 < d) (hkm : m * d = k)

private theorem groupRR_group_value_eq {tx : List ℝ}
    {j f s : ℕ}
    (hset : ∀ i : Fin tx.length, s ≤ i.val → i.val < f →
      ∃ r : Fin d, (groupRRSchedule C F hm hd hkm tx i).settle =
        some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r))
    (hrem : ∀ r : Fin d,
      C / (k : ℝ) - (groupRRState C F hm hd hkm tx f).disc.rem
          (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) =
        ∑ i : Fin tx.length with
          s ≤ i.val ∧ i.val < f ∧
            (groupRRSchedule C F hm hd hkm tx i).settle =
              some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r), tx[i]) :
    ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
        discStepVal tx (groupRRSchedule C F hm hd hkm tx) i =
      ∑ r : Fin d,
        (C / (k : ℝ) - (groupRRState C F hm hd hkm tx f).disc.rem
          (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r)) := by
  classical
  let g : Fin m := ⟨j % m, Nat.mod_lt _ hm⟩
  have hpart : (Finset.univ.filter fun i : Fin tx.length => s ≤ i.val ∧ i.val < f) =
      Finset.univ.biUnion (fun r : Fin d =>
        Finset.univ.filter fun i : Fin tx.length =>
          s ≤ i.val ∧ i.val < f ∧
            (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hset i h1 h2 with ⟨r, hr⟩
      exact ⟨r, h1, h2, hr⟩
    · rintro ⟨_, h1, h2, _⟩
      exact ⟨h1, h2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)) : Set (Fin d))
      (fun r : Fin d =>
        Finset.univ.filter fun i : Fin tx.length =>
          s ≤ i.val ∧ i.val < f ∧
            (groupRRSchedule C F hm hd hkm tx i).settle = some (groupWallet hkm g r)) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have heq := h1.2.2.symm.trans h2.2.2
    simp only [Option.some.injEq] at heq
    exact hne (groupWallet_inj hkm hd heq).2
  have hval_eq : ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
        discStepVal tx (groupRRSchedule C F hm hd hkm tx) i =
      ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f, tx[i] := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hset i hi.1 hi.2 with ⟨r, hr⟩
    exact discStepVal_of_some hr
  rw [hval_eq, hpart, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro r _
  exact (hrem r).symm

/-- Master competitive-ratio theorem for `groupRR`: if every flushed group settles at least `L`
during its activation interval and `L + C ≤ α * (m * L)` with `1 ≤ α`, then `groupRR` is
`α`-competitive against EVERY valid general schedule (with zero additive constant). -/
theorem groupRR_value_le_general_of_group_lb (hC : 0 < C) (hTck : T ≤ C / (k : ℝ))
    {L α : ℝ} (hα1 : 1 ≤ α) (hratio : L + C ≤ α * ((m : ℝ) * L))
    {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (hgroup_lb : ∀ {j f s : ℕ} (hf : f < tx.length),
      (groupRRState C F hm hd hkm tx f).idx = j →
      (groupRRState C F hm hd hkm tx (f + 1)).idx = j + 1 →
      s ≤ f →
      (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
        ∃ r : Fin d, (groupRRSchedule C F hm hd hkm tx i).settle =
          some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r)) →
      (∀ r : Fin d,
        C / (k : ℝ) - (groupRRState C F hm hd hkm tx f).disc.rem
            (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) =
          ∑ i : Fin tx.length with
            s ≤ i.val ∧ i.val < f ∧
              (groupRRSchedule C F hm hd hkm tx i).settle =
                some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r), tx[i]) →
      firstFitInGroup hkm (groupRRState C F hm hd hkm tx f).disc.rem tx[f]
        ⟨j % m, Nat.mod_lt _ hm⟩ = none →
      (∀ (r : Fin d) (i : ℕ), s ≤ i → i ≤ f →
        (groupRRState C F hm hd hkm tx f).disc.rem
            (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) ≤
          (groupRRState C F hm hd hkm tx i).disc.rem
            (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r)) →
      (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
        ∀ r : Fin d, 0 < r.val →
          (groupRRSchedule C F hm hd hkm tx i).settle =
            some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) →
          firstFitInGroup hkm (groupRRState C F hm hd hkm tx i.val).disc.rem tx[i]
            ⟨j % m, Nat.mod_lt _ hm⟩ = some r) →
      L ≤ ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
        discStepVal tx (groupRRSchedule C F hm hd hkm tx) i)
    {g : GenSchedule tx.length} (hg : ValidGenSchedule C F tx g) :
    genValue tx g ≤ α * discValue tx (groupRRSchedule C F hm hd hkm tx) := by
  classical
  have hprefix : ∀ t : ℕ, t ≤ tx.length →
      (∑ i : Fin tx.length with i.val < t, genStepVal tx g i) ≤
        α * (∑ i : Fin tx.length with i.val < t,
          discStepVal tx (groupRRSchedule C F hm hd hkm tx) i) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htlen
      cases t with
      | zero => simp
      | succ te =>
        have hte : te < tx.length := by omega
        by_cases hset : (groupRRSchedule C F hm hd hkm tx ⟨te, hte⟩).settle = none
        · -- Discarded slot `te`: witness `m` recent flushed groups ending at `f₀, ..., f_{m-1}`
          have hw := groupRR_discard_witness hm hd hkm htx hTck hte hset
          dsimp only at hw
          set N := (groupRRState C F hm hd hkm tx (te + 1)).idx with hN_def
          rcases hw with ⟨hmN, f₀, hf₀_len, hf₀1, hf₀2, hf₀_le, hte_le⟩
          -- For every `r : Fin m`, extract flush time `f_r` and activation start `s_r`
          have hex_r : ∀ r : Fin m, ∃ f s : ℕ,
              f < te + 1 ∧
              (groupRRState C F hm hd hkm tx f).idx = N - m + r.val ∧
              (groupRRState C F hm hd hkm tx (f + 1)).idx = N - m + r.val + 1 ∧
              s ≤ f ∧
              (0 < N - m + r.val → ∀ fp < tx.length,
                (groupRRState C F hm hd hkm tx fp).idx = N - m + r.val - 1 →
                (groupRRState C F hm hd hkm tx (fp + 1)).idx = N - m + r.val → fp ≤ s) ∧
              (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
                ∃ w : Fin d, (groupRRSchedule C F hm hd hkm tx i).settle =
                  some (groupWallet hkm ⟨(N - m + r.val) % m, Nat.mod_lt _ hm⟩ w)) ∧
              L ≤ ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
                discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
            intro r
            have hlt : N - m + r.val < (groupRRState C F hm hd hkm tx (te + 1)).idx := by
              rw [← hN_def]; omega
            rcases groupRR_exists_flush_time (C := C) (F := F) hm hd hkm tx htlen hlt with
              ⟨f, hft, hf1, hf2⟩
            have hflen : f < tx.length := by omega
            have hact := groupRR_activation_interval hm hd hkm htx hTck hflen hf1 hf2
            dsimp only at hact
            rcases hact with ⟨s, hsf, hprev, hset_r, hrem_r, hff_r, hanti_r, hffpos_r⟩
            refine ⟨f, s, hft, hf1, hf2, hsf, hprev, hset_r,
              hgroup_lb hflen hf1 hf2 hsf hset_r hrem_r hff_r hanti_r hffpos_r⟩
          choose fr sr hfr_lt hfr1 hfr2 hsr_le hprev_r hset_r hlb_r using hex_r
          have hf0_eq : fr ⟨0, hm⟩ = f₀ :=
            groupRR_flush_time_unique (C := C) (F := F) hm hd hkm tx
              (by have := hfr_lt ⟨0, hm⟩; omega) hf₀_len
              (by simpa using hfr1 ⟨0, hm⟩) (by simpa using hfr2 ⟨0, hm⟩) hf₀1 hf₀2
          have hfr_mono : ∀ r₁ r₂ : Fin m, r₁.val < r₂.val → fr r₁ < fr r₂ := by
            intro r₁ r₂ hlt
            by_contra hge
            have hle : fr r₂ ≤ fr r₁ := by omega
            have h1lt := hfr_lt r₁
            have hmono := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx hle (by omega)
            have := hfr1 r₁
            have := hfr1 r₂
            omega
          have hchain_le : ∀ r : Fin m, ∀ hr : 0 < r.val,
              fr ⟨r.val - 1, by omega⟩ ≤ sr r := by
            intro r hr
            have hpos : 0 < N - m + r.val := by omega
            have hplt := hfr_lt ⟨r.val - 1, by omega⟩
            apply hprev_r r hpos (fr ⟨r.val - 1, by omega⟩) (by omega)
            · have := hfr1 ⟨r.val - 1, by omega⟩; dsimp only at this; omega
            · have := hfr2 ⟨r.val - 1, by omega⟩; dsimp only at this; omega
          have hchain_all : ∀ r₁ r₂ : Fin m, r₁.val < r₂.val → fr r₁ ≤ sr r₂ := by
            intro r₁ r₂ hlt
            have hr2 : 0 < r₂.val := by omega
            have hstep := hchain_le r₂ hr2
            by_cases heq : r₁.val = r₂.val - 1
            · have hr_eq : r₁ = ⟨r₂.val - 1, by omega⟩ := Fin.ext heq
              rwa [hr_eq]
            · have hlt' : r₁.val < (⟨r₂.val - 1, by omega⟩ : Fin m).val := by dsimp only; omega
              exact (hfr_mono r₁ ⟨r₂.val - 1, by omega⟩ hlt').le.trans hstep
          -- Let `s₀ := sr ⟨0, hm⟩`; clearly `s₀ ≤ f₀ ≤ te < te + 1`
          set s₀ := sr ⟨0, hm⟩
          have hs0_le_f0 : s₀ ≤ f₀ := by rw [← hf0_eq]; exact hsr_le ⟨0, hm⟩
          have hs0_lt : s₀ < te + 1 := by omega
          have hih := ih s₀ hs0_lt (by omega)
          -- Split `[0, te + 1)` into `[0, s₀)` and `[s₀, te + 1)`
          have hsplit : ∀ (val : Fin tx.length → ℝ),
              (∑ i : Fin tx.length with i.val < te + 1, val i) =
                (∑ i : Fin tx.length with i.val < s₀, val i) +
                (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1, val i) := by
            intro val
            rw [← Finset.sum_union]
            · apply Finset.sum_congr _ (fun _ _ => rfl)
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              omega
            · rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
          rw [hsplit (genStepVal tx g), hsplit (discStepVal tx (groupRRSchedule C F hm hd hkm tx))]
          -- Upper bound `g` on `[s₀, te + 1)` by `v₁ + C`, where `v₁ = Alg([s₀, f₀))`
          set v₁ := ∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < f₀,
              discStepVal tx (groupRRSchedule C F hm hd hkm tx) i
          have hv1_lb : L ≤ v₁ := by
            simpa [s₀, v₁, hf0_eq] using hlb_r ⟨0, hm⟩
          have hg_tail : (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1,
                genStepVal tx g i) ≤ v₁ + C := by
            have hsplit2 : (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1,
                  genStepVal tx g i) =
                (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < f₀, genStepVal tx g i) +
                (∑ i : Fin tx.length with f₀ ≤ i.val ∧ i.val ≤ te, genStepVal tx g i) := by
              rw [← Finset.sum_union]
              · apply Finset.sum_congr _ (fun _ _ => rfl)
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                omega
              · rw [Finset.disjoint_left]
                intro i h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                omega
            rw [hsplit2]
            have h1 : (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < f₀, genStepVal tx g i) ≤
                v₁ := by
              apply Finset.sum_le_sum
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have ⟨w, hw⟩ := hset_r ⟨0, hm⟩ i hi.1 (by omega)
              rw [discStepVal_of_some hw]
              exact genStepVal_le_tx htx g i
            have h2 : (∑ i : Fin tx.length with f₀ ≤ i.val ∧ i.val ≤ te, genStepVal tx g i) ≤
                C := by
              have hbound := hg.genValue_interval_le_collateral hC.le (a := f₀) (b := te) hf₀_le
                (by omega)
              rw [genSettledBefore_sub_eq_sum tx g (by omega : f₀ ≤ te + 1)] at hbound
              have heq : (Finset.univ.filter fun i : Fin tx.length => f₀ ≤ i.val ∧ i.val ≤ te) =
                  Finset.univ.filter fun i : Fin tx.length => f₀ ≤ i.val ∧ i.val < te + 1 := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              rw [heq]
              exact hbound
            linarith
          -- Lower bound `Alg` on `[s₀, te + 1)` by `v₁ + (m - 1) * L`
          have halg_tail : v₁ + ((m : ℝ) - 1) * L ≤
              ∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1,
                discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
            let I : Fin m → Finset (Fin tx.length) := fun r =>
              Finset.univ.filter fun i : Fin tx.length => sr r ≤ i.val ∧ i.val < fr r
            have hsub : Finset.univ.biUnion I ⊆
                Finset.univ.filter fun i : Fin tx.length => s₀ ≤ i.val ∧ i.val < te + 1 := by
              intro i hi
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_filter]
                at hi ⊢
              rcases hi with ⟨r, h1, h2⟩
              have hfr_le : fr r < te + 1 := hfr_lt r
              have hs0_r : s₀ ≤ sr r := by
                by_cases hr0 : r.val = 0
                · have : r = ⟨0, hm⟩ := Fin.ext hr0; rw [this]
                · have hlt0 : (⟨0, hm⟩ : Fin m).val < r.val := by dsimp only; omega
                  exact hs0_le_f0.trans (hf0_eq ▸ hchain_all ⟨0, hm⟩ r hlt0)
              omega
            have hdisj :
                Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) I := by
              intro r₁ _ r₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]
              intro i h1 h2
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
              · have := hchain_all r₁ r₂ hlt; omega
              · have := hchain_all r₂ r₁ hgt; omega
            have hge1 : ∑ r : Fin m, ∑ i ∈ I r,
                  discStepVal tx (groupRRSchedule C F hm hd hkm tx) i ≤
                ∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1,
                  discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
              rw [← Finset.sum_biUnion hdisj]
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro i _ _
              exact discStepVal_nonneg htx _ i
            have hsum_lb : v₁ + ((m : ℝ) - 1) * L ≤
                ∑ r : Fin m, ∑ i ∈ I r,
                  discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
              have hsplit_m := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
                (fun r => ∑ i ∈ I r, discStepVal tx (groupRRSchedule C F hm hd hkm tx) i)
                (Finset.mem_univ ⟨0, hm⟩)
              rw [← hsplit_m]
              have h0_eq : ∑ i ∈ I ⟨0, hm⟩,
                  discStepVal tx (groupRRSchedule C F hm hd hkm tx) i = v₁ := by
                simp only [I, s₀, v₁, hf0_eq]
              rw [h0_eq]
              have hrest : ((m : ℝ) - 1) * L ≤
                  ∑ r ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
                    ∑ i ∈ I r, discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
                have hconst : ∑ _r ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), L ≤
                    ∑ r ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
                      ∑ i ∈ I r, discStepVal tx (groupRRSchedule C F hm hd hkm tx) i :=
                  Finset.sum_le_sum fun r _ => hlb_r r
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
                  Nat.cast_one] at hconst
                exact hconst
              linarith
            linarith
          -- Combine `v₁ + C ≤ α * (v₁ + (m - 1) * L)` with `hih`!
          have halg_ineq : v₁ + C ≤ α * (v₁ + ((m : ℝ) - 1) * L) := by
            have hident : α * (v₁ + ((m : ℝ) - 1) * L) - (v₁ + C) =
                (α - 1) * (v₁ - L) + (α * ((m : ℝ) * L) - (L + C)) := by ring
            have h1 : 0 ≤ (α - 1) * (v₁ - L) := mul_nonneg (by linarith) (by linarith)
            linarith
          have hα0 : 0 ≤ α := by linarith
          have htail_cmp : (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1,
                genStepVal tx g i) ≤
              α * (∑ i : Fin tx.length with s₀ ≤ i.val ∧ i.val < te + 1,
                discStepVal tx (groupRRSchedule C F hm hd hkm tx) i) := by
            have := mul_le_mul_of_nonneg_left halg_tail hα0
            linarith
          linarith
        · -- Settled slot `te`: both sides advance by at most `tx[te]` vs `α * tx[te]`
          have hih := ih te (Nat.lt_succ_self te) (by omega)
          have hfilt : (Finset.univ.filter fun i : Fin tx.length => i.val < te + 1) =
              insert ⟨te, hte⟩ (Finset.univ.filter fun i : Fin tx.length => i.val < te) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hdisc_eq : discStepVal tx (groupRRSchedule C F hm hd hkm tx) ⟨te, hte⟩ =
              tx[te] := by
            cases hopt : (groupRRSchedule C F hm hd hkm tx ⟨te, hte⟩).settle with
            | none => exact absurd hopt hset
            | some w => exact discStepVal_of_some hopt
          have hg_le : genStepVal tx g ⟨te, hte⟩ ≤ tx[te] := genStepVal_le_tx htx g ⟨te, hte⟩
          have htx0 : 0 ≤ tx[te] := htx.nonneg_get ⟨te, hte⟩
          rw [hdisc_eq]
          nlinarith
  have htop := hprefix tx.length le_rfl
  have hfilt : (Finset.univ.filter fun i : Fin tx.length => i.val < tx.length) = Finset.univ := by
    ext i; simp
  rw [hfilt] at htop
  rw [genValue_eq_sum, discValue_eq_sum]
  exact htop

/-- Master flush-count upper bound for `groupRR`: if every flushed group settles at least `L ≥ 0`
during its activation interval, then `discFlushes * L ≤ d * discValue`. -/
theorem groupRR_flushes_mul_le_value (hTck : T ≤ C / (k : ℝ)) {L : ℝ}
    {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (hgroup_lb : ∀ {j f s : ℕ} (hf : f < tx.length),
      (groupRRState C F hm hd hkm tx f).idx = j →
      (groupRRState C F hm hd hkm tx (f + 1)).idx = j + 1 →
      s ≤ f →
      (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
        ∃ r : Fin d, (groupRRSchedule C F hm hd hkm tx i).settle =
          some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r)) →
      (∀ r : Fin d,
        C / (k : ℝ) - (groupRRState C F hm hd hkm tx f).disc.rem
            (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) =
          ∑ i : Fin tx.length with
            s ≤ i.val ∧ i.val < f ∧
              (groupRRSchedule C F hm hd hkm tx i).settle =
                some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r), tx[i]) →
      firstFitInGroup hkm (groupRRState C F hm hd hkm tx f).disc.rem tx[f]
        ⟨j % m, Nat.mod_lt _ hm⟩ = none →
      (∀ (r : Fin d) (i : ℕ), s ≤ i → i ≤ f →
        (groupRRState C F hm hd hkm tx f).disc.rem
            (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) ≤
          (groupRRState C F hm hd hkm tx i).disc.rem
            (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r)) →
      (∀ i : Fin tx.length, s ≤ i.val → i.val < f →
        ∀ r : Fin d, 0 < r.val →
          (groupRRSchedule C F hm hd hkm tx i).settle =
            some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) →
          firstFitInGroup hkm (groupRRState C F hm hd hkm tx i.val).disc.rem tx[i]
            ⟨j % m, Nat.mod_lt _ hm⟩ = some r) →
      L ≤ ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
        discStepVal tx (groupRRSchedule C F hm hd hkm tx) i) :
    (discFlushes (groupRRSchedule C F hm hd hkm tx) : ℝ) * L ≤
      (d : ℝ) * discValue tx (groupRRSchedule C F hm hd hkm tx) := by
  classical
  set N := (groupRRState C F hm hd hkm tx tx.length).idx with hN_def
  rw [groupRR_flushes_eq_idx_mul hm hd hkm tx, ← hN_def, Nat.cast_mul]
  have hN_mul : (N : ℝ) * L ≤ discValue tx (groupRRSchedule C F hm hd hkm tx) := by
    have hex_j : ∀ j : Fin N, ∃ f s : ℕ,
        f < tx.length ∧
        (groupRRState C F hm hd hkm tx f).idx = j.val ∧
        (groupRRState C F hm hd hkm tx (f + 1)).idx = j.val + 1 ∧
        s ≤ f ∧
        (0 < j.val → ∀ fp < tx.length,
          (groupRRState C F hm hd hkm tx fp).idx = j.val - 1 →
          (groupRRState C F hm hd hkm tx (fp + 1)).idx = j.val → fp ≤ s) ∧
        L ≤ ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
          discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
      intro j
      rcases groupRR_exists_flush_time (C := C) (F := F) hm hd hkm tx le_rfl j.isLt with
        ⟨f, hf, hf1, hf2⟩
      have hact := groupRR_activation_interval hm hd hkm htx hTck hf hf1 hf2
      dsimp only at hact
      rcases hact with ⟨s, hsf, hprev, hset_j, hrem_j, hff_j, hanti_j, hffpos_j⟩
      exact ⟨f, s, hf, hf1, hf2, hsf, hprev,
        hgroup_lb hf hf1 hf2 hsf hset_j hrem_j hff_j hanti_j hffpos_j⟩
    choose fj sj hfj_lt hfj1 hfj2 hsj_le hprev_j hlb_j using hex_j
    have hfj_mono : ∀ j₁ j₂ : Fin N, j₁.val < j₂.val → fj j₁ < fj j₂ := by
      intro j₁ j₂ hlt
      by_contra hge
      have hle : fj j₂ ≤ fj j₁ := by omega
      have h1lt := hfj_lt j₁
      have hmono := groupRR_idx_mono (C := C) (F := F) hm hd hkm tx hle (by omega)
      have := hfj1 j₁
      have := hfj1 j₂
      omega
    have hchain_all : ∀ j₁ j₂ : Fin N, j₁.val < j₂.val → fj j₁ ≤ sj j₂ := by
      intro j₁ j₂ hlt
      have hj2 : 0 < j₂.val := by omega
      have hstep : fj ⟨j₂.val - 1, by omega⟩ ≤ sj j₂ := by
        apply hprev_j j₂ hj2 (fj ⟨j₂.val - 1, by omega⟩) (hfj_lt _)
        · exact hfj1 ⟨j₂.val - 1, by omega⟩
        · have := hfj2 ⟨j₂.val - 1, by omega⟩; dsimp only at this; omega
      by_cases heq : j₁.val = j₂.val - 1
      · have : j₁ = ⟨j₂.val - 1, by omega⟩ := Fin.ext heq; rwa [this]
      · have hlt' : j₁.val < (⟨j₂.val - 1, by omega⟩ : Fin N).val := by dsimp only; omega
        exact (hfj_mono j₁ ⟨j₂.val - 1, by omega⟩ hlt').le.trans hstep
    let I : Fin N → Finset (Fin tx.length) := fun j =>
      Finset.univ.filter fun i : Fin tx.length => sj j ≤ i.val ∧ i.val < fj j
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) I := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i h1 h2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hchain_all j₁ j₂ hlt; omega
      · have := hchain_all j₂ j₁ hgt; omega
    have hsum1 : (N : ℝ) * L ≤ ∑ j : Fin N, ∑ i ∈ I j,
        discStepVal tx (groupRRSchedule C F hm hd hkm tx) i := by
      have hconst : ∑ _j : Fin N, L ≤ ∑ j : Fin N, ∑ i ∈ I j,
          discStepVal tx (groupRRSchedule C F hm hd hkm tx) i :=
        Finset.sum_le_sum fun j _ => hlb_j j
      simpa using hconst
    have hsum2 : ∑ j : Fin N, ∑ i ∈ I j,
          discStepVal tx (groupRRSchedule C F hm hd hkm tx) i ≤
        discValue tx (groupRRSchedule C F hm hd hkm tx) := by
      rw [← Finset.sum_biUnion hdisj, discValue_eq_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      exact discStepVal_nonneg htx _ i
    linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have := mul_le_mul_of_nonneg_left hN_mul hd0
  linarith

end GroupRRMaster

/-! ### `FlushWhenFull` (`FWF`): Theorem 2, Corollary 1, Optimal `k*`, and Profit Margin -/

/-- The `FlushWhenFull` (`\FWF`) online `k`-wallet policy (`main.tex:630-636`): single wallets
filled in round-robin order, flushing a wallet as soon as an arriving transaction does not fit
and advancing cyclically to the next wallet. -/
noncomputable def flushWhenFullAlg (C : ℝ) (k : ℕ) (hk : 0 < k) (T : ℝ) (F : ℕ) :
    OnlineDiscAlg C k T F :=
  groupRRAlg C hk Nat.zero_lt_one (mul_one k) T F

/-- `FlushWhenFull` executes the single-wallet round-robin schedule. -/
theorem flushWhenFullAlg_run (C : ℝ) (k : ℕ) (hk : 0 < k) (T : ℝ) (F : ℕ) (tx : List ℝ) :
    (flushWhenFullAlg C k hk T F).run tx = groupRRSchedule C F hk Nat.zero_lt_one (mul_one k) tx :=
  groupRRAlg_run C hk Nat.zero_lt_one (mul_one k) T F tx

private theorem fwf_group_lb {C T : ℝ} {k F : ℕ} (hk : 0 < k)
    {tx : List ℝ} (htx : IsValidTxSeq T tx) {j f s : ℕ} (hf : f < tx.length)
    (hset : ∀ i : Fin tx.length, s ≤ i.val → i.val < f →
      ∃ r : Fin 1, (groupRRSchedule C F hk Nat.zero_lt_one (mul_one k) tx i).settle =
        some (groupWallet (mul_one k) ⟨j % k, Nat.mod_lt _ hk⟩ r))
    (hrem : ∀ r : Fin 1,
      C / (k : ℝ) - (groupRRState C F hk Nat.zero_lt_one (mul_one k) tx f).disc.rem
          (groupWallet (mul_one k) ⟨j % k, Nat.mod_lt _ hk⟩ r) =
        ∑ i : Fin tx.length with
          s ≤ i.val ∧ i.val < f ∧
            (groupRRSchedule C F hk Nat.zero_lt_one (mul_one k) tx i).settle =
              some (groupWallet (mul_one k) ⟨j % k, Nat.mod_lt _ hk⟩ r), tx[i])
    (hff : firstFitInGroup (mul_one k)
      (groupRRState C F hk Nat.zero_lt_one (mul_one k) tx f).disc.rem tx[f]
      ⟨j % k, Nat.mod_lt _ hk⟩ = none) :
    C / (k : ℝ) - T ≤ ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
      discStepVal tx (groupRRSchedule C F hk Nat.zero_lt_one (mul_one k) tx) i := by
  rw [groupRR_group_value_eq hk Nat.zero_lt_one (mul_one k) hset hrem]
  simp only [Fin.sum_univ_one]
  have hlt : (groupRRState C F hk Nat.zero_lt_one (mul_one k) tx f).disc.rem
      (groupWallet (mul_one k) ⟨j % k, Nat.mod_lt _ hk⟩ 0) < tx[f] :=
    firstFitInGroup_eq_none_iff.mp hff 0
  have hle : tx[f] ≤ T := htx.le_max_get ⟨f, hf⟩
  linarith

/-- **Corollary 1** (`corollary: FWF is competitive in general model`, `main.tex:840-846`):
Setting `r = k * T / C < 1`, `FlushWhenFull` in the `k`-wallet model achieves competitive ratio
`(k + 1) / (k * (1 - r))` even against `OPT` in the general collateral model `Gen^C_T`, with zero
additive constant. -/
theorem flushWhenFull_competitive_general {C T : ℝ} {k F : ℕ} (hC : 0 < C) (hk : 0 < k)
    (hr : (k : ℝ) * T / C < 1) {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    genOpt C F tx ≤
      (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
        discValue tx ((flushWhenFullAlg C k hk T F).run tx) := by
  cases tx with
  | nil =>
    have hopt0 : genOpt C F [] ≤ 0 :=
      genOpt_le fun g _ => by simp [genValue_eq_sum]
    have halg0 : discValue [] ((flushWhenFullAlg C k hk T F).run []) = 0 := by
      simp [discValue_eq_sum]
    rw [halg0, mul_zero]
    exact hopt0
  | cons x xs =>
    have hT0 : 0 ≤ T := (htx.nonneg_get ⟨0, by simp⟩).trans (htx.le_max_get ⟨0, by simp⟩)
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkT_lt : (k : ℝ) * T < C := (div_lt_one hC).mp hr
    have hTck : T ≤ C / (k : ℝ) := (le_div_iff₀ hkR).mpr (by linarith)
    have hα1 : 1 ≤ ((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C)) := by
      have hden : 0 < (k : ℝ) * (1 - (k : ℝ) * T / C) := mul_pos hkR (by linarith)
      rw [one_le_div hden]
      have hnonneg : 0 ≤ (k : ℝ) * T / C := by positivity
      nlinarith
    have hratio : (C / (k : ℝ) - T) + C ≤
        (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
          ((k : ℝ) * (C / (k : ℝ) - T)) := by
      have hCne : C ≠ 0 := hC.ne'
      have hkne : (k : ℝ) ≠ 0 := hkR.ne'
      have h1r : 1 - (k : ℝ) * T / C ≠ 0 := by linarith
      have heq : (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
          ((k : ℝ) * (C / (k : ℝ) - T)) = C / (k : ℝ) + C := by
        field_simp
        ring
      linarith
    exact genOpt_le fun g hg => by
      rw [flushWhenFullAlg, groupRRAlg_run]
      exact groupRR_value_le_general_of_group_lb hk Nat.zero_lt_one (mul_one k) hC hTck hα1
        hratio htx (fun hf _ _ _ hset hrem hff _ _ => fwf_group_lb hk htx hf hset hrem hff) hg

/-- **Theorem 2** (`theorem: FWF in general case`, `main.tex:638-642`):
For `k > 1` and `r = k * T / C < 1`, `FlushWhenFull` is `(k + 1) / (k * (1 - r))`-competitive in
the `Disc^{C,k}_T` model. -/
theorem flushWhenFull_competitive {C T : ℝ} {k F : ℕ} (hC : 0 < C) (hk : 1 < k)
    (hr : (k : ℝ) * T / C < 1) :
    IsDiscCompetitive (flushWhenFullAlg C k (by omega) T F)
      (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) := by
  rw [isDiscCompetitive_iff]
  refine ⟨0, fun tx htx => ?_⟩
  rw [add_zero]
  exact (discOpt_le_genOpt hC.le (by omega) htx).trans
    (flushWhenFull_competitive_general hC (by omega) hr htx)

/-- Profit-margin / flush-cost competitive bound for `FlushWhenFull` (`main.tex:722-727`):
in the profit model with profit margin `p > 0` and flush cost `τ > 0` satisfying
`k / (C - k * T) < p / τ`, `FlushWhenFull` achieves the value-only competitive ratio inflated by
`(p / τ - k / C) / (p / τ - k / (C - k * T))`. -/
theorem flushWhenFull_profit_competitive {C T p τ : ℝ} {k F : ℕ} (hC : 0 < C) (hk : 0 < k)
    (hτ : 0 < τ) (hr : (k : ℝ) * T / C < 1)
    (hmargin : (k : ℝ) / (C - (k : ℝ) * T) < p / τ) :
    IsDiscProfitCompetitive p τ (flushWhenFullAlg C k hk T F)
      ((((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
        ((p / τ - (k : ℝ) / C) / (p / τ - (k : ℝ) / (C - (k : ℝ) * T)))) := by
  rw [isDiscProfitCompetitive_iff]
  refine ⟨(k : ℝ) * τ, fun tx htx => ?_⟩
  cases tx with
  | nil =>
    have hopt0 : discProfitOpt C k F p τ [] ≤ 0 :=
      discProfitOpt_le fun s _ => by
        simp [discProfit_eq, discValue_eq_sum, discFlushes_eq_sum]
    have halg0 : discProfit p τ [] ((flushWhenFullAlg C k hk T F).run []) = 0 := by
      simp [discProfit_eq, discValue_eq_sum, discFlushes_eq_sum]
    rw [halg0, mul_zero, zero_add]
    have : 0 ≤ (k : ℝ) * τ := by positivity
    linarith
  | cons x xs =>
    have hT0 : 0 ≤ T := (htx.nonneg_get ⟨0, by simp⟩).trans (htx.le_max_get ⟨0, by simp⟩)
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkT_lt : (k : ℝ) * T < C := (div_lt_one hC).mp hr
    have hC_sub : 0 < C - (k : ℝ) * T := by linarith
    have hTck : T ≤ C / (k : ℝ) := (le_div_iff₀ hkR).mpr (by linarith)
    have hden_pos : 0 < p - τ * (k : ℝ) / (C - (k : ℝ) * T) := by
      have h1 : (k : ℝ) / (C - (k : ℝ) * T) * τ < p / τ * τ :=
        mul_lt_mul_of_pos_right hmargin hτ
      have hτne : τ ≠ 0 := hτ.ne'
      rw [div_mul_cancel₀ p hτne] at h1
      have h2 : (k : ℝ) / (C - (k : ℝ) * T) * τ = τ * (k : ℝ) / (C - (k : ℝ) * T) := by ring
      linarith
    have hnum_pos : 0 < p - τ * (k : ℝ) / C := by
      have h1 : τ * (k : ℝ) / C ≤ τ * (k : ℝ) / (C - (k : ℝ) * T) :=
        div_le_div_of_nonneg_left (by positivity) hC_sub (by nlinarith)
      linarith
    apply discProfitOpt_le
    intro s hs
    have hs_ub : discProfit p τ (x :: xs) s ≤
        discValue (x :: xs) s * (p - τ * (k : ℝ) / C) + (k : ℝ) * τ :=
      hs.discProfit_le_value_bound hC hτ.le hk htx
    have hval_cmp : discValue (x :: xs) s ≤
        (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
          discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) :=
      (discValue_le_discOpt hs).trans
        ((discOpt_le_genOpt hC.le hk htx).trans
          (flushWhenFull_competitive_general hC hk hr htx))
    have hfl_mul : (discFlushes ((flushWhenFullAlg C k hk T F).run (x :: xs)) : ℝ) *
        (C / (k : ℝ) - T) ≤
        discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) := by
      rw [flushWhenFullAlg, groupRRAlg_run]
      simpa using groupRR_flushes_mul_le_value hk Nat.zero_lt_one (mul_one k) hTck htx
        (fun hf _ _ _ hset hrem hff _ _ => fwf_group_lb hk htx hf hset hrem hff)
    have hLpos : 0 < C / (k : ℝ) - T := by
      rw [sub_pos, lt_div_iff₀ hkR]; linarith
    have hfl_div : (discFlushes ((flushWhenFullAlg C k hk T F).run (x :: xs)) : ℝ) ≤
        (k : ℝ) * discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) /
          (C - (k : ℝ) * T) := by
      have h1 := (le_div_iff₀ hLpos).mpr hfl_mul
      have h2 : discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) /
            (C / (k : ℝ) - T) =
          (k : ℝ) * discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) /
            (C - (k : ℝ) * T) := by
        have hkne : (k : ℝ) ≠ 0 := hkR.ne'
        have hCsne : C - (k : ℝ) * T ≠ 0 := hC_sub.ne'
        have hLne : C / (k : ℝ) - T ≠ 0 := hLpos.ne'
        field_simp
      linarith
    have hfwf_prof : discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) *
        (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) ≤
        discProfit p τ (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) := by
      rw [discProfit_eq]
      have hmul := mul_le_mul_of_nonneg_left hfl_div hτ.le
      have heq : discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) *
          (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) =
          p * discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) -
            τ * ((k : ℝ) * discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) /
              (C - (k : ℝ) * T)) := by ring
      linarith
    have hratio_eq : (p / τ - (k : ℝ) / C) / (p / τ - (k : ℝ) / (C - (k : ℝ) * T)) =
        (p - τ * (k : ℝ) / C) / (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) := by
      have hτne : τ ≠ 0 := hτ.ne'
      have hCne : C ≠ 0 := hC.ne'
      have hCsne : C - (k : ℝ) * T ≠ 0 := hC_sub.ne'
      have hd1 : p - τ * (k : ℝ) / (C - (k : ℝ) * T) ≠ 0 := hden_pos.ne'
      have hd2 : p / τ - (k : ℝ) / (C - (k : ℝ) * T) ≠ 0 := by linarith
      field_simp
    rw [hratio_eq]
    have hα_nonneg : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C)) := by
      have h1 : 0 < 1 - (k : ℝ) * T / C := by linarith
      positivity
    have hchain : discValue (x :: xs) s * (p - τ * (k : ℝ) / C) ≤
        (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
          ((p - τ * (k : ℝ) / C) / (p - τ * (k : ℝ) / (C - (k : ℝ) * T))) *
          discProfit p τ (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) := by
      have h1 := mul_le_mul_of_nonneg_right hval_cmp hnum_pos.le
      have h2 : discValue (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) ≤
          discProfit p τ (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) /
            (p - τ * (k : ℝ) / (C - (k : ℝ) * T)) :=
        (le_div_iff₀ hden_pos).mpr hfwf_prof
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα_nonneg hnum_pos.le)
      have h4 : (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
          (p - τ * (k : ℝ) / C) *
          (discProfit p τ (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) /
            (p - τ * (k : ℝ) / (C - (k : ℝ) * T))) =
          (((k : ℝ) + 1) / ((k : ℝ) * (1 - (k : ℝ) * T / C))) *
            ((p - τ * (k : ℝ) / C) / (p - τ * (k : ℝ) / (C - (k : ℝ) * T))) *
            discProfit p τ (x :: xs) ((flushWhenFullAlg C k hk T F).run (x :: xs)) := by ring
      linarith
    linarith

/-! ### Optimal Wallet Number (`main.tex:705-720`) -/

/-- The continuous `FlushWhenFull` competitive-ratio function `x ↦ (x + 1) / (x * (1 - x * T / C))`
(`main.tex:709-714`). -/
noncomputable def fwfRatio (C T x : ℝ) : ℝ :=
  (x + 1) / (x * (1 - x * T / C))

/-- The optimal continuous wallet count `k* = √(1 + C / T) - 1` is a stationary point of
`fwfRatio C T` (`main.tex:711-714`). -/
theorem hasDerivAt_fwfRatio_optimal {C T : ℝ} (hC : 0 < C) (hT : 0 < T) :
    HasDerivAt (fwfRatio C T) 0 (Real.sqrt (1 + C / T) - 1) := by
  set s := Real.sqrt (1 + C / T)
  have h1CT : 1 < 1 + C / T := by
    have : 0 < C / T := div_pos hC hT
    linarith
  have hs_gt1 : 1 < s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) h1CT
  have hs_sq : s ^ 2 = 1 + C / T := Real.sq_sqrt (by linarith)
  set x := s - 1
  have hx_pos : 0 < x := by linarith
  have hden_ne : x * (1 - x * T / C) ≠ 0 := by
    have hCT : C / T = s ^ 2 - 1 := by linarith
    have hxT : x * T / C < 1 := by
      rw [div_lt_one hC]
      have : x < C / T := by
        rw [hCT]
        nlinarith
      exact (lt_div_iff₀ hT).mp this
    exact mul_ne_zero hx_pos.ne' (by linarith)
  have hu : HasDerivAt (fun y : ℝ => y + 1) 1 x :=
    (hasDerivAt_id x).add_const 1
  have hv_inner : HasDerivAt (fun y : ℝ => 1 - y * T / C) (-(T / C)) x := by
    have h1 : HasDerivAt (fun y : ℝ => y * (T / C)) (1 * (T / C)) x :=
      (hasDerivAt_id x).mul_const (T / C)
    have h2 : HasDerivAt (fun y : ℝ => 1 - y * (T / C)) (0 - 1 * (T / C)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub h1
    convert h2 using 1
    · ext y; ring
    · ring
  have hv : HasDerivAt (fun y : ℝ => y * (1 - y * T / C))
      (1 * (1 - x * T / C) + x * (-(T / C))) x :=
    (hasDerivAt_id x).mul hv_inner
  have hq := hu.div hv hden_ne
  have hfun : fwfRatio C T = (fun y : ℝ => y + 1) / (fun y : ℝ => y * (1 - y * T / C)) := by
    ext y; rfl
  have hCne : C ≠ 0 := hC.ne'
  have hTne : T ≠ 0 := hT.ne'
  have hnum0 : 1 * (x * (1 - x * T / C)) -
      (x + 1) * (1 * (1 - x * T / C) + x * -(T / C)) = 0 := by
    have hsq : (x + 1) ^ 2 = 1 + C / T := by simp [x, hs_sq]
    have hlin : T * (x + 1) ^ 2 = T + C := by
      calc T * (x + 1) ^ 2 = T * (1 + C / T) := by rw [hsq]
        _ = T + C := by field_simp
    have hfactor : 1 * (x * (1 - x * T / C)) -
        (x + 1) * (1 * (1 - x * T / C) + x * -(T / C)) =
        (T * (x + 1) ^ 2 - (T + C)) / C := by field_simp; ring
    rw [hfactor, hlin, sub_self, zero_div]
  rw [hfun]
  convert hq using 1
  rw [hnum0, zero_div]

/-- Global optimality of `k* = √(1 + C / T) - 1` on `(0, C / T)` (`main.tex:710-715`):
for every `x ∈ (0, C / T)`, `fwfRatio C T (√(1 + C / T) - 1) ≤ fwfRatio C T x`. -/
theorem fwfRatio_optimal_min {C T x : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hx0 : 0 < x) (hxC : x < C / T) :
    fwfRatio C T (Real.sqrt (1 + C / T) - 1) ≤ fwfRatio C T x := by
  set s := Real.sqrt (1 + C / T)
  have hs_gt1 : 1 < s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by have := div_pos hC hT; linarith)
  have hs_sq : s ^ 2 = 1 + C / T := Real.sq_sqrt (by have := div_pos hC hT; linarith)
  have hCT : C / T = s ^ 2 - 1 := by linarith
  have hC_eq : C = T * (s ^ 2 - 1) := by
    have hTne : T ≠ 0 := hT.ne'
    field_simp at hCT ⊢
    linarith
  have hden_x : 0 < x * (1 - x * T / C) := by
    refine mul_pos hx0 ?_
    rw [sub_pos, div_lt_one hC]
    exact (lt_div_iff₀ hT).mp hxC
  have hs1_pos : 0 < s - 1 := by linarith
  have hs0_pos : 0 < s := by linarith
  have hopt_val : fwfRatio C T (s - 1) = (s + 1) / (s - 1) := by
    unfold fwfRatio
    rw [hC_eq]
    have hTne : T ≠ 0 := hT.ne'
    have hs1ne : s - 1 ≠ 0 := hs1_pos.ne'
    have hsne : s ≠ 0 := hs0_pos.ne'
    have hs2ne : s ^ 2 - 1 ≠ 0 := by nlinarith
    have h1eq : 1 - (s - 1) * T / (T * (s ^ 2 - 1)) = s / (s + 1) := by
      field_simp
      ring
    rw [h1eq]
    field_simp
    ring
  rw [hopt_val]
  unfold fwfRatio
  rw [div_le_div_iff₀ hs1_pos hden_x]
  have hdiff : (x + 1) * (s - 1) - (s + 1) * (x * (1 - x * T / C)) =
      (x - (s - 1)) ^ 2 / (s - 1) := by
    rw [hC_eq]
    have hTne : T ≠ 0 := hT.ne'
    have hs1ne : s - 1 ≠ 0 := hs1_pos.ne'
    have hs2ne : s ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have hsq : 0 ≤ (x - (s - 1)) ^ 2 / (s - 1) := div_nonneg (sq_nonneg _) hs1_pos.le
  linarith

/-- Evaluating `fwfRatio` at the approximate choice `k = √(C / T)` yields
`(√C + √T) / (√C - √T)` (`main.tex:715-720`). -/
theorem fwfRatio_sqrt_eq {C T : ℝ} (hT : 0 < T) (hTC : T < C) :
    fwfRatio C T (Real.sqrt (C / T)) =
      (Real.sqrt C + Real.sqrt T) / (Real.sqrt C - Real.sqrt T) := by
  have hC : 0 < C := by linarith
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hs_lt : Real.sqrt T < Real.sqrt C := Real.sqrt_lt_sqrt hT.le hTC
  have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  unfold fwfRatio
  rw [Real.sqrt_div hC.le]
  have h1 : Real.sqrt C ≠ 0 := hsC.ne'
  have h2 : Real.sqrt T ≠ 0 := hsT.ne'
  have h3 : Real.sqrt C - Real.sqrt T ≠ 0 := by linarith
  have hCne : C ≠ 0 := hC.ne'
  have hden : 1 - Real.sqrt C / Real.sqrt T * T / C =
      (Real.sqrt C - Real.sqrt T) / Real.sqrt C := by
    field_simp
    nlinarith [hsqC, hsqT]
  rw [hden]
  field_simp

/-! ### `FlushTwoWhenFull` (`FTWF`): Theorem 5 (`r ≤ 1`, even `k > 1`) -/

/-- The `FlushTwoWhenFull` (`\FTWF`) online `k`-wallet policy for even `k > 0`
(`main.tex:804-810`): consecutive wallets are paired into `k / 2` groups of size `2`, served in
round-robin order using first-fit within each pair. -/
noncomputable def flushTwoWhenFullAlg (C : ℝ) (k : ℕ) (hk : 0 < k) (heven : Even k) (T : ℝ)
    (F : ℕ) : OnlineDiscAlg C k T F :=
  groupRRAlg C
    (by rcases heven with ⟨m, rfl⟩; omega : 0 < k / 2)
    (by omega : 0 < 2)
    (by rcases heven with ⟨m, rfl⟩; omega : k / 2 * 2 = k)
    T F

private theorem ftwf_group_lb {C T : ℝ} {m k F : ℕ} (hm : 0 < m) (hkm : m * 2 = k)
    (hTck : T ≤ C / (k : ℝ)) {tx : List ℝ} (htx : IsValidTxSeq T tx)
    {j f s : ℕ} (hf : f < tx.length)
    (hset : ∀ i : Fin tx.length, s ≤ i.val → i.val < f →
      ∃ r : Fin 2, (groupRRSchedule C F hm (by omega : 0 < 2) hkm tx i).settle =
        some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r))
    (hrem : ∀ r : Fin 2,
      C / (k : ℝ) - (groupRRState C F hm (by omega : 0 < 2) hkm tx f).disc.rem
          (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) =
        ∑ i : Fin tx.length with
          s ≤ i.val ∧ i.val < f ∧
            (groupRRSchedule C F hm (by omega : 0 < 2) hkm tx i).settle =
              some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r), tx[i])
    (hff : firstFitInGroup hkm
      (groupRRState C F hm (by omega : 0 < 2) hkm tx f).disc.rem tx[f]
      ⟨j % m, Nat.mod_lt _ hm⟩ = none)
    (hanti : ∀ (r : Fin 2) (i : ℕ), s ≤ i → i ≤ f →
      (groupRRState C F hm (by omega : 0 < 2) hkm tx f).disc.rem
          (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) ≤
        (groupRRState C F hm (by omega : 0 < 2) hkm tx i).disc.rem
          (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r))
    (hffpos : ∀ i : Fin tx.length, s ≤ i.val → i.val < f →
      ∀ r : Fin 2, 0 < r.val →
        (groupRRSchedule C F hm (by omega : 0 < 2) hkm tx i).settle =
          some (groupWallet hkm ⟨j % m, Nat.mod_lt _ hm⟩ r) →
        firstFitInGroup hkm (groupRRState C F hm (by omega : 0 < 2) hkm tx i.val).disc.rem tx[i]
          ⟨j % m, Nat.mod_lt _ hm⟩ = some r) :
    C / (k : ℝ) ≤ ∑ i : Fin tx.length with s ≤ i.val ∧ i.val < f,
      discStepVal tx (groupRRSchedule C F hm (by omega : 0 < 2) hkm tx) i := by
  classical
  let g : Fin m := ⟨j % m, Nat.mod_lt _ hm⟩
  rw [groupRR_group_value_eq hm (by omega : 0 < 2) hkm hset hrem, Fin.sum_univ_two]
  let S₁ := Finset.univ.filter fun i : Fin tx.length =>
    s ≤ i.val ∧ i.val < f ∧
      (groupRRSchedule C F hm (by omega : 0 < 2) hkm tx i).settle = some (groupWallet hkm g 1)
  by_cases hne : S₁.Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    have hi₀' : s ≤ i₀.val ∧ i₀.val < f ∧
        (groupRRSchedule C F hm (by omega : 0 < 2) hkm tx i₀).settle =
          some (groupWallet hkm g 1) := by
      simpa [S₁] using hi₀
    have hff_i0 := hffpos i₀ hi₀'.1 hi₀'.2.1 1 (by decide) hi₀'.2.2
    have hlt_0 : (groupRRState C F hm (by omega : 0 < 2) hkm tx i₀.val).disc.rem
        (groupWallet hkm g 0) < tx[i₀] :=
      (firstFitInGroup_eq_some_iff.mp hff_i0).2 0 (by decide)
    have hanti_0 := hanti 0 i₀.val hi₀'.1 hi₀'.2.1.le
    have hv1_ge : tx[i₀] ≤ C / (k : ℝ) -
        (groupRRState C F hm (by omega : 0 < 2) hkm tx f).disc.rem (groupWallet hkm g 1) := by
      rw [hrem 1]
      exact Finset.single_le_sum (f := fun i : Fin tx.length => tx[i])
        (fun i _ => htx.nonneg_get i) hi₀
    linarith
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hrem1 := hrem 1
    change C / (k : ℝ) - (groupRRState C F hm (by omega : 0 < 2) hkm tx f).disc.rem
        (groupWallet hkm g 1) = ∑ i ∈ S₁, tx[i] at hrem1
    rw [hne, Finset.sum_empty] at hrem1
    have hlt1 : (groupRRState C F hm (by omega : 0 < 2) hkm tx f).disc.rem
        (groupWallet hkm g 1) < tx[f] :=
      firstFitInGroup_eq_none_iff.mp hff 1
    have htx_le : tx[f] ≤ C / (k : ℝ) := (htx.le_max_get ⟨f, hf⟩).trans hTck
    linarith

/-- **Theorem 5 (general-model version)** (`theorem: FTWF in extreme case`, `main.tex:807-810`):
For even `k > 1` and `r = k * T / C ≤ 1`, `FlushTwoWhenFull` achieves competitive ratio
`2 * (k + 1) / k` even against `OPT` in the general model `Gen^C_T`, with zero additive
constant. -/
theorem flushTwoWhenFull_extreme_competitive_general {C T : ℝ} {k F : ℕ} (hC : 0 < C)
    (hk : 1 < k) (heven : Even k) (hr : (k : ℝ) * T / C ≤ 1)
    {tx : List ℝ} (htx : IsValidTxSeq T tx) :
    genOpt C F tx ≤
      (2 * ((k : ℝ) + 1) / (k : ℝ)) *
        discValue tx ((flushTwoWhenFullAlg C k (by omega) heven T F).run tx) := by
  have hm : 0 < k / 2 := by rcases heven with ⟨m, rfl⟩; omega
  have hkm : k / 2 * 2 = k := by rcases heven with ⟨m, rfl⟩; omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hTck : T ≤ C / (k : ℝ) := (le_div_iff₀ hkR).mpr (by linarith [(div_le_one hC).mp hr])
  have hα1 : 1 ≤ 2 * ((k : ℝ) + 1) / (k : ℝ) := by
    rw [one_le_div hkR]; linarith
  have hratio : C / (k : ℝ) + C ≤
      (2 * ((k : ℝ) + 1) / (k : ℝ)) * (((k / 2 : ℕ) : ℝ) * (C / (k : ℝ))) := by
    have hm_cast : ((k / 2 : ℕ) : ℝ) * 2 = (k : ℝ) := by exact_mod_cast hkm
    have hkne : (k : ℝ) ≠ 0 := hkR.ne'
    have heq : (2 * ((k : ℝ) + 1) / (k : ℝ)) * (((k / 2 : ℕ) : ℝ) * (C / (k : ℝ))) =
        C / (k : ℝ) + C := by
      have hm_eq : ((k / 2 : ℕ) : ℝ) = (k : ℝ) / 2 := by linarith
      rw [hm_eq]
      field_simp
      ring
    linarith
  exact genOpt_le fun g hg => by
    rw [flushTwoWhenFullAlg, groupRRAlg_run]
    exact groupRR_value_le_general_of_group_lb hm (by omega : 0 < 2) hkm hC hTck hα1 hratio htx
      (fun hf _ _ _ hset hrem hff hanti hffpos =>
        ftwf_group_lb hm hkm hTck htx hf hset hrem hff hanti hffpos) hg

/-- **Theorem 5** (`theorem: FTWF in extreme case`, `main.tex:807-810`):
For even `k > 1` and `r = k * T / C ≤ 1`, `FlushTwoWhenFull` is `2 * (k + 1) / k`-competitive in
the `Disc^{C,k}_T` model. -/
theorem flushTwoWhenFull_extreme_competitive {C T : ℝ} {k F : ℕ} (hC : 0 < C)
    (hk : 1 < k) (heven : Even k) (hr : (k : ℝ) * T / C ≤ 1) :
    IsDiscCompetitive (flushTwoWhenFullAlg C k (by omega) heven T F)
      (2 * ((k : ℝ) + 1) / (k : ℝ)) := by
  rw [isDiscCompetitive_iff]
  refine ⟨0, fun tx htx => ?_⟩
  rw [add_zero]
  exact (discOpt_le_genOpt hC.le (by omega) htx).trans
    (flushTwoWhenFull_extreme_competitive_general hC hk heven hr htx)

end Papers.arxiv_2406_17121

end
