module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.AlmostCover
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.DynKCenter
public import Papers.arxiv_2410_11470.DynKCenterCore
public import Papers.arxiv_2410_11470.SparsifierCore
public import Papers.arxiv_2410_11470.SparsifierMarkov
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_11470.Sparsification
import Papers.arxiv_2410_11470.Sparsifier
import Papers.arxiv_2410_11470.SparsifierApprox

/-!
# Buffered Sparsifier (`app:better rec`)

This module formalizes the `BufferedSparsifier` construction and its approximation, recourse,
and update-time analysis in Appendix C (`app:better rec`, "Improving the Recourse to $8+\epsilon$")
of `arXiv:2410.11470` (building on `LazyUpdates.lean`):

* `bufferedSparsifier_epoch_four_approx` and `bufferedSparsifier_multi_epoch_approx_whp` (Lemma C.2,
  `main.tex` line 845): exact `4`-approximation w.h.p. across all epochs using
  `muCover_lazy_updates` (avoiding the factor-2 loss of internal-center `lem:lazy-updates`);
* `bufferedSparsifier_amortized_recourse_le` (Lemma C.3, `main.tex` line 866): amortized recourse
  `≤ 2 * R_A + 2 / (q - 1) ≤ 2 * R_A + ε` (`8 + ε` for `R_A = 4`, `16 + ε` instantiated with
  `Dynk`'s proved `R_A = 8`);
* `bufferedSparsifier_dynKCenter_guarantee`: combined `20`-approximation w.h.p., `16 + ε`
  expected amortized recourse, and `Õ((k / ε) log Δ)` expected amortized update time with `Dynk`.

## Main results

* `bufferedParam_spec`, `bufferedParam_le`, `epoch_symmDiff_sum_le`
* `buffered_dynKCenter_work_bound`
* `bufferedSparsifier_epoch_four_approx`, `bufferedSparsifier_multi_epoch_approx_whp`
* `bufferedSparsifier_amortized_recourse_le`, `bufferedSparsifier_dynKCenter_guarantee`
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

/-! ### `BufferedSparsifier` Epoch Dynamics, 4-Approximation, Recourse, and Update Time -/

section BufferedSparsifierSection

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- Integer scaling factor `q = max 2 ⌈4 / ε⌉` for `BufferedSparsifier` (Appendix C.1): for every
`0 < ε ≤ 1`, `q ≥ 4` and `2 / (q - 1) ≤ ε`. -/
noncomputable def bufferedParam (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (4 / ε))

omit [MetricSpace V] [LinearOrder V] in
theorem bufferedParam_spec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    4 ≤ bufferedParam ε ∧ 2 / ((bufferedParam ε : ℝ) - 1) ≤ ε := by
  set q := bufferedParam ε
  have h4div : (4 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hceil : (4 / ε : ℝ) ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil (4 / ε)
  have hq_ge_ceil : (Nat.ceil (4 / ε) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast le_max_right 2 (Nat.ceil (4 / ε))
  have hq4_r : (4 : ℝ) ≤ (q : ℝ) := h4div.trans (hceil.trans hq_ge_ceil)
  have hq4 : 4 ≤ q := by exact_mod_cast hq4_r
  have hpos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  refine ⟨hq4, ?_⟩
  rw [div_le_iff₀ hpos]
  have h4le : (4 : ℝ) ≤ ε * (q : ℝ) := by
    have := (div_le_iff₀ hε0).1 (hceil.trans hq_ge_ceil)
    linarith
  linarith

omit [MetricSpace V] [LinearOrder V] in
/-- Upper bound on the integer scaling parameter `q = bufferedParam ε`: for `0 < ε ≤ 1`,
`q ≤ 4 / ε + 1 ≤ 5 / ε` (so `q * k = O(k / ε)`). -/
theorem bufferedParam_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (bufferedParam ε : ℝ) ≤ 4 / ε + 1 ∧ (bufferedParam ε : ℝ) ≤ 5 / ε := by
  set q := bufferedParam ε
  have h4div : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hceil4 : 4 ≤ Nat.ceil (4 / ε) := by exact_mod_cast h4div.trans (Nat.le_ceil _)
  have hq_eq : q = Nat.ceil (4 / ε) := max_eq_right (by omega)
  have hlt : (q : ℝ) < 4 / ε + 1 := by
    rw [hq_eq]
    exact Nat.ceil_lt_add_one (by positivity)
  have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have h5 : (4 : ℝ) / ε + 1 ≤ 5 / ε := by
    rw [show (5 : ℝ) / ε = 4 / ε + 1 / ε by ring]
    linarith
  exact ⟨hlt.le, hlt.le.trans h5⟩

/-- Structural invariant preserved during a lazy epoch of `BufferedSparsifier` (without triggers).
-/
structure BufferedEpochInv (st : SparsifierState V) : Prop where
  oldS_nonempty : ∀ i (hi : i < st.layers.length), (st.layers[i]).oldS.Nonempty
  oldS_sub_oldC : ∀ i (hi : i < st.layers.length), (st.layers[i]).oldS ⊆ (st.layers[i]).oldC
  alive_sub_oldC : ∀ i (hi : i < st.layers.length), (st.layers[i]).aliveOldC ⊆ (st.layers[i]).oldC
  next_sub_curr : ∀ i (hi : i < st.layers.length), st.layerU (i + 1) ⊆ (st.layers[i]).currU
  alive_eq_sdiff : ∀ i (hi : i < st.layers.length),
    (st.layers[i]).aliveOldC = (st.layers[i]).currU \ st.layerU (i + 1)
  rep_outside : ∀ i (hi : i < st.layers.length), ∀ c ∉ (st.layers[i]).oldS,
    (st.layers[i]).rep c = none
  rep_some : ∀ i (hi : i < st.layers.length), ∀ c ∈ (st.layers[i]).oldS, ∀ s',
    (st.layers[i]).rep c = some s' →
      s' ∈ (st.layers[i]).aliveOldC ∧
      (s' = c ∨ s' ∈ layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c)
  rep_none : ∀ i (hi : i < st.layers.length), ∀ c ∈ (st.layers[i]).oldS,
    (st.layers[i]).rep c = none →
      Disjoint (layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c) (st.layers[i]).aliveOldC

theorem BufferedEpochInv.layerU_antitone {st : SparsifierState V}
    (hinv : BufferedEpochInv st) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ st.layers.length) :
    st.layerU j ⊆ st.layerU i := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact Finset.Subset.refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.refl _
    · have hm : m < st.layers.length := by omega
      have hstep : st.layerU (m + 1) ⊆ st.layerU m := by
        rw [st.layerU_of_lt hm]
        exact hinv.next_sub_curr m hm
      exact hstep.trans (ih (by omega) (by omega))

theorem BufferedEpochInv.outputU_subset {st : SparsifierState V}
    (hinv : BufferedEpochInv st) : st.outputU ⊆ st.currV := by
  intro x hx
  rw [← st.layerU_zero]
  rcases (st.mem_outputU_iff x).1 hx with ⟨L, hLm, hxS⟩ | hxTop
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLm
    obtain ⟨c, hcS, hrep⟩ := ((st.layers[i]).mem_currS_iff x).1 hxS
    have hxa : x ∈ (st.layers[i]).aliveOldC := (hinv.rep_some i hi c hcS x hrep).1
    rw [hinv.alive_eq_sdiff i hi] at hxa
    have hxi : x ∈ st.layerU i := by rw [st.layerU_of_lt hi]; exact (Finset.mem_sdiff.1 hxa).1
    exact hinv.layerU_antitone (Nat.zero_le i) (le_of_lt hi) hxi
  · rw [← st.layerU_length] at hxTop
    exact hinv.layerU_antitone (Nat.zero_le _) le_rfl hxTop

/-- Any valid `SparsifierState` satisfies `BufferedEpochInv`. -/
theorem bufferedEpochInv_of_valid {m : ℕ} {st : SparsifierState V} (hv : st.Valid m) :
    BufferedEpochInv st where
  oldS_nonempty i hi := (hv.layer_valid i hi).oldS_nonempty
  oldS_sub_oldC i hi := (hv.layer_valid i hi).oldS_sub_oldC
  alive_sub_oldC i hi := (hv.layer_valid i hi).alive_sub_oldC
  next_sub_curr i hi := (hv.layer_valid i hi).next_sub_curr
  alive_eq_sdiff i hi := (hv.layer_valid i hi).alive_eq_sdiff
  rep_outside i hi := (hv.layer_valid i hi).rep_outside
  rep_some i hi := (hv.layer_valid i hi).rep_some
  rep_none i hi := (hv.layer_valid i hi).rep_none

/-- Snapshot layer radius bound from `Valid` and `AllLayersGood`: every layer satisfies
`cl(oldS, oldC) ≤ μ_m^1(currV)`. -/
theorem valid_allLayersGood_layer_bound {m : ℕ} (hm : 1 ≤ m) {st : SparsifierState V}
    (hv : st.Valid m) (hgood : st.AllLayersGood m) (i : ℕ) (hi : i < st.layers.length) :
    clusterCost (st.layers[i]).oldS (st.layers[i]).oldC ≤ (muCover m 1 st.currV : ℝ≥0∞) := by
  have hlv := hv.layer_valid i hi
  have hcnt := hv.layer_count_lt i hi
  have hsym : 4 * ((st.layers[i]).currU ∆ (st.layers[i]).oldU).card ≤
      (st.layers[i]).currU.card := by
    have hd := hlv.drift; omega
  have hhalf := muCover_half_le_muCover_one_of_symmDiff hm hsym
  have hcurr_sub : (st.layers[i]).currU ⊆ st.currV := by
    rw [← st.layerU_of_lt hi, ← st.layerU_zero]
    exact hv.layerU_antitone (Nat.zero_le i) (le_of_lt hi)
  have hmono := muCover_one_mono hm hcurr_sub
  exact ((st.layers[i]).isGood_iff.1
    ((st.allLayersGood_iff.1 hgood) (st.layers[i]) (List.getElem_mem hi))).trans
    (ENNReal.coe_le_coe.2 (hhalf.trans hmono))

/-- Single lazy update step of `BufferedSparsifier` during an epoch (no layer reconstructions):
inserts add `x` to `topSet` and each `currU`; deletions remove `x` and replace any deleted cluster
representative with the minimum remaining alive point in its cluster. -/
noncomputable def bufferedLazyStep (st : SparsifierState V) (upd : DynamicUpdate V) :
    SparsifierState V := by
  classical
  exact match upd with
  | .insert x =>
    { layers := st.layers.map fun L =>
        { L with
          currU := insert x L.currU
          count := L.count + 1 }
      topSet := insert x st.topSet
      topOld := st.topOld
      topCount := st.topCount + 1 }
  | .delete x =>
    { layers := st.layers.map fun L =>
        let alive' := L.aliveOldC.erase x
        { L with
          currU := L.currU.erase x
          aliveOldC := alive'
          rep := fun c =>
            match L.rep c with
            | some s =>
              if s = x then
                let rem := layerCluster L.oldS L.oldC c ∩ alive'
                match rem.sort (· ≤ ·) with
                | y :: _ => some y
                | [] => none
              else some s
            | none => none
          count := L.count + 1 }
      topSet := st.topSet.erase x
      topOld := st.topOld
      topCount := st.topCount + 1 }

/-- Apply a list of lazy updates during a `BufferedSparsifier` epoch (without reconstructions). -/
noncomputable def bufferedApplyLazy (st : SparsifierState V) (ops : List (DynamicUpdate V)) :
    SparsifierState V :=
  ops.foldl bufferedLazyStep st

theorem bufferedLazyStep_layers_length (st : SparsifierState V) (upd : DynamicUpdate V) :
    (bufferedLazyStep st upd).layers.length = st.layers.length := by
  classical
  cases st; cases upd <;> simp [bufferedLazyStep]

theorem bufferedLazyStep_layerU (st : SparsifierState V) (upd : DynamicUpdate V) (i : ℕ) :
    (bufferedLazyStep st upd).layerU i = applyUpdate (st.layerU i) upd := by
  classical
  by_cases hi : i < st.layers.length
  · have hi' : i < (bufferedLazyStep st upd).layers.length := by
      rw [bufferedLazyStep_layers_length]; exact hi
    rw [(bufferedLazyStep st upd).layerU_of_lt hi', st.layerU_of_lt hi]
    cases upd <;> simp [bufferedLazyStep, applyUpdate_insert, applyUpdate_delete]
  · have hge : st.layers.length ≤ i := Nat.le_of_not_lt hi
    have hge' : (bufferedLazyStep st upd).layers.length ≤ i := by
      rw [bufferedLazyStep_layers_length]; exact hge
    rw [(bufferedLazyStep st upd).layerU_of_ge hge', st.layerU_of_ge hge]
    cases upd <;> simp [bufferedLazyStep, applyUpdate_insert, applyUpdate_delete]

theorem bufferedLazyStep_currV (st : SparsifierState V) (upd : DynamicUpdate V) :
    (bufferedLazyStep st upd).currV = applyUpdate st.currV upd := by
  rw [← SparsifierState.layerU_zero, ← SparsifierState.layerU_zero]
  exact bufferedLazyStep_layerU st upd 0

/-- `bufferedLazyStep` preserves `BufferedEpochInv` under any valid update. -/
theorem bufferedLazyStep_preserves_inv {st : SparsifierState V}
    (hinv : BufferedEpochInv st) {upd : DynamicUpdate V}
    (hvu : ValidUpdate st.currV upd) :
    BufferedEpochInv (bufferedLazyStep st upd) := by
  classical
  cases upd with
  | insert x =>
    have hxV : x ∉ st.currV := (validUpdate_insert_iff _ _).1 hvu
    refine
      { oldS_nonempty := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.oldS_nonempty i hi0
        oldS_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.oldS_sub_oldC i hi0
        alive_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.alive_sub_oldC i hi0
        next_sub_curr := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          rw [bufferedLazyStep_layerU, applyUpdate_insert]
          simpa [bufferedLazyStep] using Finset.insert_subset_insert x (hinv.next_sub_curr i hi0)
        alive_eq_sdiff := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          have hxi : x ∉ (st.layers[i]).currU := fun hm =>
            hxV (st.layerU_zero ▸ hinv.layerU_antitone (Nat.zero_le i) (le_of_lt hi0)
              (st.layerU_of_lt hi0 ▸ hm))
          rw [bufferedLazyStep_layerU, applyUpdate_insert]
          simp only [bufferedLazyStep, List.getElem_map, hinv.alive_eq_sdiff i hi0]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hzC, hzN⟩
            have hzx : z ≠ x := fun heq => hxi (heq ▸ hzC)
            exact ⟨Or.inr hzC, by rintro (rfl | h'); exacts [hzx rfl, hzN h']⟩
          · rintro ⟨rfl | hzC, hzN⟩
            · exact absurd (Or.inl rfl) hzN
            · exact ⟨hzC, fun h' => hzN (Or.inr h')⟩
        rep_outside := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.rep_outside i hi0
        rep_some := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.rep_some i hi0
        rep_none := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.rep_none i hi0 }
  | delete x =>
    refine
      { oldS_nonempty := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.oldS_nonempty i hi0
        oldS_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using hinv.oldS_sub_oldC i hi0
        alive_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simpa [bufferedLazyStep] using
            (Finset.erase_subset x _).trans (hinv.alive_sub_oldC i hi0)
        next_sub_curr := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          rw [bufferedLazyStep_layerU, applyUpdate_delete]
          simpa [bufferedLazyStep] using Finset.erase_subset_erase x (hinv.next_sub_curr i hi0)
        alive_eq_sdiff := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          rw [bufferedLazyStep_layerU, applyUpdate_delete]
          simp only [bufferedLazyStep, List.getElem_map, hinv.alive_eq_sdiff i hi0]
          ext z
          simp only [Finset.mem_erase, Finset.mem_sdiff]
          tauto
        rep_outside := fun i hi c hc => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simp only [bufferedLazyStep, List.getElem_map] at hc ⊢
          rw [hinv.rep_outside i hi0 c hc]
        rep_some := fun i hi c hc s' hrep => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simp only [bufferedLazyStep, List.getElem_map] at hc hrep ⊢
          cases hro : (st.layers[i]).rep c with
          | none => simp [hro] at hrep
          | some s =>
            simp only [hro] at hrep
            by_cases hsx : s = x
            · simp only [hsx, ↓reduceIte] at hrep
              set rem := layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c ∩
                (st.layers[i]).aliveOldC.erase x
              cases hsort : rem.sort (· ≤ ·) with
              | nil => simp [hsort] at hrep
              | cons y ys =>
                simp only [hsort, Option.some.injEq] at hrep
                subst hrep
                have hy : y ∈ rem := (Finset.mem_sort (· ≤ ·)).1 (by rw [hsort]; simp)
                obtain ⟨hycl, hyal⟩ := Finset.mem_inter.1 hy
                exact ⟨hyal, Or.inr hycl⟩
            · simp only [hsx, ↓reduceIte, Option.some.injEq] at hrep
              subst hrep
              have hspec := hinv.rep_some i hi0 c hc s hro
              exact ⟨Finset.mem_erase.2 ⟨hsx, hspec.1⟩, hspec.2⟩
        rep_none := fun i hi c hc hrep => by
          have hi0 : i < st.layers.length := by simpa [bufferedLazyStep] using hi
          simp only [bufferedLazyStep, List.getElem_map] at hc hrep ⊢
          cases hro : (st.layers[i]).rep c with
          | none =>
            exact (hinv.rep_none i hi0 c hc hro).mono_right (Finset.erase_subset x _)
          | some s =>
            simp only [hro] at hrep
            by_cases hsx : s = x
            · simp only [hsx, ↓reduceIte] at hrep
              set rem := layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c ∩
                (st.layers[i]).aliveOldC.erase x
              cases hsort : rem.sort (· ≤ ·) with
              | nil =>
                have hlen := Finset.length_sort (s := rem) (r := (· ≤ ·))
                rw [hsort, List.length_nil] at hlen
                exact Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 hlen.symm)
              | cons y ys => simp [hsort] at hrep
            · simp [hsx] at hrep }

/-- Every lazy update step of `BufferedSparsifier` causes output recourse at most `2`
(`≤ 1` for insertions, `≤ 2` for deletions). -/
theorem bufferedLazyStep_recourse_le_two {st : SparsifierState V}
    (hinv : BufferedEpochInv st) (upd : DynamicUpdate V) :
    (st.outputU ∆ (bufferedLazyStep st upd).outputU).card ≤ 2 := by
  classical
  cases upd with
  | insert x =>
    have hsub : st.outputU ∆ (bufferedLazyStep st (.insert x)).outputU ⊆ {x} := by
      intro y hy
      have hmem_new : y ∈ (bufferedLazyStep st (.insert x)).outputU ↔ y ∈ st.outputU ∨ y = x := by
        rw [SparsifierState.mem_outputU_iff, SparsifierState.mem_outputU_iff]
        simp only [bufferedLazyStep, List.mem_map, Finset.mem_insert]
        constructor
        · rintro (⟨L', ⟨L, hL, rfl⟩, hyL⟩ | rfl | hyT)
          · have hyS : y ∈ L.currS := by simpa [SparsifierLayer.mem_currS_iff] using hyL
            exact Or.inl (Or.inl ⟨L, hL, hyS⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr hyT)
        · rintro ((⟨L, hL, hyL⟩ | hyT) | rfl)
          · refine Or.inl ⟨_, ⟨L, hL, rfl⟩, ?_⟩
            simpa [SparsifierLayer.mem_currS_iff] using hyL
          · exact Or.inr (Or.inr hyT)
          · exact Or.inr (Or.inl rfl)
      rcases Finset.mem_symmDiff.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (hmem_new.2 (Or.inl h1)) h2
      · rcases hmem_new.1 h1 with h | h
        · exact absurd h h2
        · exact Finset.mem_singleton.2 h
    exact (Finset.card_le_card hsub).trans (by simp : ({x} : Finset V).card ≤ 2)
  | delete x =>
    have hdel_sub : st.outputU \ (bufferedLazyStep st (.delete x)).outputU ⊆ {x} := by
      intro y hy
      obtain ⟨hyOld, hyNotNew⟩ := Finset.mem_sdiff.1 hy
      by_contra hyx
      have hne : y ≠ x := fun h => hyx (Finset.mem_singleton.2 h)
      apply hyNotNew
      rw [SparsifierState.mem_outputU_iff]
      rcases (st.mem_outputU_iff y).1 hyOld with ⟨L, hL, hyS⟩ | hyTop
      · obtain ⟨c, hcS, hrep⟩ := (L.mem_currS_iff y).1 hyS
        refine Or.inl ⟨_, List.mem_map_of_mem hL, ?_⟩
        rw [SparsifierLayer.mem_currS_iff]
        exact ⟨c, hcS, by simp [hrep, hne]⟩
      · exact Or.inr (Finset.mem_erase.2 ⟨hne, hyTop⟩)
    have hadd_le : ((bufferedLazyStep st (.delete x)).outputU \ st.outputU).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      have hgen : ∀ y ∈ (bufferedLazyStep st (.delete x)).outputU \ st.outputU,
          ∃ (i : ℕ) (hi : i < st.layers.length) (c : V),
            c ∈ (st.layers[i]).oldS ∧ (st.layers[i]).rep c = some x ∧
            ((bufferedLazyStep st (.delete x)).layers[i]'(by
              simpa [bufferedLazyStep] using hi)).rep c = some y := by
        intro y hy
        obtain ⟨hyNew, hyNotOld⟩ := Finset.mem_sdiff.1 hy
        rcases ((bufferedLazyStep st (.delete x)).mem_outputU_iff y).1 hyNew with
            ⟨L', hL'm, hyS⟩ | hyTop
        · simp only [bufferedLazyStep, List.mem_map] at hL'm
          obtain ⟨L, hLm, rfl⟩ := hL'm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLm
          obtain ⟨c, hcS, hrep'⟩ := (SparsifierLayer.mem_currS_iff _ y).1 hyS
          have hrep_old : (st.layers[i]).rep c = some x := by
            cases hro : (st.layers[i]).rep c with
            | none => simp [hro] at hrep'
            | some s =>
              by_cases hsx : s = x
              · subst hsx; rfl
              · simp only [hro, hsx, ↓reduceIte, Option.some.injEq] at hrep'
                subst hrep'
                exfalso
                exact hyNotOld ((st.mem_outputU_iff s).2
                  (Or.inl ⟨st.layers[i], List.getElem_mem hi,
                    ((st.layers[i]).mem_currS_iff s).2 ⟨c, hcS, hro⟩⟩))
          exact ⟨i, hi, c, hcS, hrep_old, by simpa [bufferedLazyStep] using hrep'⟩
        · exfalso
          have hyTop' : y ∈ st.topSet.erase x := by simpa [bufferedLazyStep] using hyTop
          exact hyNotOld ((st.mem_outputU_iff y).2 (Or.inr (Finset.mem_of_mem_erase hyTop')))
      obtain ⟨i₁, hi₁, c₁, hc₁S, hrep₁, hnew₁⟩ := hgen y₁ hy₁
      obtain ⟨i₂, hi₂, c₂, hc₂S, hrep₂, hnew₂⟩ := hgen y₂ hy₂
      have hx₁ : x ∈ (st.layers[i₁]).aliveOldC := (hinv.rep_some i₁ hi₁ c₁ hc₁S x hrep₁).1
      have hx₂ : x ∈ (st.layers[i₂]).aliveOldC := (hinv.rep_some i₂ hi₂ c₂ hc₂S x hrep₂).1
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hx_in_next : x ∈ st.layerU (i₁ + 1) := by
            have hxu₂ : x ∈ st.layerU i₂ := by
              rw [st.layerU_of_lt hi₂]
              rw [hinv.alive_eq_sdiff i₂ hi₂] at hx₂
              exact (Finset.mem_sdiff.1 hx₂).1
            exact hinv.layerU_antitone (by omega) (le_of_lt hi₂) hxu₂
          rw [hinv.alive_eq_sdiff i₁ hi₁] at hx₁
          exact (Finset.mem_sdiff.1 hx₁).2 hx_in_next
        · have hx_in_next : x ∈ st.layerU (i₂ + 1) := by
            have hxu₁ : x ∈ st.layerU i₁ := by
              rw [st.layerU_of_lt hi₁]
              rw [hinv.alive_eq_sdiff i₁ hi₁] at hx₁
              exact (Finset.mem_sdiff.1 hx₁).1
            exact hinv.layerU_antitone (by omega) (le_of_lt hi₁) hxu₁
          rw [hinv.alive_eq_sdiff i₂ hi₂] at hx₂
          exact (Finset.mem_sdiff.1 hx₂).2 hx_in_next
      subst hi_eq
      have hc_eq : c₁ = c₂ := by
        have hhome : ∀ c ∈ (st.layers[i₁]).oldS,
            (x = c ∨ x ∈ layerCluster (st.layers[i₁]).oldS (st.layers[i₁]).oldC c) →
            homeCenter (st.layers[i₁]).oldS x = c := by
          intro c hc hcase
          rcases hcase with rfl | hcl
          · exact homeCenter_of_mem hc
          · exact (mem_layerCluster_iff.1 hcl).2
        exact (hhome c₁ hc₁S (hinv.rep_some i₁ hi₁ c₁ hc₁S x hrep₁).2).symm.trans
          (hhome c₂ hc₂S (hinv.rep_some i₁ hi₁ c₂ hc₂S x hrep₂).2)
      subst hc_eq
      exact Option.some.inj (hnew₁.symm.trans hnew₂)
    have hsplit : st.outputU ∆ (bufferedLazyStep st (.delete x)).outputU =
        (st.outputU \ (bufferedLazyStep st (.delete x)).outputU) ∪
        ((bufferedLazyStep st (.delete x)).outputU \ st.outputU) := by
      ext z; simp [Finset.mem_symmDiff]
    rw [hsplit]
    calc ((st.outputU \ (bufferedLazyStep st (.delete x)).outputU) ∪
            ((bufferedLazyStep st (.delete x)).outputU \ st.outputU)).card
        ≤ (st.outputU \ (bufferedLazyStep st (.delete x)).outputU).card +
            ((bufferedLazyStep st (.delete x)).outputU \ st.outputU).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add ((Finset.card_le_card hdel_sub).trans (by simp)) hadd_le
      _ = 2 := by norm_num

private theorem bufferedApplyLazy_layers_length (ops : List (DynamicUpdate V))
    (st : SparsifierState V) :
    (bufferedApplyLazy st ops).layers.length = st.layers.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons u us ih =>
    simpa [bufferedApplyLazy, bufferedLazyStep_layers_length] using ih (bufferedLazyStep st u)

private theorem bufferedApplyLazy_spec (ops : List (DynamicUpdate V)) (st : SparsifierState V)
    (hinv : BufferedEpochInv st) (hvalid : ValidUpdateSeq st.currV ops) :
    (bufferedApplyLazy st ops).currV = spaceAt st.currV ops ops.length ∧
    BufferedEpochInv (bufferedApplyLazy st ops) ∧
    (st.currV ∆ (bufferedApplyLazy st ops).currV).card ≤ ops.length ∧
    (bufferedApplyLazy st ops).layers.length = st.layers.length ∧
    (∀ i (hi : i < st.layers.length),
      ((bufferedApplyLazy st ops).layers[i]'(by
        rw [bufferedApplyLazy_layers_length]; exact hi)).oldS = (st.layers[i]).oldS ∧
      ((bufferedApplyLazy st ops).layers[i]'(by
        rw [bufferedApplyLazy_layers_length]; exact hi)).oldC = (st.layers[i]).oldC) := by
  induction ops generalizing st with
  | nil =>
    simp [bufferedApplyLazy, hinv]
  | cons u us ih =>
    have hvu : ValidUpdate st.currV u := by
      have := hvalid.valid_at (t := 0) (by simp)
      simpa [spaceAt_zero] using this
    have htail : ValidUpdateSeq (applyUpdate st.currV u) us := hvalid.tail
    have hcv1 : (bufferedLazyStep st u).currV = applyUpdate st.currV u :=
      bufferedLazyStep_currV st u
    have hinv1 := bufferedLazyStep_preserves_inv hinv hvu
    have htail' : ValidUpdateSeq (bufferedLazyStep st u).currV us := hcv1 ▸ htail
    obtain ⟨hcv_end, hinv_end, hdiff_end, hlen_end, hold_end⟩ :=
      ih (bufferedLazyStep st u) hinv1 htail'
    have hfold : bufferedApplyLazy st (u :: us) = bufferedApplyLazy (bufferedLazyStep st u) us :=
      rfl
    have hspace : spaceAt st.currV (u :: us) (u :: us).length =
        spaceAt (applyUpdate st.currV u) us us.length :=
      spaceAt_cons st.currV u us us.length
    have hstep1 : (st.currV ∆ (bufferedLazyStep st u).currV).card ≤ 1 := by
      rw [hcv1, card_symmDiff_applyUpdate hvu]
    have htri : (st.currV ∆ (bufferedApplyLazy st (u :: us)).currV).card ≤
        (st.currV ∆ (bufferedLazyStep st u).currV).card +
        ((bufferedLazyStep st u).currV ∆ (bufferedApplyLazy st (u :: us)).currV).card := by
      have hsub : st.currV ∆ (bufferedApplyLazy st (u :: us)).currV ⊆
          (st.currV ∆ (bufferedLazyStep st u).currV) ∪
          ((bufferedLazyStep st u).currV ∆ (bufferedApplyLazy st (u :: us)).currV) := by
        intro z hz
        simp only [Finset.mem_union, Finset.mem_symmDiff] at hz ⊢
        by_cases hm : z ∈ (bufferedLazyStep st u).currV <;> tauto
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    refine ⟨?_, hinv_end, ?_, ?_, ?_⟩
    · rw [hfold, hcv_end, hcv1, hspace]
    · simp only [List.length_cons]
      rw [hfold] at htri ⊢
      omega
    · rw [hfold, hlen_end, bufferedLazyStep_layers_length]
    · intro i hi
      have hi1 : i < (bufferedLazyStep st u).layers.length := by
        rw [bufferedLazyStep_layers_length]; exact hi
      obtain ⟨hS1, hC1⟩ := hold_end i hi1
      have hS0 : ((bufferedLazyStep st u).layers[i]'hi1).oldS = (st.layers[i]).oldS := by
        classical cases u <;> simp [bufferedLazyStep]
      have hC0 : ((bufferedLazyStep st u).layers[i]'hi1).oldC = (st.layers[i]).oldC := by
        classical cases u <;> simp [bufferedLazyStep]
      exact ⟨hS1.trans hS0, hC1.trans hC0⟩

private theorem bufferedApplyLazy_outputU_card_le (ops : List (DynamicUpdate V))
    (st : SparsifierState V) (hinv : BufferedEpochInv st) (hvalid : ValidUpdateSeq st.currV ops) :
    (bufferedApplyLazy st ops).outputU.card ≤ st.outputU.card + 2 * ops.length := by
  induction ops generalizing st with
  | nil => simp [bufferedApplyLazy]
  | cons u us ih =>
    have hvu : ValidUpdate st.currV u := by
      have h0 := hvalid.valid_at (t := 0) (by simp)
      simpa [spaceAt_zero, List.getElem_cons_zero] using h0
    have hinv1 := bufferedLazyStep_preserves_inv hinv hvu
    have htail : ValidUpdateSeq (bufferedLazyStep st u).currV us :=
      (bufferedLazyStep_currV st u) ▸ hvalid.tail
    have hstep := bufferedLazyStep_recourse_le_two hinv u
    have hsub : (bufferedLazyStep st u).outputU ⊆ st.outputU ∪
        (st.outputU ∆ (bufferedLazyStep st u).outputU) := by
      intro z hz; simp only [Finset.mem_union, Finset.mem_symmDiff]; tauto
    have hcard1 : (bufferedLazyStep st u).outputU.card ≤ st.outputU.card + 2 :=
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
    have hih := ih (bufferedLazyStep st u) hinv1 htail
    change (bufferedApplyLazy (bufferedLazyStep st u) us).outputU.card ≤
      st.outputU.card + 2 * (us.length + 1)
    omega

/-- **Lemma (Appendix C.2, `main.tex` line 845 — single-epoch deterministic core)**: starting from
any valid, good `Sparsifier(q*k)` snapshot `st⁰` on `V⁰ = st⁰.currV`, after any valid sequence
`ops` of `i ≤ (q - 1) * k` lazy updates (without reconstructions), the buffered output `U'`
satisfies `U' ⊆ V'` and `cl(U', V') ≤ 4 * Opt_k(V')`. -/
theorem bufferedSparsifier_epoch_four_approx {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {st₀ : SparsifierState V} (hv₀ : st₀.Valid (q * k)) (hg₀ : st₀.AllLayersGood (q * k))
    {ops : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq st₀.currV ops)
    (hlen : ops.length ≤ (q - 1) * k) :
    let st' := bufferedApplyLazy st₀ ops
    let V' := spaceAt st₀.currV ops ops.length
    st'.outputU ⊆ V' ∧ clusterCost st'.outputU V' ≤ 4 * optKCenter k V' := by
  have hqk : 1 ≤ q * k := Nat.mul_le_mul hq hk
  have hinv₀ := bufferedEpochInv_of_valid hv₀
  obtain ⟨hcv', hinv', hdiff', hlen', hold'⟩ := bufferedApplyLazy_spec ops st₀ hinv₀ hvalid
  set st' := bufferedApplyLazy st₀ ops
  set V' := spaceAt st₀.currV ops ops.length
  have hU_sub : st'.outputU ⊆ V' := hcv' ▸ hinv'.outputU_subset
  have hcost_mu : clusterCost st'.outputU V' ≤ 2 * (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
    rw [← hcv', clusterCost_le_iff]
    intro x hxV
    by_cases hxTop : x ∈ st'.topSet
    · have hxU : x ∈ st'.outputU := (st'.mem_outputU_iff x).2 (Or.inr hxTop)
      exact ((pointDist_le_of_mem hxU).trans (by simp)).trans bot_le
    · have hex_idx : ∃ i < st'.layers.length, x ∈ st'.layerU i ∧ x ∉ st'.layerU (i + 1) := by
        have hx0 : x ∈ st'.layerU 0 := by rwa [st'.layerU_zero]
        have hxL : x ∉ st'.layerU st'.layers.length := by rwa [st'.layerU_length]
        have hstep : ∀ m ≤ st'.layers.length, x ∉ st'.layerU m →
            ∃ i < m, x ∈ st'.layerU i ∧ x ∉ st'.layerU (i + 1) := by
          intro m
          induction m with
          | zero => intro _ h0; exact absurd hx0 h0
          | succ r ih =>
            intro hle hnot
            by_cases hr : x ∈ st'.layerU r
            · exact ⟨r, Nat.lt_succ_self r, hr, hnot⟩
            · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hr
              exact ⟨i, hi.trans (Nat.lt_succ_self r), h1, h2⟩
        exact hstep st'.layers.length le_rfl hxL
      obtain ⟨i, hi, hxi, hxn⟩ := hex_idx
      have hi0 : i < st₀.layers.length := hlen' ▸ hi
      obtain ⟨hS_eq, hC_eq⟩ := hold' i hi0
      have hx_alive : x ∈ (st'.layers[i]).aliveOldC := by
        rw [hinv'.alive_eq_sdiff i hi]
        exact Finset.mem_sdiff.2 ⟨(st'.layerU_of_lt hi) ▸ hxi, hxn⟩
      have hx_oldC : x ∈ (st'.layers[i]).oldC := hinv'.alive_sub_oldC i hi hx_alive
      set c := homeCenter (st'.layers[i]).oldS x
      have hc_spec := homeCenter_mem_and_dist (hinv'.oldS_nonempty i hi) x
      have hcS : c ∈ (st'.layers[i]).oldS := hc_spec.1
      have hx_clust : x ∈ layerCluster (st'.layers[i]).oldS (st'.layers[i]).oldC c :=
        mem_layerCluster_iff.2 ⟨hx_oldC, rfl⟩
      have hrep_ne : (st'.layers[i]).rep c ≠ none := by
        intro hnone
        exact Finset.disjoint_left.1 (hinv'.rep_none i hi c hcS hnone) hx_clust hx_alive
      obtain ⟨s', hs'_eq⟩ := Option.ne_none_iff_exists'.1 hrep_ne
      have hs'_spec := hinv'.rep_some i hi c hcS s' hs'_eq
      have hs'_in_U : s' ∈ st'.outputU :=
        (st'.mem_outputU_iff s').2
          (Or.inl ⟨st'.layers[i], List.getElem_mem hi,
            ((st'.layers[i]).mem_currS_iff s').2 ⟨c, hcS, hs'_eq⟩⟩)
      have hgb : clusterCost (st'.layers[i]).oldS (st'.layers[i]).oldC ≤
          (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
        rw [hS_eq, hC_eq]
        exact valid_allLayersGood_layer_bound hqk hv₀ hg₀ i hi0
      have hdx_c : (nndist x c : ℝ≥0∞) ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
        calc (nndist x c : ℝ≥0∞)
            = pointDist (st'.layers[i]).oldS x := hc_spec.2
          _ ≤ clusterCost (st'.layers[i]).oldS (st'.layers[i]).oldC :=
              pointDist_le_clusterCost hx_oldC
          _ ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := hgb
      have hds'_c : (nndist c s' : ℝ≥0∞) ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
        rcases hs'_spec.2 with rfl | hs'_cl
        · simp
        · obtain ⟨hs'_oldC, hs'_home⟩ := mem_layerCluster_iff.1 hs'_cl
          have hs'_spec2 := homeCenter_mem_and_dist (hinv'.oldS_nonempty i hi) s'
          rw [nndist_comm, ← hs'_home, hs'_spec2.2]
          exact (pointDist_le_clusterCost hs'_oldC).trans hgb
      calc pointDist st'.outputU x
          ≤ (nndist x s' : ℝ≥0∞) := pointDist_le_of_mem hs'_in_U
        _ ≤ ((nndist x c + nndist c s' : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.2 (nndist_triangle x c s')
        _ = (nndist x c : ℝ≥0∞) + (nndist c s' : ℝ≥0∞) := ENNReal.coe_add _ _
        _ ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) + (muCover (q * k) 1 st₀.currV : ℝ≥0∞) :=
            add_le_add hdx_c hds'_c
        _ = 2 * (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := (two_mul _).symm
  have hqk_eq : q * k = k + (q - 1) * k := by
    have : 1 + (q - 1) = q := by omega
    calc q * k = (1 + (q - 1)) * k := by rw [this]
      _ = k + (q - 1) * k := by ring
  have hdiff_V' : (st₀.currV ∆ V').card ≤ (q - 1) * k := by
    rw [← hcv']; exact hdiff'.trans hlen
  have hlazy_mu : (muCover (q * k) 1 st₀.currV : ℝ≥0∞) ≤ 2 * optKCenter k V' := by
    rw [hqk_eq]
    exact muCover_lazy_updates hk hdiff_V'
  refine ⟨hU_sub, ?_⟩
  calc clusterCost st'.outputU V'
      ≤ 2 * (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := hcost_mu
    _ ≤ 2 * (2 * optKCenter k V') := mul_le_mul_of_nonneg_left hlazy_mu bot_le
    _ = 4 * optKCenter k V' := by rw [← mul_assoc]; norm_num

/-- Multi-epoch state of `BufferedSparsifier` at step `t` with epoch length `E = (q - 1) * k`:
snapshots `tr.stateAt b` at the start `b = (t / E) * E` of the current epoch and applies the
`t - b` intervening updates lazily without reconstructions. -/
noncomputable def bufferedSparsifierState (E : ℕ) (tr : SparsifierTrace V)
    (σ : List (DynamicUpdate V)) (t : ℕ) : SparsifierState V :=
  let b := (t / E) * E
  bufferedApplyLazy (tr.stateAt b) ((σ.drop b).take (t - b))

omit [MetricSpace V] in
/-- Updating `spaceAt W₀ σ b` by the slice `(σ.drop b).take m` equals `spaceAt W₀ σ (b + m)`. -/
theorem spaceAt_drop_take (W₀ : Finset V) (σ : List (DynamicUpdate V))
    {b m : ℕ} (hbm : b + m ≤ σ.length) :
    spaceAt (spaceAt W₀ σ b) ((σ.drop b).take m) m = spaceAt W₀ σ (b + m) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hbr : b + r < σ.length := by omega
    have hr_lt : r < ((σ.drop b).take (r + 1)).length := by simp; omega
    have hget : ((σ.drop b).take (r + 1))[r]'hr_lt = σ[b + r]'hbr := by
      simp [List.getElem_take, List.getElem_drop]
    have htake_r : ((σ.drop b).take (r + 1)).take r = (σ.drop b).take r := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ r)]
    have hprev : spaceAt (spaceAt W₀ σ b) ((σ.drop b).take (r + 1)) r =
        spaceAt (spaceAt W₀ σ b) ((σ.drop b).take r) r := by
      have h1 := spaceAt_take (spaceAt W₀ σ b) ((σ.drop b).take (r + 1)) r r
      rw [htake_r, Nat.min_self] at h1
      exact h1.symm
    rw [spaceAt_succ _ _ hr_lt, hprev, hget, ih (by omega), ← Nat.add_assoc, spaceAt_succ W₀ σ hbr]

omit [MetricSpace V] in
/-- Any slice `(σ.drop b).take m` of a valid update sequence is valid starting from
`spaceAt W₀ σ b`. -/
theorem validUpdateSeq_drop_take {W₀ : Finset V} {σ : List (DynamicUpdate V)}
    (hvalid : ValidUpdateSeq W₀ σ) {b m : ℕ} (hbm : b + m ≤ σ.length) :
    ValidUpdateSeq (spaceAt W₀ σ b) ((σ.drop b).take m) := by
  rw [validUpdateSeq_iff]
  intro i hi
  have him : i < m := by
    have hlen : ((σ.drop b).take m).length = m := by simp; omega
    omega
  have hbi : b + i < σ.length := by omega
  have hspace_eq : spaceAt (spaceAt W₀ σ b) ((σ.drop b).take m) i = spaceAt W₀ σ (b + i) := by
    have h1 := spaceAt_take (spaceAt W₀ σ b) (σ.drop b) m i
    rw [Nat.min_eq_left (le_of_lt him)] at h1
    have h2 := spaceAt_take (spaceAt W₀ σ b) (σ.drop b) i i
    rw [Nat.min_self] at h2
    rw [h1, ← h2]
    exact spaceAt_drop_take W₀ σ (by omega)
  have hget : ((σ.drop b).take m)[i]'hi = σ[b + i]'hbi := by
    simp [List.getElem_take, List.getElem_drop]
  rw [hspace_eq, hget]
  exact hvalid.valid_at hbi

private theorem bufferedSparsifierState_step_nonreset {E : ℕ} (hE : 0 < E)
    (tr : SparsifierTrace V) (σ : List (DynamicUpdate V)) {t : ℕ} (ht : t < σ.length)
    (hnot : (t + 1) % E ≠ 0) :
    bufferedSparsifierState E tr σ (t + 1) =
      bufferedLazyStep (bufferedSparsifierState E tr σ t) (σ[t]'ht) := by
  have hdiv : (t + 1) / E = t / E := by
    have h1 := Nat.div_add_mod t E
    have h2 := Nat.div_add_mod (t + 1) E
    have hmod_lt : t % E < E := Nat.mod_lt t hE
    have hmod_ne : t % E ≠ E - 1 := by
      intro heq
      have hmul : (t / E + 1) * E = E * (t / E) + E := by ring
      have : (t + 1) % E = 0 := by
        have ht1 : t + 1 = (t / E + 1) * E := by omega
        rw [ht1, Nat.mul_mod_left]
      exact hnot this
    have hmod_succ : (t + 1) % E = t % E + 1 := by
      have hmod_lt2 : t % E + 1 < E := by omega
      have : t + 1 = E * (t / E) + (t % E + 1) := by omega
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt2]
    nlinarith
  set b := (t / E) * E
  have hb_le : b ≤ t := Nat.div_mul_le_self t E
  have hsub_eq : t + 1 - b = (t - b) + 1 := by omega
  have hr_lt : t - b < (σ.drop b).length := by simp; omega
  have htake : (σ.drop b).take ((t - b) + 1) = (σ.drop b).take (t - b) ++ [σ[t]'ht] := by
    rw [List.take_succ_eq_append_getElem hr_lt]
    have hidx : b + (t - b) = t := by omega
    simp [List.getElem_drop, hidx]
  unfold bufferedSparsifierState
  simp only [hdiv]
  change bufferedApplyLazy (tr.stateAt b) ((σ.drop b).take (t + 1 - b)) =
    bufferedLazyStep (bufferedApplyLazy (tr.stateAt b) ((σ.drop b).take (t - b))) (σ[t]'ht)
  rw [hsub_eq, htake]
  simp [bufferedApplyLazy, List.foldl_append]

/-- **Lemma (Appendix C.2, `main.tex` line 845 — multi-epoch w.h.p.)**: running
`BufferedSparsifier` over `runSparsifierPMF (q * k)` with epoch length `E = (q - 1) * k`
maintains a `4`-approximate sparsifier `U_t ⊆ V_t` simultaneously across all `t ≤ T` w.h.p.
(failure probability `≤ (T + 1) * natLog43 (q * k) n * (1 - almostCoverSuccessProb)^M`). -/
theorem bufferedSparsifier_multi_epoch_approx_whp {q k M n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hM : 1 ≤ M) {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n) :
    let E := (q - 1) * k
    ((runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length,
        let U := (bufferedSparsifierState E tr σ t).outputU
        U ⊆ spaceAt W₀ σ t ∧
        clusterCost U (spaceAt W₀ σ t) ≤ 4 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤
      (((σ.length + 1) * natLog43 (q * k) n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M := by
  set E := (q - 1) * k
  have hE : 0 < E := Nat.mul_pos (by omega) hk
  have hqk : 1 ≤ q * k := Nat.mul_pos (by omega) hk
  let Ebad : Set (SparsifierTrace V) :=
    {tr | ¬ (∀ t ≤ σ.length,
      let U := (bufferedSparsifierState E tr σ t).outputU
      U ⊆ spaceAt W₀ σ t ∧
      clusterCost U (spaceAt W₀ σ t) ≤ 4 * optKCenter k (spaceAt W₀ σ t))}
  have hle : (runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure Ebad ≤
      (runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure {tr | ¬ TraceAllGood (q * k) tr} := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun tr => ?_
    by_cases h0 : (runSparsifierPMF (q * k) M hM W₀ σ) tr = 0
    · simp [h0]
    · have hsupp : tr ∈ (runSparsifierPMF (q * k) M hM W₀ σ).support :=
        (PMF.mem_support_iff _ tr).2 h0
      have htv := runSparsifierPMF_traceValid hqk hM hvalid hsupp
      by_cases htrE : tr ∈ Ebad
      · have hnotG : tr ∈ {tr | ¬ TraceAllGood (q * k) tr} := by
          intro hG
          apply htrE
          intro t ht
          set b := (t / E) * E
          have hb_le : b ≤ t := Nat.div_mul_le_self t E
          have hb_len : b ≤ σ.length := hb_le.trans ht
          have hrem_lt : t - b < E := by
            have h1 := Nat.div_add_mod t E
            have h2 := Nat.mod_lt t hE
            have hb_eq : b = E * (t / E) := mul_comm _ _
            omega
          obtain ⟨hv_b, hcv_b⟩ := htv.stateAt_valid_and_currV b hb_len
          have hg_b : (tr.stateAt b).AllLayersGood (q * k) :=
            (traceAllGood_iff tr).1 hG b (by rw [htv.steps_len]; exact hb_len)
          have hvalid_sub : ValidUpdateSeq (tr.stateAt b).currV ((σ.drop b).take (t - b)) := by
            rw [hcv_b]
            exact validUpdateSeq_drop_take hvalid (by omega)
          have htake_len : ((σ.drop b).take (t - b)).length = t - b := by
            simp; omega
          have hlen_le : ((σ.drop b).take (t - b)).length ≤ (q - 1) * k := by omega
          have hepoch := bufferedSparsifier_epoch_four_approx (by omega : 1 ≤ q) hk hv_b hg_b
            hvalid_sub hlen_le
          have hV'_eq : spaceAt (tr.stateAt b).currV ((σ.drop b).take (t - b))
              ((σ.drop b).take (t - b)).length = spaceAt W₀ σ t := by
            rw [hcv_b, htake_len, spaceAt_drop_take W₀ σ (by omega)]
            congr 1; omega
          rw [hV'_eq] at hepoch
          exact hepoch
        rw [Set.indicator_of_mem htrE, Set.indicator_of_mem hnotG]
      · rw [Set.indicator_of_notMem htrE, mul_zero]; exact bot_le
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle).trans
    (runSparsifierPMF_not_allGood_prob_le hqk hM hvalid hn)

omit [MetricSpace V] [LinearOrder V] in
/-- Count of epoch-reset indices `t ∈ {0, ..., T - 1}` (`(t + 1) % E = 0`) is at most `T / E`. -/
theorem card_reset_steps_le (T E : ℕ) :
    ((Finset.univ : Finset (Fin T)).filter fun t => (t.1 + 1) % E = 0).card ≤ T / E := by
  let S := (Finset.univ : Finset (Fin T)).filter fun t => (t.1 + 1) % E = 0
  let f : Fin T → ℕ := fun t => (t.1 + 1) / E - 1
  have hmaps : ∀ t ∈ S, f t ∈ Finset.range (T / E) := by
    intro t ht
    have hmod : (t.1 + 1) % E = 0 := (Finset.mem_filter.1 ht).2
    have hdiv_pos : 1 ≤ (t.1 + 1) / E := by
      have := Nat.div_add_mod (t.1 + 1) E
      nlinarith
    have hdiv_le : (t.1 + 1) / E ≤ T / E := Nat.div_le_div_right t.2
    rw [Finset.mem_range]
    dsimp only [f]
    omega
  have hinj : Set.InjOn f (S : Set (Fin T)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hm1 : (t₁.1 + 1) % E = 0 := (Finset.mem_filter.1 ht₁).2
    have hm2 : (t₂.1 + 1) % E = 0 := (Finset.mem_filter.1 ht₂).2
    have hd1 : 1 ≤ (t₁.1 + 1) / E := by have := Nat.div_add_mod (t₁.1 + 1) E; nlinarith
    have hd2 : 1 ≤ (t₂.1 + 1) / E := by have := Nat.div_add_mod (t₂.1 + 1) E; nlinarith
    have hdeq : (t₁.1 + 1) / E = (t₂.1 + 1) / E := by dsimp only [f] at heq; omega
    have h1 := Nat.div_add_mod (t₁.1 + 1) E
    have h2 := Nat.div_add_mod (t₂.1 + 1) E
    exact Fin.ext (by nlinarith)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / E)).card := Finset.card_le_card (Finset.image_subset_iff.2 hmaps)
    _ = T / E := Finset.card_range _

omit [MetricSpace V] in
/-- Generic epoch symmetric-difference bound: if non-reset steps `(t + 1) % E ≠ 0` have output
symmDiff `≤ r` and every state satisfies `outputU.card ≤ m_max`, then the total output symmDiff
across `T` steps is at most `T * r + (T / E) * (2 * m_max)`. -/
theorem epoch_symmDiff_sum_le (stateAt : ℕ → SparsifierState V) {T E r m_max : ℕ}
    (hcard : ∀ t ≤ T, (stateAt t).outputU.card ≤ m_max)
    (hstep : ∀ t < T, (t + 1) % E ≠ 0 →
      ((stateAt t).outputU ∆ (stateAt (t + 1)).outputU).card ≤ r) :
    ∑ t : Fin T, (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) ≤
      (T : ℝ) * (r : ℝ) + ((T / E : ℕ) : ℝ) * (2 * (m_max : ℝ)) := by
  let resets : Finset (Fin T) := Finset.univ.filter fun t => (t.1 + 1) % E = 0
  let nonresets : Finset (Fin T) := Finset.univ.filter fun t => (t.1 + 1) % E ≠ 0
  have hpart : ∑ t : Fin T, (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) =
      (∑ t ∈ nonresets, (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ)) +
      (∑ t ∈ resets, (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin T => (t.1 + 1) % E = 0) _).symm
  have hnr : ∑ t ∈ nonresets,
        (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) ≤
      (T : ℝ) * (r : ℝ) := by
    calc ∑ t ∈ nonresets, (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ)
        ≤ ∑ _t ∈ nonresets, (r : ℝ) := Finset.sum_le_sum fun t ht => by
          exact_mod_cast hstep t.1 t.2 (Finset.mem_filter.1 ht).2
      _ = (nonresets.card : ℝ) * (r : ℝ) := by simp
      _ ≤ (T : ℝ) * (r : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hres : ∑ t ∈ resets,
        (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) ≤
      ((T / E : ℕ) : ℝ) * (2 * (m_max : ℝ)) := by
    have hterm : ∀ t ∈ resets,
        (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) ≤ 2 * (m_max : ℝ) := by
      intro t _
      have hsub : (stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU ⊆
          (stateAt t.1).outputU ∪ (stateAt (t.1 + 1)).outputU := by
        intro z hz; simp only [Finset.mem_symmDiff, Finset.mem_union] at hz ⊢; tauto
      have hc1 := hcard t.1 (le_of_lt t.2)
      have hc2 := hcard (t.1 + 1) t.2
      have hle : ((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card ≤ 2 * m_max :=
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
      exact_mod_cast hle
    calc ∑ t ∈ resets, (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ)
        ≤ ∑ _t ∈ resets, (2 * (m_max : ℝ)) := Finset.sum_le_sum hterm
      _ = (resets.card : ℝ) * (2 * (m_max : ℝ)) := by simp
      _ ≤ ((T / E : ℕ) : ℝ) * (2 * (m_max : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_reset_steps_le T E) (by positivity)
  linarith

/-- Combined expected amortized update-time bound for a buffered sparsifier (`stateAt`) paired
with `Dynk`: sums background `Sparsifier(q * k)` work, lazy-epoch work, and `Dynk` expected step
work across `T = σ.length` updates. -/
theorem buffered_dynKCenter_work_bound (stateAt : ℕ → SparsifierState V)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (dMin dMax : ℝ≥0)
    {q k M n E L_buf r c_const m_max : ℕ}
    (hqk : 1 ≤ q * k)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n)
    {tr : SparsifierTrace V} (htv : TraceValid (q * k) M W₀ σ tr)
    (hL_bound : ∀ t < σ.length, (stateAt t).layers.length ≤ L_buf)
    (hsub : ∀ t ≤ σ.length, (stateAt t).outputU ⊆ updateUniverse W₀ σ)
    (hcard : ∀ t ≤ σ.length, (stateAt t).outputU.card ≤ m_max)
    (hstep : ∀ t < σ.length, (t + 1) % E ≠ 0 →
      ((stateAt t).outputU ∆ (stateAt (t + 1)).outputU).card ≤ r)
    (h2m : 2 * (m_max : ℝ) ≤ (6 * (L_buf : ℝ) + (c_const : ℝ)) * (E : ℝ)) :
    let U_univ := updateUniverse W₀ σ
    let τ := tauOfBounds dMin dMax
    ∑ t : Fin σ.length,
      (((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalWork : ℝ) +
       ((stateAt t.1).lazyWork : ℝ) +
       avgPermTuple U_univ τ (fun π =>
         ((dynKCenterStepWork dMin π (stateAt t.1).outputU (stateAt (t.1 + 1)).outputU
           m_max : ℕ) : ℝ))) ≤
      (σ.length : ℝ) *
        ((2 + 16 * (M : ℝ) * (2 * ((q * k : ℕ) : ℝ) + 1)) *
          (16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))) + 1) +
         2 * ((L_buf : ℝ) + 1) +
         (6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ))) * (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by
  set U_univ := updateUniverse W₀ σ
  set τ := tauOfBounds dMin dMax
  have hwork_S := sparsifier_amortized_work_le hqk htv hn
  have hlazy_sum : ∑ t : Fin σ.length, ((stateAt t.1).lazyWork : ℝ) ≤
      (σ.length : ℝ) * (2 * ((L_buf : ℝ) + 1)) := by
    calc ∑ t : Fin σ.length, ((stateAt t.1).lazyWork : ℝ)
        ≤ ∑ _t : Fin σ.length, (2 * ((L_buf : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hL := hL_bound t.1 t.2
          rw [SparsifierState.lazyWork_eq]
          push_cast
          linarith [show ((stateAt t.1).layers.length : ℝ) ≤ (L_buf : ℝ) from by exact_mod_cast hL]
      _ = (σ.length : ℝ) * (2 * ((L_buf : ℝ) + 1)) := by simp
  have hsym_sum : ∑ t : Fin σ.length,
      (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) ≤
      (σ.length : ℝ) * (6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ))) := by
    have hes := epoch_symmDiff_sum_le stateAt hcard hstep
    have hdiv : ((σ.length / E : ℕ) : ℝ) * (E : ℝ) ≤ (σ.length : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self σ.length E
    have hdiv_nn : (0 : ℝ) ≤ ((σ.length / E : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL6_nn : (0 : ℝ) ≤ 6 * (L_buf : ℝ) + (c_const : ℝ) := by positivity
    nlinarith
  have hdyn_sum : ∑ t : Fin σ.length,
      avgPermTuple U_univ τ (fun π =>
        ((dynKCenterStepWork dMin π
            (stateAt t.1).outputU (stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ)) ≤
      (σ.length : ℝ) *
        ((6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ))) * (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by
    calc ∑ t : Fin σ.length,
          avgPermTuple U_univ τ (fun π =>
            ((dynKCenterStepWork dMin π
                (stateAt t.1).outputU (stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ))
        ≤ ∑ t : Fin σ.length,
            9 * ((m_max : ℝ) + 1) * (τ : ℝ) *
              (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact dynKCenterStepWork_expected_le dMin
            (hsub t.1 (le_of_lt t.2)) (hsub (t.1 + 1) t.2)
            (hcard t.1 (le_of_lt t.2)) (hcard (t.1 + 1) t.2)
      _ = (9 * ((m_max : ℝ) + 1) * (τ : ℝ)) *
            ∑ t : Fin σ.length,
              (((stateAt t.1).outputU ∆ (stateAt (t.1 + 1)).outputU).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (9 * ((m_max : ℝ) + 1) * (τ : ℝ)) *
            ((σ.length : ℝ) * (6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsym_sum (by positivity)
      _ = (σ.length : ℝ) *
            ((6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ))) *
             (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by ring
  have hsplit : ∑ t : Fin σ.length,
      (((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalWork : ℝ) +
       ((stateAt t.1).lazyWork : ℝ) +
       avgPermTuple U_univ τ (fun π =>
         ((dynKCenterStepWork dMin π
             (stateAt t.1).outputU (stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ))) =
      (∑ t : Fin σ.length,
        ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalWork : ℝ)) +
      (∑ t : Fin σ.length, ((stateAt t.1).lazyWork : ℝ)) +
      (∑ t : Fin σ.length, avgPermTuple U_univ τ (fun π =>
        ((dynKCenterStepWork dMin π
            (stateAt t.1).outputU (stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ))) := by
    simp only [Finset.sum_add_distrib]
  dsimp only
  rw [hsplit]
  calc (∑ t : Fin σ.length,
          ((tr.steps[t.1]'(by rw [htv.steps_len]; exact t.2)).totalWork : ℝ)) +
        (∑ t : Fin σ.length, ((stateAt t.1).lazyWork : ℝ)) +
        (∑ t : Fin σ.length, avgPermTuple U_univ τ (fun π =>
          ((dynKCenterStepWork dMin π
              (stateAt t.1).outputU (stateAt (t.1 + 1)).outputU m_max : ℕ) : ℝ)))
      ≤ (σ.length : ℝ) * ((2 + 16 * (M : ℝ) * (2 * ((q * k : ℕ) : ℝ) + 1)) *
            (16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))) + 1)) +
          (σ.length : ℝ) * (2 * ((L_buf : ℝ) + 1)) +
          (σ.length : ℝ) * ((6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ))) *
            (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by linarith
    _ = (σ.length : ℝ) *
          ((2 + 16 * (M : ℝ) * (2 * ((q * k : ℕ) : ℝ) + 1)) *
            (16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))) + 1) +
           2 * ((L_buf : ℝ) + 1) +
           (6 * (L_buf : ℝ) + ((c_const : ℝ) + (r : ℝ))) *
             (9 * ((m_max : ℝ) + 1) * (τ : ℝ))) := by ring

/-- **Lemma (Appendix C.2, `main.tex` line 866 — general amortized recourse bound)**: composing
`BufferedSparsifier` (`E = (q - 1) * k`) with any dynamic `k`-center algorithm whose expected
recourse between active subsets `A, B` satisfies `expRec A B ≤ R_A * |A ∆ B|` and `expRec A B ≤ 2k`
achieves total expected recourse at most `(2 * R_A + 2 / (q - 1)) * T` (`(8 + ε) * T` for
`R_A = 4`, `(16 + ε) * T` for `R_A = 8`, whenever `q = bufferedParam ε` with `0 < ε ≤ 1`). -/
theorem bufferedSparsifier_amortized_recourse_le {q k M : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    {tr : SparsifierTrace V} (htv : TraceValid (q * k) M W₀ σ tr)
    (expRec : Finset V → Finset V → ℝ) (R_A : ℝ) (hRA : 0 ≤ R_A)
    (hstep_rec : ∀ A B : Finset V, expRec A B ≤ R_A * ((A ∆ B).card : ℝ))
    (hreset_rec : ∀ A B : Finset V, expRec A B ≤ 2 * (k : ℝ)) :
    let E := (q - 1) * k
    ∑ t : Fin σ.length,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤
      (2 * R_A + 2 / ((q : ℝ) - 1)) * (σ.length : ℝ) := by
  dsimp only
  set E := (q - 1) * k
  have hE : 0 < E := Nat.mul_pos (by omega) hk
  let resets : Finset (Fin σ.length) := Finset.univ.filter fun t => (t.1 + 1) % E = 0
  let nonresets : Finset (Fin σ.length) := Finset.univ.filter fun t => (t.1 + 1) % E ≠ 0
  have hpart : ∑ t : Fin σ.length,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU =
      (∑ t ∈ nonresets,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU) +
      (∑ t ∈ resets,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin σ.length => (t.1 + 1) % E = 0) _).symm
  rw [hpart]
  -- Bound non-reset steps by `2 * R_A * T`.
  have hnr : ∑ t ∈ nonresets,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤
      2 * R_A * (σ.length : ℝ) := by
    have hterm : ∀ t ∈ nonresets,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤ 2 * R_A := by
      intro t ht
      have hnot : (t.1 + 1) % E ≠ 0 := (Finset.mem_filter.1 ht).2
      have hnext := bufferedSparsifierState_step_nonreset hE tr σ t.2 hnot
      rw [hnext]
      set b := (t.1 / E) * E
      have hb_le : b ≤ t.1 := Nat.div_mul_le_self t.1 E
      have hb_len : b ≤ σ.length := hb_le.trans (le_of_lt t.2)
      obtain ⟨hv_b, hcv_b⟩ := htv.stateAt_valid_and_currV b hb_len
      have hvalid_sub : ValidUpdateSeq (tr.stateAt b).currV ((σ.drop b).take (t.1 - b)) := by
        rw [hcv_b]
        exact validUpdateSeq_drop_take hvalid (by omega)
      have hinv_t : BufferedEpochInv (bufferedSparsifierState E tr σ t.1) :=
        (bufferedApplyLazy_spec ((σ.drop b).take (t.1 - b)) (tr.stateAt b)
          (bufferedEpochInv_of_valid hv_b) hvalid_sub).2.1
      have hrec2 : ((bufferedSparsifierState E tr σ t.1).outputU ∆
          (bufferedLazyStep (bufferedSparsifierState E tr σ t.1) (σ[t.1]'t.2)).outputU).card ≤
          2 :=
        bufferedLazyStep_recourse_le_two hinv_t (σ[t.1]'t.2)
      have hrec2_r : (((bufferedSparsifierState E tr σ t.1).outputU ∆
          (bufferedLazyStep (bufferedSparsifierState E tr σ t.1) (σ[t.1]'t.2)).outputU).card : ℝ) ≤
          2 := by exact_mod_cast hrec2
      exact (hstep_rec _ _).trans (by nlinarith)
    calc ∑ t ∈ nonresets,
            expRec (bufferedSparsifierState E tr σ t.1).outputU
                   (bufferedSparsifierState E tr σ (t.1 + 1)).outputU
        ≤ ∑ _t ∈ nonresets, (2 * R_A) := Finset.sum_le_sum hterm
      _ = (nonresets.card : ℝ) * (2 * R_A) := by simp
      _ ≤ (σ.length : ℝ) * (2 * R_A) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : nonresets.card ≤ (Finset.univ : Finset (Fin σ.length)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          simpa using (Nat.cast_le (α := ℝ)).2 hle
      _ = 2 * R_A * (σ.length : ℝ) := by ring
  -- Bound reset steps by `(T / E) * (2k) ≤ (2 / (q - 1)) * T`.
  have hres : ∑ t ∈ resets,
        expRec (bufferedSparsifierState E tr σ t.1).outputU
               (bufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤
      (2 / ((q : ℝ) - 1)) * (σ.length : ℝ) := by
    have hcard_r : (resets.card : ℝ) ≤ ((σ.length / E : ℕ) : ℝ) := by
      exact_mod_cast card_reset_steps_le σ.length E
    have hdiv_r : ((σ.length / E : ℕ) : ℝ) * (E : ℝ) ≤ (σ.length : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self σ.length E
    have hE_eq : (E : ℝ) = ((q : ℝ) - 1) * (k : ℝ) := by
      dsimp only [E]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hE_pos : (0 : ℝ) < (E : ℝ) := by rw [hE_eq]; positivity
    calc ∑ t ∈ resets,
            expRec (bufferedSparsifierState E tr σ t.1).outputU
                   (bufferedSparsifierState E tr σ (t.1 + 1)).outputU
        ≤ ∑ _t ∈ resets, (2 * (k : ℝ)) := Finset.sum_le_sum fun t _ => hreset_rec _ _
      _ = (resets.card : ℝ) * (2 * (k : ℝ)) := by simp
      _ ≤ ((σ.length / E : ℕ) : ℝ) * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ ≤ (2 / ((q : ℝ) - 1)) * (σ.length : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hq1_pos]
          have h1 : ((σ.length / E : ℕ) : ℝ) * (((q : ℝ) - 1) * (k : ℝ)) ≤ (σ.length : ℝ) := by
            rwa [← hE_eq]
          nlinarith
  linarith

/-- **Appendix C combined guarantee with `Dynk`**: for any `0 < ε ≤ 1`, letting
`q = bufferedParam ε` (`4 ≤ q ≤ 5 / ε`, `2 / (q - 1) ≤ ε`) and epoch length `E = (q - 1) * k`,
composing `BufferedSparsifier` (backed by `runSparsifierPMF (q * k) M hM W₀ σ`) with `Dynk`
achieves:
1. **`20`-approximation w.h.p.** across all `T + 1` steps and all permutation tuples
   simultaneously (failure probability `≤ (T + 1) * natLog43 (q * k) n * (1 - p₀)^M`);
2. **Expected amortized recourse at most `16 + ε`** on every sparsifier trace in the support
   (and `8 + ε` under the general `bufferedSparsifier_amortized_recourse_le` with `R_A = 4`);
3. **Expected amortized update time `Õ((k / ε) log Δ)`** (explicitly `O((k / ε) * (M * log(n/k) +
   log²(n/k) * log Δ))`, hence `O((k / ε) log² n log Δ)` when `M = Θ(log n)`) on every trace. -/
theorem bufferedSparsifier_dynKCenter_guarantee {W₀ : Finset V} {σ : List (DynamicUpdate V)}
    (hvalid : ValidUpdateSeq W₀ σ) {dMin dMax : ℝ≥0}
    (hb : HasBoundedDistances (updateUniverse W₀ σ) dMin dMax)
    {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let q := bufferedParam ε
    let E := (q - 1) * k
    let U_univ := updateUniverse W₀ σ
    let τ := tauOfBounds dMin dMax
    let L_buf := Nat.floor (16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))))
    let m_buf := 2 * (q * k) * L_buf + 39 * (q * k) + 2 * E
    -- (1) 20-approximation simultaneously across all steps w.h.p.
    ((runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U_univ π →
        let S := dynKCenterOutput dMin k π (bufferedSparsifierState E tr σ t).outputU
        S ⊆ spaceAt W₀ σ t ∧ S.card ≤ k ∧
        clusterCost S (spaceAt W₀ σ t) ≤ 20 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤
      (((σ.length + 1) * natLog43 (q * k) n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M ∧
    -- (2) Expected amortized recourse ≤ 16 + ε and (3) expected amortized update time
    -- Õ((k/ε) log Δ) on every sparsifier trace in the support.
    (∀ tr (htr : tr ∈ (runSparsifierPMF (q * k) M hM W₀ σ).support),
      (∑ t : Fin σ.length,
        avgPermTuple U_univ τ (fun π =>
          ((dynKCenterOutput dMin k π (bufferedSparsifierState E tr σ t.1).outputU ∆
            dynKCenterOutput dMin k π (bufferedSparsifierState E tr σ (t.1 + 1)).outputU).card :
              ℝ))) ≤
        (16 + ε) * (σ.length : ℝ) ∧
      (∑ t : Fin σ.length,
        (((tr.steps[t.1]'(by
          have hq1 : 1 ≤ q * k := Nat.mul_pos (lt_of_lt_of_le (by decide) (le_max_left 2 _)) hk
          have htv := runSparsifierPMF_traceValid hq1 hM hvalid htr
          rw [htv.steps_len]; exact t.2)).totalWork : ℝ) +
         ((bufferedSparsifierState E tr σ t.1).lazyWork : ℝ) +
         avgPermTuple U_univ τ (fun π =>
          ((dynKCenterStepWork dMin π
              (bufferedSparsifierState E tr σ t.1).outputU
              (bufferedSparsifierState E tr σ (t.1 + 1)).outputU m_buf : ℕ) : ℝ)))) ≤
        (σ.length : ℝ) *
          ((2 + 16 * (M : ℝ) * (2 * ((q * k : ℕ) : ℝ) + 1)) *
            (16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))) + 1) +
           2 * ((L_buf : ℝ) + 1) +
           (6 * (L_buf : ℝ) + 110) * (9 * ((m_buf : ℝ) + 1) * (τ : ℝ)))) := by
  set q := bufferedParam ε
  set E := (q - 1) * k
  set U_univ := updateUniverse W₀ σ
  set τ := tauOfBounds dMin dMax
  set L_buf := Nat.floor (16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))))
  set m_buf := 2 * (q * k) * L_buf + 39 * (q * k) + 2 * E
  obtain ⟨hq4, hqε⟩ := bufferedParam_spec hε0 hε1
  have hq2 : 2 ≤ q := by omega
  have hqk : 1 ≤ q * k := Nat.mul_pos (by omega) hk
  have hE : 0 < E := Nat.mul_pos (by omega) hk
  have hτ : 1 ≤ τ := le_trans (by norm_num : 1 ≤ 2) (two_le_tauOfBounds dMin dMax)
  have htop : dMax ≤ levelLambda dMin τ := dMax_le_levelLambda_tauOfBounds hb.dMin_pos
  have hbuf_inv : ∀ {tr : SparsifierTrace V},
      TraceValid (q * k) M W₀ σ tr → ∀ t ≤ σ.length,
        (bufferedSparsifierState E tr σ t).outputU ⊆ spaceAt W₀ σ t ∧
        (bufferedSparsifierState E tr σ t).layers.length ≤ L_buf ∧
        (bufferedSparsifierState E tr σ t).outputU.card ≤ m_buf := by
    intro tr htv t ht
    set b := (t / E) * E
    have hb_le : b ≤ t := Nat.div_mul_le_self t E
    have hb_len : b ≤ σ.length := hb_le.trans ht
    obtain ⟨hv_b, hcv_b⟩ := htv.stateAt_valid_and_currV b hb_len
    have hvalid_sub : ValidUpdateSeq (tr.stateAt b).currV ((σ.drop b).take (t - b)) := by
      rw [hcv_b]; exact validUpdateSeq_drop_take hvalid (by omega)
    obtain ⟨hcv_t, hinv_t, _, hlen_t, _⟩ :=
      bufferedApplyLazy_spec ((σ.drop b).take (t - b)) (tr.stateAt b)
        (bufferedEpochInv_of_valid hv_b) hvalid_sub
    have htake_len : ((σ.drop b).take (t - b)).length = t - b := by simp; omega
    have hV'_eq : spaceAt (tr.stateAt b).currV ((σ.drop b).take (t - b))
        ((σ.drop b).take (t - b)).length = spaceAt W₀ σ t := by
      rw [hcv_b, htake_len, spaceAt_drop_take W₀ σ (by omega)]
      congr 1; omega
    have hsub : (bufferedSparsifierState E tr σ t).outputU ⊆ spaceAt W₀ σ t :=
      (hV'_eq ▸ hcv_t) ▸ hinv_t.outputU_subset
    have hsz := sparsifier_size_guarantee hqk hv_b
    have hqk_pos : (0 : ℝ) < ((q * k : ℕ) : ℝ) := Nat.cast_pos.2 hqk
    have hcard_b : (((tr.stateAt b).currV.card : ℝ) / ((q * k : ℕ) : ℝ)) ≤
        ((n : ℝ) / ((q * k : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hqk_pos.le
      rw [hcv_b]; exact_mod_cast hn b hb_len
    have hlog_le : ((tr.stateAt b).layers.length : ℝ) ≤
        16 * Real.log (max 1 ((n : ℝ) / ((q * k : ℕ) : ℝ))) :=
      hsz.2.1.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (max_le_max_left 1 hcard_b)) (by norm_num))
    have hL_le : (tr.stateAt b).layers.length ≤ L_buf := Nat.le_floor hlog_le
    have hcard_lazy := bufferedApplyLazy_outputU_card_le ((σ.drop b).take (t - b)) (tr.stateAt b)
      (bufferedEpochInv_of_valid hv_b) hvalid_sub
    have hrem_lt : t - b < E := by
      have h1 := Nat.div_add_mod t E
      have h2 := Nat.mod_lt t hE
      have hb_eq : b = E * (t / E) := mul_comm _ _
      omega
    have htake_le : ((σ.drop b).take (t - b)).length ≤ t - b := List.length_take_le _ _
    have hcard_m : (bufferedSparsifierState E tr σ t).outputU.card ≤ m_buf := by
      dsimp only [bufferedSparsifierState, m_buf]
      have h1 : (tr.stateAt b).outputU.card ≤ 2 * (q * k) * L_buf + 39 * (q * k) :=
        hsz.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_le) _)
      change (bufferedApplyLazy (tr.stateAt b) ((σ.drop b).take (t - b))).outputU.card ≤
        2 * (q * k) * L_buf + 39 * (q * k) + 2 * E
      omega
    exact ⟨hsub, hlen_t ▸ hL_le, hcard_m⟩
  refine ⟨?_, fun tr htr => ?_⟩
  · -- Part 1: 20-approximation w.h.p. via `black_box_sparsification_approx` (`4 + 2 * 8 = 20`).
    let E20 : Set (SparsifierTrace V) :=
      {tr | ¬ (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U_univ π →
        let S := dynKCenterOutput dMin k π (bufferedSparsifierState E tr σ t).outputU
        S ⊆ spaceAt W₀ σ t ∧ S.card ≤ k ∧
        clusterCost S (spaceAt W₀ σ t) ≤ 20 * optKCenter k (spaceAt W₀ σ t))}
    let E4 : Set (SparsifierTrace V) :=
      {tr | ¬ (∀ t ≤ σ.length,
        let U := (bufferedSparsifierState E tr σ t).outputU
        U ⊆ spaceAt W₀ σ t ∧
        clusterCost U (spaceAt W₀ σ t) ≤ 4 * optKCenter k (spaceAt W₀ σ t))}
    have hle : (runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure E20 ≤
        (runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure E4 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_le_tsum fun tr => ?_
      by_cases h0 : (runSparsifierPMF (q * k) M hM W₀ σ) tr = 0
      · simp [h0]
      · by_cases htrE : tr ∈ E20
        · have htr4 : tr ∈ E4 := by
            intro h4
            apply htrE
            intro t ht π hπ
            obtain ⟨hUt_sub_Vt, h4t⟩ := h4 t ht
            set Ut := (bufferedSparsifierState E tr σ t).outputU
            have hUt_sub_U : Ut ⊆ U_univ :=
              hUt_sub_Vt.trans (subset_updateUniverse_of_step W₀ σ t)
            have hb_Ut : HasBoundedDistances Ut dMin dMax :=
              ⟨hb.dMin_pos, hb.dMin_le_dMax,
               fun x hx y hy hne => hb.dMin_le x (hUt_sub_U hx) y (hUt_sub_U hy) hne,
               fun x hx y hy => hb.le_dMax x (hUt_sub_U hx) y (hUt_sub_U hy)⟩
            have hS_sub_Ut : dynKCenterOutput dMin k π Ut ⊆ Ut :=
              dynKCenterOutput_subset dMin k π Ut
            have hS_card : (dynKCenterOutput dMin k π Ut).card ≤ k :=
              dynKCenterOutput_card_le dMin k π Ut
                ((card_dynMISLevel_top_le_one hb_Ut hτ htop π).trans hk)
            have hS_8 := dynKCenterOutput_eight_approx hUt_sub_U hb_Ut hτ hk htop hπ
            have h20 := black_box_sparsification_approx (αS := 4) (αA := 8) hk hUt_sub_Vt
              (by simpa using h4t) (by simpa using hS_8)
            have h20_eq : ((4 + 2 * 8 : ℝ≥0) : ℝ≥0∞) = (20 : ℝ≥0∞) := by norm_num
            rw [h20_eq] at h20
            exact ⟨hS_sub_Ut.trans hUt_sub_Vt, hS_card, h20⟩
          rw [Set.indicator_of_mem htrE, Set.indicator_of_mem htr4]
        · rw [Set.indicator_of_notMem htrE, mul_zero]; exact bot_le
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle).trans
      (bufferedSparsifier_multi_epoch_approx_whp hq2 hk hM hvalid hn)
  · -- Parts 2 & 3: amortized expected recourse and expected amortized update time on `tr`.
    have htv := runSparsifierPMF_traceValid hqk hM hvalid htr
    let expRec : Finset V → Finset V → ℝ := fun A B =>
      avgPermTuple U_univ τ (fun π =>
        ((dynKCenterOutput dMin k π (A ∩ U_univ) ∆
          dynKCenterOutput dMin k π (B ∩ U_univ)).card : ℝ))
    have hstep_rec : ∀ A B : Finset V, expRec A B ≤ 8 * ((A ∆ B).card : ℝ) := by
      intro A B
      have h1 := dynKCenterOutput_batch_recourse_le (A := A ∩ U_univ) (B := B ∩ U_univ)
        Finset.inter_subset_right Finset.inter_subset_right hb hτ hk htop
      have hsub : (A ∩ U_univ) ∆ (B ∩ U_univ) ⊆ A ∆ B := by
        intro z hz; simp only [Finset.mem_symmDiff, Finset.mem_inter] at hz ⊢; tauto
      exact h1.trans (by
        have : (((A ∩ U_univ) ∆ (B ∩ U_univ)).card : ℝ) ≤ ((A ∆ B).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hsub
        linarith)
    have hreset_rec : ∀ A B : Finset V, expRec A B ≤ 2 * (k : ℝ) := by
      intro A B
      have hbd : ∀ S : Finset V, HasBoundedDistances (S ∩ U_univ) dMin dMax := fun S =>
        ⟨hb.dMin_pos, hb.dMin_le_dMax,
         fun x hx y hy =>
           hb.dMin_le x (Finset.inter_subset_right hx) y (Finset.inter_subset_right hy),
         fun x hx y hy =>
           hb.le_dMax x (Finset.inter_subset_right hx) y (Finset.inter_subset_right hy)⟩
      have hpoint : ∀ π : Fin τ → List V, IsPermTuple U_univ π →
          ((dynKCenterOutput dMin k π (A ∩ U_univ) ∆
            dynKCenterOutput dMin k π (B ∩ U_univ)).card : ℝ) ≤ 2 * (k : ℝ) := by
        intro π _
        have hcA := dynKCenterOutput_card_le dMin k π (A ∩ U_univ)
          ((card_dynMISLevel_top_le_one (hbd A) hτ htop π).trans hk)
        have hcB := dynKCenterOutput_card_le dMin k π (B ∩ U_univ)
          ((card_dynMISLevel_top_le_one (hbd B) hτ htop π).trans hk)
        have hsub : dynKCenterOutput dMin k π (A ∩ U_univ) ∆
            dynKCenterOutput dMin k π (B ∩ U_univ) ⊆
            dynKCenterOutput dMin k π (A ∩ U_univ) ∪
            dynKCenterOutput dMin k π (B ∩ U_univ) := by
          intro z hz; simp only [Finset.mem_symmDiff, Finset.mem_union] at hz ⊢; tauto
        have hle2 : (dynKCenterOutput dMin k π (A ∩ U_univ) ∆
            dynKCenterOutput dMin k π (B ∩ U_univ)).card ≤ 2 * k :=
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
        exact_mod_cast hle2
      exact (avgPermTuple_mono hpoint).trans (by rw [avgPermTuple_const])
    have hmain := bufferedSparsifier_amortized_recourse_le hq2 hk hvalid htv expRec 8 (by norm_num)
      hstep_rec hreset_rec
    have hcongr : ∑ t : Fin σ.length,
          avgPermTuple U_univ τ (fun π =>
            ((dynKCenterOutput dMin k π (bufferedSparsifierState E tr σ t.1).outputU ∆
              dynKCenterOutput dMin k π (bufferedSparsifierState E tr σ (t.1 + 1)).outputU).card :
                ℝ)) =
        ∑ t : Fin σ.length,
          expRec (bufferedSparsifierState E tr σ t.1).outputU
                 (bufferedSparsifierState E tr σ (t.1 + 1)).outputU := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hA : (bufferedSparsifierState E tr σ t.1).outputU ∩ U_univ =
          (bufferedSparsifierState E tr σ t.1).outputU :=
        Finset.inter_eq_left.2
          ((hbuf_inv htv t.1 (le_of_lt t.2)).1.trans (subset_updateUniverse_of_step W₀ σ t.1))
      have hB : (bufferedSparsifierState E tr σ (t.1 + 1)).outputU ∩ U_univ =
          (bufferedSparsifierState E tr σ (t.1 + 1)).outputU :=
        Finset.inter_eq_left.2
          ((hbuf_inv htv (t.1 + 1) t.2).1.trans (subset_updateUniverse_of_step W₀ σ (t.1 + 1)))
      dsimp only [expRec]
      rw [hA, hB]
    refine ⟨?_, ?_⟩
    · rw [hcongr]
      have hlen_nn : (0 : ℝ) ≤ (σ.length : ℝ) := Nat.cast_nonneg _
      exact hmain.trans (by nlinarith)
    · have hE_eq : (E : ℝ) = ((q : ℝ) - 1) * (k : ℝ) := by
        dsimp only [E]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      have hqk_le_E : 3 * ((q : ℝ) * (k : ℝ)) ≤ 4 * (E : ℝ) := by
        have hq_r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
        have hk_r : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        rw [hE_eq]; nlinarith
      have h2m : 2 * (m_buf : ℝ) ≤ (6 * (L_buf : ℝ) + ((108 : ℕ) : ℝ)) * (E : ℝ) := by
        have hL_nn : (0 : ℝ) ≤ (L_buf : ℝ) := Nat.cast_nonneg _
        have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg _
        have hm_eq : (m_buf : ℝ) =
            2 * ((q : ℝ) * (k : ℝ)) * (L_buf : ℝ) + 39 * ((q : ℝ) * (k : ℝ)) + 2 * (E : ℝ) := by
          dsimp only [m_buf]; push_cast; ring
        rw [hm_eq, show ((108 : ℕ) : ℝ) = 108 by norm_num]
        nlinarith
      have hwb := buffered_dynKCenter_work_bound (bufferedSparsifierState E tr σ) dMin dMax
        hqk hn htv (fun t ht => (hbuf_inv htv t (le_of_lt ht)).2.1)
        (fun t ht => (hbuf_inv htv t ht).1.trans (subset_updateUniverse_of_step W₀ σ t))
        (fun t ht => (hbuf_inv htv t ht).2.2)
        (fun t ht hnot => by
          rw [bufferedSparsifierState_step_nonreset hE tr σ ht hnot]
          set b := (t / E) * E
          have hb_le : b ≤ t := Nat.div_mul_le_self t E
          obtain ⟨hv_b, hcv_b⟩ := htv.stateAt_valid_and_currV b (hb_le.trans (le_of_lt ht))
          have hvalid_sub : ValidUpdateSeq (tr.stateAt b).currV ((σ.drop b).take (t - b)) := by
            rw [hcv_b]; exact validUpdateSeq_drop_take hvalid (by omega)
          have hinv_t := (bufferedApplyLazy_spec ((σ.drop b).take (t - b)) (tr.stateAt b)
            (bufferedEpochInv_of_valid hv_b) hvalid_sub).2.1
          exact bufferedLazyStep_recourse_le_two hinv_t (σ[t]'ht))
        h2m
      dsimp only at hwb ⊢
      rwa [show (6 * (L_buf : ℝ) + (((108 : ℕ) : ℝ) + ((2 : ℕ) : ℝ))) = 6 * (L_buf : ℝ) + 110 by
        norm_num] at hwb

end BufferedSparsifierSection

end Papers.arxiv_2410_11470
