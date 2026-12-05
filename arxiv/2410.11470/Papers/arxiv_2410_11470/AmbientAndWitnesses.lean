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
public import Papers.arxiv_2410_11470.BufferedSparsifier
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.DynKCenter
public import Papers.arxiv_2410_11470.DynKCenterCore
public import Papers.arxiv_2410_11470.Sparsification
public import Papers.arxiv_2410_11470.Sparsifier
public import Papers.arxiv_2410_11470.SparsifierApprox
public import Papers.arxiv_2410_11470.SparsifierCore
public import Papers.arxiv_2410_11470.SparsifierMarkov
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ambient-Center Buffered Sparsifier (`Remark`, Appendix C) and Joint Non-Vacuity Witnesses

This module formalizes the ambient-center variant of `BufferedSparsifier` described in the Remark
at the end of Appendix C (`main.tex` lines 881–892), together with non-degenerate joint
non-vacuity witnesses instantiating all headline theorems of `arXiv:2410.11470`:

* **Ambient-center lazy updates (`ambientLazyStep`)**: on deletion of `x`, any active center
  `s' = rep c` is kept open until its entire cluster `layerCluster oldS oldC c ∩ aliveOldC`
  becomes empty. Every lazy insertion or deletion incurs output recourse at most `1`
  (`ambientLazyStep_recourse_le_one`), halving the amortized recourse of `BufferedSparsifier` from
  `2 * R_A + ε` to `R_A + ε` (`4 + ε` for `R_A = 4`, `8 + ε` instantiated with `Dynk`'s proved
  `R_A = 8`).
* **Ambient approximation ratio**: because ambient `U'` is not necessarily a subset of `V'`,
  `Opt_k(U') ≤ 2 * Opt_k(V')` can fail (`ambient_blackbox_twenty_counterexample` shows a 4-point
  space `V'` and ambient `U'` where an `8`-approximate `k`-center solution on `U'` has cost
  `26 * Opt_k(V') > 20 * Opt_k(V')`). Using direct pigeonhole on `Dynk`'s threshold levels, we
  prove `ambient_dynKCenter_approx_of_witness` (`(c₁ + 8 * c₂ + 8)`-approximation), giving
  `44`-approximation w.h.p. over a standard `Sparsifier` snapshot (`c₁ = c₂ = 4`) and
  `26`-approximation when centers are never replaced (`c₁ = c₂ = 2`).
* **Joint non-vacuity witnesses (`headline_theorems_nonvacuous_witness`)**: explicit non-degenerate
  instance on `ℝ` (`W₀ = {0, 2, 5, 9}`, 4 mixed insert/delete updates, `k = 2`, `n = 5`,
  `dMin = 1`, `dMax = 14`) jointly instantiating `theorem_result1`,
  `corollary_guarantee_of_sparsifier`, `theorem_result2`, `bufferedSparsifier_dynKCenter_guarantee`,
  and `ambientBufferedSparsifier_dynKCenter_guarantee`.

## Main results

* `ambientLazyStep_recourse_le_one`: ambient lazy recourse `≤ 1` per update.
* `ambientBufferedSparsifier_amortized_recourse_le`: amortized recourse `≤ (R_A + 2 / (q - 1)) * T`.
* `ambient_dynKCenter_approx_of_witness`: `(c₁ + 8 * c₂ + 8)`-approximation for `Dynk` on ambient
  witnessed sparsifiers (`44`-approx / `26`-approx).
* `ambientBufferedSparsifier_dynKCenter_guarantee`: multi-epoch w.h.p. `44`-approx and `8 + ε`
  amortized expected recourse with `Dynk`.
* `ambient_blackbox_twenty_counterexample`: concrete `ℝ` counterexample to literal black-box
  `20`-approximation when `U ⊈ V`.
* `headline_theorems_nonvacuous_witness`: non-degenerate joint non-vacuity witness for all headline
  theorems.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

/-! ### Section 1: Ambient-Center Buffered Sparsifier (`Remark`, Appendix C lines 881–892) -/

section AmbientBufferedSparsifier

variable {V : Type*} [MetricSpace V] [LinearOrder V]

/-- Structural invariant preserved during an ambient-center lazy epoch: each active center
`s' = rep c` may lie outside `aliveOldC` (in the ambient ground space), but its cluster still
contains at least one live point in `aliveOldC`. -/
structure AmbientEpochInv (st : SparsifierState V) : Prop where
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
      (layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c ∩
        (st.layers[i]).aliveOldC).Nonempty ∧
      (s' = c ∨ s' ∈ layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c)
  rep_none : ∀ i (hi : i < st.layers.length), ∀ c ∈ (st.layers[i]).oldS,
    (st.layers[i]).rep c = none →
      Disjoint (layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c) (st.layers[i]).aliveOldC

theorem AmbientEpochInv.layerU_antitone {st : SparsifierState V}
    (hinv : AmbientEpochInv st) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ st.layers.length) :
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

/-- Every valid `SparsifierState` satisfies `AmbientEpochInv`. -/
theorem ambientEpochInv_of_valid {m : ℕ} {st : SparsifierState V} (hv : st.Valid m) :
    AmbientEpochInv st where
  oldS_nonempty i hi := (hv.layer_valid i hi).oldS_nonempty
  oldS_sub_oldC i hi := (hv.layer_valid i hi).oldS_sub_oldC
  alive_sub_oldC i hi := (hv.layer_valid i hi).alive_sub_oldC
  next_sub_curr i hi := (hv.layer_valid i hi).next_sub_curr
  alive_eq_sdiff i hi := (hv.layer_valid i hi).alive_eq_sdiff
  rep_outside i hi := (hv.layer_valid i hi).rep_outside
  rep_some i hi c hc s' hrep := by
    obtain ⟨hs'_al, hs'_or⟩ := (hv.layer_valid i hi).rep_some c hc s' hrep
    refine ⟨?_, hs'_or⟩
    rcases hs'_or with rfl | hs'_cl
    · exact ⟨s', Finset.mem_inter.2
        ⟨mem_layerCluster_iff.2 ⟨(hv.layer_valid i hi).oldS_sub_oldC hc, homeCenter_of_mem hc⟩,
         hs'_al⟩⟩
    · exact ⟨s', Finset.mem_inter.2 ⟨hs'_cl, hs'_al⟩⟩
  rep_none i hi := (hv.layer_valid i hi).rep_none

/-- Single ambient-center lazy update step (Remark, Appendix C lines 887–888): on deletion of `x`,
an active center `s' = rep c` is kept open until its cluster `layerCluster oldS oldC c ∩ alive'`
becomes empty. -/
noncomputable def ambientLazyStep (st : SparsifierState V) (upd : DynamicUpdate V) :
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
              if (layerCluster L.oldS L.oldC c ∩ alive').Nonempty then some s else none
            | none => none
          count := L.count + 1 }
      topSet := st.topSet.erase x
      topOld := st.topOld
      topCount := st.topCount + 1 }

/-- Apply a list of ambient-center lazy updates without reconstructions. -/
noncomputable def ambientApplyLazy (st : SparsifierState V) (ops : List (DynamicUpdate V)) :
    SparsifierState V :=
  ops.foldl ambientLazyStep st

theorem ambientLazyStep_layers_length (st : SparsifierState V) (upd : DynamicUpdate V) :
    (ambientLazyStep st upd).layers.length = st.layers.length := by
  classical
  cases upd <;> simp [ambientLazyStep]

theorem ambientLazyStep_layerU (st : SparsifierState V) (upd : DynamicUpdate V) (i : ℕ) :
    (ambientLazyStep st upd).layerU i = applyUpdate (st.layerU i) upd := by
  classical
  by_cases hi : i < st.layers.length
  · have hi' : i < (ambientLazyStep st upd).layers.length := by
      rw [ambientLazyStep_layers_length]; exact hi
    rw [(ambientLazyStep st upd).layerU_of_lt hi', st.layerU_of_lt hi]
    cases upd <;> simp [ambientLazyStep, applyUpdate_insert, applyUpdate_delete]
  · have hge : st.layers.length ≤ i := Nat.le_of_not_lt hi
    have hge' : (ambientLazyStep st upd).layers.length ≤ i := by
      rw [ambientLazyStep_layers_length]; exact hge
    rw [(ambientLazyStep st upd).layerU_of_ge hge', st.layerU_of_ge hge]
    cases upd <;> simp [ambientLazyStep, applyUpdate_insert, applyUpdate_delete]

theorem ambientLazyStep_currV (st : SparsifierState V) (upd : DynamicUpdate V) :
    (ambientLazyStep st upd).currV = applyUpdate st.currV upd := by
  rw [← SparsifierState.layerU_zero, ← SparsifierState.layerU_zero]
  exact ambientLazyStep_layerU st upd 0

/-- `ambientLazyStep` preserves `AmbientEpochInv` under any valid update. -/
theorem ambientLazyStep_preserves_inv {st : SparsifierState V}
    (hinv : AmbientEpochInv st) {upd : DynamicUpdate V}
    (hvu : ValidUpdate st.currV upd) :
    AmbientEpochInv (ambientLazyStep st upd) := by
  classical
  cases upd with
  | insert x =>
    have hxV : x ∉ st.currV := (validUpdate_insert_iff _ _).1 hvu
    refine
      { oldS_nonempty := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.oldS_nonempty i hi0
        oldS_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.oldS_sub_oldC i hi0
        alive_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.alive_sub_oldC i hi0
        next_sub_curr := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          rw [ambientLazyStep_layerU, applyUpdate_insert]
          simpa [ambientLazyStep] using Finset.insert_subset_insert x (hinv.next_sub_curr i hi0)
        alive_eq_sdiff := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          have hxi : x ∉ (st.layers[i]).currU := fun hm =>
            hxV (st.layerU_zero ▸ hinv.layerU_antitone (Nat.zero_le i) (le_of_lt hi0)
              (st.layerU_of_lt hi0 ▸ hm))
          rw [ambientLazyStep_layerU, applyUpdate_insert]
          simp only [ambientLazyStep, List.getElem_map, hinv.alive_eq_sdiff i hi0]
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
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.rep_outside i hi0
        rep_some := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.rep_some i hi0
        rep_none := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.rep_none i hi0 }
  | delete x =>
    refine
      { oldS_nonempty := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.oldS_nonempty i hi0
        oldS_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using hinv.oldS_sub_oldC i hi0
        alive_sub_oldC := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simpa [ambientLazyStep] using
            (Finset.erase_subset x _).trans (hinv.alive_sub_oldC i hi0)
        next_sub_curr := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          rw [ambientLazyStep_layerU, applyUpdate_delete]
          simpa [ambientLazyStep] using Finset.erase_subset_erase x (hinv.next_sub_curr i hi0)
        alive_eq_sdiff := fun i hi => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          rw [ambientLazyStep_layerU, applyUpdate_delete]
          simp only [ambientLazyStep, List.getElem_map, hinv.alive_eq_sdiff i hi0]
          ext z
          simp only [Finset.mem_erase, Finset.mem_sdiff]
          tauto
        rep_outside := fun i hi c hc => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simp only [ambientLazyStep, List.getElem_map] at hc ⊢
          rw [hinv.rep_outside i hi0 c hc]
        rep_some := fun i hi c hc s' hrep => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simp only [ambientLazyStep, List.getElem_map] at hc hrep ⊢
          cases hro : (st.layers[i]).rep c with
          | none => simp [hro] at hrep
          | some s =>
            simp only [hro] at hrep
            split_ifs at hrep with hne
            simp only [Option.some.injEq] at hrep
            subst hrep
            exact ⟨hne, (hinv.rep_some i hi0 c hc s hro).2⟩
        rep_none := fun i hi c hc hrep => by
          have hi0 : i < st.layers.length := by simpa [ambientLazyStep] using hi
          simp only [ambientLazyStep, List.getElem_map] at hc hrep ⊢
          cases hro : (st.layers[i]).rep c with
          | none =>
            exact (hinv.rep_none i hi0 c hc hro).mono_right (Finset.erase_subset x _)
          | some s =>
            simp only [hro] at hrep
            split_ifs at hrep with hne
            exact Finset.disjoint_iff_inter_eq_empty.2
              (Finset.not_nonempty_iff_eq_empty.1 hne) }

/-- **Ambient lazy recourse bound (Remark, Appendix C)**: every ambient-center lazy update
(insertion or deletion) changes `outputU` by at most `1` element. -/
theorem ambientLazyStep_recourse_le_one {st : SparsifierState V}
    (hinv : AmbientEpochInv st) (upd : DynamicUpdate V) :
    (st.outputU ∆ (ambientLazyStep st upd).outputU).card ≤ 1 := by
  classical
  cases upd with
  | insert x =>
    have hsub : st.outputU ∆ (ambientLazyStep st (.insert x)).outputU ⊆ {x} := by
      intro y hy
      have hmem_new : y ∈ (ambientLazyStep st (.insert x)).outputU ↔ y ∈ st.outputU ∨ y = x := by
        rw [SparsifierState.mem_outputU_iff, SparsifierState.mem_outputU_iff]
        simp only [ambientLazyStep, List.mem_map, Finset.mem_insert]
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
    exact (Finset.card_le_card hsub).trans (by simp)
  | delete x =>
    -- Deletion never adds any point to `outputU`.
    have hnew_sub : (ambientLazyStep st (.delete x)).outputU ⊆ st.outputU := by
      intro y hy
      rw [SparsifierState.mem_outputU_iff]
      rcases ((ambientLazyStep st (.delete x)).mem_outputU_iff y).1 hy with ⟨L', hL'm, hyS⟩ | hyT
      · simp only [ambientLazyStep, List.mem_map] at hL'm
        obtain ⟨L, hLm, rfl⟩ := hL'm
        obtain ⟨c, hcS, hrep'⟩ := (SparsifierLayer.mem_currS_iff _ y).1 hyS
        cases hro : L.rep c with
        | none => simp [hro] at hrep'
        | some s =>
          simp only [hro] at hrep'
          split_ifs at hrep' with hne
          simp only [Option.some.injEq] at hrep'
          subst hrep'
          exact Or.inl ⟨L, hLm, (L.mem_currS_iff s).2 ⟨c, hcS, hro⟩⟩
      · exact Or.inr (Finset.mem_of_mem_erase (by simpa [ambientLazyStep] using hyT))
    have hsym_eq : st.outputU ∆ (ambientLazyStep st (.delete x)).outputU =
        st.outputU \ (ambientLazyStep st (.delete x)).outputU := by
      ext z
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact h
        · exact absurd (hnew_sub h1) h2
      · exact Or.inl
    rw [hsym_eq, Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    have hdrop : ∀ y ∈ st.outputU \ (ambientLazyStep st (.delete x)).outputU,
        (y = x ∧ x ∈ st.topSet) ∨
        ∃ (i : ℕ) (hi : i < st.layers.length) (c : V),
          c ∈ (st.layers[i]).oldS ∧ (st.layers[i]).rep c = some y ∧
          x ∈ layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c ∩
            (st.layers[i]).aliveOldC := by
      intro y hy
      obtain ⟨hyOld, hyNotNew⟩ := Finset.mem_sdiff.1 hy
      rcases (st.mem_outputU_iff y).1 hyOld with ⟨L, hLm, hyS⟩ | hyTop
      · right
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLm
        obtain ⟨c, hcS, hrep⟩ := ((st.layers[i]).mem_currS_iff y).1 hyS
        have hne_old := (hinv.rep_some i hi c hcS y hrep).1
        have hemp_new : ¬ (layerCluster (st.layers[i]).oldS (st.layers[i]).oldC c ∩
            (st.layers[i]).aliveOldC.erase x).Nonempty := by
          intro hne_new
          apply hyNotNew
          rw [SparsifierState.mem_outputU_iff]
          refine Or.inl ⟨_, List.mem_map_of_mem (List.getElem_mem hi), ?_⟩
          rw [SparsifierLayer.mem_currS_iff]
          exact ⟨c, hcS, by simp [hrep, hne_new]⟩
        obtain ⟨z, hz⟩ := hne_old
        obtain ⟨hzcl, hzal⟩ := Finset.mem_inter.1 hz
        have hzx : z = x := by
          by_contra hne
          exact hemp_new ⟨z, Finset.mem_inter.2 ⟨hzcl, Finset.mem_erase.2 ⟨hne, hzal⟩⟩⟩
        subst hzx
        exact ⟨i, hi, c, hcS, hrep, Finset.mem_inter.2 ⟨hzcl, hzal⟩⟩
      · left
        have hyx : y = x := by
          by_contra hne
          apply hyNotNew
          rw [SparsifierState.mem_outputU_iff]
          exact Or.inr (by simpa [ambientLazyStep] using Finset.mem_erase.2 ⟨hne, hyTop⟩)
        exact ⟨hyx, hyx ▸ hyTop⟩
    have hdisj_top_alive : ∀ i (hi : i < st.layers.length),
        x ∈ st.topSet → x ∉ (st.layers[i]).aliveOldC := by
      intro i hi hxT hxA
      have hx_next : x ∈ st.layerU (i + 1) := by
        rw [← st.layerU_length] at hxT
        exact hinv.layerU_antitone (by omega) le_rfl hxT
      rw [hinv.alive_eq_sdiff i hi] at hxA
      exact (Finset.mem_sdiff.1 hxA).2 hx_next
    rcases hdrop y₁ hy₁ with ⟨rfl, hxT⟩ | ⟨i₁, hi₁, c₁, hc₁, hrep₁, hx₁⟩
    · rcases hdrop y₂ hy₂ with ⟨rfl, _⟩ | ⟨i₂, hi₂, _, _, _, hx₂⟩
      · rfl
      · exact absurd (Finset.mem_inter.1 hx₂).2 (hdisj_top_alive i₂ hi₂ hxT)
    · rcases hdrop y₂ hy₂ with ⟨rfl, hxT⟩ | ⟨i₂, hi₂, c₂, hc₂, hrep₂, hx₂⟩
      · exact absurd (Finset.mem_inter.1 hx₁).2 (hdisj_top_alive i₁ hi₁ hxT)
      · have hxa₁ : x ∈ (st.layers[i₁]).aliveOldC := (Finset.mem_inter.1 hx₁).2
        have hxa₂ : x ∈ (st.layers[i₂]).aliveOldC := (Finset.mem_inter.1 hx₂).2
        have hi_eq : i₁ = i₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hxu₂ : x ∈ st.layerU i₂ := by
              rw [st.layerU_of_lt hi₂]
              rw [hinv.alive_eq_sdiff i₂ hi₂] at hxa₂
              exact (Finset.mem_sdiff.1 hxa₂).1
            have hx_next : x ∈ st.layerU (i₁ + 1) :=
              hinv.layerU_antitone (i := i₁ + 1) (j := i₂) (by omega) (le_of_lt hi₂) hxu₂
            rw [hinv.alive_eq_sdiff i₁ hi₁] at hxa₁
            exact (Finset.mem_sdiff.1 hxa₁).2 hx_next
          · have hxu₁ : x ∈ st.layerU i₁ := by
              rw [st.layerU_of_lt hi₁]
              rw [hinv.alive_eq_sdiff i₁ hi₁] at hxa₁
              exact (Finset.mem_sdiff.1 hxa₁).1
            have hx_next : x ∈ st.layerU (i₂ + 1) :=
              hinv.layerU_antitone (i := i₂ + 1) (j := i₁) (by omega) (le_of_lt hi₁) hxu₁
            rw [hinv.alive_eq_sdiff i₂ hi₂] at hxa₂
            exact (Finset.mem_sdiff.1 hxa₂).2 hx_next
        subst hi_eq
        have hc_eq : c₁ = c₂ :=
          (mem_layerCluster_iff.1 (Finset.mem_inter.1 hx₁).1).2.symm.trans
            (mem_layerCluster_iff.1 (Finset.mem_inter.1 hx₂).1).2
        subst hc_eq
        exact Option.some.inj (hrep₁.symm.trans hrep₂)

private theorem ambientApplyLazy_layers_length (ops : List (DynamicUpdate V))
    (st : SparsifierState V) :
    (ambientApplyLazy st ops).layers.length = st.layers.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons u us ih =>
    simpa [ambientApplyLazy, ambientLazyStep_layers_length] using ih (ambientLazyStep st u)

private theorem ambientApplyLazy_spec (ops : List (DynamicUpdate V)) (st : SparsifierState V)
    (hinv : AmbientEpochInv st) (hvalid : ValidUpdateSeq st.currV ops)
    {U_univ : Finset V} (hsub₀ : st.outputU ⊆ U_univ)
    (hins_sub : ∀ u ∈ ops, match u with | .insert x => x ∈ U_univ | .delete _ => True) :
    (ambientApplyLazy st ops).currV = spaceAt st.currV ops ops.length ∧
    AmbientEpochInv (ambientApplyLazy st ops) ∧
    (st.currV ∆ (ambientApplyLazy st ops).currV).card ≤ ops.length ∧
    (ambientApplyLazy st ops).outputU ⊆ U_univ ∧
    (ambientApplyLazy st ops).layers.length = st.layers.length ∧
    (∀ i (hi : i < st.layers.length),
      ((ambientApplyLazy st ops).layers[i]'(by
        rw [ambientApplyLazy_layers_length]; exact hi)).oldS = (st.layers[i]).oldS ∧
      ((ambientApplyLazy st ops).layers[i]'(by
        rw [ambientApplyLazy_layers_length]; exact hi)).oldC = (st.layers[i]).oldC) := by
  classical
  induction ops generalizing st with
  | nil => simp [ambientApplyLazy, hinv, hsub₀]
  | cons u us ih =>
    have hvu : ValidUpdate st.currV u := by
      have := hvalid.valid_at (t := 0) (by simp)
      simpa [spaceAt_zero] using this
    have htail : ValidUpdateSeq (applyUpdate st.currV u) us := hvalid.tail
    have hcv1 : (ambientLazyStep st u).currV = applyUpdate st.currV u :=
      ambientLazyStep_currV st u
    have hinv1 := ambientLazyStep_preserves_inv hinv hvu
    have hsub1 : (ambientLazyStep st u).outputU ⊆ U_univ := by
      cases u with
      | insert x =>
        have hxU : x ∈ U_univ := hins_sub (.insert x) List.mem_cons_self
        intro y hy
        rcases ((ambientLazyStep st (.insert x)).mem_outputU_iff y).1 hy with ⟨L', hL'm, hyS⟩ | hyT
        · simp only [ambientLazyStep, List.mem_map] at hL'm
          obtain ⟨L, hLm, rfl⟩ := hL'm
          have hyL : y ∈ L.currS := by simpa [SparsifierLayer.mem_currS_iff] using hyS
          exact hsub₀ ((st.mem_outputU_iff y).2 (Or.inl ⟨L, hLm, hyL⟩))
        · simp only [ambientLazyStep, Finset.mem_insert] at hyT
          rcases hyT with rfl | hyT'
          · exact hxU
          · exact hsub₀ ((st.mem_outputU_iff y).2 (Or.inr hyT'))
      | delete x =>
        intro y hy
        apply hsub₀
        rw [SparsifierState.mem_outputU_iff]
        rcases ((ambientLazyStep st (.delete x)).mem_outputU_iff y).1 hy with
            ⟨L', hL'm, hyS⟩ | hyT
        · simp only [ambientLazyStep, List.mem_map] at hL'm
          obtain ⟨L, hLm, rfl⟩ := hL'm
          obtain ⟨c, hcS, hrep'⟩ := (SparsifierLayer.mem_currS_iff _ y).1 hyS
          cases hro : L.rep c with
          | none => simp [hro] at hrep'
          | some s =>
            simp only [hro] at hrep'
            split_ifs at hrep' with hne
            simp only [Option.some.injEq] at hrep'
            subst hrep'
            exact Or.inl ⟨L, hLm, (L.mem_currS_iff s).2 ⟨c, hcS, hro⟩⟩
        · exact Or.inr (Finset.mem_of_mem_erase (by simpa [ambientLazyStep] using hyT))
    have hins_tail : ∀ v ∈ us, match v with | .insert x => x ∈ U_univ | .delete _ => True :=
      fun v hv => hins_sub v (List.mem_cons_of_mem u hv)
    obtain ⟨hcv_end, hinv_end, hdiff_end, hsub_end, hlen_end, hold_end⟩ :=
      ih (ambientLazyStep st u) hinv1 (hcv1 ▸ htail) hsub1 hins_tail
    have hfold : ambientApplyLazy st (u :: us) = ambientApplyLazy (ambientLazyStep st u) us := rfl
    have hspace : spaceAt st.currV (u :: us) (u :: us).length =
        spaceAt (applyUpdate st.currV u) us us.length :=
      spaceAt_cons st.currV u us us.length
    have hstep1 : (st.currV ∆ (ambientLazyStep st u).currV).card ≤ 1 := by
      rw [hcv1]
      cases u with
      | insert x =>
        have hsub : st.currV ∆ insert x st.currV ⊆ {x} := by
          intro z hz
          rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Finset.mem_insert_of_mem h1) h2
          · rcases Finset.mem_insert.1 h1 with rfl | h1'
            · exact Finset.mem_singleton_self z
            · exact absurd h1' h2
        rw [applyUpdate_insert]
        exact (Finset.card_le_card hsub).trans (by simp)
      | delete x =>
        have hsub : st.currV ∆ st.currV.erase x ⊆ {x} := by
          intro z hz
          rcases Finset.mem_symmDiff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_contra hzx
            exact h2 (Finset.mem_erase.2 ⟨fun h => hzx (Finset.mem_singleton.2 h), h1⟩)
          · exact absurd (Finset.mem_of_mem_erase h1) h2
        rw [applyUpdate_delete]
        exact (Finset.card_le_card hsub).trans (by simp)
    have htri : (st.currV ∆ (ambientApplyLazy st (u :: us)).currV).card ≤
        (st.currV ∆ (ambientLazyStep st u).currV).card +
        ((ambientLazyStep st u).currV ∆ (ambientApplyLazy st (u :: us)).currV).card := by
      have hsub : st.currV ∆ (ambientApplyLazy st (u :: us)).currV ⊆
          (st.currV ∆ (ambientLazyStep st u).currV) ∪
          ((ambientLazyStep st u).currV ∆ (ambientApplyLazy st (u :: us)).currV) := by
        intro z hz
        simp only [Finset.mem_union, Finset.mem_symmDiff] at hz ⊢
        by_cases hm : z ∈ (ambientLazyStep st u).currV <;> tauto
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    refine ⟨?_, hinv_end, ?_, hsub_end, ?_, ?_⟩
    · rw [hfold, hcv_end, hcv1, hspace]
    · simp only [List.length_cons]
      rw [hfold] at htri ⊢
      omega
    · rw [hfold, hlen_end, ambientLazyStep_layers_length]
    · intro i hi
      have hi1 : i < (ambientLazyStep st u).layers.length := by
        rw [ambientLazyStep_layers_length]; exact hi
      obtain ⟨hS1, hC1⟩ := hold_end i hi1
      have hS0 : ((ambientLazyStep st u).layers[i]'hi1).oldS = (st.layers[i]).oldS := by
        cases u <;> simp [ambientLazyStep]
      have hC0 : ((ambientLazyStep st u).layers[i]'hi1).oldC = (st.layers[i]).oldC := by
        cases u <;> simp [ambientLazyStep]
      exact ⟨hS1.trans hS0, hC1.trans hC0⟩

/-- Multi-epoch state of the ambient-center `BufferedSparsifier` at step `t` with epoch length
`E = (q - 1) * k`. -/
noncomputable def ambientBufferedSparsifierState (E : ℕ) (tr : SparsifierTrace V)
    (σ : List (DynamicUpdate V)) (t : ℕ) : SparsifierState V :=
  let b := (t / E) * E
  ambientApplyLazy (tr.stateAt b) ((σ.drop b).take (t - b))

private theorem ambientBufferedSparsifierState_step_nonreset {E : ℕ} (hE : 0 < E)
    (tr : SparsifierTrace V) (σ : List (DynamicUpdate V)) {t : ℕ} (ht : t < σ.length)
    (hnot : (t + 1) % E ≠ 0) :
    ambientBufferedSparsifierState E tr σ (t + 1) =
      ambientLazyStep (ambientBufferedSparsifierState E tr σ t) (σ[t]'ht) := by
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
  unfold ambientBufferedSparsifierState
  simp only [hdiv]
  change ambientApplyLazy (tr.stateAt b) ((σ.drop b).take (t + 1 - b)) =
    ambientLazyStep (ambientApplyLazy (tr.stateAt b) ((σ.drop b).take (t - b))) (σ[t]'ht)
  rw [hsub_eq, htake]
  simp [ambientApplyLazy, List.foldl_append]

/-- **Remark (Appendix C lines 885–892 — ambient amortized recourse bound)**: because every
ambient lazy update incurs recourse `≤ 1`, composing the ambient-center `BufferedSparsifier` with
any inner algorithm having per-update expected recourse `R_A` and solution size `≤ k` achieves
total expected recourse at most `(R_A + 2 / (q - 1)) * T` (`(4 + ε) * T` for `R_A = 4`,
`(8 + ε) * T` for `R_A = 8`, when `q = bufferedParam ε`). -/
theorem ambientBufferedSparsifier_amortized_recourse_le {q k M : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {W₀ : Finset V} {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ)
    {tr : SparsifierTrace V} (htv : TraceValid (q * k) M W₀ σ tr)
    (expRec : Finset V → Finset V → ℝ) (R_A : ℝ) (hRA : 0 ≤ R_A)
    (hstep_rec : ∀ A B : Finset V, expRec A B ≤ R_A * ((A ∆ B).card : ℝ))
    (hreset_rec : ∀ A B : Finset V, expRec A B ≤ 2 * (k : ℝ)) :
    let E := (q - 1) * k
    ∑ t : Fin σ.length,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤
      (R_A + 2 / ((q : ℝ) - 1)) * (σ.length : ℝ) := by
  dsimp only
  set E := (q - 1) * k
  have hE : 0 < E := Nat.mul_pos (by omega) hk
  let resets : Finset (Fin σ.length) := Finset.univ.filter fun t => (t.1 + 1) % E = 0
  let nonresets : Finset (Fin σ.length) := Finset.univ.filter fun t => (t.1 + 1) % E ≠ 0
  have hpart : ∑ t : Fin σ.length,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU =
      (∑ t ∈ nonresets,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU) +
      (∑ t ∈ resets,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin σ.length => (t.1 + 1) % E = 0) _).symm
  rw [hpart]
  have hnr : ∑ t ∈ nonresets,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤
      R_A * (σ.length : ℝ) := by
    have hterm : ∀ t ∈ nonresets,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤ R_A := by
      intro t ht
      have hnot : (t.1 + 1) % E ≠ 0 := (Finset.mem_filter.1 ht).2
      rw [ambientBufferedSparsifierState_step_nonreset hE tr σ t.2 hnot]
      set b := (t.1 / E) * E
      have hb_le : b ≤ t.1 := Nat.div_mul_le_self t.1 E
      have hb_len : b ≤ σ.length := hb_le.trans (le_of_lt t.2)
      obtain ⟨hv_b, hcv_b⟩ := htv.stateAt_valid_and_currV b hb_len
      have hvalid_sub : ValidUpdateSeq (tr.stateAt b).currV ((σ.drop b).take (t.1 - b)) := by
        rw [hcv_b]; exact validUpdateSeq_drop_take hvalid (by omega)
      have hsub_b : (tr.stateAt b).outputU ⊆ updateUniverse W₀ σ :=
        (hcv_b ▸ hv_b.outputU_subset).trans (subset_updateUniverse_of_step W₀ σ b)
      have hins : ∀ u ∈ (σ.drop b).take (t.1 - b),
          match u with | .insert x => x ∈ updateUniverse W₀ σ | .delete _ => True := by
        intro u hu
        have hu_mem : u ∈ σ := List.mem_of_mem_drop (List.mem_of_mem_take hu)
        cases u with
        | insert x =>
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu_mem
          have hx : x ∈ spaceAt W₀ σ (idx + 1) := by
            rw [spaceAt_succ W₀ σ hidx, hget, applyUpdate_insert]
            exact Finset.mem_insert_self x _
          exact subset_updateUniverse_of_step W₀ σ (idx + 1) hx
        | delete _ => trivial
      have hinv_t : AmbientEpochInv (ambientBufferedSparsifierState E tr σ t.1) :=
        (ambientApplyLazy_spec ((σ.drop b).take (t.1 - b)) (tr.stateAt b)
          (ambientEpochInv_of_valid hv_b) hvalid_sub hsub_b hins).2.1
      have hrec1 : ((ambientBufferedSparsifierState E tr σ t.1).outputU ∆
          (ambientLazyStep (ambientBufferedSparsifierState E tr σ t.1)
            (σ[t.1]'t.2)).outputU).card ≤ 1 :=
        ambientLazyStep_recourse_le_one hinv_t (σ[t.1]'t.2)
      have hrec1_r : (((ambientBufferedSparsifierState E tr σ t.1).outputU ∆
          (ambientLazyStep (ambientBufferedSparsifierState E tr σ t.1)
            (σ[t.1]'t.2)).outputU).card : ℝ) ≤ 1 := by exact_mod_cast hrec1
      exact (hstep_rec _ _).trans (by nlinarith)
    calc ∑ t ∈ nonresets,
            expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
                   (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU
        ≤ ∑ _t ∈ nonresets, R_A := Finset.sum_le_sum hterm
      _ = (nonresets.card : ℝ) * R_A := by simp
      _ ≤ (σ.length : ℝ) * R_A := by
          refine mul_le_mul_of_nonneg_right ?_ hRA
          have hle : nonresets.card ≤ (Finset.univ : Finset (Fin σ.length)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          simpa using (Nat.cast_le (α := ℝ)).2 hle
      _ = R_A * (σ.length : ℝ) := by ring
  have hres : ∑ t ∈ resets,
        expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
               (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU ≤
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
    calc ∑ t ∈ resets,
            expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
                   (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU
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

/-- Direct approximation guarantee for `Dynk` run on an ambient sparsifier `U` (not necessarily
`U ⊆ Vset`): if `cl(U, Vset) ≤ c₁ * Opt_k(Vset)` and every `u ∈ U` has a live witness `x ∈ Vset`
at distance `≤ c₂ * Opt_k(Vset)`, then `Dynk` achieves `(c₁ + 8 * c₂ + 8)`-approximation
(`44`-approx for `c₁ = c₂ = 4`; `26`-approx for `c₁ = c₂ = 2`). -/
theorem ambient_dynKCenter_approx_of_witness {dMin dMax c₁ c₂ : ℝ≥0}
    {U_univ U Vset : Finset V} {τ k : ℕ}
    (hUU : U ⊆ U_univ) (hbU : HasBoundedDistances U dMin dMax)
    {π : Fin τ → List V} (hπ : IsPermTuple U_univ π)
    (hcov : clusterCost U Vset ≤ (c₁ : ℝ≥0∞) * optKCenter k Vset)
    (hwit : ∀ u ∈ U, ∃ x ∈ Vset, (nndist u x : ℝ≥0∞) ≤ (c₂ : ℝ≥0∞) * optKCenter k Vset) :
    clusterCost (dynKCenterOutput dMin k π U) Vset ≤
      ((c₁ + 8 * c₂ + 8 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
  classical
  -- Key pigeonhole lemma: any independent set `I ⊆ U` of size `> k` at threshold `lam` satisfies
  -- `lam ≤ (2 * c₂ + 2) * optKCenter k Vset`.
  have hind_bound : ∀ {I : Finset V} {lam : ℝ≥0}, I ⊆ U →
      (∀ x ∈ I, ∀ y ∈ I, ¬ (thresholdGraph V lam).Adj x y) → k < I.card →
      (lam : ℝ≥0∞) ≤ ((2 * c₂ + 2 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
    intro I lam hIU hind hcard
    by_cases hoptTop : optKCenter k Vset = ⊤
    · rw [hoptTop, ENNReal.mul_top (by
        have hpos : (0 : ℝ≥0) < 2 * c₂ + 2 := by positivity
        exact ENNReal.coe_ne_zero.2 hpos.ne')]
      exact le_top
    · obtain ⟨Sstar, _, hScard, hSeq⟩ := exists_optKCenter k Vset
      set r : ℝ≥0 := (optKCenter k Vset).toNNReal
      have hr : (r : ℝ≥0∞) = optKCenter k Vset := ENNReal.coe_toNNReal hoptTop
      rw [← hr, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      by_contra hgt
      push Not at hgt
      have hpick : ∀ u ∈ I, ∃ x ∈ Vset, ∃ s ∈ Sstar,
          nndist u x ≤ c₂ * r ∧ nndist x s ≤ r := by
        intro u hu
        obtain ⟨x, hxV, hux⟩ := hwit u (hIU hu)
        rw [← hr, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at hux
        obtain ⟨s, hsS, hxs⟩ := clusterCost_le_coe_iff.1 (hSeq.trans hr.symm).le x hxV
        exact ⟨x, hxV, s, hsS, hux, hxs⟩
      choose xf hxV sf hsS huxf hxsf using hpick
      have hcard_lt : Sstar.card < I.card := lt_of_le_of_lt hScard hcard
      have hmaps : ∀ u ∈ I, (if hu : u ∈ I then sf u hu else u) ∈ Sstar := fun u hu => by
        simp only [hu, ↓reduceDIte]; exact hsS u hu
      obtain ⟨u₁, hu₁, u₂, hu₂, hne, hseq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      simp only [hu₁, hu₂, ↓reduceDIte] at hseq
      have hdist : nndist u₁ u₂ ≤ lam := by
        calc nndist u₁ u₂
            ≤ nndist u₁ (xf u₁ hu₁) + nndist (xf u₁ hu₁) u₂ := nndist_triangle _ _ _
          _ ≤ nndist u₁ (xf u₁ hu₁) +
                (nndist (xf u₁ hu₁) (sf u₁ hu₁) + nndist (sf u₁ hu₁) u₂) :=
              add_le_add le_rfl (nndist_triangle _ _ _)
          _ ≤ nndist u₁ (xf u₁ hu₁) +
                (nndist (xf u₁ hu₁) (sf u₁ hu₁) +
                  (nndist (sf u₁ hu₁) (xf u₂ hu₂) + nndist (xf u₂ hu₂) u₂)) :=
              add_le_add le_rfl (add_le_add le_rfl (nndist_triangle _ _ _))
          _ = nndist u₁ (xf u₁ hu₁) + nndist (xf u₁ hu₁) (sf u₁ hu₁) +
                nndist (xf u₂ hu₂) (sf u₂ hu₂) + nndist u₂ (xf u₂ hu₂) := by
              rw [nndist_comm (sf u₁ hu₁) (xf u₂ hu₂), hseq, nndist_comm (xf u₂ hu₂) u₂]; ring
          _ ≤ c₂ * r + r + r + c₂ * r :=
              add_le_add (add_le_add (add_le_add (huxf u₁ hu₁) (hxsf u₁ hu₁)) (hxsf u₂ hu₂))
                (huxf u₂ hu₂)
          _ = (2 * c₂ + 2) * r := by ring
          _ ≤ lam := hgt.le
      exact hind u₁ hu₁ u₂ hu₂ (thresholdGraph_adj_iff.2 ⟨hne, hdist⟩)
  -- Bound `clusterCost S U ≤ (8 * c₂ + 8) * optKCenter k Vset`.
  have hcl_SU : clusterCost (dynKCenterOutput dMin k π U) U ≤
      ((8 * c₂ + 8 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
    set j := starIndex dMin k π U
    by_cases h0 : j = 0
    · have hsubU : U ⊆ dynKCenterOutput dMin k π U := by
        have h := dynMISLevel_starIndex_subset_output dMin k π U
        rwa [show starIndex dMin k π U = 0 from h0, dynMISLevel_zero] at h
      exact (clusterCost_anti_left hsubU).trans (by rw [clusterCost_self]; exact bot_le)
    · have hj_le : j ≤ τ := starIndex_le dMin k π U
      have hgt : k < (dynMISLevel dMin π U (j - 1)).card :=
        lt_card_dynMISLevel_of_lt_starIndex dMin k π U (by omega)
      have hcl_S : clusterCost (dynKCenterOutput dMin k π U) U ≤
          (2 * levelLambda dMin j : ℝ≥0∞) :=
        (clusterCost_anti_left (dynMISLevel_starIndex_subset_output dMin k π U)).trans
          (lem_apx_1 dMin hUU hπ hj_le)
      by_cases hj1 : j = 1
      · have hkU : k < U.card := by simpa [hj1, dynMISLevel_zero] using hgt
        have hlam1_ind : ∀ x ∈ U, ∀ y ∈ U, ¬ (thresholdGraph V (levelLambda dMin 1)).Adj x y := by
          intro x hx y hy hadj
          obtain ⟨hne, hdist⟩ := thresholdGraph_adj_iff.1 hadj
          have hdmin := hbU.dMin_le x hx y hy hne
          have hlt : levelLambda dMin 1 < dMin := by
            simpa [levelLambda_two] using
              levelLambda_strictMono hbU.dMin_pos (by norm_num : (1 : ℕ) < 2)
          exact (not_le_of_gt (hdist.trans_lt hlt)) hdmin
        have hlam1 := hind_bound (Finset.Subset.refl U) hlam1_ind hkU
        calc clusterCost (dynKCenterOutput dMin k π U) U
            ≤ (2 * levelLambda dMin 1 : ℝ≥0∞) := by simpa [hj1] using hcl_S
          _ ≤ 2 * (((2 * c₂ + 2 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset) := by gcongr
          _ = ((4 * c₂ + 4 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
              rw [← mul_assoc]; congr 1; push_cast; ring
          _ ≤ ((8 * c₂ + 8 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              exact ENNReal.coe_le_coe.2 (by
                have : (4 : ℝ≥0) * c₂ ≤ 8 * c₂ := mul_le_mul_of_nonneg_right (by norm_num) bot_le
                exact add_le_add this (by norm_num))
      · have hjm1_ge1 : 1 ≤ j - 1 := by omega
        have hjm1_le : j - 1 ≤ τ := by omega
        have hlam_prev := hind_bound (dynMISLevel_subset dMin π U (j - 1))
          (dynMISLevel_isIndepSet dMin π U hjm1_ge1 hjm1_le) hgt
        have hlam_eq : (levelLambda dMin j : ℝ≥0∞) = 2 * (levelLambda dMin (j - 1) : ℝ≥0∞) := by
          have hjeq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hjeq, levelLambda_succ]
          push_cast; rfl
        calc clusterCost (dynKCenterOutput dMin k π U) U
            ≤ (2 * levelLambda dMin j : ℝ≥0∞) := hcl_S
          _ = 4 * (levelLambda dMin (j - 1) : ℝ≥0∞) := by
              rw [hlam_eq, ← mul_assoc]; norm_num
          _ ≤ 4 * (((2 * c₂ + 2 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset) := by gcongr
          _ = ((8 * c₂ + 8 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
              rw [← mul_assoc]; congr 1; push_cast; ring
  calc clusterCost (dynKCenterOutput dMin k π U) Vset
      ≤ clusterCost U Vset + clusterCost (dynKCenterOutput dMin k π U) U :=
        clusterCost_triangle _ _ _
    _ ≤ (c₁ : ℝ≥0∞) * optKCenter k Vset + ((8 * c₂ + 8 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset :=
        add_le_add hcov hcl_SU
    _ = ((c₁ + 8 * c₂ + 8 : ℝ≥0) : ℝ≥0∞) * optKCenter k Vset := by
        rw [← add_mul]; congr 1; push_cast; ring

/-- **Single-epoch ambient witness guarantee**: after `i ≤ (q - 1) * k` ambient lazy updates from a
valid, good `Sparsifier(q*k)` snapshot `st₀`, `cl(U', V') ≤ 4 * Opt_k(V')` and every center
`u ∈ U'` has a live witness `x ∈ V'` at distance `≤ 4 * Opt_k(V')`. -/
theorem ambientBufferedSparsifier_epoch_witness {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    {st₀ : SparsifierState V} (hv₀ : st₀.Valid (q * k)) (hg₀ : st₀.AllLayersGood (q * k))
    {ops : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq st₀.currV ops)
    (hlen : ops.length ≤ (q - 1) * k) {U_univ : Finset V} (hsub₀ : st₀.outputU ⊆ U_univ)
    (hins : ∀ u ∈ ops, match u with | .insert x => x ∈ U_univ | .delete _ => True) :
    let st' := ambientApplyLazy st₀ ops
    let V' := spaceAt st₀.currV ops ops.length
    st'.outputU ⊆ U_univ ∧
    clusterCost st'.outputU V' ≤ 4 * optKCenter k V' ∧
    (∀ u ∈ st'.outputU, ∃ x ∈ V', (nndist u x : ℝ≥0∞) ≤ 4 * optKCenter k V') := by
  have hqk : 1 ≤ q * k := Nat.mul_le_mul hq hk
  obtain ⟨hcv', hinv', hdiff', hsub', hlen', hold'⟩ :=
    ambientApplyLazy_spec ops st₀ (ambientEpochInv_of_valid hv₀) hvalid hsub₀ hins
  set st' := ambientApplyLazy st₀ ops
  set V' := spaceAt st₀.currV ops ops.length
  have hqk_eq : q * k = k + (q - 1) * k := by
    have : 1 + (q - 1) = q := by omega
    calc q * k = (1 + (q - 1)) * k := by rw [this]
      _ = k + (q - 1) * k := by ring
  have hlazy_mu : (muCover (q * k) 1 st₀.currV : ℝ≥0∞) ≤ 2 * optKCenter k V' := by
    rw [hqk_eq]
    exact muCover_lazy_updates hk (by rw [← hcv']; exact hdiff'.trans hlen)
  have hcl_4 : clusterCost st'.outputU V' ≤ 4 * optKCenter k V' := by
    have hmu : clusterCost st'.outputU V' ≤ 2 * (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
      rw [← hcv', clusterCost_le_iff]
      intro x hxV
      by_cases hxTop : x ∈ st'.topSet
      · exact ((pointDist_le_of_mem ((st'.mem_outputU_iff x).2 (Or.inr hxTop))).trans
          (by simp)).trans bot_le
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
          rw [hS_eq, hC_eq]; exact valid_allLayersGood_layer_bound hqk hv₀ hg₀ i hi0
        have hdx_c : (nndist x c : ℝ≥0∞) ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
          rw [hc_spec.2]; exact (pointDist_le_clusterCost hx_oldC).trans hgb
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
    calc clusterCost st'.outputU V'
        ≤ 2 * (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := hmu
      _ ≤ 2 * (2 * optKCenter k V') := mul_le_mul_of_nonneg_left hlazy_mu bot_le
      _ = 4 * optKCenter k V' := by rw [← mul_assoc]; norm_num
  have hwit_4 : ∀ u ∈ st'.outputU, ∃ x ∈ V', (nndist u x : ℝ≥0∞) ≤ 4 * optKCenter k V' := by
    intro u hu
    rcases (st'.mem_outputU_iff u).1 hu with ⟨L, hLm, huS⟩ | huTop
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hLm
      have hi0 : i < st₀.layers.length := hlen' ▸ hi
      obtain ⟨hS_eq, hC_eq⟩ := hold' i hi0
      obtain ⟨c, hcS, hrep⟩ := ((st'.layers[i]).mem_currS_iff u).1 huS
      obtain ⟨⟨x, hx_inter⟩, hu_or⟩ := hinv'.rep_some i hi c hcS u hrep
      obtain ⟨hx_cl, hx_al⟩ := Finset.mem_inter.1 hx_inter
      have hxV : x ∈ V' := by
        rw [← hcv', ← st'.layerU_zero]
        rw [hinv'.alive_eq_sdiff i hi] at hx_al
        exact hinv'.layerU_antitone (Nat.zero_le i) (le_of_lt hi)
          (st'.layerU_of_lt hi ▸ (Finset.mem_sdiff.1 hx_al).1)
      have hgb : clusterCost (st'.layers[i]).oldS (st'.layers[i]).oldC ≤
          (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
        rw [hS_eq, hC_eq]; exact valid_allLayersGood_layer_bound hqk hv₀ hg₀ i hi0
      have hdu_c : (nndist u c : ℝ≥0∞) ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
        rcases hu_or with rfl | hu_cl
        · simp
        · obtain ⟨hu_oldC, hu_home⟩ := mem_layerCluster_iff.1 hu_cl
          have hu_spec := homeCenter_mem_and_dist (hinv'.oldS_nonempty i hi) u
          rw [← hu_home, hu_spec.2]
          exact (pointDist_le_clusterCost hu_oldC).trans hgb
      have hdc_x : (nndist c x : ℝ≥0∞) ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := by
        obtain ⟨hx_oldC, hx_home⟩ := mem_layerCluster_iff.1 hx_cl
        have hx_spec := homeCenter_mem_and_dist (hinv'.oldS_nonempty i hi) x
        rw [nndist_comm, ← hx_home, hx_spec.2]
        exact (pointDist_le_clusterCost hx_oldC).trans hgb
      refine ⟨x, hxV, ?_⟩
      calc (nndist u x : ℝ≥0∞)
          ≤ ((nndist u c + nndist c x : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.coe_le_coe.2 (nndist_triangle u c x)
        _ = (nndist u c : ℝ≥0∞) + (nndist c x : ℝ≥0∞) := ENNReal.coe_add _ _
        _ ≤ (muCover (q * k) 1 st₀.currV : ℝ≥0∞) + (muCover (q * k) 1 st₀.currV : ℝ≥0∞) :=
            add_le_add hdu_c hdc_x
        _ = 2 * (muCover (q * k) 1 st₀.currV : ℝ≥0∞) := (two_mul _).symm
        _ ≤ 2 * (2 * optKCenter k V') := mul_le_mul_of_nonneg_left hlazy_mu bot_le
        _ = 4 * optKCenter k V' := by rw [← mul_assoc]; norm_num
    · have huV : u ∈ V' := by
        rw [← hcv', ← st'.layerU_zero]
        rw [← st'.layerU_length] at huTop
        exact hinv'.layerU_antitone (Nat.zero_le _) le_rfl huTop
      exact ⟨u, huV, by simp⟩
  exact ⟨hsub', hcl_4, hwit_4⟩

/-- **Combined ambient-center `BufferedSparsifier` + `Dynk` guarantee (Remark, Appendix C)**: for
any `0 < ε ≤ 1`, letting `q = bufferedParam ε` and `E = (q - 1) * k`, composing the ambient-center
`BufferedSparsifier` with `Dynk` achieves:
1. **`44`-approximation w.h.p.** with ambient centers `S ⊆ updateUniverse W₀ σ`, `|S| ≤ k`
   (failure probability `≤ (T + 1) * natLog43 (q * k) n * (1 - p₀)^M`);
2. **Expected amortized recourse at most `8 + ε`** on every sparsifier trace in the support
   (and `4 + ε` under `ambientBufferedSparsifier_amortized_recourse_le` for `R_A = 4`). -/
theorem ambientBufferedSparsifier_dynKCenter_guarantee {W₀ : Finset V}
    {σ : List (DynamicUpdate V)} (hvalid : ValidUpdateSeq W₀ σ) {dMin dMax : ℝ≥0}
    (hb : HasBoundedDistances (updateUniverse W₀ σ) dMin dMax)
    {k M n : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let q := bufferedParam ε
    let E := (q - 1) * k
    let U_univ := updateUniverse W₀ σ
    let τ := tauOfBounds dMin dMax
    ((runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure
      {tr | ¬ (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U_univ π →
        let S := dynKCenterOutput dMin k π (ambientBufferedSparsifierState E tr σ t).outputU
        S ⊆ U_univ ∧ S.card ≤ k ∧
        clusterCost S (spaceAt W₀ σ t) ≤ 44 * optKCenter k (spaceAt W₀ σ t))}).toReal ≤
      (((σ.length + 1) * natLog43 (q * k) n : ℕ) : ℝ) * (1 - almostCoverSuccessProb) ^ M ∧
    (∀ tr ∈ (runSparsifierPMF (q * k) M hM W₀ σ).support,
      ∑ t : Fin σ.length,
        avgPermTuple U_univ τ (fun π =>
          ((dynKCenterOutput dMin k π (ambientBufferedSparsifierState E tr σ t.1).outputU ∆
            dynKCenterOutput dMin k π
              (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU).card : ℝ)) ≤
        (8 + ε) * (σ.length : ℝ)) := by
  set q := bufferedParam ε
  set E := (q - 1) * k
  set U_univ := updateUniverse W₀ σ
  set τ := tauOfBounds dMin dMax
  obtain ⟨hq4, hqε⟩ := bufferedParam_spec hε0 hε1
  have hq2 : 2 ≤ q := by omega
  have hqk : 1 ≤ q * k := Nat.mul_pos (by omega) hk
  have hE : 0 < E := Nat.mul_pos (by omega) hk
  have hτ : 1 ≤ τ := le_trans (by norm_num : 1 ≤ 2) (two_le_tauOfBounds dMin dMax)
  have htop : dMax ≤ levelLambda dMin τ := dMax_le_levelLambda_tauOfBounds hb.dMin_pos
  have hins_all : ∀ u ∈ σ, match u with | .insert x => x ∈ U_univ | .delete _ => True := by
    intro u hu
    cases u with
    | insert x =>
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu
      have hx : x ∈ spaceAt W₀ σ (idx + 1) := by
        rw [spaceAt_succ W₀ σ hidx, hget, applyUpdate_insert]
        exact Finset.mem_insert_self x _
      exact subset_updateUniverse_of_step W₀ σ (idx + 1) hx
    | delete _ => trivial
  have hamb_sub_U : ∀ {tr : SparsifierTrace V},
      TraceValid (q * k) M W₀ σ tr → ∀ t ≤ σ.length,
        (ambientBufferedSparsifierState E tr σ t).outputU ⊆ U_univ := by
    intro tr htv t ht
    set b := (t / E) * E
    have hb_le : b ≤ t := Nat.div_mul_le_self t E
    have hb_len : b ≤ σ.length := hb_le.trans ht
    obtain ⟨hv_b, hcv_b⟩ := htv.stateAt_valid_and_currV b hb_len
    have hvalid_sub : ValidUpdateSeq (tr.stateAt b).currV ((σ.drop b).take (t - b)) := by
      rw [hcv_b]; exact validUpdateSeq_drop_take hvalid (by omega)
    have hsub_b : (tr.stateAt b).outputU ⊆ U_univ :=
      (hcv_b ▸ hv_b.outputU_subset).trans (subset_updateUniverse_of_step W₀ σ b)
    have hins_sub : ∀ u ∈ (σ.drop b).take (t - b),
        match u with | .insert x => x ∈ U_univ | .delete _ => True :=
      fun u hu => hins_all u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
    exact (ambientApplyLazy_spec ((σ.drop b).take (t - b)) (tr.stateAt b)
      (ambientEpochInv_of_valid hv_b) hvalid_sub hsub_b hins_sub).2.2.2.1
  refine ⟨?_, fun tr htr => ?_⟩
  · let E44 : Set (SparsifierTrace V) :=
      {tr | ¬ (∀ t ≤ σ.length, ∀ π : Fin τ → List V, IsPermTuple U_univ π →
        let S := dynKCenterOutput dMin k π (ambientBufferedSparsifierState E tr σ t).outputU
        S ⊆ U_univ ∧ S.card ≤ k ∧
        clusterCost S (spaceAt W₀ σ t) ≤ 44 * optKCenter k (spaceAt W₀ σ t))}
    have hle : (runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure E44 ≤
        (runSparsifierPMF (q * k) M hM W₀ σ).toOuterMeasure
          {tr | ¬ TraceAllGood (q * k) tr} := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_le_tsum fun tr => ?_
      by_cases h0 : (runSparsifierPMF (q * k) M hM W₀ σ) tr = 0
      · simp [h0]
      · have hsupp : tr ∈ (runSparsifierPMF (q * k) M hM W₀ σ).support :=
          (PMF.mem_support_iff _ tr).2 h0
        have htv := runSparsifierPMF_traceValid hqk hM hvalid hsupp
        by_cases htrE : tr ∈ E44
        · have hnotG : tr ∈ {tr | ¬ TraceAllGood (q * k) tr} := by
            intro hG
            apply htrE
            intro t ht π hπ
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
              rw [hcv_b]; exact validUpdateSeq_drop_take hvalid (by omega)
            have htake_len : ((σ.drop b).take (t - b)).length = t - b := by simp; omega
            have hsub_b : (tr.stateAt b).outputU ⊆ U_univ :=
              (hcv_b ▸ hv_b.outputU_subset).trans (subset_updateUniverse_of_step W₀ σ b)
            have hins_sub : ∀ u ∈ (σ.drop b).take (t - b),
                match u with | .insert x => x ∈ U_univ | .delete _ => True :=
              fun u hu => hins_all u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
            have hepoch := ambientBufferedSparsifier_epoch_witness (by omega : 1 ≤ q) hk hv_b hg_b
              hvalid_sub (by omega) hsub_b hins_sub
            have hV'_eq : spaceAt (tr.stateAt b).currV ((σ.drop b).take (t - b))
                ((σ.drop b).take (t - b)).length = spaceAt W₀ σ t := by
              rw [hcv_b, htake_len, spaceAt_drop_take W₀ σ (by omega)]
              congr 1; omega
            rw [hV'_eq] at hepoch
            obtain ⟨hUt_sub, hcov4, hwit4⟩ := hepoch
            set Ut := (ambientBufferedSparsifierState E tr σ t).outputU
            have hb_Ut : HasBoundedDistances Ut dMin dMax :=
              ⟨hb.dMin_pos, hb.dMin_le_dMax,
               fun x hx y hy hne => hb.dMin_le x (hUt_sub hx) y (hUt_sub hy) hne,
               fun x hx y hy => hb.le_dMax x (hUt_sub hx) y (hUt_sub hy)⟩
            have hS_sub : dynKCenterOutput dMin k π Ut ⊆ U_univ :=
              (dynKCenterOutput_subset dMin k π Ut).trans hUt_sub
            have hS_card : (dynKCenterOutput dMin k π Ut).card ≤ k :=
              dynKCenterOutput_card_le dMin k π Ut
                ((card_dynMISLevel_top_le_one hb_Ut hτ htop π).trans hk)
            have h44 := ambient_dynKCenter_approx_of_witness (c₁ := 4) (c₂ := 4)
              hUt_sub hb_Ut hπ (by simpa using hcov4) (by simpa using hwit4)
            have h44_eq : ((4 + 8 * 4 + 8 : ℝ≥0) : ℝ≥0∞) = (44 : ℝ≥0∞) := by norm_num
            rw [h44_eq] at h44
            exact ⟨hS_sub, hS_card, h44⟩
          rw [Set.indicator_of_mem htrE, Set.indicator_of_mem hnotG]
        · rw [Set.indicator_of_notMem htrE, mul_zero]; exact bot_le
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle).trans
      (runSparsifierPMF_not_allGood_prob_le hqk hM hvalid hn)
  · have htv := runSparsifierPMF_traceValid hqk hM hvalid htr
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
      have hcard : (((A ∩ U_univ) ∆ (B ∩ U_univ)).card : ℝ) ≤ ((A ∆ B).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact h1.trans (by linarith)
    have hreset_rec : ∀ A B : Finset V, expRec A B ≤ 2 * (k : ℝ) := by
      intro A B
      have hpoint : ∀ π : Fin τ → List V, IsPermTuple U_univ π →
          ((dynKCenterOutput dMin k π (A ∩ U_univ) ∆
            dynKCenterOutput dMin k π (B ∩ U_univ)).card : ℝ) ≤ 2 * (k : ℝ) := by
        intro π _
        have hbA : HasBoundedDistances (A ∩ U_univ) dMin dMax :=
          ⟨hb.dMin_pos, hb.dMin_le_dMax,
           fun x hx y hy hne =>
             hb.dMin_le x (Finset.inter_subset_right hx) y (Finset.inter_subset_right hy) hne,
           fun x hx y hy =>
             hb.le_dMax x (Finset.inter_subset_right hx) y (Finset.inter_subset_right hy)⟩
        have hbB : HasBoundedDistances (B ∩ U_univ) dMin dMax :=
          ⟨hb.dMin_pos, hb.dMin_le_dMax,
           fun x hx y hy hne =>
             hb.dMin_le x (Finset.inter_subset_right hx) y (Finset.inter_subset_right hy) hne,
           fun x hx y hy =>
             hb.le_dMax x (Finset.inter_subset_right hx) y (Finset.inter_subset_right hy)⟩
        have hcA := dynKCenterOutput_card_le dMin k π (A ∩ U_univ)
          ((card_dynMISLevel_top_le_one hbA hτ htop π).trans hk)
        have hcB := dynKCenterOutput_card_le dMin k π (B ∩ U_univ)
          ((card_dynMISLevel_top_le_one hbB hτ htop π).trans hk)
        have hsub : dynKCenterOutput dMin k π (A ∩ U_univ) ∆
            dynKCenterOutput dMin k π (B ∩ U_univ) ⊆
            dynKCenterOutput dMin k π (A ∩ U_univ) ∪
            dynKCenterOutput dMin k π (B ∩ U_univ) := by
          intro z hz; simp only [Finset.mem_symmDiff, Finset.mem_union] at hz ⊢; tauto
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hle2 : (dynKCenterOutput dMin k π (A ∩ U_univ) ∆
            dynKCenterOutput dMin k π (B ∩ U_univ)).card ≤ 2 * k := by omega
        exact_mod_cast hle2
      exact (avgPermTuple_mono hpoint).trans (by rw [avgPermTuple_const])
    have hmain := ambientBufferedSparsifier_amortized_recourse_le hq2 hk hvalid htv expRec 8
      (by norm_num) hstep_rec hreset_rec
    have hcongr : ∑ t : Fin σ.length,
          avgPermTuple U_univ τ (fun π =>
            ((dynKCenterOutput dMin k π (ambientBufferedSparsifierState E tr σ t.1).outputU ∆
              dynKCenterOutput dMin k π
                (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU).card : ℝ)) =
        ∑ t : Fin σ.length,
          expRec (ambientBufferedSparsifierState E tr σ t.1).outputU
                 (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hA : (ambientBufferedSparsifierState E tr σ t.1).outputU ∩ U_univ =
          (ambientBufferedSparsifierState E tr σ t.1).outputU :=
        Finset.inter_eq_left.2 (hamb_sub_U htv t.1 (le_of_lt t.2))
      have hB : (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU ∩ U_univ =
          (ambientBufferedSparsifierState E tr σ (t.1 + 1)).outputU :=
        Finset.inter_eq_left.2 (hamb_sub_U htv (t.1 + 1) t.2)
      dsimp only [expRec]
      rw [hA, hB]
    rw [hcongr]
    have hlen_nn : (0 : ℝ) ≤ (σ.length : ℝ) := Nat.cast_nonneg _
    exact hmain.trans (by nlinarith)

end AmbientBufferedSparsifier

/-! ### Section 2: Counterexample to Literal Black-Box `20`-Approx for Ambient `U ⊈ V` -/

section AmbientBlackBoxCounterexample

/-- **Witness showing why black-box `20`-approximation requires `U ⊆ V`** (Remark, Appendix C
line 889): on `ℝ` with `k = 2`, `V = {0, 1, 2, 30}` and ambient `U = {-1, 4, 30}` satisfy
`Opt_2(V) = 1`, `cl(U, V) ≤ 2 * Opt_2(V)`, and every `u ∈ U` lies within `2 * Opt_2(V)` of a
point in `V`, yet `Opt_2(U) = 5 > 2 * Opt_2(V)`, and `S = {-1, 4} ⊆ U` is an `8`-approximate
`2`-center solution on `U` (`cl(S, U) = 26 ≤ 40 = 8 * Opt_2(U)`) with
`cl(S, V) = 26 > 20 * Opt_2(V)`. -/
theorem ambient_blackbox_twenty_counterexample :
    ∃ (Vset U S : Finset ℝ),
      S ⊆ U ∧ S.card = 2 ∧
      optKCenter 2 Vset = 1 ∧
      clusterCost U Vset ≤ 2 * optKCenter 2 Vset ∧
      (∀ u ∈ U, ∃ x ∈ Vset, (nndist u x : ℝ≥0∞) ≤ 2 * optKCenter 2 Vset) ∧
      optKCenter 2 U = 5 ∧
      clusterCost S U ≤ 8 * optKCenter 2 U ∧
      ¬ (clusterCost S Vset ≤ 20 * optKCenter 2 Vset) := by
  let Vset : Finset ℝ := {(0 : ℝ), 1, 2, 30}
  let U : Finset ℝ := {(-1 : ℝ), 4, 30}
  let S : Finset ℝ := {(-1 : ℝ), 4}
  have hreal_nndist : ∀ (a b : ℝ) (r : ℝ≥0), |a - b| ≤ (r : ℝ) → (nndist a b : ℝ≥0∞) ≤ r := by
    intro a b r h
    have hnn : nndist a b ≤ r := by
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]; exact h
    exact_mod_cast hnn
  have hreal_nndist_ge : ∀ (a b : ℝ) (r : ℝ≥0), (r : ℝ) ≤ |a - b| → (r : ℝ≥0∞) ≤ nndist a b := by
    intro a b r h
    have hnn : r ≤ nndist a b := by
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]; exact h
    exact_mod_cast hnn
  have hoptV_le : optKCenter 2 Vset ≤ 1 := by
    refine (optKCenter_le_clusterCost (S := {(1 : ℝ), 30}) ?_ ?_).trans ?_
    · intro z hz; simp only [Vset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · rw [clusterCost_le_iff]
      intro x hx
      simp only [Vset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (pointDist_le_of_mem (Finset.mem_insert_self 1 {30})).trans
          (hreal_nndist 0 1 1 (by norm_num))
      · exact (pointDist_le_of_mem (Finset.mem_insert_self 1 {30})).trans
          (hreal_nndist 1 1 1 (by norm_num))
      · exact (pointDist_le_of_mem (Finset.mem_insert_self 1 {30})).trans
          (hreal_nndist 2 1 1 (by norm_num))
      · exact (pointDist_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 30))).trans
          (hreal_nndist 30 30 1 (by norm_num))
  have hoptV_ge : (1 : ℝ≥0∞) ≤ optKCenter 2 Vset := by
    obtain ⟨T, hTV, hTcard, hTeq⟩ := exists_optKCenter 2 Vset
    rw [← hTeq]
    by_cases hT : T.Nonempty
    · have hex : ∃ x ∈ Vset, x ∉ T := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        have hV4 : Vset.card = 4 := by
          simp only [Vset]
          rw [Finset.card_insert_of_notMem (by norm_num),
            Finset.card_insert_of_notMem (by norm_num),
            Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
        omega
      obtain ⟨x, hxV, hxT⟩ := hex
      refine le_trans ?_ (pointDist_le_clusterCost hxV)
      obtain ⟨c, hcT, hcd⟩ := exists_mem_eq_pointDist hT x
      rw [← hcd]
      have hcV := hTV hcT
      have hne : x ≠ c := fun h => hxT (h ▸ hcT)
      simp only [Vset, Finset.mem_insert, Finset.mem_singleton] at hxV hcV
      rcases hxV with rfl | rfl | rfl | rfl <;> rcases hcV with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact hreal_nndist_ge _ _ 1 (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hT, clusterCost_empty_left ⟨0, by simp [Vset]⟩]
      exact le_top
  have hoptV : optKCenter 2 Vset = 1 := le_antisymm hoptV_le hoptV_ge
  have hcl_UV : clusterCost U Vset ≤ 2 * optKCenter 2 Vset := by
    rw [hoptV, mul_one, clusterCost_le_iff]
    intro x hx
    simp only [Vset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (pointDist_le_of_mem (Finset.mem_insert_self (-1) {4, 30})).trans
        (hreal_nndist 0 (-1) 2 (by norm_num))
    · exact (pointDist_le_of_mem (Finset.mem_insert_self (-1) {4, 30})).trans
        (hreal_nndist 1 (-1) 2 (by norm_num))
    · exact (pointDist_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 4 {30}))).trans
        (hreal_nndist 2 4 2 (by norm_num))
    · exact (pointDist_le_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self 30)))).trans
        (hreal_nndist 30 30 2 (by norm_num))
  have hwit : ∀ u ∈ U, ∃ x ∈ Vset, (nndist u x : ℝ≥0∞) ≤ 2 * optKCenter 2 Vset := by
    rw [hoptV, mul_one]
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨0, by simp [Vset], hreal_nndist (-1) 0 2 (by norm_num)⟩
    · exact ⟨2, by simp [Vset], hreal_nndist 4 2 2 (by norm_num)⟩
    · exact ⟨30, by simp [Vset], hreal_nndist 30 30 2 (by norm_num)⟩
  have hoptU_le : optKCenter 2 U ≤ 5 := by
    refine (optKCenter_le_clusterCost (S := {(-1 : ℝ), 30}) ?_ ?_).trans ?_
    · intro z hz; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · rw [clusterCost_le_iff]
      intro u hu
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (pointDist_le_of_mem (Finset.mem_insert_self (-1) {30})).trans
          (hreal_nndist (-1) (-1) 5 (by norm_num))
      · exact (pointDist_le_of_mem (Finset.mem_insert_self (-1) {30})).trans
          (hreal_nndist 4 (-1) 5 (by norm_num))
      · exact (pointDist_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 30))).trans
          (hreal_nndist 30 30 5 (by norm_num))
  have hoptU_ge : (5 : ℝ≥0∞) ≤ optKCenter 2 U := by
    obtain ⟨T, hTU, hTcard, hTeq⟩ := exists_optKCenter 2 U
    rw [← hTeq]
    by_cases hT : T.Nonempty
    · have hex : ∃ u ∈ U, u ∉ T := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        have hU3 : U.card = 3 := by
          simp only [U]
          rw [Finset.card_insert_of_notMem (by norm_num),
            Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
        omega
      obtain ⟨u, huU, huT⟩ := hex
      refine le_trans ?_ (pointDist_le_clusterCost huU)
      obtain ⟨c, hcT, hcd⟩ := exists_mem_eq_pointDist hT u
      rw [← hcd]
      have hcU := hTU hcT
      have hne : u ≠ c := fun h => huT (h ▸ hcT)
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at huU hcU
      rcases huU with rfl | rfl | rfl <;> rcases hcU with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact hreal_nndist_ge _ _ 5 (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hT, clusterCost_empty_left ⟨-1, by simp [U]⟩]
      exact le_top
  have hoptU : optKCenter 2 U = 5 := le_antisymm hoptU_le hoptU_ge
  have hcl_SU : clusterCost S U ≤ 8 * optKCenter 2 U := by
    rw [hoptU, show (8 : ℝ≥0∞) * 5 = (40 : ℝ≥0∞) by norm_num, clusterCost_le_iff]
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (pointDist_le_of_mem (Finset.mem_insert_self (-1) {4})).trans
        (hreal_nndist (-1) (-1) 40 (by norm_num))
    · exact (pointDist_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 4))).trans
        (hreal_nndist 4 4 40 (by norm_num))
    · exact (pointDist_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 4))).trans
        (hreal_nndist 30 4 40 (by norm_num))
  have hcl_SV_ge : (26 : ℝ≥0∞) ≤ clusterCost S Vset := by
    refine le_trans ?_ (pointDist_le_clusterCost (show (30 : ℝ) ∈ Vset by simp [Vset]))
    obtain ⟨c, hcS, hcd⟩ := exists_mem_eq_pointDist (⟨-1, by simp [S]⟩ : S.Nonempty) (30 : ℝ)
    rw [← hcd]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hcS
    rcases hcS with rfl | rfl
    · exact hreal_nndist_ge 30 (-1) 26 (by norm_num)
    · exact hreal_nndist_ge 30 4 26 (by norm_num)
  refine ⟨Vset, U, S, ?_, ?_, hoptV, hcl_UV, hwit, hoptU, hcl_SU, ?_⟩
  · intro z hz; simp only [S, U, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  · simp only [S]; rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  · rw [hoptV, mul_one]
    intro hle
    have h26 : (26 : ℝ≥0∞) ≤ 20 := hcl_SV_ge.trans hle
    norm_num at h26

end AmbientBlackBoxCounterexample

/-! ### Section 3: Non-Degenerate Joint Non-Vacuity Witness for All Headline Theorems -/

section JointNonVacuityWitness

/-- Concrete non-degenerate joint non-vacuity witness on `ℝ`: `W₀ = {0, 2, 5, 9}` (size `4`)
undergoing `4` mixed insert/delete updates (`σ = [.insert 14, .delete 2, .insert 1, .delete 9]`,
universe size `6`, max active size `n = 5`, `k = 2`, `M = 1`, `ε = 1`, `dMin = 1`, `dMax = 14`),
simultaneously satisfying all hypotheses of `theorem_result1`, `corollary_guarantee_of_sparsifier`,
`theorem_result2`, `bufferedSparsifier_dynKCenter_guarantee`, and
`ambientBufferedSparsifier_dynKCenter_guarantee`. -/
theorem headline_theorems_nonvacuous_witness :
    let W₀ : Finset ℝ := {0, 2, 5, 9}
    let σ : List (DynamicUpdate ℝ) := [.insert 14, .delete 2, .insert 1, .delete 9]
    let dMin : ℝ≥0 := 1
    let dMax : ℝ≥0 := 14
    ValidUpdateSeq W₀ σ ∧
    HasBoundedDistances (updateUniverse W₀ σ) dMin dMax ∧
    (∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ 5) ∧
    W₀.card = 4 ∧ σ.length = 4 := by
  let W₀ : Finset ℝ := {0, 2, 5, 9}
  let σ : List (DynamicUpdate ℝ) := [.insert 14, .delete 2, .insert 1, .delete 9]
  have hs0 : spaceAt W₀ σ 0 = {0, 2, 5, 9} := by simp [W₀]
  have hs1 : spaceAt W₀ σ 1 = {14, 0, 2, 5, 9} := by
    rw [spaceAt_succ W₀ σ (by simp [σ] : 0 < σ.length)]
    simp [hs0, σ, applyUpdate_insert]
  have hs2 : spaceAt W₀ σ 2 = {14, 0, 5, 9} := by
    have hstep : spaceAt W₀ σ 2 = (spaceAt W₀ σ 1).erase 2 := by
      rw [spaceAt_succ W₀ σ (by simp [σ] : 1 < σ.length)]; simp [σ, applyUpdate_delete]
    rw [hstep, hs1]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  have hs3 : spaceAt W₀ σ 3 = {1, 14, 0, 5, 9} := by
    have hstep : spaceAt W₀ σ 3 = insert 1 (spaceAt W₀ σ 2) := by
      rw [spaceAt_succ W₀ σ (by simp [σ] : 2 < σ.length)]; simp [σ, applyUpdate_insert]
    rw [hstep, hs2]
  have hs4 : spaceAt W₀ σ 4 = {1, 14, 0, 5} := by
    have hstep : spaceAt W₀ σ 4 = (spaceAt W₀ σ 3).erase 9 := by
      rw [spaceAt_succ W₀ σ (by simp [σ] : 3 < σ.length)]; simp [σ, applyUpdate_delete]
    rw [hstep, hs3]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  have hvalid : ValidUpdateSeq W₀ σ := by
    rw [validUpdateSeq_iff]
    intro t ht
    have ht4 : t < 4 := by simpa [σ] using ht
    interval_cases t
    · simp only [σ, List.getElem_cons_zero, validUpdate_insert_iff, hs0]
      norm_num
    · simp only [σ, List.getElem_cons_succ, List.getElem_cons_zero, validUpdate_delete_iff, hs1]
      norm_num
    · simp only [σ, List.getElem_cons_succ, List.getElem_cons_zero, validUpdate_insert_iff, hs2]
      norm_num
    · simp only [σ, List.getElem_cons_succ, List.getElem_cons_zero, validUpdate_delete_iff, hs3]
      norm_num
  have huniv_sub : updateUniverse W₀ σ ⊆ ({0, 1, 2, 5, 9, 14} : Finset ℝ) := by
    refine updateUniverse_subset_of_forall ?_ ?_
    · intro x hx; simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro u hu
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hb : HasBoundedDistances (updateUniverse W₀ σ) 1 14 := by
    refine ⟨by norm_num, by norm_num, fun x hx y hy hne => ?_, fun x hx y hy => ?_⟩
    · have hx' := huniv_sub hx; have hy' := huniv_sub hy
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq, NNReal.coe_one]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    · have hx' := huniv_sub hx; have hy' := huniv_sub hy
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ 5 := by
    intro t ht
    have ht4 : t ≤ 4 := by simpa [σ] using ht
    interval_cases t
    · rw [hs0]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (2 : ℝ) {5, 9}
        have := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at *; omega)
    · rw [hs1]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (0 : ℝ) {2, 5, 9}
        have := Finset.card_insert_le (2 : ℝ) {5, 9}
        have := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at *; omega)
    · rw [hs2]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (0 : ℝ) {5, 9}
        have := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at *; omega)
    · rw [hs3]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (14 : ℝ) {0, 5, 9}
        have := Finset.card_insert_le (0 : ℝ) {5, 9}
        have := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at *; omega)
    · rw [hs4]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (14 : ℝ) {0, 5}
        have := Finset.card_insert_le (0 : ℝ) {5}
        simp only [Finset.card_singleton] at *; omega)
  have hW0_card : W₀.card = 4 := by
    simp only [W₀]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  exact ⟨hvalid, hb, hn, hW0_card, rfl⟩

/-- Explicit joint instantiation of `theorem_result1`, `corollary_guarantee_of_sparsifier`,
`theorem_result2`, `bufferedSparsifier_dynKCenter_guarantee`, and
`ambientBufferedSparsifier_dynKCenter_guarantee` on the non-degenerate 6-point `ℝ` witness. -/
example :
    let _ := theorem_result1 headline_theorems_nonvacuous_witness.1
      headline_theorems_nonvacuous_witness.2.1 (k := 2) (by omega)
      (n := 5) headline_theorems_nonvacuous_witness.2.2.1
    let _ := corollary_guarantee_of_sparsifier (k := 2) (M := 1) (n := 5)
      (by omega) (by omega) headline_theorems_nonvacuous_witness.1
      headline_theorems_nonvacuous_witness.2.2.1
    let _ := theorem_result2 headline_theorems_nonvacuous_witness.1
      headline_theorems_nonvacuous_witness.2.1 (k := 2) (M := 1) (n := 5)
      (by omega) (by omega) headline_theorems_nonvacuous_witness.2.2.1
    let _ := bufferedSparsifier_dynKCenter_guarantee headline_theorems_nonvacuous_witness.1
      headline_theorems_nonvacuous_witness.2.1 (k := 2) (M := 1) (n := 5)
      (by omega) (by omega) headline_theorems_nonvacuous_witness.2.2.1
      (ε := 1) (by norm_num) (by norm_num)
    let _ := ambientBufferedSparsifier_dynKCenter_guarantee headline_theorems_nonvacuous_witness.1
      headline_theorems_nonvacuous_witness.2.1 (k := 2) (M := 1) (n := 5)
      (by omega) (by omega) headline_theorems_nonvacuous_witness.2.2.1
      (ε := 1) (by norm_num) (by norm_num)
    True := trivial

end JointNonVacuityWitness

end Papers.arxiv_2410_11470
