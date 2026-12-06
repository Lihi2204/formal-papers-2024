module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2412_15776.AmplificationCharacterization
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Autocatalytic Subnetworks in Chemical Reaction Networks: Formose and *E. coli* Case Studies

Formalizes the Chemical Reaction Network (CRN) case studies of Blanco, González, and Gagrani,
*Identifying Self-Amplifying Hypergraph Structures through Mathematical Optimization*
(`arXiv:2412.15776v2`, Section 6 and Appendix A), on `MultiDirectedHypergraph V A` under standard
Lean axioms.

## Main declarations
- Formose: `existsUnique_pos_trinomial_root`, `trinomialPosRoot`, `trinomialPosRoot_spec`,
  `formoseGreenCore`/`Autocat`/`Root`/`Core_analysis`,
  `formoseBlueCore`/`Autocat`/`Root`/`Core_analysis`,
  `formoseRedCore`/`Autocat`/`Root`/`Core_analysis`, `formose_cores_maf_strict_ranking`.
- Steady state: `maxAmpFactor_eq_one_and_not_selfAmplifying_of_steadyState_and_conservation`.
- *E. coli*: `ecoliGreenCore`/`Autocat`/`Root`/`Core_analysis`, `existsUnique_pos_ecoliGreen_root`,
  `ecoliAlg3Subnetwork`, `ecoliAlg3CoreSet`, `ecoliAlg3WitnessFlux`, `ecoliOrangeSubcore`/`Autocat`/
  `Subcore_analysis`, `ecoliAlg3Subnetwork_analysis`, `ecoliAlg3Subnetwork_phosphate_flow`,
  `ecoli_synergy_strict_ranking`.

## Source correspondence
- `arXiv:2412.15776v2`: Section 6 (Formose reaction network and *E. coli* core metabolism case
  studies) and Appendix A (Formose Green, Blue, and Red core tables; *E. coli* Green Core,
  Algorithm 2 13-reaction subnetwork, and embedded Orange Core tables).
-/

public section
open scoped ENNReal Finset
namespace Papers.arxiv_2412_15776
open MultiDirectedHypergraph

section Helpers
private def fullHypergraph {V A : Type*} [Fintype V] [Fintype A] (src tgt : A → Multiset V)
    (hs : ∀ a, src a ≠ 0) (ht : ∀ a, tgt a ≠ 0) : MultiDirectedHypergraph V A where
  nodes := Finset.univ; arcs := Finset.univ; src := src; tgt := tgt
  src_ne_zero a _ := hs a; tgt_ne_zero a _ := ht a
  src_subset_nodes _ _ _ _ := Finset.mem_univ _; tgt_subset_nodes _ _ _ _ := Finset.mem_univ _
  src_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
  tgt_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
private lemma inMult_eq_count {V A : Type*} [DecidableEq V] (H : MultiDirectedHypergraph V A)
    (v : V) (a : A) : H.inMult v a = Multiset.count v (H.src a) := by
  rw [inMult_def, Subsingleton.elim (Classical.decEq V) ‹_›]
private lemma outMult_eq_count {V A : Type*} [DecidableEq V] (H : MultiDirectedHypergraph V A)
    (v : V) (a : A) : H.outMult v a = Multiset.count v (H.tgt a) := by
  rw [outMult_def, Subsingleton.elim (Classical.decEq V) ‹_›]
private lemma eq_of_le_of_arcs_univ {V A : Type*} [Fintype V] {H'' H : MultiDirectedHypergraph V A}
    (hle : H'' ≤ H) (hn : H.nodes = Finset.univ) (harcs : ∀ a : A, a ∈ H''.arcs)
    (hcov : ∀ v : V, ∃ a : A, v ∈ H.src a ∨ v ∈ H.tgt a) : H'' = H :=
  le_antisymm hle (isSubhypergraph_iff.mpr ⟨hn ▸ fun v _ ↦ by
    obtain ⟨a, hs | ht⟩ := hcov v
    exacts [H''.src_subset_nodes (harcs a) ((hle.2.2 (harcs a)).1.symm ▸ hs),
      H''.tgt_subset_nodes (harcs a) ((hle.2.2 (harcs a)).2.symm ▸ ht)],
    fun a _ ↦ harcs a, fun a _ ↦ ⟨(hle.2.2 (harcs a)).1.symm, (hle.2.2 (harcs a)).2.symm⟩⟩)
private lemma ampFactor_le_ofReal_of_forall {V A : Type*} {H : MultiDirectedHypergraph V A}
    {M : Finset V} (hM : M.Nonempty) (hent : IsEntitySelfSufficient H M) {x : A → ℝ}
    (hx : x ∈ posIntensitySet H) {r : ℝ}
    (hbound : ∀ α : ℝ, 0 < α → (∀ v ∈ M, α * H.inFlow x v ≤ H.outFlow x v) → α ≤ r) :
    ampFactor H M x ≤ ENNReal.ofReal r := by
  obtain ⟨hpos, heq⟩ := hent.ampFactorReal_pos hM hx; rw [heq]
  refine ENNReal.ofReal_le_ofReal (hbound (ampFactorReal H M x) hpos fun v hv ↦
    (le_div_iff₀ (hent.inFlow_pos hx hv)).mp ?_)
  rw [ampFactorReal_apply]
  exact (Optimization.Fractional.le_genFracObj_iff_forall_mem hM).mp le_rfl v hv
private lemma ofReal_le_ampFactor_of_forall {V A : Type*} {H : MultiDirectedHypergraph V A}
    {M : Finset V} (hM : M.Nonempty) {x : A → ℝ} {r : ℝ} (hin : ∀ v ∈ M, 0 < H.inFlow x v)
    (hflow : ∀ v ∈ M, r * H.inFlow x v ≤ H.outFlow x v) : ENNReal.ofReal r ≤ ampFactor H M x := by
  rw [ampFactor_apply, ← Finset.inf'_eq_inf hM, Finset.le_inf'_iff]; intro v hv
  rw [nodeAmpRatio_apply, ← ENNReal.ofReal_div_of_pos (hin v hv)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (hin v hv)).mpr (hflow v hv))
end Helpers

section BranchedCycleAndFormose
private lemma exists_trinomial_root_aux {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    ∃ r : ℝ, (1 < r ∧ r < 2 ∧ r ^ k - r ^ m - 1 = 0 ∧
      ∀ {t : ℝ}, 0 ≤ t → (t ^ k - t ^ m - 1 ≤ 0 ↔ t ≤ r)) ∧
      ∀ y : ℝ, 0 < y ∧ y ^ k - y ^ m - 1 = 0 → y = r := by
  have hmono : ∀ {t₁ t₂ : ℝ}, 1 ≤ t₁ → t₁ < t₂ → t₁ ^ k - t₁ ^ m - 1 < t₂ ^ k - t₂ ^ m - 1 := by
    intro t₁ t₂ ht₁ hlt; set d := k - m; rw [show k = d + m by omega, pow_add, pow_add]
    have hd_lt : t₁ ^ d < t₂ ^ d := pow_lt_pow_left₀ hlt (by linarith) (by omega)
    have hm_lt : t₁ ^ m < t₂ ^ m := pow_lt_pow_left₀ hlt (by linarith) (by omega)
    have hid : (t₂ ^ d * t₂ ^ m - t₂ ^ m - 1) - (t₁ ^ d * t₁ ^ m - t₁ ^ m - 1) =
        (t₂ ^ d - 1) * (t₂ ^ m - t₁ ^ m) + (t₂ ^ d - t₁ ^ d) * t₁ ^ m := by ring
    nlinarith [one_le_pow₀ (n := m) ht₁, (one_le_pow₀ (n := d) ht₁).trans_lt hd_lt]
  have hneg : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ^ k - t ^ m - 1 < 0 := fun ht0 ht1 ↦ by
    linarith [pow_le_pow_of_le_one ht0 ht1 (show m ≤ k by omega)]
  have htwo : 0 < (2 : ℝ) ^ k - 2 ^ m - 1 := by
    have hm2 : (2 : ℝ) ≤ 2 ^ m := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    have hk2 : 2 * (2 : ℝ) ^ m ≤ 2 ^ k := (show 2 * (2 : ℝ) ^ m = 2 ^ (m + 1) by ring).trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)); linarith
  let f : ℝ → ℝ := fun t ↦ t ^ k - t ^ m - 1
  obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    (((continuous_pow k).sub (continuous_pow m) |>.sub continuous_const).continuousOn :
      ContinuousOn f (Set.Icc 1 2)) ⟨by simp, htwo.le⟩
  have hr1_lt : 1 < r := lt_of_le_of_ne hr1 fun h ↦ by
    rw [← h] at hfr; dsimp [f] at hfr; norm_num at hfr
  have hr2_lt : r < 2 := lt_of_le_of_ne hr2 fun h ↦ by rw [h] at hfr; dsimp [f] at hfr; linarith
  have hfr' : r ^ k - r ^ m - 1 = 0 := hfr
  have hiff : ∀ {t : ℝ}, 0 ≤ t → (t ^ k - t ^ m - 1 ≤ 0 ↔ t ≤ r) := fun {t} ht ↦
    ⟨fun _ ↦ by by_contra! hgt; linarith [hmono hr1 hgt], fun hle ↦ by
      rcases le_or_gt t 1 with ht1 | ht1; · exact (hneg ht ht1).le
      · rcases hle.eq_or_lt with rfl | hlt; exacts [hfr'.le, (hmono ht1.le hlt).le.trans hfr'.le]⟩
  refine ⟨r, ⟨hr1_lt, hr2_lt, hfr', hiff⟩, fun y ⟨hy_pos, hfy⟩ ↦ ?_⟩
  rcases le_or_gt y 1 with hy1 | hy1; · exfalso; linarith [hneg hy_pos.le hy1]
  exact ((hiff hy_pos.le).mp hfy.le).eq_or_lt.resolve_right fun hlt ↦ by linarith [hmono hy1.le hlt]
/-- For `1 ≤ m < k`, the trinomial `t ^ k - t ^ m - 1` has a unique positive real root. -/
theorem existsUnique_pos_trinomial_root {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    ∃! r : ℝ, 0 < r ∧ r ^ k - r ^ m - 1 = 0 :=
  let ⟨r, ⟨hr1, _, hreq, _⟩, huniq⟩ := exists_trinomial_root_aux hm hmk
  ⟨r, ⟨by linarith, hreq⟩, huniq⟩
/-- The unique positive real root of `t ^ k - t ^ m - 1 = 0` for `1 ≤ m < k`. -/
noncomputable def trinomialPosRoot (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) : ℝ :=
  (existsUnique_pos_trinomial_root hm hmk).choose
/-- `trinomialPosRoot k m hm hmk` lies strictly in `(1, 2)` and solves `r ^ k - r ^ m - 1 = 0`. -/
theorem trinomialPosRoot_spec {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    1 < trinomialPosRoot k m hm hmk ∧ trinomialPosRoot k m hm hmk < 2 ∧
      (trinomialPosRoot k m hm hmk) ^ k - (trinomialPosRoot k m hm hmk) ^ m - 1 = 0 := by
  obtain ⟨r₀, ⟨hr1, hr2, hreq, _⟩, huniq⟩ := exists_trinomial_root_aux hm hmk
  have heq : trinomialPosRoot k m hm hmk = r₀ :=
    huniq _ (existsUnique_pos_trinomial_root hm hmk).choose_spec.1; rw [heq]; exact ⟨hr1, hr2, hreq⟩
private lemma trinomial_le_zero_iff {k m : ℕ} (hm : 1 ≤ m) (hmk : m < k) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k - t ^ m - 1 ≤ 0 ↔ t ≤ trinomialPosRoot k m hm hmk := by
  obtain ⟨r₀, ⟨_, _, _, hiff⟩, huniq⟩ := exists_trinomial_root_aux hm hmk
  have heq : trinomialPosRoot k m hm hmk = r₀ :=
    huniq _ (existsUnique_pos_trinomial_root hm hmk).choose_spec.1; rw [heq]; exact hiff ht
private def branchedCycleCore (k b : ℕ) (foodArcs : Finset (Fin k)) (hbk : b < k) :
    MultiDirectedHypergraph (Fin (k + 1)) (Fin k) := fullHypergraph
  (fun a ↦ if a ∈ foodArcs then {⟨a.1, by omega⟩, ⟨k, by omega⟩} else {⟨a.1, by omega⟩})
  (fun a ↦ if a.1 < k - 1 then {⟨a.1 + 1, by omega⟩} else {⟨0, by omega⟩, ⟨b, by omega⟩})
  (fun a ↦ by split_ifs <;> simp) (fun a ↦ by split_ifs <;> simp)
private def branchedCoreSet (k : ℕ) : Finset (Fin (k + 1)) := Finset.filter (·.1 < k) Finset.univ
private lemma branchedCycle_inMult {k b : ℕ} {foodArcs : Finset (Fin k)} {hbk : b < k}
    (v : Fin (k + 1)) (hv : v.1 < k) (a : Fin k) :
    (branchedCycleCore k b foodArcs hbk).inMult v a = if a = ⟨v.1, hv⟩ then 1 else 0 := by
  rw [inMult_eq_count]; dsimp [branchedCycleCore, fullHypergraph]; by_cases hf : a ∈ foodArcs
  · simp only [hf, ↓reduceIte, Multiset.count_cons, Multiset.count_singleton, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [hf, ↓reduceIte, Multiset.count_singleton, Fin.ext_iff]; split_ifs <;> omega
private lemma branchedCycle_outMult_core {k b : ℕ} {foodArcs : Finset (Fin k)} (hb : 1 ≤ b)
    (hbk : b < k) (v : Fin (k + 1)) (hv : v.1 < k) (a : Fin k) :
    (branchedCycleCore k b foodArcs hbk).outMult v a = (if v.1 ≠ 0 ∧ a.1 = v.1 - 1 then 1 else 0) +
      (if (v.1 = 0 ∨ v.1 = b) ∧ a.1 = k - 1 then 1 else 0) := by
  rcases v with ⟨v, hv'⟩; rcases a with ⟨a, ha'⟩; rw [outMult_eq_count]
  dsimp [branchedCycleCore, fullHypergraph] at hv ⊢; by_cases ha : a < k - 1
  · simp only [ha, ↓reduceIte, Multiset.count_singleton, Fin.mk.injEq]; split_ifs <;> omega
  · have h0 : (⟨v, hv'⟩ : Fin (k + 1)) = 0 ↔ v = 0 :=
      ⟨fun h ↦ by simpa using congrArg Fin.val h, fun h ↦ Fin.ext (by simpa using h)⟩
    simp only [ha, ↓reduceIte, Multiset.count_cons, Multiset.count_singleton, h0, Fin.mk.injEq]
    split_ifs <;> omega
private lemma branchedCycle_inFlow {k b : ℕ} {foodArcs : Finset (Fin k)} {hbk : b < k}
    (x : Fin k → ℝ) (v : Fin (k + 1)) (hv : v.1 < k) :
    (branchedCycleCore k b foodArcs hbk).inFlow x v = x ⟨v.1, hv⟩ := by
  rw [inFlow_def]; change ∑ a ∈ Finset.univ, _ = _; simp [branchedCycle_inMult v hv]
private lemma branchedCycle_outFlow {k b : ℕ} {foodArcs : Finset (Fin k)} (hb : 1 ≤ b)
    (hbk : b < k) (x : Fin k → ℝ) (v : Fin (k + 1)) (hv : v.1 < k) :
    (branchedCycleCore k b foodArcs hbk).outFlow x v =
      (if v.1 ≠ 0 then x ⟨v.1 - 1, by omega⟩ else 0) +
        (if v.1 = 0 ∨ v.1 = b then x ⟨k - 1, by omega⟩ else 0) := by
  rw [outFlow_def]; change ∑ a ∈ Finset.univ, _ = _
  have hterm : ∀ a : Fin k, ((branchedCycleCore k b foodArcs hbk).outMult v a : ℝ) * x a =
      (if a = ⟨v.1 - 1, by omega⟩ then if v.1 ≠ 0 then x a else 0 else 0) +
        (if a = ⟨k - 1, by omega⟩ then if v.1 = 0 ∨ v.1 = b then x a else 0 else 0) := by
    rintro ⟨a, ha_lt⟩; rw [branchedCycle_outMult_core hb hbk v hv ⟨a, ha_lt⟩]
    simp only [Fin.mk.injEq]; dsimp; push_cast; split_ifs <;> first | omega | ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
private lemma branchedCycle_isSelfSufficient {k b : ℕ} {foodArcs : Finset (Fin k)} (hb : 1 ≤ b)
    (hbk : b < k) : IsSelfSufficient (branchedCycleCore k b foodArcs hbk) (branchedCoreSet k) := by
  rw [isSelfSufficient_iff, isArcSelfSufficient_iff, isEntitySelfSufficient_iff]
  have hmem : ∀ {j : ℕ} (hj : j < k), (⟨j, by omega⟩ : Fin (k + 1)) ∈ branchedCoreSet k :=
    fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  refine ⟨fun _ _ ↦ Finset.mem_univ _, fun a _ ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · have := a.2; by_cases hlt : a.1 < k - 1
    · exact ⟨⟨a.1 + 1, by omega⟩, hmem (by omega),
        by rw [branchedCycle_outMult_core hb hbk ⟨a.1 + 1, by omega⟩ (by dsimp; omega) a]; simp⟩
    · exact ⟨⟨0, by omega⟩, hmem (by omega), by
        rw [branchedCycle_outMult_core hb hbk ⟨0, by omega⟩ (by dsimp; omega) a]
        dsimp; simp [show a.1 = k - 1 by omega]⟩
  · exact ⟨⟨a.1, by omega⟩, hmem a.2, by rw [branchedCycle_inMult ⟨a.1, by omega⟩ a.2 a]; simp⟩
  · have hvk : v.1 < k := (Finset.mem_filter.mp hv).2
    refine ⟨?_, ⟨v.1, hvk⟩, Finset.mem_univ _, by rw [branchedCycle_inMult v hvk]; simp⟩
    by_cases hv0 : v.1 = 0
    · exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _,
        by rw [branchedCycle_outMult_core hb hbk v hvk ⟨k - 1, by omega⟩]; dsimp; simp [hv0]⟩
    · exact ⟨⟨v.1 - 1, by omega⟩, Finset.mem_univ _,
        by rw [branchedCycle_outMult_core hb hbk v hvk ⟨v.1 - 1, by omega⟩]; dsimp; simp [hv0]⟩
private lemma branchedCycle_maxAmpFactor {k b : ℕ} {foodArcs : Finset (Fin k)} (hb : 1 ≤ b)
    (hbk : b < k) : maxAmpFactor (branchedCycleCore k b foodArcs hbk) (branchedCoreSet k) =
      ENNReal.ofReal (trinomialPosRoot k b hb hbk) := by
  set H := branchedCycleCore k b foodArcs hbk; set M := branchedCoreSet k
  set r := trinomialPosRoot k b hb hbk; obtain ⟨hr1, _, _⟩ := trinomialPosRoot_spec hb hbk
  have hM : M.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨by simp, by dsimp; omega⟩⟩
  have hss := branchedCycle_isSelfSufficient (foodArcs := foodArcs) hb hbk; apply le_antisymm
  · rw [maxAmpFactor_def]; refine sSup_le fun _ ⟨x, hx, he⟩ ↦ he ▸ ?_
    refine ampFactor_le_ofReal_of_forall hM hss.entitySelfSufficient hx fun α hα hflow ↦ ?_
    let last : Fin k := ⟨k - 1, by omega⟩
    have hx_last : 0 < x last := mem_posIntensitySet_iff.mp hx last (Finset.mem_univ last)
    have hchain : ∀ j (hj : j < k),
        α ^ (j + 1) * x ⟨j, hj⟩ ≤ x last + if b ≤ j then α ^ b * x last else 0 := by
      intro j; induction j with
      | zero =>
        intro hj; have h0 := hflow ⟨0, by omega⟩ (Finset.mem_filter.mpr ⟨by simp, by dsimp; omega⟩)
        rw [branchedCycle_inFlow x _ (by dsimp; omega),
          branchedCycle_outFlow hb hbk x _ (by dsimp; omega)] at h0
        simpa [show ¬ b ≤ 0 by omega, last] using h0
      | succ j ih =>
        intro hj
        have hv := hflow ⟨j + 1, by omega⟩ (Finset.mem_filter.mpr ⟨by simp, by dsimp; omega⟩)
        rw [branchedCycle_inFlow x _ (by dsimp; omega),
          branchedCycle_outFlow hb hbk x _ (by dsimp; omega)] at hv
        simp only [ne_eq, show j + 1 ≠ 0 by omega, not_false_eq_true, ↓reduceIte, false_or,
          Nat.add_sub_cancel] at hv
        have hmul := mul_le_mul_of_nonneg_left hv (pow_nonneg hα.le (j + 1))
        have h_ih := ih (by omega)
        rw [show α ^ (j + 1 + 1) * x ⟨j + 1, hj⟩ = α ^ (j + 1) * (α * x ⟨j + 1, hj⟩) by ring]
        by_cases hjb : j + 1 = b <;> split_ifs at hmul h_ih ⊢ <;> try omega
        · rw [congrArg (α ^ ·) hjb] at hmul h_ih ⊢
          linarith [show x ⟨k - 1, by omega⟩ = x last from rfl]
        · linarith
        · linarith
    have hlast := hchain (k - 1) (by omega)
    simp only [show k - 1 + 1 = k by omega, show b ≤ k - 1 by omega, ↓reduceIte] at hlast
    exact (trinomial_le_zero_iff hb hbk hα.le).mp
      (by nlinarith [show x ⟨k - 1, by omega⟩ = x last from rfl])
  · let xOpt : Fin k → ℝ := fun a ↦ if a.1 < b then r ^ (b - 1 - a.1) else r ^ (k + b - 1 - a.1)
    have hxOpt : xOpt ∈ posIntensitySet H :=
      mem_posIntensitySet_iff.mpr fun a _ ↦ by simp only [xOpt]; split_ifs <;> positivity
    refine le_trans (ofReal_le_ampFactor_of_forall hM (fun v hv ↦
      hss.entitySelfSufficient.inFlow_pos hxOpt hv) fun v hv ↦ ?_) (le_maxAmpFactor hxOpt)
    have hvk : v.1 < k := (Finset.mem_filter.mp hv).2
    rw [branchedCycle_inFlow xOpt v hvk, branchedCycle_outFlow hb hbk xOpt v hvk]
    dsimp only [xOpt]; split_ifs <;> try omega
    · rw [show b - 1 - (v.1 - 1) = b - 1 - v.1 + 1 by omega, pow_succ']; linarith
    · rw [show b - 1 - v.1 = b - 1 by omega, show k + b - 1 - (k - 1) = b by omega,
        ← pow_succ' r (b - 1), show b - 1 + 1 = b by omega]; linarith
    · rw [show b - 1 - (v.1 - 1) = 0 by omega, pow_zero, show k + b - 1 - v.1 = k - 1 by omega,
        show k + b - 1 - (k - 1) = b by omega, ← pow_succ' r (k - 1),
        show k - 1 + 1 = k by omega]; linarith
    · rw [show k + b - 1 - (v.1 - 1) = k + b - 1 - v.1 + 1 by omega, pow_succ']; linarith
private lemma branchedCycle_isMinimallySelfAmplifying {k b : ℕ} {foodArcs : Finset (Fin k)}
    (hb : 1 ≤ b) (hbk : b < k) (hfood : foodArcs.Nonempty) :
    IsMinimallySelfAmplifying (branchedCycleCore k b foodArcs hbk)
      (branchedCycleCore k b foodArcs hbk) (branchedCoreSet k) := by
  set H := branchedCycleCore k b foodArcs hbk; set M := branchedCoreSet k
  have hM : M.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨by simp, by dsimp; omega⟩⟩
  have hss := branchedCycle_isSelfSufficient (foodArcs := foodArcs) hb hbk
  obtain ⟨hr1, _, _⟩ := trinomialPosRoot_spec hb hbk; have hsa : IsSelfAmplifying H H M :=
    isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor le_rfl hM hss
      (by rw [branchedCycle_maxAmpFactor hb hbk]; exact ENNReal.one_lt_ofReal.mpr hr1)
  rw [isMinimallySelfAmplifying_iff]; refine ⟨hM, hsa, fun H'' M'' hM'' hM''_sub hsa'' ↦ ?_⟩
  have hle := hsa''.le
  have hent := isEntitySelfSufficient_iff.mp hsa''.selfSufficient.entitySelfSufficient
  have harc := isArcSelfSufficient_iff.mp hsa''.selfSufficient.arcSelfSufficient
  have hM''_core : ∀ v ∈ M'', v.1 < k := fun v hv ↦ by
    by_contra! hge; obtain ⟨a, ha, hpos⟩ := (hent v hv).1
    have hfk : H.outMult ⟨k, by omega⟩ a = 0 := by
      rw [outMult_eq_zero_iff]; dsimp [H, branchedCycleCore, fullHypergraph]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    rw [hle.outMult_eq ha, show v = ⟨k, by omega⟩ from Fin.ext (by dsimp; have := v.2; omega),
      hfk] at hpos; exact Nat.lt_irrefl 0 hpos
  have hmem_arc : ∀ v ∈ M'', ∀ (hv : v.1 < k), (⟨v.1, hv⟩ : Fin k) ∈ H''.arcs := fun v hv hvk ↦ by
    obtain ⟨a, ha, hpos⟩ := (hent v hv).2
    rw [hle.inMult_eq ha, branchedCycle_inMult v hvk a] at hpos
    split_ifs at hpos with heq; exacts [heq ▸ ha, absurd hpos (Nat.lt_irrefl 0)]
  have hmem_node : ∀ a ∈ H''.arcs, (⟨a.1, by omega⟩ : Fin (k + 1)) ∈ M'' := fun a ha ↦ by
    obtain ⟨v', hv', hpos⟩ := (harc a ha).2
    rw [hle.inMult_eq ha, branchedCycle_inMult v' (hM''_core v' hv') a] at hpos
    split_ifs at hpos with heq
    exacts [by rwa [show (⟨a.1, by omega⟩ : Fin (k + 1)) = v' from Fin.ext (by subst heq; rfl)],
      absurd hpos (Nat.lt_irrefl 0)]
  have hzero_mem : (⟨0, by omega⟩ : Fin (k + 1)) ∈ M'' := by
    by_contra h0; apply (isNetPosRealizable_iff_not_exists_semipos_conservation H'' M'').mp
      hsa''.netPosRealizable; obtain ⟨v₀, hv₀⟩ := hM''
    refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, ⟨v₀, hv₀, zero_lt_one⟩, fun a ha ↦ ?_⟩
    have hin_ge : 1 ≤ ∑ v ∈ M'', H''.inMult v a :=
      le_trans (by rw [hle.inMult_eq ha, branchedCycle_inMult ⟨a.1, by omega⟩ a.2 a]; simp)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hmem_node a ha))
    let w₀ : Fin (k + 1) := if a.1 < k - 1 then ⟨a.1 + 1, by omega⟩ else ⟨b, by omega⟩
    have hpt : ∀ v ∈ M'', H''.outMult v a ≤ if v = w₀ then 1 else 0 := fun ⟨v, hv_lt⟩ hv ↦ by
      have hv0 : v ≠ 0 := fun h ↦ by subst h; exact h0 hv
      have hvk : v < k := hM''_core ⟨v, hv_lt⟩ hv; have := a.2
      rw [hle.outMult_eq ha, branchedCycle_outMult_core hb hbk ⟨v, hv_lt⟩ hvk a]
      by_cases hlt : a.1 < k - 1 <;>
        (simp only [w₀, hlt, ↓reduceIte, Fin.mk.injEq]; dsimp; split_ifs <;> omega)
    have hout_le : ∑ v ∈ M'', H''.outMult v a ≤ 1 :=
      (Finset.sum_le_sum hpt).trans (by rw [Finset.sum_ite_eq']; split_ifs <;> omega)
    rw [show ∑ v ∈ M'', (1 : ℝ) * (H''.netMult v a : ℝ) = ((∑ v ∈ M'', H''.outMult v a : ℕ) : ℝ)
      - ((∑ v ∈ M'', H''.inMult v a : ℕ) : ℝ) by simp [netMult_def, Finset.sum_sub_distrib]]
    linarith [(show (1 : ℝ) ≤ (∑ v ∈ M'', H''.inMult v a : ℕ) from by exact_mod_cast hin_ge),
      (show ((∑ v ∈ M'', H''.outMult v a : ℕ) : ℝ) ≤ 1 from by exact_mod_cast hout_le)]
  have hall : ∀ j (hj : j < k),
      (⟨j, by omega⟩ : Fin (k + 1)) ∈ M'' ∧ (⟨j, hj⟩ : Fin k) ∈ H''.arcs := by
    intro j; induction j with
    | zero => intro hj; exact ⟨hzero_mem, hmem_arc _ hzero_mem hj⟩
    | succ j ih =>
      intro hj; have ha : (⟨j, by omega⟩ : Fin k) ∈ H''.arcs := (ih (by omega)).2
      obtain ⟨u, hu, hpos⟩ := (harc _ ha).1
      rw [hle.outMult_eq ha,
        branchedCycle_outMult_core hb hbk u (hM''_core u hu) ⟨j, by omega⟩] at hpos
      have hu_eq : (⟨j + 1, by omega⟩ : Fin (k + 1)) = u :=
        Fin.ext (by dsimp at hpos ⊢; split_ifs at hpos <;> omega)
      rw [← hu_eq] at hu; exact ⟨hu, hmem_arc _ hu hj⟩
  have hHeq : H'' = H := eq_of_le_of_arcs_univ hle rfl (fun a ↦ (hall a.1 a.2).2) fun v ↦ by
    by_cases hvk : v.1 < k
    · refine ⟨⟨v.1, hvk⟩, Or.inl ?_⟩
      dsimp [H, branchedCycleCore, fullHypergraph]; split_ifs <;> simp [Fin.ext_iff]
    · obtain ⟨a₀, ha₀⟩ := hfood; refine ⟨a₀, Or.inl ?_⟩
      dsimp [H, branchedCycleCore, fullHypergraph]; simp [ha₀, Fin.ext_iff]; have := v.2; omega
  refine ⟨congrArg MultiDirectedHypergraph.arcs hHeq, Finset.Subset.antisymm hM''_sub fun v hv ↦ ?_⟩
  have hvk : v.1 < k := (Finset.mem_filter.mp hv).2
  simpa using (hall v.1 hvk).1
private lemma branchedCycle_bundle {k b : ℕ} {foodArcs : Finset (Fin k)} (hb : 1 ≤ b)
    (hbk : b < k) (hfood : foodArcs.Nonempty) {lo hi : ℝ} (hlo0 : 0 ≤ lo)
    (hlo : lo ^ k - lo ^ b - 1 < 0) (hhi : 0 < hi ^ k - hi ^ b - 1) (hlh : lo < hi) :
    let H := branchedCycleCore k b foodArcs hbk; let M := branchedCoreSet k
    let r := trinomialPosRoot k b hb hbk
    IsSelfSufficient H M ∧ IsSelfAmplifying H H M ∧ IsMinimallySelfAmplifying H H M ∧
      maxAmpFactor H M = ENNReal.ofReal r ∧ r ^ k - r ^ b - 1 = 0 ∧ lo < r ∧ r < hi := by
  have hmin := branchedCycle_isMinimallySelfAmplifying (foodArcs := foodArcs) hb hbk hfood
  obtain ⟨_, _, hreq⟩ := trinomialPosRoot_spec hb hbk
  have hlo' : lo < trinomialPosRoot k b hb hbk := lt_of_le_of_ne
    ((trinomial_le_zero_iff hb hbk hlo0).mp hlo.le) (fun heq ↦ by rw [heq] at hlo; linarith)
  have hhi' : trinomialPosRoot k b hb hbk < hi := by
    by_contra! hge; linarith [(trinomial_le_zero_iff hb hbk (by linarith)).mpr hge]
  exact ⟨(isMinimallySelfAmplifying_iff.mp hmin).2.1.selfSufficient,
    (isMinimallySelfAmplifying_iff.mp hmin).2.1, hmin, branchedCycle_maxAmpFactor hb hbk,
    hreq, hlo', hhi'⟩
/-- Seven-sugar, seven-reaction Formose green autocatalytic core on `Fin 8` and `Fin 7`. -/
def formoseGreenCore : MultiDirectedHypergraph (Fin 8) (Fin 7) :=
  branchedCycleCore 7 3 {1, 3, 5} (by decide)
/-- The seven autocatalytic sugar species `{v : Fin 8 | v.1 < 7}` of `formoseGreenCore`. -/
def formoseGreenAutocat : Finset (Fin 8) := branchedCoreSet 7
/-- Unique positive root of `α ^ 7 - α ^ 3 - 1 = 0`, equal to the MAF of `formoseGreenCore`. -/
noncomputable def formoseGreenRoot : ℝ := trinomialPosRoot 7 3 (by decide) (by decide)
/-- Minimal self-amplification, exact MAF, trinomial equation, and bounds for `formoseGreenCore`. -/
theorem formoseGreenCore_analysis : IsSelfSufficient formoseGreenCore formoseGreenAutocat ∧
    IsSelfAmplifying formoseGreenCore formoseGreenCore formoseGreenAutocat ∧
    IsMinimallySelfAmplifying formoseGreenCore formoseGreenCore formoseGreenAutocat ∧
    maxAmpFactor formoseGreenCore formoseGreenAutocat = ENNReal.ofReal formoseGreenRoot ∧
    formoseGreenRoot ^ 7 - formoseGreenRoot ^ 3 - 1 = 0 ∧
    (1138 : ℝ) / 1000 < formoseGreenRoot ∧ formoseGreenRoot < (1139 : ℝ) / 1000 :=
  branchedCycle_bundle (k := 7) (b := 3) (foodArcs := {1, 3, 5}) (by decide) (by decide)
    ⟨1, by decide⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Seven-sugar, seven-reaction Formose blue autocatalytic core on `Fin 8` and `Fin 7`. -/
def formoseBlueCore : MultiDirectedHypergraph (Fin 8) (Fin 7) :=
  branchedCycleCore 7 1 {1, 3, 5} (by decide)
/-- The seven autocatalytic sugar species `{v : Fin 8 | v.1 < 7}` of `formoseBlueCore`. -/
def formoseBlueAutocat : Finset (Fin 8) := branchedCoreSet 7
/-- Unique positive root of `α ^ 7 - α - 1 = 0`, equal to the MAF of `formoseBlueCore`. -/
noncomputable def formoseBlueRoot : ℝ := trinomialPosRoot 7 1 (by decide) (by decide)
/-- Minimal self-amplification, exact MAF, trinomial equation, and bounds for `formoseBlueCore`. -/
theorem formoseBlueCore_analysis : IsSelfSufficient formoseBlueCore formoseBlueAutocat ∧
    IsSelfAmplifying formoseBlueCore formoseBlueCore formoseBlueAutocat ∧
    IsMinimallySelfAmplifying formoseBlueCore formoseBlueCore formoseBlueAutocat ∧
    maxAmpFactor formoseBlueCore formoseBlueAutocat = ENNReal.ofReal formoseBlueRoot ∧
    formoseBlueRoot ^ 7 - formoseBlueRoot - 1 = 0 ∧
    (1112 : ℝ) / 1000 < formoseBlueRoot ∧ formoseBlueRoot < (1113 : ℝ) / 1000 := by
  obtain ⟨hss, hsa, hmin, hmaf, hreq1, hlo, hhi⟩ := branchedCycle_bundle (k := 7) (b := 1)
    (foodArcs := {1, 3, 5}) (by decide) (by decide) ⟨1, by decide⟩ (lo := 1112 / 1000)
    (hi := 1113 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hreq : formoseBlueRoot ^ 7 - formoseBlueRoot ^ 1 - 1 = 0 := hreq1
  exact ⟨hss, hsa, hmin, hmaf, by rwa [pow_one] at hreq, hlo, hhi⟩
/-- Eleven-sugar, eleven-reaction Formose red autocatalytic core on `Fin 12` and `Fin 11`. -/
def formoseRedCore : MultiDirectedHypergraph (Fin 12) (Fin 11) :=
  branchedCycleCore 11 7 {1, 3, 5, 7, 9} (by decide)
/-- The eleven autocatalytic sugar species `{v : Fin 12 | v.1 < 11}` of `formoseRedCore`. -/
def formoseRedAutocat : Finset (Fin 12) := branchedCoreSet 11
/-- Unique positive root of `α ^ 11 - α ^ 7 - 1 = 0`, equal to the MAF of `formoseRedCore`. -/
noncomputable def formoseRedRoot : ℝ := trinomialPosRoot 11 7 (by decide) (by decide)
/-- Minimal self-amplification, exact MAF, trinomial equation, and bounds for `formoseRedCore`. -/
theorem formoseRedCore_analysis : IsSelfSufficient formoseRedCore formoseRedAutocat ∧
    IsSelfAmplifying formoseRedCore formoseRedCore formoseRedAutocat ∧
    IsMinimallySelfAmplifying formoseRedCore formoseRedCore formoseRedAutocat ∧
    maxAmpFactor formoseRedCore formoseRedAutocat = ENNReal.ofReal formoseRedRoot ∧
    formoseRedRoot ^ 11 - formoseRedRoot ^ 7 - 1 = 0 ∧
    (1105 : ℝ) / 1000 < formoseRedRoot ∧ formoseRedRoot < (1106 : ℝ) / 1000 :=
  branchedCycle_bundle (k := 11) (b := 7) (foodArcs := {1, 3, 5, 7, 9}) (by decide) (by decide)
    ⟨1, by decide⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Strict inverse-complexity MAF hierarchy across the three Formose cores. -/
theorem formose_cores_maf_strict_ranking : 1 < maxAmpFactor formoseRedCore formoseRedAutocat ∧
    maxAmpFactor formoseRedCore formoseRedAutocat <
      maxAmpFactor formoseBlueCore formoseBlueAutocat ∧
    maxAmpFactor formoseBlueCore formoseBlueAutocat <
      maxAmpFactor formoseGreenCore formoseGreenAutocat := by
  rw [formoseRedCore_analysis.2.2.2.1, formoseBlueCore_analysis.2.2.2.1,
    formoseGreenCore_analysis.2.2.2.1]
  have hrl := formoseRedCore_analysis.2.2.2.2.2.1; have hru := formoseRedCore_analysis.2.2.2.2.2.2
  have hbl := formoseBlueCore_analysis.2.2.2.2.2.1; have hbu := formoseBlueCore_analysis.2.2.2.2.2.2
  have hgl := formoseGreenCore_analysis.2.2.2.2.2.1
  exact ⟨ENNReal.one_lt_ofReal.mpr (by linarith),
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith),
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)⟩
end BranchedCycleAndFormose

section SteadyStateConservation
/-- Any entity-self-sufficient subhypergraph `H'` on a nonempty species set `M` admitting both a
positive steady-state flux and a strictly positive conservation law has `maxAmpFactor H' M = 1`
and is not self-amplifying in any ambient hypergraph `H`. -/
theorem maxAmpFactor_eq_one_and_not_selfAmplifying_of_steadyState_and_conservation
    {V A : Type*} {H H' : MultiDirectedHypergraph V A} {M : Finset V} (hM : M.Nonempty)
    (hent : IsEntitySelfSufficient H' M) {x₀ : A → ℝ} (hx₀ : x₀ ∈ posIntensitySet H')
    (hsteady : ∀ v ∈ M, H'.netFlow x₀ v = 0) {y : V → ℝ} (hy : ∀ v ∈ M, 0 < y v)
    (hcons : ∀ a ∈ H'.arcs, ∑ v ∈ M, y v * (H'.netMult v a : ℝ) = 0) :
    maxAmpFactor H' M = 1 ∧ ¬ IsSelfAmplifying H H' M := by
  have hmaf : maxAmpFactor H' M = 1 := le_antisymm (by
    by_contra! hgt; have ⟨v₀, hv₀⟩ := hM
    exact (isNetPosRealizable_iff_not_exists_semipos_conservation H' M).mp
      ((isNetPosRealizable_iff_one_lt_maxAmpFactor hM).mpr hgt)
      ⟨y, fun v hv ↦ (hy v hv).le, ⟨v₀, hv₀, hy v₀ hv₀⟩, fun a ha ↦ (hcons a ha).le⟩)
    (le_trans (by
      rw [ampFactor_apply, ← Finset.inf'_eq_inf hM, Finset.le_inf'_iff]; intro v hv
      have hin : 0 < H'.inFlow x₀ v := hent.inFlow_pos hx₀ hv
      have hout : H'.outFlow x₀ v = H'.inFlow x₀ v := by
        linarith [hsteady v hv, H'.netFlow_eq_outFlow_sub_inFlow x₀ v]
      rw [nodeAmpRatio_apply, hout, ← ENNReal.ofReal_div_of_pos hin, div_self hin.ne']
      simp [ENNReal.ofReal_one]) (le_maxAmpFactor hx₀))
  exact ⟨hmaf, fun hsa ↦
    lt_irrefl 1 (hmaf ▸ (one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying hM hsa).1)⟩
end SteadyStateConservation

section EcoliMetabolism
/-- Eleven-species, three-reaction *E. coli* green autocatalytic core (`0:atp_c, 1:h_c, 2:pi_c`). -/
def ecoliGreenCore : MultiDirectedHypergraph (Fin 11) (Fin 3) := fullHypergraph
  ![{3, 2, 5, 5, 5, 5}, {3, 1, 4}, {0, 6, 7}] ![{0, 1, 1, 1, 9}, {0, 8}, {3, 1, 2, 10}]
  (fun a ↦ by fin_cases a <;> simp) (fun a ↦ by fin_cases a <;> simp)
/-- The autocatalytic species subset `{0, 1, 2}` (`{atp_c, h_c, pi_c}`) of `ecoliGreenCore`. -/
def ecoliGreenAutocat : Finset (Fin 11) := {0, 1, 2}
private def egIn : Fin 11 → Fin 3 → ℕ
  | 2, 0 | 3, 0 | 1, 1 | 3, 1 | 4, 1 | 0, 2 | 6, 2 | 7, 2 => 1 | 5, 0 => 4 | _, _ => 0
private def egOut : Fin 11 → Fin 3 → ℕ
  | 0, 0 | 9, 0 | 0, 1 | 8, 1 | 1, 2 | 2, 2 | 3, 2 | 10, 2 => 1 | 1, 0 => 3 | _, _ => 0
private lemma eg_mult_eq (v : Fin 11) (a : Fin 3) :
    ecoliGreenCore.inMult v a = egIn v a ∧ ecoliGreenCore.outMult v a = egOut v a := by
  rw [inMult_eq_count, outMult_eq_count]; fin_cases a <;> revert v <;> decide
private lemma exists_ecoliGreen_root_aux :
    ∃ r : ℝ, ((1893 : ℝ) / 1000 < r ∧ r < 1894 / 1000 ∧ r ^ 3 - 2 * r - 3 = 0 ∧
      ∀ {t : ℝ}, 0 ≤ t → t ^ 3 - 2 * t - 3 ≤ 0 → t ≤ r) ∧
      ∀ y : ℝ, 0 < y ∧ y ^ 3 - 2 * y - 3 = 0 → y = r := by
  have hneg : ∀ {t : ℝ}, 0 ≤ t → t ≤ 7 / 5 → t ^ 3 - 2 * t - 3 < 0 := fun {t} ht0 ht ↦ by
    have ht3 : t * t ^ 2 ≤ t * (7 / 5) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ht0
    linarith [show t ^ 3 = t * t ^ 2 by ring]
  have hmono : ∀ {a b : ℝ}, 7 / 5 ≤ a → a < b → a ^ 3 - 2 * a - 3 < b ^ 3 - 2 * b - 3 :=
    fun {a b} ha hab ↦ sub_pos.mp ((show (b ^ 3 - 2 * b - 3) - (a ^ 3 - 2 * a - 3) =
      (b - a) * (b ^ 2 + b * a + a ^ 2 - 2) by ring) ▸ mul_pos (sub_pos.mpr hab) (by nlinarith))
  have hcont :
      ContinuousOn (fun t : ℝ ↦ t ^ 3 - 2 * t - 3) (Set.Icc (1893 / 1000) (1894 / 1000)) :=
    (((continuous_pow 3).sub (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hpr⟩ := intermediate_value_Icc
    (by norm_num : (1893 : ℝ) / 1000 ≤ 1894 / 1000) hcont
    (show (0 : ℝ) ∈ _ from ⟨by norm_num, by norm_num⟩)
  have hlo_lt : (1893 : ℝ) / 1000 < r := lt_of_le_of_ne hr_lo fun h ↦ by rw [← h] at hpr; linarith
  have hhi_lt : r < 1894 / 1000 := lt_of_le_of_ne hr_hi fun h ↦ by rw [h] at hpr; linarith
  have hle_r : ∀ {t : ℝ}, 0 ≤ t → t ^ 3 - 2 * t - 3 ≤ 0 → t ≤ r := fun {_} _ _ ↦ by
    by_contra! hgt; linarith [hmono (by linarith) hgt]
  refine ⟨r, ⟨hlo_lt, hhi_lt, hpr, hle_r⟩, fun y ⟨hy_pos, hpy⟩ ↦ ?_⟩
  rcases le_or_gt y (7 / 5) with hy_sm | hy_lg; · exfalso; linarith [hneg hy_pos.le hy_sm]
  exact (hle_r hy_pos.le hpy.le).eq_or_lt.resolve_right fun hlt ↦ by linarith [hmono hy_lg.le hlt]
/-- The cubic `t ^ 3 - 2 * t - 3` has a unique positive real root. -/
theorem existsUnique_pos_ecoliGreen_root : ∃! r : ℝ, 0 < r ∧ r ^ 3 - 2 * r - 3 = 0 :=
  let ⟨r, ⟨_, _, hreq, _⟩, huniq⟩ := exists_ecoliGreen_root_aux; ⟨r, ⟨by linarith, hreq⟩, huniq⟩
/-- Unique positive root of `α ^ 3 - 2 * α - 3 = 0`, equal to the MAF of `ecoliGreenCore`. -/
noncomputable def ecoliGreenRoot : ℝ := existsUnique_pos_ecoliGreen_root.choose
/-- Minimal self-amplification, exact MAF, cubic equation `α ^ 3 - 2 * α - 3 = 0`, and bounds for
`ecoliGreenCore`. -/
theorem ecoliGreenCore_analysis : IsSelfSufficient ecoliGreenCore ecoliGreenAutocat ∧
    IsMinimallySelfAmplifying ecoliGreenCore ecoliGreenCore ecoliGreenAutocat ∧
    maxAmpFactor ecoliGreenCore ecoliGreenAutocat = ENNReal.ofReal ecoliGreenRoot ∧
    ecoliGreenRoot ^ 3 - 2 * ecoliGreenRoot - 3 = 0 ∧
    (1893 : ℝ) / 1000 < ecoliGreenRoot ∧ ecoliGreenRoot < (1894 : ℝ) / 1000 := by
  set G := ecoliGreenCore; set M := ecoliGreenAutocat; set r := ecoliGreenRoot
  obtain ⟨r₀, ⟨hlo₀, hhi₀, hreq₀, hle_root₀⟩, huniq₀⟩ := exists_ecoliGreen_root_aux
  have hr_eq : r = r₀ := huniq₀ r existsUnique_pos_ecoliGreen_root.choose_spec.1
  have hlo : (1893 : ℝ) / 1000 < r := hr_eq ▸ hlo₀; have hM : M.Nonempty := ⟨0, by decide⟩
  have hci : ∀ v a, G.inMult v a = egIn v a := fun v a ↦ (eg_mult_eq v a).1
  have hco : ∀ v a, G.outMult v a = egOut v a := fun v a ↦ (eg_mult_eq v a).2
  have hss : IsSelfSufficient G M := by
    rw [isSelfSufficient_iff, isArcSelfSufficient_iff, isEntitySelfSufficient_iff]
    simp only [show G.nodes = Finset.univ from rfl, show G.arcs = Finset.univ from rfl,
      show M = {0, 1, 2} from rfl, hci, hco]; decide
  have hflows : ∀ x : Fin 3 → ℝ, G.inFlow x 0 = x 2 ∧ G.outFlow x 0 = x 0 + x 1 ∧
      G.inFlow x 1 = x 1 ∧ G.outFlow x 1 = 3 * x 0 + x 2 ∧
      G.inFlow x 2 = x 0 ∧ G.outFlow x 2 = x 2 := fun x ↦ by
    simp only [inFlow_def, outFlow_def, show G.arcs = Finset.univ from rfl, Fin.sum_univ_three,
      hci, hco, egIn, egOut]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hmaf : maxAmpFactor G M = ENNReal.ofReal r := by
    apply le_antisymm
    · rw [maxAmpFactor_def]; refine sSup_le fun _ ⟨x, hx, he⟩ ↦ he ▸ ?_
      refine ampFactor_le_ofReal_of_forall hM hss.entitySelfSufficient hx fun α hα hfl ↦ ?_
      rcases le_or_gt α 1 with hα1 | hα1; · linarith
      have hx0 : 0 < x 0 := mem_posIntensitySet_iff.mp hx 0 (Finset.mem_univ 0)
      have hf0 := hfl 0 (by decide); have hf1 := hfl 1 (by decide); have hf2 := hfl 2 (by decide)
      rcases hflows x with ⟨hi0, ho0, hi1, ho1, hi2, ho2⟩
      rw [hi0, ho0] at hf0; rw [hi1, ho1] at hf1; rw [hi2, ho2] at hf2
      have hid : (α ^ 3 - 2 * α - 3) * x 0 = (α ^ 2 - 1) * (α * x 0 - x 2) +
          α * (α * x 2 - x 0 - x 1) + (α * x 1 - 3 * x 0 - x 2) := by ring
      exact hr_eq ▸ hle_root₀ hα.le (by nlinarith [show 0 ≤ α ^ 2 - 1 by nlinarith])
    · let xOpt : Fin 3 → ℝ := ![1, (3 + r) / r, r]; have hr_pos : 0 < r := by linarith
      have hxOpt : xOpt ∈ posIntensitySet G :=
        mem_posIntensitySet_iff.mpr fun a _ ↦ by fin_cases a <;> dsimp [xOpt] <;> positivity
      refine le_trans (ofReal_le_ampFactor_of_forall hM (fun v hv ↦
        hss.entitySelfSufficient.inFlow_pos hxOpt hv) fun v hv ↦ ?_) (le_maxAmpFactor hxOpt)
      rcases hflows xOpt with ⟨hi0, ho0, hi1, ho1, hi2, ho2⟩
      rcases (by simpa [show M = {0, 1, 2} from rfl] using hv : v = 0 ∨ v = 1 ∨ v = 2) with
        rfl | rfl | rfl <;> [rw [hi0, ho0]; rw [hi1, ho1]; rw [hi2, ho2]] <;> dsimp [xOpt]
      · exact le_of_eq (by field_simp [hr_pos.ne']; linarith [hr_eq ▸ hreq₀])
      · exact le_of_eq (by field_simp [hr_pos.ne'])
      · linarith
  have hsa : IsSelfAmplifying G G M := isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor
    le_rfl hM hss (by rw [hmaf]; exact ENNReal.one_lt_ofReal.mpr (by linarith))
  have hmin : IsMinimallySelfAmplifying G G M := by
    rw [isMinimallySelfAmplifying_iff]; refine ⟨hM, hsa, fun H'' M'' hM'' hM''_in hsa'' ↦ ?_⟩
    have hle := hsa''.le
    have hent := isEntitySelfSufficient_iff.mp hsa''.selfSufficient.entitySelfSufficient
    have harc := isArcSelfSufficient_iff.mp hsa''.selfSufficient.arcSelfSufficient
    have hM''_sub : ∀ v ∈ M'', v.1 ≤ 3 := fun v hv ↦ by
      obtain ⟨⟨a, ha, hout⟩, ⟨a', ha', hin⟩⟩ := hent v hv
      rw [hle.outMult_eq ha, hco] at hout; rw [hle.inMult_eq ha', hci] at hin
      revert hout hin; fin_cases a <;> fin_cases a' <;> fin_cases v <;> decide
    have h2_mem : (2 : Fin 3) ∈ H''.arcs := by
      by_contra h2; have hM''_one : ∀ v ∈ M'', v = 1 := fun v hv ↦ by
        obtain ⟨⟨a, ha, hout⟩, ⟨a', ha', hin⟩⟩ := hent v hv
        have ha2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha); have ha'2 : a' ≠ 2 := fun h ↦ h2 (h ▸ ha')
        rw [hle.outMult_eq ha, hco] at hout; rw [hle.inMult_eq ha', hci] at hin
        have hv3 := hM''_sub v hv
        revert hout hin ha2 ha'2 hv3; fin_cases a <;> fin_cases a' <;> fin_cases v <;> decide
      obtain ⟨v₀, hv₀⟩ := hM''; obtain ⟨a, ha, hout⟩ := (hent 1 (hM''_one v₀ hv₀ ▸ hv₀)).1
      have ha2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha); have ha0 : a = 0 := by
        rw [hle.outMult_eq ha, hco] at hout; revert hout ha2; fin_cases a <;> decide
      obtain ⟨v', hv', hin⟩ := (harc 0 (ha0 ▸ ha)).2
      rw [hM''_one v' hv', hle.inMult_eq (ha0 ▸ ha), hci] at hin; exact absurd hin (by decide)
    have h0_node : (0 : Fin 11) ∈ M'' := by
      obtain ⟨v', hv', hin⟩ := (harc 2 h2_mem).2; rw [hle.inMult_eq h2_mem, hci] at hin
      exact (show v' = 0 by
        have hv'3 := hM''_sub v' hv'; revert hin hv'3; fin_cases v' <;> decide) ▸ hv'
    have hmiss : ∀ {ab srcA : Fin 3} (hsrc : srcA ∈ H''.arcs), ab ∉ H''.arcs →
        (∀ w₀ : Fin 11, 0 < egIn w₀ srcA → w₀ ≤ 3 →
          w₀ ≠ 0 ∧ ∀ a : Fin 3, a ≠ ab → egOut 0 a + egOut w₀ a = egIn 0 a + egIn w₀ a) →
        False := by
      intro ab srcA hsrc hab hcheck
      obtain ⟨w₀, hw₀, hin⟩ := (harc srcA hsrc).2; rw [hle.inMult_eq hsrc, hci] at hin
      obtain ⟨hw0, hbal⟩ := hcheck w₀ hin (hM''_sub w₀ hw₀)
      apply (isNetPosRealizable_iff_not_exists_semipos_conservation H'' M'').mp
        hsa''.netPosRealizable
      let y : Fin 11 → ℝ := fun v ↦ if v = 0 ∨ v = w₀ then 1 else 0
      refine ⟨y, fun _ _ ↦ by simp only [y]; split_ifs <;> norm_num, ⟨0, h0_node, by simp [y]⟩, ?_⟩
      intro a ha
      have hsub : ({0, w₀} : Finset (Fin 11)) ⊆ M'' :=
        Finset.insert_subset_iff.mpr ⟨h0_node, Finset.singleton_subset_iff.mpr hw₀⟩
      have hsum : ∑ v ∈ M'', y v * (H''.netMult v a : ℝ) =
          (H''.netMult 0 a : ℝ) + (H''.netMult w₀ a : ℝ) := by
        rw [← Finset.sum_subset hsub (fun v _ hnot ↦ by
            simp [y, show ¬ (v = 0 ∨ v = w₀) by simpa using hnot]),
          Finset.sum_pair hw0.symm]; simp [y]
      have hbal_r : (egOut 0 a : ℝ) + egOut w₀ a = egIn 0 a + egIn w₀ a := by
        exact_mod_cast hbal a (fun h ↦ hab (h ▸ ha))
      rw [hsum, hle.netMult_eq ha 0, hle.netMult_eq ha w₀, netMult_def, netMult_def,
        hco, hci, hco, hci]; push_cast; linarith
    have h0_mem : (0 : Fin 3) ∈ H''.arcs := by
      by_contra h0a; obtain ⟨a, ha, hout⟩ := (hent 0 h0_node).1
      have ha0 : a ≠ 0 := fun h ↦ h0a (h ▸ ha); rw [hle.outMult_eq ha, hco] at hout
      exact hmiss ((show a = 1 by revert hout ha0; fin_cases a <;> decide) ▸ ha) h0a (by decide)
    have h1_mem : (1 : Fin 3) ∈ H''.arcs := by by_contra h1a; exact hmiss h0_mem h1a (by decide)
    have hHeq : H'' = G :=
      eq_of_le_of_arcs_univ hle rfl (fun a ↦ by fin_cases a <;> assumption) (by decide)
    have h1_node : (1 : Fin 11) ∈ M'' := by
      obtain ⟨v, hv, hin⟩ := (harc 1 h1_mem).2
      rw [hle.inMult_eq h1_mem, hci] at hin
      have hv_eq : v = 1 := by
        have hvM := hM''_in hv
        rcases (by simpa [M, ecoliGreenAutocat] using hvM : v = 0 ∨ v = 1 ∨ v = 2) with
          rfl | rfl | rfl <;> first | rfl | exact absurd hin (by decide)
      exact hv_eq ▸ hv
    have h2_node : (2 : Fin 11) ∈ M'' := by
      obtain ⟨v, hv, hin⟩ := (harc 0 h0_mem).2
      rw [hle.inMult_eq h0_mem, hci] at hin
      have hv_eq : v = 2 := by
        have hvM := hM''_in hv
        rcases (by simpa [M, ecoliGreenAutocat] using hvM : v = 0 ∨ v = 1 ∨ v = 2) with
          rfl | rfl | rfl <;> first | rfl | exact absurd hin (by decide)
      exact hv_eq ▸ hv
    refine ⟨congrArg MultiDirectedHypergraph.arcs hHeq, Finset.Subset.antisymm hM''_in ?_⟩
    intro v hv
    rcases (by simpa [M, ecoliGreenAutocat] using hv : v = 0 ∨ v = 1 ∨ v = 2) with
      rfl | rfl | rfl <;> assumption
  exact ⟨hss, hmin, hmaf, hr_eq ▸ hreq₀, hlo, hr_eq ▸ hhi₀⟩
/-- Twenty-seven-species, thirteen-reaction cooperative *E. coli* core metabolism subnetwork. -/
def ecoliAlg3Subnetwork : MultiDirectedHypergraph (Fin 27) (Fin 13) := fullHypergraph
  ![{13, 3}, {13, 11}, {13, 18, 7}, {13, 1}, {0, 17, 21, 21, 21, 21}, {5, 24},
    {15, 21, 21, 10}, {2}, {4}, {12, 20}, {13, 6, 23}, {8, 19, 14, 16}, {9, 22}]
  ![{0, 4, 8}, {0, 25, 12}, {8, 8, 12, 17, 1}, {0, 0}, {13, 8, 8, 8, 7}, {3, 26},
    {8, 8, 9, 16}, {5}, {5, 2}, {3, 18}, {0, 8, 17, 14}, {6, 6, 10}, {8, 15, 11}]
  (fun a ↦ by fin_cases a <;> simp) (fun a ↦ by fin_cases a <;> simp)
/-- The thirteen self-amplifying species `{v : Fin 27 | v.1 < 13}` of `ecoliAlg3Subnetwork`. -/
def ecoliAlg3CoreSet : Finset (Fin 27) := Finset.filter (·.1 < 13) Finset.univ
@[simp] theorem mem_ecoliAlg3CoreSet_iff {v : Fin 27} :
    v ∈ ecoliAlg3CoreSet ↔ v.1 < 13 := by simp [ecoliAlg3CoreSet]
/-- Positive integer flux witness achieving amplification factor `≥ 28377 / 10253` on
`ecoliAlg3Subnetwork`. -/
def ecoliAlg3WitnessFlux : Fin 13 → ℝ :=
  ![221, 479, 1163, 417, 3228, 33, 3702, 24, 76, 590, 7408, 10253, 1334]
/-- Embedded two-reaction adenylate kinase / ATP synthase subcore (`induceArcs {3, 4}`) inside
`ecoliAlg3Subnetwork`. -/
noncomputable def ecoliOrangeSubcore : MultiDirectedHypergraph (Fin 27) (Fin 13) :=
  ecoliAlg3Subnetwork.induceArcs {3, 4}
/-- The two-species autocatalytic adenylate set `{0, 13}` of `ecoliOrangeSubcore`. -/
def ecoliOrangeAutocat : Finset (Fin 27) := {0, 13}
@[simp] theorem ecoliOrangeAutocat_def : ecoliOrangeAutocat = {0, 13} := by rfl
private def eaIn : Fin 27 → Fin 13 → ℕ
  | 0, 4 | 1, 3 | 2, 7 | 3, 0 | 4, 8 | 5, 5 | 6, 10 | 7, 2 | 8, 11 | 9, 12
  | 10, 6 | 11, 1 | 12, 9 | 13, 0 | 13, 1 | 13, 2 | 13, 3 | 13, 10 | 14, 11
  | 15, 6 | 16, 11 | 17, 4 | 18, 2 | 19, 11 | 20, 9 | 22, 12 | 23, 10 | 24, 5 => 1
  | 21, 6 => 2 | 21, 4 => 4 | _, _ => 0
private def eaOut : Fin 27 → Fin 13 → ℕ
  | 0, 0 | 0, 1 | 0, 10 | 1, 2 | 2, 8 | 3, 5 | 3, 9 | 4, 0 | 5, 7 | 5, 8
  | 7, 4 | 8, 0 | 8, 10 | 8, 12 | 9, 6 | 10, 11 | 11, 12 | 12, 1 | 12, 2
  | 13, 4 | 14, 10 | 15, 12 | 16, 6 | 17, 2 | 17, 10 | 18, 9 | 25, 1 | 26, 5 => 1
  | 0, 3 | 6, 11 | 8, 2 | 8, 6 => 2 | 8, 4 => 3 | _, _ => 0
private def eaFluxNat : Fin 13 → ℕ
  | 0 => 221 | 1 => 479 | 2 => 1163 | 3 => 417 | 4 => 3228 | 5 => 33 | 6 => 3702
  | 7 => 24 | 8 => 76 | 9 => 590 | 10 => 7408 | 11 => 10253 | 12 => 1334
private lemma eaFlux_eq_nat (a : Fin 13) : ecoliAlg3WitnessFlux a = (eaFluxNat a : ℝ) := by
  fin_cases a <;> norm_num [ecoliAlg3WitnessFlux, eaFluxNat]
private lemma ea_mult_eq (v : Fin 27) (a : Fin 13) :
    ecoliAlg3Subnetwork.inMult v a = eaIn v a ∧ ecoliAlg3Subnetwork.outMult v a = eaOut v a := by
  rw [inMult_eq_count, outMult_eq_count]; fin_cases a <;> revert v <;> decide
private lemma ea_flows_eq_nat (v : Fin 27) :
    ecoliAlg3Subnetwork.inFlow ecoliAlg3WitnessFlux v =
      ((∑ a : Fin 13, eaIn v a * eaFluxNat a : ℕ) : ℝ) ∧
    ecoliAlg3Subnetwork.outFlow ecoliAlg3WitnessFlux v =
      ((∑ a : Fin 13, eaOut v a * eaFluxNat a : ℕ) : ℝ) := by
  simp only [inFlow_def, outFlow_def,
    show ecoliAlg3Subnetwork.arcs = Finset.univ from rfl, Nat.cast_sum]
  exact ⟨Finset.sum_congr rfl fun a _ ↦ by rw [(ea_mult_eq v a).1, eaFlux_eq_nat a, Nat.cast_mul],
    Finset.sum_congr rfl fun a _ ↦ by rw [(ea_mult_eq v a).2, eaFlux_eq_nat a, Nat.cast_mul]⟩
/-- Subhypergraph inclusion, minimal self-amplification on `{0, 13}`, and exact MAF `√2` for
`ecoliOrangeSubcore`. -/
theorem ecoliOrangeSubcore_analysis : ecoliOrangeSubcore ≤ ecoliAlg3Subnetwork ∧
    IsMinimallySelfAmplifying ecoliAlg3Subnetwork ecoliOrangeSubcore {0, 13} ∧
    maxAmpFactor ecoliOrangeSubcore {0, 13} = ENNReal.ofReal (Real.sqrt 2) := by
  set A3 := ecoliAlg3Subnetwork; set C3 := ecoliOrangeSubcore
  have hle : C3 ≤ A3 := A3.induceArcs_le {3, 4}; have harcs : C3.arcs = {3, 4} := by
    ext a; rw [show C3 = A3.induceArcs {3, 4} from rfl, mem_induceArcs_arcs_iff]
    simp [show A3.arcs = Finset.univ from rfl]
  have h3 : (3 : Fin 13) ∈ C3.arcs := by rw [harcs]; decide
  have h4 : (4 : Fin 13) ∈ C3.arcs := by rw [harcs]; decide
  have hci : ∀ v a, A3.inMult v a = eaIn v a := fun v a ↦ (ea_mult_eq v a).1
  have hco : ∀ v a, A3.outMult v a = eaOut v a := fun v a ↦ (ea_mult_eq v a).2
  have hM : ({0, 13} : Finset (Fin 27)).Nonempty := ⟨0, by decide⟩
  have hss : IsSelfSufficient C3 {0, 13} := by
    rw [isSelfSufficient_iff, isArcSelfSufficient_iff, isEntitySelfSufficient_iff]
    refine ⟨fun v hv ↦ ?_, fun a ha ↦ ?_, fun v hv ↦ ?_⟩
    · rw [show C3 = A3.induceArcs {3, 4} from rfl, mem_induceArcs_nodes_iff]
      rcases (by simpa using hv : v = 0 ∨ v = 13) with rfl | rfl
      · exact ⟨4, Finset.mem_univ 4, by decide, mem_arcNodes_iff.mpr (Or.inl (by decide))⟩
      · exact ⟨3, Finset.mem_univ 3, by decide, mem_arcNodes_iff.mpr (Or.inl (by decide))⟩
    · rcases (by simpa [harcs] using ha : a = 3 ∨ a = 4) with rfl | rfl
      · exact ⟨⟨0, by decide, by rw [hle.outMult_eq h3, hco]; decide⟩,
          ⟨13, by decide, by rw [hle.inMult_eq h3, hci]; decide⟩⟩
      · exact ⟨⟨13, by decide, by rw [hle.outMult_eq h4, hco]; decide⟩,
          ⟨0, by decide, by rw [hle.inMult_eq h4, hci]; decide⟩⟩
    · rcases (by simpa using hv : v = 0 ∨ v = 13) with rfl | rfl
      · exact ⟨⟨3, h3, by rw [hle.outMult_eq h3, hco]; decide⟩,
          ⟨4, h4, by rw [hle.inMult_eq h4, hci]; decide⟩⟩
      · exact ⟨⟨4, h4, by rw [hle.outMult_eq h4, hco]; decide⟩,
          ⟨3, h3, by rw [hle.inMult_eq h3, hci]; decide⟩⟩
  have hflows : ∀ x : Fin 13 → ℝ, C3.inFlow x 0 = x 4 ∧ C3.outFlow x 0 = 2 * x 3 ∧
      C3.inFlow x 13 = x 3 ∧ C3.outFlow x 13 = x 4 := fun x ↦ by
    simp only [inFlow_def, outFlow_def, harcs, Finset.sum_pair (by decide : (3 : Fin 13) ≠ 4),
      hle.inMult_eq h3, hle.inMult_eq h4, hle.outMult_eq h3, hle.outMult_eq h4,
      hci, hco, eaIn, eaOut]; exact ⟨by ring, by ring, by ring, by ring⟩
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmaf : maxAmpFactor C3 {0, 13} = ENNReal.ofReal (Real.sqrt 2) := by
    apply le_antisymm
    · rw [maxAmpFactor_def]; refine sSup_le fun _ ⟨x, hx, he⟩ ↦ he ▸ ?_
      refine ampFactor_le_ofReal_of_forall hM hss.entitySelfSufficient hx fun α hα hfl ↦ ?_
      have hx3 : 0 < x 3 := mem_posIntensitySet_iff.mp hx 3 h3
      have hx4 : 0 < x 4 := mem_posIntensitySet_iff.mp hx 4 h4
      have hf0 := hfl 0 (by decide); have hf13 := hfl 13 (by decide)
      rcases hflows x with ⟨hi0, ho0, hi13, ho13⟩; rw [hi0, ho0] at hf0; rw [hi13, ho13] at hf13
      have hsq : α * α ≤ 2 := by nlinarith
      by_contra! hgt; nlinarith
    · let xOpt : Fin 13 → ℝ := fun a ↦ if a = 3 then 1 else Real.sqrt 2
      have hxOpt : xOpt ∈ posIntensitySet C3 :=
        mem_posIntensitySet_iff.mpr fun a _ ↦ by simp only [xOpt]; split_ifs <;> linarith
      refine le_trans (ofReal_le_ampFactor_of_forall hM (fun v hv ↦
        hss.entitySelfSufficient.inFlow_pos hxOpt hv) fun v hv ↦ ?_) (le_maxAmpFactor hxOpt)
      rcases hflows xOpt with ⟨hi0, ho0, hi13, ho13⟩
      rcases (by simpa using hv : v = 0 ∨ v = 13) with rfl | rfl <;>
        [rw [hi0, ho0]; rw [hi13, ho13]] <;> norm_num [xOpt, hsqrt_sq]
  have hsa : IsSelfAmplifying A3 C3 {0, 13} :=
    isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor hle hM hss
      (by rw [hmaf]; refine ENNReal.one_lt_ofReal.mpr ?_; by_contra! hle1; nlinarith)
  have hmin : IsMinimallySelfAmplifying A3 C3 {0, 13} := by
    rw [isMinimallySelfAmplifying_iff]; refine ⟨hM, hsa, fun H'' M'' hM'' hM''_sub hsa'' ↦ ?_⟩
    have hle'' := hsa''.le; have hle_alg := hle''.trans hle; obtain ⟨v₀, hv₀⟩ := hM''
    obtain ⟨⟨a_out, ha_out, hout_pos⟩, ⟨a_in, ha_in, hin_pos⟩⟩ :=
      (isEntitySelfSufficient_iff.mp hsa''.selfSufficient.entitySelfSufficient) v₀ hv₀
    have hout34 : a_out = 3 ∨ a_out = 4 := by simpa [harcs] using hle''.2.1 ha_out
    have hin34 : a_in = 3 ∨ a_in = 4 := by simpa [harcs] using hle''.2.1 ha_in
    have hne_arc : a_out ≠ a_in := fun heq ↦ by
      subst heq; rw [hle_alg.outMult_eq ha_out, hco] at hout_pos
      rw [hle_alg.inMult_eq ha_in, hci] at hin_pos
      rcases hout34 with rfl | rfl <;> revert hout_pos hin_pos <;> fin_cases v₀ <;> decide
    have hHeq : H'' = C3 := by
      rw [show C3 = A3.induceArcs {3, 4} from rfl]
      refine le_antisymm hle'' ((A3.induceArcs_le_iff hle_alg).mpr fun a _ ha34 ↦ ?_)
      rcases (by simpa using ha34 : a = 3 ∨ a = 4) with rfl | rfl <;>
        rcases hout34 with rfl | rfl <;> rcases hin34 with rfl | rfl <;>
          first | exact ha_out | exact ha_in | exact absurd rfl hne_arc
    have h3'' : (3 : Fin 13) ∈ H''.arcs := hHeq ▸ h3
    have harc'' := isArcSelfSufficient_iff.mp hsa''.selfSufficient.arcSelfSufficient
    have h0_node : (0 : Fin 27) ∈ M'' := by
      obtain ⟨v, hv, hout⟩ := (harc'' 3 h3'').1
      rw [hle_alg.outMult_eq h3'' v, hco] at hout
      have hv_eq : v = 0 := by
        rcases (by simpa using hM''_sub hv : v = 0 ∨ v = 13) with rfl | rfl
        · rfl
        · exact absurd hout (by decide)
      exact hv_eq ▸ hv
    have h13_node : (13 : Fin 27) ∈ M'' := by
      obtain ⟨v, hv, hin⟩ := (harc'' 3 h3'').2
      rw [hle_alg.inMult_eq h3'' v, hci] at hin
      have hv_eq : v = 13 := by
        rcases (by simpa using hM''_sub hv : v = 0 ∨ v = 13) with rfl | rfl
        · exact absurd hin (by decide)
        · rfl
      exact hv_eq ▸ hv
    refine ⟨congrArg MultiDirectedHypergraph.arcs hHeq, Finset.Subset.antisymm hM''_sub ?_⟩
    intro v hv
    rcases (by simpa using hv : v = 0 ∨ v = 13) with rfl | rfl <;> assumption
  exact ⟨hle, hmin, hmaf⟩
private lemma ecoliAlg3Witness_flows (v : Fin 27) (hv : v ∈ ecoliAlg3CoreSet) :
    0 < ecoliAlg3Subnetwork.inFlow ecoliAlg3WitnessFlux v ∧
      (28377 / 10253 : ℝ) * ecoliAlg3Subnetwork.inFlow ecoliAlg3WitnessFlux v ≤
        ecoliAlg3Subnetwork.outFlow ecoliAlg3WitnessFlux v := by
  obtain ⟨hpos, hle⟩ := (by decide : ∀ u ∈ ecoliAlg3CoreSet,
    0 < ∑ a : Fin 13, eaIn u a * eaFluxNat a ∧
      28377 * ∑ a : Fin 13, eaIn u a * eaFluxNat a ≤
        10253 * ∑ a : Fin 13, eaOut u a * eaFluxNat a) v hv
  rw [(ea_flows_eq_nat v).1, (ea_flows_eq_nat v).2]
  exact ⟨Nat.cast_pos.mpr hpos, by exact_mod_cast (show (28377 : ℝ) / 10253 * _ ≤ _ by
    have : (28377 : ℝ) * ((∑ a : Fin 13, eaIn v a * eaFluxNat a : ℕ) : ℝ) ≤
        10253 * ((∑ a : Fin 13, eaOut v a * eaFluxNat a : ℕ) : ℝ) := by exact_mod_cast hle
    linarith)⟩
/-- Cardinalities, self-sufficiency, self-amplification, and explicit rational MAF lower bound
`28377 / 10253 ≤ maxAmpFactor` (`> 2.7676`) for `ecoliAlg3Subnetwork` on `ecoliAlg3CoreSet`. -/
theorem ecoliAlg3Subnetwork_analysis :
    ecoliAlg3CoreSet.card = 13 ∧ ecoliAlg3Subnetwork.arcs.card = 13 ∧
    IsSelfSufficient ecoliAlg3Subnetwork ecoliAlg3CoreSet ∧
    IsSelfAmplifying ecoliAlg3Subnetwork ecoliAlg3Subnetwork ecoliAlg3CoreSet ∧
    ENNReal.ofReal (28377 / 10253) ≤
      ampFactor ecoliAlg3Subnetwork ecoliAlg3CoreSet ecoliAlg3WitnessFlux ∧
    ENNReal.ofReal (28377 / 10253) ≤ maxAmpFactor ecoliAlg3Subnetwork ecoliAlg3CoreSet := by
  set A3 := ecoliAlg3Subnetwork; set M := ecoliAlg3CoreSet; set w := ecoliAlg3WitnessFlux
  have hM : M.Nonempty := ⟨0, by simp [M]⟩
  have hx : w ∈ posIntensitySet A3 := mem_posIntensitySet_iff.mpr fun a _ ↦ by
    dsimp [w]; rw [eaFlux_eq_nat a]; exact Nat.cast_pos.mpr (by revert a; decide)
  have hamp : ENNReal.ofReal (28377 / 10253) ≤ ampFactor A3 M w := ofReal_le_ampFactor_of_forall hM
    (fun v hv ↦ (ecoliAlg3Witness_flows v hv).1) (fun v hv ↦ (ecoliAlg3Witness_flows v hv).2)
  have hmaf := hamp.trans (le_maxAmpFactor hx)
  have hss : IsSelfSufficient A3 M := isSelfSufficient_iff.mpr ⟨fun _ _ ↦ Finset.mem_univ _,
    isArcSelfSufficient_iff.mpr fun a _ ↦ by
      obtain ⟨⟨v, hv, ho⟩, ⟨v', hv', hi⟩⟩ := (by decide : ∀ b : Fin 13,
        (∃ v ∈ M, 0 < eaOut v b) ∧ (∃ v' ∈ M, 0 < eaIn v' b)) a
      exact ⟨⟨v, hv, by rwa [(ea_mult_eq v a).2]⟩, ⟨v', hv', by rwa [(ea_mult_eq v' a).1]⟩⟩,
    isEntitySelfSufficient_of_exists_pos_inFlow_outFlow
      ⟨w, hx, fun v hv ↦ let ⟨hin, hle⟩ := ecoliAlg3Witness_flows v hv; ⟨hin, by linarith⟩⟩⟩
  exact ⟨by decide, by rw [show A3.arcs = Finset.univ from rfl]; simp, hss,
    isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor le_rfl hM hss
      (lt_of_lt_of_le (ENNReal.one_lt_ofReal.mpr (by norm_num)) hmaf), hamp, hmaf⟩
/-- Cytoplasmic phosphate (`17 : Fin 27`, `pi_c`) lies outside `ecoliAlg3CoreSet` yet exhibits
strictly positive input (`3228`), output (`8571`), and net (`5343`) flows under
`ecoliAlg3WitnessFlux`. -/
theorem ecoliAlg3Subnetwork_phosphate_flow : (17 : Fin 27) ∉ ecoliAlg3CoreSet ∧
    ecoliAlg3Subnetwork.inFlow ecoliAlg3WitnessFlux 17 = 3228 ∧
    ecoliAlg3Subnetwork.outFlow ecoliAlg3WitnessFlux 17 = 8571 ∧
    ecoliAlg3Subnetwork.netFlow ecoliAlg3WitnessFlux 17 = 5343 := by
  have hin : ecoliAlg3Subnetwork.inFlow ecoliAlg3WitnessFlux 17 = 3228 := by
    rw [(ea_flows_eq_nat 17).1, show ∑ a, eaIn 17 a * eaFluxNat a = 3228 by decide]; norm_num
  have hout : ecoliAlg3Subnetwork.outFlow ecoliAlg3WitnessFlux 17 = 8571 := by
    rw [(ea_flows_eq_nat 17).2, show ∑ a, eaOut 17 a * eaFluxNat a = 8571 by decide]; norm_num
  exact ⟨by simp, hin, hout,
    by rw [ecoliAlg3Subnetwork.netFlow_eq_outFlow_sub_inFlow, hout, hin]; norm_num⟩
/-- Strict cooperative synergy in *E. coli* core metabolism: combining individual autocatalytic
subcores with supplemental reactions strictly exceeds both the embedded adenylate subcore (`√2`)
and the strongest standalone core (`ecoliGreenRoot`). -/
theorem ecoli_synergy_strict_ranking :
    maxAmpFactor ecoliOrangeSubcore ecoliOrangeAutocat <
      maxAmpFactor ecoliGreenCore ecoliGreenAutocat ∧
    maxAmpFactor ecoliGreenCore ecoliGreenAutocat <
      maxAmpFactor ecoliAlg3Subnetwork ecoliAlg3CoreSet := by
  rw [ecoliOrangeAutocat_def, ecoliOrangeSubcore_analysis.2.2, ecoliGreenCore_analysis.2.2.1]
  have hsqrt_lt : Real.sqrt 2 < (1893 : ℝ) / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith [ecoliGreenCore_analysis.2.2.2.2.1])).mpr
      (by linarith [ecoliGreenCore_analysis.2.2.2.2.1]),
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (by linarith [ecoliGreenCore_analysis.2.2.2.2.2])) ecoliAlg3Subnetwork_analysis.2.2.2.2.2⟩
end EcoliMetabolism
end Papers.arxiv_2412_15776
