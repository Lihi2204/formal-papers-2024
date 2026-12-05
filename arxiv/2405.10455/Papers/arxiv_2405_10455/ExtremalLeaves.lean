module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.OneChoice
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Papers.arxiv_2405_10455.ParetoRenewal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Extremal leaves, preference configurations, Pareto regimes, and Section 3 theorems

Preference-value/consistency equivalences for configurations (i)–(iii) (`Surf2arXiv.tex:304-340`),
Pareto tail regimes (`Surf2arXiv.tex:436-446`), light-tail boundedness `M bounded as`
(`Surf2arXiv.tex:455-470`) with the counterexample to `|L_n| ≥ Λ_n` (`469`), heavy-tail
infinitely-often boundedness `a.s. thm Emin=infty` (`477-497`), leftmost divergence
`M diverges a.s.` (`505-510, 682-690`), and the rightmost-leaf dichotomy `a.s thm Emin<infty`
(`516-523, 692-699`).

## Main declarations

* `numLeaves_le_natAbs_leftmostLeaf_errata_counterexample`: counterexample to `Λ_n ≤ |L_n|`.
* `prefVal_configOne`, `prefVal_configTwo`, `tendsto_prefVal_iff_rightmostLeaf_zero`,
  `tendsto_prefVal_configTwo_iff`, `prob_prefVal_gt_configThree`,
  `isWeaklyConsistentConfigThree_iff_tendsto_prob_prefVal`: Section 1.1 preference bridges.
* `HasParetoTails`, `hasParetoTails_pProb_bounds`, `pareto_regimes`: Pareto tail classification.
* `thm_M_bounded_as`, `as_thm_Emin_eq_infty`,
  `ae_tendsto_prefVal_of_isStronglyConsistentConfigThree`, `M_diverges_as`,
  `as_thm_Emin_lt_infty`: Section 1.3 and Section 3 extremal-leaf theorems.

## Source correspondence

* Section 1.1 (`Surf2arXiv.tex:304-340`): preference configurations and consistency equivalence.
* Section 1.3 (`Surf2arXiv.tex:436-523`): `pareto`, `M bounded as`, `a.s. thm Emin=infty`,
  `M diverges a.s.`, `a.s thm Emin<infty`.
* Section 3 (`Surf2arXiv.tex:677-699`): proofs of `M diverges a.s.` and `a.s thm Emin<infty`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### Shared deterministic and probabilistic helpers -/

private lemma zChain_max_one_eq (s : ℕ → ℕ) (n : ℤ) :
    zChain (fun k => max 1 (s k)) n = zChain s n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [zChain_pos _ (by omega), zChain_pos s (by omega)]
      have hmax : max (1 : ℤ) ((max 1 (s n.toNat) : ℕ) : ℤ) = max (1 : ℤ) (s n.toNat : ℤ) := by
        omega
      rw [hmax]
      congr 1
      have h1 : (1 : ℤ) ≤ max 1 (s n.toNat : ℤ) := le_max_left 1 _
      exact ih _ (by omega) _ rfl

private lemma mem_reachSet_of_mem_zChain_max_one_min {z w : ℕ → ℕ} {n j : ℤ}
    (hj : j ∈ zChain (fun k => max 1 (min (z k) (w k))) n) : j ∈ reachSet z w n :=
  sChain_subset_reachSet z w n (by rwa [sChain_def, ← zChain_max_one_eq])

private lemma reachSet_self_eq_zChain (z : ℕ → ℕ) (n : ℤ) :
    reachSet z z n = zChain z n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [reachSet_pos z z (by omega), zChain_pos z (by omega), Finset.union_self]
      congr 1
      have h1 : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
      exact ih _ (by omega) _ rfl

private lemma iIndepFun_min_of_bool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P) :
    iIndepFun (fun k ω => min (Z k ω) (W k ω)) P := by
  let F : Bool × ℕ → Ω → ℕ := fun p => if p.1 then Z p.2 else W p.2
  have hF : ∀ p, Measurable (F p) := fun ⟨b, k⟩ => by
    cases b
    · exact hW k
    · exact hZ k
  let B : ℕ → Set (Bool × ℕ) := fun k => {(true, k), (false, k)}
  have hmin_meas : ∀ k, Measurable[blockSigma F (B k)] (fun ω => min (Z k ω) (W k ω)) := fun k =>
    (measurable_blockSigma_of_mem (Z := F) (i := (true, k)) (by simp [B])).min
      (measurable_blockSigma_of_mem (Z := F) (i := (false, k)) (by simp [B]))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert a s ha ih =>
    have hsets_s : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi =>
      hsets i (Finset.mem_insert_of_mem hi)
    have h1 : MeasurableSet[blockSigma F (B a)]
        ((fun ω => min (Z a ω) (W a ω)) ⁻¹' sets a) :=
      (hmin_meas a) (hsets a (Finset.mem_insert_self a s))
    have h2 : MeasurableSet[blockSigma F (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, (fun ω => min (Z i ω) (W i ω)) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi =>
        ((hmin_meas i).mono
          (blockSigma_mono (Set.subset_biUnion_of_mem hi)) le_rfl) (hsets_s i hi)
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) := by
      rw [Set.disjoint_left]
      rintro ⟨b, k⟩ hka hks
      simp only [Set.mem_iUnion, exists_prop] at hks
      rcases hks with ⟨i, his, hki⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hka hki
      rcases hka with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hki with ⟨_, hik⟩ | ⟨_, hik⟩ <;>
        exact ha (hik ▸ his)
    have hind := indep_blockSigma_of_disjoint hindep hF hdisj
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (hind.indepSet_of_measurableSet h1 h2).measure_inter_eq_mul, ih hsets_s]

private lemma identDistrib_min_of_bool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P) (k : ℕ) :
    IdentDistrib (fun ω => min (Z k ω) (W k ω)) (fun ω => min (Z 0 ω) (W 0 ω)) P P := by
  have hZW : ∀ j, IndepFun (Z j) (W j) P := fun j => by
    simpa using hindep.indepFun (i := (true, j)) (j := (false, j)) (by simp)
  have hmap : ∀ j, P.map (fun ω => min (Z j ω) (W j ω)) = minLaw 2 (P.map (Z 0)) := fun j => by
    rw [minLaw_two_eq_map (hZ j) (hW j) (hZW j) ((hidW j).trans (hidZ j).symm), (hidZ j).map_eq]
  exact ⟨((hZ k).min (hW k)).aemeasurable, ((hZ 0).min (hW 0)).aemeasurable,
    by rw [hmap k, hmap 0]⟩

private lemma iIndepSet_ge_succ_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k)) (hM_ind : iIndepFun M P) (f : ℕ → ℕ) :
    iIndepSet (fun n => {ω | f n ≤ M (n + 1) ω}) P := by
  have hshift : iIndepFun (fun n => M (n + 1)) P :=
    hM_ind.precomp (g := fun n : ℕ => n + 1) (fun _ _ h => Nat.succ.inj h)
  change iIndepSet (fun n => M (n + 1) ⁻¹' Set.Ici (f n)) P
  rw [iIndepSet_iff_meas_biInter fun n => (hM_meas (n + 1)) measurableSet_Ici]
  intro s
  exact hshift.meas_biInter fun i _ => ⟨Set.Ici (f i), measurableSet_Ici, rfl⟩

private lemma ae_frequently_of_iIndepSet_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hEm : ∀ n, MeasurableSet (E n)) (hind : iIndepSet E P)
    (hnsum : ¬Summable (fun n => P.real (E n))) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ω ∈ E n := by
  have htsum : (∑' n : ℕ, P (E n)) = ∞ := by
    by_contra hne
    exact hnsum (by simpa only [measureReal_def] using ENNReal.summable_toReal hne)
  have h1 : P (limsup E atTop) = 1 := measure_limsup_eq_one hEm hind htsum
  have hm : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => hEm n
  have hcompl : P (limsup E atTop)ᶜ = 0 := by
    rw [measure_compl hm (measure_ne_top _ _), h1, measure_univ, tsub_self]
  filter_upwards [mem_ae_iff.2 hcompl] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  change ω ∈ ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), E n at hω
  simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
  exact Filter.frequently_atTop.2 hω

private lemma integrable_max_one_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℕ} (hX : Measurable X) :
    Integrable (fun ω => ((max 1 (X ω) : ℕ) : ℝ)) P ↔ Integrable (fun ω => (X ω : ℝ)) P := by
  constructor
  · intro hint
    refine hint.mono' (measurable_from_top.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (le_max_right 1 _)
  · intro hint
    refine ((integrable_const (1 : ℝ)).add hint).mono'
      (measurable_from_top.comp (measurable_const.max hX)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : ((max 1 (X ω) : ℕ) : ℝ) ≤ 1 + (X ω : ℝ) := by
      exact_mod_cast (by omega : max 1 (X ω) ≤ 1 + X ω)
    exact hle

private lemma map_max_one_singleton_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) :
    P.map (fun ω => max 1 (X ω)) {0} = 0 := by
  rw [Measure.map_apply (measurable_const.max hX) (measurableSet_singleton 0)]
  have hempty : (fun ω => max 1 (X ω)) ⁻¹' {0} = ∅ := by ext ω; simp
  rw [hempty, measure_empty]

private lemma measureReal_Ici_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y)
    (hid : IdentDistrib X Y P P) (c : ℕ) :
    P.real {ω | c ≤ X ω} = P.real {ω | c ≤ Y ω} := by
  change P.real (X ⁻¹' Set.Ici c) = P.real (Y ⁻¹' Set.Ici c)
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hX measurableSet_Ici,
    ← Measure.map_apply hY measurableSet_Ici, hid.map_eq]

private lemma pProb_map_eq_measureReal_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} (hX : Measurable X) (c : ℕ) :
    pProb (P.map X) c = P.real {ω | c ≤ X ω} := by
  rw [pProb_def, measureReal_def, measureReal_def, Measure.map_apply hX measurableSet_Ici]
  rfl

private lemma integrable_one_sub_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {T : Ω → ℕ}
    (hT : Measurable T) :
    Integrable (fun ω => (1 - ε) ^ T ω) P :=
  Integrable.of_bound
    ((measurable_of_countable fun m : ℕ => (1 - ε) ^ m).comp hT).aestronglyMeasurable 1
    (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 hε.2.le) _)]
      exact pow_le_one₀ (sub_nonneg.2 hε.2.le) (by linarith [hε.1]))

private lemma image_subtype_leafSet (z w : ℕ → ℕ) (n : ℤ) :
    ((leafSet z w n).subtype (· ≤ 0)).image Subtype.val = leafSet z w n := by
  ext i
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨(mem_leafSet_iff.1 hi).2, hi⟩⟩

private lemma strictAntiOn_of_isConfigOne {u : ℤ → ℝ} (hu : IsConfigOne u) :
    StrictAntiOn u (Set.Iic 0) :=
  fun i hi j hj hij => (isConfigOne_iff.1 hu) i hi j hj hij

private lemma strictMonoOn_of_isConfigTwo {u : ℤ → ℝ} (hu : IsConfigTwo u) :
    StrictMonoOn u (Set.Iic 0) :=
  fun i hi j hj hij => (isConfigTwo_iff.1 hu) i hi j hj hij

/-! ### Errata counterexample and Section 1.1 preference bridges -/

/-- Counterexample to the intermediate step `|L_n| ≥ Λ_n` at `Surf2arXiv.tex:469`:
for `z = 1, w = 1, n = 1`, we have `L_1 = 0` and `Λ_1 = 1` (complementing
`numLeaves_le_natAbs_leftmostLeaf_add_one` in `Defs.lean`). -/
theorem numLeaves_le_natAbs_leftmostLeaf_errata_counterexample :
    ∃ (z w : ℕ → ℕ) (n : ℕ), 1 ≤ n ∧ (∀ k, 1 ≤ z k ∧ 1 ≤ w k) ∧
      (leftmostLeaf z w n).natAbs < numLeaves z w n := by
  refine ⟨fun _ => 1, fun _ => 1, 1, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  have hreach : reachSet (fun _ : ℕ => 1) (fun _ : ℕ => 1) 1 = {1, 0} := by
    rw [reachSet_pos _ _ le_rfl]; simp
  have hleaf : leafSet (fun _ : ℕ => 1) (fun _ : ℕ => 1) 1 = {0} := by
    rw [leafSet_def, hreach]; ext i; simp only [Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hL : leftmostLeaf (fun _ : ℕ => 1) (fun _ : ℕ => 1) 1 = 0 := by
    have hm := leftmostLeaf_mem (fun _ : ℕ => 1) (fun _ : ℕ => 1) 1
    rw [hleaf, Finset.mem_singleton] at hm; exact hm
  have hN : numLeaves (fun _ : ℕ => 1) (fun _ : ℕ => 1) 1 = 1 := by
    rw [numLeaves_def, hleaf, Finset.card_singleton]
  simp [hL, hN]

/-- In configuration (i) (`U_0 < U_{-1} < ...`), `V_n = U_{R_n}` (`Surf2arXiv.tex:312`). -/
theorem prefVal_configOne (z w : ℕ → ℕ) {u : ℤ → ℝ} (hu : IsConfigOne u) (n : ℤ) :
    prefVal z w u n = u (rightmostLeaf z w n) :=
  prefVal_eq_u_rightmostLeaf (strictAntiOn_of_isConfigOne hu) n

/-- In configuration (ii) (`U_0 > U_{-1} > ...`), `V_n = U_{L_n}` (`Surf2arXiv.tex:313`). -/
theorem prefVal_configTwo (z w : ℕ → ℕ) {u : ℤ → ℝ} (hu : IsConfigTwo u) (n : ℤ) :
    prefVal z w u n = u (leftmostLeaf z w n) :=
  prefVal_eq_u_leftmostLeaf (strictMonoOn_of_isConfigTwo hu) n

/-- In configuration (i), `V_n → U_0` if and only if `R_n → 0` (`Surf2arXiv.tex:337`). -/
theorem tendsto_prefVal_iff_rightmostLeaf_zero (z w : ℕ → ℕ) {u : ℤ → ℝ} (hu : IsConfigOne u) :
    Tendsto (fun n : ℕ => prefVal z w u n) atTop (𝓝 (u 0)) ↔
      Tendsto (fun n : ℕ => rightmostLeaf z w n) atTop (𝓝 0) := by
  have hu' := strictAntiOn_of_isConfigOne hu
  simp_rw [prefVal_configOne z w hu]
  constructor
  · intro hlim
    have hlt : u 0 < u (-1) := hu' (by simp) (by simp) (by omega)
    have hev : ∀ᶠ n : ℕ in atTop, u (rightmostLeaf z w n) < u (-1) :=
      (tendsto_order.1 hlim).2 (u (-1)) hlt
    have hev0 : ∀ᶠ n : ℕ in atTop, rightmostLeaf z w n = 0 := by
      filter_upwards [hev] with n hn
      have hle0 := rightmostLeaf_le_zero z w n
      by_contra hne
      rcases eq_or_lt_of_le (by omega : rightmostLeaf z w n ≤ -1) with h1 | hlt1
      · rw [h1] at hn; exact lt_irrefl _ hn
      · exact absurd (hu' hle0 (by simp) hlt1).le (not_le.2 hn)
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
  · intro hlim
    rw [nhds_discrete, tendsto_pure] at hlim
    exact tendsto_const_nhds.congr' (hlim.mono fun n hn => by dsimp; rw [hn])

/-- In configuration (ii) with `U_i → a` as `i → -∞`, `V_n → a` if and only if
`L_n → -∞` (`Surf2arXiv.tex:338`). -/
theorem tendsto_prefVal_configTwo_iff (z w : ℕ → ℕ) {u : ℤ → ℝ} (hu : IsConfigTwo u) {a : ℝ}
    (hu_lim : Tendsto u atBot (𝓝 a)) :
    Tendsto (fun n : ℕ => prefVal z w u n) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ => leftmostLeaf z w n) atTop atBot := by
  have hu' := strictMonoOn_of_isConfigTwo hu
  simp_rw [prefVal_configTwo z w hu]
  constructor
  · intro hlim
    rw [tendsto_atTop_atBot]
    intro M
    let M' : ℤ := min M 0
    have ha_le : a ≤ u (M' - 1) := by
      refine le_of_tendsto hu_lim ?_
      filter_upwards [eventually_le_atBot (M' - 1)] with j hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact (hu' (by simp only [Set.mem_Iic]; omega)
          (by simp only [Set.mem_Iic]; omega) hlt).le
    have hlt_M' : a < u M' :=
      ha_le.trans_lt (hu' (by simp only [Set.mem_Iic]; omega) (min_le_right M 0) (by omega))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (u M') hlt_M')
    refine ⟨N, fun n hn => ?_⟩
    by_contra hnot
    rcases eq_or_lt_of_le (by omega : M' ≤ leftmostLeaf z w n) with heq | hlt
    · rw [heq] at hN; exact lt_irrefl _ (hN n hn)
    · exact absurd (hu' (min_le_right M 0) (leftmostLeaf_le_zero z w n) hlt).le
        (not_le.2 (hN n hn))
  · exact fun hlim => hu_lim.comp hlim

private lemma measurableSet_leafSet_eq {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) (n : ℤ) (T : Finset ℤ) :
    MeasurableSet {ω | leafSet (fun k => Z k ω) (fun k => W k ω) n = T} := by
  have hm : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℕ) => decide (leafSet p.1 p.2 n = T)) := by
    refine measurable_of_prefix_k (c := 2) (N := n.toNat)
      (Z := fun i k (p : (ℕ → ℕ) × (ℕ → ℕ)) => if i = 0 then p.1 k else p.2 k)
      (f := fun x => decide (leafSet (x 0) (x 1) n = T)) ?_ ?_
    · intro x y hxy
      simp only [leafSet_def, reachSet_congr fun k _ hk2 => ⟨hxy 0 k hk2, hxy 1 k hk2⟩]
    · intro i k; fin_cases i
      · exact (measurable_pi_apply k).comp measurable_fst
      · exact (measurable_pi_apply k).comp measurable_snd
  have hm' := hm.comp ((measurable_pi_iff.2 hZ).prodMk (measurable_pi_iff.2 hW))
  convert hm' (measurableSet_singleton true) using 1
  ext ω; simp

private lemma measurableSet_leafSet_eq_pair (n : ℤ) (T : Finset ℤ) :
    MeasurableSet {p : (ℕ → ℕ) × (ℕ → ℕ) | leafSet p.1 p.2 n = T} :=
  measurableSet_leafSet_eq (fun k => (measurable_pi_apply k).comp measurable_fst)
    (fun k => (measurable_pi_apply k).comp measurable_snd) n T

private lemma inf'_image_subtype_eq {s : Finset ℤ} {S : Finset {i : ℤ // i ≤ 0}}
    (hs : s.Nonempty) (hS : S.Nonempty) (heq : s = S.image Subtype.val) (f : ℤ → ℝ) :
    s.inf' hs f = S.inf' hS (fun i => f i.1) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun i hi =>
      Finset.inf'_le f (heq ▸ Finset.mem_image_of_mem Subtype.val hi)
  · exact Finset.le_inf' _ _ fun j hj => by
      rw [heq, Finset.mem_image] at hj
      rcases hj with ⟨i, hi, rfl⟩
      exact Finset.inf'_le (fun i : {i : ℤ // i ≤ 0} => f i.1) hi

private lemma measurable_prefVal {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i)) (n : ℤ) :
    Measurable fun ω => prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n := by
  intro s hs
  let part : Finset {i : ℤ // i ≤ 0} → Set Ω := fun S =>
    {ω | leafSet (fun k => Z k ω) (fun k => W k ω) n = S.image Subtype.val}
  have hpre : (fun ω => prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n) ⁻¹' s =
      ⋃ S : {S : Finset {i : ℤ // i ≤ 0} // S.Nonempty},
        part S.1 ∩ (fun ω => S.1.inf' S.2 fun i => U i.1 ω) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, part]
    constructor
    · intro hω
      let S₀ : Finset {i : ℤ // i ≤ 0} :=
        (leafSet (fun k => Z k ω) (fun k => W k ω) n).subtype (· ≤ 0)
      have hS₀_img := image_subtype_leafSet (fun k => Z k ω) (fun k => W k ω) n
      have hS₀_ne : S₀.Nonempty := by
        obtain ⟨i, hi⟩ := leafSet_nonempty (fun k => Z k ω) (fun k => W k ω) n
        exact ⟨⟨i, (mem_leafSet_iff.1 hi).2⟩, Finset.mem_subtype.2 hi⟩
      refine ⟨⟨S₀, hS₀_ne⟩, hS₀_img.symm, ?_⟩
      rwa [prefVal_eq_inf', inf'_image_subtype_eq (leafSet_nonempty _ _ _) hS₀_ne hS₀_img.symm]
        at hω
    · rintro ⟨⟨S, hS⟩, heq, hω⟩
      rwa [prefVal_eq_inf', inf'_image_subtype_eq (leafSet_nonempty _ _ _) hS heq]
  rw [hpre]
  refine MeasurableSet.iUnion fun S => (measurableSet_leafSet_eq hZ hW n _).inter ?_
  have hmeas_inf : Measurable fun ω => S.1.inf' S.2 fun i => U i.1 ω := by
    rcases S with ⟨S, hS⟩
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a T ha ih =>
      by_cases hT : T.Nonempty
      · simp_rw [Finset.inf'_insert hT]; exact (hU a.1 a.2).min (ih hT)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT; simpa using hU a.1 a.2
  exact hmeas_inf hs

private lemma measure_prob_prefVal_gt_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZWU_indep : IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P)
    {M : Ω → ℕ} {g : (ℕ → ℕ) × (ℕ → ℕ) → ℕ}
    (hg : Measurable g) (hMg : ∀ ω, M ω = g (fun k => Z k ω, fun k => W k ω))
    (t : ℕ) (n : ℕ → ℤ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P ({ω | M ω = t} ∩ {ω | ε < prefVal (fun k => Z k ω) (fun k => W k ω)
        (fun i => U i ω) (n t)}) =
      ∫⁻ ω in {ω | M ω = t},
        ENNReal.ofReal ((1 - ε) ^ numLeaves (fun k => Z k ω) (fun k => W k ω) (n t)) ∂P := by
  let Φ : Ω → (ℕ → ℕ) × (ℕ → ℕ) := fun ω => (fun k => Z k ω, fun k => W k ω)
  let Ψ : Ω → ({i : ℤ // i ≤ 0} → ℝ) := fun ω i => U i.1 ω
  have hΦ : Measurable Φ := (measurable_pi_iff.2 hZ).prodMk (measurable_pi_iff.2 hW)
  let B : Finset {i : ℤ // i ≤ 0} → Set ((ℕ → ℕ) × (ℕ → ℕ)) := fun S =>
    {p | g p = t ∧ leafSet p.1 p.2 (n t) = S.image Subtype.val}
  have hB_meas : ∀ S, MeasurableSet (B S) := fun S =>
    (hg (measurableSet_singleton t)).inter (measurableSet_leafSet_eq_pair (n t) _)
  let A : Finset {i : ℤ // i ≤ 0} → Set Ω := fun S => Φ ⁻¹' B S
  have hA_meas : ∀ S, MeasurableSet (A S) := fun S => hΦ (hB_meas S)
  have hA_disj : Pairwise fun S₁ S₂ => Disjoint (A S₁) (A S₂) := fun _ _ hne =>
    Set.disjoint_left.2 fun _ h1 h2 =>
      hne (Finset.image_injective Subtype.val_injective (h1.2.symm.trans h2.2))
  have hA_union : (⋃ S : Finset {i : ℤ // i ≤ 0}, A S) = {ω | M ω = t} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, B, A, Φ]
    exact ⟨fun ⟨_, ht, _⟩ => (hMg ω).symm ▸ ht, fun ht =>
      ⟨(leafSet (fun k => Z k ω) (fun k => W k ω) (n t)).subtype (· ≤ 0),
        hMg ω ▸ ht, (image_subtype_leafSet _ _ _).symm⟩⟩
  have hU_prob : ∀ i : {i : ℤ // i ≤ 0}, P (U i.1 ⁻¹' Set.Ioi ε) = ENNReal.ofReal (1 - ε) := by
    intro i; rw [← Measure.map_apply (hU i.1 i.2) measurableSet_Ioi, hU_law i.1 i.2,
      Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi ε ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc ε 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hε.1.le.trans h1.le, h2⟩⟩
    rw [hinter, Real.volume_Ioc]
  let E : Set Ω := {ω | ε < prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) (n t)}
  have hAE_eq : ∀ S : Finset {i : ℤ // i ≤ 0},
      P (A S ∩ E) = P (A S) * ENNReal.ofReal ((1 - ε) ^ S.card) := fun S => by
    let Uset : Set ({i : ℤ // i ≤ 0} → ℝ) := ⋂ i ∈ S, (fun u => u i) ⁻¹' Set.Ioi ε
    have hUset_meas : MeasurableSet Uset := MeasurableSet.biInter S.countable_toSet fun i _ =>
      (measurable_pi_apply i) measurableSet_Ioi
    have hinter_eq : A S ∩ E = Φ ⁻¹' B S ∩ Ψ ⁻¹' Uset := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
        A, E, Uset, B, Φ, Ψ, prefVal_eq_inf']
      refine ⟨fun ⟨⟨ht, hleaf⟩, hp⟩ => ⟨⟨ht, hleaf⟩, fun i hi =>
        (Finset.lt_inf'_iff _).1 hp i.1 (hleaf ▸ Finset.mem_image_of_mem _ hi)⟩,
        fun ⟨⟨ht, hleaf⟩, hall⟩ => ⟨⟨ht, hleaf⟩, (Finset.lt_inf'_iff _).2 fun j hj => by
          rw [hleaf, Finset.mem_image] at hj; rcases hj with ⟨i, hi, rfl⟩; exact hall i hi⟩⟩
    rw [hinter_eq, hZWU_indep.measure_inter_preimage_eq_mul (B S) Uset (hB_meas S) hUset_meas]
    have hpre_U : Ψ ⁻¹' Uset = ⋂ i ∈ S, U i.1 ⁻¹' Set.Ioi ε := by ext ω; simp [Uset, Ψ]
    rw [hpre_U, hU_indep.meas_biInter (fun i _ => ⟨Set.Ioi ε, measurableSet_Ioi, rfl⟩)]
    simp only [hU_prob, Finset.prod_const]; rw [ENNReal.ofReal_pow (sub_nonneg.2 hε.2.le)]
  have hLHS : P ({ω | M ω = t} ∩ E) =
      ∑' S : Finset {i : ℤ // i ≤ 0}, P (A S) * ENNReal.ofReal ((1 - ε) ^ S.card) := by
    rw [← hA_union, Set.iUnion_inter, measure_iUnion]
    · exact tsum_congr hAE_eq
    · exact fun _ _ hne => (hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    · exact fun S => (hA_meas S).inter ((measurable_prefVal hZ hW hU (n t)) measurableSet_Ioi)
  have hM_meas : MeasurableSet {ω | M ω = t} := by
    rw [show {ω | M ω = t} = Φ ⁻¹' (g ⁻¹' {t}) by ext ω; simp [Φ, hMg]]
    exact hΦ (hg (measurableSet_singleton t))
  have hind_eq : (fun ω => {ω | M ω = t}.indicator (fun ω =>
      ENNReal.ofReal ((1 - ε) ^ numLeaves (fun k => Z k ω) (fun k => W k ω) (n t))) ω) =
      fun ω => ∑' S : Finset {i : ℤ // i ≤ 0},
        (A S).indicator (fun _ => ENNReal.ofReal ((1 - ε) ^ S.card)) ω := by
    ext ω
    by_cases hω : ω ∈ {ω | M ω = t}
    · rw [Set.indicator_of_mem hω]
      obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 (hA_union ▸ hω : ω ∈ ⋃ S, A S)
      rw [tsum_eq_single S₀]
      · rw [Set.indicator_of_mem hS₀, numLeaves_def, hS₀.2,
          Finset.card_image_of_injective S₀ Subtype.val_injective]
      · intro S hS; rw [Set.indicator_of_notMem]; intro hmem
        exact (Set.disjoint_left.1 (hA_disj hS) hmem hS₀).elim
    · have hzero : (fun S : Finset {i : ℤ // i ≤ 0} =>
          (A S).indicator (fun _ => ENNReal.ofReal ((1 - ε) ^ S.card)) ω) = fun _ => 0 :=
        funext fun S => Set.indicator_of_notMem
          (fun hmem => hω (hA_union ▸ Set.mem_iUnion.2 ⟨S, hmem⟩)) _
      rw [Set.indicator_of_notMem hω, hzero, tsum_zero]
  rw [hLHS, ← lintegral_indicator hM_meas, hind_eq, lintegral_tsum]
  · exact tsum_congr fun S => by
      rw [lintegral_indicator (hA_meas S), setLIntegral_const, mul_comm]
  · exact fun S => (measurable_const.indicator (hA_meas S)).aemeasurable

/-- In configuration (iii) with `(U_i)_{i ≤ 0}` i.i.d. `Uniform(0, 1)` independent of `(Z, W)`,
`P(V_n > ε) = E[(1 - ε)^{Λ_n}]` for every `ε ∈ (0, 1)` (`Surf2arXiv.tex:314, 338`). -/
theorem prob_prefVal_gt_configThree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZWU_indep : IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P)
    (n : ℤ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ε < prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n} =
      ∫ ω, (1 - ε) ^ numLeaves (fun k => Z k ω) (fun k => W k ω) n ∂P := by
  have haux := measure_prob_prefVal_gt_aux hZ hW hU hU_law hU_indep hZWU_indep
    (M := fun _ => (0 : ℕ)) (g := fun _ => (0 : ℕ)) measurable_const (fun _ => rfl) 0
    (fun _ => n) hε
  rw [show {ω : Ω | (0 : ℕ) = 0} = Set.univ by ext; simp, Set.univ_inter,
    Measure.restrict_univ] at haux
  have hmeas : Measurable fun ω => (1 - ε) ^ numLeaves (fun k => Z k ω) (fun k => W k ω) n :=
    (measurable_of_countable (fun m : ℕ => (1 - ε) ^ m)).comp (measurable_numLeaves hZ hW n)
  rw [measureReal_def, haux, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => pow_nonneg (sub_nonneg.2 hε.2.le) _) hmeas.aestronglyMeasurable]

/-- Configuration (iii) weak consistency equivalence (`Surf2arXiv.tex:338`): `Λ_n → ∞` in
probability if and only if `P(V_n > ε) → 0` for all `ε ∈ (0, 1)`. -/
theorem isWeaklyConsistentConfigThree_iff_tendsto_prob_prefVal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZWU_indep : IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P) :
    IsWeaklyConsistentConfigThree P
        (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => P.real
        {ω | ε < prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n}) atTop (𝓝 0) := by
  let Λ : ℕ → Ω → ℕ := fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n
  have hΛ : ∀ n, Measurable (Λ n) := fun n => measurable_numLeaves hZ hW n
  constructor
  · intro hweak ε hε
    rw [isWeaklyConsistentConfigThree_def] at hweak
    simp_rw [prob_prefVal_gt_configThree hZ hW hU hU_law hU_indep hZWU_indep _ hε]
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hpow_lim : Tendsto (fun M : ℕ => (1 - ε) ^ (M + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hε.2.le) (by linarith [hε.1])).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hpow_lim).2 (δ / 2) (by positivity))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hweak M) (δ / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    let A : Set Ω := {ω | Λ n ω ≤ M}
    have hA : MeasurableSet A := (hΛ n) measurableSet_Iic
    have hle_ind : ∀ ω, (1 - ε) ^ Λ n ω ≤
        A.indicator (fun _ => (1 : ℝ)) ω + (1 - ε) ^ (M + 1) := fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have h1 : (1 - ε) ^ Λ n ω ≤ 1 := pow_le_one₀ (sub_nonneg.2 hε.2.le) (by linarith [hε.1])
        linarith [pow_nonneg (sub_nonneg.2 hε.2.le) (M + 1)]
      · rw [Set.indicator_of_notMem hω, zero_add]
        have hgt : M + 1 ≤ Λ n ω := by simp only [A, Set.mem_ofPred_eq] at hω; omega
        exact pow_le_pow_of_le_one (sub_nonneg.2 hε.2.le) (by linarith [hε.1]) hgt
    have hint_le : ∫ ω, (1 - ε) ^ Λ n ω ∂P ≤ P.real A + (1 - ε) ^ (M + 1) :=
      (integral_mono (integrable_one_sub_pow hε (hΛ n))
        (((integrable_const 1).indicator hA).add (integrable_const _)) hle_ind).trans_eq (by
          dsimp only [Pi.add_apply]
          rw [integral_add ((integrable_const 1).indicator hA) (integrable_const _),
            integral_indicator hA, setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul]
          simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, mul_one])
    have hdist_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      pow_nonneg (sub_nonneg.2 hε.2.le) _)]
    linarith [hM M le_rfl]
  · intro hlim
    rw [isWeaklyConsistentConfigThree_def]
    intro M
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have hlim_half := hlim (1 / 2) hhalf
    simp_rw [prob_prefVal_gt_configThree hZ hW hU hU_law hU_indep hZWU_indep _ hhalf] at hlim_half
    have hbound : ∀ n : ℕ, P.real {ω | Λ n ω ≤ M} ≤
        2 ^ M * ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P := fun n => by
      let A : Set Ω := {ω | Λ n ω ≤ M}
      have hA : MeasurableSet A := (hΛ n) measurableSet_Iic
      have hle_ind : ∀ ω, A.indicator (fun _ => (1 / 2 : ℝ) ^ M) ω ≤
          (1 - (1 / 2 : ℝ)) ^ Λ n ω := fun ω => by
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω
        · rw [Set.indicator_of_notMem hω]; exact pow_nonneg (by norm_num) _
      have hint_ge : (1 / 2 : ℝ) ^ M * P.real A ≤ ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P := by
        calc (1 / 2 : ℝ) ^ M * P.real A
            = ∫ ω, A.indicator (fun _ => (1 / 2 : ℝ) ^ M) ω ∂P := by
              rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P :=
              integral_mono ((integrable_const _).indicator hA)
                (integrable_one_sub_pow hhalf (hΛ n)) hle_ind
      calc P.real A = (2 : ℝ) ^ M * ((1 / 2 : ℝ) ^ M * P.real A) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ M * ∫ ω, (1 - (1 / 2 : ℝ)) ^ Λ n ω ∂P :=
            mul_le_mul_of_nonneg_left hint_ge (by positivity)
    exact squeeze_zero (fun _ => measureReal_nonneg) hbound
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ M)).mul hlim_half)

/-! ### Pareto tail regimes (`Surf2arXiv.tex:436-446`) -/

/-- Pareto tail condition `q_n = Θ(n^{-(1 + α)})` with `α > 0` (`Surf2arXiv.tex:438`). -/
def HasParetoTails (μ : Measure ℕ) (α : ℝ) : Prop :=
  0 < α ∧ ∃ c₁ c₂ : ℝ, ∃ N : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ n : ℕ, N ≤ n → 1 ≤ n →
      c₁ * (n : ℝ) ^ (-(1 + α)) ≤ qProb μ n ∧ qProb μ n ≤ c₂ * (n : ℝ) ^ (-(1 + α))

lemma hasParetoTails_def (μ : Measure ℕ) (α : ℝ) :
    HasParetoTails μ α =
      (0 < α ∧ ∃ c₁ c₂ : ℝ, ∃ N : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ n : ℕ, N ≤ n → 1 ≤ n →
          c₁ * (n : ℝ) ^ (-(1 + α)) ≤ qProb μ n ∧ qProb μ n ≤ c₂ * (n : ℝ) ^ (-(1 + α))) := by
  unfold HasParetoTails; rfl

private lemma pProb_eq_tsum_qProb (μ : Measure ℕ) [IsFiniteMeasure μ] (n : ℕ) :
    pProb μ n = ∑' j : ℕ, qProb μ (n + j) := by
  have hunion : Set.Ici n = ⋃ j : ℕ, ({n + j} : Set ℕ) := by
    ext k; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨k - n, by omega⟩, fun ⟨j, hj⟩ => by omega⟩
  have hdisj : Pairwise fun j₁ j₂ : ℕ => Disjoint ({n + j₁} : Set ℕ) {n + j₂} := fun _ _ h => by
    simpa [Set.disjoint_singleton] using (by omega : n + _ ≠ n + _)
  have hmeas : μ (Set.Ici n) = ∑' j : ℕ, μ {n + j} := by
    rw [hunion, measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
  rw [pProb_def, measureReal_def, hmeas, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  simp_rw [qProb_def, measureReal_def]

private lemma summable_qProb_of_finite (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun k : ℕ => qProb μ k) := by
  have huniv : (Set.univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) := by ext; simp
  have hdisj : Pairwise fun k₁ k₂ : ℕ => Disjoint ({k₁} : Set ℕ) {k₂} := fun _ _ h => by
    simpa [Set.disjoint_singleton] using h
  have hne : (∑' k : ℕ, μ {k}) ≠ ⊤ := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_singleton _), ← huniv]
    exact measure_ne_top _ _
  simpa only [qProb_def, measureReal_def] using ENNReal.summable_toReal hne

/-- `q_n = Θ(n^{-(1+α)})` implies `p_n = Θ(n^{-α})` (`Surf2arXiv.tex:438`). -/
theorem hasParetoTails_pProb_bounds {μ : Measure ℕ} [IsProbabilityMeasure μ] {α : ℝ}
    (hP : HasParetoTails μ α) :
    ∃ d₁ d₂ : ℝ, ∃ M : ℕ, 0 < d₁ ∧ 0 < d₂ ∧
      ∀ n : ℕ, M ≤ n → 1 ≤ n →
        d₁ * (n : ℝ) ^ (-α) ≤ pProb μ n ∧ pProb μ n ≤ d₂ * (n : ℝ) ^ (-α) := by
  rcases hP with ⟨hα, c₁, c₂, N, hc₁, hc₂, hq⟩
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨c₁ * (2 : ℝ) ^ (-(1 + α)), c₂ / (1 - r), max 1 N,
    mul_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) _), div_pos hc₂ (sub_pos.2 hr_lt), ?_⟩
  intro n hnM hn1
  have hnN : N ≤ n := (le_max_right 1 N).trans hnM
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsum_q : Summable (fun j : ℕ => qProb μ (n + j)) :=
    (summable_qProb_of_finite μ).comp_injective (fun _ _ h => by omega)
  have hp_eq := pProb_eq_tsum_qProb μ n
  have hrpow_step : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (m : ℝ) ^ (-(1 + α)) = (m : ℝ) ^ (-α) :=
    fun m hm => by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]; ring_nf
  constructor
  · have hterm : ∀ j ∈ Finset.range n,
        c₁ * (2 : ℝ) ^ (-(1 + α)) * (n : ℝ) ^ (-(1 + α)) ≤ qProb μ (n + j) := fun j hj => by
      have hjlt : j < n := Finset.mem_range.1 hj
      have hpow : (2 * (n : ℝ)) ^ (-(1 + α)) ≤ ((n + j : ℕ) : ℝ) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (by omega : n + j ≤ 2 * n)) (by linarith)
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at hpow
      have h1 := mul_le_mul_of_nonneg_left hpow hc₁.le
      have h2 := (hq (n + j) (by omega) (by omega)).1
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hlow : c₁ * (2 : ℝ) ^ (-(1 + α)) * (n : ℝ) ^ (-α) ≤
        ∑ j ∈ Finset.range n, qProb μ (n + j) := by
      have hm : c₁ * (2 : ℝ) ^ (-(1 + α)) * (n : ℝ) ^ (-α) =
          (n : ℝ) * (c₁ * (2 : ℝ) ^ (-(1 + α)) * (n : ℝ) ^ (-(1 + α))) := by
        rw [← hrpow_step n hn1]; ring
      linarith
    rw [hp_eq]
    exact hlow.trans (hsum_q.sum_le_tsum (Finset.range n) fun _ _ => qProb_nonneg μ _)
  · have hblock : ∀ k : ℕ,
        ∑ m ∈ Finset.Ico (2 ^ k * n) (2 ^ (k + 1) * n), qProb μ m ≤
          c₂ * r ^ k * (n : ℝ) ^ (-α) := fun k => by
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hm_pos : 1 ≤ 2 ^ k * n := Nat.mul_pos h2k_pos hn1
      have hn_le : n ≤ 2 ^ k * n := Nat.le_mul_of_pos_left n h2k_pos
      have hterm : ∀ m ∈ Finset.Ico (2 ^ k * n) (2 ^ (k + 1) * n),
          qProb μ m ≤ c₂ * ((2 ^ k * n : ℕ) : ℝ) ^ (-(1 + α)) := fun m hm => by
        rw [Finset.mem_Ico] at hm
        have hle : ((2 ^ k * n : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have hpow := Real.rpow_le_rpow_of_nonpos (z := -(1 + α)) (by positivity) hle (by linarith)
        exact (hq m (by omega) (by omega)).2.trans (mul_le_mul_of_nonneg_left hpow hc₂.le)
      have hsum_le := Finset.sum_le_sum hterm
      have hcard : (Finset.Ico (2 ^ k * n) (2 ^ (k + 1) * n)).card = 2 ^ k * n := by
        have h2 : 2 ^ (k + 1) * n = 2 ^ k * n + 2 ^ k * n := by rw [pow_succ]; ring
        rw [Nat.card_Ico]; omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_le
      have hsplit : ((2 ^ k * n : ℕ) : ℝ) ^ (-α) = r ^ k * (n : ℝ) ^ (-α) := by
        push_cast
        rw [Real.mul_rpow (by positivity) hn_pos.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (-α), Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      calc ∑ m ∈ Finset.Ico (2 ^ k * n) (2 ^ (k + 1) * n), qProb μ m
          ≤ c₂ * (((2 ^ k * n : ℕ) : ℝ) * ((2 ^ k * n : ℕ) : ℝ) ^ (-(1 + α))) := by linarith
        _ = c₂ * r ^ k * (n : ℝ) ^ (-α) := by rw [hrpow_step _ hm_pos, hsplit]; ring
    have hdecomp : ∀ K : ℕ, ∑ m ∈ Finset.Ico n (2 ^ K * n), qProb μ m =
        ∑ k ∈ Finset.range K,
          ∑ m ∈ Finset.Ico (2 ^ k * n) (2 ^ (k + 1) * n), qProb μ m := fun K => by
      induction K with
      | zero => simp
      | succ m ihm =>
        have hm0 : n ≤ 2 ^ m * n := Nat.le_mul_of_pos_left n (Nat.one_le_pow m 2 (by norm_num))
        have hm1 : 2 ^ m * n ≤ 2 ^ (m + 1) * n :=
          Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
        rw [Finset.sum_range_succ, ← ihm, Finset.sum_Ico_consecutive _ hm0 hm1]
    have hsum_N : ∀ N' : ℕ,
        ∑ j ∈ Finset.range N', qProb μ (n + j) ≤ (c₂ / (1 - r)) * (n : ℝ) ^ (-α) := fun N' => by
      have h1p : 1 + N' ≤ 2 ^ N' := by
        induction N' with | zero => simp | succ k ih => rw [pow_succ]; omega
      have hsub_n : n + N' ≤ 2 ^ N' * n :=
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right N' hn1) n).trans_eq (by ring) |>.trans
          (Nat.mul_le_mul_right n h1p)
      have hgeom : ∑ k ∈ Finset.range N', r ^ k ≤ (1 - r)⁻¹ :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt).sum_le_tsum (Finset.range N')
          (fun _ _ => pow_nonneg hr_pos.le _) |>.trans_eq
            (tsum_geometric_of_lt_one hr_pos.le hr_lt)
      have hico : ∑ j ∈ Finset.range N', qProb μ (n + j) =
          ∑ m ∈ Finset.Ico n (n + N'), qProb μ m := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      calc ∑ j ∈ Finset.range N', qProb μ (n + j)
          = ∑ m ∈ Finset.Ico n (n + N'), qProb μ m := hico
        _ ≤ ∑ m ∈ Finset.Ico n (2 ^ N' * n), qProb μ m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hsub_n)
                fun _ _ _ => qProb_nonneg μ _
        _ ≤ ∑ k ∈ Finset.range N', c₂ * r ^ k * (n : ℝ) ^ (-α) := by
              rw [hdecomp N']; exact Finset.sum_le_sum fun k _ => hblock k
        _ = c₂ * (n : ℝ) ^ (-α) * ∑ k ∈ Finset.range N', r ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ c₂ * (n : ℝ) ^ (-α) * (1 - r)⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom (mul_nonneg hc₂.le (Real.rpow_nonneg hn_pos.le _))
        _ = (c₂ / (1 - r)) * (n : ℝ) ^ (-α) := by ring
    rw [hp_eq]
    exact hsum_q.tsum_le_of_sum_range_le hsum_N

private lemma summable_theta_rpow {p : ℝ} {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) {d₁ d₂ : ℝ} (M : ℕ)
    (hd₁ : 0 < d₁)
    (hbounds : ∀ n : ℕ, M ≤ n → 1 ≤ n → d₁ * (n : ℝ) ^ (-p) ≤ f n ∧ f n ≤ d₂ * (n : ℝ) ^ (-p)) :
    Summable (fun k : ℕ => f (k + 1)) ↔ 1 < p := by
  let M₀ : ℕ := max 1 M
  have hshift : Summable (fun k : ℕ => f (k + 1)) ↔ Summable (fun j : ℕ => f (j + M₀)) := by
    rw [← summable_nat_add_iff (M₀ - 1)]
    have heq : (fun j : ℕ => f (j + (M₀ - 1) + 1)) = fun j : ℕ => f (j + M₀) := by
      ext j; congr 1; omega
    rw [heq]
  have hrpow : Summable (fun j : ℕ => ((j + M₀ : ℕ) : ℝ) ^ (-p)) ↔ 1 < p := by
    rw [summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) M₀, Real.summable_nat_rpow]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hshift, ← hrpow]
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) (fun j => ?_)
      (hsum.mul_left d₁⁻¹)
    calc ((j + M₀ : ℕ) : ℝ) ^ (-p) = d₁⁻¹ * (d₁ * ((j + M₀ : ℕ) : ℝ) ^ (-p)) := by
          field_simp [hd₁.ne']
      _ ≤ d₁⁻¹ * f (j + M₀) := mul_le_mul_of_nonneg_left (hbounds _ (by omega) (by omega)).1
          (inv_nonneg.2 hd₁.le)
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ => hf0 _) (fun j => ?_) (hsum.mul_left d₂)
    exact (hbounds (j + M₀) (by omega) (by omega)).2

/-- Pareto tail regime classification (`Surf2arXiv.tex:436-446`):
* `α > 1` yields finite mean (`E Z < ∞`);
* `1/2 < α ≤ 1` yields moderate tails (`E Z = ∞` and `E min(Z, W) < ∞`);
* `0 < α ≤ 1/2` yields heavy tails (`E min(Z, W) = ∞`);
* `0 < α < 1/2` yields `∑_{n ≥ 0} r_n^2 < ∞`. -/
theorem pareto_regimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : Ω → ℕ} (hZ : Measurable Z) (hW : Measurable W)
    (hindep : IndepFun Z W P) (hid : IdentDistrib W Z P P) {α : ℝ}
    (hpareto : HasParetoTails (P.map Z) α) :
    (1 < α → Integrable (fun ω => (Z ω : ℝ)) P) ∧
    (1 / 2 < α ∧ α ≤ 1 →
      ¬Integrable (fun ω => (Z ω : ℝ)) P ∧
      Integrable (fun ω => ((min (Z ω) (W ω) : ℕ) : ℝ)) P) ∧
    (0 < α ∧ α ≤ 1 / 2 → ¬Integrable (fun ω => ((min (Z ω) (W ω) : ℕ) : ℝ)) P) ∧
    (0 < α ∧ α < 1 / 2 → Summable (fun n : ℕ => (rProb (P.map Z) n) ^ 2)) := by
  let μ : Measure ℕ := P.map Z
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 ‹_›
  obtain ⟨d₁, d₂, M, hd₁, _, hp_bounds⟩ := hasParetoTails_pProb_bounds hpareto
  have htail_eq : (fun k : ℕ => P.real {ω | k + 1 ≤ Z ω}) = fun k : ℕ => pProb μ (k + 1) := by
    ext k; exact (pProb_map_eq_measureReal_Ici hZ (k + 1)).symm
  have hZ_iff : Integrable (fun ω => (Z ω : ℝ)) P ↔ 1 < α := by
    rw [integrable_natCast_iff_summable_tail hZ, htail_eq]
    exact summable_theta_rpow (fun _ => pProb_nonneg μ _) M hd₁ hp_bounds
  have hmin_iff : Integrable (fun ω => ((min (Z ω) (W ω) : ℕ) : ℝ)) P ↔ 1 < 2 * α := by
    rw [integrable_min_two_iff hZ hW hindep hid]
    simp_rw [congrFun htail_eq]
    refine summable_theta_rpow (fun _ => sq_nonneg _) (d₂ := d₂ ^ 2) M (pow_pos hd₁ 2)
      fun n hnM hn1 => ?_
    obtain ⟨hl, hu⟩ := hp_bounds n hnM hn1
    have hpow_eq : ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    rw [← hpow_eq, ← mul_pow, ← mul_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) hl 2, pow_le_pow_left₀ (pProb_nonneg μ n) hu 2⟩
  refine ⟨fun h => hZ_iff.2 h, fun ⟨_, _⟩ => ⟨?_, ?_⟩, fun ⟨_, _⟩ => ?_, fun ⟨hα0, hα_lt⟩ => ?_⟩
  · rw [hZ_iff]; linarith
  · rw [hmin_iff]; linarith
  · rw [hmin_iff]; linarith
  · rcases hpareto with ⟨_, c₁, _, N, hc₁, _, hq⟩
    exact summable_rProb_sq_of_pareto_lower' μ hα0 hα_lt c₁ (max 1 N) hc₁ fun n hn =>
      (hq n (le_trans (le_max_right 1 N) hn) (le_trans (le_max_left 1 N) hn)).1

/-! ### Light tails: `Theorem M bounded as` (`Surf2arXiv.tex:455-470`) -/

/-- Union bound `P(L_∞ ≤ -x) ≤ 2 ∑_{n=1}^∞ p_{n+x}` for `x ≥ 1` (`Surf2arXiv.tex:463`). -/
theorem prob_exists_leftmostLeaf_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hint : Integrable (fun ω => (Z 0 ω : ℝ)) P) {x : ℕ} (hx : 1 ≤ x) :
    P.real {ω | ∃ n : ℕ, leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n ≤ -(x : ℤ)} ≤
      2 * ∑' n : ℕ, pProb (P.map (Z 0)) (n + 1 + x) := by
  let μ : Measure ℕ := P.map (Z 0)
  have hsum_all : Summable (fun k : ℕ => pProb μ (k + 1)) := by
    rw [integrable_natCast_iff_summable_tail (hZ 0)] at hint
    convert hint using 1; ext k; exact pProb_map_eq_measureReal_Ici (hZ 0) (k + 1)
  have hsum_shift : Summable (fun n : ℕ => pProb μ (n + 1 + x)) := by
    simpa only [Nat.add_assoc, Nat.add_comm x 1] using (summable_nat_add_iff x).2 hsum_all
  have hsub : {ω | ∃ n : ℕ, leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n ≤ -(x : ℤ)} ⊆
      (⋃ n : ℕ, {ω | n + 1 + x ≤ Z (n + 1) ω}) ∪
        (⋃ n : ℕ, {ω | n + 1 + x ≤ W (n + 1) ω}) := by
    intro ω ⟨n, hn⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le]
      at hnot
    have hln := leftmostLeaf_gt_of_forall_sub_gt hx (z := fun k => Z k ω) (w := fun k => W k ω)
      (n := n) fun m hm1 _ => by
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        have hz := hnot.1 r; have hw := hnot.2 r; omega
    omega
  have hmeas_union : ∀ (X : ℕ → Ω → ℕ), (∀ k, Measurable (X k)) →
      (∀ k, IdentDistrib (X k) (Z 0) P P) →
      P (⋃ n : ℕ, {ω | n + 1 + x ≤ X (n + 1) ω}) ≤
        ENNReal.ofReal (∑' n : ℕ, pProb μ (n + 1 + x)) := fun X hX hidX => by
    have hle := measure_iUnion_le (μ := P) (fun n : ℕ => {ω | n + 1 + x ≤ X (n + 1) ω})
    have heq : ∀ n : ℕ, P {ω | n + 1 + x ≤ X (n + 1) ω} =
        ENNReal.ofReal (pProb μ (n + 1 + x)) := fun n => by
      change P (X (n + 1) ⁻¹' Set.Ici (n + 1 + x)) = _
      rw [← Measure.map_apply (hX (n + 1)) measurableSet_Ici, (hidX (n + 1)).map_eq,
        pProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [heq] at hle
    rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pProb_nonneg μ _) hsum_shift] at hle
  have hreal_u : ∀ (X : ℕ → Ω → ℕ), (∀ k, Measurable (X k)) →
      (∀ k, IdentDistrib (X k) (Z 0) P P) →
      P.real (⋃ n : ℕ, {ω | n + 1 + x ≤ X (n + 1) ω}) ≤ ∑' n : ℕ, pProb μ (n + 1 + x) :=
    fun X hX hidX => by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmeas_union X hX hidX)).trans_eq
        (ENNReal.toReal_ofReal (tsum_nonneg fun _ => pProb_nonneg μ _))
  calc P.real {ω | ∃ n : ℕ, leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n ≤ -(x : ℤ)}
      ≤ P.real ((⋃ n : ℕ, {ω | n + 1 + x ≤ Z (n + 1) ω}) ∪
          (⋃ n : ℕ, {ω | n + 1 + x ≤ W (n + 1) ω})) := measureReal_mono hsub
    _ ≤ P.real (⋃ n : ℕ, {ω | n + 1 + x ≤ Z (n + 1) ω}) +
          P.real (⋃ n : ℕ, {ω | n + 1 + x ≤ W (n + 1) ω}) := measureReal_union_le _ _
    _ ≤ (∑' n : ℕ, pProb μ (n + 1 + x)) + (∑' n : ℕ, pProb μ (n + 1 + x)) :=
          add_le_add (hreal_u Z hZ hidZ) (hreal_u W hW hidW)
    _ = 2 * ∑' n : ℕ, pProb μ (n + 1 + x) := (two_mul _).symm

/-- Theorem `M bounded as` (`Surf2arXiv.tex:455-470`): when `E Z < ∞`, `L_∞ > -∞` a.s.,
`(R_n)`, `(L_n)`, `(Λ_n)` are a.s. bounded, configuration (i) is strongly consistent, and
configurations (ii) and (iii) fail both weakly and strongly. -/
theorem thm_M_bounded_as {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hint : Integrable (fun ω => (Z 0 ω : ℝ)) P) :
    (∀ᵐ ω ∂P, BddBelow
      (Set.range fun n : ℕ => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n)) ∧
    IsStronglyConsistentConfigOne P
      (fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n) ∧
    (∀ᵐ ω ∂P, BddAbove
      (Set.range fun n : ℕ => (numLeaves (fun k => Z k ω) (fun k => W k ω) n : ℝ))) ∧
    ¬IsWeaklyConsistentConfigTwo P
      (fun n ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n) ∧
    ¬IsStronglyConsistentConfigTwo P
      (fun n ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n) ∧
    ¬IsWeaklyConsistentConfigThree P
      (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) ∧
    ¬IsStronglyConsistentConfigThree P
      (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) := by
  let L : ℕ → Ω → ℤ := fun n ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n
  let R : ℕ → Ω → ℤ := fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n
  let Λ : ℕ → Ω → ℕ := fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n
  have hL_meas : ∀ n, Measurable (L n) := fun n => measurable_leftmostLeaf hZ hW n
  have hΛ_meas : ∀ n, Measurable (Λ n) := fun n => measurable_numLeaves hZ hW n
  let μ : Measure ℕ := P.map (Z 0)
  have hsum_all : Summable (fun k : ℕ => pProb μ (k + 1)) := by
    rw [integrable_natCast_iff_summable_tail (hZ 0)] at hint
    convert hint using 1; ext k; exact pProb_map_eq_measureReal_Ici (hZ 0) (k + 1)
  let S := ∑' k : ℕ, pProb μ (k + 1)
  have htail_lim : Tendsto (fun x : ℕ => 2 * ∑' n : ℕ, pProb μ (n + 1 + x)) atTop (𝓝 0) := by
    have heq : ∀ x : ℕ, ∑' n : ℕ, pProb μ (n + 1 + x) =
        S - ∑ k ∈ Finset.range x, pProb μ (k + 1) := fun x => by
      have hadd := hsum_all.sum_add_tsum_nat_add x
      simp_rw [show ∀ i : ℕ, i + x + 1 = i + 1 + x from fun _ => by omega] at hadd
      dsimp [S]; linarith
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := S)).sub hsum_all.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hsub
  let E : ℕ → Set Ω := fun x => {ω | ∃ n : ℕ, L n ω ≤ -(x : ℤ)}
  have hE_meas : ∀ x, MeasurableSet (E x) := fun x => by
    rw [show E x = ⋃ n : ℕ, L n ⁻¹' Set.Iic (-(x : ℤ)) by ext; simp [E]]
    exact MeasurableSet.iUnion fun n => (hL_meas n) measurableSet_Iic
  have hE_anti : Antitone (fun x : ℕ => E (x + 1)) := fun _ _ hx _ ⟨n, hn⟩ => ⟨n, by omega⟩
  have hP_inter : P (⋂ x : ℕ, E (x + 1)) = 0 := by
    have hlim_real : Tendsto (fun x : ℕ => P.real (E (x + 1))) atTop
        (𝓝 (P.real (⋂ x : ℕ, E (x + 1)))) := by
      simpa only [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
          (tendsto_measure_iInter_atTop (fun x => (hE_meas (x + 1)).nullMeasurableSet)
            hE_anti ⟨0, measure_ne_top _ _⟩)
    have hzero : Tendsto (fun x : ℕ => P.real (E (x + 1))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => measureReal_nonneg)
        (fun x => prob_exists_leftmostLeaf_le_le hZ hW hidZ hidW hint (by omega : 1 ≤ x + 1))
        (htail_lim.comp (tendsto_add_atTop_nat 1))
    have hreal_0 := tendsto_nhds_unique hlim_real hzero
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_0
    exact hreal_0.resolve_right (measure_ne_top _ _)
  have hL_bdd : ∀ᵐ ω ∂P, BddBelow (Set.range fun n : ℕ => L n ω) := by
    have hae : ∀ᵐ ω ∂P, ω ∉ ⋂ x : ℕ, E (x + 1) :=
      ae_iff.2 (by convert hP_inter using 2; ext ω; simp)
    filter_upwards [hae] with ω hω
    simp only [Set.mem_iInter, not_forall, E] at hω
    obtain ⟨x, hx⟩ := hω
    refine ⟨-((x + 1 : ℕ) : ℤ), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_contra hlt; exact hx ⟨n, by dsimp [L] at *; omega⟩
  have hR_strong : IsStronglyConsistentConfigOne P R := by
    rw [isStronglyConsistentConfigOne_def]
    filter_upwards [hL_bdd] with ω ⟨b, hb⟩
    refine ⟨(b.natAbs : ℝ), fun n _ => ?_⟩
    have hbn : b ≤ L n ω := hb ⟨n, rfl⟩
    have hLR := leftmostLeaf_le_rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n
    have hR0 := rightmostLeaf_le_zero (fun k => Z k ω) (fun k => W k ω) n
    dsimp [L, R] at hbn ⊢; rw [abs_le]
    exact ⟨by simpa using Int.cast_le (R := ℝ).2 (by omega : -(b.natAbs : ℤ) ≤
        rightmostLeaf (Z · ω) (W · ω) n),
      by simpa using Int.cast_le (R := ℝ).2 (by omega :
        rightmostLeaf (Z · ω) (W · ω) n ≤ (b.natAbs : ℤ))⟩
  have hΛ_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun n : ℕ => (Λ n ω : ℝ)) := by
    filter_upwards [hL_bdd] with ω ⟨b, hb⟩
    refine ⟨(b.natAbs + 1 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hbn : b ≤ L n ω := hb ⟨n, rfl⟩
    have hL0 := leftmostLeaf_le_zero (fun k => Z k ω) (fun k => W k ω) n
    have hcard := numLeaves_le_natAbs_leftmostLeaf_add_one (fun k => Z k ω) (fun k => W k ω) n
    dsimp [L, Λ] at hbn ⊢
    exact_mod_cast hcard.trans (by omega : (leftmostLeaf (Z · ω) (W · ω) n).natAbs + 1 ≤
      b.natAbs + 1)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((tendsto_order.1 htail_lim).2 (1 / 2) (by norm_num))
  let x : ℕ := max 1 x₀
  have hEx_lt : P.real (E x) < 1 / 2 :=
    (prob_exists_leftmostLeaf_le_le hZ hW hidZ hidW hint (le_max_left 1 x₀)).trans_lt
      (hx₀ x (le_max_right 1 x₀))
  have hEx_compl : ∀ ω ∈ (E x)ᶜ, ∀ n : ℕ, -(x : ℤ) < L n ω := fun ω hω n => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E, not_exists, not_le] at hω; exact hω n
  have hcontra : ∀ {S : Set Ω}, (E x)ᶜ ⊆ S → ¬P.real S < 1 / 2 := fun hsub hlt => by
    have h1 := measureReal_mono (μ := P) hsub
    rw [measureReal_compl (hE_meas x), measureReal_def, measure_univ, ENNReal.toReal_one] at h1
    linarith
  have hweak2 : ¬IsWeaklyConsistentConfigTwo P L := fun hweak => by
    rw [isWeaklyConsistentConfigTwo_def] at hweak
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hweak (-(x : ℤ) + 1)) (1 / 2) (by norm_num)
    have hdist := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hcontra (fun ω hω => by
      change -(x : ℤ) + 1 ≤ L n ω; have := hEx_compl ω hω n; omega) hdist
  have hweak3 : ¬IsWeaklyConsistentConfigThree P Λ := fun hweak => by
    rw [isWeaklyConsistentConfigThree_def] at hweak
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hweak (x + 1)) (1 / 2) (by norm_num)
    have hdist := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hcontra (fun ω hω => by
      have hLn : -(x : ℤ) < leftmostLeaf (Z · ω) (W · ω) n := hEx_compl ω hω n
      have hL0 := leftmostLeaf_le_zero (Z · ω) (W · ω) n
      have hcard := numLeaves_le_natAbs_leftmostLeaf_add_one (Z · ω) (W · ω) n
      dsimp [Λ]; omega) hdist
  exact ⟨hL_bdd, hR_strong, hΛ_bdd, hweak2, fun hs => hweak2 (isStronglyConsistentConfigTwo.weak
    hL_meas hs), hweak3, fun hs => hweak3 (isStronglyConsistentConfigThree.weak hΛ_meas hs)⟩

/-! ### Heavy tails: `a.s. thm Emin=infty` (`Surf2arXiv.tex:477-497`) -/

/-- Theorem `a.s. thm Emin=infty` (`Surf2arXiv.tex:477-497`): if `E min(Z, W) = ∞`, then
`liminf Λ_n ≤ 2` almost surely, so configuration (iii) is not strongly consistent. -/
theorem as_thm_Emin_eq_infty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hinf : ¬Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    (∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, numLeaves (fun k => Z k ω) (fun k => W k ω) n ≤ 2) ∧
      ¬IsStronglyConsistentConfigThree P
        (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) := by
  let M : ℕ → Ω → ℕ := fun k ω => min (Z k ω) (W k ω)
  have hM_meas : ∀ k, Measurable (M k) := fun k => (hZ k).min (hW k)
  let E : ℕ → Set Ω := fun n => {ω | n + 1 ≤ M (n + 1) ω}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => (hM_meas (n + 1)) measurableSet_Ici
  have hE_ind := iIndepSet_ge_succ_of_iIndepFun hM_meas (iIndepFun_min_of_bool hZ hW hindep)
    (fun n => n + 1)
  have hM_id := identDistrib_min_of_bool hZ hW hindep hidZ hidW
  have hnsum : ¬Summable (fun n : ℕ => P.real (E n)) := by
    have heq : (fun n : ℕ => P.real {ω | n + 1 ≤ M 0 ω}) = fun n : ℕ => P.real (E n) := by
      ext n
      exact measureReal_Ici_eq_of_identDistrib (hM_meas 0) (hM_meas (n + 1))
        (hM_id (n + 1)).symm (n + 1)
    rw [integrable_natCast_iff_summable_tail (hM_meas 0), heq] at hinf
    exact hinf
  have hae_freq : ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      numLeaves (fun k => Z k ω) (fun k => W k ω) n ≤ 2 := by
    filter_upwards [ae_frequently_of_iIndepSet_not_summable hE_meas hE_ind hnsum] with ω hω
    rw [Filter.frequently_atTop] at hω ⊢
    intro N; obtain ⟨n, hnN, hnM⟩ := hω N
    exact ⟨n + 1, by omega, numLeaves_le_two_of_min_ge (by omega : 1 ≤ n + 1) hnM⟩
  refine ⟨hae_freq, fun hstrong => ?_⟩
  rw [isStronglyConsistentConfigThree_def] at hstrong
  obtain ⟨ω, hfreq, hlim⟩ := (hae_freq.and hstrong).exists
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hlim 3
  obtain ⟨n, hnN, hn2⟩ := Filter.frequently_atTop.1 hfreq N
  have := hN n hnN; omega

/-- Strong consistency in configuration (iii) (`Λ_n → ∞` a.s.) implies `V_n → 0` a.s. when
`(Z, W)` are i.i.d. and `(U_i)_{i ≤ 0}` are i.i.d. `Uniform(0, 1)` independent of `(Z, W)`
(`Surf2arXiv.tex:338`). -/
theorem ae_tendsto_prefVal_of_isStronglyConsistentConfigThree {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    {U : ℤ → Ω → ℝ} (hU : ∀ i ≤ 0, Measurable (U i))
    (hU_law : ∀ i ≤ 0, P.map (U i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hU_indep : iIndepFun (fun i : {i : ℤ // i ≤ 0} => U i.1) P)
    (hZWU_indep : IndepFun (fun ω => (fun k => Z k ω, fun k => W k ω))
      (fun ω (i : {i : ℤ // i ≤ 0}) => U i.1 ω) P)
    (hstrong : IsStronglyConsistentConfigThree P
      (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n)
      atTop (𝓝 0) := by
  let Λ : ℕ → Ω → ℕ := fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n
  let V : ℕ → Ω → ℝ := fun n ω => prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω) n
  have hint_min : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P := by
    by_contra hinf
    exact (as_thm_Emin_eq_infty hZ hW hindep hidZ hidW hinf).2 hstrong
  let M' : ℕ → Ω → ℕ := fun k ω => max 1 (min (Z k ω) (W k ω))
  have hM'_meas : ∀ k, Measurable (M' k) := fun k => measurable_const.max ((hZ k).min (hW k))
  obtain ⟨K, _, hbar⟩ := exists_windowBarrierTime_of_integrable hM'_meas
    ((iIndepFun_min_of_bool hZ hW hindep).comp (fun _ => max 1) (fun _ => measurable_from_top))
    (fun k => (identDistrib_min_of_bool hZ hW hindep hidZ hidW k).comp measurable_from_top)
    (map_max_one_singleton_zero ((hZ 0).min (hW 0)))
    ((integrable_max_one_iff ((hZ 0).min (hW 0))).2 hint_min)
  have hΛ_tm_meas : ∀ (T : Ω → ℕ) (m r : ℕ), Measurable T →
      Measurable fun ω => Λ (m + T ω + r) ω := fun T m r hT s hs => by
    have hpre : (fun ω => Λ (m + T ω + r) ω) ⁻¹' s =
        ⋃ t : ℕ, {ω | T ω = t} ∩ ((fun ω => Λ (m + t + r) ω) ⁻¹' s) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨T ω, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun t =>
      (hT (measurableSet_singleton t)).inter (measurable_numLeaves hZ hW (m + t + r) hs)
  have hfreq_zero : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      P {ω | ∃ᶠ n in atTop, ε < V n ω} = 0 := fun ε hε => by
    have hle_m : ∀ m : ℕ, P {ω | ∃ᶠ n in atTop, ε < V n ω} ≤
        ∑ r ∈ Finset.range K, ENNReal.ofReal
          (∫ ω, (1 - ε) ^ Λ (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P) := by
      intro m
      let t_m : Ω → ℕ := fun ω => windowBarrierTime K (fun k => M' (m + k) ω)
      let g_m : (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun p =>
        windowBarrierTime K (fun k => max 1 (min (p.1 (m + k)) (p.2 (m + k))))
      have hg_m : Measurable g_m := (measurable_windowBarrierTime K).comp
        (measurable_pi_iff.2 fun k => measurable_const.max
          (((measurable_pi_apply (m + k)).comp measurable_fst).min
            ((measurable_pi_apply (m + k)).comp measurable_snd)))
      have ht_m : Measurable t_m :=
        hg_m.comp ((measurable_pi_iff.2 hZ).prodMk (measurable_pi_iff.2 hW))
      have hsub_ae : {ω | ∃ᶠ n in atTop, ε < V n ω} ≤ᵐ[P]
          ⋃ r ∈ Finset.range K, ⋃ t : ℕ, {ω | t_m ω = t} ∩ {ω | ε < V (m + t + r) ω} := by
        filter_upwards [hbar m] with ω hω hfreq
        obtain ⟨n, hn_ge, hn_V⟩ := Filter.frequently_atTop.1 hfreq (m + t_m ω + K)
        obtain ⟨j, hj_mem, hj_chain⟩ := hω n hn_ge
        rw [Finset.mem_Ico] at hj_mem
        have hj_reach : (j : ℤ) ∈ reachSet (fun k => Z k ω) (fun k => W k ω) n :=
          mem_reachSet_of_mem_zChain_max_one_min hj_chain
        have hV_le : V n ω ≤ V j ω := by
          simp only [V, prefVal_eq_inf']
          exact Finset.inf'_mono (fun i => U i ω) (leafSet_subset_of_mem hj_reach) _
        let t := t_m ω
        change m + t ≤ j ∧ j < m + t + K at hj_mem
        refine Set.mem_iUnion.2 ⟨j - (m + t), Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega),
          Set.mem_iUnion.2 ⟨t, rfl, ?_⟩⟩⟩
        have hj_eq : ((m + t + (j - (m + t)) : ℕ) : ℤ) = (j : ℤ) := by omega
        change ε < prefVal (Z · ω) (W · ω) (U · ω) ((m + t + (j - (m + t)) : ℕ) : ℤ)
        rw [hj_eq]; exact hn_V.trans_le hV_le
      refine (measure_mono_ae hsub_ae).trans ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun r _ => ?_))
      have hdisj_t : Pairwise fun t₁ t₂ : ℕ => Disjoint
          ({ω | t_m ω = t₁} ∩ {ω | ε < V (m + t₁ + r) ω})
          ({ω | t_m ω = t₂} ∩ {ω | ε < V (m + t₂ + r) ω}) := fun _ _ hne =>
        Set.disjoint_left.2 fun _ h1 h2 => hne (h1.1.symm.trans h2.1)
      have hm_t : ∀ t : ℕ, MeasurableSet ({ω | t_m ω = t} ∩ {ω | ε < V (m + t + r) ω}) :=
        fun t => (ht_m (measurableSet_singleton t)).inter
          ((measurable_prefVal hZ hW hU (m + t + r)) measurableSet_Ioi)
      rw [measure_iUnion hdisj_t hm_t]
      have hterm_t : ∀ t : ℕ, P ({ω | t_m ω = t} ∩ {ω | ε < V (m + t + r) ω}) =
          ∫⁻ ω in {ω | t_m ω = t},
            ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω) ∂P := fun t => by
        change P ({ω | g_m (fun k => Z k ω, fun k => W k ω) = t} ∩
          {ω | ε < prefVal (fun k => Z k ω) (fun k => W k ω) (fun i => U i ω)
            ((m + t + r : ℕ) : ℤ)}) = _
        rw [measure_prob_prefVal_gt_aux hZ hW hU hU_law hU_indep hZWU_indep hg_m
          (fun _ => rfl) t (fun s => ((m + s + r : ℕ) : ℤ)) hε]
        exact setLIntegral_congr_fun (ht_m (measurableSet_singleton t)) fun ω hω => by
          rw [Set.mem_ofPred_eq] at hω; change t_m ω = t at hω; rw [hω]
      simp_rw [hterm_t]
      have hind_eq : (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) =
          fun ω => ∑' t : ℕ, ({ω | t_m ω = t}).indicator
            (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) ω := by
        ext ω
        rw [tsum_eq_single (t_m ω)]
        · rw [Set.indicator_of_mem rfl]
        · intro t ht; exact Set.indicator_of_notMem (fun h => ht (Set.mem_ofPred_eq.mp h).symm) _
      refine le_of_eq ?_
      have hpow_m : Measurable fun ω => (1 - ε) ^ Λ (m + t_m ω + r) ω :=
        (measurable_of_countable _).comp (hΛ_tm_meas t_m m r ht_m)
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_one_sub_pow hε (hΛ_tm_meas t_m m r ht_m))
        (ae_of_all _ fun _ => pow_nonneg (sub_nonneg.2 hε.2.le) _)]
      conv_rhs => rw [hind_eq]
      have hltsum : ∫⁻ ω, ∑' t : ℕ, ({ω | t_m ω = t}).indicator
          (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) ω ∂P =
          ∑' t : ℕ, ∫⁻ ω, ({ω | t_m ω = t}).indicator
            (fun ω => ENNReal.ofReal ((1 - ε) ^ Λ (m + t_m ω + r) ω)) ω ∂P :=
        lintegral_tsum fun t =>
          (hpow_m.ennreal_ofReal.indicator (ht_m (measurableSet_singleton t))).aemeasurable
      rw [hltsum]
      exact tsum_congr fun t => (lintegral_indicator (ht_m (measurableSet_singleton t)) _).symm
    have hlim_r : ∀ r : ℕ, Tendsto (fun m : ℕ => ∫ ω, (1 - ε) ^ Λ
        (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P) atTop (𝓝 0) := fun r => by
      rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun m => ?_)
        (integrable_const 1) (fun _ => ae_of_all _ fun _ => ?_) ?_
      · exact ((measurable_of_countable _).comp (hΛ_tm_meas _ m r
          ((measurable_windowBarrierTime K).comp
            (measurable_pi_iff.2 fun k => hM'_meas (m + k))))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 hε.2.le) _)]
        exact pow_le_one₀ (sub_nonneg.2 hε.2.le) (by linarith [hε.1])
      · rw [isStronglyConsistentConfigThree_def] at hstrong
        filter_upwards [hstrong] with ω hω
        have hidx : Tendsto (fun m : ℕ => m + windowBarrierTime K (fun k => M' (m + k) ω) + r)
            atTop atTop :=
          tendsto_atTop_mono (fun m => (Nat.le_add_right m _).trans (Nat.le_add_right _ r))
            tendsto_id
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hε.2.le)
          (by linarith [hε.1])).comp (hω.comp hidx)
    have hsum_lim : Tendsto (fun m : ℕ => ∑ r ∈ Finset.range K, ENNReal.ofReal
        (∫ ω, (1 - ε) ^ Λ (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P))
        atTop (𝓝 0) := by
      have hlim_term : ∀ r : ℕ, Tendsto (fun m : ℕ => ENNReal.ofReal (∫ ω, (1 - ε) ^ Λ
          (m + windowBarrierTime K (fun k => M' (m + k) ω) + r) ω ∂P)) atTop (𝓝 0) :=
        fun r => by simpa using ENNReal.tendsto_ofReal (hlim_r r)
      induction Finset.range K using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; simpa only [zero_add] using (hlim_term a).add ih
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim hle_m) bot_le
  have hae_nonneg : ∀ᵐ ω ∂P, ∀ i ≤ 0, 0 ≤ U i ω := by
    rw [ae_all_iff]; intro i; by_cases hi : i ≤ 0
    · have hzero : P {ω | ¬0 ≤ U i ω} = 0 := by
        change P (U i ⁻¹' (Set.Ici (0 : ℝ))ᶜ) = 0
        rw [← Measure.map_apply (hU i hi) measurableSet_Ici.compl, hU_law i hi,
          Measure.restrict_apply measurableSet_Ici.compl,
          show (Set.Ici (0 : ℝ))ᶜ ∩ Set.Icc 0 1 = ∅ by
            ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ici, Set.mem_Icc,
              Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, _⟩; exact h1 h2,
          measure_empty]
      filter_upwards [ae_iff.2 hzero] with ω hω _; exact hω
    · exact ae_of_all _ fun _ h => absurd h hi
  have hae_le : ∀ᵐ ω ∂P, ∀ k : ℕ, ¬∃ᶠ n in atTop, 1 / ((k : ℝ) + 2) < V n ω := by
    rw [ae_all_iff]; intro k
    have hε : (1 / ((k : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    exact ae_iff.2 (by convert hfreq_zero _ hε using 2; ext ω; simp [Filter.frequently_atTop])
  filter_upwards [hae_nonneg, hae_le] with ω hU_nn hno_freq
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 (hno_freq k))
  refine ⟨N, fun n hn => ?_⟩
  have hV_nn : 0 ≤ V n ω := by
    dsimp [V]; rw [prefVal_eq_u_colour]
    exact hU_nn _ (mem_leafSet_iff.1 (colour_mem_leafSet _ _ _ n)).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hV_nn]
  exact lt_of_le_of_lt (not_lt.1 (hN n hn)) (lt_of_le_of_lt (by gcongr; linarith) hk)

/-! ### Leftmost divergence: `M diverges a.s.` (`Surf2arXiv.tex:505-510, 682-690`) -/

/-- Theorem `M diverges a.s.` (`Surf2arXiv.tex:505-510, 682-690`): if `q_i > 0` for all `i ≥ 1`
and `E Z = ∞`, then `L_n → -∞` almost surely (strong consistency in configuration (ii)). -/
theorem M_diverges_as {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℕ} (W : ℕ → Ω → ℕ)
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) :
    IsStronglyConsistentConfigTwo P
      (fun n ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n) := by
  let Z' : ℕ → Ω → ℕ := fun k ω => max 1 (Z k ω)
  have hZ' : ∀ k, Measurable (Z' k) := fun k => measurable_const.max (hZ k)
  have hq_pos' : ∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z' 0)) i := fun i hi => by
    rw [qProb_def, measureReal_def, Measure.map_apply (hZ' 0) (measurableSet_singleton i)]
    have hsub : Z 0 ⁻¹' {i} ⊆ Z' 0 ⁻¹' {i} := fun ω hω => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Z'] at hω ⊢; omega
    have hqi := hq_pos i hi
    rw [qProb_def, measureReal_def, Measure.map_apply (hZ 0) (measurableSet_singleton i)] at hqi
    exact lt_of_lt_of_le hqi (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  have hth2 := th2_surf hZ' (hindep.comp (fun _ => max 1) (fun _ => measurable_from_top))
    (fun k => (hidZ k).comp measurable_from_top) (map_max_one_singleton_zero (hZ 0))
    (fun hint => hinf ((integrable_max_one_iff (hZ 0)).1 hint)) hq_pos'
  rw [measure_iUnion_null_iff] at hth2
  have hae : ∀ᵐ ω ∂P, ∀ i : ℤ, i ≤ 0 →
      ({n : ℕ | 1 ≤ n ∧ i ∈ zChain (fun k => Z k ω) n}).Finite := by
    have hae' : ∀ᵐ ω ∂P, ∀ i : {i : ℤ // i ≤ 0},
        ({n : ℕ | 1 ≤ n ∧ (i.1 : ℤ) ∈ zChain (fun k => Z' k ω) n}).Finite :=
      ae_all_iff.2 fun i => ae_iff.2 (by simpa using hth2 i)
    filter_upwards [hae'] with ω hω i hi0
    simpa only [Z', zChain_max_one_eq] using hω ⟨i, hi0⟩
  rw [isStronglyConsistentConfigTwo_def]
  filter_upwards [hae] with ω hω
  rw [tendsto_atTop_atBot]; intro M; let M₀ : ℤ := min M 0
  have hev_not : ∀ i ∈ Finset.Icc M₀ 0, ∀ᶠ n : ℕ in atTop,
      i ∉ zChain (fun k => Z k ω) n := fun i hi => by
    by_cases hne : ({n : ℕ | 1 ≤ n ∧ i ∈ zChain (fun k => Z k ω) n}).Nonempty
    · obtain ⟨N, hN⟩ := (hω i (Finset.mem_Icc.1 hi).2).bddAbove
      filter_upwards [eventually_ge_atTop (N + 1)] with n hn hmem
      have := hN ⟨by omega, hmem⟩; omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      filter_upwards [eventually_ge_atTop 1] with n hn hmem
      exact Set.notMem_empty n (hne ▸ ⟨hn, hmem⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((Finset.eventually_all (Finset.Icc M₀ 0)).2 hev_not).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨i₀, hi₀⟩ := leafSet_nonempty (fun k => Z k ω) (fun k => Z k ω) n
  rw [mem_leafSet_iff, reachSet_self_eq_zChain] at hi₀
  have hi₀_lt : i₀ ≤ M₀ := by
    by_contra hgt; exact (hN n hn).1 i₀ (Finset.mem_Icc.2 ⟨by omega, hi₀.2⟩) hi₀.1
  exact (leftmostLeaf_le_of_mem_zChain hi₀.1 hi₀.2).trans (hi₀_lt.trans (min_le_left M 0))

/-- Weak consistency in configuration (ii) follows from `M_diverges_as` when `W` is measurable. -/
theorem M_diverges_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun Z P) (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) :
    IsWeaklyConsistentConfigTwo P
      (fun n ω => leftmostLeaf (fun k => Z k ω) (fun k => W k ω) n) :=
  isStronglyConsistentConfigTwo.weak (fun n : ℕ => measurable_leftmostLeaf hZ hW n)
    (M_diverges_as W hZ hindep hidZ hinf hq_pos)

/-! ### Rightmost leaf dichotomy: `a.s thm Emin<infty` (`Surf2arXiv.tex:516-523, 692-699`) -/

/-- Part (i) of Theorem `a.s thm Emin<infty` (`Surf2arXiv.tex:519, 692-694`):
if `E min(Z, W) < ∞`, then `(R_n)_{n ≥ 1}` is almost surely bounded (without requiring `q_1 > 0`),
giving strong consistency in configuration (i). -/
theorem as_thm_Emin_lt_infty_part1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    IsStronglyConsistentConfigOne P
      (fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n) := by
  let M' : ℕ → Ω → ℕ := fun k ω => max 1 (min (Z k ω) (W k ω))
  have hM'_meas : ∀ k, Measurable (M' k) := fun k => measurable_const.max ((hZ k).min (hW k))
  obtain ⟨K, M, _, _, hM1, hbar⟩ := exists_window_barrier_of_integrable hM'_meas
    ((iIndepFun_min_of_bool hZ hW hindep).comp (fun _ => max 1) (fun _ => measurable_from_top))
    (fun k => (identDistrib_min_of_bool hZ hW hindep hidZ hidW k).comp measurable_from_top)
    (map_max_one_singleton_zero ((hZ 0).min (hW 0)))
    ((integrable_max_one_iff ((hZ 0).min (hW 0))).2 hint)
  rw [isStronglyConsistentConfigOne_def]
  filter_upwards [hbar] with ω hω
  let I : Finset ℕ := Finset.Ico 1 (M ω + K)
  have hI_ne : I.Nonempty := ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by have := hM1 ω; omega⟩⟩
  let f : ℕ → ℝ := fun k => |(rightmostLeaf (fun j => Z j ω) (fun j => W j ω) k : ℝ)|
  refine ⟨I.sup' hI_ne f, fun n hn1 => ?_⟩
  by_cases hlt : n < M ω + K
  · exact Finset.le_sup' f (Finset.mem_Ico.2 ⟨hn1, hlt⟩)
  · obtain ⟨j, hj_mem, hj_chain⟩ := hω n (by omega)
    rw [Finset.mem_Ico] at hj_mem
    have hj_reach : (j : ℤ) ∈ reachSet (fun k => Z k ω) (fun k => W k ω) n :=
      mem_reachSet_of_mem_zChain_max_one_min hj_chain
    have hR_le := rightmostLeaf_mono_of_mem hj_reach
    have hRn0 := rightmostLeaf_le_zero (fun k => Z k ω) (fun k => W k ω) n
    have hRj0 := rightmostLeaf_le_zero (fun k => Z k ω) (fun k => W k ω) j
    have habs_le : f n ≤ f j := by
      dsimp [f]
      rw [abs_of_nonpos (by exact_mod_cast hRn0), abs_of_nonpos (by exact_mod_cast hRj0)]
      exact_mod_cast (by
        omega : -rightmostLeaf (Z · ω) (W · ω) n ≤ -rightmostLeaf (Z · ω) (W · ω) j)
    exact habs_le.trans (Finset.le_sup' f (Finset.mem_Ico.2 ⟨(hM1 ω).trans hj_mem.1, hj_mem.2⟩))

/-- Part (ii) of Theorem `a.s thm Emin<infty` (`Surf2arXiv.tex:520, 695-698`):
if `E min(Z, W) = ∞`, then `sup_{n ≥ 1} |R_n| = ∞` almost surely, so configuration (i) is not
strongly consistent. -/
theorem as_thm_Emin_lt_infty_part2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hinf : ¬Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    (∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
        C < |(rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n : ℝ)|) ∧
      ¬IsStronglyConsistentConfigOne P
        (fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n) := by
  let M : ℕ → Ω → ℕ := fun k ω => min (Z k ω) (W k ω)
  have hM_meas : ∀ k, Measurable (M k) := fun k => (hZ k).min (hW k)
  let E : ℕ → Set Ω := fun n => {ω | 2 * (n + 1) ≤ M (n + 1) ω}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => (hM_meas (n + 1)) measurableSet_Ici
  have hE_ind := iIndepSet_ge_succ_of_iIndepFun hM_meas (iIndepFun_min_of_bool hZ hW hindep)
    (fun n => 2 * (n + 1))
  have hM_id := identDistrib_min_of_bool hZ hW hindep hidZ hidW
  have hnsum : ¬Summable (fun n : ℕ => P.real (E n)) := by
    intro hsum
    let q : ℕ → ℝ := fun k => P.real {ω | k ≤ M 0 ω}
    have hq_anti : Antitone q := fun a b hab => measureReal_mono (fun ω hω => hab.trans hω)
    have hq_even : ∀ n : ℕ, q (2 * (n + 1)) = P.real (E n) := fun n =>
      measureReal_Ici_eq_of_identDistrib (hM_meas 0) (hM_meas (n + 1))
        (hM_id (n + 1)).symm (2 * (n + 1))
    have hsum_q2 : Summable (fun k : ℕ => q (k + 2)) := by
      refine summable_of_sum_range_le (c := 2 * ∑' n, P.real (E n))
        (fun _ => measureReal_nonneg) fun N => ?_
      have hpair : ∑ k ∈ Finset.range (2 * N), q (k + 2) =
          ∑ m ∈ Finset.range N, (q (2 * m + 2) + q (2 * m + 3)) := by
        induction N with
        | zero => simp
        | succ m ihm =>
          rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ← ihm]; ring_nf
      have hle_even : ∑ k ∈ Finset.range N, q (k + 2) ≤ ∑ k ∈ Finset.range (2 * N), q (k + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => measureReal_nonneg
      have hbound : ∑ m ∈ Finset.range N, (q (2 * m + 2) + q (2 * m + 3)) ≤
          2 * ∑ m ∈ Finset.range N, P.real (E m) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
        have h1 : q (2 * m + 2) = P.real (E m) := by
          rw [show 2 * m + 2 = 2 * (m + 1) by ring, hq_even m]
        have h2 : q (2 * m + 3) ≤ P.real (E m) :=
          (hq_anti (by omega : 2 * (m + 1) ≤ 2 * m + 3)).trans_eq (hq_even m)
        linarith
      have htsum := hsum.sum_le_tsum (Finset.range N) (fun _ _ => measureReal_nonneg)
      linarith
    exact hinf ((integrable_natCast_iff_summable_tail (hM_meas 0)).2
      ((summable_nat_add_iff 1).1 (by simpa only [Nat.add_assoc] using hsum_q2)))
  have hae_unbdd : ∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
      C < |(rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n : ℝ)| := by
    filter_upwards [ae_frequently_of_iIndepSet_not_summable hE_meas hE_ind hnsum] with ω hω C
    obtain ⟨N, hN⟩ := exists_nat_gt C
    obtain ⟨m, hmN, hm_min⟩ := Filter.frequently_atTop.1 hω N
    change 2 * (m + 1) ≤ min (Z (m + 1) ω) (W (m + 1) ω) at hm_min
    have hR_le := rightmostLeaf_le_of_min_ge (z := fun k => Z k ω) (w := fun k => W k ω)
      (by omega : 1 ≤ m + 1) hm_min
    refine ⟨m + 1, by omega, ?_⟩
    have h1 : ((m + 1 : ℕ) : ℝ) ≤
        -(rightmostLeaf (fun k => Z k ω) (fun k => W k ω) ((m + 1 : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ((m + 1 : ℕ) : ℤ) ≤
        -rightmostLeaf (fun k => Z k ω) (fun k => W k ω) ((m + 1 : ℕ) : ℤ))
    exact lt_of_lt_of_le hN
      ((Nat.cast_le.2 (by omega : N ≤ m + 1)).trans (h1.trans (neg_le_abs _)))
  refine ⟨hae_unbdd, fun hstrong => ?_⟩
  rw [isStronglyConsistentConfigOne_def] at hstrong
  obtain ⟨ω, hunbdd, C, hC⟩ := (hae_unbdd.and hstrong).exists
  obtain ⟨n, hn1, hnC⟩ := hunbdd C
  linarith [hC n hn1]

/-- Theorem `a.s thm Emin<infty` (`Surf2arXiv.tex:516-523, 692-699`):
`(R_n)_{n ≥ 1}` is almost surely bounded if and only if `E min(Z, W) < ∞`. -/
theorem as_thm_Emin_lt_infty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P) :
    (Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P →
      IsStronglyConsistentConfigOne P
        (fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n) ∧
      IsWeaklyConsistentConfigOne P
        (fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n)) ∧
    (¬Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P →
      (∀ᵐ ω ∂P, ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
        C < |(rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n : ℝ)|) ∧
      ¬IsStronglyConsistentConfigOne P
        (fun n ω => rightmostLeaf (fun k => Z k ω) (fun k => W k ω) n)) :=
  ⟨fun hint =>
    let hs := as_thm_Emin_lt_infty_part1 hZ hW hindep hidZ hidW hint
    ⟨hs, isStronglyConsistentConfigOne.weak (fun n : ℕ => measurable_rightmostLeaf hZ hW n) hs⟩,
   as_thm_Emin_lt_infty_part2 hZ hW hindep hidZ hidW⟩

end Papers.arxiv_2405_10455

end

end
