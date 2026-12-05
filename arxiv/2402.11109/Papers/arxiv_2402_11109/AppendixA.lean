module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11109.Agreeable
public import Papers.arxiv_2402_11109.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Counterexamples for Natural Online Heuristics (`sec: app-algs`)

This module formalizes the Appendix A (`sec: app-algs`) counterexamples of
*Online Flexible Busy Time Scheduling on Heterogeneous Machines* (`arXiv:2402.11109`), showing
that natural online heuristics fail to achieve constant competitive ratios on general
(non-agreeable) job instances:

## Main definitions

- `appASpec`: the `(B_ℓ = 10^ℓ, c_ℓ = 2^ℓ)` machine family with `2 * h + 1` types from Appendix A.

## Main results

- `greedy_not_const_competitive_general`: Algorithm 1 (`greedyOnlineAlg`) incurs cost
  `10^h * 2^h` while `optCost ≤ 10^h + 4^h`, yielding competitive ratio `Ω(2^{K/2})` on
  non-agreeable instances (hence `greedyOnlineAlg` is not `C`-competitive for any constant `C`).
- `appendixA_lazy_ratio`: the Lazy heuristic incurs cost `10^h` while `optCost ≤ 2^h`, yielding
  competitive ratio `5^h = 5^{K/2}`.
-/

public section

namespace Papers.arxiv_2402_11109

/-- Appendix A machine family with `K = 2 * h + 1` types `0, 1, ..., 2h`:
capacity `B_ℓ = 10^ℓ` and cost `c_ℓ = 2^ℓ` (`main.tex:1048-1050`). -/
def appASpec (h : ℕ) : MachineSpec where
  numTypes := 2 * h + 1
  numTypes_pos := by omega
  capacity k := 10 ^ k.val
  cost k := (2 : ℝ) ^ k.val
  capacity_pos k := Nat.one_le_pow k.val 10 (by omega)
  capacity_strictMono a b hab := Nat.pow_lt_pow_right (by omega) hab
  cost_ge_one k := one_le_pow₀ (by norm_num)
  cost_strictMono a b hab := pow_lt_pow_right₀ (by norm_num) hab

/-- Non-agreeable job instance for Appendix A ("Greedy"):
`10^h` groups arriving at times `0, 1, ..., 10^h - 1`, each containing `10^h` jobs:
1 immediate job (`d = t`) and `10^h - 1` late jobs (`d = 10^h`). -/
private def appAGreedyJob (h : ℕ) (j : ℕ) : Job :=
  let G := 10 ^ h
  let t := j / G
  let u := j % G
  if u = 0 then ⟨t, t, le_rfl⟩
  else if ht : t ≤ G then ⟨t, G, ht⟩ else ⟨t, t, le_rfl⟩

private def appAGreedyJobSet (h : ℕ) : Finset ℕ :=
  Finset.range (10 ^ h * 10 ^ h)

private theorem appASpec_optCapCost_pow (h : ℕ) :
    optCapCost (appASpec h) (10 ^ h) = (2 : ℝ) ^ h := by
  have hk_lt : h < (appASpec h).numTypes := by simp [appASpec]; omega
  let kh : Fin (appASpec h).numTypes := ⟨h, hk_lt⟩
  apply le_antisymm
  · have hstep := optCapCost_succ_le (appASpec h) (10 ^ h - 1) kh
    have hpos : 1 ≤ 10 ^ h := Nat.one_le_pow h 10 (by omega)
    have hsub : 10 ^ h - 1 + 1 = 10 ^ h := by omega
    rw [hsub] at hstep
    have hcap : (appASpec h).capacity kh = 10 ^ h := rfl
    have hcost : (appASpec h).cost kh = (2 : ℝ) ^ h := rfl
    rw [hcap, Nat.sub_self, optCapCost_zero, zero_add, hcost] at hstep
    exact hstep
  · have hratio_lb : ∀ m : ℕ, m ≤ 10 ^ h →
        ((2 : ℝ) / 10) ^ h * (m : ℝ) ≤ optCapCost (appASpec h) m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        cases m with
        | zero => simp
        | succ m' =>
          rw [optCapCost_succ_eq]
          set k := optCapType (appASpec h) (m' + 1)
          by_cases hkh : k.val ≤ h
          · have hcap_pos : 1 ≤ (appASpec h).capacity k := (appASpec h).capacity_pos k
            have hrem_lt : m' + 1 - (appASpec h).capacity k < m' + 1 := by omega
            have hih := ih _ hrem_lt (by omega)
            have hcost_k : (appASpec h).cost k = (2 : ℝ) ^ k.val := rfl
            have hcap_k : ((appASpec h).capacity k : ℝ) = (10 : ℝ) ^ k.val := by
              simp [appASpec]
            have h210_le : ((2 : ℝ) / 10) ^ h ≤ ((2 : ℝ) / 10) ^ k.val :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hkh
            have h210_eq : ((2 : ℝ) / 10) ^ k.val * (10 : ℝ) ^ k.val = (2 : ℝ) ^ k.val := by
              rw [div_pow, div_mul_cancel₀ _ (by positivity)]
            have hcap_mul : ((2 : ℝ) / 10) ^ h * ((appASpec h).capacity k : ℝ) ≤
                (appASpec h).cost k := by
              rw [hcost_k, hcap_k, ← h210_eq]
              exact mul_le_mul_of_nonneg_right h210_le (by positivity)
            have hcast_sub : ((m' + 1 : ℕ) : ℝ) ≤
                ((m' + 1 - (appASpec h).capacity k : ℕ) : ℝ) + ((appASpec h).capacity k : ℝ) := by
              exact_mod_cast
                (by omega : m' + 1 ≤ m' + 1 - (appASpec h).capacity k + (appASpec h).capacity k)
            have hpos_r : (0 : ℝ) ≤ ((2 : ℝ) / 10) ^ h := by positivity
            nlinarith
          · have hge : h ≤ k.val := by omega
            have hcost_ge : (2 : ℝ) ^ h ≤ (appASpec h).cost k :=
              pow_le_pow_right₀ (by norm_num) hge
            have hnn := optCapCost_nonneg (appASpec h) (m' + 1 - (appASpec h).capacity k)
            have hmul_le : ((2 : ℝ) / 10) ^ h * ((m' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
              have hm_r : ((m' + 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ h := by exact_mod_cast hm
              calc
                ((2 : ℝ) / 10) ^ h * ((m' + 1 : ℕ) : ℝ)
                  ≤ ((2 : ℝ) / 10) ^ h * (10 : ℝ) ^ h :=
                    mul_le_mul_of_nonneg_left hm_r (by positivity)
                _ = (2 : ℝ) ^ h := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
            linarith
    have hlb := hratio_lb (10 ^ h) le_rfl
    have hmul : ((2 : ℝ) / 10) ^ h * ((10 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by
      push_cast; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    linarith

private noncomputable def greedyWaitAppA (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ)
    (T : ℕ) : Finset (ℕ × ℕ) :=
  ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) T).1

/-- Appendix A ("Greedy"): Algorithm 1 (`greedyOnlineAlg`) incurs cost `10^h * 2^h` while
`optCost ≤ 10^h + 4^h`, giving competitive ratio `Ω(2^h)` (`Ω(2^{K/2})`) on non-agreeable
instances. Consequently, `greedyOnlineAlg` is NOT `C`-competitive for any constant `C`. -/
theorem greedy_not_const_competitive_general :
    ∀ C : ℝ, ∃ M : MachineSpec,
      ¬ (greedyOnlineAlg M).IsCompetitiveOn M.capacity M.cost (fun _ _ ↦ True) C := by
  intro C
  have hper : ∀ h : ℕ,
      let M := appASpec h
      let job := appAGreedyJob h
      let J := appAGreedyJobSet h
      scheduleCost M.cost ((greedyOnlineAlg M).run job J) = (10 : ℝ) ^ h * (2 : ℝ) ^ h ∧
      optCost M.capacity M.cost job J ≤ (10 : ℝ) ^ h + (4 : ℝ) ^ h ∧
      0 < optCost M.capacity M.cost job J := by
    intro h
    let M := appASpec h
    let job := appAGreedyJob h
    let J := appAGreedyJobSet h
    have hG_pos : 0 < 10 ^ h := by positivity
    have harr_spec : ∀ t < 10 ^ h,
        ((arrivalsAt job J t).image Prod.fst) = Finset.Ico (t * 10 ^ h) ((t + 1) * 10 ^ h) ∧
        (∃ p ∈ arrivalsAt job J t, p.2 = t) := by
      intro t ht
      refine ⟨?_, ?_⟩
      · ext j
        simp only [Finset.mem_image, mem_arrivalsAt_iff, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨j', dj'⟩, ⟨hjJ, hjr, _⟩, rfl⟩
          have hj_rel : (job j').release = j' / 10 ^ h := by
            unfold job appAGreedyJob; dsimp only; split_ifs <;> rfl
          have hdiv : j' / 10 ^ h = t := hj_rel.symm.trans hjr
          have h1 := Nat.div_mul_le_self j' (10 ^ h)
          have hmod := Nat.mod_lt j' hG_pos
          have hdiv_add := Nat.div_add_mod j' (10 ^ h)
          have hmul : (t + 1) * 10 ^ h = 10 ^ h * t + 10 ^ h := by ring
          exact ⟨by rw [← hdiv]; exact h1, by
            dsimp only
            rw [hmul, ← hdiv]
            omega⟩
        · rintro ⟨hlo, hhi⟩
          have hjJ : j ∈ J := by
            simp only [J, appAGreedyJobSet, Finset.mem_range]
            have : (t + 1) * 10 ^ h ≤ 10 ^ h * 10 ^ h := Nat.mul_le_mul_right _ ht
            omega
          have hdiv : j / 10 ^ h = t := by
            have h1 := (Nat.le_div_iff_mul_le hG_pos).mpr hlo
            have h2 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hhi
            omega
          have hj_rel : (job j).release = t := by
            unfold job appAGreedyJob; dsimp only; split_ifs <;> exact hdiv
          exact ⟨(j, (job j).deadline), ⟨hjJ, hj_rel, rfl⟩, rfl⟩
      · refine ⟨(t * 10 ^ h, t), mem_arrivalsAt_iff.mpr ⟨?_, ?_, ?_⟩, rfl⟩
        · simp only [J, appAGreedyJobSet, Finset.mem_range]
          exact Nat.mul_lt_mul_of_pos_right ht hG_pos
        · unfold job appAGreedyJob
          simp [Nat.mul_div_cancel _ hG_pos, Nat.mul_mod_left]
        · unfold job appAGreedyJob
          simp [Nat.mul_div_cancel _ hG_pos, Nat.mul_mod_left]
    have hrun_inv : ∀ T < 10 ^ h,
        greedyWaitAppA M job J T = ∅ ∧
        scheduleCost M.cost ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) T).2 =
          ((T + 1 : ℕ) : ℝ) * (2 : ℝ) ^ h := by
      intro T
      induction T with
      | zero =>
        intro h0
        obtain ⟨himg, htrig⟩ := harr_spec 0 h0
        simp only [greedyWaitAppA, OnlineAlgorithm.runUntilState_zero, greedyOnlineAlg_init,
          greedyOnlineAlg_step, Finset.empty_union, htrig, ↓reduceIte, true_and]
        rw [scheduleCost_getOptimalBatches, himg, Nat.card_Ico, zero_mul, zero_add, one_mul,
          Nat.sub_zero, appASpec_optCapCost_pow]
        simp
      | succ T ih =>
        intro hT
        obtain ⟨hW, hcost⟩ := ih (by omega)
        obtain ⟨himg, htrig⟩ := harr_spec (T + 1) hT
        have hstep_fst : greedyWaitAppA M job J (T + 1) = ∅ := by
          unfold greedyWaitAppA
          rw [OnlineAlgorithm.runUntilState_succ]
          have hs := greedyOnlineAlg_step M (greedyWaitAppA M job J T) (T + 1)
            (arrivalsAt job J (T + 1))
          change ((greedyOnlineAlg M).step (greedyWaitAppA M job J T) (T + 1)
            (arrivalsAt job J (T + 1))).1 = (∅ : Finset (ℕ × ℕ))
          rw [hs]
          simp only [hW, Finset.empty_union, htrig, ↓reduceIte]
          rfl
        have hstep_snd : ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) (T + 1)).2 =
            ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) T).2 ++
              getOptimalBatches M (T + 1) ((arrivalsAt job J (T + 1)).image Prod.fst) := by
          rw [OnlineAlgorithm.runUntilState_succ]
          have hs := greedyOnlineAlg_step M (greedyWaitAppA M job J T) (T + 1)
            (arrivalsAt job J (T + 1))
          change ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) T).2 ++
            ((greedyOnlineAlg M).step (greedyWaitAppA M job J T) (T + 1)
              (arrivalsAt job J (T + 1))).2 = _
          rw [hs]
          simp only [hW, Finset.empty_union, htrig, ↓reduceIte]
        refine ⟨hstep_fst, ?_⟩
        rw [hstep_snd, scheduleCost_append, hcost, scheduleCost_getOptimalBatches, himg,
          Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left, appASpec_optCapCost_pow]
        push_cast
        ring
    have hmaxD : maxDeadline job J ≤ 10 ^ h := by
      rw [maxDeadline_le_iff]
      intro j hj
      have hjlt : j < 10 ^ h * 10 ^ h := Finset.mem_range.mp hj
      have hdiv : j / 10 ^ h < 10 ^ h := (Nat.div_lt_iff_lt_mul hG_pos).mpr hjlt
      unfold job appAGreedyJob; dsimp only; split_ifs <;> simp only <;> omega
    have hno_arr_end : ∀ t, 10 ^ h - 1 < t → arrivalsAt job J t = ∅ := by
      intro t ht
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hjJ, hjr, _⟩ := mem_arrivalsAt_iff.mp hp
      have hjlt : p.1 < 10 ^ h * 10 ^ h := Finset.mem_range.mp hjJ
      have hdiv : p.1 / 10 ^ h < 10 ^ h := (Nat.div_lt_iff_lt_mul hG_pos).mpr hjlt
      have hrel : (job p.1).release = p.1 / 10 ^ h := by
        unfold job appAGreedyJob; dsimp only; split_ifs <;> rfl
      omega
    obtain ⟨hW_last, hcost_last⟩ := hrun_inv (10 ^ h - 1) (by omega)
    have hcost_greedy : scheduleCost M.cost ((greedyOnlineAlg M).run job J) =
        (10 : ℝ) ^ h * (2 : ℝ) ^ h := by
      rw [OnlineAlgorithm.run_eq_runUntilState_snd]
      rcases Nat.eq_or_lt_of_le (show 10 ^ h - 1 ≤ maxDeadline job J by
          by_cases hh0 : h = 0
          · subst hh0; simp
          · have hge2 : 2 ≤ 10 ^ h := by
              have : 10 ^ 1 ≤ 10 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have h1mem : 1 ∈ J := Finset.mem_range.mpr (by
              have : 10 ^ h ≤ 10 ^ h * 10 ^ h := Nat.le_mul_of_pos_right _ hG_pos; omega)
            have hdl1 : (job 1).deadline = 10 ^ h := by
              unfold job appAGreedyJob
              have hmod : 1 % 10 ^ h = 1 := Nat.mod_eq_of_lt (by omega)
              have hdiv : 1 / 10 ^ h = 0 := Nat.div_eq_of_lt (by omega)
              simp [hmod, hdiv]
            have := deadline_le_maxDeadline (job := job) h1mem
            omega) with heq | hlt
      · rw [← heq, hcost_last]
        have hsub : 10 ^ h - 1 + 1 = 10 ^ h := by omega
        rw [hsub]; push_cast; rfl
      · have hmd_eq : maxDeadline job J = (10 ^ h - 1) + 1 := by omega
        have hha : arrivalsAt job J (10 ^ h - 1 + 1) = ∅ := hno_arr_end _ (by omega)
        have hstep_end : ((greedyOnlineAlg M).runUntilState (arrivalsAt job J)
            (10 ^ h - 1 + 1)).2 =
            ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) (10 ^ h - 1)).2 := by
          rw [OnlineAlgorithm.runUntilState_succ]
          have hs := greedyOnlineAlg_step M (greedyWaitAppA M job J (10 ^ h - 1))
            (10 ^ h - 1 + 1) (arrivalsAt job J (10 ^ h - 1 + 1))
          change ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) (10 ^ h - 1)).2 ++
            ((greedyOnlineAlg M).step (greedyWaitAppA M job J (10 ^ h - 1))
              (10 ^ h - 1 + 1) (arrivalsAt job J (10 ^ h - 1 + 1))).2 = _
          rw [hs]
          simp only [hW_last, hha, Finset.empty_union, Finset.notMem_empty, false_and, exists_false,
            ↓reduceIte, List.append_nil]
        rw [hmd_eq, hstep_end, hcost_last]
        have hsub : 10 ^ h - 1 + 1 = 10 ^ h := by omega
        rw [hsub]; push_cast; rfl
    let immJobs : Finset ℕ := (Finset.range (10 ^ h)).image fun t ↦ t * 10 ^ h
    let lateJobs : Finset ℕ := J \ immJobs
    let optS : List (Batch ℕ (Fin M.numTypes)) :=
      ((Finset.range (10 ^ h)).toList.map fun t ↦
        ⟨{t * 10 ^ h}, ⟨0, M.numTypes_pos⟩, t⟩) ++
      [⟨lateJobs, ⟨2 * h, by simp [M, appASpec]⟩, 10 ^ h⟩]
    have hopt_val : IsValidSchedule M.capacity job J optS := by
      have himm_val : IsValidSchedule M.capacity job immJobs
          ((Finset.range (10 ^ h)).toList.map fun t ↦
            ⟨{t * 10 ^ h}, ⟨0, M.numTypes_pos⟩, t⟩) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro X hX; rcases List.mem_map.mp hX with ⟨t, ht, rfl⟩
          exact Finset.singleton_subset_iff.mpr
            (Finset.mem_image.mpr ⟨t, Finset.mem_toList.mp ht, rfl⟩)
        · intro X hX; rcases List.mem_map.mp hX with ⟨t, _, rfl⟩; simp [M, appASpec]
        · intro X hX j hj
          rcases List.mem_map.mp hX with ⟨t, _, rfl⟩
          rw [Finset.mem_singleton] at hj; subst hj
          unfold job appAGreedyJob
          simp [Nat.mul_div_cancel _ hG_pos, Nat.mul_mod_left]
        · rw [List.pairwise_map]
          exact (Finset.nodup_toList _).imp fun hne ↦
            Finset.disjoint_singleton.mpr (fun h ↦ hne (Nat.eq_of_mul_eq_mul_right hG_pos h))
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
          exact ⟨_, List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩,
            Finset.mem_singleton_self _⟩
      have hlate_val : IsValidSchedule M.capacity job lateJobs
          [⟨lateJobs, ⟨2 * h, by simp [M, appASpec]⟩, 10 ^ h⟩] := by
        refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
        · intro X hX; rcases List.mem_singleton.mp hX with rfl; exact Finset.Subset.refl _
        · intro X hX; rcases List.mem_singleton.mp hX with rfl
          have h1 := Finset.card_le_card (Finset.sdiff_subset (s := J) (t := immJobs))
          have h2 : J.card = 10 ^ h * 10 ^ h := Finset.card_range _
          have h3 : 10 ^ h * 10 ^ h = 10 ^ (2 * h) := by rw [← pow_add]; congr 1; omega
          simpa [M, appASpec, h2, h3] using h1
        · intro X hX j hj
          rcases List.mem_singleton.mp hX with rfl
          rw [Finset.mem_sdiff] at hj
          have hjlt : j < 10 ^ h * 10 ^ h := Finset.mem_range.mp hj.1
          have hdiv : j / 10 ^ h < 10 ^ h := (Nat.div_lt_iff_lt_mul hG_pos).mpr hjlt
          have hmod_ne : j % 10 ^ h ≠ 0 := by
            intro hmod0
            apply hj.2
            refine Finset.mem_image.mpr ⟨j / 10 ^ h, Finset.mem_range.mpr hdiv, ?_⟩
            have := Nat.div_add_mod j (10 ^ h)
            rw [hmod0, add_zero, mul_comm] at this
            exact this
          have hle_div : j / 10 ^ h ≤ 10 ^ h := by omega
          simp [job, appAGreedyJob, hmod_ne, hle_div]
        · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
      have himm_sub : immJobs ⊆ J := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
        exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ht) hG_pos)
      have hunion : immJobs ∪ lateJobs = J := Finset.union_sdiff_of_subset himm_sub
      rw [← hunion]
      exact himm_val.append hlate_val disjoint_sdiff_self_right
    have hopt_le : optCost M.capacity M.cost job J ≤ (10 : ℝ) ^ h + (4 : ℝ) ^ h := by
      have h1 := optCost_le M.cost_nonneg hopt_val
      have hsc : scheduleCost M.cost optS = (10 : ℝ) ^ h + (4 : ℝ) ^ h := by
        unfold optS
        rw [scheduleCost_append, scheduleCost_cons, scheduleCost_nil, add_zero, scheduleCost_eq_sum]
        have hmap : (((Finset.range (10 ^ h)).toList.map fun t ↦
            (⟨{t * 10 ^ h}, ⟨0, M.numTypes_pos⟩, t⟩ : Batch ℕ (Fin M.numTypes))).map
              fun X ↦ M.cost X.machineType) = List.replicate (10 ^ h) (1 : ℝ) := by
          apply List.ext_getElem (by simp)
          intro i _ _; simp [M, appASpec]
        rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
        have h4 : (2 : ℝ) ^ (2 * h) = (4 : ℝ) ^ h := by rw [pow_mul]; norm_num
        simp only [M, appASpec, h4]
        push_cast; rfl
      linarith
    have hopt_pos : 0 < optCost M.capacity M.cost job J := by
      have h1 : (1 : ℝ) ≤ optCost M.capacity M.cost job J := by
        apply le_optCost M.typeZero (M.capacity_pos _)
        intro S₀ hS₀
        have h0mem : 0 ∈ J := Finset.mem_range.mpr (Nat.mul_pos hG_pos hG_pos)
        obtain ⟨X, hX, _⟩ := hS₀.covers 0 h0mem
        cases S₀ with
        | nil => simp at hX
        | cons Y tl =>
          rw [scheduleCost_cons]
          have := M.cost_ge_one Y.machineType
          have := scheduleCost_nonneg M.cost_nonneg tl
          linarith
      linarith
    exact ⟨hcost_greedy, hopt_le, hopt_pos⟩
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * max C 0)
  have hh_pow : 2 * max C 0 < (2 : ℝ) ^ h :=
    lt_trans hh (by exact_mod_cast Nat.lt_two_pow_self (n := h))
  refine ⟨appASpec h, ?_⟩
  intro hcomp
  obtain ⟨hgreed, hopt_le, hopt_pos⟩ := hper h
  have hub := ((OnlineAlgorithm.isCompetitiveOn_iff _ _ _ _ _).mp
    hcomp (appAGreedyJob h) (appAGreedyJobSet h) trivial).2
  have h4le10 : (4 : ℝ) ^ h ≤ (10 : ℝ) ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hC_nn : 0 ≤ max C 0 := le_max_right C 0
  have hstrict : C * ((10 : ℝ) ^ h + (4 : ℝ) ^ h) < (10 : ℝ) ^ h * (2 : ℝ) ^ h := by
    calc
      C * ((10 : ℝ) ^ h + (4 : ℝ) ^ h)
        ≤ max C 0 * ((10 : ℝ) ^ h + (4 : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ ≤ max C 0 * (2 * (10 : ℝ) ^ h) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_nn
      _ = (10 : ℝ) ^ h * (2 * max C 0) := by ring
      _ < (10 : ℝ) ^ h * (2 : ℝ) ^ h := mul_lt_mul_of_pos_left hh_pow h10_pos
  have hC_opt : C * optCost (appASpec h).capacity (appASpec h).cost
      (appAGreedyJob h) (appAGreedyJobSet h) ≤ C * ((10 : ℝ) ^ h + (4 : ℝ) ^ h) := by
    by_cases hC0 : 0 ≤ C
    · exact mul_le_mul_of_nonneg_left hopt_le hC0
    · have : C * optCost (appASpec h).capacity (appASpec h).cost
          (appAGreedyJob h) (appAGreedyJobSet h) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hC0) hopt_pos
      have : (0 : ℝ) < (10 : ℝ) ^ h * (2 : ℝ) ^ h := by positivity
      linarith
  linarith

/-- Appendix A ("Lazy", `main.tex:1062-1066`): with `10^h` jobs arriving at time `1` with distinct
deadlines `2, 3, ..., 10^h + 1` on `appASpec h`, scheduling each job separately on type `0` costs
`10^h`, while `optCost ≤ 2^h` (using one type-`h` batch), giving ratio `5^h = 5^{K/2}`. -/
theorem appendixA_lazy_ratio (h : ℕ) :
    let M := appASpec h
    let job : ℕ → Job := fun j ↦ ⟨1, j + 2, by omega⟩
    let J := Finset.range (10 ^ h)
    let lazySched : List (Batch ℕ (Fin M.numTypes)) :=
      J.toList.map fun j ↦ ⟨{j}, ⟨0, M.numTypes_pos⟩, j + 2⟩
    IsValidSchedule M.capacity job J lazySched ∧
    scheduleCost M.cost lazySched = (10 : ℝ) ^ h ∧
    optCost M.capacity M.cost job J ≤ (2 : ℝ) ^ h ∧
    (5 : ℝ) ^ h * optCost M.capacity M.cost job J ≤ scheduleCost M.cost lazySched := by
  let M := appASpec h
  let job : ℕ → Job := fun j ↦ ⟨1, j + 2, by omega⟩
  let J := Finset.range (10 ^ h)
  let lazySched : List (Batch ℕ (Fin M.numTypes)) :=
    J.toList.map fun j ↦ ⟨{j}, ⟨0, M.numTypes_pos⟩, j + 2⟩
  have hlazy_val : IsValidSchedule M.capacity job J lazySched := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X hX; rcases List.mem_map.mp hX with ⟨j, hj, rfl⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hj)
    · intro X hX; rcases List.mem_map.mp hX with ⟨j, _, rfl⟩; simp [M, appASpec]
    · intro X hX j' hj'; rcases List.mem_map.mp hX with ⟨j, _, rfl⟩
      rw [Finset.mem_singleton] at hj'; subst hj'; simp [job]
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList J).imp fun hne ↦ Finset.disjoint_singleton.mpr hne
    · intro j hj; exact ⟨_, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩,
        Finset.mem_singleton_self j⟩
  have hlazy_cost : scheduleCost M.cost lazySched = (10 : ℝ) ^ h := by
    rw [scheduleCost_eq_sum]
    have hmap : lazySched.map (fun X ↦ M.cost X.machineType) =
        List.replicate (10 ^ h) (1 : ℝ) := by
      apply List.ext_getElem (by simp [lazySched, J])
      intro i _ _; simp [lazySched, M, appASpec]
    rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]; push_cast; rfl
  have hopt_val : IsValidSchedule M.capacity job J
      [⟨J, ⟨h, by simp [M, appASpec]; omega⟩, 1⟩] := by
    refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro X hX; rcases List.mem_singleton.mp hX with rfl; exact Finset.Subset.refl _
    · intro X hX; rcases List.mem_singleton.mp hX with rfl; simp [M, appASpec, J]
    · intro X hX j _; rcases List.mem_singleton.mp hX with rfl; simp [job]
    · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
  have hopt_le : optCost M.capacity M.cost job J ≤ (2 : ℝ) ^ h := by
    have h1 := optCost_le M.cost_nonneg hopt_val
    simpa [scheduleCost_cons, scheduleCost_nil, M, appASpec] using h1
  refine ⟨hlazy_val, hlazy_cost, hopt_le, ?_⟩
  rw [hlazy_cost]
  calc
    (5 : ℝ) ^ h * optCost M.capacity M.cost job J ≤ (5 : ℝ) ^ h * (2 : ℝ) ^ h :=
      mul_le_mul_of_nonneg_left hopt_le (by positivity)
    _ = (10 : ℝ) ^ h := by rw [← mul_pow]; norm_num

end Papers.arxiv_2402_11109
