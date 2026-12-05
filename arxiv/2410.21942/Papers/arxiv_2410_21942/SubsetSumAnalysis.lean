module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.SubsetSumCore
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness and Running-Time Analysis of Algorithm 3 (Lemmas 4.5–4.6)

Formalizes the correctness and running-time analysis of Algorithm 3 (`alg:subset-sum-high-dim`,
`main.tex:649-689`):
- **Lemma 4.5 (`lem:subset-sum-correctness`, `subsetSum_correctness_prob`, `main.tex:649-658`)**:
  exact one-sided soundness and high-probability completeness when $s \ge |\mathcal{S}(X, t)|$.
- **Greedy chunking (`sum_card_sub_one_chunked`, `main.tex:680-687`)**: level-by-level bound
  on $\sum_{Y \in L} (|\mathcal{S}(Y, u)| - 1)$ via Lemma 2.1 (`sumset_lower_bound_vec`).
- **Lemma 4.6 (`lem:subset-sum-time`, `subsetSum_time_prob`, `main.tex:660-689`)**:
  joint correctness and running-time bound via Theorem 3.3 and Lemma 4.2.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise ENNReal

/-! ### Lemma 4.5 (`lem:subset-sum-correctness`, `main.tex:649-658`) -/

/-- Conditional error probability at depth cap `D`:
`Pr[output ≠ S(X, t) ∧ depth ≤ D] ≤ (D * |X| + 1) * exp(-K) * S_root * d`. -/
theorem fastSubsetSumRec_err_of_depth_le (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (K : ℕ) (hK : 8 ≤ K) (S_root : ℕ) (X : List (Fin d → ℕ)) (t D : ℕ)
    (hS : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤ S_root) :
    ((fastSubsetSumRec d C_conv K hK X t).toOuterMeasure
      {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧ tr.depth ≤ D}).toReal ≤
      ((D * X.length + 1 : ℕ) : ℝ) * (Real.exp (-(K : ℝ)) * (S_root : ℝ) * (d : ℝ)) := by
  set E : ℝ := Real.exp (-(K : ℝ)) * (S_root : ℝ) * (d : ℝ)
  have hE_nn : 0 ≤ E := by positivity
  induction t using Nat.strong_induction_on generalizing X D with
  | ind t ih =>
    by_cases hbase : X.length ≤ 1 ∨ t ≤ 1
    · rw [fastSubsetSumRec_base d C_conv K hK X t hbase]
      split_ifs with hemp
      · have hXnil : X = [] := List.isEmpty_iff.1 hemp
        subst hXnil
        rw [toOuterMeasure_pure_apply]
        have heq : ({0} : Finset (Fin d → ℕ)) = subsetSumsUpTo d (0 : Multiset (Fin d → ℕ)) t := by
          ext z
          simp only [Finset.mem_singleton, mem_subsetSumsUpTo_iff, subsetSums_zero]
          exact ⟨fun h ↦ ⟨h, fun i ↦ by rw [h]; exact Nat.zero_le _⟩, fun h ↦ h.1⟩
        simp only [Set.mem_ofPred_eq, Multiset.coe_nil, heq, ne_eq, not_true_eq_false, false_and,
          ↓reduceIte, ENNReal.toReal_zero]
        positivity
      · rw [toOuterMeasure_pure_apply]
        simp only [Set.mem_ofPred_eq, bellmanAlg_eval, ne_eq, not_true_eq_false, false_and,
          ↓reduceIte, ENNReal.toReal_zero]
        positivity
    · rw [fastSubsetSumRec_step d C_conv K hK X t hbase]
      dsimp only
      let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 (by omega)
      set X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
      set X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
      set t' := smallTarget K t
      let mkTrace : (Fin X_S.length → Fin K) → List (SubsetSumTrace d) → SubsetSumTrace d :=
        fun f trs ↦
          let convRes := lvConvFold C_conv (trs.map (·.output))
          let Z_small := convRes.1 ∩ box d t
          let largeRes := largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L Z_small t
          let childDepth := (trs.map (·.depth)).foldl max 0
          let childRecCalls := ((List.finRange K).zip trs).foldl
            (fun acc p ↦
              acc + if (partitionPart X_S f p.1).isEmpty then 0 else 1 + p.2.recCalls) 0
          { output := largeRes.1
            cost := ((X.length + K + 1 : ℕ) : ℝ) + (trs.map (·.cost)).sum +
              convRes.2 + ((convRes.1.card + 1 : ℕ) : ℝ) + largeRes.2
            depth := 1 + childDepth
            recCalls := childRecCalls
            levelInputs := fun ℓ ↦ match ℓ with
              | 0 => [X]
              | ℓ' + 1 => trs.flatMap (·.levelInputs ℓ') }
      cases D with
      | zero =>
        let stepPMF := (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)).bind
          fun f ↦ (pmfList (fun k : Fin K ↦
            fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
            (List.finRange K)).map (mkTrace f)
        have h0 := toOuterMeasure_toReal_mono_on_support stepPMF
          (s := {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧ tr.depth ≤ 0})
          (t := ∅) fun tr htr hbad ↦ by
            simp only [stepPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htr
            obtain ⟨_, _, _, _, rfl⟩ := htr
            have hle : 1 + _ ≤ 0 := hbad.2
            omega
        have h0' : (stepPMF.toOuterMeasure
            {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧ tr.depth ≤ 0}).toReal
            ≤ 0 := by simpa using h0
        exact h0'.trans (by positivity)
      | succ D' =>
        have ht'_lt : t' < t := by
          have := smallTarget_le_half_of_ge_four (t := t) (by omega : 4 ≤ K)
          omega
        set goodF : Set (Fin X_S.length → Fin K) := {f |
          subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t =
            (∑ k : Fin K, subsetSumsUpTo d
              (partitionPart X_S f k : Multiset (Fin d → ℕ)) t') ∩ box d t}
        have hXS_small : ∀ x ∈ X_S, x ∈ box d (t / K ^ 5) := fun x hx ↦
          of_decide_eq_true (List.mem_filter.1 hx).2
        have hXS_card : (subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card ≤ S_root :=
          (Finset.card_le_card (subsetSumsUpTo_mono
            (Multiset.coe_le.2 List.filter_sublist.subperm))).trans hS
        have hbadF : ((Cslib.Probability.PMF.uniformOfFintype
            (Fin X_S.length → Fin K)).toOuterMeasure goodFᶜ).toReal ≤ E := by
          have hp := smallItems_highDim_prob (by omega : 1 ≤ K) X_S t hXS_small
          have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
            (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K)) goodF
          have hmono : Real.exp (-(K : ℝ)) *
              ((subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) ≤ E := by
            dsimp only [E]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hXS_card) (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
          linarith
        have hstep_nn : 0 ≤ (((D' + 1) * X.length : ℕ) : ℝ) * E := by positivity
        have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (Cslib.Probability.PMF.uniformOfFintype (Fin X_S.length → Fin K))
          (fun f ↦ (pmfList (fun k : Fin K ↦
              fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
            (List.finRange K)).map (mkTrace f))
          goodF
          {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧ tr.depth ≤ D' + 1}
          hstep_nn
          (fun f _ hfgood ↦ by
            rw [toOuterMeasure_map_eq]
            set GoodChild : Fin K → SubsetSumTrace d → Prop := fun k ctr ↦
              ¬ (ctr.output ≠ subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t' ∧
                ctr.depth ≤ D')
            let childPMF := pmfList (fun k : Fin K ↦
              fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t') (List.finRange K)
            have hsub : ∀ trs ∈ childPMF.support,
                trs ∈ mkTrace f ⁻¹' {tr : SubsetSumTrace d |
                  tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
                  tr.depth ≤ D' + 1} →
                trs ∈ {trs | ¬ List.Forall₂ GoodChild (List.finRange K) trs} := by
              intro trs _ ⟨hne, hdep⟩ hfor
              apply hne
              have hall_eq : List.Forall₂ (fun k (ctr : SubsetSumTrace d) ↦
                  ctr.output = subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t')
                  (List.finRange K) trs := by
                refine (forall₂_and_mem_right hfor).imp fun k ctr ⟨hgc, hmem⟩ ↦ ?_
                have hcd : ctr.depth ≤ D' := by
                  have h1 : (trs.map (·.depth)).foldl max 0 ≤ D' := by
                    have hdep' : 1 + (trs.map (·.depth)).foldl max 0 ≤ D' + 1 := hdep
                    omega
                  exact ((foldl_max_le_iff _ 0 D').1 h1).2 ctr.depth
                    (List.mem_map.2 ⟨ctr, hmem, rfl⟩)
                by_contra hcne
                exact hgc ⟨hcne, hcd⟩
              have hsum_eq : (trs.map (·.output)).sum =
                  ∑ k : Fin K, subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d →
                    ℕ)) t' := by
                rw [← list_sum_map_finRange]
                have heq_l : trs.map (·.output) =
                    (List.finRange K).map fun k ↦
                      subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t' := by
                  have h1 : List.Forall₂ Eq (trs.map (·.output))
                      ((List.finRange K).map fun k ↦
                        subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t') := by
                    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
                    exact hall_eq.flip
                  rwa [List.forall₂_eq_eq_eq] at h1
                rw [heq_l]
              dsimp only [mkTrace]
              rw [lvConvFold_fst, hsum_eq]
              have hZsmall : (∑ k : Fin K, subsetSumsUpTo d
                    (partitionPart X_S f k : Multiset (Fin d → ℕ)) t') ∩ box d t =
                  subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := hfgood.symm
              rw [hZsmall]
              have hlarge := (largeItems_lv_theorem d C_conv hC (1 / (K : ℝ) ^ 5) (by positivity)
                X_L (subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t) t
                (subsetSumsUpTo_subset_box ..)
                (large_items_filter_spec (by omega) X t)).1
              rw [hlarge]
              -- Now `(S(X_S, t) + S(X_L, t)) ∩ box d t = S(X, t)`
              refine Finset.Subset.antisymm ?_ ?_
              · intro z hz
                obtain ⟨hadd, hbox⟩ := Finset.mem_inter.1 hz
                obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hadd
                refine mem_subsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.1 hbox⟩
                refine subsetSums_mono (filter_disjoint_add_le X (t / K ^ 5) t) ?_
                rw [subsetSums_add]
                exact Finset.add_mem_add (mem_subsetSumsUpTo_iff.1 hu).1
                  (mem_subsetSumsUpTo_iff.1 hv).1
              · intro z hz
                obtain ⟨hzs, hzbox⟩ := mem_subsetSumsUpTo_iff.1 hz
                obtain ⟨Y, hYle, rfl⟩ := mem_subsetSums_iff.1 hzs
                have hYbox : ∀ y ∈ Y, y ∈ box d t := fun y hy ↦ mem_box_iff.2 fun i ↦ by
                  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hy
                  have hle : y i ≤ Y.sum i := by
                    rw [hR, Multiset.sum_cons, Pi.add_apply]; exact Nat.le_add_right _ _
                  exact hle.trans (hzbox i)
                let YS := Y.filter fun y ↦ decide (y ∈ box d (t / K ^ 5))
                let YL := Y.filter fun y ↦ !decide (y ∈ box d (t / K ^ 5))
                have hsplit : Y = YS + YL := by
                  symm
                  simpa [YS, YL] using
                    Multiset.filter_add_not (fun y ↦ decide (y ∈ box d (t / K ^ 5))) Y
                have hYS_le : YS ≤ (X_S : Multiset (Fin d → ℕ)) :=
                  Multiset.filter_le_filter _ hYle
                have hYL_le : YL ≤ (X_L : Multiset (Fin d → ℕ)) := by
                  have hYL_eq : YL = Y.filter fun y ↦ decide (y ∈ box d t ∧
                    y ∉ box d (t / K ^ 5)) := by
                    refine Multiset.filter_congr fun y hy ↦ ?_
                    simp [hYbox y hy]
                  rw [hYL_eq]
                  exact Multiset.filter_le_filter _ hYle
                have hYS_mem : YS.sum ∈ subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t :=
                  mem_subsetSumsUpTo_iff.2 ⟨mem_subsetSums_iff.2 ⟨YS, hYS_le, rfl⟩, fun i ↦ by
                    have hle : YS.sum i ≤ Y.sum i := by
                      conv_rhs => rw [hsplit, Multiset.sum_add, Pi.add_apply]
                      exact Nat.le_add_right _ _
                    exact hle.trans (hzbox i)⟩
                have hYL_mem : YL.sum ∈ subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t :=
                  mem_subsetSumsUpTo_iff.2 ⟨mem_subsetSums_iff.2 ⟨YL, hYL_le, rfl⟩, fun i ↦ by
                    have hle : YL.sum i ≤ Y.sum i := by
                      conv_rhs => rw [hsplit, Multiset.sum_add, Pi.add_apply]
                      exact Nat.le_add_left _ _
                    exact hle.trans (hzbox i)⟩
                refine Finset.mem_inter.2 ⟨?_, mem_box_iff.2 hzbox⟩
                rw [hsplit, Multiset.sum_add]
                exact Finset.add_mem_add hYS_mem hYL_mem
            refine (toOuterMeasure_toReal_mono_on_support childPMF hsub).trans ?_
            refine (toOuterMeasure_pmfList_not_forall₂_toReal_le _ _ _).trans ?_
            rw [list_sum_map_finRange]
            have hchild : ∀ k : Fin K,
                ((fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t').toOuterMeasure
                  {ctr | ¬ GoodChild k ctr}).toReal ≤
                  (((D' + 1) * (partitionPart X_S f k).length : ℕ) : ℝ) * E := by
              intro k
              have heq_s : {ctr : SubsetSumTrace d | ¬ GoodChild k ctr} =
                  {ctr : SubsetSumTrace d |
                    ctr.output ≠ subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d →
                      ℕ)) t' ∧
                    ctr.depth ≤ D'} := by
                ext ctr; simp [GoodChild]
              rw [heq_s]
              by_cases hk0 : (partitionPart X_S f k).length = 0
              · have hnil : partitionPart X_S f k = [] := List.eq_nil_of_length_eq_zero hk0
                rw [hnil, fastSubsetSumRec_base d C_conv K hK [] t' (Or.inl (by simp))]
                simp only [List.isEmpty_nil, ↓reduceIte, toOuterMeasure_pure_apply]
                have heq0 : ({0} : Finset (Fin d → ℕ)) = subsetSumsUpTo d 0 t' := by
                  ext z
                  simp only [Finset.mem_singleton, mem_subsetSumsUpTo_iff, subsetSums_zero]
                  exact ⟨fun h ↦ ⟨h, fun i ↦ by rw [h]; exact Nat.zero_le _⟩, fun h ↦ h.1⟩
                simp only [Set.mem_ofPred_eq, Multiset.coe_nil, heq0, ne_eq, not_true_eq_false,
                  false_and, ↓reduceIte, ENNReal.toReal_zero]
                positivity
              · have hkpos : 1 ≤ (partitionPart X_S f k).length := by omega
                have hSk_le : (subsetSumsUpTo d
                    (partitionPart X_S f k : Multiset (Fin d → ℕ)) t').card ≤ S_root := by
                  have hle_m : (partitionPart X_S f k : Multiset (Fin d → ℕ)) ≤
                      (X_S : Multiset (Fin d → ℕ)) := by
                    rw [← sum_multiset_partitionPart X_S f]
                    exact Finset.single_le_sum
                      (f := fun j ↦ Multiset.ofList (partitionPart X_S f j))
                      (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ k)
                  exact (Finset.card_le_card ((subsetSumsUpTo_mono hle_m).trans
                    (subsetSumsUpTo_mono_target ht'_lt.le))).trans hXS_card
                have hih := ih t' ht'_lt (partitionPart X_S f k) D' hSk_le
                refine hih.trans (mul_le_mul_of_nonneg_right ?_ hE_nn)
                have hnat : D' * (partitionPart X_S f k).length + 1 ≤
                    (D' + 1) * (partitionPart X_S f k).length := by nlinarith
                exact_mod_cast hnat
            calc
              ∑ k : Fin K, _ ≤
                ∑ k : Fin K, (((D' + 1) * (partitionPart X_S f k).length : ℕ) : ℝ) * E :=
                Finset.sum_le_sum fun k _ ↦ hchild k
              _ = (((D' + 1) * ∑ k : Fin K, (partitionPart X_S f k).length : ℕ) : ℝ) * E := by
                rw [← Finset.sum_mul, Finset.mul_sum]; push_cast; rfl
              _ = (((D' + 1) * X_S.length : ℕ) : ℝ) * E := by rw [sum_length_partitionPart]
              _ ≤ (((D' + 1) * X.length : ℕ) : ℝ) * E := by
                refine mul_le_mul_of_nonneg_right ?_ hE_nn
                exact_mod_cast Nat.mul_le_mul_left (D' + 1) (List.length_filter_le _ _)
          )
        refine hbind.trans ?_
        have hcast : (((D' + 1) * X.length + 1 : ℕ) : ℝ) * E =
            (((D' + 1) * X.length : ℕ) : ℝ) * E + E := by push_cast; ring
        rw [hcast]
        linarith

/-- **Lemma 4.5 (`lem:subset-sum-correctness`, `main.tex:649-658`)**:
For any `X : List (Fin d → ℕ)` and estimate `s ≥ |S(X, t)|`, Algorithm 3 (`fastSubsetSumPMF`)
always returns a subset of `S(X, t)` and returns `S(X, t)` exactly (while also keeping
recursion depth `≤ 400 log(max s |X| + 2)`) with probability at least
`1 - 1 / (max s |X| + 2)^40`. -/
theorem subsetSum_correctness_prob (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (X : List (Fin d → ℕ)) (t s : ℕ)
    (hs : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤ s) :
    let p := fastSubsetSumPMF d C_conv X t s
    let M : ℝ := (max s X.length : ℝ) + 2
    (∀ tr ∈ p.support, tr.output ⊆ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t) ∧
    1 - 1 / M ^ 40 ≤
      (p.toOuterMeasure {tr | tr.output = subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
        (tr.depth : ℝ) ≤ 400 * Real.log M}).toReal := by
  dsimp only
  set p := fastSubsetSumPMF d C_conv X t s
  set K := subsetSumK d X.length s
  have hp_eq : p = fastSubsetSumRec d C_conv K (subsetSumK_ge_eight d X.length s) X t :=
    fastSubsetSumPMF_eq d C_conv X t s
  set M : ℝ := (max s X.length : ℝ) + 2
  have hM2 : (2 : ℝ) ≤ M := by
    have hnn : (0 : ℝ) ≤ max (s : ℝ) (X.length : ℝ) :=
      le_trans (Nat.cast_nonneg s) (le_max_left _ _)
    dsimp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hX_le_M : (X.length : ℝ) ≤ M := by
    have h2 : (X.length : ℝ) ≤ max (s : ℝ) (X.length : ℝ) := le_max_right _ _
    dsimp only [M]; linarith
  have hs_le_M : (s : ℝ) ≤ M := by
    have h2 : (s : ℝ) ≤ max (s : ℝ) (X.length : ℝ) := le_max_left _ _
    dsimp only [M]; linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  refine ⟨fun tr htr ↦ by
    rw [hp_eq] at htr
    exact (fastSubsetSumRec_support_inv d C_conv hC _ _ X t htr).1, ?_⟩
  set D := ⌊400 * Real.log M⌋₊
  set good : Set (SubsetSumTrace d) :=
    {tr | tr.output = subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
      (tr.depth : ℝ) ≤ 400 * Real.log M}
  have hcompl_sub : goodᶜ ⊆
      {tr | D + 1 ≤ tr.depth} ∪
      {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧ tr.depth ≤ D} := by
    intro tr hnot
    by_cases hD : D + 1 ≤ tr.depth
    · exact Or.inl hD
    · refine Or.inr ⟨?_, by omega⟩
      intro heq
      apply hnot
      refine ⟨heq, (Nat.cast_le.2 (by omega : tr.depth ≤ D)).trans (Nat.floor_le (by positivity))⟩
  have hpart1 : (p.toOuterMeasure {tr | D + 1 ≤ tr.depth}).toReal ≤ 1 / (2 * M ^ 40) := by
    rw [hp_eq]
    have htail := fastSubsetSumRec_depth_tail d C_conv K (subsetSumK_ge_eight d X.length s)
      X t (D + 1) (by omega)
    have hD1_gt : 400 * Real.log M < ((D + 1 : ℕ) : ℝ) := by
      dsimp only [D]; push_cast; exact Nat.lt_floor_add_one _
    have h58 : (5 / 8 : ℝ) ≤ Real.exp (-(3 / 8 : ℝ)) := by
      have := Real.add_one_le_exp (-(3 / 8 : ℝ)); linarith
    have hpow_le : (5 / 8 : ℝ) ^ (D + 1) ≤ M ^ (-150 : ℝ) := by
      have h1 : (5 / 8 : ℝ) ^ (D + 1) ≤ (Real.exp (-(3 / 8 : ℝ))) ^ (D + 1) :=
        pow_le_pow_left₀ (by norm_num) h58 (D + 1)
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos hMpos]
      exact Real.exp_le_exp.2 (by linarith)
    have hM147 : M ^ 3 * M ^ (-150 : ℝ) ≤ 1 / (2 * M ^ 40) := by
      have h1 : M ^ 3 * M ^ (-150 : ℝ) = M ^ (-147 : ℝ) := by
        rw [← Real.rpow_natCast M 3, ← Real.rpow_add hMpos]; norm_num
      rw [h1]
      have h2 : M ^ (-147 : ℝ) ≤ M ^ (-41 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : M ^ (-41 : ℝ) = 1 / (M * M ^ 40) := by
        rw [show (-41 : ℝ) = -((41 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le,
          Real.rpow_natCast, one_div, pow_succ']
      have h4 : 1 / (M * M ^ 40) ≤ 1 / (2 * M ^ 40) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hM2 (by positivity))
      exact h2.trans (h3 ▸ h4)
    have hX3 : (X.length : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le_M 3
    refine htail.trans ?_
    exact (mul_le_mul hX3 hpow_le (by positivity) (by positivity)).trans hM147
  have hpart2 : (p.toOuterMeasure
      {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧ tr.depth ≤ D}).toReal ≤
      1 / (2 * M ^ 40) := by
    rw [hp_eq]
    have herr := fastSubsetSumRec_err_of_depth_le d C_conv hC K (subsetSumK_ge_eight d X.length s)
      s X t D hs
    refine herr.trans ?_
    have hK_ge : 100 * Real.log M + Real.log ((d : ℝ) + 2) + 8 ≤ (K : ℝ) :=
      subsetSumK_ge_log d X.length s
    have hexpK : Real.exp (-(K : ℝ)) ≤ M ^ (-100 : ℝ) * ((d : ℝ) + 2)⁻¹ * Real.exp (-8 : ℝ) := by
      have h1 : Real.exp (-(K : ℝ)) ≤
          Real.exp (-(100 * Real.log M) + -(Real.log ((d : ℝ) + 2)) + (-8 : ℝ)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_add, Real.exp_add] at h1
      have hM100 : Real.exp (-(100 * Real.log M)) = M ^ (-100 : ℝ) := by
        rw [Real.rpow_def_of_pos hMpos]; congr 1; ring
      have hd_inv : Real.exp (-(Real.log ((d : ℝ) + 2))) = ((d : ℝ) + 2)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
      rwa [hM100, hd_inv] at h1
    have hd_frac : ((d : ℝ) + 2)⁻¹ * (d : ℝ) ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one (by positivity)]
      linarith
    have hD_le : (D : ℝ) ≤ 400 * M := by
      have h1 : (D : ℝ) ≤ 400 * Real.log M := Nat.floor_le (by positivity)
      have h2 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hMpos).trans (by linarith)
      linarith
    have hDX1 : ((D * X.length + 1 : ℕ) : ℝ) ≤ 401 * M ^ 2 := by
      push_cast
      have h1 : (D : ℝ) * (X.length : ℝ) ≤ (400 * M) * M :=
        mul_le_mul hD_le hX_le_M (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have hexp8 : 401 * Real.exp (-8 : ℝ) ≤ (1 : ℝ) / 2 := by
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have h8 : (5 / 2 : ℝ) ^ 8 ≤ Real.exp 8 := by
        have h1 : (5 / 2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hexp1 8
        rwa [← Real.exp_nat_mul, mul_one] at h1
      have h802 : (802 : ℝ) ≤ Real.exp 8 := (show (802 : ℝ) ≤ (5 / 2 : ℝ) ^ 8 by norm_num).trans h8
      rw [Real.exp_neg, show (401 : ℝ) * (Real.exp 8)⁻¹ = 401 / Real.exp 8 by ring,
        div_le_div_iff₀ (Real.exp_pos 8) (by norm_num)]
      linarith
    have hM97 : M ^ 2 * M * M ^ (-100 : ℝ) ≤ 1 / M ^ 40 := by
      have h1 : M ^ 2 * M * M ^ (-100 : ℝ) = M ^ (-97 : ℝ) := by
        rw [show M ^ 2 * M = M ^ (3 : ℕ) by ring, ← Real.rpow_natCast M 3,
          ← Real.rpow_add hMpos]; norm_num
      rw [h1]
      have h2 : M ^ (-97 : ℝ) ≤ M ^ (-40 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine h2.trans_eq ?_
      rw [show (-40 : ℝ) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le,
        Real.rpow_natCast, one_div]
    calc
      ((D * X.length + 1 : ℕ) : ℝ) * (Real.exp (-(K : ℝ)) * (s : ℝ) * (d : ℝ))
        ≤ (401 * M ^ 2) *
            ((M ^ (-100 : ℝ) * ((d : ℝ) + 2)⁻¹ * Real.exp (-8 : ℝ)) * M * (d : ℝ)) := by
            refine mul_le_mul hDX1 ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hexpK hs_le_M (Nat.cast_nonneg _) (by positivity))
              (Nat.cast_nonneg _)
      _ = (401 * Real.exp (-8 : ℝ)) * (M ^ 2 * M * M ^ (-100 : ℝ)) *
            (((d : ℝ) + 2)⁻¹ * (d : ℝ)) := by ring
      _ ≤ ((1 : ℝ) / 2) * (1 / M ^ 40) * 1 := by
            refine mul_le_mul (mul_le_mul hexp8 hM97 (by positivity) (by norm_num))
              hd_frac (by positivity) (by positivity)
      _ = 1 / (2 * M ^ 40) := by field_simp
  have hbad : (p.toOuterMeasure goodᶜ).toReal ≤ 1 / M ^ 40 := by
    have h1 : (p.toOuterMeasure goodᶜ).toReal ≤
        (p.toOuterMeasure ({tr | D + 1 ≤ tr.depth} ∪
          {tr | tr.output ≠ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
            tr.depth ≤ D})).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (p.toOuterMeasure.mono hcompl_sub)
    have h2 := h1.trans (toOuterMeasure_union_toReal_le p _ _)
    have hhalf : 1 / (2 * M ^ 40) + 1 / (2 * M ^ 40) = 1 / M ^ 40 := by field_simp; ring
    linarith
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p good
  linarith

/-! ### Greedy chunking and Lemma 4.6 (`lem:subset-sum-time`, `main.tex:660-689`) -/

/-- `ℓ`-fold iterated `smallTarget K` applied to `t`. -/
def iterSmallTarget (K : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | ℓ + 1, t => iterSmallTarget K ℓ (smallTarget K t)

private theorem iterSmallTarget_le (K : ℕ) (hK : 4 ≤ K) :
    ∀ ℓ t : ℕ, iterSmallTarget K ℓ t ≤ t
  | 0, _ => le_rfl
  | ℓ + 1, t =>
    (iterSmallTarget_le K hK ℓ (smallTarget K t)).trans
      ((smallTarget_le_half_of_ge_four hK).trans (Nat.div_le_self t 2))

private theorem iterSmallTarget_mul_pow_le (K : ℕ) (hK : 1 ≤ K) :
    ∀ ℓ t : ℕ, ((K ^ ℓ * iterSmallTarget K ℓ t : ℕ) : ℝ) ≤
      (((K : ℝ) + 1) / (K : ℝ)) ^ ℓ * (t : ℝ)
  | 0, t => by simp [iterSmallTarget]
  | ℓ + 1, t => by
    simp only [iterSmallTarget]
    have hih := iterSmallTarget_mul_pow_le K hK ℓ (smallTarget K t)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
    have hst : (K : ℝ) * (smallTarget K t : ℝ) ≤ (((K : ℝ) + 1) / (K : ℝ)) * (t : ℝ) :=
      mul_smallTarget_cast_le hK t
    calc
      ((K ^ (ℓ + 1) * iterSmallTarget K ℓ (smallTarget K t) : ℕ) : ℝ)
        = (K : ℝ) * ((K ^ ℓ * iterSmallTarget K ℓ (smallTarget K t) : ℕ) : ℝ) := by
            push_cast; rw [pow_succ']; ring
      _ ≤ (K : ℝ) * ((((K : ℝ) + 1) / (K : ℝ)) ^ ℓ * (smallTarget K t : ℝ)) :=
            mul_le_mul_of_nonneg_left hih hKpos.le
      _ = (((K : ℝ) + 1) / (K : ℝ)) ^ ℓ * ((K : ℝ) * (smallTarget K t : ℝ)) := by ring
      _ ≤ (((K : ℝ) + 1) / (K : ℝ)) ^ ℓ * ((((K : ℝ) + 1) / (K : ℝ)) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hst (by positivity)
      _ = (((K : ℝ) + 1) / (K : ℝ)) ^ (ℓ + 1) * (t : ℝ) := by rw [pow_succ]; ring

private theorem sum_subsetSumsUpTo_list_subset {d : ℕ} (X : Multiset (Fin d → ℕ)) (u t : ℕ)
    (L : List (List (Fin d → ℕ)))
    (hX : (L.map Multiset.ofList).sum ≤ X)
    (hbound : L.length * u ≤ t) :
    (L.map fun Y : List (Fin d → ℕ) ↦ subsetSumsUpTo d (Multiset.ofList Y) u).sum ⊆
      subsetSumsUpTo d X t := by
  have haux : ∀ L : List (List (Fin d → ℕ)), ∀ z ∈
      (L.map fun Y : List (Fin d → ℕ) ↦ subsetSumsUpTo d (Multiset.ofList Y) u).sum,
      z ∈ subsetSums (L.map Multiset.ofList).sum ∧ z ∈ box d (L.length * u) := by
    intro L'
    induction L' with
    | nil =>
      intro z hz
      simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul] at hz ⊢
      have hz0 : z = 0 := Finset.mem_singleton.1 hz
      subst hz0; exact ⟨by simp, zero_mem_box d 0⟩
    | cons Y Ys ih =>
      intro z hz
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hz ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hz
      obtain ⟨has, habox⟩ := mem_subsetSumsUpTo_iff.1 ha
      obtain ⟨hbs, hbbox⟩ := ih b hb
      refine ⟨by rw [subsetSums_add]; exact Finset.add_mem_add has hbs, mem_box_iff.2 fun i ↦ ?_⟩
      have h1 := habox i; have h2 := mem_box_iff.1 hbbox i
      simp only [Pi.add_apply]
      have : (Ys.length + 1) * u = u + Ys.length * u := by ring
      omega
  intro z hz
  obtain ⟨hzs, hzbox⟩ := haux L z hz
  exact mem_subsetSumsUpTo_iff.2 ⟨subsetSums_mono hX hzs,
    fun i ↦ (mem_box_iff.1 hzbox i).trans hbound⟩

/-- Single-chunk cardinality lower bound: if `L` is a list of disjoint sub-multisets of `X` with
`L.length * u ≤ t`, then `∑_{Y ∈ L} (|S(Y, u)| - 1) ≤ |S(X, t)|`. -/
theorem sum_card_sub_one_chunk_le {d : ℕ} (X : Multiset (Fin d → ℕ)) (u t : ℕ)
    (L : List (List (Fin d → ℕ)))
    (hX : (L.map Multiset.ofList).sum ≤ X)
    (hbound : L.length * u ≤ t) :
    (L.map fun Y : List (Fin d → ℕ) ↦ (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum ≤
      (subsetSumsUpTo d X t).card := by
  by_cases hL0 : L.length = 0
  · have hnil : L = [] := List.eq_nil_of_length_eq_zero hL0
    subst hnil; simp
  have hsub := sum_subsetSumsUpTo_list_subset X u t L hX hbound
  have hne : ∀ k : Fin L.length,
      (subsetSumsUpTo d (Multiset.ofList (L[k.val]'k.isLt)) u).Nonempty := fun k ↦
    ⟨0, zero_mem_subsetSumsUpTo d _ u⟩
  have hlb := sumset_lower_bound_vec (by omega : 1 ≤ L.length) (fun k : Fin L.length ↦
    subsetSumsUpTo d (Multiset.ofList (L[k.val]'k.isLt)) u) hne
  have hsum_eq : ∑ k : Fin L.length,
      subsetSumsUpTo d (Multiset.ofList (L[k.val]'k.isLt)) u =
      (L.map fun Y : List (Fin d → ℕ) ↦ subsetSumsUpTo d (Multiset.ofList Y) u).sum := by
    rw [← list_sum_map_finRange]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hcard_sum : ∑ k : Fin L.length,
      (subsetSumsUpTo d (Multiset.ofList (L[k.val]'k.isLt)) u).card =
      (L.map fun Y : List (Fin d → ℕ) ↦ (subsetSumsUpTo d (Multiset.ofList Y) u).card).sum := by
    rw [← list_sum_map_finRange]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hsub_sum : (L.map fun Y : List (Fin d → ℕ) ↦
        (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum + L.length =
      (L.map fun Y : List (Fin d → ℕ) ↦ (subsetSumsUpTo d (Multiset.ofList Y) u).card).sum := by
    clear hsub hne hlb hsum_eq hcard_sum hX hbound hL0
    induction L with
    | nil => simp
    | cons Y Ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hpos : 1 ≤ (subsetSumsUpTo d (Multiset.ofList Y) u).card :=
        card_subsetSumsUpTo_pos d _ u
      omega
  have hcard_le : (∑ k : Fin L.length,
      subsetSumsUpTo d (Multiset.ofList (L[k.val]'k.isLt)) u).card ≤
      (subsetSumsUpTo d X t).card := by rw [hsum_eq]; exact Finset.card_le_card hsub
  omega

/-- **Greedy chunking bound (`main.tex:680-687`)**: if `L` is a list of disjoint sub-multisets
of `X` with `u ≤ t` and `L.length * u ≤ C * t` (`C ≥ 1`), then
`∑_{Y ∈ L} (|S(Y, u)| - 1) ≤ 2 * C * |S(X, t)|`. -/
theorem sum_card_sub_one_chunked {d : ℕ} (X : Multiset (Fin d → ℕ)) (u t C : ℕ)
    (hC : 1 ≤ C) (hu : u ≤ t) (L : List (List (Fin d → ℕ)))
    (hX : (L.map Multiset.ofList).sum ≤ X)
    (hmul : L.length * u ≤ C * t) :
    (L.map fun Y : List (Fin d → ℕ) ↦ (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum ≤
      2 * C * (subsetSumsUpTo d X t).card := by
  by_cases hu0 : u = 0
  · subst hu0
    have h1 := sum_card_sub_one_chunk_le X 0 t L hX (by simp)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · set q := t / u
    have hq_pos : 1 ≤ q := Nat.div_pos hu (Nat.pos_of_ne_zero hu0)
    have hqu : q * u ≤ t := Nat.div_mul_le_self t u
    have hchunk_rec : ∀ n : ℕ, ∀ L' : List (List (Fin d → ℕ)),
        L'.length ≤ n * q →
        (L'.map Multiset.ofList).sum ≤ X →
        (L'.map fun Y : List (Fin d → ℕ) ↦
          (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum ≤
          n * (subsetSumsUpTo d X t).card := by
      intro n
      induction n with
      | zero =>
        intro L' hlen _
        have hnil : L' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hnil; simp
      | succ n ih =>
        intro L' hlen hX'
        have hsplit : L' = L'.take q ++ L'.drop q := (List.take_append_drop q L').symm
        have hlen_take : (L'.take q).length ≤ q := List.length_take_le q L'
        have hlen_drop : (L'.drop q).length ≤ n * q := by
          rw [List.length_drop]; rw [Nat.succ_mul] at hlen; omega
        have hX_split : ((L'.take q).map Multiset.ofList).sum +
            ((L'.drop q).map Multiset.ofList).sum =
            (L'.map Multiset.ofList).sum := by
          conv_rhs => rw [hsplit, List.map_append, List.sum_append]
        have h1 := sum_card_sub_one_chunk_le X u t (L'.take q)
          ((le_add_of_nonneg_right (Multiset.zero_le _)).trans (hX_split.le.trans hX'))
          ((Nat.mul_le_mul_right u hlen_take).trans hqu)
        have h2 := ih (L'.drop q) hlen_drop
          ((le_add_of_nonneg_left (Multiset.zero_le _)).trans (hX_split.le.trans hX'))
        have hsum_split : (L'.map fun Y : List (Fin d → ℕ) ↦
            (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum =
            ((L'.take q).map fun Y : List (Fin d → ℕ) ↦
              (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum +
            ((L'.drop q).map fun Y : List (Fin d → ℕ) ↦
              (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum := by
          conv_lhs => rw [hsplit, List.map_append, List.sum_append]
        rw [hsum_split, Nat.succ_mul]
        omega
    have hlen_le : L.length ≤ (2 * C) * q := by
      have ht_lt : t < (q + 1) * u := by
        have : t < q * u + u := Nat.lt_div_mul_add (a := t) (b := u) (Nat.pos_of_ne_zero hu0)
        nlinarith
      have h2qu : t < 2 * q * u := by nlinarith
      have h2 : C * t < C * (2 * q * u) := Nat.mul_lt_mul_of_pos_left h2qu (by omega)
      have h3 : L.length * u < ((2 * C) * q) * u := by nlinarith
      exact (Nat.lt_of_mul_lt_mul_right h3).le
    exact hchunk_rec (2 * C) L hlen_le hX

/-- Explicit constant for Lemma 4.6 (`subsetSum_time_prob`). -/
noncomputable def subsetSumCoreConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  167 * ((2 : ℝ) ^ d + 20 + 4 * C_conv + 2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4)

private theorem nodeCost_le_linear (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (K : ℕ) (hK : 8 ≤ K) (S_root n_root : ℕ)
    (hKlog : Real.log ((S_root : ℝ) + 1) ≤ ((K - 1 : ℕ) : ℝ))
    (X : List (Fin d → ℕ)) (t : ℕ)
    (hX_le : X.length ≤ n_root)
    (hS_le : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤ S_root)
    {tr : SubsetSumTrace d} (htr : tr ∈ (fastSubsetSumRec d C_conv K hK X t).support) :
    let Llog := Real.log (((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2) + 2
    let M := ((2 : ℝ) ^ d + 20 + 4 * C_conv +
        2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4) *
      (K : ℝ) ^ 20 * Llog ^ (2 * d + 3)
    tr.cost ≤
      ∑ ℓ ∈ Finset.range (tr.depth + 1),
        ((tr.levelInputs ℓ).map fun Y : List (Fin d → ℕ) ↦
          M * ((Y.length : ℝ) +
            ((subsetSumsUpTo d (Multiset.ofList Y) (iterSmallTarget K ℓ t)).card : ℝ) *
              ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
  dsimp only
  set Llog : ℝ := Real.log (((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2) + 2
  set M : ℝ := ((2 : ℝ) ^ d + 20 + 4 * C_conv +
      2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4) *
    (K : ℝ) ^ 20 * Llog ^ (2 * d + 3)
  have hlog_nn : 0 ≤ Real.log (((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2) :=
    Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) := by positivity
      linarith)
  have hLlog2 : 2 ≤ Llog := by dsimp only [Llog]; linarith
  have hLlog_pow1 : 1 ≤ Llog ^ (2 * d + 3) := one_le_pow₀ (by linarith)
  have hK20_1 : (1 : ℝ) ≤ (K : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K))
  have hlv_nn : 0 ≤ largeItemsLvConst d C_conv := largeItemsLvConst_nonneg d C_conv
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    linarith
  induction t using Nat.strong_induction_on generalizing X tr with
  | ind t ih =>
    by_cases hbase : X.length ≤ 1 ∨ t ≤ 1
    · rw [fastSubsetSumRec_base d C_conv K hK X t hbase] at htr
      by_cases hemp : X.isEmpty
      · simp only [hemp, ↓reduceIte, PMF.mem_support_pure_iff] at htr
        subst htr; simp
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at htr
        subst htr
        rw [Nat.zero_add, Finset.sum_range_one]
        simp only [↓reduceIte, List.map_singleton, List.sum_singleton, iterSmallTarget]
        set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
        have hbell := bellmanAlg_cost_le d (lvConvCost C_conv) X t
        have hXpos : 1 ≤ X.length := by
          cases X with
          | nil => simp at hemp
          | cons _ _ => simp
        have hSpos : 1 ≤ S.card := card_subsetSumsUpTo_pos d _ t
        have hXpow1 : (1 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) X.length]) hp_nn
        have hcost_lin : costProg (sumsetWeightOf (lvConvCost C_conv)) (bellmanAlg d X t) + 1 ≤
            ((2 : ℝ) ^ d + 3) * ((X.length : ℝ) +
              (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
          have h1 : (((S.card + 1) * X.length : ℕ) : ℝ) + 1 ≤
              ((2 : ℝ) ^ d + 3) * ((X.length : ℝ) + (S.card : ℝ)) := by
            rcases hbase with hX1 | ht1
            · have hXeq : X.length = 1 := by omega
              rw [hXeq]; push_cast
              have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
              nlinarith [show (1 : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hSpos]
            · have hS2d : S.card ≤ 2 ^ d :=
                (Finset.card_le_card ((subsetSumsUpTo_subset_box d _ t).trans
                  (box_mono ht1))).trans_eq (by simp [card_box])
              have hS2d_r : (S.card : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hS2d
              have hX1_r : (1 : ℝ) ≤ (X.length : ℝ) := by exact_mod_cast hXpos
              push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
          have h2 : (X.length : ℝ) + (S.card : ℝ) ≤
              (X.length : ℝ) + (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
            linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) S.card) hXpow1]
          have h3 : 0 ≤ (2 : ℝ) ^ d + 3 := by positivity
          linarith [mul_le_mul_of_nonneg_left h2 h3]
        have hM_ge : (2 : ℝ) ^ d + 3 ≤ M := by
          dsimp only [M]
          rw [mul_assoc]
          have h0 : (0 : ℝ) ≤ 4 * C_conv + 2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 := by
            exact add_nonneg (mul_nonneg (by norm_num) hC)
              (mul_nonneg (mul_nonneg (by norm_num) hlv_nn) (by positivity))
          have h1 : (2 : ℝ) ^ d + 3 ≤ (2 : ℝ) ^ d + 20 + 4 * C_conv +
              2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 := by linarith
          have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d + 20 + 4 * C_conv +
              2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
            linarith
          have h2 : 1 ≤ (K : ℝ) ^ 20 * Llog ^ (2 * d + 3) :=
            one_le_mul_of_one_le_of_one_le hK20_1 hLlog_pow1
          exact h1.trans (le_mul_of_one_le_right hbase_nn h2)
        have hQ_nn : (0 : ℝ) ≤ (X.length : ℝ) +
            (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by positivity
        exact hcost_lin.trans (mul_le_mul_of_nonneg_right hM_ge hQ_nn)
    · rw [fastSubsetSumRec_step d C_conv K hK X t hbase] at htr
      dsimp only at htr
      set X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
      set X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
      set t' := smallTarget K t
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htr
      obtain ⟨f, _, trs, htrs_supp, rfl⟩ := htr
      have ht'_lt : t' < t := by
        have := smallTarget_le_half_of_ge_four (t := t) (by omega : 4 ≤ K)
        omega
      set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
      have hSpos : 1 ≤ S.card := card_subsetSumsUpTo_pos d _ t
      have hXpow1 : (1 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) X.length]) hp_nn
      set D_ch := (trs.map (·.depth)).foldl max 0
      -- Apply IH to each child trace
      have hfor₂ := pmfList_support_forall₂
        (fun k : Fin K ↦ fastSubsetSumRec d C_conv K hK (partitionPart X_S f k) t')
        (fun k ctr ↦
          ctr.output ⊆ subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t' ∧
          (0 : Fin d → ℕ) ∈ ctr.output ∧
          (∀ ℓ, ctr.depth < ℓ → ctr.levelInputs ℓ = []) ∧
          ctr.cost ≤ ∑ ℓ ∈ Finset.range (ctr.depth + 1),
            ((ctr.levelInputs ℓ).map fun Y : List (Fin d → ℕ) ↦
              M * ((Y.length : ℝ) +
                ((subsetSumsUpTo d (Multiset.ofList Y) (iterSmallTarget K ℓ t')).card : ℝ) *
                  ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum)
        (List.finRange K)
        (fun k _ ctr hctr ↦ by
          have hinv := fastSubsetSumRec_support_inv d C_conv hC K hK (partitionPart X_S f k) t' hctr
          have hk_le_X : (partitionPart X_S f k : Multiset (Fin d → ℕ)) ≤
              (X : Multiset (Fin d → ℕ)) := by
            have h1 : (partitionPart X_S f k : Multiset (Fin d → ℕ)) ≤
                (X_S : Multiset (Fin d → ℕ)) := by
              rw [← sum_multiset_partitionPart X_S f]
              exact Finset.single_le_sum (f := fun j ↦ Multiset.ofList (partitionPart X_S f j))
                (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ k)
            exact h1.trans (Multiset.coe_le.2 List.filter_sublist.subperm)
          have hk_len : (partitionPart X_S f k).length ≤ n_root :=
            (Multiset.card_le_card hk_le_X).trans hX_le
          have hk_S : (subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t').card ≤
              S_root :=
            (Finset.card_le_card ((subsetSumsUpTo_mono hk_le_X).trans
              (subsetSumsUpTo_mono_target ht'_lt.le))).trans hS_le
          exact ⟨hinv.1, hinv.2.1, hinv.2.2.2.1,
            ih t' ht'_lt (partitionPart X_S f k) hk_len hk_S hctr⟩)
        trs htrs_supp
      -- Lift each child's sum from `range (ctr.depth + 1)` to `range (D_ch + 1)`
      have hchild_sum : (trs.map (·.cost)).sum ≤
          ∑ ℓ ∈ Finset.range (D_ch + 1),
            ((trs.flatMap (·.levelInputs ℓ)).map fun Y : List (Fin d → ℕ) ↦
              M * ((Y.length : ℝ) +
                ((subsetSumsUpTo d (Multiset.ofList Y)
                    (iterSmallTarget K (ℓ + 1) t)).card : ℝ) *
                  ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
        have hlift : ∀ ctr ∈ trs, ctr.cost ≤
            ∑ ℓ ∈ Finset.range (D_ch + 1),
              ((ctr.levelInputs ℓ).map fun Y : List (Fin d → ℕ) ↦
                M * ((Y.length : ℝ) +
                  ((subsetSumsUpTo d (Multiset.ofList Y)
                      (iterSmallTarget K (ℓ + 1) t)).card : ℝ) *
                    ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
          intro ctr hctr
          obtain ⟨_, _, _, _, hnil_above, hcost_ctr⟩ := forall₂_mem_right hfor₂ hctr
          have hd_le : ctr.depth ≤ D_ch :=
            ((foldl_max_le_iff (trs.map (·.depth)) 0 D_ch).1 le_rfl).2 ctr.depth
              (List.mem_map.2 ⟨ctr, hctr, rfl⟩)
          refine hcost_ctr.trans_eq
            (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd_le 1)) fun ℓ _ hnot ↦ ?_)
          rw [Finset.mem_range] at hnot
          rw [hnil_above ℓ (by omega)]; simp
        let w : SubsetSumTrace d → ℝ := fun ctr ↦
          ∑ ℓ ∈ Finset.range (D_ch + 1),
            ((ctr.levelInputs ℓ).map fun Y : List (Fin d → ℕ) ↦
              M * ((Y.length : ℝ) +
                ((subsetSumsUpTo d (Multiset.ofList Y)
                    (iterSmallTarget K (ℓ + 1) t)).card : ℝ) *
                  ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum
        have hsum_trs : ∀ l : List (SubsetSumTrace d),
            (∀ ctr ∈ l, ctr.cost ≤ w ctr) → (l.map (·.cost)).sum ≤ (l.map w).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons c cs ihs =>
            intro h
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (h c (List.mem_cons_self ..))
              (ihs fun x hx ↦ h x (List.mem_cons_of_mem c hx))
        have hswap : ∀ l : List (SubsetSumTrace d),
            (l.map w).sum =
              ∑ ℓ ∈ Finset.range (D_ch + 1),
                ((l.flatMap (·.levelInputs ℓ)).map fun Y : List (Fin d → ℕ) ↦
                  M * ((Y.length : ℝ) +
                    ((subsetSumsUpTo d (Multiset.ofList Y)
                        (iterSmallTarget K (ℓ + 1) t)).card : ℝ) *
                      ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
          intro l
          induction l with
          | nil => simp
          | cons c cs ihs =>
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append, Finset.sum_add_distrib, w, ihs]
        exact (hsum_trs trs hlift).trans_eq (hswap trs)
      -- Bound this node's own cost (`≤ M * (|X| + |S| * (|X| + 1)^{1 - 1/(d+1)})`)
      have hconv_sum_sub : (lvConvFold C_conv (trs.map (·.output))).1 ⊆
          ∑ k : Fin K, subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d → ℕ)) t' := by
        rw [lvConvFold_fst, ← list_sum_map_finRange]
        refine list_sum_forall₂_subset ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact hfor₂.flip.imp fun _ _ h ↦ h.1
      have hcard_sum : ((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) ≤
        3 * (S.card : ℝ) := by
        have h1 : (lvConvFold C_conv (trs.map (·.output))).1.card ≤
            (∑ k : Fin K, subsetSumsUpTo d (partitionPart X_S f k : Multiset (Fin d →
              ℕ)) t').card :=
          Finset.card_le_card hconv_sum_sub
        have hXS_eq : (∑ k : Fin K, (partitionPart X_S f k : Multiset (Fin d → ℕ))) =
            (X_S : Multiset (Fin d → ℕ)) := sum_multiset_partitionPart X_S f
        have hXS_S : (subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card ≤ S.card :=
          Finset.card_le_card (subsetSumsUpTo_mono (Multiset.coe_le.2 List.filter_sublist.subperm))
        have hKlog_XS : Real.log ((subsetSumsUpTo d
            (∑ k : Fin K, (partitionPart X_S f k : Multiset (Fin d → ℕ))) t).card : ℝ) ≤
            ((K - 1 : ℕ) : ℝ) := by
          rw [hXS_eq]
          have hle1 : ((subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) ≤
              (S_root : ℝ) + 1 := by
            have := Nat.cast_le (α := ℝ).2 (hXS_S.trans hS_le); linarith
          exact (Real.log_le_log (Nat.cast_pos.2 (card_subsetSumsUpTo_pos ..)) hle1).trans hKlog
        have hsubm := card_sum_small_subsetSums_le_exp_mul (by omega : 2 ≤ K)
          (fun k : Fin K ↦ (partitionPart X_S f k : Multiset (Fin d → ℕ))) t hKlog_XS
        rw [hXS_eq] at hsubm
        have hexp3 : Real.exp 1 ≤ 3 := real_exp_one_le_three_core
        calc
          ((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ)
            ≤ ((∑ k : Fin K, subsetSumsUpTo d
                (partitionPart X_S f k : Multiset (Fin d → ℕ)) t').card : ℝ) := Nat.cast_le.2 h1
          _ ≤ Real.exp 1 * ((subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) := hsubm
          _ ≤ 3 * (S.card : ℝ) :=
              mul_le_mul hexp3 (Nat.cast_le.2 hXS_S) (Nat.cast_nonneg _) (by norm_num)
      have hconv_cost : (lvConvFold C_conv (trs.map (·.output))).2 ≤
          4 * C_conv * (K : ℝ) * (S.card : ℝ) * Llog := by
        have h0_all : ∀ Z ∈ trs.map (·.output), (0 : Fin d → ℕ) ∈ Z := by
          intro Z hZ
          obtain ⟨ctr, hctr, rfl⟩ := List.mem_map.1 hZ
          obtain ⟨_, _, _, h0c, _, _⟩ := forall₂_mem_right hfor₂ hctr
          exact h0c
        have h1 := lvConvFold_snd_le hC (trs.map (·.output)) h0_all
        rw [List.length_map, ← hfor₂.length_eq, List.length_finRange, ← lvConvFold_fst C_conv] at h1
        have hcard4 : ((((lvConvFold C_conv (trs.map (·.output))).1.card + 1 : ℕ) : ℝ)) ≤
            4 * (S.card : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hSpos]
        have hlog_le : Real.log (((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) + 2) ≤
            Llog := by
          have h3s : ((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) + 2 ≤
              3 * (((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2) := by
            have hS_r : (S.card : ℝ) ≤ (S_root : ℝ) := Nat.cast_le.2 hS_le
            have hn1 : (1 : ℝ) ≤ (n_root : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n_root]
            nlinarith
          have hlog3 : Real.log 3 ≤ 2 := by
            have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
          calc
            Real.log (((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) + 2)
              ≤ Real.log (3 * (((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2)) :=
                  Real.log_le_log (by positivity) h3s
            _ = Real.log 3 + Real.log (((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2) :=
                  Real.log_mul (by norm_num) (by positivity)
            _ ≤ Llog := by dsimp only [Llog]; linarith
        refine h1.trans ?_
        have hlog_nn' : 0 ≤ Real.log (((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) + 2) :=
          Real.log_nonneg (by
            have h0 : (0 : ℝ) ≤ ((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) :=
              Nat.cast_nonneg _
            linarith)
        calc
          (K : ℝ) * C_conv * ((((lvConvFold C_conv (trs.map (·.output))).1.card + 1 : ℕ) : ℝ)) *
              Real.log (((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) + 2)
            ≤ (K : ℝ) * C_conv * (4 * (S.card : ℝ)) * Llog :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcard4 (by positivity)) hlog_le hlog_nn'
                (by positivity)
          _ = 4 * C_conv * (K : ℝ) * (S.card : ℝ) * Llog := by ring
      have hlarge_cost : (largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L
            ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t).2 ≤
          2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20 *
            ((X.length : ℝ) +
              (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
            Llog ^ (2 * d + 3) := by
        have hlv := (largeItems_lv_theorem d C_conv hC (1 / (K : ℝ) ^ 5) (by positivity) X_L
          ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t Finset.inter_subset_right
          (large_items_filter_spec (by omega) X t)).2
        set Z' := (((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) +
          subsetSumsUpTo d (X_L : Multiset (Fin d → ℕ)) t) ∩ box d t
        have hZ'_sub : Z' ⊆ S := by
          intro z hz
          obtain ⟨hadd, hbox⟩ := Finset.mem_inter.1 hz
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hadd
          have huS : u ∈ subsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t :=
            (Finset.inter_subset_inter_right hconv_sum_sub).trans
              (sum_subsetSumsUpTo_partitionPart_subset X_S f t' t) hu
          refine mem_subsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.1 hbox⟩
          refine subsetSums_mono (filter_disjoint_add_le X (t / K ^ 5) t) ?_
          rw [subsetSums_add]
          exact Finset.add_mem_add (mem_subsetSumsUpTo_iff.1 huS).1 (mem_subsetSumsUpTo_iff.1 hv).1
        have hZ'_card : Z'.card ≤ S.card := Finset.card_le_card hZ'_sub
        have hXL_len : X_L.length ≤ X.length := List.length_filter_le _ _
        have hceil_eq : ((⌈(d : ℝ) / (1 / (K : ℝ) ^ 5)⌉₊ : ℝ) + 1) ^ 4 ≤
            ((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20 := by
          have hdiv : (d : ℝ) / (1 / (K : ℝ) ^ 5) = ((d * K ^ 5 : ℕ) : ℝ) := by
            push_cast; field_simp
          rw [hdiv, Nat.ceil_natCast]
          push_cast
          have hbase_le : (d : ℝ) * (K : ℝ) ^ 5 + 1 ≤ ((d : ℝ) + 1) * (K : ℝ) ^ 5 := by
            have hK5 : (1 : ℝ) ≤ (K : ℝ) ^ 5 :=
              one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K))
            nlinarith
          calc
            ((d : ℝ) * (K : ℝ) ^ 5 + 1) ^ 4
              ≤ (((d : ℝ) + 1) * (K : ℝ) ^ 5) ^ 4 :=
                  pow_le_pow_left₀ (by positivity) hbase_le 4
            _ = ((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20 := by rw [mul_pow, ← pow_mul]
        have hbody_le : (X_L.length : ℝ) + ((Z'.card : ℝ) + 1) *
              ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
            2 * ((X.length : ℝ) +
              (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
          have h1 : (X_L.length : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hXL_len
          have h2 : (Z'.card : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by
            have := Nat.cast_le (α := ℝ).2 hZ'_card
            have := Nat.cast_le (α := ℝ).2 hSpos
            push_cast at this; linarith
          have h3 : ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) hp_nn
          have hmul := mul_le_mul h2 h3 (by positivity) (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) X.length]
        have hlog_lv_nn : 0 ≤ Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1 := by
          have harg1 : (1 : ℝ) ≤ ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2 := by
            have : (0 : ℝ) ≤ ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) := by positivity
            linarith
          linarith [Real.log_nonneg harg1]
        have hlog_lv : (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^
              (2 * d + 3) ≤ Llog ^ (2 * d + 3) := by
          refine pow_le_pow_left₀ hlog_lv_nn ?_ _
          have hprod : ((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2 ≤
              ((S_root : ℝ) + 1) * ((n_root : ℝ) + 1) + 2 := by
            have h1 : (Z'.card : ℝ) + 1 ≤ (S_root : ℝ) + 1 := by
              have := Nat.cast_le (α := ℝ).2 (hZ'_card.trans hS_le); linarith
            have h2 : (X_L.length : ℝ) + 1 ≤ (n_root : ℝ) + 1 := by
              have := Nat.cast_le (α := ℝ).2 (hXL_len.trans hX_le); linarith
            linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
          have hll := Real.log_le_log (by positivity) hprod
          dsimp only [Llog]; linarith
        refine hlv.trans ?_
        have hleft_nn : 0 ≤ largeItemsLvConst d C_conv * (((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20) *
            (2 * ((X.length : ℝ) +
              (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) :=
          mul_nonneg (mul_nonneg hlv_nn (by positivity)) (by positivity)
        have hmid_nn : 0 ≤ largeItemsLvConst d C_conv * (((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20) :=
          mul_nonneg hlv_nn (by positivity)
        calc
          largeItemsLvConst d C_conv * (((⌈(d : ℝ) / (1 / (K : ℝ) ^ 5)⌉₊ : ℝ) + 1) ^ 4) *
              ((X_L.length : ℝ) + ((Z'.card : ℝ) + 1) *
                ((X_L.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
              (Real.log (((Z'.card : ℝ) + 1) * ((X_L.length : ℝ) + 1) + 2) + 1) ^ (2 * d + 3)
            ≤ largeItemsLvConst d C_conv * (((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20) *
                (2 * ((X.length : ℝ) +
                  (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) *
                Llog ^ (2 * d + 3) :=
              mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hceil_eq hlv_nn) hbody_le
                  (by positivity) hmid_nn)
                hlog_lv (pow_nonneg hlog_lv_nn _) hleft_nn
          _ = 2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 * (K : ℝ) ^ 20 *
                ((X.length : ℝ) +
                  (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
                Llog ^ (2 * d + 3) := by ring
      -- Combine own cost ≤ `M * (|X| + |S| * (|X| + 1)^{1 - 1/(d+1)})`
      set Q_self : ℝ := (X.length : ℝ) +
        (S.card : ℝ) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))
      have hQ_nn : 0 ≤ Q_self := by dsimp only [Q_self]; positivity
      have hKLpow1 : (1 : ℝ) ≤ (K : ℝ) ^ 20 * Llog ^ (2 * d + 3) :=
        one_le_mul_of_one_le_of_one_le hK20_1 hLlog_pow1
      have hKLpow_nn : (0 : ℝ) ≤ (K : ℝ) ^ 20 * Llog ^ (2 * d + 3) := by linarith
      have hS_le_Q : (S.card : ℝ) ≤ Q_self := by
        dsimp only [Q_self]
        linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) S.card) hXpow1,
          Nat.cast_nonneg (α := ℝ) X.length]
      have hX_le_Q : (X.length : ℝ) ≤ Q_self := by
        dsimp only [Q_self]; linarith [show (0 : ℝ) ≤ (S.card : ℝ) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity]
      have hK_le_K20 : (K : ℝ) ≤ (K : ℝ) ^ 20 := by
        have h1 : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 20 :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ K)) (by omega)
        simpa using h1
      have hLlog_le_pow : Llog ≤ Llog ^ (2 * d + 3) := by
        have h1 : Llog ^ 1 ≤ Llog ^ (2 * d + 3) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        simpa using h1
      have hKL_ge : (K : ℝ) * Llog ≤ (K : ℝ) ^ 20 * Llog ^ (2 * d + 3) :=
        mul_le_mul hK_le_K20 hLlog_le_pow (by linarith) (by positivity)
      have hown : ((X.length + K + 1 : ℕ) : ℝ) +
            (lvConvFold C_conv (trs.map (·.output))).2 +
            (((lvConvFold C_conv (trs.map (·.output))).1.card + 1 : ℕ) : ℝ) +
            (largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L
              ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t).2 ≤
          M * Q_self := by
        have h1 : ((X.length + K + 1 : ℕ) : ℝ) ≤
            (3 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self := by
          push_cast
          have hS1 : (1 : ℝ) ≤ Q_self := by
            have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
            linarith
          have h1a : (X.length : ℝ) ≤ ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3)) * Q_self :=
            hX_le_Q.trans (le_mul_of_one_le_left hQ_nn hKLpow1)
          have hK_le_KL : (K : ℝ) ≤ (K : ℝ) ^ 20 * Llog ^ (2 * d + 3) :=
            hK_le_K20.trans (le_mul_of_one_le_right (by positivity) hLlog_pow1)
          have h1b : (K : ℝ) + 1 ≤ 2 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3)) * Q_self :=
            (show (K : ℝ) + 1 ≤ 2 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3)) by linarith).trans
              (le_mul_of_one_le_right (mul_nonneg (by norm_num) hKLpow_nn) hS1)
          linarith
        have h2 : (((lvConvFold C_conv (trs.map (·.output))).1.card + 1 : ℕ) : ℝ) ≤
            (4 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self := by
          push_cast
          have h2a : ((lvConvFold C_conv (trs.map (·.output))).1.card : ℝ) + 1 ≤ 4 * Q_self := by
            have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
            linarith
          have h2b : 4 * Q_self ≤ (4 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ_nn hKLpow1) (by norm_num)
          exact h2a.trans h2b
        have h3 : (lvConvFold C_conv (trs.map (·.output))).2 ≤
            (4 * C_conv * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self := by
          refine hconv_cost.trans ?_
          calc
            4 * C_conv * (K : ℝ) * (S.card : ℝ) * Llog
              = 4 * C_conv * ((K : ℝ) * Llog) * (S.card : ℝ) := by ring
            _ ≤ 4 * C_conv * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3)) * Q_self :=
                mul_le_mul (mul_le_mul_of_nonneg_left hKL_ge (by positivity)) hS_le_Q
                  (Nat.cast_nonneg _) (mul_nonneg (by positivity) hKLpow_nn)
        have h4 : (largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L
              ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t).2 ≤
            (2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 *
              ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self := by
          refine hlarge_cost.trans_eq ?_
          dsimp only [Q_self]; ring
        have hsum_coeff :
            (3 + 4 + 4 * C_conv + 2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4) *
              ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3)) ≤ M := by
          dsimp only [M]
          rw [mul_assoc ((2 : ℝ) ^ d + 20 + 4 * C_conv +
            2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4)]
          refine mul_le_mul_of_nonneg_right ?_ hKLpow_nn
          have : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
          linarith
        have hsum4 := add_le_add (add_le_add (add_le_add h1 h3) h2) h4
        have htot_eq : (3 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self +
            (4 * C_conv * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self +
            (4 * ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self +
            (2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4 *
              ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self =
            ((3 + 4 + 4 * C_conv + 2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4) *
              ((K : ℝ) ^ 20 * Llog ^ (2 * d + 3))) * Q_self := by ring
        exact (hsum4.trans_eq htot_eq).trans (mul_le_mul_of_nonneg_right hsum_coeff hQ_nn)
      dsimp only
      rw [show 1 + D_ch + 1 = (D_ch + 1) + 1 by omega, Finset.sum_range_succ']
      simp only [List.map_singleton, List.sum_singleton, iterSmallTarget]
      have hcomb := add_le_add hown hchild_sum
      have hrew : ((X.length + K + 1 : ℕ) : ℝ) + (trs.map (·.cost)).sum +
          (lvConvFold C_conv (trs.map (·.output))).2 +
          (((lvConvFold C_conv (trs.map (·.output))).1.card + 1 : ℕ) : ℝ) +
          (largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L
            ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t).2 =
          (((X.length + K + 1 : ℕ) : ℝ) +
            (lvConvFold C_conv (trs.map (·.output))).2 +
            (((lvConvFold C_conv (trs.map (·.output))).1.card + 1 : ℕ) : ℝ) +
            (largeItemsLvExec d C_conv (1 / (K : ℝ) ^ 5) X_L
              ((lvConvFold C_conv (trs.map (·.output))).1 ∩ box d t) t).2) +
          (trs.map (·.cost)).sum := by ring
      rw [hrew, add_comm (M * Q_self)] at *
      exact hcomb

/-- **Deterministic running-time bound conditioned on depth `≤ D ≤ 4 * K`**:
every trace `tr ∈ (fastSubsetSumRec d C_conv K hK X t).support` with `tr.depth ≤ D ≤ 4 * K`
and `log(|S(X, t)| + 1) ≤ K - 1` has cost
`≤ subsetSumCoreConst d C_conv * (D + 1) * K^20 * (|X| + (|S| + 1) * (|X| + 1)^(1 - 1/(d+1))) *`
`(log((|S| + 1)(|X| + 1) + 2) + 2)^(2d + 3)`. -/
theorem fastSubsetSumRec_cost_det_bound (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (K : ℕ) (hK : 8 ≤ K) (X : List (Fin d → ℕ)) (t D : ℕ)
    (hDK : D ≤ 4 * K)
    (hKlog : Real.log (((subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card : ℝ) + 1) ≤
      ((K - 1 : ℕ) : ℝ))
    {tr : SubsetSumTrace d} (htr : tr ∈ (fastSubsetSumRec d C_conv K hK X t).support)
    (hdep : tr.depth ≤ D) :
    let S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    tr.cost ≤ subsetSumCoreConst d C_conv * ((D : ℝ) + 1) * (K : ℝ) ^ 20 *
      ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
      (Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) + 2) ^ (2 * d + 3) := by
  dsimp only
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set Llog : ℝ := Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) + 2
  set M : ℝ := ((2 : ℝ) ^ d + 20 + 4 * C_conv +
      2 * largeItemsLvConst d C_conv * ((d : ℝ) + 1) ^ 4) *
    (K : ℝ) ^ 20 * Llog ^ (2 * d + 3)
  have hinv := fastSubsetSumRec_support_inv d C_conv hC K hK X t htr
  have hlin := nodeCost_le_linear d C_conv hC K hK S.card X.length hKlog X t le_rfl le_rfl htr
  dsimp only at hlin
  have hM_nn : 0 ≤ M := by
    dsimp only [M, Llog]
    have hlv_nn : 0 ≤ largeItemsLvConst d C_conv := largeItemsLvConst_nonneg d C_conv
    have hlog_nn : 0 ≤ Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) :=
      Real.log_nonneg (by
        have : (0 : ℝ) ≤ ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) := by positivity
        linarith)
    positivity
  have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    linarith
  have hp_le1 : 1 - 1 / ((d : ℝ) + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
    linarith
  -- Bound each level `ℓ ≤ tr.depth`
  have hlevel : ∀ ℓ ∈ Finset.range (tr.depth + 1),
      ((tr.levelInputs ℓ).map fun Y : List (Fin d → ℕ) ↦
        M * ((Y.length : ℝ) +
          ((subsetSumsUpTo d (Multiset.ofList Y) (iterSmallTarget K ℓ t)).card : ℝ) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum ≤
      167 * M * ((X.length : ℝ) +
        ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    set L := tr.levelInputs ℓ
    set u := iterSmallTarget K ℓ t
    have hL_len_K : L.length ≤ K ^ ℓ := hinv.2.2.2.2.1 ℓ
    have hL_nonemp : ∀ Y ∈ L, 1 ≤ Y.length := hinv.2.2.2.2.2.1 ℓ
    have hL_sub_X : (L.map Multiset.ofList).sum ≤
        (X : Multiset (Fin d → ℕ)) := hinv.2.2.2.2.2.2 ℓ
    have hL_sum_len : (L.map List.length).sum ≤ X.length := by
      have h1 := Multiset.card_le_card hL_sub_X
      have hcard_eq : ((L.map Multiset.ofList).sum).card =
          (L.map List.length).sum := by
        clear h1 hL_sub_X hL_nonemp hL_len_K
        induction L with
        | nil => simp
        | cons Y Ys ih => simp [ih]
      rwa [hcard_eq, Multiset.coe_card] at h1
    have hL_mul : L.length * u ≤ 81 * t := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have h1 : ((L.length * u : ℕ) : ℝ) ≤ ((K ^ ℓ * u : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right u hL_len_K
      have h2 := iterSmallTarget_mul_pow_le K (by omega) ℓ t
      have h3 : (((K : ℝ) + 1) / (K : ℝ)) ^ ℓ ≤ Real.exp 4 := by
        have hbase : ((K : ℝ) + 1) / (K : ℝ) ≤ Real.exp (1 / (K : ℝ)) := by
          have := Real.add_one_le_exp (1 / (K : ℝ))
          have hrew : ((K : ℝ) + 1) / (K : ℝ) = 1 / (K : ℝ) + 1 := by field_simp; ring
          linarith
        have hp := pow_le_pow_left₀ (by positivity) hbase ℓ
        rw [← Real.exp_nat_mul] at hp
        refine hp.trans (Real.exp_le_exp.2 ?_)
        have hℓK : (ℓ : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 4 * K)
        have hrew : (ℓ : ℝ) * (1 / (K : ℝ)) = (ℓ : ℝ) / (K : ℝ) := by ring
        rw [hrew, div_le_iff₀ hKpos]; exact hℓK
      have hexp81 : Real.exp 4 ≤ 81 := by
        have h1 : Real.exp 1 ≤ 3 := real_exp_one_le_three_core
        have h4 : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
        rw [← Real.exp_nat_mul, mul_one] at h4
        norm_num at h4; exact h4
      have hreal : ((L.length * u : ℕ) : ℝ) ≤ ((81 * t : ℕ) : ℝ) := by
        have hle := h1.trans (h2.trans (mul_le_mul_of_nonneg_right (h3.trans hexp81)
          (Nat.cast_nonneg _)))
        simpa [Nat.cast_mul] using hle
      exact_mod_cast hreal
    have hchunk := sum_card_sub_one_chunked (X : Multiset (Fin d → ℕ)) u t 81 (by omega)
      (iterSmallTarget_le K (by omega) ℓ t) L hL_sub_X hL_mul
    -- For each `Y ∈ L`, split `|S(Y, u)| = (|S(Y, u)| - 1) + 1`!
    have hitem_le : ∀ Y ∈ L,
        M * ((Y.length : ℝ) +
          ((subsetSumsUpTo d (Multiset.ofList Y) u).card : ℝ) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) ≤
        M * (3 * (Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) u).card - 1 : ℕ) : ℝ) *
            ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
      intro Y hY
      refine mul_le_mul_of_nonneg_left ?_ hM_nn
      have hY1 : 1 ≤ Y.length := hL_nonemp Y hY
      have hY_le_X : Y.length ≤ X.length :=
        (List.le_sum_of_mem (List.mem_map.2 ⟨Y, hY, rfl⟩)).trans hL_sum_len
      have hYpow_le_lin : ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤ 2 * (Y.length : ℝ) := by
        have h1 : ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
            ((Y.length : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) Y.length]) hp_le1
        rw [Real.rpow_one] at h1
        have hY1_r : (1 : ℝ) ≤ (Y.length : ℝ) := by exact_mod_cast hY1
        linarith
      have hYpow_le_X : ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
        Real.rpow_le_rpow (by positivity) (by
          have : (Y.length : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hY_le_X; linarith) hp_nn
      have hSposY : 1 ≤ (subsetSumsUpTo d (Multiset.ofList Y) u).card :=
        card_subsetSumsUpTo_pos d _ u
      have hsplitS : ((subsetSumsUpTo d (Multiset.ofList Y) u).card : ℝ) =
          (((subsetSumsUpTo d (Multiset.ofList Y) u).card - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hSposY, Nat.cast_one]; ring
      rw [hsplitS, add_mul, one_mul]
      have hmul := mul_le_mul_of_nonneg_left hYpow_le_X
        (Nat.cast_nonneg (α := ℝ) ((subsetSumsUpTo d (Multiset.ofList Y) u).card - 1))
      linarith
    have hsum_le_gen : ∀ L' : List (List (Fin d → ℕ)),
        (∀ Y ∈ L',
          M * ((Y.length : ℝ) +
            ((subsetSumsUpTo d (Multiset.ofList Y) u).card : ℝ) *
              ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) ≤
          M * (3 * (Y.length : ℝ) +
            (((subsetSumsUpTo d (Multiset.ofList Y) u).card - 1 : ℕ) : ℝ) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) →
        (L'.map fun Y : List (Fin d → ℕ) ↦
          M * ((Y.length : ℝ) +
            ((subsetSumsUpTo d (Multiset.ofList Y) u).card : ℝ) *
              ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum ≤
        M * (3 * ((L'.map List.length).sum : ℝ) +
          (((L'.map fun Y : List (Fin d → ℕ) ↦
              (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum : ℕ) : ℝ) *
            ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
      intro L'
      induction L' with
      | nil => intro _; simp
      | cons Y Ys ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have h1 := h Y (List.mem_cons_self ..)
        have h2 := ih fun W hW ↦ h W (List.mem_cons_of_mem Y hW)
        linarith
    have hsum_le := hsum_le_gen L hitem_le
    refine hsum_le.trans ?_
    have h3X : 3 * ((L.map List.length).sum : ℝ) ≤ 3 * (X.length : ℝ) := by
      have : ((L.map List.length).sum : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hL_sum_len
      linarith
    have h162S : (((L.map fun Y : List (Fin d → ℕ) ↦
          (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum : ℕ) : ℝ) ≤
        162 * ((S.card : ℝ) + 1) := by
      have h1 : (((L.map fun Y : List (Fin d → ℕ) ↦
            (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum : ℕ) : ℝ) ≤
          162 * (S.card : ℝ) := by exact_mod_cast hchunk
      linarith
    have hcomb : 3 * ((L.map List.length).sum : ℝ) +
        (((L.map fun Y : List (Fin d → ℕ) ↦
            (subsetSumsUpTo d (Multiset.ofList Y) u).card - 1).sum : ℕ) : ℝ) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
        167 * ((X.length : ℝ) +
          ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
      have hmul := mul_le_mul_of_nonneg_right h162S
        (show (0 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) X.length,
        show (0 : ℝ) ≤ ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity]
    have hMcomb := mul_le_mul_of_nonneg_left hcomb hM_nn
    linarith [show M * (167 * ((X.length : ℝ) +
      ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) =
      167 * M * ((X.length : ℝ) +
        ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) by ring]
  have hsum_levels : ∑ ℓ ∈ Finset.range (tr.depth + 1),
      ((tr.levelInputs ℓ).map fun Y : List (Fin d → ℕ) ↦
        M * ((Y.length : ℝ) +
          ((subsetSumsUpTo d (Multiset.ofList Y) (iterSmallTarget K ℓ t)).card : ℝ) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum ≤
      ((D : ℝ) + 1) * (167 * M * ((X.length : ℝ) +
        ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
    calc
      ∑ ℓ ∈ Finset.range (tr.depth + 1), _
        ≤ ∑ _ℓ ∈ Finset.range (tr.depth + 1),
            167 * M * ((X.length : ℝ) +
              ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) :=
          Finset.sum_le_sum hlevel
      _ = ((tr.depth + 1 : ℕ) : ℝ) * (167 * M * ((X.length : ℝ) +
            ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((D : ℝ) + 1) * (167 * M * ((X.length : ℝ) +
            ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; linarith [Nat.cast_le (α := ℝ).2 hdep]
  refine hlin.trans (hsum_levels.trans_eq ?_)
  dsimp only [M, Llog, subsetSumCoreConst]
  ring

/-- Explicit combined constant for Lemma 4.6 (`subsetSum_time_prob`) and Section 4.4. -/
noncomputable def subsetSumTimeConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  402 * subsetSumCoreConst d C_conv * (110 : ℝ) ^ 20 * (2 : ℝ) ^ (2 * d + 3)

/-- Nonnegativity of `subsetSumTimeConst`. -/
theorem subsetSumTimeConst_nonneg (d : ℕ) {C_conv : ℝ} (hC : 0 ≤ C_conv) :
    0 ≤ subsetSumTimeConst d C_conv := by
  have hcore : 0 ≤ subsetSumCoreConst d C_conv := by
    unfold subsetSumCoreConst
    have := largeItemsLvConst_nonneg d C_conv; positivity
  rw [subsetSumTimeConst]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcore) (pow_nonneg (by norm_num) 20))
    (pow_nonneg (by norm_num) _)

/-- **Lemma 4.6 (`lem:subset-sum-time`, `main.tex:660-689`) & Joint High-Probability Guarantee**:
Given `X : List (Fin d → ℕ)` and `s ≥ |S(X, t)|`, Algorithm 3 (`fastSubsetSumPMF`) simultaneously
computes `S(X, t)` exactly AND runs in time
`O((|X| + (|S(X, t)| + 1) * (|X| + 1)^(1 - 1/(d+1))) *`
`(log(max s |X| + 2) + log(d + 2) + 1)^(2d + 24))`
with probability at least `1 - 1 / (max s |X| + 2)^40`. -/
theorem subsetSum_time_prob (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (X : List (Fin d → ℕ)) (t s : ℕ)
    (hs : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤ s) :
    let p := fastSubsetSumPMF d C_conv X t s
    let S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    let M : ℝ := (max s X.length : ℝ) + 2
    let L : ℝ := Real.log M + Real.log ((d : ℝ) + 2) + 1
    1 - 1 / M ^ 40 ≤
      (p.toOuterMeasure {tr |
        tr.output = S ∧
        tr.cost ≤ subsetSumTimeConst d C_conv *
          ((X.length : ℝ) + ((S.card : ℝ) + 1) *
            ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          L ^ (2 * d + 24)}).toReal := by
  dsimp only
  set p := fastSubsetSumPMF d C_conv X t s
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set K := subsetSumK d X.length s
  set M : ℝ := (max s X.length : ℝ) + 2
  set L : ℝ := Real.log M + Real.log ((d : ℝ) + 2) + 1
  have hM2 : (2 : ℝ) ≤ M := by
    have hnn : (0 : ℝ) ≤ max (s : ℝ) (X.length : ℝ) :=
      le_trans (Nat.cast_nonneg s) (le_max_left _ _)
    dsimp only [M]; linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlogd_nn : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hcorr := (subsetSum_correctness_prob d C_conv hC X t s hs).2
  have hp_eq : p = fastSubsetSumRec d C_conv K (subsetSumK_ge_eight d X.length s) X t :=
    fastSubsetSumPMF_eq d C_conv X t s
  refine hcorr.trans (toOuterMeasure_toReal_mono_on_support p fun tr htr ⟨hout, hdep_r⟩ ↦ ?_)
  rw [hp_eq] at htr
  refine ⟨hout, ?_⟩
  set D := ⌊400 * Real.log M⌋₊
  have hdep : tr.depth ≤ D := Nat.le_floor hdep_r
  have hK_ge : 100 * Real.log M + Real.log ((d : ℝ) + 2) + 8 ≤ (K : ℝ) :=
    subsetSumK_ge_log d X.length s
  have hDK : D ≤ 4 * K := by
    have hD_r : (D : ℝ) ≤ 400 * Real.log M := Nat.floor_le (by positivity)
    have h4K : (D : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4K
  have hS_le_max : (S.card : ℝ) ≤ max (s : ℝ) (X.length : ℝ) :=
    (Nat.cast_le.2 hs).trans (le_max_left _ _)
  have hX_le_max : (X.length : ℝ) ≤ max (s : ℝ) (X.length : ℝ) := le_max_right _ _
  have hKlog : Real.log ((S.card : ℝ) + 1) ≤ ((K - 1 : ℕ) : ℝ) := by
    have h1 : (S.card : ℝ) + 1 ≤ M := by dsimp only [M]; linarith
    have h2 : Real.log ((S.card : ℝ) + 1) ≤ Real.log M :=
      Real.log_le_log (by positivity) h1
    rw [Nat.cast_sub (by have := subsetSumK_ge_eight d X.length s; omega), Nat.cast_one]
    linarith
  have hdet := fastSubsetSumRec_cost_det_bound d C_conv hC K (subsetSumK_ge_eight d X.length s)
    X t D hDK hKlog htr hdep
  dsimp only at hdet
  refine hdet.trans ?_
  have hK_le : (K : ℝ) ≤ 110 * L := subsetSumK_le_linear d X.length s
  have hD1_le : (D : ℝ) + 1 ≤ 402 * L := by
    have hD_r : (D : ℝ) ≤ 400 * Real.log M := Nat.floor_le (by positivity)
    dsimp only [L]; linarith
  have hLlog_le : Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) + 2 ≤ 2 * L := by
    have hprod : ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2 ≤ M ^ 2 := by
      have h1 : (S.card : ℝ) + 1 ≤ M - 1 := by dsimp only [M]; linarith
      have h2 : (X.length : ℝ) + 1 ≤ M - 1 := by dsimp only [M]; linarith
      nlinarith
    have hlog2 : Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) ≤ 2 * Real.log M := by
      have h1 := Real.log_le_log (by positivity) hprod
      rw [Real.log_pow] at h1
      push_cast at h1; exact h1
    dsimp only [L]; linarith
  have hcore_nn : 0 ≤ subsetSumCoreConst d C_conv := by
    unfold subsetSumCoreConst
    have := largeItemsLvConst_nonneg d C_conv; positivity
  have hQ_nn : 0 ≤ (X.length : ℝ) + ((S.card : ℝ) + 1) *
      ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by positivity
  have hK20 : (K : ℝ) ^ 20 ≤ (110 : ℝ) ^ 20 * L ^ 20 := by
    calc
      (K : ℝ) ^ 20 ≤ (110 * L) ^ 20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 20
      _ = (110 : ℝ) ^ 20 * L ^ 20 := mul_pow _ _ _
  have hLlog_nn : 0 ≤ Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) + 2 := by
    have harg1 : (1 : ℝ) ≤ ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2 := by
      have : (0 : ℝ) ≤ ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) := by positivity
      linarith
    linarith [Real.log_nonneg harg1]
  have hLpow : (Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) + 2) ^ (2 * d + 3) ≤
      (2 : ℝ) ^ (2 * d + 3) * L ^ (2 * d + 3) := by
    calc
      _ ≤ (2 * L) ^ (2 * d + 3) := pow_le_pow_left₀ hLlog_nn hLlog_le _
      _ = (2 : ℝ) ^ (2 * d + 3) * L ^ (2 * d + 3) := mul_pow _ _ _
  have hL_nn : (0 : ℝ) ≤ L := by linarith
  have h110_nn : (0 : ℝ) ≤ (110 : ℝ) ^ 20 := pow_nonneg (by norm_num) 20
  have h1_nn : 0 ≤ subsetSumCoreConst d C_conv * (402 * L) :=
    mul_nonneg hcore_nn (mul_nonneg (by norm_num) hL_nn)
  have h2_nn : 0 ≤ subsetSumCoreConst d C_conv * (402 * L) * ((110 : ℝ) ^ 20 * L ^ 20) *
      ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) :=
    mul_nonneg (mul_nonneg h1_nn (mul_nonneg h110_nn (pow_nonneg hL_nn _))) hQ_nn
  have hrew : ∀ (a b c e f g h : ℝ),
      a * (402 * b) * (c * e) * f * (g * h) = (402 * a * c * g) * f * (b * e * h) := by
    intro a b c e f g h; ring
  calc
    subsetSumCoreConst d C_conv * ((D : ℝ) + 1) * (K : ℝ) ^ 20 *
        ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
        (Real.log (((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) + 2) + 2) ^ (2 * d + 3)
      ≤ subsetSumCoreConst d C_conv * (402 * L) * ((110 : ℝ) ^ 20 * L ^ 20) *
          ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          ((2 : ℝ) ^ (2 * d + 3) * L ^ (2 * d + 3)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hD1_le hcore_nn) hK20 (by positivity) h1_nn)
            hQ_nn)
          hLpow (pow_nonneg hLlog_nn _) h2_nn
    _ = subsetSumTimeConst d C_conv *
          ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          (L * L ^ 20 * L ^ (2 * d + 3)) := by
        rw [subsetSumTimeConst]
        exact hrew ..
    _ = subsetSumTimeConst d C_conv *
          ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          L ^ (2 * d + 24) := by
        congr 1
        rw [← pow_succ' L 20, ← pow_add]
        congr 1; omega

end Papers.arxiv_2410_21942
