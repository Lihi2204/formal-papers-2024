module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09134.NonMonotone
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (`Enum(3, t)`) and `Σ^3_3` Majority Lower Bounds

This module combines the non-monotone double-marking analysis (`NonMonotone.lean`) with the
continuous recurrence optimization (`Recurrence.lean`) to prove Lemma `pess-nonmonotone-ntran`,
Theorem 1 (`thm:main-result`), and the `Σ^3_3(Maj) ≥ 1.251^{n - o(n)}` Corollary of
`arXiv:2403.09134`.

## Main definitions

* `Papers.arxiv_2403_09134.enum3Tree`, `Papers.arxiv_2403_09134.enum3Alg`: the randomized
  `Enum(3, t)` enumeration algorithm for arbitrary 3-CNFs via `flipCNF` and `treeSearch`.

## Main results

* `Papers.arxiv_2403_09134.nonmonotone_tree_survival_bound`,
  `Papers.arxiv_2403_09134.pess_nonmonotone_ntran`: Lemma `pess-nonmonotone-ntran`
  (`sections/non-monotone.tex:142-154`).
* `Papers.arxiv_2403_09134.enum3_main_theorem`: Theorem 1 (`thm:main-result`,
  `sections/introduction.tex:167-179`).
* `Papers.arxiv_2403_09134.sigma3_3_majority_lower_bound_even`,
  `Papers.arxiv_2403_09134.sigma3_3_majority_lower_bound_odd`,
  `Papers.arxiv_2403_09134.sigma3_3_majority_lower_bound_all`,
  `Papers.arxiv_2403_09134.sigma3_3_majority_asymptotic`: Corollary
  `Σ^3_3(Maj) ≥ 1.251^{n - o(n)}` (`sections/introduction.tex:182-184`).
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

/-! ### Lemma `pess-nonmonotone-ntran` (`sections/non-monotone.tex:142-154`) -/

section PessNonMonotone

/-- Core prefix-expansion bound for arbitrary 3-CNFs: for any `t ≤ n / 2` and
`D = greedyDisjointWidth3 F` with `D.length ≤ t`, the canonical tree
`T = buildTransversalTreeAux F (canonicalNonMonotoneSelector D) false t [] ∅` satisfies
`treeSurvivalVal T ≤ 3^t` (for `t ≤ n/3`) and
`treeSurvivalVal T ≤ 3^(t/3) * mPrimeReal (3t - n) (2t/3)` (for `n ≤ 3t`). -/
theorem nonmonotone_tree_survival_bound {n t : ℕ} {F : CNF (Fin n)} (hK : IsKCNF 3 F)
    (ht_hi : 2 * t ≤ n) (hNoSmall : ∀ S : Finset (Fin n), IsTransversal F S → t ≤ S.card)
    (hm_le_t : (greedyDisjointWidth3 F).length ≤ t) :
    let D := greedyDisjointWidth3 F
    let sel := canonicalNonMonotoneSelector D
    let T := buildTransversalTreeAux F sel false t [] ∅
    IsKXTree 3 t T ∧
    (t ≤ n / 3 → treeSurvivalVal T ≤ (3 : ℝ) ^ t) ∧
    (n ≤ 3 * t →
      treeSurvivalVal T ≤
        (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3)) ∧
    (n ≤ 3 * t → 3 ∣ t →
      treeSurvivalVal T ≤
        (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (2 * (t / 3))) := by
  set D := greedyDisjointWidth3 F
  set sel := canonicalNonMonotoneSelector D
  set T := buildTransversalTreeAux F sel false t [] ∅
  obtain ⟨hDsub, hDpw, _⟩ := greedyDisjointWidth3_props F
  have hD : ∀ c ∈ D, c.length = 3 ∧ IsMonotoneClause c :=
    fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.2⟩
  have hPos : ∀ c ∈ F, (c.filter fun l ↦ l.2).length ≤ 3 := fun c hc ↦
    (List.length_filter_le _ _).trans (hK c hc)
  have hSel : ValidSelector F sel := validSelector_canonicalNonMonotone hD
  have hKX_all : ∀ d' shoot pathVars, pathVars.card + d' = t →
      IsKXTreeAux 3 (buildTransversalTreeAux F sel false d' shoot pathVars) pathVars d' :=
    fun d' shoot pathVars hd ↦
      buildTransversalTreeAux_isKXTree_of_noSmall hPos hNoSmall hSel d' shoot pathVars hd
  have hT_KX : IsKXTree 3 t T := hKX_all t [] ∅ (by simp)
  have h3m_le_n : 3 * D.length ≤ n := by
    have hc := card_clausesVars_of_pairwise_disjoint
      (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.1⟩) hDpw
    have hle : (clausesVars D).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [hc, Fintype.card_fin] at hle; exact hle
  have hTriv : treeSurvivalVal T ≤ (3 : ℝ) ^ t := by
    have hle := treeSurvivalVal_le_singleMarkedSurvivalVal T hT_KX
    rw [singleMarkedSurvivalVal_eq_singleMarkedValFrom] at hle
    have hbound : singleMarkedValFrom T ∅ ≤ FMin (0 : ℤ) (t : ℤ) :=
      singleMarkedValFrom_le_FMin hT_KX (fun _ _ ↦ Nat.zero_le _)
    have hF0 : FMin (0 : ℤ) (t : ℤ) = (3 : ℝ) ^ t := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, FMin_eq_mPrimeFormula (Nat.zero_le _),
        mPrimeFormula_eq_mPrimeReal (Nat.zero_le _), Nat.cast_zero,
        mPrimeReal_of_le (Nat.cast_nonneg t)]
      simp
    exact hle.trans (hbound.trans_eq hF0)
  have hMainL : doubleMarkedValFrom T ∅ ∅ ≤
      (3 : ℝ) ^ D.length * L (3 * t - n) (t - D.length) (2 * D.length) := by
    have hstep : ∀ (rem r : ℕ), r + rem = D.length → ∀ (shoot : List (List (Fin n)))
        (pathVars : Finset (Fin n)),
        shoot.length = r →
        shootSeen1 shoot = clausesVars (D.take r) →
        shootSeen2 shoot = ∅ →
        pathVars.card = r →
        pathVars ⊆ clausesVars (D.take r) →
        (∀ p, IsLeafPath (buildTransversalTreeAux F sel false (t - r) shoot pathVars) p →
          3 * t - n ≤
            shootWeightOfLevels
              (shootLevels (buildTransversalTreeAux F sel false (t - r) shoot pathVars) p)
              (shootSeen1 shoot).toList +
              (3 * (t - r) -
                shootEdgeCount (buildTransversalTreeAux F sel false (t - r) shoot pathVars) p)) →
        doubleMarkedValFrom (buildTransversalTreeAux F sel false (t - r) shoot pathVars)
            (shootSeen1 shoot) (shootSeen2 shoot) ≤
          (3 : ℝ) ^ rem * L (3 * t - n) (t - D.length) (2 * D.length) := by
      intro rem
      induction rem with
      | zero =>
        intro r hr shoot pathVars hsh_len hs1 hs2 hcard hpv hwt
        have hrD : r = D.length := by omega
        subst hrD
        simp only [pow_zero, one_mul]
        have hs1' : shootSeen1 shoot = clausesVars D := by simpa using hs1
        have hpv' : pathVars ⊆ clausesVars D := by simpa using hpv
        have hlen_ge : (greedyDisjointWidth3 F).length ≤ shoot.length := hsh_len.symm.le
        have hFull := hasFullnessProperty_after_prefix hK (t - D.length) shoot pathVars hlen_ge
        have hL := doubleMarkedValFrom_le_L
          (hKX_all (t - D.length) shoot pathVars (by omega))
          (shootSeen2_subset_shootSeen1 shoot) (by rw [hs1']) hFull hwt
        refine hL.trans (L_monotone_y _ _ ?_)
        have hcard_D : (clausesVars D).card = 3 * D.length :=
          card_clausesVars_of_pairwise_disjoint
            (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.1⟩) hDpw
        change ((clausesVars D \ pathVars) \ shootSeen2 shoot).card ≤ 2 * D.length
        rw [hs2, Finset.sdiff_empty, Finset.card_sdiff_of_subset hpv', hcard_D, hcard]
        omega
      | succ rem ih =>
        intro r hr shoot pathVars hsh_len hs1 hs2 hcard hpv hwt
        have hrD : r < D.length := by omega
        have htd : t - r = (t - (r + 1)) + 1 := by omega
        set c := D.get ⟨r, hrD⟩
        have hc_props := hDsub c (List.get_mem D ⟨r, hrD⟩)
        have hc_disj_prev : Disjoint (clauseVars c) (clausesVars (D.take r)) := by
          rw [Finset.disjoint_left]
          intro v hvc hvprev
          rw [mem_clausesVars_iff] at hvprev
          obtain ⟨c₀, hc₀_take, hvc₀⟩ := hvprev
          obtain ⟨j, hj⟩ := List.get_of_mem hc₀_take
          have hj_lt : j.val < r := lt_of_lt_of_le j.isLt (List.length_take_le r D)
          have hjD : j.val < D.length := lt_trans hj_lt hrD
          have hc₀_eq : D.get ⟨j.val, hjD⟩ = c₀ := by
            rw [← hj, List.get_eq_getElem, List.get_eq_getElem, List.getElem_take]
          have hpw_jr := List.pairwise_iff_get.mp hDpw ⟨j.val, hjD⟩ ⟨r, hrD⟩
            (by simp [Fin.lt_def, hj_lt])
          rw [hc₀_eq] at hpw_jr
          exact Finset.disjoint_left.mp hpw_jr hvc₀ hvc
        have hc_mem_simp : c ∈ simplifyCNF pathVars F := by
          rw [mem_simplifyCNF]
          refine ⟨c, hc_props.1, simplifyClause_eq_self_of_monotone hc_props.2.2.2 ?_⟩
          intro l hl hpvm
          exact Finset.disjoint_left.mp hc_disj_prev
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)) (hpv hpvm)
        have hsel_eq : sel shoot pathVars (simplifyCNF pathVars F) = some c := by
          have hlt' : shoot.length < D.length := by omega
          rw [show sel = canonicalNonMonotoneSelector D from rfl,
            canonicalNonMonotoneSelector_of_lt hlt']
          have hget : D.get ⟨shoot.length, hlt'⟩ = c := by
            simp only [c]; congr 1; exact Fin.ext hsh_len
          rw [hget]
          simp [hc_mem_simp]
        by_cases hnil : [] ∈ simplifyCNF pathVars F
        · have hTleaf :
              buildTransversalTreeAux F sel false (t - r) shoot pathVars = .leaf true := by
            rw [htd, buildTransversalTreeAux_succ]; simp [hnil]
          rw [hTleaf, doubleMarkedValFrom_leaf]
          have h1_le : (1 : ℝ) ≤ L (3 * t - n) (t - D.length) (2 * D.length) :=
            one_le_L (by omega)
          have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ (rem + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        · set vars := (c.map Prod.fst).dedup
          have hvars_eq : vars = c.map Prod.fst := List.Nodup.dedup hc_props.2.2.1
          have hvars_len : vars.length = 3 := by rw [hvars_eq, List.length_map, hc_props.2.1]
          have hvars_ne : vars ≠ [] := by intro h; rw [h] at hvars_len; simp at hvars_len
          have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
          have hTnode : buildTransversalTreeAux F sel false (t - r) shoot pathVars =
              .node (vars.map fun a ↦
                (a, buildTransversalTreeAux F sel false (t - (r + 1)) (shoot ++ [vars])
                  (insert a pathVars))) := by
            conv_lhs => rw [htd, buildTransversalTreeAux_succ]
            simp only [hnil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsel_eq]
            change (if vars.isEmpty = true then _ else _) = _
            simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
            rfl
          set cs := vars.map fun a ↦
            (a, buildTransversalTreeAux F sel false (t - (r + 1)) (shoot ++ [vars])
              (insert a pathVars))
          have hcs_len : cs.length = 3 := by simp [cs, hvars_len]
          have hcs_map : cs.map Prod.fst = vars := by simp [cs, List.map_map, Function.comp_def]
          have htake_succ : clausesVars (D.take (r + 1)) =
              clausesVars (D.take r) ∪ (cs.map Prod.fst).toFinset := by
            rw [List.take_succ_eq_append_getElem hrD, hcs_map, hvars_eq]
            ext x
            simp only [mem_clausesVars_iff, List.mem_append, List.mem_singleton, Finset.mem_union,
              List.mem_toFinset, mem_clauseVars]
            constructor
            · rintro ⟨d, hd | rfl, hxd⟩
              · exact Or.inl ⟨d, hd, hxd⟩
              · exact Or.inr hxd
            · rintro (⟨d, hd, hxd⟩ | hx)
              · exact ⟨d, Or.inl hd, hxd⟩
              · exact ⟨c, Or.inr rfl, hx⟩
          have hs1_next : shootSeen1 (shoot ++ [vars]) = clausesVars (D.take (r + 1)) := by
            rw [shootSeen1_append_singleton, hs1, htake_succ, hcs_map]
          have hs2_next : shootSeen2 (shoot ++ [vars]) = ∅ := by
            rw [shootSeen2_append_singleton, hs2, Finset.empty_union, hs1, hvars_eq]
            exact Finset.disjoint_iff_inter_eq_empty.mp hc_disj_prev.symm
          rw [hTnode, doubleMarkedValFrom_node]
          have hterm_le : ∀ i : Fin cs.length,
              (if (cs.get i).1 ∈ shootSeen2 shoot then lam ^ 2
                else if (cs.get i).1 ∈ shootSeen1 shoot then lam else 1) *
                doubleMarkedValFrom (cs.get i).2
                  (shootSeen1 shoot ∪ (cs.map Prod.fst).toFinset)
                  (shootSeen2 shoot ∪ (shootSeen1 shoot ∩ (cs.map Prod.fst).toFinset)) ≤
                (3 : ℝ) ^ rem * L (3 * t - n) (t - D.length) (2 * D.length) := by
            intro i
            have ha_vars : (cs.get i).1 ∈ vars := by
              rw [← hcs_map]; exact List.mem_map.mpr ⟨cs.get i, List.get_mem cs i, rfl⟩
            have ha_cv : (cs.get i).1 ∈ clauseVars c := by
              rw [hvars_eq] at ha_vars; exact List.mem_toFinset.mpr ha_vars
            have ha_not_s1 : (cs.get i).1 ∉ shootSeen1 shoot := by
              rw [hs1]; exact Finset.disjoint_left.mp hc_disj_prev ha_cv
            have ha_not_s2 : (cs.get i).1 ∉ shootSeen2 shoot := by
              rw [hs2]; exact Finset.notMem_empty _
            simp only [ha_not_s2, ha_not_s1, ↓reduceIte, one_mul, hcs_map,
              ← shootSeen1_append_singleton, ← shootSeen2_append_singleton]
            have hget_eq : cs.get i = (vars.get (i.cast (by simp [cs])),
                buildTransversalTreeAux F sel false (t - (r + 1)) (shoot ++ [vars])
                  (insert (vars.get (i.cast (by simp [cs]))) pathVars)) := by
              simp [cs]
            have ha_not_pv : (cs.get i).1 ∉ pathVars := fun hpvm ↦ ha_not_s1 (hs1 ▸ hpv hpvm)
            have hwt' : ∀ q, IsLeafPath (cs.get i).2 q →
                3 * t - n ≤
                  shootWeightOfLevels (shootLevels (cs.get i).2 q)
                    (shootSeen1 (shoot ++ [vars])).toList +
                    (3 * (t - (r + 1)) - shootEdgeCount (cs.get i).2 q) := by
              intro q hq
              have hlp : IsLeafPath (.node cs) (i.val :: q) := ⟨i.isLt, hq⟩
              have hwq := hwt (i.val :: q) (hTnode ▸ hlp)
              rw [hTnode] at hwq
              have hsh_eq : shootLevels (.node cs) (i.val :: q) =
                  vars :: shootLevels (cs.get i).2 q := by
                simp [shootLevels_node_cons, i.isLt, ↓reduceDIte, hcs_map]
              have hcnt0 : (vars.countP fun a ↦ decide (a ∈ (shootSeen1 shoot).toList)) = 0 := by
                rw [List.countP_eq_zero]
                intro a ha
                simp only [Finset.mem_toList, decide_eq_true_eq, hs1]
                exact Finset.disjoint_left.mp hc_disj_prev
                  (List.mem_toFinset.mpr (hvars_eq ▸ ha))
              have hwt_eq : shootWeightOfLevels (shootLevels (.node cs) (i.val :: q))
                  (shootSeen1 shoot).toList =
                  shootWeightOfLevels (shootLevels (cs.get i).2 q)
                    (shootSeen1 (shoot ++ [vars])).toList := by
                rw [hsh_eq, shootWeightOfLevels_cons, hcnt0, zero_add]
                refine shootWeightOfLevels_eq_of_toFinset _ ?_
                rw [shootSeen1_append_singleton]
                ext x; simp [or_comm]
              have hedge_eq : shootEdgeCount (.node cs) (i.val :: q) =
                  3 + shootEdgeCount (cs.get i).2 q := by
                rw [shootEdgeCount_eq, shootEdgeCount_eq, hsh_eq, List.map_cons, List.sum_cons,
                  hvars_len]
              rw [hwt_eq, hedge_eq] at hwq
              omega
            have hih := ih (r + 1) (by omega) (shoot ++ [vars]) (insert (cs.get i).1 pathVars)
              (by simp [hsh_len]) hs1_next hs2_next
              (by rw [Finset.card_insert_of_notMem ha_not_pv, hcard])
              (fun v hv ↦ by
                rw [htake_succ, hcs_map]
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha_vars)
                · exact Finset.mem_union_left _ (hpv hv'))
            have hsub_eq : (cs.get i).2 = buildTransversalTreeAux F sel false (t - (r + 1))
                (shoot ++ [vars]) (insert (cs.get i).1 pathVars) := by
              rw [hget_eq]
            rw [hsub_eq] at hwt' ⊢
            exact hih hwt'
          calc
            ∑ i : Fin cs.length,
                (if (cs.get i).1 ∈ shootSeen2 shoot then lam ^ 2
                  else if (cs.get i).1 ∈ shootSeen1 shoot then lam else 1) *
                  doubleMarkedValFrom (cs.get i).2
                    (shootSeen1 shoot ∪ (cs.map Prod.fst).toFinset)
                    (shootSeen2 shoot ∪ (shootSeen1 shoot ∩ (cs.map Prod.fst).toFinset))
              ≤ ∑ _i : Fin cs.length,
                  (3 : ℝ) ^ rem * L (3 * t - n) (t - D.length) (2 * D.length) :=
                Finset.sum_le_sum fun i _ ↦ hterm_le i
            _ = (3 : ℝ) ^ (rem + 1) * L (3 * t - n) (t - D.length) (2 * D.length) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcs_len, nsmul_eq_mul,
                  Nat.cast_ofNat, pow_succ]
                ring
    have hs10 : shootSeen1 ([] : List (List (Fin n))) = ∅ := shootSeen1_nil
    have hs20 : shootSeen2 ([] : List (List (Fin n))) = ∅ := shootSeen2_nil
    have hD0 : clausesVars ([] : List (Clause (Fin n))) = ∅ := clausesVars_nil
    have hbase := hstep D.length 0 (by omega) [] ∅ rfl (by simp [hs10, hD0]) hs20 rfl
      (by simp) (by
        intro p hp
        rw [hs10]
        have hbound := shootEdgeCount_le_shootWeight_add hT_KX (ValidPath.of_isLeafPath hp)
        rw [Fintype.card_fin] at hbound
        change shootEdgeCount (buildTransversalTreeAux F sel false t [] ∅) p ≤
          shootWeight (buildTransversalTreeAux F sel false t [] ∅) p + n at hbound
        rw [shootWeight_eq] at hbound
        simp only [Finset.toList_empty, Nat.sub_zero]
        omega)
    simpa [hs10, hs20, T] using hbase
  refine ⟨hT_KX, fun _ ↦ hTriv, ?_, ?_⟩
  · intro ht_lo
    have h1 := treeSurvivalVal_le_doubleMarkedSurvivalVal T hT_KX
    rw [doubleMarkedSurvivalVal_eq_doubleMarkedValFrom] at h1
    exact h1.trans (hMainL.trans (pow_three_mul_L_le_monotone_bound ht_lo ht_hi h3m_le_n hm_le_t))
  · intro ht_lo hdiv3
    have h1 := treeSurvivalVal_le_doubleMarkedSurvivalVal T hT_KX
    rw [doubleMarkedSurvivalVal_eq_doubleMarkedValFrom] at h1
    have h2 := h1.trans
      (hMainL.trans (pow_three_mul_L_le_monotone_bound ht_lo ht_hi h3m_le_n hm_le_t))
    have h3 : (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) =
        (3 : ℝ) ^ (t / 3) * MPrime (3 * t - n) (2 * (t / 3)) := by
      have ht_eq : t = 3 * (t / 3) := (Nat.mul_div_cancel' hdiv3).symm
      have hr1 : (t : ℝ) / 3 = ((t / 3 : ℕ) : ℝ) := by
        conv_lhs => rw [ht_eq]
        push_cast; ring
      have hr2 : 2 * (t : ℝ) / 3 = ((2 * (t / 3) : ℕ) : ℝ) := by
        conv_lhs => rw [ht_eq]
        push_cast; ring
      have hw3d : 3 * t - n ≤ 3 * (2 * (t / 3)) := by omega
      rw [hr1, hr2, Real.rpow_natCast, ← mPrimeFormula_eq_mPrimeReal hw3d,
        MPrime_eq_mPrimeFormula hw3d]
    exact h2.trans_eq h3

/-- **Lemma `pess-nonmonotone-ntran` (`sections/non-monotone.tex:142-154`)**:
For every satisfiable 3-CNF `F` over `Fin n` with `t = τ(F) ≤ n / 2`, the canonical transversal
tree `T = buildTransversalTree F (canonicalNonMonotoneSelector (greedyDisjointWidth3 F))`
satisfies `σ(T) ≤ 3^t` (when `t ≤ n / 3`) and `σ(T) ≤ 3^(t/3) * M'(3t - n, 2t / 3)` (when
`n / 3 < t`). -/
theorem pess_nonmonotone_ntran {n : ℕ} {F : CNF (Fin n)} (hK : IsKCNF 3 F)
    (hSat : F.Satisfiable) (ht_hi : 2 * transversalNumber F ≤ n) :
    let D := greedyDisjointWidth3 F
    let T := buildTransversalTree F (canonicalNonMonotoneSelector D)
    IsTransversalTree 3 F T ∧
    (transversalNumber F ≤ n / 3 → treeSurvivalVal T ≤ (3 : ℝ) ^ transversalNumber F) ∧
    (n ≤ 3 * transversalNumber F →
      treeSurvivalVal T ≤
        (3 : ℝ) ^ ((transversalNumber F : ℝ) / 3) *
          mPrimeReal ((3 * transversalNumber F - n : ℕ) : ℝ)
            (2 * (transversalNumber F : ℝ) / 3)) ∧
    (n ≤ 3 * transversalNumber F → 3 ∣ transversalNumber F →
      treeSurvivalVal T ≤
        (3 : ℝ) ^ (transversalNumber F / 3) *
          MPrime (3 * transversalNumber F - n) (2 * (transversalNumber F / 3))) := by
  set D := greedyDisjointWidth3 F
  obtain ⟨hDsub, hDpw, _⟩ := greedyDisjointWidth3_props F
  have hSel : ValidSelector F (canonicalNonMonotoneSelector D) :=
    validSelector_canonicalNonMonotone (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.2⟩)
  have hTrTree : IsTransversalTree 3 F (buildTransversalTree F (canonicalNonMonotoneSelector D)) :=
    buildTransversalTree_isTransversalTree hK hSel
  have hm_le_t : D.length ≤ transversalNumber F :=
    length_disjoint_le_transversalNumber hSat
      (fun c hc ↦ ⟨(hDsub c hc).1, (hDsub c hc).2.2.2⟩) hDpw
  obtain ⟨_, h1, h2, h3⟩ := nonmonotone_tree_survival_bound hK ht_hi
    (fun _ hS ↦ transversalNumber_le_card hS) hm_le_t
  exact ⟨hTrTree, h1, h2, h3⟩

end PessNonMonotone

/-! ### Theorem 1 (`thm:main-result`) and Corollary (`Σ^3_3(Maj) ≥ 1.251^{n - o(n)}`) -/

section MainTheoremAndCorollary

/-- Canonical `Enum(3, t)` search tree for a 3-CNF `F` centered at `α`. -/
def enum3Tree {n : ℕ} (F : CNF (Fin n)) (α : BitString n) (t : ℕ) : LTree (Fin n) :=
  let F' := flipCNF α F
  let D := greedyDisjointWidth3 F'
  if D.length ≤ t then
    buildTransversalTreeAux F' (canonicalNonMonotoneSelector D) false t [] ∅
  else .leaf true

/-- Randomized `Enum(3, t)` algorithm: run `treeSearch` on `enum3Tree F α t` under a uniform random
edge ordering `π`, retain satisfying weight-`t` transversals, and XOR back with `α`. -/
def enum3Alg {n : ℕ} (F : CNF (Fin n)) (α : BitString n) (t : ℕ)
    (π : EdgeOrdering (enum3Tree F α t)) : List (BitString n) :=
  ((treeSearch (flipCNF α F) (enum3Tree F α t) π).filter fun S ↦
    decide (S.card = t) && (flipCNF α F).eval (assignmentOfFinset S)).map
      fun S ↦ xorAssign (assignmentOfFinset S) α

/-- **Theorem 1 (`thm:main-result`, `sections/introduction.tex:167-179`)**:
For every 3-CNF `F` over `Fin n`, center `α : BitString n`, and radius `t ≤ n / 2` such that `F`
has no satisfying assignment at Hamming distance `< t` from `α`:
1. For every edge ordering `π`, `enum3Alg F α t π` outputs every element of `enumSolutions F α t`
   exactly once (with no duplicates).
2. `#(enumSolutions F α t) ≤ expectedLeavesVisited (enum3Tree F α t)`.
3. The expected number of leaves visited satisfies:
   - `≤ 3 ^ t` for `t ≤ n / 3`,
   - `≤ 1.164 ^ n * 1.9023 ^ t` for `n / 3 < t ≤ 3n / 7`,
   - `≤ 1.1962 ^ n * 1.7851 ^ t` for `3n / 7 < t ≤ n / 2`,
   - `≤ ((8 + 5 * √3)^(1/6)) ^ n ≤ 1.5982 ^ n` for `2 * t = n`. -/
theorem enum3_main_theorem {n : ℕ} {F : CNF (Fin n)} (hK : IsKCNF 3 F) (α : BitString n)
    {t : ℕ} (ht_hi : 2 * t ≤ n)
    (h_none_lt : ∀ β : BitString n, F.eval β = true → t ≤ hammingDist β α) :
    (∀ π : EdgeOrdering (enum3Tree F α t),
      (enum3Alg F α t π).Nodup ∧
      ∀ β : BitString n, β ∈ enum3Alg F α t π ↔ β ∈ enumSolutions F α t) ∧
    ((enumSolutions F α t).card : ℝ) ≤ expectedLeavesVisited (enum3Tree F α t) ∧
    (t ≤ n / 3 → expectedLeavesVisited (enum3Tree F α t) ≤ (3 : ℝ) ^ t) ∧
    (n ≤ 3 * t → 7 * t ≤ 3 * n →
      expectedLeavesVisited (enum3Tree F α t) ≤ (1.164 : ℝ) ^ n * (1.9023 : ℝ) ^ t) ∧
    (3 * n ≤ 7 * t →
      expectedLeavesVisited (enum3Tree F α t) ≤ (1.1962 : ℝ) ^ n * (1.7851 : ℝ) ^ t) ∧
    (2 * t = n →
      expectedLeavesVisited (enum3Tree F α t) ≤ ((8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ n ∧
      expectedLeavesVisited (enum3Tree F α t) ≤ (1.5982 : ℝ) ^ n) := by
  set F' := flipCNF α F
  set D := greedyDisjointWidth3 F'
  have hK' : IsKCNF 3 F' := isKCNF_flipCNF α hK
  have hExp : expectedLeavesVisited (enum3Tree F α t) = treeSurvivalVal (enum3Tree F α t) :=
    expectedLeavesVisited_eq_treeSurvivalVal _
  have hAlg : ∀ π : EdgeOrdering (enum3Tree F α t),
      (enum3Alg F α t π).Nodup ∧
      ∀ β : BitString n, β ∈ enum3Alg F α t π ↔ β ∈ enumSolutions F α t := by
    intro π
    by_cases hne : (enumSolutions F α t).Nonempty
    · obtain ⟨hτ, _⟩ := card_enumSolutions_eq_numMinTransversals h_none_lt hne
      obtain ⟨β₀, hβ₀⟩ := hne
      have hβ₀_spec := mem_enumSolutions.mp hβ₀
      have hSat' : F'.Satisfiable := ⟨xorAssign β₀ α, by
        rw [eval_flipCNF, xorAssign_xorAssign]; exact hβ₀_spec.1⟩
      obtain ⟨hDsub, hDpw, _⟩ := greedyDisjointWidth3_props F'
      have hm_le : D.length ≤ t := by
        rw [← hτ]
        exact length_disjoint_le_transversalNumber hSat'
          (fun c hc ↦ ⟨(hDsub c hc).1, (hDsub c hc).2.2.2⟩) hDpw
      have hT_eq : enum3Tree F α t =
          buildTransversalTree F' (canonicalNonMonotoneSelector D) := by
        simp only [enum3Tree, F', D, hm_le, ↓reduceIte, buildTransversalTree_eq, hτ]
      have hSel : ValidSelector F' (canonicalNonMonotoneSelector D) :=
        validSelector_canonicalNonMonotone (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.2⟩)
      have hTrTree : IsTransversalTree 3 F' (enum3Tree F α t) :=
        hT_eq ▸ buildTransversalTree_isTransversalTree hK' hSel
      obtain ⟨hcnt_ts, hmem_ts, _⟩ := treeSearch_outputs_minTransversals_once hTrTree π
      have hnd_ts : (treeSearch F' (enum3Tree F α t) π).Nodup := by
        rw [List.nodup_iff_count_le_one]
        intro S
        by_cases hS : S ∈ treeSearch F' (enum3Tree F α t) π
        · rw [hcnt_ts S (hmem_ts S hS)]
        · rw [List.count_eq_zero.mpr hS]; exact Nat.zero_le 1
      have hiff_ts : ∀ S, S ∈ treeSearch F' (enum3Tree F α t) π ↔ S ∈ minTransversals F' :=
        fun S ↦ ⟨hmem_ts S, fun hS ↦ List.count_pos_iff.mp (by rw [hcnt_ts S hS]; omega)⟩
      have hfilt_eq : ((treeSearch F' (enum3Tree F α t) π).filter fun S ↦
          decide (S.card = t) && F'.eval (assignmentOfFinset S)) =
          treeSearch F' (enum3Tree F α t) π := by
        refine List.filter_eq_self.mpr fun S hS ↦ ?_
        have hSmin := (hiff_ts S).mp hS
        rw [mem_minTransversals, hτ] at hSmin
        have htr : F'.eval (assignmentOfFinset S) = true := hSmin.1
        simp [hSmin.2, htr]
      have hinj : Function.Injective (fun S : Finset (Fin n) ↦
          xorAssign (assignmentOfFinset S) α) := by
        intro S₁ S₂ h
        have h1 : assignmentOfFinset S₁ = assignmentOfFinset S₂ := by
          have := congrArg (fun γ ↦ xorAssign γ α) h
          simpa [xorAssign_xorAssign] using this
        have h2 := congrArg finsetOfAssignment h1
        simpa [finsetOfAssignment_assignmentOfFinset] using h2
      refine ⟨?_, ?_⟩
      · unfold enum3Alg
        change (((treeSearch F' (enum3Tree F α t) π).filter fun S ↦
          decide (S.card = t) && F'.eval (assignmentOfFinset S)).map _).Nodup
        rw [hfilt_eq]
        exact hnd_ts.map hinj
      · intro β
        unfold enum3Alg
        change β ∈ ((treeSearch F' (enum3Tree F α t) π).filter fun S ↦
          decide (S.card = t) && F'.eval (assignmentOfFinset S)).map _ ↔ _
        rw [hfilt_eq, List.mem_map]
        constructor
        · rintro ⟨S, hS, rfl⟩
          have hSmin := (hiff_ts S).mp hS
          rw [mem_minTransversals, hτ] at hSmin
          rw [mem_enumSolutions]
          refine ⟨?_, ?_⟩
          · have htr : F'.eval (assignmentOfFinset S) = true := hSmin.1
            rwa [eval_flipCNF] at htr
          · rw [hammingDist_xorAssign_right, weight_assignmentOfFinset, hSmin.2]
        · intro hβ
          rw [mem_enumSolutions] at hβ
          refine ⟨finsetOfAssignment (xorAssign β α), (hiff_ts _).mpr ?_, ?_⟩
          · rw [mem_minTransversals, hτ, isTransversal_finsetOfAssignment_iff, eval_flipCNF,
              xorAssign_xorAssign, card_finsetOfAssignment_eq_weight]
            have hhd := hammingDist_xorAssign_right (xorAssign β α) α
            rw [xorAssign_xorAssign] at hhd
            exact ⟨hβ.1, by omega⟩
          · rw [assignmentOfFinset_finsetOfAssignment, xorAssign_xorAssign]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hfilt_nil : ((treeSearch F' (enum3Tree F α t) π).filter fun S ↦
          decide (S.card = t) && F'.eval (assignmentOfFinset S)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro S _ hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hβ : xorAssign (assignmentOfFinset S) α ∈ enumSolutions F α t := by
          rw [mem_enumSolutions]
          refine ⟨?_, ?_⟩
          · have htr := hcond.2; rwa [eval_flipCNF] at htr
          · rw [hammingDist_xorAssign_right, weight_assignmentOfFinset, hcond.1]
        rw [hne] at hβ
        exact Finset.notMem_empty _ hβ
      have halg_nil : enum3Alg F α t π = [] := by
        unfold enum3Alg
        change (((treeSearch F' (enum3Tree F α t) π).filter fun S ↦
          decide (S.card = t) && F'.eval (assignmentOfFinset S)).map _) = []
        rw [hfilt_nil]; rfl
      rw [halg_nil, hne]
      exact ⟨List.nodup_nil, fun _ ↦ by simp⟩
  have hCard : ((enumSolutions F α t).card : ℝ) ≤ expectedLeavesVisited (enum3Tree F α t) := by
    by_cases hne : (enumSolutions F α t).Nonempty
    · obtain ⟨hτ, hcnt⟩ := card_enumSolutions_eq_numMinTransversals h_none_lt hne
      obtain ⟨β₀, hβ₀⟩ := hne
      have hSat' : F'.Satisfiable := ⟨xorAssign β₀ α, by
        rw [eval_flipCNF, xorAssign_xorAssign]; exact (mem_enumSolutions.mp hβ₀).1⟩
      obtain ⟨hDsub, hDpw, _⟩ := greedyDisjointWidth3_props F'
      have hm_le : D.length ≤ t := by
        rw [← hτ]
        exact length_disjoint_le_transversalNumber hSat'
          (fun c hc ↦ ⟨(hDsub c hc).1, (hDsub c hc).2.2.2⟩) hDpw
      have hT_eq : enum3Tree F α t =
          buildTransversalTree F' (canonicalNonMonotoneSelector D) := by
        simp only [enum3Tree, F', D, hm_le, ↓reduceIte, buildTransversalTree_eq, hτ]
      have hSel : ValidSelector F' (canonicalNonMonotoneSelector D) :=
        validSelector_canonicalNonMonotone (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.2⟩)
      have hTrTree : IsTransversalTree 3 F' (enum3Tree F α t) :=
        hT_eq ▸ buildTransversalTree_isTransversalTree hK' hSel
      rw [hExp, hcnt]
      exact numMinTransversals_le_treeSurvivalVal hTrTree
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, hExp]
      exact treeSurvivalVal_nonneg _
  by_cases hm_le : D.length ≤ t
  · have hT_eq : enum3Tree F α t =
        buildTransversalTreeAux F' (canonicalNonMonotoneSelector D) false t [] ∅ := by
      simp only [enum3Tree, F', D, hm_le, ↓reduceIte]
    have hNoSmall' : ∀ S : Finset (Fin n), IsTransversal F' S → t ≤ S.card := by
      intro S hS
      rw [isTransversal_iff_eval, eval_flipCNF] at hS
      have hge := h_none_lt (xorAssign (assignmentOfFinset S) α) hS
      rwa [hammingDist_xorAssign_right, weight_assignmentOfFinset] at hge
    obtain ⟨_, h1, h2, _⟩ := nonmonotone_tree_survival_bound hK' ht_hi hNoSmall' hm_le
    refine ⟨hAlg, hCard, ?_, ?_, ?_, ?_⟩
    · intro ht1; rw [hExp, hT_eq]; exact h1 ht1
    · intro hlo hhi
      rw [hExp, hT_eq]
      exact (h2 hlo).trans (monotone_bound_case2_numeric hlo hhi)
    · intro hlo
      have hge : n ≤ 3 * t := by omega
      rw [hExp, hT_eq]
      exact (h2 hge).trans (monotone_bound_case3_numeric hlo ht_hi)
    · intro heq
      have hge : n ≤ 3 * t := by omega
      have hbound := h2 hge
      have hsub : 3 * t - n = t := by omega
      rw [hsub, monotone_bound_at_half_exact, heq] at hbound
      refine ⟨by rw [hExp, hT_eq]; exact hbound, ?_⟩
      rw [hExp, hT_eq]
      exact hbound.trans (pow_le_pow_left₀ (by positivity) enum3_half_base_bounds.2.le n)
  · have hT_eq : enum3Tree F α t = .leaf true := by
      simp only [enum3Tree, F', D, hm_le, ↓reduceIte]
    have hval1 : expectedLeavesVisited (enum3Tree F α t) = 1 := by
      rw [hExp, hT_eq, treeSurvivalVal_leaf]
    refine ⟨hAlg, hCard, ?_, ?_, ?_, ?_⟩
    · intro _; rw [hval1]; exact one_le_pow₀ (by norm_num)
    · intro _ _
      rw [hval1]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    · intro _
      rw [hval1]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    · intro _
      rw [hval1]
      exact ⟨one_le_pow₀ (by linarith [enum3_half_base_bounds.1]), one_le_pow₀ (by norm_num)⟩

/-- **Corollary (even `n`, exact form, `sections/introduction.tex:182-184`)**:
Every `Σ^3_3` circuit computing `Cslib.majority (2 * m)` has at least
`choose (2 * m) m / ((8 + 5 * √3)^(1/6)) ^ (2 * m)` top-level CNFs. -/
theorem sigma3_3_majority_lower_bound_even (m : ℕ) {C : AltFormula (2 * m) 3}
    (hC_k : IsSigma3k 3 C) (hC_maj : ComputesSigma3 C (majority (2 * m))) :
    ((2 * m).choose m : ℝ) / ((8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (2 * m) ≤
      (C.length : ℝ) := by
  have hB_pos : 0 < ((8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (2 * m) := by positivity
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmain := sigma3k_majority_lower_bound_of_enum_bound hB_pos (k := 3) (n := 2 * m) ?_
    hC_k hC_maj
  · simpa [hdiv] using hmain
  · intro F hF hnone
    have hnone_dist : ∀ β : BitString (2 * m), F.eval β = true →
        m ≤ hammingDist β (fun _ ↦ false) := by
      intro β hβ
      have hwt := hnone β hβ
      rw [hdiv] at hwt
      rwa [show hammingDist β (fun _ ↦ false) = weight β from by rw [weight_eq_hammingNorm]; rfl]
    obtain ⟨_, hcard, _, _, _, hhalf⟩ :=
      enum3_main_theorem hF (fun _ ↦ false) (t := m) (by omega) hnone_dist
    have hset : (Finset.univ.filter fun x : BitString (2 * m) ↦
        CNF.eval x F = true ∧ weight x = (2 * m + 1) / 2) =
        enumSolutions F (fun _ ↦ false) m := by
      ext x
      rw [Finset.mem_filter, mem_enumSolutions, hdiv]
      have hd : hammingDist x (fun _ ↦ false) = weight x := by rw [weight_eq_hammingNorm]; rfl
      simp [hd]
    rw [hset]
    exact hcard.trans (hhalf rfl).1

/-- **Corollary (odd `n`, exact form, `sections/introduction.tex:182-184`)**:
Every `Σ^3_3` circuit computing `Cslib.majority (2 * m + 1)` has at least
`choose (2 * m) m / ((8 + 5 * √3)^(1/6)) ^ (2 * m)` top-level CNFs. -/
theorem sigma3_3_majority_lower_bound_odd (m : ℕ) {C : AltFormula (2 * m + 1) 3}
    (hC_k : IsSigma3k 3 C) (hC_maj : ComputesSigma3 C (majority (2 * m + 1))) :
    ((2 * m).choose m : ℝ) / ((8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (2 * m) ≤
      (C.length : ℝ) := by
  obtain ⟨hCk', hlen', hmaj'⟩ := restrictLastTrueSigma3_majority hC_k hC_maj
  rw [← hlen']
  exact sigma3_3_majority_lower_bound_even m hCk' hmaj'

private lemma pow_two_le_mul_central_choose (m : ℕ) :
    2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum := Nat.sum_range_choose (2 * m)
  rw [← hsum]
  calc
    ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i
      ≤ ∑ _i ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [show (2 * m) / 2 = m by omega] using Nat.choose_le_middle i (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

/-- Explicit all-`n` Majority lower bound for `Σ^3_3` circuits: for every `n`,
`(2 / (8 + 5 * √3)^(1/6)) ^ n / (2 * (n + 1)) ≤ C.length`. -/
theorem sigma3_3_majority_lower_bound_all {n : ℕ} {C : AltFormula n 3}
    (hC_k : IsSigma3k 3 C) (hC_maj : ComputesSigma3 C (majority n)) :
    (2 / (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ n / (2 * ((n : ℝ) + 1)) ≤ (C.length : ℝ) := by
  set B : ℝ := (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)
  have hB_pos : 0 < B := by positivity
  have h2divB_le2 : 2 / B ≤ 2 := by
    rw [div_le_iff₀ hB_pos]
    linarith [enum3_half_base_bounds.1]
  have hcentral : ∀ m : ℕ,
      (2 / B) ^ (2 * m) / (2 * (m : ℝ) + 1) ≤ ((2 * m).choose m : ℝ) / B ^ (2 * m) := by
    intro m
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : ((2 : ℝ) ^ (2 * m)) ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast pow_two_le_mul_central_choose m
    have hBm_pos : 0 ≤ B ^ (2 * m) := by positivity
    nlinarith
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hlb := sigma3_3_majority_lower_bound_even m hC_k hC_maj
    have hc := hcentral m
    have hden : (2 * (m : ℝ) + 1) ≤ 2 * (((2 * m : ℕ) : ℝ) + 1) := by push_cast; linarith
    have hstep : (2 / B) ^ (2 * m) / (2 * (((2 * m : ℕ) : ℝ) + 1)) ≤
        (2 / B) ^ (2 * m) / (2 * (m : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact hstep.trans (hc.trans hlb)
  · have hlb := sigma3_3_majority_lower_bound_odd m hC_k hC_maj
    have hc := hcentral m
    have hpow : (2 / B) ^ (2 * m + 1) ≤ 2 * (2 / B) ^ (2 * m) := by
      rw [pow_succ]
      nlinarith [pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB_pos.le) (2 * m)]
    have hstep : (2 / B) ^ (2 * m + 1) / (2 * (((2 * m + 1 : ℕ) : ℝ) + 1)) ≤
        (2 / B) ^ (2 * m) / (2 * (m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : (((2 * m + 1 : ℕ) : ℝ) + 1) = 2 * (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hpos : 0 ≤ (2 / B) ^ (2 * m) := by positivity
      nlinarith
    exact hstep.trans (hc.trans hlb)

private lemma one_add_pow_ge_quad {δ : ℝ} (hδ : 0 ≤ δ) : ∀ n : ℕ,
    1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := one_add_pow_ge_quad hδ n
    rw [pow_succ (1 + δ) n, Nat.cast_succ]
    have htri : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      cases n with
      | zero => norm_num
      | succ k => rw [Nat.cast_succ, add_sub_cancel_right]; positivity
    have hmul : (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hdiff : (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) -
        (1 + ((n : ℝ) + 1) * δ + (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2) * δ ^ 2) =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (δ ^ 2 * δ) := by ring
    have hcub : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * (δ ^ 2 * δ) := by positivity
    linarith

/-- **Corollary (`sections/introduction.tex:182-184`)**:
`Σ^3_3(Maj) ≥ 1.251^{n - o(n)}`: for all sufficiently large `n`, every `Σ^3_3` circuit computing
`Cslib.majority n` has at least `1.251 ^ n` top-level CNFs. -/
theorem sigma3_3_majority_asymptotic :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AltFormula n 3,
      IsSigma3k 3 C → ComputesSigma3 C (majority n) → (1.251 : ℝ) ^ n ≤ (C.length : ℝ) := by
  refine ⟨50000000, fun n hn C hCk hCmaj ↦ ?_⟩
  have hlb := sigma3_3_majority_lower_bound_all hCk hCmaj
  refine le_trans ?_ hlb
  set B : ℝ := (8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)
  have hB_pos : 0 < B := by positivity
  have hratio : (1.251 : ℝ) * (1 + (0.0003 : ℝ)) ≤ 2 / B := by
    rw [le_div_iff₀ hB_pos]
    have hlt := enum3_half_base_bounds.2
    linarith
  have hpow_le : (1.251 : ℝ) ^ n * (1 + (0.0003 : ℝ)) ^ n ≤ (2 / B) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) hratio n
  have hquad := one_add_pow_ge_quad (by norm_num : (0 : ℝ) ≤ 0.0003) n
  have hn_real : (50000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoly_le : 2 * ((n : ℝ) + 1) ≤ (1 + (0.0003 : ℝ)) ^ n := by
    have h1 : 2 * ((n : ℝ) + 1) ≤
        1 + (n : ℝ) * 0.0003 + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (0.0003 : ℝ) ^ 2 := by
      nlinarith
    exact h1.trans hquad
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
  have h1251_nn : 0 ≤ (1.251 : ℝ) ^ n := by positivity
  calc
    (1.251 : ℝ) ^ n * (2 * ((n : ℝ) + 1))
      ≤ (1.251 : ℝ) ^ n * (1 + (0.0003 : ℝ)) ^ n := mul_le_mul_of_nonneg_left hpoly_le h1251_nn
    _ ≤ (2 / B) ^ n := hpow_le

end MainTheoremAndCorollary

end Papers.arxiv_2403_09134
