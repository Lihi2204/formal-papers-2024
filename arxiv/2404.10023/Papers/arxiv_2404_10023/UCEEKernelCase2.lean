module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEEKernel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Case 2 Correctness and Vertex Bound for `UCEE` (`arXiv:2404.10023`, §4, Theorem `\ref{UCEE}`)

This module proves the Case 2 (`d ≤ 6k - 1`) correctness (including `EEER6` via explicit
automorphism swapping) and unconditional `≤ 45k^2 + 10k` vertex bound, completing
`uceeKernelRaw_spec`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity
open scoped symmDiff

private theorem ucee_case2_correct_and_bound {G₀ : Graph} {S : List ℕ} {k d : ℕ}
    (hG₀ : IsCanonicalGraph G₀) (hk : 1 ≤ k) (_hSnd : S.Nodup)
    (hSsub : ∀ x ∈ S, x ∈ G₀.vertices) (hSlen : S.length ≤ 3 * k)
    (hcl : IsClusterGraph (G₀.induced.induce {v : {x // x ∈ G₀.vertices} | v.1 ∉ S}))
    (hn : 4 * k + 1 ≤ G₀.vertices.length)
    (hd : d < 6 * k)
    (heeer0 : ∀ v : {x // x ∈ G₀.vertices}, d ≤ G₀.induced.degree v + k ∧
      G₀.induced.degree v ≤ d + k)
    (heeer01 : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
      G₀.induced.degree v ≠ d).card ≤ 2 * k) :
    let c0Reps := G₀.vertices.filter fun r => isCliqueRep G₀ S r && isInC0 G₀ S d r
    let keptReps := c0Reps.take (2 * k + 1)
    let keptVerts := G₀.vertices.filter fun v =>
      !isInC0 G₀ S d v || keptReps.any fun r => (cliqueOf G₀ S r).contains v
    let G₂ := inducedSubgraphList G₀ keptVerts
    G₂.distinctVertices.length ≤ 45 * k ^ 2 + 10 * k ∧
    (HasUCEESolution G₂.induced k ↔ HasUCEESolutionOfSize G₀.induced k (d + 1)) := by
  classical
  intro c0Reps keptReps keptVerts G₂
  have hdv₀ := isCanonicalGraph_distinctVertices hG₀
  have hVnd : G₀.vertices.Nodup := by rw [hG₀.1]; exact List.nodup_range
  have hKVnd : keptVerts.Nodup := hVnd.filter _
  have hKV_sub : ∀ v ∈ keptVerts, v ∈ G₀.vertices := fun v hv => List.mem_of_mem_filter hv
  -- Helper: if isInC0 G₀ S d v = true, then v's clique is an isolated (d+1)-clique!
  have hc0_iso : ∀ (v : ℕ) (hv : v ∈ G₀.vertices) (hc0 : isInC0 G₀ S d v = true),
      v ∉ S ∧ (cliqueOf G₀ S v).length = d + 1 ∧
        ∀ (u : ℕ) (hu : u ∈ cliqueOf G₀ S v), u ∈ G₀.vertices ∧ u ∉ S ∧
          isInC0 G₀ S d u = true ∧
          (∀ w ∈ G₀.vertices, G₀.toSimpleGraph.Adj u w → w ∈ cliqueOf G₀ S v) ∧
          G₀.induced.degree ⟨u, (cliqueOf_eq_finset_of_adj hcl hv
            (by
              simp only [isInC0_def, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                decide_eq_false_iff_not] at hc0
              exact hc0.1.1) hu).1⟩ = d := by
    intro v hv hc0
    simp only [isInC0_def, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true] at hc0
    obtain ⟨⟨hvS, hlen⟩, hnoS⟩ := hc0
    refine ⟨hvS, hlen, fun u hu => ?_⟩
    have hu' := cliqueOf_eq_finset_of_adj hcl hv hvS hu
    have hlenU : (cliqueOf G₀ S u).length = d + 1 := by
      rw [← List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S u), hu'.2.2,
        List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S v), hlen]
    have huC0 : isInC0 G₀ S d u = true := by
      simp only [isInC0_def, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hu'.2.1, hlenU⟩, fun z hz w hw => ?_⟩
      have hzV : z ∈ cliqueOf G₀ S v := by
        rw [← List.mem_toFinset, ← hu'.2.2, List.mem_toFinset]; exact hz
      exact hnoS z hzV w hw
    have hadj_in : ∀ w ∈ G₀.vertices, G₀.toSimpleGraph.Adj u w → w ∈ cliqueOf G₀ S v := by
      intro w hwV huw
      have hwS : w ∉ S := hnoS u hu w ((mem_neighborsList G₀ u w).mpr ⟨hwV, huw⟩)
      have hwInU : w ∈ cliqueOf G₀ S u := (cliqueOf_mem_iff G₀ S u w).mpr (Or.inr ⟨hwV, huw, hwS⟩)
      rw [← List.mem_toFinset, ← hu'.2.2, List.mem_toFinset]; exact hwInU
    have hdegU : G₀.induced.degree ⟨u, hu'.1⟩ = d := by
      rw [← degreeNat_eq_degree G₀ ⟨u, hu'.1⟩]
      simp_rw [degreeNat_def]
      have h1 : (neighborsList G₀ u).length = (neighborsList G₀ u).toFinset.card :=
        (List.toFinset_card_of_nodup (nodup_neighborsList G₀ u)).symm
      have h2 : (neighborsList G₀ u).toFinset = (cliqueOf G₀ S v).toFinset.erase u := by
        ext w
        simp only [List.mem_toFinset, Finset.mem_erase, mem_neighborsList]
        constructor
        · rintro ⟨hwV, huw⟩
          exact ⟨(G₀.toSimpleGraph.ne_of_adj huw).symm, hadj_in w hwV huw⟩
        · rintro ⟨hwu, hwC⟩
          exact ⟨(cliqueOf_eq_finset_of_adj hcl hv hvS hwC).1,
            cliqueOf_isClique hcl hv hvS u hu w hwC (Ne.symm hwu)⟩
      rw [h1, h2, Finset.card_erase_of_mem (List.mem_toFinset.mpr hu),
        List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S v), hlen]
      omega
    exact ⟨hu'.1, hu'.2.1, huC0, hadj_in, hdegU⟩
  -- Vertex bound: |keptVerts| ≤ 45k^2 + 10k!
  have hbound : G₂.distinctVertices.length ≤ 45 * k ^ 2 + 10 * k := by
    have hG2len : G₂.distinctVertices.length = keptVerts.length := by
      rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G₂),
        ← List.toFinset_card_of_nodup hKVnd]
      congr 1; ext x; simp [Graph.mem_distinctVertices, G₂, inducedSubgraphList_def]
    rw [hG2len, ← List.toFinset_card_of_nodup hKVnd]
    -- Partition keptVerts into: S, C_>, C_{0,d+1} (kept), C_{1,d+1}, C_<
    let pS := keptVerts.toFinset.filter fun v => v ∈ S
    let pGt := keptVerts.toFinset.filter fun v => v ∉ S ∧ d + 1 < (cliqueOf G₀ S v).length
    let pC0 := keptVerts.toFinset.filter fun v => isInC0 G₀ S d v = true
    let pC1 := keptVerts.toFinset.filter fun v =>
      v ∉ S ∧ (cliqueOf G₀ S v).length = d + 1 ∧ isInC0 G₀ S d v = false
    let pLt := keptVerts.toFinset.filter fun v => v ∉ S ∧ (cliqueOf G₀ S v).length < d + 1
    have hcov : keptVerts.toFinset ⊆ pS ∪ (pGt ∪ (pC0 ∪ (pC1 ∪ pLt))) := by
      intro v hv
      simp only [Finset.mem_union, pS, pGt, pC0, pC1, pLt, Finset.mem_filter]
      by_cases hvS : v ∈ S
      · left; exact ⟨hv, hvS⟩
      · right
        rcases lt_trichotomy (cliqueOf G₀ S v).length (d + 1) with hlt | heq | hgt
        · right; right; right; exact ⟨hv, hvS, hlt⟩
        · cases hc0 : isInC0 G₀ S d v
          · right; right; left; exact ⟨hv, hvS, heq, rfl⟩
          · right; left; exact ⟨hv, rfl⟩
        · left; exact ⟨hv, hvS, hgt⟩
    -- 1. |pS| ≤ 3k
    have hpS : pS.card ≤ 3 * k := by
      have hsub : pS ⊆ S.toFinset := fun v hv => List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le S).trans hSlen)
    -- 2. |pGt| ≤ 2k (every v ∈ pGt has degree > d!)
    have hpGt : pGt.card ≤ 2 * k := by
      refine (Finset.card_le_card_of_injOn
        (fun v => if h : v ∈ G₀.vertices then ⟨v, h⟩ else
          ⟨0, by rw [hG₀.1, List.mem_range]; omega⟩) ?_ ?_).trans heeer01
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hvV := hKV_sub v (List.mem_toFinset.mp hv'.1)
        simp only [dite_eq_left hvV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← degreeNat_eq_degree G₀ ⟨v, hvV⟩]
        have hlen_le : (cliqueOf G₀ S v).length ≤ degreeNat G₀ v + 1 := by
          simp_rw [cliqueOf_def, degreeNat_def]
          simp only [List.length_cons]
          have := List.length_filter_le (fun u => !S.contains u) (neighborsList G₀ v)
          omega
        dsimp only
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := hKV_sub v₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hv₁).1)
        have h2 := hKV_sub v₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hv₂).1)
        simp only [dite_eq_left h1, dite_eq_left h2, Subtype.mk.injEq] at heq
        exact heq
    -- 3. |pC0| ≤ (2k + 1) * (d + 1) ≤ 12k^2 + 6k
    have hpC0 : pC0.card ≤ 12 * k ^ 2 + 6 * k := by
      have hsubB : pC0 ⊆ keptReps.toFinset.biUnion fun r => (cliqueOf G₀ S r).toFinset := by
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hvK := List.mem_toFinset.mp hv'.1
        simp only [keptVerts, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
          List.contains_eq_mem, decide_eq_true_eq] at hvK
        rcases hvK.2 with hfalse | ⟨r, hr, hvR⟩
        · rw [hv'.2] at hfalse; cases hfalse
        · exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, List.mem_toFinset.mpr hvR⟩
      have hcardR : ∀ r ∈ keptReps.toFinset, (cliqueOf G₀ S r).toFinset.card ≤ d + 1 := by
        intro r hr
        have hr' : r ∈ c0Reps := List.mem_of_mem_take (List.mem_toFinset.mp hr)
        simp only [c0Reps, List.mem_filter, Bool.and_eq_true, isInC0_def, decide_eq_true_eq] at hr'
        exact (List.toFinset_card_le _).trans (le_of_eq hr'.2.2.1.2)
      have hle1 : pC0.card ≤ keptReps.length * (d + 1) := by
        calc
          pC0.card ≤ (keptReps.toFinset.biUnion fun r => (cliqueOf G₀ S r).toFinset).card :=
            Finset.card_le_card hsubB
          _ ≤ ∑ r ∈ keptReps.toFinset, (cliqueOf G₀ S r).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ keptReps.toFinset, (d + 1) := Finset.sum_le_sum hcardR
          _ = keptReps.toFinset.card * (d + 1) := by simp
          _ ≤ keptReps.length * (d + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      have htake : keptReps.length ≤ 2 * k + 1 := List.length_take_le _ _
      nlinarith
    -- 4. |pC1| ≤ 2k * (d + 1) ≤ 12k^2 (each clique in C_{1,d+1} has a vertex with a neighbor in S,
    --    hence degree > d; so ≤ 2k such cliques!)
    have hpC1 : pC1.card ≤ 12 * k ^ 2 := by
      let c1Reps := G₀.vertices.filter fun r =>
        isCliqueRep G₀ S r && decide ((cliqueOf G₀ S r).length = d + 1) && !isInC0 G₀ S d r
      have hsubB : pC1 ⊆ c1Reps.toFinset.biUnion fun r => (cliqueOf G₀ S r).toFinset := by
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hvV := hKV_sub v (List.mem_toFinset.mp hv'.1)
        obtain ⟨r, hrV, hrRep, hvInR⟩ := exists_cliqueRep hcl hvV hv'.2.1
        have hrS : r ∉ S := by
          simp only [isCliqueRep_def, List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hrRep
          exact hrRep.1
        have hEq := (cliqueOf_eq_finset_of_adj hcl hrV hrS hvInR).2.2
        have hrLen : (cliqueOf G₀ S r).length = d + 1 := by
          rw [← List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S r), ← hEq,
            List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S v), hv'.2.2.1]
        have hrNotC0 : isInC0 G₀ S d r = false := by
          cases hc0r : isInC0 G₀ S d r
          · rfl
          · have h1 := (hc0_iso r hrV hc0r).2.2 v hvInR
            rw [h1.2.2.1] at hv'; exact absurd hv'.2.2.2 (by decide)
        refine Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr ?_, List.mem_toFinset.mpr hvInR⟩
        simp [c1Reps, hrV, hrRep, hrLen, hrNotC0]
      -- Each r ∈ c1Reps has a witness u ∈ cliqueOf G₀ S r with G₀.degree u > d!
      have hex_hi : ∀ r ∈ c1Reps.toFinset, ∃ u : {x // x ∈ G₀.vertices},
          u.1 ∈ cliqueOf G₀ S r ∧ G₀.induced.degree u ≠ d := by
        intro r hr
        have hr' := List.mem_toFinset.mp hr
        simp only [c1Reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at hr'
        have hrS : r ∉ S := by
          have hrRep := hr'.2.1.1
          simp only [isCliqueRep_def, List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hrRep
          exact hrRep.1
        -- Since isInC0 G₀ S d r = false while r ∉ S and length = d + 1, some u ∈ C_r has a neighbor
        -- in S!
        have hexS : ∃ u ∈ cliqueOf G₀ S r, ∃ w ∈ neighborsList G₀ u, w ∈ S := by
          by_contra hno
          push Not at hno
          have hc0 : isInC0 G₀ S d r = true := by
            simp only [isInC0_def, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true]
            exact ⟨⟨hrS, hr'.2.1.2⟩, hno⟩
          rw [hc0] at hr'; exact absurd hr'.2.2 (by decide)
        obtain ⟨u, huC, w, hwN, hwS⟩ := hexS
        have hu' := cliqueOf_eq_finset_of_adj hcl hr'.1 hrS huC
        refine ⟨⟨u, hu'.1⟩, huC, ?_⟩
        rw [← degreeNat_eq_degree G₀ ⟨u, hu'.1⟩]
        -- u has d neighbors in cliqueOf G₀ S r \ {u} PLUS w ∈ S, so degreeNat G₀ u ≥ d + 1 > d!
        have hsubN :
            insert w ((cliqueOf G₀ S r).toFinset.erase u) ⊆ (neighborsList G₀ u).toFinset := by
          intro z hz
          rw [Finset.mem_insert] at hz
          rw [List.mem_toFinset]
          rcases hz with rfl | hzE
          · exact hwN
          · have hz' := Finset.mem_erase.mp hzE
            have hzC := List.mem_toFinset.mp hz'.2
            exact (mem_neighborsList G₀ u z).mpr
              ⟨(cliqueOf_eq_finset_of_adj hcl hr'.1 hrS hzC).1,
                cliqueOf_isClique hcl hr'.1 hrS u huC z hzC (Ne.symm hz'.1)⟩
        have hwNotE : w ∉ (cliqueOf G₀ S r).toFinset.erase u := fun h =>
          (cliqueOf_eq_finset_of_adj hcl hr'.1 hrS
            (List.mem_toFinset.mp (Finset.mem_of_mem_erase h))).2.1 hwS
        have hcard := Finset.card_le_card hsubN
        rw [Finset.card_insert_of_notMem hwNotE,
          Finset.card_erase_of_mem (List.mem_toFinset.mpr huC),
          List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S r), hr'.2.1.2,
          List.toFinset_card_of_nodup (nodup_neighborsList G₀ u)] at hcard
        simp_rw [degreeNat_def]
        omega
      have hc1_card : c1Reps.toFinset.card ≤ 2 * k := by
        refine (Finset.card_le_card_of_injOn
          (fun r => if h : r ∈ c1Reps.toFinset then Classical.choose (hex_hi r h) else
            ⟨0, by rw [hG₀.1, List.mem_range]; omega⟩) ?_ ?_).trans heeer01
        · intro r hr
          have hrm : r ∈ c1Reps.toFinset := hr
          simp only [dite_eq_left hrm, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Classical.choose_spec (hex_hi r hrm)).2
        · intro r₁ hr₁ r₂ hr₂ heq
          have hr₁m : r₁ ∈ c1Reps.toFinset := hr₁
          have hr₂m : r₂ ∈ c1Reps.toFinset := hr₂
          simp only [dite_eq_left hr₁m, dite_eq_left hr₂m] at heq
          have h1 := (Classical.choose_spec (hex_hi r₁ hr₁m)).1
          have h2 := (Classical.choose_spec (hex_hi r₂ hr₂m)).1
          rw [← heq] at h2
          have hr₁' := List.mem_toFinset.mp hr₁m
          have hr₂' := List.mem_toFinset.mp hr₂m
          simp only [c1Reps, List.mem_filter, Bool.and_eq_true] at hr₁' hr₂'
          exact cliqueRep_unique hcl hr₁'.1 hr₂'.1 hr₁'.2.1.1 hr₂'.2.1.1 ⟨_, h1, h2⟩
      have hcardR : ∀ r ∈ c1Reps.toFinset, (cliqueOf G₀ S r).toFinset.card ≤ d + 1 := by
        intro r hr
        have hr' := List.mem_toFinset.mp hr
        simp only [c1Reps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr'
        exact (List.toFinset_card_le _).trans (le_of_eq hr'.2.1.2)
      have hle1 : pC1.card ≤ c1Reps.toFinset.card * (d + 1) := by
        calc
          pC1.card ≤ (c1Reps.toFinset.biUnion fun r => (cliqueOf G₀ S r).toFinset).card :=
            Finset.card_le_card hsubB
          _ ≤ ∑ r ∈ c1Reps.toFinset, (cliqueOf G₀ S r).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ c1Reps.toFinset, (d + 1) := Finset.sum_le_sum hcardR
          _ = c1Reps.toFinset.card * (d + 1) := by simp
      nlinarith
    -- 5. |pLt| ≤ 2k + 3k * (7k - 1) ≤ 21k^2 - k (vertices in C_< with no S-neighbor have deg < d;
    --    those with an S-neighbor are in ⋃_{s ∈ S} N(s) of size ≤ 3k * (d + k) ≤ 3k * (7k - 1)!)
    have hpLt : pLt.card ≤ 21 * k ^ 2 - k := by
      let pLt0 := pLt.filter fun v => ∀ s ∈ S, ¬ G₀.toSimpleGraph.Adj s v
      let pLtS := pLt.filter fun v => ∃ s ∈ S, G₀.toSimpleGraph.Adj s v
      have hsplit : pLt ⊆ pLt0 ∪ pLtS := fun v hv => by
        by_cases h : ∃ s ∈ S, G₀.toSimpleGraph.Adj s v
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)
        · push Not at h; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩)
      have hpLt0 : pLt0.card ≤ 2 * k := by
        refine (Finset.card_le_card_of_injOn
          (fun v => if h : v ∈ G₀.vertices then ⟨v, h⟩ else
            ⟨0, by rw [hG₀.1, List.mem_range]; omega⟩) ?_ ?_).trans heeer01
        · intro v hv
          have hv1 := Finset.mem_filter.mp hv
          have hv2 := Finset.mem_filter.mp hv1.1
          have hvV := hKV_sub v (List.mem_toFinset.mp hv2.1)
          simp only [dite_eq_left hvV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← degreeNat_eq_degree G₀ ⟨v, hvV⟩]
          have hsub : (neighborsList G₀ v).toFinset ⊆ (cliqueOf G₀ S v).toFinset.erase v := by
            intro w hw
            have ⟨hwV, hvw⟩ := (mem_neighborsList G₀ v w).mp (List.mem_toFinset.mp hw)
            have hwS : w ∉ S := fun h => hv1.2 w h hvw.symm
            exact Finset.mem_erase.mpr ⟨(G₀.toSimpleGraph.ne_of_adj hvw).symm,
              List.mem_toFinset.mpr ((cliqueOf_mem_iff G₀ S v w).mpr (Or.inr ⟨hwV, hvw, hwS⟩))⟩
          have hcard := Finset.card_le_card hsub
          have hvcl : v ∈ cliqueOf G₀ S v := List.mem_cons_self
          rw [List.toFinset_card_of_nodup (nodup_neighborsList G₀ v),
            Finset.card_erase_of_mem (List.mem_toFinset.mpr hvcl),
            List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S v)] at hcard
          have hlt : (cliqueOf G₀ S v).length < d + 1 := hv2.2.2
          have hcl_pos : 1 ≤ (cliqueOf G₀ S v).length := by simp [cliqueOf_def]
          simp_rw [degreeNat_def]
          omega
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := hKV_sub v₁
            (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1)
          have h2 := hKV_sub v₂
            (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1)
          simp only [dite_eq_left h1, dite_eq_left h2, Subtype.mk.injEq] at heq
          exact heq
      have hpLtS : pLtS.card ≤ 3 * k * (7 * k - 1) := by
        have hsub : pLtS ⊆ S.toFinset.biUnion fun s => (neighborsList G₀ s).toFinset := by
          intro v hv
          have hv1 := Finset.mem_filter.mp hv
          have hvV := hKV_sub v (List.mem_toFinset.mp (Finset.mem_filter.mp hv1.1).1)
          obtain ⟨s, hsS, hsv⟩ := hv1.2
          exact Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hsS,
            List.mem_toFinset.mpr ((mem_neighborsList G₀ s v).mpr ⟨hvV, hsv⟩)⟩
        have hdegS : ∀ s ∈ S.toFinset, (neighborsList G₀ s).toFinset.card ≤ 7 * k - 1 := by
          intro s hs
          have hsV := hSsub s (List.mem_toFinset.mp hs)
          rw [List.toFinset_card_of_nodup (nodup_neighborsList G₀ s)]
          have hb := (heeer0 ⟨s, hsV⟩).2
          rw [← degreeNat_eq_degree G₀ ⟨s, hsV⟩] at hb
          simp_rw [degreeNat_def] at hb
          omega
        calc
          pLtS.card ≤ (S.toFinset.biUnion fun s => (neighborsList G₀ s).toFinset).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ s ∈ S.toFinset, (neighborsList G₀ s).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ S.toFinset, (7 * k - 1) := Finset.sum_le_sum hdegS
          _ = S.toFinset.card * (7 * k - 1) := by simp
          _ ≤ (3 * k) * (7 * k - 1) :=
              Nat.mul_le_mul_right _ ((List.toFinset_card_le S).trans hSlen)
      have htot := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have h1 : 3 * k * (7 * k - 1) + 2 * k = 21 * k ^ 2 - k := by
        have hge : 1 ≤ 7 * k := by omega
        zify [hge, show k ≤ 21 * k ^ 2 by nlinarith]
        ring
      omega
    have hsum := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left
              ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
    have hge : k ≤ 21 * k ^ 2 := by nlinarith
    omega
  refine ⟨hbound, ?_⟩
  -- Equivalence proof using isolated C_{0,d+1} clique invariance and automorphism swap!
  have hcomp_closed : ∀ u v : ℕ, u ∈ G₀.vertices → v ∈ G₀.vertices → G₀.toSimpleGraph.Adj u v →
      (u ∈ keptVerts ↔ v ∈ keptVerts) := by
    intro u v hu hv huv
    have hside : ∀ a b : ℕ, a ∈ G₀.vertices → b ∈ G₀.vertices → G₀.toSimpleGraph.Adj a b →
        a ∈ keptVerts → b ∈ keptVerts := by
      intro a b ha hb hab haK
      simp only [keptVerts, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.contains_eq_mem, decide_eq_true_eq] at haK ⊢
      refine ⟨hb, ?_⟩
      cases hc0b : isInC0 G₀ S d b
      · exact Or.inl rfl
      · right
        have hbi := hc0_iso b hb hc0b
        have haInB : a ∈ cliqueOf G₀ S b := hbi.2.2 b List.mem_cons_self |>.2.2.2.1 a ha hab.symm
        have haIso := hbi.2.2 a haInB
        rcases haK.2 with hfalse | ⟨r, hr, haR⟩
        · rw [haIso.2.2.1] at hfalse; cases hfalse
        · refine ⟨r, hr, ?_⟩
          have hr' : r ∈ c0Reps := List.mem_of_mem_take hr
          simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at hr'
          have hrS : r ∉ S := (hc0_iso r hr'.1 hr'.2.2).1
          have hEqR := (cliqueOf_eq_finset_of_adj hcl hr'.1 hrS haR).2.2
          have hEqB := (cliqueOf_eq_finset_of_adj hcl hb hbi.1 haInB).2.2
          rw [← List.mem_toFinset, ← hEqR, hEqB, List.mem_toFinset]; exact List.mem_cons_self
    exact ⟨hside u v hu hv huv, hside v u hv hu huv.symm⟩
  have hdegG2 : ∀ v : {x // x ∈ G₂.vertices},
      G₂.induced.degree v = G₀.induced.degree ⟨v.1, hKV_sub v.1 v.2⟩ := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => ⟨u.1, hKV_sub u.1 u.2⟩) ?_ ?_ ?_
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu ⊢
      exact (inducedSubgraphList_adj_iff G₀ keptVerts v.2 u.2).mp hu
    · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro u hu
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hu
      have huK := (hcomp_closed v.1 u.1 (hKV_sub v.1 v.2) u.2 hu).mp v.2
      refine ⟨⟨u.1, huK⟩, ?_, Subtype.ext rfl⟩
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      exact (inducedSubgraphList_adj_iff G₀ keptVerts v.2 huK).mpr hu
  have hc0_disj : ∀ r₁ ∈ c0Reps, ∀ r₂ ∈ c0Reps, r₁ ≠ r₂ →
      Disjoint (cliqueOf G₀ S r₁).toFinset (cliqueOf G₀ S r₂).toFinset := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at hr₁ hr₂
    exact hne (cliqueRep_unique hcl hr₁.1 hr₂.1 hr₁.2.1 hr₂.2.1
      ⟨w, List.mem_toFinset.mp hw₁, List.mem_toFinset.mp hw₂⟩)
  -- Case split on whether c0Reps.length ≤ 2 * k + 1 (no deletion!) or 2 * k + 1 < c0Reps.length!
  by_cases hle : c0Reps.length ≤ 2 * k + 1
  · have htake : keptReps = c0Reps := List.take_of_length_le hle
    have hKVeq : keptVerts = G₀.vertices := by
      refine List.filter_eq_self.mpr fun v hv => ?_
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_eq_mem,
        decide_eq_true_eq]
      cases hc0 : isInC0 G₀ S d v
      · exact Or.inl rfl
      · right
        have hvi := hc0_iso v hv hc0
        obtain ⟨r, hrV, hrRep, hvInR⟩ := exists_cliqueRep hcl hv hvi.1
        have hrS : r ∉ S := by
          simp only [isCliqueRep_def, List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hrRep
          exact hrRep.1
        have hrInV : r ∈ cliqueOf G₀ S v := by
          have hEq := (cliqueOf_eq_finset_of_adj hcl hrV hrS hvInR).2.2
          rw [← List.mem_toFinset, hEq, List.mem_toFinset]; exact List.mem_cons_self
        have hrC0 := (hvi.2.2 r hrInV).2.2.1
        rw [htake]
        exact ⟨r, by simp [c0Reps, hrV, hrRep, hrC0], hvInR⟩
    have hiso2 : G₂.induced ≃g G₀.induced :=
      { toFun := fun x => ⟨x.1, hKV_sub x.1 x.2⟩
        invFun := fun x => ⟨x.1, by change x.1 ∈ keptVerts; rw [hKVeq]; exact x.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := by
          intro a b; exact (inducedSubgraphList_adj_iff G₀ keptVerts a.2 b.2).symm }
    have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
      rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
      (p := fun v => G₀.induced.degree v = d)
    simp only [Finset.card_univ, hcardV] at hpart
    have hne_eq : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
        ¬ G₀.induced.degree v = d).card ≤ 2 * k := heeer01
    have hmaj0 : 2 * k + 1 ≤
        (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} => G₀.induced.degree v = d).card := by
      omega
    constructor
    · intro hsol2
      exact ucee_size_forced hmaj0 (hasUCEESolution_of_iso hiso2 hsol2)
    · intro hsol0
      exact hasUCEESolution_of_iso hiso2.symm (hasUCEESolution_iff_exists_size.mpr ⟨d + 1, hsol0⟩)
  · -- Proper reduction: 2 * k + 1 < c0Reps.length!
    have hkrLen : keptReps.length = 2 * k + 1 := by
      simp only [keptReps, List.length_take]; omega
    have hkrNd : keptReps.Nodup := (hVnd.filter _).take
    -- G₂ has ≥ (2k + 1) * (d + 1) ≥ 2k + 1 vertices of degree d!
    have hmajG2 : 2 * k + 1 ≤
        (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card := by
      let U : Finset ℕ := keptReps.toFinset.biUnion fun r => (cliqueOf G₀ S r).toFinset
      have hUcard : U.card = (2 * k + 1) * (d + 1) := by
        rw [Finset.card_biUnion (fun r₁ hr₁ r₂ hr₂ hne =>
          hc0_disj r₁ (List.mem_of_mem_take (List.mem_toFinset.mp hr₁))
            r₂ (List.mem_of_mem_take (List.mem_toFinset.mp hr₂)) hne)]
        have hterm : ∀ r ∈ keptReps.toFinset, (cliqueOf G₀ S r).toFinset.card = d + 1 := by
          intro r hr
          have hr' := List.mem_of_mem_take (List.mem_toFinset.mp hr)
          simp only [c0Reps, List.mem_filter, Bool.and_eq_true,
            isInC0_def, decide_eq_true_eq] at hr'
          rw [List.toFinset_card_of_nodup (cliqueOf_nodup G₀ S r)]; exact hr'.2.2.1.2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hkrNd, hkrLen]
      have hUinG2 : ∀ v ∈ U, ∃ hv2 : v ∈ G₂.vertices, G₂.induced.degree ⟨v, hv2⟩ = d := by
        intro v hvU
        obtain ⟨r, hr, hvR⟩ := Finset.mem_biUnion.mp hvU
        have hr' := List.mem_of_mem_take (List.mem_toFinset.mp hr)
        simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at hr'
        have hri := hc0_iso r hr'.1 hr'.2.2
        have hvi := hri.2.2 v (List.mem_toFinset.mp hvR)
        have hv2 : v ∈ G₂.vertices := by
          change v ∈ keptVerts
          simp only [keptVerts, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
            List.contains_eq_mem, decide_eq_true_eq]
          exact ⟨hvi.1, Or.inr ⟨r, List.mem_toFinset.mp hr, List.mem_toFinset.mp hvR⟩⟩
        refine ⟨hv2, ?_⟩
        rw [hdegG2 ⟨v, hv2⟩]; exact hvi.2.2.2.2
      have h1 : 2 * k + 1 ≤ (2 * k + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have hUle : U.card ≤
          (Finset.univ.filter fun v : {x // x ∈ G₂.vertices} => G₂.induced.degree v = d).card := by
        refine Finset.card_le_card_of_injOn
          (fun v => if h : v ∈ U then ⟨v, (hUinG2 v h).1⟩ else ⟨w₀, (hUinG2 w₀ hw₀).1⟩) ?_ ?_
        · intro v hv
          have hvm : v ∈ U := hv
          simp only [dite_eq_left hvm, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hUinG2 v hvm).2
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁m : v₁ ∈ U := hv₁
          have hv₂m : v₂ ∈ U := hv₂
          simp only [dite_eq_left hv₁m, dite_eq_left hv₂m, Subtype.mk.injEq] at heq; exact heq
      omega
    let liftV : {x // x ∈ G₂.vertices} → {x // x ∈ G₀.vertices} :=
      fun x => ⟨x.1, hKV_sub x.1 x.2⟩
    have hliftInj : Function.Injective liftV := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    constructor
    · -- Backward: G₂ → G₀ (extend F₂ by doing nothing on the discarded isolated (d+1)-cliques!)
      intro hsol2
      obtain ⟨F₂, hnd₂, hcard₂, hU₂⟩ := ucee_size_forced hmajG2 hsol2
      let F₁ : Finset (Sym2 {x // x ∈ G₀.vertices}) := F₂.image (Sym2.map liftV)
      refine ⟨F₁, ?_, (Finset.card_image_le).trans hcard₂, ?_⟩
      · intro e he
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he
        induction e₂ using Sym2.ind with
        | _ a b =>
          change ¬ s(liftV a, liftV b).IsDiag
          simp only [Sym2.mk_isDiag_iff]
          intro h; exact hnd₂ s(a, b) he₂ (by simp [hliftInj h])
      · rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hU₂ ⊢
        have hadj_sd : ∀ a b : {x // x ∈ G₀.vertices},
            (SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F₁ : Set _))).Adj a b ↔
              (∃ ha : a.1 ∈ keptVerts, ∃ hb : b.1 ∈ keptVerts,
                (SimpleGraph.fromEdgeSet (G₂.induced.edgeSet ∆ (F₂ : Set _))).Adj
                  ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
              (a.1 ∉ keptVerts ∧ b.1 ∉ keptVerts ∧ G₀.induced.Adj a b) := by
          intro a b
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
            Finset.mem_coe, F₁, Finset.mem_image]
          constructor
          · rintro ⟨⟨hab, hnotF⟩ | ⟨⟨e₂, he₂, heq⟩, hnG⟩, hne⟩
            · by_cases ha : a.1 ∈ keptVerts
              · have hb := (hcomp_closed a.1 b.1 a.2 b.2 hab).mp ha
                left; refine ⟨ha, hb,
                  Or.inl ⟨(inducedSubgraphList_adj_iff G₀ keptVerts ha hb).mpr hab,
                  fun hF2 => hnotF ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), hF2, rfl⟩⟩,
                  fun h => hne (Subtype.ext (Subtype.mk.inj h))⟩
              · have hb : b.1 ∉ keptVerts :=
                fun hb' => ha ((hcomp_closed a.1 b.1 a.2 b.2 hab).mpr hb')
                exact Or.inr ⟨ha, hb, hab⟩
            · induction e₂ using Sym2.ind with
              | _ x y =>
                change s(liftV x, liftV y) = s(a, b) at heq
                simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · have ha : a.1 ∈ keptVerts := by rw [← hx]; exact x.2
                  have hb : b.1 ∈ keptVerts := by rw [← hy]; exact y.2
                  have hax : (⟨a.1, ha⟩ : {z // z ∈ G₂.vertices}) = x :=
                    Subtype.ext (congrArg Subtype.val hx).symm
                  have hby : (⟨b.1, hb⟩ : {z // z ∈ G₂.vertices}) = y :=
                    Subtype.ext (congrArg Subtype.val hy).symm
                  left; refine ⟨ha, hb, Or.inr ⟨by rwa [hax, hby],
                    fun h2 => hnG ((inducedSubgraphList_adj_iff G₀ keptVerts ha hb).mp h2)⟩,
                    fun h => hne (Subtype.ext (Subtype.mk.inj h))⟩
                · have ha : a.1 ∈ keptVerts := by rw [← hy]; exact y.2
                  have hb : b.1 ∈ keptVerts := by rw [← hx]; exact x.2
                  have hay : (⟨a.1, ha⟩ : {z // z ∈ G₂.vertices}) = y :=
                    Subtype.ext (congrArg Subtype.val hy).symm
                  have hbx : (⟨b.1, hb⟩ : {z // z ∈ G₂.vertices}) = x :=
                    Subtype.ext (congrArg Subtype.val hx).symm
                  left; refine ⟨ha, hb, Or.inr ⟨by rw [hay, hbx, Sym2.eq_swap]; exact he₂,
                    fun h2 => hnG ((inducedSubgraphList_adj_iff G₀ keptVerts ha hb).mp h2)⟩,
                    fun h => hne (Subtype.ext (Subtype.mk.inj h))⟩
          · rintro (⟨ha, hb, ⟨hab2, hnot2⟩ | ⟨hF2, hn2⟩, hne2⟩ | ⟨ha, hb, hab⟩)
            · refine ⟨Or.inl ⟨(inducedSubgraphList_adj_iff G₀ keptVerts ha hb).mp hab2, ?_⟩,
                fun h => hne2 (Subtype.ext (Subtype.mk.inj h))⟩
              rintro ⟨e₂, he₂, heq⟩
              have heq' : Sym2.map liftV e₂ = Sym2.map liftV s(⟨a.1, ha⟩, ⟨b.1, hb⟩) := heq
              have := Sym2.map.injective hliftInj heq'; subst this; exact hnot2 he₂
            · refine ⟨Or.inr ⟨⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), hF2, rfl⟩,
                fun hG => hn2 ((inducedSubgraphList_adj_iff G₀ keptVerts ha hb).mpr hG)⟩,
                fun h => hne2 (Subtype.ext (Subtype.mk.inj h))⟩
            · refine ⟨Or.inl ⟨hab, ?_⟩, G₀.induced.ne_of_adj hab⟩
              rintro ⟨e₂, _, heq⟩
              induction e₂ using Sym2.ind with
              | _ x y =>
                change s(liftV x, liftV y) = s(a, b) at heq
                simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨hx, _⟩ | ⟨_, hx⟩
                · exact ha (congrArg Subtype.val hx ▸ x.2)
                · exact ha (congrArg Subtype.val hx ▸ y.2)
        refine ⟨?_, ?_⟩
        · rw [isClusterGraph_iff_adj_trans]
          intro u v w huw huv hvw
          rw [hadj_sd] at huv hvw ⊢
          rcases huv with ⟨hu, hv, huv2⟩ | ⟨hu, hv, huv1⟩
          · rcases hvw with ⟨_, hw, hvw2⟩ | ⟨hv', _, _⟩
            · exact Or.inl ⟨hu, hw, isClusterGraph_iff_adj_trans.mp hU₂.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩
                ⟨w.1, hw⟩ (fun h => huw (Subtype.ext (Subtype.mk.inj h))) huv2 hvw2⟩
            · exact absurd hv hv'
          · rcases hvw with ⟨hv', _, _⟩ | ⟨_, hw, hvw1⟩
            · exact absurd hv' hv
            · have hvC0 : isInC0 G₀ S d v.1 = true := by
                cases hc0 : isInC0 G₀ S d v.1
                · exfalso; apply hv; simp [keptVerts, v.2, hc0]
                · rfl
              have hvi := hc0_iso v.1 v.2 hvC0
              have huIn := (hvi.2.2 v.1 List.mem_cons_self).2.2.2.1 u.1 u.2 huv1.symm
              have hwIn := (hvi.2.2 v.1 List.mem_cons_self).2.2.2.1 w.1 w.2 hvw1
              exact Or.inr ⟨hu, hw, cliqueOf_isClique hcl v.2 hvi.1 u.1 huIn w.1 hwIn
                (fun h => huw (Subtype.ext h))⟩
        · intro v
          by_cases hv : v.1 ∈ keptVerts
          · have hdegEq : (SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F₁ : Set _))).degree v =
                (SimpleGraph.fromEdgeSet (G₂.induced.edgeSet ∆ (F₂ : Set _))).degree ⟨v.1, hv⟩ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_bij
                (fun u hu =>
                  have huK : u.1 ∈ keptVerts := by
                    simp only [SimpleGraph.mem_neighborFinset, hadj_sd] at hu
                    rcases hu with ⟨_, hb, _⟩ | ⟨hv', _, _⟩
                    · exact hb
                    · exact absurd hv hv'
                  ⟨u.1, huK⟩) ?_ ?_ ?_
              · intro u hu
                simp only [SimpleGraph.mem_neighborFinset, hadj_sd] at hu ⊢
                rcases hu with ⟨_, hb, huv2⟩ | ⟨hv', _, _⟩
                · exact huv2
                · exact absurd hv hv'
              · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro u hu
                simp only [SimpleGraph.mem_neighborFinset] at hu
                refine ⟨⟨u.1, hKV_sub u.1 u.2⟩, ?_, Subtype.ext rfl⟩
                simp only [SimpleGraph.mem_neighborFinset, hadj_sd]
                exact Or.inl ⟨hv, u.2, hu⟩
            rw [hdegEq]; exact hU₂.2 ⟨v.1, hv⟩
          · have hvC0 : isInC0 G₀ S d v.1 = true := by
              cases hc0 : isInC0 G₀ S d v.1
              · exfalso; apply hv; simp [keptVerts, v.2, hc0]
              · rfl
            have hdv := (hc0_iso v.1 v.2 hvC0).2.2 v.1 List.mem_cons_self |>.2.2.2.2
            have hdegEq : (SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F₁ : Set _))).degree v =
                G₀.induced.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext u
              simp only [SimpleGraph.mem_neighborFinset, hadj_sd]
              constructor
              · rintro (⟨hv', _, _⟩ | ⟨_, _, huv⟩)
                · exact absurd hv' hv
                · exact huv
              · intro huv
                exact Or.inr ⟨hv, fun hu => hv ((hcomp_closed v.1 u.1 v.2 u.2 huv).mpr hu), huv⟩
            rw [hdegEq, hdv]
    · -- Forward: G₀ → G₂ via automorphism swap moving touched C_{0,d+1} cliques into keptReps!
      rintro ⟨F₁, hnd₁, hcard₁, hU₁⟩
      let T : Finset ℕ := c0Reps.toFinset.filter fun r =>
        ∃ v ∈ cliqueOf G₀ S r, ∃ hv : v ∈ G₀.vertices, ⟨v, hv⟩ ∈ touchedVertices F₁
      have hTcard : T.card ≤ 2 * k := by
        have hT_le_tv : T.card ≤ (touchedVertices F₁).card := by
          have hex : ∀ r ∈ T, ∃ v : {x // x ∈ G₀.vertices},
              v.1 ∈ cliqueOf G₀ S r ∧ v ∈ touchedVertices F₁ := by
            intro r hr
            obtain ⟨v, hvR, hvV, hvT⟩ := (Finset.mem_filter.mp hr).2
            exact ⟨⟨v, hvV⟩, hvR, hvT⟩
          refine Finset.card_le_card_of_injOn
            (fun r => if h : r ∈ T then Classical.choose (hex r h) else
              ⟨0, by rw [hG₀.1, List.mem_range]; omega⟩) ?_ ?_
          · intro r hr
            have hrm : r ∈ T := hr
            simp only [dite_eq_left hrm, Finset.mem_coe]
            exact (Classical.choose_spec (hex r hrm)).2
          · intro r₁ hr₁ r₂ hr₂ heq
            have hr₁m : r₁ ∈ T := hr₁
            have hr₂m : r₂ ∈ T := hr₂
            simp only [dite_eq_left hr₁m, dite_eq_left hr₂m] at heq
            have h1 := (Classical.choose_spec (hex r₁ hr₁m)).1
            have h2 := (Classical.choose_spec (hex r₂ hr₂m)).1
            rw [← heq] at h2
            have h1' := List.mem_toFinset.mp (Finset.mem_filter.mp hr₁m).1
            have h2' := List.mem_toFinset.mp (Finset.mem_filter.mp hr₂m).1
            simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at h1' h2'
            exact cliqueRep_unique hcl h1'.1 h2'.1 h1'.2.1 h2'.2.1 ⟨_, h1, h2⟩
        exact hT_le_tv.trans ((card_touchedVertices_le F₁).trans (by omega))
      let A : Finset ℕ := T \ keptReps.toFinset
      let B : Finset ℕ := keptReps.toFinset \ T
      have hABle : A.card ≤ B.card := by
        have hKcard : keptReps.toFinset.card = 2 * k + 1 := by
          rw [List.toFinset_card_of_nodup hkrNd, hkrLen]
        have h1 : A.card + (T ∩ keptReps.toFinset).card = T.card :=
          Finset.card_sdiff_add_card_inter T keptReps.toFinset
        have h2 : B.card + (keptReps.toFinset ∩ T).card = keptReps.toFinset.card :=
          Finset.card_sdiff_add_card_inter keptReps.toFinset T
        rw [Finset.inter_comm] at h2
        omega
      -- Build an explicit involution swapping each clique C_a (a ∈ A) with a distinct C_b (b ∈ B)!
      let lA := A.toList
      let lB := B.toList
      have hlenA : lA.length = A.card := Finset.length_toList A
      have hlenB : lB.length = B.card := Finset.length_toList B
      let pairs := lA.zip lB
      -- Build explicit vertex-pair list matching j-th vertex of C_a with j-th vertex of C_b!
      let vpairs : List (ℕ × ℕ) :=
        pairs.flatMap fun p => (cliqueOf G₀ S p.1).zip (cliqueOf G₀ S p.2)
      let swapFun : ℕ → ℕ := fun x =>
        match vpairs.find? fun p => decide (p.1 = x) || decide (p.2 = x) with
        | none => x
        | some p => if p.1 = x then p.2 else p.1
      -- Every pair (a, b) ∈ pairs has a ∈ A ⊆ c0Reps, b ∈ B ⊆ c0Reps, a ≠ b,
      -- and the cliques {C_a, C_b} across all pairs are pairwise disjoint of size d + 1!
      have hpairs_in : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ B := by
        intro p hp
        have h1 := List.of_mem_zip hp
        exact ⟨Finset.mem_toList.mp h1.1, Finset.mem_toList.mp h1.2⟩
      have hvpairs_disj :
          (vpairs.flatMap fun p => [p.1, p.2]).Nodup := by
        -- Distinct pairs in `pairs` have distinct a's (in A), distinct b's (in B), and A ∩ B = ∅,
        -- hence all cliques C_a, C_b are pairwise disjoint, and each C_r is Nodup of length d + 1!
        have hlenEq : ∀ p ∈ pairs, (cliqueOf G₀ S p.1).length = (cliqueOf G₀ S p.2).length := by
          intro p hp
          have h1 := hpairs_in p hp
          have haC0 : p.1 ∈ c0Reps :=
            List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
          have hbC0 : p.2 ∈ c0Reps := List.mem_toFinset.mp (List.mem_toFinset.mpr
            (List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)))
          simp only [c0Reps, List.mem_filter, Bool.and_eq_true, isInC0_def,
            decide_eq_true_eq] at haC0 hbC0
          omega
        have hndZip : ∀ (l₁ l₂ : List ℕ), l₁.Nodup → l₂.Nodup →
            (∀ x ∈ l₁, x ∉ l₂) → ((l₁.zip l₂).flatMap fun q => [q.1, q.2]).Nodup := by
          intro l₁ l₂ h1 h2 hdisj
          induction l₁ generalizing l₂ with
          | nil => simp
          | cons a t₁ ih =>
            cases l₂ with
            | nil => simp
            | cons b t₂ =>
              simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append,
                List.nodup_cons, List.mem_cons, not_or] at h1 h2 ⊢
              have hab : a ≠ b := fun h => hdisj a List.mem_cons_self (h ▸ List.mem_cons_self)
              have haNot : a ∉ (t₁.zip t₂).flatMap fun q => [q.1, q.2] := by
                simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
                rintro ⟨q, hq, hqa | hqa⟩
                · exact h1.1 (hqa ▸ (List.of_mem_zip hq).1)
                · exact hdisj a List.mem_cons_self
                    (List.mem_cons_of_mem b (hqa ▸ (List.of_mem_zip hq).2))
              have hbNot : b ∉ (t₁.zip t₂).flatMap fun q => [q.1, q.2] := by
                simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
                rintro ⟨q, hq, hqb | hqb⟩
                · exact hdisj b (List.mem_cons_of_mem a (hqb ▸ (List.of_mem_zip hq).1))
                    List.mem_cons_self
                · exact h2.1 (hqb ▸ (List.of_mem_zip hq).2)
              exact ⟨⟨hab, haNot⟩, hbNot,
                ih t₂ h1.2 h2.2 (fun x hx hx2 => hdisj x (List.mem_cons_of_mem a hx)
                  (List.mem_cons_of_mem b hx2))⟩
        rw [List.flatMap_assoc, List.nodup_flatMap]
        refine ⟨fun p hp => ?_, ?_⟩
        · have h1 := hpairs_in p hp
          have haC0 : p.1 ∈ c0Reps :=
            List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
          have hbC0 : p.2 ∈ c0Reps :=
            List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)
          have hne : p.1 ≠ p.2 :=
            fun h => (Finset.mem_sdiff.mp h1.2).2 (h ▸ (Finset.mem_sdiff.mp h1.1).1)
          exact hndZip _ _ (cliqueOf_nodup G₀ S p.1) (cliqueOf_nodup G₀ S p.2)
            (fun x hx1 hx2 => Finset.disjoint_left.mp (hc0_disj p.1 haC0 p.2 hbC0 hne)
              (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hx2))
        · have hp_pw : pairs.Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij
            have hndA : lA.Nodup := Finset.nodup_toList A
            have hndB : lB.Nodup := Finset.nodup_toList B
            simp only [pairs, List.length_zip, lt_min_iff] at hi hj
            simp only [pairs, List.getElem_zip]
            exact ⟨(List.nodup_iff_injective_getElem.mp hndA).ne
                (Fin.ne_of_val_ne (by dsimp only; omega : (⟨i, hi.1⟩ : Fin lA.length).val ≠
                  (⟨j, hj.1⟩ : Fin lA.length).val)),
              (List.nodup_iff_injective_getElem.mp hndB).ne
                (Fin.ne_of_val_ne (by dsimp only; omega : (⟨i, hi.2⟩ : Fin lB.length).val ≠
                  (⟨j, hj.2⟩ : Fin lB.length).val))⟩
          refine hp_pw.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
          intro x hx₁ hx₂
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          obtain ⟨q₁, hq₁, rfl | rfl⟩ := hx₁ <;> obtain ⟨q₂, hq₂, heq | heq⟩ := hx₂
          all_goals
            have h1 := hpairs_in p₁ hp₁; have h2 := hpairs_in p₂ hp₂
            have ha₁ : p₁.1 ∈ c0Reps :=
              List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
            have hb₁ : p₁.2 ∈ c0Reps :=
              List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)
            have ha₂ : p₂.1 ∈ c0Reps :=
              List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2.1).1).1
            have hb₂ : p₂.2 ∈ c0Reps :=
              List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h2.2).1)
            have hab12 : p₁.1 ≠ p₂.2 :=
              fun h => (Finset.mem_sdiff.mp h2.2).2 (h ▸ (Finset.mem_sdiff.mp h1.1).1)
            have hba12 : p₁.2 ≠ p₂.1 :=
              fun h => (Finset.mem_sdiff.mp h1.2).2 (h ▸ (Finset.mem_sdiff.mp h2.1).1)
          · exact Finset.disjoint_left.mp (hc0_disj p₁.1 ha₁ p₂.1 ha₂ hne.1)
              (List.mem_toFinset.mpr (List.of_mem_zip hq₁).1)
              (List.mem_toFinset.mpr (heq ▸ (List.of_mem_zip hq₂).1))
          · exact Finset.disjoint_left.mp (hc0_disj p₁.1 ha₁ p₂.2 hb₂ hab12)
              (List.mem_toFinset.mpr (List.of_mem_zip hq₁).1)
              (List.mem_toFinset.mpr (heq ▸ (List.of_mem_zip hq₂).2))
          · exact Finset.disjoint_left.mp (hc0_disj p₁.2 hb₁ p₂.1 ha₂ hba12)
              (List.mem_toFinset.mpr (List.of_mem_zip hq₁).2)
              (List.mem_toFinset.mpr (heq ▸ (List.of_mem_zip hq₂).1))
          · exact Finset.disjoint_left.mp (hc0_disj p₁.2 hb₁ p₂.2 hb₂ hne.2)
              (List.mem_toFinset.mpr (List.of_mem_zip hq₁).2)
              (List.mem_toFinset.mpr (heq ▸ (List.of_mem_zip hq₂).2))
      -- Basic properties of `swapFun`: involution, maps G₀.vertices to G₀.vertices, automorphism!
      have hvp_uniq : ∀ q₁ ∈ vpairs, ∀ q₂ ∈ vpairs,
          (q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 ∨ q₁.2 = q₂.1 ∨ q₁.2 = q₂.2) → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ hshare
        by_contra hne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq₂
        have hij : i ≠ j := fun h => hne (by subst h; rfl)
        have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hvpairs_disj).2
        have hdisj : List.Disjoint [vpairs[i].1, vpairs[i].2] [vpairs[j].1, vpairs[j].2] := by
          rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
          · exact hpw i j hi hj hlt
          · exact (hpw j i hj hi hgt).symm
        rcases hshare with h | h | h | h
        · exact hdisj (a := vpairs[i].1) (by simp) (by simp [h])
        · exact hdisj (a := vpairs[i].1) (by simp) (by simp [h])
        · exact hdisj (a := vpairs[i].2) (by simp) (by simp [h])
        · exact hdisj (a := vpairs[i].2) (by simp) (by simp [h])
      have hvp_ne : ∀ q ∈ vpairs, q.1 ≠ q.2 := by
        intro q hq heq
        have hnd := (List.nodup_flatMap.mp hvpairs_disj).1 q hq
        simp [heq] at hnd
      have hswap_eq_of_mem : ∀ q ∈ vpairs, swapFun q.1 = q.2 ∧ swapFun q.2 = q.1 := by
        intro q hq
        have h1 : swapFun q.1 = q.2 := by
          unfold swapFun
          cases hf : vpairs.find? fun p => decide (p.1 = q.1) || decide (p.2 = q.1) with
          | none =>
            exfalso; exact List.find?_eq_none.mp hf q hq (by simp)
          | some p =>
            have hpM := List.mem_of_find?_eq_some hf
            have hpP := List.find?_some hf
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hpP
            have hpq : p = q := hvp_uniq p hpM q hq (by rcases hpP with h | h <;> simp [h])
            subst hpq; simp
        have h2 : swapFun q.2 = q.1 := by
          unfold swapFun
          cases hf : vpairs.find? fun p => decide (p.1 = q.2) || decide (p.2 = q.2) with
          | none =>
            exfalso; exact List.find?_eq_none.mp hf q hq (by simp)
          | some p =>
            have hpM := List.mem_of_find?_eq_some hf
            have hpP := List.find?_some hf
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hpP
            have hpq : p = q := hvp_uniq p hpM q hq (by rcases hpP with h | h <;> simp [h])
            subst hpq; simp [hvp_ne p hpM]
        exact ⟨h1, h2⟩
      have hswap_inv : ∀ x, swapFun (swapFun x) = x := by
        intro x
        unfold swapFun
        cases hf : vpairs.find? fun p => decide (p.1 = x) || decide (p.2 = x) with
        | none => simp [hf]
        | some p =>
          have hpM := List.mem_of_find?_eq_some hf
          have hpP := List.find?_some hf
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hpP
          by_cases h1 : p.1 = x
          · simp only [h1, ↓reduceIte]; rw [← h1]; exact (hswap_eq_of_mem p hpM).2
          · have h2 : p.2 = x := hpP.resolve_left h1
            simp only [h1, ↓reduceIte]; rw [← h2]; exact (hswap_eq_of_mem p hpM).1
      have hvp_memV : ∀ q ∈ vpairs, q.1 ∈ G₀.vertices ∧ q.2 ∈ G₀.vertices := by
        intro q hq
        simp only [vpairs, List.mem_flatMap] at hq
        obtain ⟨p, hp, hqz⟩ := hq
        have h1 := hpairs_in p hp
        have haC0 : p.1 ∈ c0Reps :=
          List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
        have hbC0 : p.2 ∈ c0Reps :=
          List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)
        simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at haC0 hbC0
        exact ⟨((hc0_iso p.1 haC0.1 haC0.2.2).2.2 q.1 (List.of_mem_zip hqz).1).1,
          ((hc0_iso p.2 hbC0.1 hbC0.2.2).2.2 q.2 (List.of_mem_zip hqz).2).1⟩
      have hswap_memV : ∀ x ∈ G₀.vertices, swapFun x ∈ G₀.vertices := by
        intro x hx
        unfold swapFun
        cases hf : vpairs.find? fun p => decide (p.1 = x) || decide (p.2 = x) with
        | none => exact hx
        | some p =>
          have hmv := hvp_memV p (List.mem_of_find?_eq_some hf)
          dsimp only
          split_ifs
          · exact hmv.2
          · exact hmv.1
      -- Each clique C_a (a ∈ A) is mapped bijectively onto C_b (b ∈ B) where (a, b) ∈ pairs!
      have hswap_adj : ∀ u v : ℕ, u ∈ G₀.vertices → v ∈ G₀.vertices →
          (G₀.toSimpleGraph.Adj (swapFun u) (swapFun v) ↔ G₀.toSimpleGraph.Adj u v) := by
        have hdir : ∀ u v : ℕ, u ∈ G₀.vertices → v ∈ G₀.vertices →
            G₀.toSimpleGraph.Adj u v → G₀.toSimpleGraph.Adj (swapFun u) (swapFun v) := by
          intro u v hu hv huv
          have hne : u ≠ v := G₀.toSimpleGraph.ne_of_adj huv
          have hne_sw : swapFun u ≠ swapFun v := fun h => hne (by
            have := congrArg swapFun h; rwa [hswap_inv, hswap_inv] at this)
          cases hfu : vpairs.find? fun q => decide (q.1 = u) || decide (q.2 = u) with
          | none =>
            have hsu : swapFun u = u := by unfold swapFun; rw [hfu]
            cases hfv : vpairs.find? fun q => decide (q.1 = v) || decide (q.2 = v) with
            | none =>
              have hsv : swapFun v = v := by unfold swapFun; rw [hfv]
              rwa [hsu, hsv]
            | some qv =>
              -- Impossible! v belongs to an isolated C_{0,d+1} clique in pairs, so u must also
              -- be in that same clique, contradicting hfu = none!
              exfalso
              have hqvM := List.mem_of_find?_eq_some hfv
              have hqvP := List.find?_some hfv
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hqvP
              simp only [vpairs, List.mem_flatMap] at hqvM
              obtain ⟨p, hp, hqz⟩ := hqvM
              have h1 := hpairs_in p hp
              have haC0 : p.1 ∈ c0Reps :=
                List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
              have hbC0 : p.2 ∈ c0Reps :=
                List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)
              simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at haC0 hbC0
              have hlen1 := (hc0_iso p.1 haC0.1 haC0.2.2).2.1
              have hlen2 := (hc0_iso p.2 hbC0.1 hbC0.2.2).2.1
              rcases hqvP with hq1 | hq2
              · have huIn : u ∈ cliqueOf G₀ S p.1 :=
                  ((hc0_iso p.1 haC0.1 haC0.2.2).2.2 v
                    (hq1 ▸ (List.of_mem_zip hqz).1)).2.2.2.1 u hu huv.symm
                obtain ⟨i, hi, hui⟩ := List.getElem_of_mem huIn
                have hi2 : i < (cliqueOf G₀ S p.2).length := by omega
                have hmem' : (u,
                  (cliqueOf G₀ S p.2)[i]'hi2) ∈ (cliqueOf G₀ S p.1).zip (cliqueOf G₀ S p.2) := by
                  rw [List.mem_iff_getElem]
                  exact ⟨i, by simp; omega, by simp [hui]⟩
                exact List.find?_eq_none.mp hfu _ (List.mem_flatMap.mpr ⟨p, hp, hmem'⟩) (by simp)
              · have huIn : u ∈ cliqueOf G₀ S p.2 :=
                  ((hc0_iso p.2 hbC0.1 hbC0.2.2).2.2 v
                    (hq2 ▸ (List.of_mem_zip hqz).2)).2.2.2.1 u hu huv.symm
                obtain ⟨i, hi, hui⟩ := List.getElem_of_mem huIn
                have hi1 : i < (cliqueOf G₀ S p.1).length := by omega
                have hmem' : ((cliqueOf G₀ S p.1)[i]'hi1,
                  u) ∈ (cliqueOf G₀ S p.1).zip (cliqueOf G₀ S p.2) := by
                  rw [List.mem_iff_getElem]
                  exact ⟨i, by simp; omega, by simp [hui]⟩
                exact List.find?_eq_none.mp hfu _ (List.mem_flatMap.mpr ⟨p, hp, hmem'⟩) (by simp)
          | some qu =>
            have hquM := List.mem_of_find?_eq_some hfu
            have hquP := List.find?_some hfu
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hquP
            simp only [vpairs, List.mem_flatMap] at hquM
            obtain ⟨p, hp, hqz⟩ := hquM
            have h1 := hpairs_in p hp
            have haC0 : p.1 ∈ c0Reps :=
              List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
            have hbC0 : p.2 ∈ c0Reps :=
              List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)
            simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at haC0 hbC0
            have hlen1 := (hc0_iso p.1 haC0.1 haC0.2.2).2.1
            have hlen2 := (hc0_iso p.2 hbC0.1 hbC0.2.2).2.1
            rcases hquP with hq1 | hq2
            · have hvIn : v ∈ cliqueOf G₀ S p.1 :=
                ((hc0_iso p.1 haC0.1 haC0.2.2).2.2 u
                  (hq1 ▸ (List.of_mem_zip hqz).1)).2.2.2.1 v hv huv
              obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvIn
              have hi2 : i < (cliqueOf G₀ S p.2).length := by omega
              have hmemV' : (v, (cliqueOf G₀ S p.2)[i]'hi2) ∈ vpairs :=
                List.mem_flatMap.mpr ⟨p, hp, List.mem_iff_getElem.mpr ⟨i, by simp; omega,
                  by simp [hvi]⟩⟩
              have hsu : swapFun u = qu.2 := by rw [← hq1]; exact (hswap_eq_of_mem qu
                (List.mem_flatMap.mpr ⟨p, hp, hqz⟩)).1
              have hsv : swapFun v = (cliqueOf G₀ S p.2)[i]'hi2 := (hswap_eq_of_mem _ hmemV').1
              rw [hsu, hsv]
              have hne2 : qu.2 ≠ (cliqueOf G₀ S p.2)[i]'hi2 := by rw [← hsu, ← hsv]; exact hne_sw
              exact cliqueOf_isClique hcl hbC0.1 (hc0_iso p.2 hbC0.1 hbC0.2.2).1
                qu.2 (List.of_mem_zip hqz).2 _ (List.getElem_mem hi2) hne2
            · have hvIn : v ∈ cliqueOf G₀ S p.2 :=
                ((hc0_iso p.2 hbC0.1 hbC0.2.2).2.2 u
                  (hq2 ▸ (List.of_mem_zip hqz).2)).2.2.2.1 v hv huv
              obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvIn
              have hi1 : i < (cliqueOf G₀ S p.1).length := by omega
              have hmemV' : ((cliqueOf G₀ S p.1)[i]'hi1, v) ∈ vpairs :=
                List.mem_flatMap.mpr ⟨p, hp, List.mem_iff_getElem.mpr ⟨i, by simp; omega,
                  by simp [hvi]⟩⟩
              have hsu : swapFun u = qu.1 := by rw [← hq2]; exact (hswap_eq_of_mem qu
                (List.mem_flatMap.mpr ⟨p, hp, hqz⟩)).2
              have hsv : swapFun v = (cliqueOf G₀ S p.1)[i]'hi1 := (hswap_eq_of_mem _ hmemV').2
              rw [hsu, hsv]
              have hne1 : qu.1 ≠ (cliqueOf G₀ S p.1)[i]'hi1 := by rw [← hsu, ← hsv]; exact hne_sw
              exact cliqueOf_isClique hcl haC0.1 (hc0_iso p.1 haC0.1 haC0.2.2).1
                qu.1 (List.of_mem_zip hqz).1 _ (List.getElem_mem hi1) hne1
        intro u v hu hv
        refine ⟨fun h => ?_, hdir u v hu hv⟩
        have h2 := hdir _ _ (hswap_memV u hu) (hswap_memV v hv) h
        rwa [hswap_inv, hswap_inv] at h2
      -- Package swapFun as a graph automorphism σ : G₀.induced ≃g G₀.induced!
      let σ : G₀.induced ≃g G₀.induced :=
        { toFun := fun x => ⟨swapFun x.1, hswap_memV x.1 x.2⟩
          invFun := fun x => ⟨swapFun x.1, hswap_memV x.1 x.2⟩
          left_inv := fun x => Subtype.ext (hswap_inv x.1)
          right_inv := fun x => Subtype.ext (hswap_inv x.1)
          map_rel_iff' := fun {a b} => hswap_adj a.1 b.1 a.2 b.2 }
      -- Every vertex in touchedVertices F₁ is mapped by σ into keptVerts!
      have hσ_touched : ∀ v : {x // x ∈ G₀.vertices}, v ∈ touchedVertices F₁ →
          (σ v).1 ∈ keptVerts := by
        intro v hvT
        by_cases hvK : v.1 ∈ keptVerts
        · -- v is already in keptVerts. Could v be in a clique of B = keptReps \ T? No, v ∈ touched!
          -- Could v be in a clique of A = T \ keptReps? No, v ∈ keptVerts!
          have hfix : swapFun v.1 = v.1 := by
            unfold swapFun
            cases hf : vpairs.find? fun q => decide (q.1 = v.1) || decide (q.2 = v.1) with
            | none => rfl
            | some q =>
              exfalso
              have hqM := List.mem_of_find?_eq_some hf
              have hqP := List.find?_some hf
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hqP
              simp only [vpairs, List.mem_flatMap] at hqM
              obtain ⟨p, hp, hqz⟩ := hqM
              have h1 := hpairs_in p hp
              rcases hqP with h1' | h2'
              · -- v ∈ C_{p.1} with p.1 ∈ A = T \ keptReps, contradicting v ∈ keptVerts!
                have haC0 : p.1 ∈ c0Reps :=
                  List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).1
                simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at haC0
                have hvi := (hc0_iso p.1 haC0.1 haC0.2.2).2.2 v.1 (h1' ▸ (List.of_mem_zip hqz).1)
                simp only [keptVerts, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true',
                  List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hvK
                rcases hvK.2 with hfalse | ⟨r, hr, hvR⟩
                · rw [hvi.2.2.1] at hfalse; cases hfalse
                · have hr' := List.mem_of_mem_take hr
                  simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at hr'
                  have heq : p.1 = r := cliqueRep_unique hcl haC0.1 hr'.1 haC0.2.1 hr'.2.1
                    ⟨v.1, h1' ▸ (List.of_mem_zip hqz).1, hvR⟩
                  exact (Finset.mem_sdiff.mp h1.1).2 (List.mem_toFinset.mpr (heq ▸ hr))
              · -- v ∈ C_{p.2} with p.2 ∈ B = keptReps \ T, contradicting v ∈ touchedVertices F₁!
                have hbC0 : p.2 ∈ c0Reps :=
                  List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1.2).1)
                exact (Finset.mem_sdiff.mp h1.2).2
                  (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbC0,
                    v.1, h2' ▸ (List.of_mem_zip hqz).2, v.2, hvT⟩)
          change swapFun v.1 ∈ keptVerts
          rwa [hfix]
        · -- v ∉ keptVerts: so isInC0 G₀ S d v = true, and its rep a is in T \ keptReps = A!
          have hvC0 : isInC0 G₀ S d v.1 = true := by
            cases hc0 : isInC0 G₀ S d v.1
            · exfalso; apply hvK; simp [keptVerts, v.2, hc0]
            · rfl
          have hvi := hc0_iso v.1 v.2 hvC0
          obtain ⟨a, haV, haRep, hvInA⟩ := exists_cliqueRep hcl v.2 hvi.1
          have haS : a ∉ S := by
            simp only [isCliqueRep_def, List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at haRep
            exact haRep.1
          have haInV : a ∈ cliqueOf G₀ S v.1 := by
            have hEq := (cliqueOf_eq_finset_of_adj hcl haV haS hvInA).2.2
            rw [← List.mem_toFinset, hEq, List.mem_toFinset]; exact List.mem_cons_self
          have haC0 : a ∈ c0Reps := by
            simp [c0Reps, haV, haRep, (hvi.2.2 a haInV).2.2.1]
          have haT : a ∈ T :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haC0, v.1, hvInA, v.2, hvT⟩
          have haNotK : a ∉ keptReps.toFinset := by
            intro haK
            apply hvK
            simp only [keptVerts, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
              List.contains_eq_mem, decide_eq_true_eq]
            exact ⟨v.2, Or.inr ⟨a, List.mem_toFinset.mp haK, hvInA⟩⟩
          have haA : a ∈ A := Finset.mem_sdiff.mpr ⟨haT, haNotK⟩
          obtain ⟨idx, hidx, haIdx⟩ :=
            List.getElem_of_mem (show a ∈ lA from Finset.mem_toList.mpr haA)
          have hidxB : idx < lB.length := by omega
          set b := lB[idx]'hidxB
          have habP : (a, b) ∈ pairs := List.mem_iff_getElem.mpr
            ⟨idx, by simp [pairs]; omega, by simp [pairs, haIdx, b]⟩
          have hbB : b ∈ B := (hpairs_in (a, b) habP).2
          have hbK : b ∈ keptReps := List.mem_toFinset.mp (Finset.mem_sdiff.mp hbB).1
          have hbC0 : b ∈ c0Reps := List.mem_of_mem_take hbK
          simp only [c0Reps, List.mem_filter, Bool.and_eq_true] at haC0 hbC0
          have hlenA' := (hc0_iso a haC0.1 haC0.2.2).2.1
          have hlenB' := (hc0_iso b hbC0.1 hbC0.2.2).2.1
          obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hvInA
          have hjB : j < (cliqueOf G₀ S b).length := by omega
          set w := (cliqueOf G₀ S b)[j]'hjB
          have hvw : (v.1, w) ∈ vpairs := List.mem_flatMap.mpr
            ⟨(a, b), habP, List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp [hvj, w]⟩⟩
          have hsw : swapFun v.1 = w := (hswap_eq_of_mem (v.1, w) hvw).1
          change swapFun v.1 ∈ keptVerts
          rw [hsw]
          have hwV := ((hc0_iso b hbC0.1 hbC0.2.2).2.2 w (List.getElem_mem hjB)).1
          simp only [keptVerts, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
            List.contains_eq_mem, decide_eq_true_eq]
          exact ⟨hwV, Or.inr ⟨b, hbK, List.getElem_mem hjB⟩⟩
      -- Apply σ to F₁ to get F₁' whose touched vertices are all inside keptVerts, then restrict to
      -- G₂!
      let F₁' : Finset (Sym2 {x // x ∈ G₀.vertices}) := F₁.image (Sym2.map σ.toEquiv)
      have hU₁' : IsUniformClusterGraphOfSize
          (SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F₁' : Set _))) (d + 1) :=
        isUniformClusterGraphOfSize_of_iso
          { toEquiv := σ.toEquiv
            map_rel_iff' := by
              intro a b
              simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
                Finset.mem_coe, F₁', Finset.mem_image]
              have hmem : (∃ y ∈ F₁, Sym2.map σ.toEquiv y = s(σ.toEquiv a, σ.toEquiv b)) ↔
                  s(a, b) ∈ F₁ := by
                constructor
                · rintro ⟨y, hy, heq⟩
                  have heq' : Sym2.map σ.toEquiv y = Sym2.map σ.toEquiv s(a, b) := heq
                  have := Sym2.map.injective σ.toEquiv.injective heq'; rwa [← this]
                · intro h; exact ⟨s(a, b), h, rfl⟩
              have hadjσ : G₀.induced.Adj (σ.toEquiv a) (σ.toEquiv b) ↔ G₀.induced.Adj a b :=
                σ.map_rel_iff
              rw [hmem, hadjσ]
              constructor
              · rintro ⟨h1, hne⟩; exact ⟨h1, fun h => hne (congrArg σ.toEquiv h)⟩
              · rintro ⟨h1, hne⟩; exact ⟨h1, fun h => hne (σ.toEquiv.injective h)⟩ } hU₁
      have hF₁'_inKV : ∀ e ∈ F₁', ∀ x : {z // z ∈ G₀.vertices}, x ∈ e → x.1 ∈ keptVerts := by
        intro e he x hxe
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        induction e₀ using Sym2.ind with
        | _ u v =>
          change x ∈ s(σ u, σ v) at hxe
          simp only [Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact hσ_touched u (mem_touchedVertices.mpr ⟨s(u, v), he₀, by simp⟩)
          · exact hσ_touched v (mem_touchedVertices.mpr ⟨s(u, v), he₀, by simp⟩)
      let F₂ : Finset (Sym2 {x // x ∈ G₂.vertices}) :=
        Finset.univ.filter fun e => Sym2.map liftV e ∈ F₁'
      refine ⟨F₂, ?_, ?_, d + 1, ?_⟩
      · intro e he
        have he' := (Finset.mem_filter.mp he).2
        obtain ⟨e₀, he₀, heq⟩ := Finset.mem_image.mp he'
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mk_isDiag_iff]
          intro h; subst h
          induction e₀ using Sym2.ind with
          | _ u v =>
            change s(σ u, σ v) = s(liftV a, liftV a) at heq
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            have huv : u = v := by
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact σ.toEquiv.injective (h1.trans h2.symm)
              · exact (σ.toEquiv.injective (h2.trans h1.symm)).symm
            subst huv; exact hnd₁ s(u, u) he₀ (by simp)
      · have hle1 : F₂.card ≤ F₁'.card :=
          Finset.card_le_card_of_injOn (Sym2.map liftV)
            (fun e he => (Finset.mem_filter.mp he).2)
            (fun _ _ _ _ h => Sym2.map.injective hliftInj h)
        exact hle1.trans ((Finset.card_image_le).trans hcard₁)
      · rw [isUniformClusterGraphOfSize_iff_cluster_and_deg] at hU₁' ⊢
        have hadj2 : ∀ a b : {x // x ∈ G₂.vertices},
            (SimpleGraph.fromEdgeSet (G₂.induced.edgeSet ∆ (F₂ : Set _))).Adj a b ↔
              (SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F₁' : Set _))).Adj
                (liftV a) (liftV b) := by
          intro a b
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
            Finset.mem_coe, F₂, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmap : Sym2.map liftV s(a, b) = s(liftV a, liftV b) := rfl
          have hadjG : G₂.induced.Adj a b ↔ G₀.induced.Adj (liftV a) (liftV b) :=
            inducedSubgraphList_adj_iff G₀ keptVerts a.2 b.2
          rw [hmap, hadjG]
          constructor
          · rintro ⟨h, hne⟩; exact ⟨h, fun heq => hne (hliftInj heq)⟩
          · rintro ⟨h, hne⟩; exact ⟨h, fun heq => hne (congrArg liftV heq)⟩
        refine ⟨?_, ?_⟩
        · rw [isClusterGraph_iff_adj_trans]
          intro u v w huw huv hvw
          rw [hadj2] at huv hvw ⊢
          exact isClusterGraph_iff_adj_trans.mp hU₁'.1 (liftV u) (liftV v) (liftV w)
            (fun h => huw (hliftInj h)) huv hvw
        · intro v
          have hdegEq : (SimpleGraph.fromEdgeSet (G₂.induced.edgeSet ∆ (F₂ : Set _))).degree v =
              (SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (F₁' : Set _))).degree (liftV v) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun u _ => liftV u) ?_ ?_ ?_
            · intro u hu
              simp only [SimpleGraph.mem_neighborFinset] at hu ⊢
              exact (hadj2 v u).mp hu
            · intro _ _ _ _ h; exact hliftInj h
            · intro u hu
              simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj,
                Set.mem_symmDiff, SimpleGraph.mem_edgeSet, Finset.mem_coe] at hu
              have huK : u.1 ∈ keptVerts := by
                rcases hu.1 with ⟨hG, _⟩ | ⟨hF, _⟩
                · exact (hcomp_closed v.1 u.1 (hKV_sub v.1 v.2) u.2 hG).mp v.2
                · exact hF₁'_inKV s(liftV v, u) hF u (by simp)
              refine ⟨⟨u.1, huK⟩, ?_, Subtype.ext rfl⟩
              simp only [SimpleGraph.mem_neighborFinset]
              rw [hadj2, SimpleGraph.fromEdgeSet_adj]
              exact hu
          rw [hdegEq]; exact hU₁'.2 (liftV v)

/-- Correctness, parameter bound, and `≤ 45k^2 + 10k` vertex bound of `uceeKernelRaw`. -/
theorem uceeKernelRaw_spec (x : Graph × ℕ) :
    (uceeKernelRaw x ∈ UCEE ↔ x ∈ UCEE) ∧
    (uceeKernelRaw x).2 ≤ x.2 ∧
    (1 ≤ x.2 → (uceeKernelRaw x).1.distinctVertices.length ≤ 45 * x.2 ^ 2 + 10 * x.2) ∧
    (uceeKernelRaw x).1.distinctVertices.length ≤ 45 * x.2 ^ 2 + 10 * x.2 + 3 := by
  classical
  rcases x with ⟨G, k⟩
  set G₀ := normalizeGraph G with hG₀_eq
  have hG₀ : IsCanonicalGraph G₀ := isCanonicalGraph_normalizeGraph G
  have hdv₀ := isCanonicalGraph_distinctVertices hG₀
  have hiso0 : (G₀, k) ∈ UCEE ↔ (G, k) ∈ UCEE :=
    UCEE_iso_invariant G₀ G k ⟨normalizeGraphIso G⟩
  have hP3 : (graphP3, 0) ∉ UCEE := graphP3_notMem_zero_all_problems.2.2.2.1
  have hK2 : (graphK2, 0) ∈ UCEE := (graphK2_mem_all_problems 0).2.2.2.1
  have hP3len : graphP3.distinctVertices.length = 3 := by decide
  have hK2len : graphK2.distinctVertices.length = 2 := by decide
  have hret_no : (G₀, k) ∉ UCEE →
      ((graphP3, 0) ∈ UCEE ↔ (G, k) ∈ UCEE) ∧ 0 ≤ k ∧
      (1 ≤ k → graphP3.distinctVertices.length ≤ 45 * k ^ 2 + 10 * k) ∧
      graphP3.distinctVertices.length ≤ 45 * k ^ 2 + 10 * k + 3 := fun hno =>
    ⟨by rw [← hiso0]; exact ⟨fun h => absurd h hP3, fun h => absurd h hno⟩,
     Nat.zero_le k, fun hk1 => by rw [hP3len]; nlinarith, by rw [hP3len]; omega⟩
  have hret_yes : (G₀, k) ∈ UCEE →
      ((graphK2, 0) ∈ UCEE ↔ (G, k) ∈ UCEE) ∧ 0 ≤ k ∧
      (1 ≤ k → graphK2.distinctVertices.length ≤ 45 * k ^ 2 + 10 * k) ∧
      graphK2.distinctVertices.length ≤ 45 * k ^ 2 + 10 * k + 3 := fun hyes =>
    ⟨by rw [← hiso0]; exact ⟨fun _ => hyes, fun _ => hK2⟩,
     Nat.zero_le k, fun hk1 => by rw [hK2len]; nlinarith, by rw [hK2len]; omega⟩
  rw [uceeKernelRaw_def]
  dsimp only
  rw [← hG₀_eq]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hU : isUniformClusterBool G₀ = true
    · simp only [hU, ↓reduceIte]
      have hU' := (isUniformClusterBool_eq_true_iff G₀).mp hU
      have hE₀ : SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (∅ : Set _)) = G₀.induced := by
        ext u v
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
          Set.mem_empty_iff_false, not_false_eq_true, and_true, false_and, or_false]
        exact ⟨fun h => h.1, fun h => ⟨h, G₀.induced.ne_of_adj h⟩⟩
      have hEK0 : SimpleGraph.fromEdgeSet (graphK0.induced.edgeSet ∆ (∅ : Set _)) =
          graphK0.induced := by
        ext u v
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
          Set.mem_empty_iff_false, not_false_eq_true, and_true, false_and, or_false]
        exact ⟨fun h => h.1, fun h => ⟨h, graphK0.induced.ne_of_adj h⟩⟩
      have hmem0 : (G₀, 0) ∈ UCEE :=
        ⟨∅, by simp, by simp, by rw [Finset.coe_empty, hE₀]; exact hU'⟩
      have hK0 : (graphK0, 0) ∈ UCEE :=
        ⟨∅, by simp, by simp, by rw [Finset.coe_empty, hEK0]; exact graphK0_isUniformClusterGraph⟩
      refine ⟨by rw [← hiso0]; exact ⟨fun _ => hmem0, fun _ => hK0⟩, le_rfl,
        fun h => by omega, by decide⟩
    · have hUf : isUniformClusterBool G₀ = false := Bool.eq_false_iff.mpr hU
      simp only [hUf, Bool.false_eq_true, ↓reduceIte]
      have hE₀ : SimpleGraph.fromEdgeSet (G₀.induced.edgeSet ∆ (∅ : Set _)) = G₀.induced := by
        ext u v
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_symmDiff, SimpleGraph.mem_edgeSet,
          Set.mem_empty_iff_false, not_false_eq_true, and_true, false_and, or_false]
        exact ⟨fun h => h.1, fun h => ⟨h, G₀.induced.ne_of_adj h⟩⟩
      have hnot0 : (G₀, 0) ∉ UCEE := by
        rintro ⟨F, _, hFc, hUg⟩
        obtain rfl : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hFc)
        rw [Finset.coe_empty, hE₀] at hUg
        exact hU ((isUniformClusterBool_eq_true_iff G₀).mpr hUg)
      exact hret_no hnot0
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hnle : G₀.vertices.length ≤ 4 * k
    · simp only [decide_eq_true hnle, ↓reduceIte]
      refine ⟨hiso0, le_rfl, fun _ => by rw [hdv₀]; nlinarith, by rw [hdv₀]; nlinarith⟩
    · simp only [decide_eq_false hnle, Bool.false_eq_true, ↓reduceIte]
      have hn : 4 * k + 1 ≤ G₀.vertices.length := by omega
      set P := greedyMaximalP3 G₀ with hP_eq
      by_cases hPgt : k < P.length
      · simp only [decide_eq_true hPgt, ↓reduceIte]
        exact hret_no fun h => by
          have := (greedyMaximalP3_le_of_ucee h).1; rw [← hP_eq] at this; omega
      · simp only [decide_eq_false hPgt, Bool.false_eq_true, ↓reduceIte]
        have hPle : P.length ≤ k := Nat.le_of_not_lt hPgt
        cases hmv : findMajorityVertex G₀ k with
        | none =>
          simp only
          apply hret_no
          rintro ⟨F, _, hcard, c, hU⟩
          have hmaj : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              G₀.induced.degree v ≠ c - 1).card ≤ 2 * k := by
            have hsubT : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                G₀.induced.degree v ≠ c - 1) ⊆ touchedVertices F := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              by_contra hnt
              have hd := (isUniformClusterGraphOfSize_iff_cluster_and_deg.mp hU).2 v
              rw [degree_symmDiff_eq_of_notMem_touched G₀.induced F hnt] at hd
              exact hv (by omega)
            exact (Finset.card_le_card hsubT).trans ((card_touchedVertices_le F).trans (by omega))
          have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
            rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
            (p := fun v => G₀.induced.degree v = c - 1)
          simp only [Finset.card_univ, hcardV] at hpart
          have hmaj' : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              ¬ G₀.induced.degree v = c - 1).card ≤ 2 * k := hmaj
          have hpos : 0 < (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              G₀.induced.degree v = c - 1).card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hnone := List.find?_eq_none.mp hmv v.1 (Graph.mem_distinctVertices.mpr v.2)
          apply hnone
          rw [decide_eq_true_eq, nonDegCount_eq_card_filter, degreeNat_eq_degree G₀ v, hv]
          exact hmaj
        | some v₀ =>
          set d := degreeNat G₀ v₀ with hd_eq
          simp only [← hd_eq]
          have hv₀_pred := List.find?_some hmv
          rw [decide_eq_true_eq, nonDegCount_eq_card_filter, ← hd_eq] at hv₀_pred
          have hcardV : Fintype.card {x // x ∈ G₀.vertices} = G₀.vertices.length := by
            rw [Fintype.card_congr G₀.vertexEquiv.symm, Fintype.card_fin, hdv₀]
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset {x // x ∈ G₀.vertices}))
            (p := fun v => G₀.induced.degree v = d)
          simp only [Finset.card_univ, hcardV] at hpart
          have hv₀_pred' : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
              ¬ G₀.induced.degree v = d).card ≤ 2 * k := hv₀_pred
          have hmaj₀ : 2 * k + 1 ≤
              (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                G₀.induced.degree v = d).card := by omega
          have hforced₀ : (G₀, k) ∈ UCEE ↔ HasUCEESolutionOfSize G₀.induced k (d + 1) :=
            ⟨ucee_size_forced hmaj₀, fun h => hasUCEESolution_iff_exists_size.mpr ⟨d + 1, h⟩⟩
          by_cases h0 : (G₀.vertices.any fun v =>
              decide (degreeNat G₀ v + k < d) || decide (d + k < degreeNat G₀ v)) = true
          · simp only [h0, ↓reduceIte]
            apply hret_no
            intro h
            simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h0
            obtain ⟨v, hv, hbad⟩ := h0
            have hb := eeer0_safe (hforced₀.mp h) ⟨v, hv⟩
            rw [← degreeNat_eq_degree G₀ ⟨v, hv⟩] at hb
            dsimp only at hb
            omega
          · have h0f : (G₀.vertices.any fun v =>
                decide (degreeNat G₀ v + k < d) || decide (d + k < degreeNat G₀ v)) = false :=
              Bool.eq_false_iff.mpr h0
            simp only [h0f, Bool.false_eq_true, ↓reduceIte]
            have heeer0 : ∀ v : {x // x ∈ G₀.vertices},
                d ≤ G₀.induced.degree v + k ∧ G₀.induced.degree v ≤ d + k := by
              intro v
              rw [← degreeNat_eq_degree G₀ v]
              by_contra hbad; apply h0; rw [List.any_eq_true]
              exact ⟨v.1, v.2, by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega⟩
            by_cases h01 : 2 * k < nonDegCount G₀ d
            · simp only [decide_eq_true h01, ↓reduceIte]
              apply hret_no
              intro h
              have hle := eeer01_safe (hforced₀.mp h)
              rw [nonDegCount_eq_card_filter] at h01; omega
            · simp only [decide_eq_false h01, Bool.false_eq_true, ↓reduceIte]
              have heeer01 : (Finset.univ.filter fun v : {x // x ∈ G₀.vertices} =>
                  G₀.induced.degree v ≠ d).card ≤ 2 * k := by
                rw [← nonDegCount_eq_card_filter]; omega
              set S := p3Vertices P with hS_eq
              have hval := greedyMaximalP3_valid G₀
              rw [← hP_eq] at hval
              have hSnd : S.Nodup := hS_eq ▸ hval.1
              have hSsub : ∀ x ∈ S, x ∈ G₀.vertices := hS_eq ▸ hval.2.1
              have hSlen : S.length ≤ 3 * k := by rw [hS_eq, p3Vertices_length]; omega
              have hcl := greedyMaximalP3_compl_isCluster G₀
              rw [← hP_eq, ← hS_eq] at hcl
              by_cases hcase1 : 6 * k ≤ d
              · simp only [decide_eq_true hcase1, ↓reduceIte]
                have hc1 := ucee_case1_correct hG₀ hkpos hSnd hSsub hSlen hcl hcase1 heeer0
                set reps := G₀.vertices.filter fun r => isCliqueRep G₀ S r with hreps_eq
                set okHeavy := S.all fun s =>
                  decide ((reps.filter fun r => isHeavyInto G₀ S k s r).length = 1) with hokH_eq
                by_cases hok : okHeavy = false
                · simp only [hok, Bool.not_false, ↓reduceIte]
                  exact hret_no fun h => by
                    have h1 := (hc1.mp (hforced₀.mp h)).1
                    rw [← hokH_eq, hok] at h1; cases h1
                · have hokT : okHeavy = true := Bool.eq_true_of_not_eq_false hok
                  simp only [hokT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  by_cases hkw : k < uceeCase1EditCount G₀ S k
                  · simp only [decide_eq_true hkw, ↓reduceIte]
                    exact hret_no fun h => by
                      have h1 := (hc1.mp (hforced₀.mp h)).2.1; omega
                  · simp only [decide_eq_false hkw, Bool.false_eq_true, ↓reduceIte]
                    by_cases hdeg : ((uceeCase1Target G₀ S k).vertices.all fun v =>
                        decide (degreeNat (uceeCase1Target G₀ S k) v = d)) = true
                    · simp only [hdeg, ↓reduceIte]
                      exact hret_yes
                        (hforced₀.mpr (hc1.mpr ⟨hokH_eq ▸ hokT, Nat.le_of_not_lt hkw, hdeg⟩))
                    · have hdegf : ((uceeCase1Target G₀ S k).vertices.all fun v =>
                          decide (degreeNat (uceeCase1Target G₀ S k) v = d)) = false :=
                        Bool.eq_false_iff.mpr hdeg
                      simp only [hdegf, Bool.false_eq_true, ↓reduceIte]
                      exact hret_no fun h => hdeg (hc1.mp (hforced₀.mp h)).2.2
              · simp only [decide_eq_false hcase1, Bool.false_eq_true, ↓reduceIte]
                have hdlt : d < 6 * k := Nat.lt_of_not_ge hcase1
                obtain ⟨hc2_len, hc2_iff⟩ := ucee_case2_correct_and_bound hG₀ hkpos hSnd hSsub hSlen
                  hcl hn hdlt heeer0 heeer01
                refine ⟨?_, le_rfl, fun _ => hc2_len, hc2_len.trans (by omega)⟩
                rw [← hiso0, hforced₀]
                exact hc2_iff

end Papers.arxiv_2404_10023

