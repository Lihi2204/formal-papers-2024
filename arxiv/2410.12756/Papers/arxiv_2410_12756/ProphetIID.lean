module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Soto, Victor Verdugo, "Prophet Upper
   Bounds for Online Matching and Auctions", arXiv:2410.12756, https://arxiv.org/abs/2410.12756.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12756.ProphetIIDOnline
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prophet IID 2-Bounded Auction Upper Bound (Section 5, Theorem 2(c))

This module completes the proof of Theorem 2(c) (`thm:upper-bounds-matching`,
`\ref{ro-ub-matching-c}`, `main.tex:633-737`) of José Soto and Victor Verdugo, *Prophet Upper
Bounds for Online Matching and Auctions* (`arXiv:2410.12756`), combining the finite-`m` online DP
and `α(t)` comparison from `ProphetIIDOnline` with the exact Binomial offline optimum, asymptotic
limit, and certified Taylor-series evaluation at `(λ, θ) = (1.4737, 2.8224)`.

## Main results

- `expectedOpt_iidAuction_eq`: exact finite-`m` offline expected maximum matching via Lemma 1(c)
  and `Fintype.prod_sum`.
- `theorem_2c_prophet_iid_auction_parametric`: parametric prophet IID upper bound valid for every
  arrival order (fixed order and uniformly random order) whenever `s⋆(λ, θ) < 1`.
- `iidRatio_witness_lt`: certified Taylor-series proof that
  `iidRatio (14737 / 10000) (28224 / 10000) < 0.686641`.
- `theorem_2c_prophet_iid_auction_upper_bound`: literal `0.686641` prophet IID upper bound.
-/

public section

namespace Papers.arxiv_2410_12756

open scoped NNReal ENNReal Topology
open Filter

/-! ### Exact Finite-`m` Offline OPT via Lemma 1(c) & `Fintype.prod_sum` -/

/-- Bridging `optValue` on `diamondGraph` (with diagonal weight 0 and inactive agents outside `S`)
to `optValue` on `cycle4Graph` restricted to active agents `S`. -/
private theorem optValue_diamond_no_diag_eq_c4 {m : ℕ} {lam : ℝ≥0}
    (b₂ : Fin m → Bool) (k : Fin m → Fin 6) :
    let S := Finset.univ.filter fun i : Fin m ↦ b₂ i = true
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    optValue diamondGraph (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) =
      optValue cycle4Graph (fun j : Fin S.card ↦ c4PairWeight (k (eS j))) := by
  intro S eS
  -- Embed `cycle4Graph.edgeSet` into `diamondGraph.edgeSet` via `c4Edge i ↦ cycleEdge i`.
  let embE : cycle4Graph.edgeSet → diamondGraph.edgeSet := fun e ↦
    ⟨e.1, by
      rcases cycle4Graph_edge_cases e with ⟨i, rfl⟩
      fin_cases i <;> decide⟩
  have hemb_c4 : ∀ i : Fin 4, embE (c4Edge i) = cycleEdge i := by
    intro i; fin_cases i <;> rfl
  have hemb_disj : ∀ e₁ e₂ : cycle4Graph.edgeSet,
      EdgesDisjoint (embE e₁) (embE e₂) ↔ EdgesDisjoint e₁ e₂ := by
    intro e₁ e₂
    rcases cycle4Graph_edge_cases e₁ with ⟨i₁, rfl⟩
    rcases cycle4Graph_edge_cases e₂ with ⟨i₂, rfl⟩
    rw [hemb_c4, hemb_c4, edgesDisjoint_cycleEdge_iff, edgesDisjoint_c4Edge_iff]
  have hw_eq : ∀ (i : Fin m) (e : cycle4Graph.edgeSet),
      b₂ i = true → iidAgentWeight m lam (false, b₂ i, k i) (embE e) = c4PairWeight (k i) e := by
    intro i e hb
    rcases cycle4Graph_edge_cases e with ⟨j, rfl⟩
    rw [hemb_c4]
    have hne : cycleEdge j ≠ diagEdge := by fin_cases j <;> decide
    rw [iidAgentWeight_of_ne_diag _ _ _ _ _ hne]
    simp only [hb, ↓reduceIte, diamondPairWeight_eq_ite_edgeInPair, c4PairWeight_eq_ite_edgeInPair]
  refine le_antisymm ?_ ?_
  · refine optValue_le _ fun M hM ↦ ?_
    -- Restrict `M` to agents in `S` whose assigned edge is a cycle edge (not `diagEdge`).
    let M' : Fin S.card → Option cycle4Graph.edgeSet := fun j ↦
      match M (eS j).1 with
      | none => none
      | some e =>
        if h : e = diagEdge then none
        else some ⟨e.1, by
          rcases diamondGraph_edge_cases e with rfl | ⟨i, rfl⟩
          · exact (h rfl).elim
          · fin_cases i <;> decide⟩
    have hM' : IsFeasibleAllocation cycle4Graph M' := by
      intro j₁ j₂ hj e₁ e₂ h₁ h₂
      dsimp only [M'] at h₁ h₂
      cases hM1 : M (eS j₁).1 with
      | none => simp [hM1] at h₁
      | some d₁ =>
        cases hM2 : M (eS j₂).1 with
        | none => simp [hM2] at h₂
        | some d₂ =>
          simp only [hM1] at h₁; simp only [hM2] at h₂
          split_ifs at h₁ with hd1
          split_ifs at h₂ with hd2
          simp only [Option.some.injEq] at h₁ h₂
          have hne_i : (eS j₁).1 ≠ (eS j₂).1 := fun h ↦ hj (eS.injective (Subtype.ext h))
          have hdisj := hM _ _ hne_i d₁ d₂ hM1 hM2
          intro v hv1 hv2
          exact hdisj v (by rw [← h₁] at hv1; exact hv1) (by rw [← h₂] at hv2; exact hv2)
    have hle_W : allocationWeight (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) M ≤
        allocationWeight (fun j : Fin S.card ↦ c4PairWeight (k (eS j))) M' := by
      rw [allocationWeight_eq_sum, allocationWeight_eq_sum]
      have hS_sub : (∑ i : Fin m, (M i).elim 0 (iidAgentWeight m lam (false, b₂ i, k i))) =
          ∑ i ∈ S, (M i).elim 0 (iidAgentWeight m lam (false, b₂ i, k i)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hbf : b₂ i = false := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Bool.eq_false_iff.mpr hi
        cases M i with
        | none => rfl
        | some e =>
          simp only [Option.elim_some]
          by_cases hed : e = diagEdge
          · rw [hed, iidAgentWeight_diagEdge]; simp
          · rw [iidAgentWeight_of_ne_diag _ _ _ _ _ hed, hbf]; simp
      rw [hS_sub, ← Finset.sum_coe_sort S,
        ← Fintype.sum_equiv eS
          (fun j : Fin S.card ↦ (M (eS j).1).elim 0 (iidAgentWeight m lam (false, b₂ (eS j).1,
            k (eS j).1)))
          (fun i : S ↦ (M i.1).elim 0 (iidAgentWeight m lam (false, b₂ i.1, k i.1)))
          (fun _ ↦ rfl)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hbt : b₂ (eS j).1 = true := (Finset.mem_filter.mp (eS j).2).2
      dsimp only [M']
      cases hMj : M (eS j).1 with
      | none => simp
      | some d =>
        by_cases hd : d = diagEdge
        · subst hd
          simp only [↓reduceDIte, Option.elim_some, Option.elim_none, iidAgentWeight_diagEdge,
            Bool.false_eq_true, ↓reduceIte, le_rfl]
        · simp only [hd, ↓reduceDIte, Option.elim_some]
          rcases diamondGraph_edge_cases d with rfl | ⟨i, rfl⟩
          · exact (hd rfl).elim
          · have hmem : (cycleEdge i).1 ∈ cycle4Graph.edgeSet := by fin_cases i <;> decide
            have hsub : (⟨(cycleEdge i).1, hmem⟩ : cycle4Graph.edgeSet) = c4Edge i := by
              fin_cases i <;> rfl
            rw [hsub, ← hw_eq (eS j).1 (c4Edge i) hbt, hemb_c4]
    exact le_trans hle_W (le_optValue _ hM')
  · refine optValue_le _ fun M' hM' ↦ ?_
    let M : Fin m → Option diamondGraph.edgeSet := fun i ↦
      if hi : i ∈ S then (M' (eS.symm ⟨i, hi⟩)).map embE else none
    have hM : IsFeasibleAllocation diamondGraph M := by
      intro i₁ i₂ hne e₁ e₂ h₁ h₂
      dsimp only [M] at h₁ h₂
      split_ifs at h₁ with hi1
      split_ifs at h₂ with hi2
      rw [Option.map_eq_some_iff] at h₁ h₂
      rcases h₁ with ⟨c₁, hc₁, rfl⟩
      rcases h₂ with ⟨c₂, hc₂, rfl⟩
      have hjne : eS.symm ⟨i₁, hi1⟩ ≠ eS.symm ⟨i₂, hi2⟩ := fun h ↦
        hne (congrArg Subtype.val (eS.symm.injective h))
      exact (hemb_disj c₁ c₂).mpr (hM' _ _ hjne c₁ c₂ hc₁ hc₂)
    have hW : allocationWeight (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) M =
        allocationWeight (fun j : Fin S.card ↦ c4PairWeight (k (eS j))) M' := by
      rw [allocationWeight_eq_sum, allocationWeight_eq_sum]
      have hS_sub : (∑ i : Fin m, (M i).elim 0 (iidAgentWeight m lam (false, b₂ i, k i))) =
          ∑ i ∈ S, (M i).elim 0 (iidAgentWeight m lam (false, b₂ i, k i)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp [M, hi]
      rw [hS_sub, ← Finset.sum_coe_sort S,
        ← Fintype.sum_equiv eS
          (fun j : Fin S.card ↦ (M (eS j).1).elim 0 (iidAgentWeight m lam (false, b₂ (eS j).1,
            k (eS j).1)))
          (fun i : S ↦ (M i.1).elim 0 (iidAgentWeight m lam (false, b₂ i.1, k i.1)))
          (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbt : b₂ (eS j).1 = true := (Finset.mem_filter.mp (eS j).2).2
      simp only [M, (eS j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      cases hMj : M' j with
      | none => simp
      | some c => simp [hw_eq (eS j).1 c hbt]
    rw [← hW]
    exact le_optValue _ hM

/-- Binomial summation via `Fintype.prod_sum` for `(p₂ * r + (1 - p₂)) ^ m`. -/
private theorem sum_bernoulli_pow_card (m : ℕ) (p₂ r : ℝ) :
    (∑ b : Fin m → Bool,
      (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        r ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card) =
      (p₂ * r + (1 - p₂)) ^ m := by
  have hterm : ∀ b : Fin m → Bool,
      (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        r ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card =
      ∏ i : Fin m, if b i then p₂ * r else 1 - p₂ := by
    intro b
    have hr : r ^ (Finset.univ.filter fun i : Fin m ↦ b i = true).card =
        ∏ i : Fin m, if b i then r else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases b i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ if b then p₂ * r else 1 - p₂)]
  simp

/-- Binomial indicator sum for `card = 0`, `card = 1`, and `card = 2`. -/
private theorem sum_bernoulli_card_eq_zero (m : ℕ) (p₂ : ℝ) :
    (∑ b : Fin m → Bool,
      (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 0 then (1 : ℝ) else 0)) =
      (1 - p₂) ^ m := by
  rw [Finset.sum_eq_single (fun _ : Fin m ↦ false)]
  · simp
  · intro b _ hne
    have hne0 : (Finset.univ.filter fun i : Fin m ↦ b i = true).card ≠ 0 := by
      rw [Finset.card_ne_zero]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; funext i
      have hi : i ∉ Finset.univ.filter (fun j : Fin m ↦ b j = true) := by rw [hempty]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Bool.eq_false_iff.mpr hi
    simp [hne0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_bernoulli_card_eq_one (m : ℕ) (p₂ : ℝ) :
    (∑ b : Fin m → Bool,
      (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 1 then (1 : ℝ) else 0)) =
      (m : ℝ) * p₂ * (1 - p₂) ^ (m - 1) := by
  let emb : Fin m ↪ (Fin m → Bool) :=
    { toFun := fun j i ↦ decide (i = j)
      inj' := fun j₁ j₂ h ↦ by
        have := congrFun h j₁; simpa using this }
  have hemb : ∀ j i, emb j i = decide (i = j) := fun _ _ ↦ rfl
  let F : (Fin m → Bool) → ℝ := fun b ↦
    (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
      (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 1 then (1 : ℝ) else 0)
  change ∑ b, F b = _
  have hsub : (∑ b, F b) = ∑ j : Fin m, F (emb j) := by
    rw [← Finset.sum_map Finset.univ emb F]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hnot ↦ ?_
    by_cases hcard : (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 1
    · exfalso; apply hnot; rw [Finset.mem_map]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
      refine ⟨j, Finset.mem_univ _, ?_⟩
      funext i; rw [hemb]
      by_cases hij : i = j
      · subst hij
        have hmem : i ∈ Finset.univ.filter fun x : Fin m ↦ b x = true := by rw [hj]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        simp [hmem]
      · have hnotm : i ∉ Finset.univ.filter fun x : Fin m ↦ b x = true := by rw [hj]; simp [hij]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotm
        simp [hij, Bool.eq_false_iff.mpr hnotm]
    · simp [F, hcard]
  rw [hsub]
  have heach : ∀ j : Fin m, F (emb j) = p₂ * (1 - p₂) ^ (m - 1) := by
    intro j
    dsimp only [F]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ emb j i = true) = {j} := by
      ext i; simp [hemb]
    rw [hfilt, Finset.card_singleton, ite_eq_left rfl, mul_one]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hemb, decide_true, ↓reduceIte]
    congr 1
    have hrest : (∏ i ∈ Finset.univ.erase j, if decide (i = j) = true then p₂ else 1 - p₂) =
        ∏ _i ∈ Finset.univ.erase j, (1 - p₂) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_bernoulli_card_eq_two {m : ℕ} (hm : 2 ≤ m) (p₂ : ℝ) :
    (∑ b : Fin m → Bool,
      (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 2 then (1 : ℝ) else 0)) =
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * p₂ ^ 2 * (1 - p₂) ^ (m - 2) := by
  -- Double-count via ordered pairs `(j₁, j₂)` with `j₁ ≠ j₂`.
  have h2ind : ∀ b : Fin m → Bool,
      2 * (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 2 then (1 : ℝ) else 0) =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          if j₁ ≠ j₂ ∧ (Finset.univ.filter fun i : Fin m ↦ b i = true) =
            {j₁, j₂} then 1 else 0 := by
    intro b
    set S := Finset.univ.filter fun i : Fin m ↦ b i = true
    by_cases hc : S.card = 2
    · rw [ite_eq_left hc, mul_one]
      obtain ⟨a, c, hac, hS⟩ := Finset.card_eq_two.mp hc
      rw [hS]
      rw [Finset.sum_eq_add a c hac]
      · have h1 : (∑ j₂ : Fin m,
            if a ≠ j₂ ∧ ({a, c} : Finset (Fin m)) = {a, j₂} then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single c]
          · simp [hac]
          · intro j₂ _ hne
            have hnot : ¬ (a ≠ j₂ ∧ ({a, c} : Finset (Fin m)) = {a, j₂}) := by
              rintro ⟨_, heq⟩
              have hc_mem : c ∈ ({a, j₂} : Finset (Fin m)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
              rcases hc_mem with rfl | rfl
              · exact hac rfl
              · exact hne rfl
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : (∑ j₂ : Fin m,
            if c ≠ j₂ ∧ ({a, c} : Finset (Fin m)) = {c, j₂} then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp [hac.symm, Finset.pair_comm]
          · intro j₂ _ hne
            have hnot : ¬ (c ≠ j₂ ∧ ({a, c} : Finset (Fin m)) = {c, j₂}) := by
              rintro ⟨_, heq⟩
              have ha_mem : a ∈ ({c, j₂} : Finset (Fin m)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
              rcases ha_mem with rfl | rfl
              · exact hac rfl
              · exact hne rfl
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2]; norm_num
      · intro j₁ _ ⟨hja, hjc⟩
        refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
        have hnot : ¬ (j₁ ≠ j₂ ∧ ({a, c} : Finset (Fin m)) = {j₁, j₂}) := by
          rintro ⟨_, heq⟩
          have hj_mem : j₁ ∈ ({a, c} : Finset (Fin m)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with rfl | rfl <;> contradiction
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hc, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
      have hnot : ¬ (j₁ ≠ j₂ ∧ S = {j₁, j₂}) := by
        rintro ⟨hne, hS⟩; rw [hS] at hc; exact hc (Finset.card_pair hne)
      simp [hnot]
  suffices h2 : 2 * (∑ b : Fin m → Bool,
      (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 2 then (1 : ℝ) else 0)) =
      (m : ℝ) * ((m : ℝ) - 1) * p₂ ^ 2 * (1 - p₂) ^ (m - 2) by linarith
  rw [Finset.mul_sum]
  have hrew : ∀ b : Fin m → Bool,
      2 * ((∏ i : Fin m, if b i then p₂ else 1 - p₂) *
        (if (Finset.univ.filter fun i : Fin m ↦ b i = true).card = 2 then (1 : ℝ) else 0)) =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
          (if j₁ ≠ j₂ ∧ (Finset.univ.filter fun i : Fin m ↦ b i = true) =
            {j₁, j₂} then 1 else 0) := by
    intro b
    simp_rw [← Finset.mul_sum]
    rw [← h2ind b]; ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hswap : ∀ j₁ : Fin m,
      (∑ b : Fin m → Bool, ∑ j₂ : Fin m,
        (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
          (if j₁ ≠ j₂ ∧ (Finset.univ.filter fun i : Fin m ↦ b i = true) = {j₁, j₂} then 1 else 0)) =
      ∑ j₂ : Fin m, ∑ b : Fin m → Bool,
        (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
          (if j₁ ≠ j₂ ∧ (Finset.univ.filter fun i : Fin m ↦ b i = true) = {j₁, j₂} then 1 else 0) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  have hpair_sum : ∀ j₁ j₂ : Fin m,
      (∑ b : Fin m → Bool,
        (∏ i : Fin m, if b i then p₂ else 1 - p₂) *
          (if j₁ ≠ j₂ ∧ (Finset.univ.filter fun i : Fin m ↦ b i = true) = {j₁, j₂} then 1 else 0)) =
      if j₁ ≠ j₂ then p₂ ^ 2 * (1 - p₂) ^ (m - 2) else 0 := by
    intro j₁ j₂
    by_cases hne : j₁ ≠ j₂
    · simp only [ne_eq, hne, not_false_eq_true, true_and, ↓reduceIte]
      let b0 : Fin m → Bool := fun i ↦ decide (i = j₁ ∨ i = j₂)
      rw [Finset.sum_eq_single b0]
      · have hfilt : (Finset.univ.filter fun i : Fin m ↦ b0 i = true) = {j₁, j₂} := by
          ext i; simp [b0]
        rw [hfilt, ite_eq_left rfl, mul_one]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
        have hj2_er : j₂ ∈ Finset.univ.erase j₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hj2_er]
        simp only [b0, true_or, or_true, decide_true, ↓reduceIte]
        have hrest : (∏ i ∈ (Finset.univ.erase j₁).erase j₂,
            if decide (i = j₁ ∨ i = j₂) = true then p₂ else 1 - p₂) =
            ∏ _i ∈ (Finset.univ.erase j₁).erase j₂, (1 - p₂) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have h2 := Finset.ne_of_mem_erase hi
            have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [h1, h2]
        rw [hrest, Finset.prod_const, Finset.card_erase_of_mem hj2_er,
          Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
        have hsub : m - 1 - 1 = m - 2 := by omega
        rw [hsub]; ring
      · intro b _ hbne
        have hnot : (Finset.univ.filter fun i : Fin m ↦ b i = true) ≠ {j₁, j₂} := by
          intro heq
          apply hbne; funext i; dsimp only [b0]
          have hiff : b i = true ↔ i = j₁ ∨ i = j₂ := by
            have h1 : i ∈ Finset.univ.filter (fun x : Fin m ↦ b x = true) ↔
              i ∈ ({j₁, j₂} : Finset (Fin m)) := by
              rw [heq]
            simpa using h1
          cases hbi : b i <;> simp_all
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hne]
  simp_rw [hpair_sum]
  have hcount : ∀ j₁ : Fin m,
      (∑ j₂ : Fin m, if j₁ ≠ j₂ then p₂ ^ 2 * (1 - p₂) ^ (m - 2) else 0) =
      ((m : ℝ) - 1) * (p₂ ^ 2 * (1 - p₂) ^ (m - 2)) := by
    intro j₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    have hrest : (∑ j₂ ∈ Finset.univ.erase j₁,
        if j₁ ≠ j₂ then p₂ ^ 2 * (1 - p₂) ^ (m - 2) else 0) =
        ∑ _j₂ ∈ Finset.univ.erase j₁, (p₂ ^ 2 * (1 - p₂) ^ (m - 2)) :=
      Finset.sum_congr rfl fun j₂ hj₂ ↦ by simp [(Finset.ne_of_mem_erase hj₂).symm]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  simp_rw [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact closed-form finite-`m` offline expected maximum matching of `J_{m, λ, θ}` (`main.tex:657`)
for all `m ≥ 2`, `λ ≥ 1`, `θ ≤ m`. -/
theorem expectedOpt_iidAuction_eq {m : ℕ} (hm : 2 ≤ m) {lam theta : ℝ≥0}
    (hlam : 1 ≤ lam) (htheta : theta ≤ (m : ℝ≥0)) :
    expectedOpt diamondGraph (iidAuctionDist m (by omega) lam theta htheta) =
      ENNReal.ofReal (
        (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * ((lam : ℝ) * (m : ℝ)) +
        (1 - 1 / ((m : ℝ) ^ 2)) ^ m * (
          2 - 4 * (1 - 5 * (theta : ℝ) / (6 * (m : ℝ))) ^ m +
          2 * (1 - (theta : ℝ) / (m : ℝ)) ^ m -
          ((theta : ℝ) / 3) * (1 - (theta : ℝ) / (m : ℝ)) ^ (m - 1) -
          (1 / 36) * (1 - 1 / (m : ℝ)) * (theta : ℝ) ^ 2 *
            (1 - (theta : ℝ) / (m : ℝ)) ^ (m - 2))) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let p₁ : ℝ≥0 := 1 / ((m : ℝ≥0) ^ 2)
  let p₂ : ℝ≥0 := theta / (m : ℝ≥0)
  have hp₁ : p₁ ≤ 1 := by
    dsimp only [p₁]; rw [← NNReal.coe_le_coe]; push_cast
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [div_le_one (by positivity)]; nlinarith
  have hp₂ : p₂ ≤ 1 := by
    dsimp only [p₂]; rw [div_le_one (by exact_mod_cast (show 0 < m by omega))]; exact htheta
  have hlm_ge2 : (2 : ℝ≥0) ≤ lam * (m : ℝ≥0) := by
    have hm2 : (2 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
    calc (2 : ℝ≥0) = 1 * 2 := by ring
      _ ≤ lam * (m : ℝ≥0) := mul_le_mul' hlam hm2
  have hdist : iidAuctionDist m hm1 lam theta htheta =
      fun _ ↦ (agentTriplePMF p₁ p₂ hp₁ hp₂).map (iidAgentWeight m lam) :=
    iidAuctionDist_eq_map m hm1 lam theta htheta hp₁ hp₂
  rw [hdist, expectedOpt_map, tsum_fintype]
  -- Biject `Fin m → Bool × Bool × Fin 6` with `(Fin m → Bool) × (Fin m → Bool) × (Fin m → Fin 6)`.
  let eqv : ((Fin m → Bool) × (Fin m → Bool) × (Fin m → Fin 6)) ≃ (Fin m → Bool × Bool × Fin 6) :=
    { toFun := fun t i ↦ (t.1 i, t.2.1 i, t.2.2 i)
      invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2.1, fun i ↦ (z i).2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv eqv
    (fun t ↦ jointDist (fun _ ↦ agentTriplePMF p₁ p₂ hp₁ hp₂) (eqv t) *
      (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (eqv t i)) : ℝ≥0∞))
    (fun z ↦ jointDist (fun _ ↦ agentTriplePMF p₁ p₂ hp₁ hp₂) z *
      (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (z i)) : ℝ≥0∞))
    (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type]
  have hjoint_split : ∀ (b₁ b₂ : Fin m → Bool) (k : Fin m → Fin 6),
      jointDist (fun _ : Fin m ↦ agentTriplePMF p₁ p₂ hp₁ hp₂) (eqv (b₁, b₂, k)) =
        jointDist (fun _ : Fin m ↦ bernoulliPMF p₁ hp₁) b₁ *
        jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂ *
        jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k := by
    intro b₁ b₂ k
    simp only [jointDist_apply, agentTriplePMF_apply, eqv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  -- When `b₁ ≠ fun _ ↦ false`, `optValue = λ m` independently of `b₂, k`.
  have hopt_diag : ∀ (b₁ b₂ : Fin m → Bool) (k : Fin m → Fin 6),
      b₁ ≠ (fun _ ↦ false) →
      optValue diamondGraph (fun i ↦ iidAgentWeight m lam (b₁ i, b₂ i, k i)) = lam * (m : ℝ≥0) := by
    intro b₁ b₂ k hb1
    have hex : ∃ i₀ : Fin m, b₁ i₀ = true := by
      by_contra hall; push Not at hall
      apply hb1; funext i; exact Bool.eq_false_iff.mpr (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    refine optValue_eq_of_exists _ ?_ ?_
    · intro M hM
      by_cases hdiag : ∃ i, M i = some diagEdge
      · rcases hdiag with ⟨i, hi⟩
        have hother : ∀ j, j ≠ i → M j = none := by
          intro j hji
          cases hMj : M j with
          | none => rfl
          | some e => exact (not_edgesDisjoint_diagEdge e (hM i j hji.symm diagEdge e hi hMj)).elim
        rw [allocationWeight_eq_sum]
        rw [Finset.sum_eq_single i]
        · simp only [hi, Option.elim_some, iidAgentWeight_diagEdge]
          split_ifs <;> simp
        · intro j _ hj; simp [hother j hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · push Not at hdiag
        -- No agent takes `diagEdge`: weight on every other edge is identical to `b₁ = all false`,
        -- hence `≤ 2 ≤ λ m` (by `optValue_diamond_no_diag_eq_c4` and Lemma 1(c)'s `≤ 2` bound).
        have heq : allocationWeight (fun i ↦ iidAgentWeight m lam (b₁ i, b₂ i, k i)) M =
            allocationWeight (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) M := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases hMi : M i with
          | none => rfl
          | some e =>
            have hne_d : e ≠ diagEdge := fun h ↦ hdiag i (by rw [hMi, h])
            simp only [Option.elim_some, iidAgentWeight_of_ne_diag _ _ _ _ _ hne_d]
        rw [heq]
        have hle := le_optValue (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) hM
        rw [optValue_diamond_no_diag_eq_c4 b₂ k] at hle
        -- Upper bound by 2 via `lemma_1c` / `c4_optValue_le_two` (or direct 4-vertex matching
        -- bound).
        have hle2 : optValue cycle4Graph
            (fun j : Fin (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card ↦
              c4PairWeight (k (((Fintype.equivFinOfCardEq
                (Fintype.card_coe (Finset.univ.filter fun i : Fin m ↦ b₂ i =
                  true))).symm j).1))) ≤ 2 := by
          refine optValue_le _ fun N hN ↦ ?_
          -- Any feasible matching on 4 vertices has at most 2 edges of weight ≤ 1.
          have hcard2 : (Finset.univ.filter fun j ↦ (N j).isSome).card ≤ 2 := by
            let act := Finset.univ.filter fun j ↦ (N j).isSome
            change act.card ≤ 2
            let ev : cycle4Graph.edgeSet → Finset (Fin 4) := fun e ↦
              Finset.univ.filter fun v : Fin 4 ↦ v ∈ (e : Sym2 (Fin 4))
            have hev2 : ∀ e : cycle4Graph.edgeSet, (ev e).card = 2 := by
              intro e; rcases cycle4Graph_edge_cases e with ⟨x, rfl⟩; fin_cases x <;> decide
            let f := fun j ↦ (N j).elim ∅ ev
            have hdisj : Set.PairwiseDisjoint (act : Set _) f := by
              intro a ha b hb hab
              rw [Finset.mem_coe, Finset.mem_filter] at ha hb
              cases hNa : N a with
              | none => simp [hNa] at ha
              | some ea =>
                cases hNb : N b with
                | none => simp [hNb] at hb
                | some eb =>
                  simp only [Function.onFun, f, hNa, hNb, Option.elim_some]
                  rw [Finset.disjoint_left]
                  intro v hva hvb
                  simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
                  exact hN a b hab ea eb hNa hNb v hva hvb
            have hsum := Finset.card_biUnion hdisj
            have hle4 : (act.biUnion f).card ≤ (Finset.univ : Finset (Fin 4)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            have he2 : ∀ a ∈ act, (f a).card = 2 := by
              intro a ha; rw [Finset.mem_filter] at ha
              cases hNa : N a with
              | none => simp [hNa] at ha
              | some e => simp [f, hNa, hev2 e]
            rw [Finset.sum_congr rfl he2, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
            have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
            omega
          calc
            _ ≤ ∑ j, if (N j).isSome then (1 : ℝ≥0) else 0 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                cases N j with
                | none => simp
                | some e =>
                  simp only [Option.elim_some, Option.isSome_some, ↓reduceIte]
                  exact c4PairWeight_le_one _ e
            _ = ((Finset.univ.filter fun j ↦ (N j).isSome).card : ℝ≥0) := by rw [Finset.sum_boole]
            _ ≤ 2 := by exact_mod_cast hcard2
        exact le_trans (le_trans hle hle2) hlm_ge2
    · refine ⟨fun i ↦ if i = i₀ then some diagEdge else none, ?_, ?_⟩
      · intro i₁ i₂ hne e₁ e₂ h₁ h₂
        dsimp only at h₁ h₂
        by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
        · exact (hne (h1.trans h2.symm)).elim
        · simp [h2] at h₂
        · simp [h1] at h₁
        · simp [h1] at h₁
      · rw [allocationWeight_eq_sum]
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte, Option.elim_some, iidAgentWeight_diagEdge, hi₀]
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
  -- Compute the inner `(b₂, k)` expectation when `b₁ = fun _ ↦ false`.
  have hinner_k : ∀ b₂ : Fin m → Bool,
      (∑ k : Fin m → Fin 6,
        jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k *
          (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) : ℝ≥0∞)) =
      ENNReal.ofReal (iidCycleOptVal (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card) := by
    intro b₂
    set S := Finset.univ.filter fun i : Fin m ↦ b₂ i = true
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let eSc : Fin (Sᶜ).card ≃ (Sᶜ : Finset (Fin m)) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
    -- Split `k : Fin m → Fin 6` into `(kS : Fin S.card → Fin 6) × (kSc : Fin (Sᶜ).card → Fin 6)`.
    let eqk : ((Fin S.card → Fin 6) × (Fin (Sᶜ).card → Fin 6)) ≃ (Fin m → Fin 6) :=
      { toFun := fun p i ↦
          if hi : i ∈ S then p.1 (eS.symm ⟨i, hi⟩)
          else p.2 (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)
        invFun := fun k ↦ (fun j ↦ k (eS j).1, fun j ↦ k (eSc j).1)
        left_inv := fun ⟨k1, k2⟩ ↦ Prod.ext
          (by funext j; simp [(eS j).2])
          (by funext j
              have hnot : (eSc j).1 ∉ S := Finset.mem_compl.mp (eSc j).2
              simp [hnot])
        right_inv := fun k ↦ by
          funext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi] }
    rw [← Fintype.sum_equiv eqk
      (fun p ↦ jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) (eqk p) *
        (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (false, b₂ i, eqk p i)) : ℝ≥0∞))
      (fun k ↦ jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k *
        (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (false, b₂ i, k i)) : ℝ≥0∞))
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    have hsplit_k : ∀ (k1 : Fin S.card → Fin 6) (k2 : Fin (Sᶜ).card → Fin 6),
        jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) (eqk (k1, k2)) =
          jointDist (fun _ : Fin S.card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k1 *
          jointDist (fun _ : Fin (Sᶜ).card ↦
            Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k2 := by
      intro k1 k2
      simp only [jointDist_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, ← pow_add]
      congr 1
      have hcard := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at hcard
      exact hcard.symm
    have hopt_k : ∀ (k1 : Fin S.card → Fin 6) (k2 : Fin (Sᶜ).card → Fin 6),
        optValue diamondGraph (fun i ↦ iidAgentWeight m lam (false, b₂ i, eqk (k1, k2) i)) =
          optValue cycle4Graph (fun j : Fin S.card ↦ c4PairWeight (k1 j)) := by
      intro k1 k2
      rw [optValue_diamond_no_diag_eq_c4 b₂ (eqk (k1, k2))]
      congr 1; funext j; simp [eqk, eS]
    have hsum_k2 :
        (∑ k2 : Fin (Sᶜ).card → Fin 6,
          jointDist (fun _ : Fin (Sᶜ).card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k2) =
            1 := by
      have h := PMF.tsum_coe (jointDist (fun _ : Fin (Sᶜ).card ↦
        Cslib.Probability.PMF.uniformOfFintype (Fin 6)))
      rwa [tsum_fintype] at h
    have hrew : ∀ (k1 : Fin S.card → Fin 6),
        (∑ k2 : Fin (Sᶜ).card → Fin 6,
          jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) (eqk (k1,
            k2)) *
            (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (false, b₂ i, eqk (k1,
              k2) i)) : ℝ≥0∞)) =
        jointDist (fun _ : Fin S.card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k1 *
          (optValue cycle4Graph (fun j : Fin S.card ↦ c4PairWeight (k1 j)) : ℝ≥0∞) := by
      intro k1
      simp_rw [hsplit_k, hopt_k]
      have hcomm : ∀ k2,
          jointDist (fun _ : Fin S.card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k1 *
            jointDist (fun _ : Fin (Sᶜ).card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k2 *
            (optValue cycle4Graph (fun j : Fin S.card ↦ c4PairWeight (k1 j)) : ℝ≥0∞) =
          jointDist (fun _ : Fin (Sᶜ).card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k2 *
            (jointDist (fun _ : Fin S.card ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k1 *
              (optValue cycle4Graph (fun j : Fin S.card ↦ c4PairWeight (k1 j)) : ℝ≥0∞)) := by
        intro k2; ac_rfl
      simp_rw [hcomm, ← Finset.sum_mul, hsum_k2, one_mul]
    simp_rw [hrew]
    have hlem := lemma_1c_offline_opt S.card
    rw [iidCycleDist_eq_map, expectedOpt_map, tsum_fintype] at hlem
    exact hlem
  -- Now evaluate the `b₂` sum of `iidCycleOptVal (S b₂).card` in closed form.
  set binVal : ℝ :=
    2 - 4 * (1 - 5 * (theta : ℝ) / (6 * (m : ℝ))) ^ m +
    2 * (1 - (theta : ℝ) / (m : ℝ)) ^ m -
    ((theta : ℝ) / 3) * (1 - (theta : ℝ) / (m : ℝ)) ^ (m - 1) -
    (1 / 36) * (1 - 1 / (m : ℝ)) * (theta : ℝ) ^ 2 *
      (1 - (theta : ℝ) / (m : ℝ)) ^ (m - 2)
  have hbin_nonneg : 0 ≤ binVal ∧
      (∑ b₂ : Fin m → Bool,
        jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂ *
          ENNReal.ofReal (iidCycleOptVal (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card)) =
      ENNReal.ofReal binVal := by
    have hopt_nonneg : ∀ t : ℕ, 0 ≤ iidCycleOptVal t := iidCycleOptVal_nonneg
    have hterm_real : ∀ b₂ : Fin m → Bool,
        jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂ *
          ENNReal.ofReal (iidCycleOptVal (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card) =
        ENNReal.ofReal ((∏ i : Fin m, if b₂ i then (p₂ : ℝ) else 1 - (p₂ : ℝ)) *
          iidCycleOptVal (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card) := by
      intro b₂
      have hprod : jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂ =
          ENNReal.ofReal (∏ i : Fin m, if b₂ i then (p₂ : ℝ) else 1 - (p₂ : ℝ)) := by
        rw [jointDist_apply]
        have hnn : (∏ i : Fin m, bernoulliPMF p₂ hp₂ (b₂ i)) =
            ((∏ i : Fin m, if b₂ i then p₂ else 1 - p₂ : ℝ≥0) : ℝ≥0∞) := by
          have hcoe_prod : ∀ (s : Finset (Fin m)) (g : Fin m → ℝ≥0),
              ((∏ i ∈ s, g i : ℝ≥0) : ℝ≥0∞) = ∏ i ∈ s, (g i : ℝ≥0∞) := fun s g ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, ENNReal.coe_mul, ih]
          rw [hcoe_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [bernoulliPMF_apply]; split_ifs <;> rfl
        rw [hnn, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_prod]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases b₂ i
        · simp [NNReal.coe_sub hp₂]
        · simp
      have hprod0 : 0 ≤ ∏ i : Fin m, if b₂ i then (p₂ : ℝ) else 1 - (p₂ : ℝ) := by
        refine Finset.prod_nonneg fun i _ ↦ ?_
        cases b₂ i
        · simpa using hp₂
        · simp
      rw [hprod, ← ENNReal.ofReal_mul hprod0]
    have hreal_sum :
        (∑ b₂ : Fin m → Bool,
          (∏ i : Fin m, if b₂ i then (p₂ : ℝ) else 1 - (p₂ : ℝ)) *
            iidCycleOptVal (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card) = binVal := by
      simp_rw [iidCycleOptVal_eq_closed]
      have hsplit : ∀ b₂ : Fin m → Bool,
          let w := ∏ i : Fin m, if b₂ i then (p₂ : ℝ) else 1 - (p₂ : ℝ)
          let c := (Finset.univ.filter fun i : Fin m ↦ b₂ i = true).card
          w * (2 - 4 * (1 / 6 : ℝ) ^ c + (if c = 0 then 2 else 0) -
              (if c = 1 then 1 / 3 else 0) - (if c = 2 then 1 / 18 else 0)) =
            2 * (w * (1 : ℝ) ^ c) - 4 * (w * (1 / 6 : ℝ) ^ c) +
              2 * (w * (if c = 0 then 1 else 0)) -
              (1 / 3) * (w * (if c = 1 then 1 else 0)) -
              (1 / 18) * (w * (if c = 2 then 1 else 0)) := by
        intro b₂; dsimp only; split_ifs <;> ring
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_bernoulli_pow_card m (p₂ : ℝ) 1, sum_bernoulli_pow_card m (p₂ : ℝ) (1 / 6),
        sum_bernoulli_card_eq_zero m (p₂ : ℝ), sum_bernoulli_card_eq_one m (p₂ : ℝ),
        sum_bernoulli_card_eq_two hm (p₂ : ℝ)]
      have hp2_r : (p₂ : ℝ) = (theta : ℝ) / (m : ℝ) := by push_cast [p₂]; rfl
      rw [hp2_r]
      dsimp only [binVal]
      have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have h1 : (theta : ℝ) / (m : ℝ) * 1 + (1 - (theta : ℝ) / (m : ℝ)) = 1 := by ring
      have h6 : (theta : ℝ) / (m : ℝ) * (1 / 6) + (1 - (theta : ℝ) / (m : ℝ)) =
          1 - 5 * (theta : ℝ) / (6 * (m : ℝ)) := by field_simp [hne]; ring
      rw [h1, one_pow, h6]
      field_simp [hne]
      ring
    have hsum_nonneg : 0 ≤ binVal := by
      rw [← hreal_sum]
      refine Finset.sum_nonneg fun b₂ _ ↦ mul_nonneg ?_ (hopt_nonneg _)
      refine Finset.prod_nonneg fun i _ ↦ ?_
      cases b₂ i
      · simpa using hp₂
      · simp
    refine ⟨hsum_nonneg, ?_⟩
    simp_rw [hterm_real]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b₂ _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ by
        cases b₂ i
        · simpa using hp₂
        · simp) (hopt_nonneg _)), hreal_sum]
  -- Combine `b₁ = all false` and `b₁ ≠ all false` via `sum_jointDist_bernoulli_ite`.
  have hsum_b2_one :
      (∑ b₂ : Fin m → Bool, jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂) = 1 := by
    have h := PMF.tsum_coe (jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂))
    rwa [tsum_fintype] at h
  have hsum_k_one :
      (∑ k : Fin m → Fin 6,
        jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k) = 1 := by
    have h := PMF.tsum_coe (jointDist (fun _ : Fin m ↦
      Cslib.Probability.PMF.uniformOfFintype (Fin 6)))
    rwa [tsum_fintype] at h
  have houter : ∀ b₁ : Fin m → Bool,
      (∑ b₂ : Fin m → Bool, ∑ k : Fin m → Fin 6,
        jointDist (fun _ : Fin m ↦ agentTriplePMF p₁ p₂ hp₁ hp₂) (eqv (b₁, b₂, k)) *
          (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (eqv (b₁, b₂, k) i)) : ℝ≥0∞)) =
      jointDist (fun _ : Fin m ↦ bernoulliPMF p₁ hp₁) b₁ *
        (if b₁ = (fun _ ↦ false) then ENNReal.ofReal binVal
          else ((lam * (m : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
    intro b₁
    simp_rw [hjoint_split]
    have hre : ∀ (b₂ : Fin m → Bool) (k : Fin m → Fin 6),
        jointDist (fun _ : Fin m ↦ bernoulliPMF p₁ hp₁) b₁ *
          jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂ *
          jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k *
          (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (b₁ i, b₂ i, k i)) : ℝ≥0∞) =
        jointDist (fun _ : Fin m ↦ bernoulliPMF p₁ hp₁) b₁ *
          (jointDist (fun _ : Fin m ↦ bernoulliPMF p₂ hp₂) b₂ *
            (jointDist (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype (Fin 6)) k *
              (optValue diamondGraph (fun i ↦ iidAgentWeight m lam (b₁ i, b₂ i,
                k i)) : ℝ≥0∞))) := by
      intro b₂ k; ac_rfl
    simp_rw [eqv, Equiv.coe_fn_mk, hre, ← Finset.mul_sum]
    congr 1
    by_cases hb1 : b₁ = (fun _ ↦ false)
    · subst hb1
      simp only [↓reduceIte, hinner_k]
      exact hbin_nonneg.2
    · simp only [hb1, ↓reduceIte]
      simp_rw [hopt_diag b₁ _ _ hb1, ← Finset.sum_mul, hsum_k_one, one_mul, hsum_b2_one, one_mul]
  simp_rw [houter]
  rw [sum_jointDist_bernoulli_ite m p₁ hp₁]
  have h1p1_coe : ((1 - p₁ : ℝ≥0) : ℝ) = 1 - 1 / ((m : ℝ) ^ 2) := by
    rw [NNReal.coe_sub hp₁]; push_cast [p₁]; rfl
  have h1p1_nonneg : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) ^ 2) := h1p1_coe ▸ (1 - p₁).2
  have h1p1_le : (1 : ℝ) - 1 / ((m : ℝ) ^ 2) ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2) by positivity]
  have hpow_le1 : (1 - 1 / ((m : ℝ) ^ 2)) ^ m ≤ 1 := pow_le_one₀ h1p1_nonneg h1p1_le
  rw [h1p1_coe, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hpow_le1),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) hbin_nonneg.1)
      (mul_nonneg (sub_nonneg.mpr hpow_le1) (by positivity))]
  congr 1
  push_cast [h1p1_coe]
  ring

/-! ### Asymptotic Convergence of Offline OPT & Parametric Theorem 2(c) -/

private theorem tendsto_iidOpt_fin (lam theta : ℝ) :
    Tendsto (fun m : ℕ ↦
      (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ)) +
      (1 - 1 / ((m : ℝ) ^ 2)) ^ m * (
        2 - 4 * (1 - 5 * theta / (6 * (m : ℝ))) ^ m +
        2 * (1 - theta / (m : ℝ)) ^ m -
        (theta / 3) * (1 - theta / (m : ℝ)) ^ (m - 1) -
        (1 / 36) * (1 - 1 / (m : ℝ)) * theta ^ 2 *
          (1 - theta / (m : ℝ)) ^ (m - 2))) atTop (𝓝 (iidOptLimit lam theta)) := by
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  -- 1) `(1 - 1 / m²)^m → 1`
  have hpow1 : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) ^ 2)) ^ m) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m : ℕ ↦ 1 - 1 / (m : ℝ))
      (h := fun _ ↦ (1 : ℝ)) (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (sq_pos_of_pos hm_pos)]; nlinarith
      have hb := one_add_mul_le_pow (a := -(1 / ((m : ℝ) ^ 2))) (by linarith) m
      have hmul : (m : ℝ) * -(1 / ((m : ℝ) ^ 2)) = -(1 / (m : ℝ)) := by
        field_simp [ne_of_gt hm_pos]
      rw [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
      exact hb
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (sq_pos_of_pos hm_pos)]; nlinarith
      exact pow_le_one₀ (by linarith) (by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2) by positivity])
  -- 2) `(1 - (1 - 1 / m²)^m) * m → 1`
  have hdiag : Tendsto (fun m : ℕ ↦ (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (m : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m : ℕ ↦ 1 - 1 / (m : ℝ))
      (h := fun _ ↦ (1 : ℝ)) (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h := bernoulli_offline_lower_bound hm (lam := 1) (c := 0) zero_le_one le_rfl
      linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 1 / ((m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (sq_pos_of_pos hm_pos)]; nlinarith
      have hb := one_add_mul_le_pow (a := -(1 / ((m : ℝ) ^ 2))) (by linarith) m
      have hmul : (m : ℝ) * -(1 / ((m : ℝ) ^ 2)) = -(1 / (m : ℝ)) := by
        field_simp [ne_of_gt hm_pos]
      rw [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
      have hmul2 : (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (m : ℝ) ≤ (1 / (m : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hm_pos)
      rw [one_div_mul_cancel (ne_of_gt hm_pos)] at hmul2
      exact hmul2
  -- 3) `(1 - 5 θ / (6 m))^m → exp(-5 θ / 6)` and `(1 - θ / m)^m → exp(-θ)`
  have h56 : Tendsto (fun m : ℕ ↦ (1 - 5 * theta / (6 * (m : ℝ))) ^ m) atTop
      (𝓝 (Real.exp (-(5 * theta / 6)))) := by
    have h := Real.tendsto_one_add_div_pow_exp (-(5 * theta / 6))
    refine h.congr fun m ↦ ?_
    congr 1; ring
  have hth0 : Tendsto (fun m : ℕ ↦ (1 - theta / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp (-theta))) := by
    have h := Real.tendsto_one_add_div_pow_exp (-theta)
    refine h.congr fun m ↦ ?_
    congr 1; ring
  have hbase : Tendsto (fun m : ℕ ↦ 1 - theta / (m : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ ↦ theta * (1 / (m : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul theta
    have h2 : Tendsto (fun m : ℕ ↦ 1 - theta * (1 / (m : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h
    refine h2.congr fun m ↦ ?_; ring
  have hth1 : Tendsto (fun m : ℕ ↦ (1 - theta / (m : ℝ)) ^ (m - 1)) atTop
      (𝓝 (Real.exp (-theta))) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (1 - theta / (m : ℝ)) ^ m / (1 - theta / (m : ℝ))) atTop
        (𝓝 (Real.exp (-theta) / 1)) := hth0.div hbase one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (|theta| + 2))] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : |theta| + 2 ≤ (m : ℝ) := Nat.le_of_ceil_le hm
      linarith [abs_nonneg theta]
    have hne : 1 - theta / (m : ℝ) ≠ 0 := by
      have hle : |theta| + 2 ≤ (m : ℝ) := Nat.le_of_ceil_le hm
      have habs : theta ≤ |theta| := le_abs_self theta
      have hlt : theta / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by linarith)
      linarith
    have hm1 : m = (m - 1) + 1 := by
      have : 1 ≤ m := by
        have : (2 : ℝ) ≤ (m : ℝ) := by linarith [Nat.le_of_ceil_le hm, abs_nonneg theta]
        have : (1 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast le_of_lt this
      omega
    have hpow : (1 - theta / (m : ℝ)) ^ m =
        (1 - theta / (m : ℝ)) ^ (m - 1) * (1 - theta / (m : ℝ)) := by
      conv_lhs => arg 2; rw [hm1]
      exact pow_succ (1 - theta / (m : ℝ)) (m - 1)
    rw [hpow, mul_div_cancel_right₀ _ hne]
  have hth2 : Tendsto (fun m : ℕ ↦ (1 - theta / (m : ℝ)) ^ (m - 2)) atTop
      (𝓝 (Real.exp (-theta))) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (1 - theta / (m : ℝ)) ^ (m - 1) / (1 - theta / (m : ℝ))) atTop
        (𝓝 (Real.exp (-theta) / 1)) := hth1.div hbase one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (|theta| + 3))] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : |theta| + 3 ≤ (m : ℝ) := Nat.le_of_ceil_le hm
      linarith [abs_nonneg theta]
    have hne : 1 - theta / (m : ℝ) ≠ 0 := by
      have hle : |theta| + 3 ≤ (m : ℝ) := Nat.le_of_ceil_le hm
      have habs : theta ≤ |theta| := le_abs_self theta
      have hlt : theta / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by linarith)
      linarith
    have hm2 : m - 1 = (m - 2) + 1 := by
      have : 2 ≤ m := by
        have : (2 : ℝ) ≤ (m : ℝ) := by linarith [Nat.le_of_ceil_le hm, abs_nonneg theta]
        exact_mod_cast this
      omega
    have hpow : (1 - theta / (m : ℝ)) ^ (m - 1) =
        (1 - theta / (m : ℝ)) ^ (m - 2) * (1 - theta / (m : ℝ)) := by
      conv_lhs => rw [hm2]
      exact pow_succ (1 - theta / (m : ℝ)) (m - 2)
    rw [hpow, mul_div_cancel_right₀ _ hne]
  have hlim_first :
      Tendsto (fun m : ℕ ↦ (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ))) atTop (𝓝 lam) := by
    have h := hdiag.const_mul lam
    rw [mul_one] at h
    refine h.congr fun m ↦ ?_; ring
  have h1m : Tendsto (fun m : ℕ ↦ 1 - 1 / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hlim_inner :
      Tendsto (fun m : ℕ ↦
        2 - 4 * (1 - 5 * theta / (6 * (m : ℝ))) ^ m +
        2 * (1 - theta / (m : ℝ)) ^ m -
        (theta / 3) * (1 - theta / (m : ℝ)) ^ (m - 1) -
        (1 / 36) * (1 - 1 / (m : ℝ)) * theta ^ 2 *
          (1 - theta / (m : ℝ)) ^ (m - 2)) atTop
        (𝓝 (2 - 4 * Real.exp (-(5 * theta / 6)) + 2 * Real.exp (-theta) -
          (theta / 3) * Real.exp (-theta) - (1 / 36) * 1 * theta ^ 2 * Real.exp (-theta))) :=
    ((((tendsto_const_nhds.sub (h56.const_mul 4)).add (hth0.const_mul 2)).sub
      (hth1.const_mul (theta / 3))).sub (((h1m.const_mul (1 / 36)).mul_const (theta ^ 2)).mul hth2))
  have hlim_all := hlim_first.add (hpow1.mul hlim_inner)
  have hlim_eq :
      lam + 1 * (2 - 4 * Real.exp (-(5 * theta / 6)) + 2 * Real.exp (-theta) -
        (theta / 3) * Real.exp (-theta) - (1 / 36) * 1 * theta ^ 2 * Real.exp (-theta)) =
      iidOptLimit lam theta := by
    rw [iidOptLimit_eq_expanded]
    ring
  rwa [hlim_eq] at hlim_all

/-- **Theorem 2(c) (parametric)**: for every `λ ≥ 1`, `θ > 0` with `iidSStar lam theta < 1` and
`0 < iidOptLimit lam theta`, and every `γ > iidRatio lam theta`, there exists a finite prophet IID
2-bounded auction instance `J_{m, λ, θ}` on `diamondGraph` on which no online algorithm achieves
competitive ratio `γ` under **any** arrival order (and in particular under random order). -/
theorem theorem_2c_prophet_iid_auction_parametric {lam theta : ℝ}
    (hlam : 1 ≤ lam) (hth : 0 < theta) (hs : iidSStar lam theta < 1)
    (hopt_lim_pos : 0 < iidOptLimit lam theta)
    {γ : ℝ} (hγ : iidRatio lam theta < γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lamNN thetaNN : ℝ≥0) (ht : thetaNN ≤ (m : ℝ≥0)),
      IsIID (iidAuctionDist m hm lamNN thetaNN ht) ∧
      0 < expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht) ∧
      expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht) ≠ ⊤ ∧
      (∀ (order : List (Fin m)), order.length = m →
        ∀ alg : OnlineAlgorithm diamondGraph (Fin m),
          expectedWeightOrder (iidAuctionDist m hm lamNN thetaNN ht) order alg <
            ENNReal.ofReal γ * expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht)) ∧
      (∀ alg : OnlineAlgorithm diamondGraph (Fin m),
        expectedWeightRandomOrder (iidAuctionDist m hm lamNN thetaNN ht) alg <
          ENNReal.ofReal γ * expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht)) := by
  have hlam0 : 0 < lam := by linarith
  have hα_pos : 0 < iidAlphaLimit lam theta := iidAlphaLimit_pos hlam0 hth hs
  have hγpos : 0 < γ := lt_trans (div_pos hα_pos hopt_lim_pos) hγ
  have hgap : 0 < γ * iidOptLimit lam theta - iidAlphaLimit lam theta := by
    have := (div_lt_iff₀ hopt_lim_pos).mp hγ; linarith
  set C : ℝ := 2 + lam * theta + theta ^ 2 / 2 + theta ^ 3 / 4
  let optSeq : ℕ → ℝ := fun m ↦
    (1 - (1 - 1 / ((m : ℝ) ^ 2)) ^ m) * (lam * (m : ℝ)) +
    (1 - 1 / ((m : ℝ) ^ 2)) ^ m * (
      2 - 4 * (1 - 5 * theta / (6 * (m : ℝ))) ^ m +
      2 * (1 - theta / (m : ℝ)) ^ m -
      (theta / 3) * (1 - theta / (m : ℝ)) ^ (m - 1) -
      (1 / 36) * (1 - 1 / (m : ℝ)) * theta ^ 2 *
        (1 - theta / (m : ℝ)) ^ (m - 2))
  have htend_opt : Tendsto optSeq atTop (𝓝 (iidOptLimit lam theta)) := tendsto_iidOpt_fin lam theta
  have htend_diff : Tendsto (fun m : ℕ ↦ γ * optSeq m - (iidAlphaLimit lam theta + C / (m : ℝ)))
      atTop (𝓝 (γ * iidOptLimit lam theta - iidAlphaLimit lam theta)) := by
    have hC : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (𝓝 0) := by
      have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul C
      rw [mul_zero] at h
      exact h.congr fun m ↦ by ring
    have h2 : Tendsto (fun m : ℕ ↦ iidAlphaLimit lam theta + C / (m : ℝ)) atTop
        (𝓝 (iidAlphaLimit lam theta)) := by
      simpa using tendsto_const_nhds.add hC
    exact (htend_opt.const_mul γ).sub h2
  have hev_diff : ∀ᶠ m : ℕ in atTop, 0 < γ * optSeq m - (iidAlphaLimit lam theta + C / (m : ℝ)) :=
    htend_diff.eventually (lt_mem_nhds hgap)
  have hev_opt : ∀ᶠ m : ℕ in atTop, 0 < optSeq m :=
    htend_opt.eventually (lt_mem_nhds hopt_lim_pos)
  have hev_m : ∀ᶠ m : ℕ in atTop, max 2 (Nat.ceil theta) ≤ m := eventually_ge_atTop _
  obtain ⟨m, hm_ge, hopt_pos, hdiff_pos⟩ := (hev_m.and (hev_opt.and hev_diff)).exists
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm1 : 1 ≤ m := by omega
  have hth_le : theta ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil theta) (by exact_mod_cast le_trans (le_max_right _ _) hm_ge)
  let lamNN : ℝ≥0 := ⟨lam, by linarith⟩
  let thetaNN : ℝ≥0 := ⟨theta, by linarith⟩
  have hlamNN1 : 1 ≤ lamNN := hlam
  have htNN : thetaNN ≤ (m : ℝ≥0) := hth_le
  have hopt_eq : expectedOpt diamondGraph (iidAuctionDist m hm1 lamNN thetaNN htNN) =
      ENNReal.ofReal (optSeq m) := expectedOpt_iidAuction_eq hm2 hlamNN1 htNN
  have horder_lt : ∀ (order : List (Fin m)), order.length = m →
      ∀ alg : OnlineAlgorithm diamondGraph (Fin m),
        expectedWeightOrder (iidAuctionDist m hm1 lamNN thetaNN htNN) order alg <
          ENNReal.ofReal γ * expectedOpt diamondGraph (iidAuctionDist m hm1 lamNN thetaNN htNN)
            := by
    intro order hlen alg
    rw [expectedWeightOrder_eq, hopt_eq, ← ENNReal.ofReal_mul (le_of_lt hγpos)]
    have h1 := iidAuction_online_free_le (lam := lamNN) hm1 htNN alg order []
      (fun v ↦ not_vertUsed_nil v)
    rw [hlen] at h1
    refine lt_of_le_of_lt h1 ?_
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγpos hopt_pos)).mpr ?_
    have h2 := iidA_self_le_iidAlpha_add hm1 hlam0 hth hth_le
    rw [iidAlpha_eq_limit hlam0 hth hs] at h2
    exact lt_of_le_of_lt h2 (by dsimp only [C] at hdiff_pos; linarith)
  refine ⟨m, hm1, lamNN, thetaNN, htNN, isIID_iidAuctionDist m hm1 lamNN thetaNN htNN, ?_, ?_,
    horder_lt, ?_⟩
  · rw [hopt_eq]; exact ENNReal.ofReal_pos.mpr hopt_pos
  · rw [hopt_eq]; exact ENNReal.ofReal_ne_top
  · intro alg
    let _ : Nonempty (Fin (Fintype.card (Fin m)) ≃ Fin m) := ⟨(Fintype.equivFin (Fin m)).symm⟩
    rw [expectedWeightRandomOrder_eq_tsum_uniform, hopt_eq, ← ENNReal.ofReal_mul (le_of_lt hγpos)]
    have hbound : ∀ σ : Fin (Fintype.card (Fin m)) ≃ Fin m,
        expectedWeightOrder (iidAuctionDist m hm1 lamNN thetaNN htNN) (List.ofFn σ) alg ≤
          ENNReal.ofReal (iidAlphaLimit lam theta + C / (m : ℝ)) := by
      intro σ
      rw [expectedWeightOrder_eq]
      have h1 := iidAuction_online_free_le (lam := lamNN) hm1 htNN alg (List.ofFn σ) []
        (fun v ↦ not_vertUsed_nil v)
      have hlen : (List.ofFn σ).length = m := by simp
      rw [hlen] at h1
      have h2 := iidA_self_le_iidAlpha_add hm1 hlam0 hth hth_le
      rw [iidAlpha_eq_limit hlam0 hth hs] at h2
      exact le_trans h1 (ENNReal.ofReal_le_ofReal h2)
    calc
      _ ≤ ∑' σ : Fin (Fintype.card (Fin m)) ≃ Fin m,
            Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card (Fin m)) ≃ Fin m) σ *
              ENNReal.ofReal (iidAlphaLimit lam theta + C / (m : ℝ)) := by
          refine tsum_le_tsum fun σ ↦ ?_; gcongr; exact hbound σ
      _ = ENNReal.ofReal (iidAlphaLimit lam theta + C / (m : ℝ)) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ < ENNReal.ofReal (γ * optSeq m) :=
          (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγpos hopt_pos)).mpr (by linarith)

/-! ### Certified Numerical Evaluation at `λ = 14737 / 10000`, `θ = 28224 / 10000` -/

private theorem exp_le_taylor8 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
        x ^ 6 / 720 + x ^ 7 / 5040) + x ^ 8 * 9 / 322560 := by
  have hb := Real.exp_bound' h0 h1 (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  linarith

private theorem exp_le_taylor9 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
        x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320) + x ^ 9 * 10 / 3265920 := by
  have hb := Real.exp_bound' h0 h1 (n := 9) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  linarith

private theorem taylor9_le_exp {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 ≤ Real.exp x := by
  have hb := Real.sum_le_exp_of_nonneg h0 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  linarith

/-- Certified numerical bounds at the paper's parameters `(λ, θ) = (1.4737, 2.8224)`:
`s⋆ < 1`, `0 < iidOptLimit λ θ`, and `iidRatio λ θ < 0.686641` strictly. -/
theorem iidRatio_witness_lt :
    iidSStar (14737 / 10000) (28224 / 10000) < 1 ∧
    0 < iidOptLimit (14737 / 10000) (28224 / 10000) ∧
    iidRatio (14737 / 10000) (28224 / 10000) < (686641 : ℝ) / 1000000 := by
  set lam : ℝ := 14737 / 10000
  set th : ℝ := 28224 / 10000
  set s := Real.sqrt (4 * lam ^ 2 + th ^ 2)
  set u := (th + s) / (2 * lam)
  have hs_lo : (408082203 : ℝ) / 100000000 < s := by
    rw [Real.lt_sqrt (by norm_num)]; dsimp only [lam, th]; norm_num
  have hs_hi : s < (408082204 : ℝ) / 100000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp only [lam, th]; norm_num
  have hu_lo : (th + 408082203 / 100000000) / (2 * lam) < u := by
    dsimp only [u]; exact div_lt_div_of_pos_right (by linarith) (by dsimp only [lam]; norm_num)
  have hu_hi : u < (th + 408082204 / 100000000) / (2 * lam) := by
    dsimp only [u]; exact div_lt_div_of_pos_right (by linarith) (by dsimp only [lam]; norm_num)
  have hu_pos : 0 < u := by
    have h0 : (0 : ℝ) < (th + 408082203 / 100000000) / (2 * lam) := by
      dsimp only [lam, th]; norm_num
    exact lt_trans h0 hu_lo
  -- Lower bound on `log u`: `L = 0.85106483 < log u` via `exp(L/4)^4 < u`.
  set L : ℝ := 85106483 / 100000000
  have heL4 : Real.exp (L / 4) ≤ 618547697 / 500000000 := by
    refine le_trans (exp_le_taylor8 (by dsimp only [L]; norm_num) (by dsimp only [L]; norm_num)) ?_
    dsimp only [L]; norm_num
  have heL : Real.exp L < u := by
    have hpow : Real.exp L = (Real.exp (L / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : (Real.exp (L / 4)) ^ 4 ≤ (618547697 / 500000000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) heL4 4
    have hrat : (618547697 / 500000000 : ℝ) ^ 4 < (th + 408082203 / 100000000) / (2 * lam) := by
      dsimp only [lam, th]; norm_num
    linarith
  have hlog_lo : L < Real.log u := (Real.lt_log_iff_exp_lt hu_pos).mpr heL
  -- Upper bound on `sStar < 1`: `log u < th / 2 = 1.4112` since `u < 2.4 < exp(1.4112)`.
  have hsStar_lt1 : iidSStar lam th < 1 := by
    rw [iidSStar_eq_mul_log]
    change (2 / th) * Real.log u < 1
    have hlog_hi : Real.log u < 1 := by
      rw [Real.log_lt_iff_lt_exp hu_pos]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg zero_le_one 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
        norm_num at this; linarith
      have hu24 : u < 5 / 2 := by
        have : (th + 408082204 / 100000000) / (2 * lam) < 5 / 2 := by dsimp only [lam, th]; norm_num
        linarith
      linarith
    have hth2 : (2 / th) * 1 < 1 := by dsimp only [th]; norm_num
    have : (2 / th) * Real.log u < (2 / th) * 1 :=
      mul_lt_mul_of_pos_left hlog_hi (by dsimp only [th]; norm_num)
    linarith
  -- Lower bound on `exp(-th)`: `59463059 / 1000000000 ≤ exp(-th)` via `exp(th/8) ≤ qth`.
  have heth8 : Real.exp (th / 8) ≤ 711523253 / 500000000 := by
    refine le_trans (exp_le_taylor9 (by dsimp only [th]; norm_num)
      (by dsimp only [th]; norm_num)) ?_
    dsimp only [th]; norm_num
  have heth_neg_lo : (59463059 : ℝ) / 1000000000 ≤ Real.exp (-th) := by
    have h8 : Real.exp th = (Real.exp (th / 8)) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hup : Real.exp th ≤ (711523253 / 500000000 : ℝ) ^ 8 := by
      rw [h8]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) heth8 8
    rw [Real.exp_neg]
    have hrat : (59463059 : ℝ) / 1000000000 * (711523253 / 500000000 : ℝ) ^ 8 ≤ 1 := by norm_num
    have hmul : (59463059 : ℝ) / 1000000000 * Real.exp th ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hup (by norm_num)) hrat
    rw [← one_div, le_div_iff₀ (Real.exp_pos th)]
    exact hmul
  -- Upper bound on `exp(-5*th/6)`: `exp(-5*th/6) ≤ 19035723 / 200000000` via `q56 ≤ exp(5*th/48)`.
  have he56_8 : (1341783903 : ℝ) / 1000000000 ≤ Real.exp (5 * th / 48) := by
    refine le_trans ?_ (taylor9_le_exp (by dsimp only [th]; norm_num))
    dsimp only [th]; norm_num
  have he56_neg_hi : Real.exp (-(5 * th / 6)) ≤ (19035723 : ℝ) / 200000000 := by
    have h8 : Real.exp (5 * th / 6) = (Real.exp (5 * th / 48)) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hlo : (1341783903 / 1000000000 : ℝ) ^ 8 ≤ Real.exp (5 * th / 6) := by
      rw [h8]; exact pow_le_pow_left₀ (by norm_num) he56_8 8
    rw [Real.exp_neg]
    have hrat : (1 : ℝ) ≤ (19035723 / 200000000 : ℝ) * (1341783903 / 1000000000 : ℝ) ^ 8 := by
      norm_num
    have hmul : 1 ≤ (19035723 / 200000000 : ℝ) * Real.exp (5 * th / 6) :=
      le_trans hrat (mul_le_mul_of_nonneg_left hlo (by norm_num))
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  -- Combine into `num < (686641 / 1000000) * den` and `0 < den`.
  have hnum_hi : iidAlphaLimit lam th <
      2 - 1 / ((th + 408082204 / 100000000) / (2 * lam)) + lam * (1 - (2 / th) * L) := by
    have hinv_u : 1 / ((th + 408082204 / 100000000) / (2 * lam)) <
        (2 * lam) / (th + s) := by
      have heq : (2 * lam) / (th + s) = 1 / u := by dsimp only [u]; rw [one_div_div]
      rw [heq]
      have hu_lo_pos : (0 : ℝ) < (th + 408082203 / 100000000) / (2 * lam) := by
        dsimp only [lam, th]; norm_num
      exact one_div_lt_one_div_of_lt (by linarith [hu_lo, hu_lo_pos]) hu_hi
    have hlog_mul : (2 / th) * L < (2 / th) * Real.log u :=
      mul_lt_mul_of_pos_left hlog_lo (by dsimp only [th]; norm_num)
    have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
    have hmul_lam : lam * ((2 / th) * L) < lam * ((2 / th) * Real.log u) :=
      mul_lt_mul_of_pos_left hlog_mul hlam_pos
    change 2 - (2 * lam) / (th + s) + lam * (1 - (2 / th) * Real.log u) < _
    linarith
  have hden_eq : iidOptLimit lam th =
      lam + 2 + (2 - th / 3 - th ^ 2 / 36) * Real.exp (-th) - 4 * Real.exp (-(5 * th / 6)) :=
    iidOptLimit_eq_expanded lam th
  have hc_pos : 0 < 2 - th / 3 - th ^ 2 / 36 := by dsimp only [th]; norm_num
  have hden_lo :
      lam + 2 + (2 - th / 3 - th ^ 2 / 36) * (59463059 / 1000000000 : ℝ) -
        4 * (19035723 / 200000000 : ℝ) ≤ iidOptLimit lam th := by
    rw [hden_eq]
    have h1 := mul_le_mul_of_nonneg_left heth_neg_lo (le_of_lt hc_pos)
    linarith
  have hden_pos : 0 < iidOptLimit lam th := by
    have hpos : (0 : ℝ) < lam + 2 + (2 - th / 3 - th ^ 2 / 36) * (59463059 / 1000000000 : ℝ) -
        4 * (19035723 / 200000000 : ℝ) := by dsimp only [lam, th]; norm_num
    exact lt_of_lt_of_le hpos hden_lo
  refine ⟨hsStar_lt1, hden_pos, ?_⟩
  rw [iidRatio_eq_div]
  rw [div_lt_iff₀ hden_pos]
  have hrat_final :
      2 - 1 / ((th + 408082204 / 100000000) / (2 * lam)) + lam * (1 - (2 / th) * L) <
      (686641 : ℝ) / 1000000 *
        (lam + 2 + (2 - th / 3 - th ^ 2 / 36) * (59463059 / 1000000000 : ℝ) -
          4 * (19035723 / 200000000 : ℝ)) := by
    dsimp only [lam, th, L]; norm_num
  have hden_scaled :
      (686641 : ℝ) / 1000000 *
        (lam + 2 + (2 - th / 3 - th ^ 2 / 36) * (59463059 / 1000000000 : ℝ) -
          4 * (19035723 / 200000000 : ℝ)) ≤
      (686641 : ℝ) / 1000000 * iidOptLimit lam th :=
    mul_le_mul_of_nonneg_left hden_lo (by norm_num)
  exact lt_of_lt_of_le (lt_trans hnum_hi hrat_final) hden_scaled

/-- **Theorem 2(c)** (`thm:upper-bounds-matching`, part (c)):
No online algorithm for the 2-bounded auction problem in the prophet IID model achieves a
competitive ratio `≥ 0.686641` (and in particular, none strictly larger than `0.686641`),
valid under **any** arrival order (including uniformly random order). -/
theorem theorem_2c_prophet_iid_auction_upper_bound {γ : ℝ}
    (hγ : (686641 : ℝ) / 1000000 ≤ γ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (lamNN thetaNN : ℝ≥0) (ht : thetaNN ≤ (m : ℝ≥0)),
      IsIID (iidAuctionDist m hm lamNN thetaNN ht) ∧
      0 < expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht) ∧
      expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht) ≠ ⊤ ∧
      (∀ (order : List (Fin m)), order.length = m →
        ∀ alg : OnlineAlgorithm diamondGraph (Fin m),
          expectedWeightOrder (iidAuctionDist m hm lamNN thetaNN ht) order alg <
            ENNReal.ofReal γ * expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht)) ∧
      (∀ alg : OnlineAlgorithm diamondGraph (Fin m),
        expectedWeightRandomOrder (iidAuctionDist m hm lamNN thetaNN ht) alg <
          ENNReal.ofReal γ * expectedOpt diamondGraph (iidAuctionDist m hm lamNN thetaNN ht)) := by
  obtain ⟨hs, hopt_pos, hrat⟩ := iidRatio_witness_lt
  exact theorem_2c_prophet_iid_auction_parametric (by norm_num : (1 : ℝ) ≤ 14737 / 10000)
    (by norm_num : (0 : ℝ) < 28224 / 10000) hs hopt_pos (lt_of_lt_of_le hrat hγ)

end Papers.arxiv_2410_12756

end
