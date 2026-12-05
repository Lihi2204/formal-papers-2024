module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03633.Assumption

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (Part 2): Random `k`-Sparse Dual-Distance Lower Bound & Attack Concentration

Formalizes the Lemma 7.2 pairwise-independent support-collision lower bound
(`large_dual_distance_lower`) and Lemma 7.4 submatrix concentration (`sparseLpnAttack_high_prob`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-- **Lemma 7.2 — Lower Bound (`lem:large-dual-distance`, `7-cryptanalysis.tex:49-54`)**: over any
finite field $F$, for any constant $k \ge 3$, $0 < \delta < 1$, and $c_m > 0$, there exist
$c_{\mathrm{lo}} > 0$ and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all
$m \ge c_m n^{1 + (k / 2 - 1)(1 - \delta)}$ ($k \le n$), pairwise-independent column-proportionality
events yield $\Pr_{M \leftarrow \mathrm{SpMat}(n, m, k, F)}[\neg
\mathrm{HasDualDistanceAtLeast}(M, 3)] \ge c_{\mathrm{lo}} (k / n^\delta)^{k - 2}$. -/
theorem large_dual_distance_lower
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 3 ≤ k) {δ c_m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcm : 0 < c_m) :
    ∃ c_lo : ℝ, ∃ N₀ : ℕ, 0 < c_lo ∧
      ∀ n ≥ N₀, ∀ (hkn : k ≤ n) (m : ℕ),
        c_m * (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) ≤ (m : ℝ) →
        c_lo * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤
          (((randomKSparseMatrixPMF F n m k hkn).toOuterMeasure
            {M | ¬ InformationTheory.HasDualDistanceAtLeast M 3}).toReal) := by
  -- Paley–Zygmund / Cauchy–Schwarz bound over all `\binom{m}{2}` column-proportionality pairs.
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : (0 : ℝ) < (q - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  -- As `n → ∞`, `c_m * n ^ (1 + (k / 2 - 1)(1 - δ)) ≥ 4` and `(k / n ^ δ) ^ (k - 2) ≤ 1`!
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_m_pos : 0 < 1 + ((k : ℝ) / 2 - 1) * (1 - δ) := by
    have : 0 < ((k : ℝ) / 2 - 1) * (1 - δ) := mul_pos (by linarith) (by linarith)
    linarith
  have htend_m :
      Filter.Tendsto (fun n : ℕ ↦ c_m * (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)))
        Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hexp_m_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop' hcm
  have htend_nd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((htend_m.eventually_ge_atTop 4).and (htend_nd.eventually_ge_atTop (k : ℝ)))
  let c_raw : ℝ :=
    (c_m ^ 2 / 8) * ((k : ℝ) ^ 2 / ((Real.exp 1) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ)))
  have hc_raw_pos : 0 < c_raw := by dsimp [c_raw]; positivity
  let c_lo : ℝ := min (1 / 2) c_raw
  refine ⟨c_lo, max N₀ (k + 1), lt_min (by norm_num) hc_raw_pos, fun n hn hkn m hm_ge ↦ ?_⟩
  obtain ⟨hm4_real, hnd_ge_k⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hkn)
  have hnd_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ (m : ℝ) := hm4_real.trans hm_ge
    exact_mod_cast this
  -- Define index set of unordered pairs `Pairs := {(j₁, j₂) : Fin m × Fin m | j₁ < j₂}` (`card =
  -- m.choose 2`)
  let Pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hPairs_card : Pairs.card = m.choose 2 := by
    -- Bijection between `{p : Fin m × Fin m | p.1 < p.2}` and `(Finset.univ : Finset (Fin
    -- m)).powersetCard 2`
    refine (Finset.card_bij (fun (p : Fin m × Fin m) _ ↦ {p.1, p.2})
      (fun p hp ↦ by
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun s hs ↦ ?_)).trans (by simp [Finset.card_powersetCard])
    · have hp₁' := (Finset.mem_filter.mp hp₁).2
      have hp₂' := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      ext <;> omega
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  -- Collinearity predicate `colDep u v := ∃ α : F, α ≠ 0 ∧ v = α • u`
  let colDep (u v : Fin n → F) : Prop := ∃ α : F, α ≠ 0 ∧ v = α • u
  classical
  -- Whenever `colDep (M.col p.1) (M.col p.2)` holds for some `p ∈ Pairs`, `¬ HasDualDistanceAtLeast
  -- M 3`!
  have hdep_imp_bad : ∀ M : Matrix (Fin n) (Fin m) F,
      (∃ p ∈ Pairs, colDep (fun i ↦ M i p.1) (fun i ↦ M i p.2)) →
      ¬ InformationTheory.HasDualDistanceAtLeast M 3 := by
    rintro M ⟨⟨j₁, j₂⟩, hp, α, hα0, hcol⟩ hdd
    have hj_ne : j₁ ≠ j₂ := (Finset.mem_filter.mp hp).2.ne
    let x : Fin m → F := fun j ↦ if j = j₁ then -α else if j = j₂ then 1 else 0
    have hx0 : x ≠ 0 := fun h0 ↦ by simpa [x, hj_ne.symm] using congrFun h0 j₂
    have hMx : M *ᵥ x = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₂⟩)]
      have hrest :
          ∑ j ∈ (Finset.univ.erase j₁).erase j₂, M i j * x j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj2 : j ≠ j₂ := Finset.ne_of_mem_erase hj
          have hj1 : j ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [x, hj1, hj2]
      rw [hrest, add_zero]
      simp only [x, ↓reduceIte, ite_eq_right hj_ne.symm, mul_neg, mul_one]
      have hci := congrFun hcol i
      dsimp only [Pi.smul_apply, smul_eq_mul] at hci
      rw [hci]
      ring
    have hwt2 : hammingNorm x ≤ 2 := by
      have hsub : (Finset.univ.filter fun j ↦ x j ≠ 0) ⊆ {j₁, j₂} := by
        intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot; exact hne (by simp [x, hnot.1, hnot.2])
      exact (Finset.card_le_card hsub).trans (Finset.card_pair hj_ne).le
    have h3 := hdd x hx0 hMx
    omega
  -- Exact single-pair probability `p₂ := (q - 1) / (spVecFinset F n k).card = 1 / (n.choose k * (q
  -- - 1) ^ (k - 1))`!
  let V_sp := spVecFinset F n k
  have hV_card_pos : 0 < V_sp.card := Finset.card_pos.mpr (spVecFinset_nonempty F hkn)
  -- For EVERY fixed `u ∈ V_sp`, there are EXACTLY `q - 1` vectors `v ∈ V_sp` with `colDep u v`!
  have hfiber_dep : ∀ u ∈ V_sp,
      (V_sp.filter fun v ↦ colDep u v).card = q - 1 := by
    intro u hu
    have hu_wt : hammingNorm u = k := (Finset.mem_filter.mp hu).2
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hu_wt; omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext hall)
    -- Bijection with `Finset.univ.erase (0 : F)` via `α ↦ α • u`!
    refine (Finset.card_bij (s := (Finset.univ : Finset F).erase 0) (fun α _ ↦ α • u)
      (fun α hα ↦ ?_)
      (fun α₁ hα₁ α₂ hα₂ heq ↦ ?_)
      (fun v hv ↦ ?_)).symm.trans ?_
    · have hα0 : α ≠ 0 := Finset.ne_of_mem_erase hα
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨α, hα0, rfl⟩⟩
      have hsame : (Finset.univ.filter fun i ↦ (α • u) i ≠ 0) =
          Finset.univ.filter fun i ↦ u i ≠ 0 := by
        ext i; simp [hα0]
      change (Finset.univ.filter _).card = k
      rw [hsame]; exact hu_wt
    · have hi := congrFun heq i₀
      exact mul_right_cancel₀ hi₀ hi
    · obtain ⟨_, α, hα0, rfl⟩ := Finset.mem_filter.mp hv
      exact ⟨α, Finset.mem_erase.mpr ⟨hα0, Finset.mem_univ _⟩, rfl⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let p₂ : ℝ := ((q - 1 : ℕ) : ℝ) / (V_sp.card : ℝ)
  have hp₂_pos : 0 < p₂ := div_pos hq1_pos (Nat.cast_pos.mpr hV_card_pos)
  -- Under uniform `M ∈ spMatFinset F n m k` (i.e. `m` i.i.d. uniform columns in `V_sp`):
  -- 1. For every `p ∈ Pairs`, `Pr[colDep M_{p.1} M_{p.2}] = p₂`!
  -- 2. For every `p ≠ p'` in `Pairs`, `Pr[colDep M_p ∧ colDep M_{p'}] = p₂ ^ 2`!
  let P_col := PMF.uniformOfFinset V_sp (spVecFinset_nonempty F hkn)
  let P_pi := Cslib.Probability.PMF.pi (fun _ : Fin m ↦ P_col)
  have hcol_sum1 : ∑ v ∈ V_sp, (P_col v).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal P_col.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
    rw [← h1]
    exact (Finset.sum_subset (Finset.subset_univ V_sp) fun v _ hv ↦ by
      simp [P_col, PMF.uniformOfFinset_apply, hv])
  have hcol_cond : ∀ u ∈ V_sp,
      (∑ v : Fin n → F, (P_col v).toReal * (if colDep u v then 1 else 0)) = p₂ := by
    intro u hu
    have hsub :
        (∑ v : Fin n → F, (P_col v).toReal * (if colDep u v then 1 else 0)) =
          ∑ v ∈ V_sp.filter (fun v ↦ colDep u v), ((V_sp.card : ℝ))⁻¹ := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have h1 :
          (∑ v ∈ Finset.univ.filter (fun v ↦ colDep u v), (P_col v).toReal) =
            ∑ v ∈ V_sp.filter (fun v ↦ colDep u v), ((V_sp.card : ℝ))⁻¹ := by
        rw [← Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvV := (Finset.mem_filter.mp hv).1
          simp [P_col, PMF.uniformOfFinset_apply, hvV]
        · intro v hv hvnot
          have hvV : v ∉ V_sp := fun hV ↦
            hvnot (Finset.mem_filter.mpr ⟨hV, (Finset.mem_filter.mp hv).2⟩)
          simp [P_col, PMF.uniformOfFinset_apply, hvV]
      simpa using h1
    rw [hsub, Finset.sum_const, hfiber_dep u hu, nsmul_eq_mul, ← div_eq_mul_inv]
  -- note `colDep` is SYMMETRIC (`v = α • u ↔ u = α⁻¹ • v`)!
  have hcolDep_symm : ∀ u v : Fin n → F, colDep u v ↔ colDep v u := by
    have h1 : ∀ u v : Fin n → F, colDep u v → colDep v u := by
      rintro u _ ⟨α, hα, rfl⟩
      exact ⟨α⁻¹, inv_ne_zero hα, (inv_smul_smul₀ hα u).symm⟩
    exact fun u v ↦ ⟨h1 u v, h1 v u⟩
  -- Define `Z : (Fin m → Fin n → F) → ℝ := fun cols ↦ ∑ p ∈ Pairs, if colDep (cols p.1) (cols p.2)
  -- then 1 else 0`
  let indPair (p : Fin m × Fin m) (cols : Fin m → Fin n → F) : ℝ :=
    if colDep (cols p.1) (cols p.2) then 1 else 0
  let Z (cols : Fin m → Fin n → F) : ℝ := ∑ p ∈ Pairs, indPair p cols
  -- Expectation of `indPair p` under `P_pi` is `p₂`!
  have hexp_pair : ∀ p ∈ Pairs,
      (∑ cols : Fin m → Fin n → F, (P_pi cols).toReal * indPair p cols) = p₂ := by
    intro ⟨j₁, j₂⟩ hp
    have hj_ne : j₁ ≠ j₂ := (Finset.mem_filter.mp hp).2.ne
    -- Factor `P_pi cols` over `j₁`, `j₂`, and `Finset.univ \ {j₁, j₂}`!
    have hpi_toReal : ∀ cols : Fin m → Fin n → F,
        (P_pi cols).toReal = ∏ j : Fin m, (P_col (cols j)).toReal :=
      fun cols ↦ by rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hpi_toReal]
    -- Write `indPair (j₁, j₂) cols * ∏ j, ...` as a product over `j : Fin m` of functions of `cols
    -- j`?
    -- Wait: `indPair (j₁, j₂)` couples `cols j₁` and `cols j₂`! Sum out all `j ∉ {j₁, j₂}` first!
    -- Even cleaner: for any subset `S : Finset (Fin m)` and `g : (S → Fin n → F) → ℝ`,
    -- `∑ cols : Fin m → V, (∏ j, (P_col (cols j)).toReal) * g (fun j : S ↦ cols j.1) = ∑ cS : S →
    -- V, (∏ j : S, (P_col (cS j)).toReal) * g cS`!
    have hmarginal : ∀ (S : Finset (Fin m)) (g : (S → Fin n → F) → ℝ),
        (∑ cols : Fin m → Fin n → F,
          (∏ j : Fin m, (P_col (cols j)).toReal) * g (fun j : S ↦ cols j.1)) =
        ∑ cS : S → Fin n → F,
          (∏ j : S, (P_col (cS j)).toReal) * g cS := by
      intro S g
      let splitS : (Fin m → Fin n → F) ≃ ((S → Fin n → F) × ({j : Fin m // j ∉ S} → Fin n → F)) :=
        { toFun := fun cols ↦ (fun j ↦ cols j.1, fun j ↦ cols j.1)
          invFun := fun p j ↦ if hj : j ∈ S then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
          left_inv := fun cols ↦ by ext j; by_cases hj : j ∈ S <;> simp [hj]
          right_inv := fun ⟨c1, c2⟩ ↦ by
            apply Prod.ext
            · ext ⟨j, hj⟩; simp [hj]
            · ext ⟨j, hj⟩; simp [hj] }
      rw [← Equiv.sum_comp splitS.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c1 _ ↦ ?_
      have hprod_split : ∀ c2 : {j : Fin m // j ∉ S} → Fin n → F,
          (∏ j : Fin m, (P_col (splitS.symm (c1, c2) j)).toReal) =
            (∏ j : S, (P_col (c1 j)).toReal) *
              ∏ j : {j : Fin m // j ∉ S}, (P_col (c2 j)).toReal := by
        intro c2
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)
          (fun j ↦ (P_col (splitS.symm (c1, c2) j)).toReal)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_coe_sort S]
          exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [splitS, hj]
        · rw [← Finset.prod_coe_sort (Finset.univ.filter fun j : Fin m ↦ j ∉ S)]
          let eqC : {j // j ∈ Finset.univ.filter fun j : Fin m ↦ j ∉ S} ≃ {j : Fin m // j ∉ S} :=
            { toFun := fun ⟨j, hj⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩
              invFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [← Equiv.prod_comp eqC]
          exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by
            have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
            simp [splitS, eqC, hnot]
      have hg_eq : ∀ c2, g (fun j : S ↦ splitS.symm (c1, c2) j.1) = g c1 :=
        fun c2 ↦ congrArg g (funext fun ⟨j, hj⟩ ↦ by simp [splitS, hj])
      simp_rw [hprod_split, hg_eq, mul_right_comm _ _ (g c1)]
      rw [← Finset.mul_sum]
      have hrest1 :
          (∑ c2 : {j : Fin m // j ∉ S} → Fin n → F,
            ∏ j : {j : Fin m // j ∉ S}, (P_col (c2 j)).toReal) = 1 := by
        rw [← Fintype.prod_sum (f := fun _ v ↦ (P_col v).toReal)]
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        have h1 := congrArg ENNReal.toReal P_col.tsum_coe
        rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h1
      rw [hrest1, mul_one]
    -- Apply `hmarginal {j₁, j₂}`!
    let S2 : Finset (Fin m) := {j₁, j₂}
    have hj₁S : j₁ ∈ S2 := Finset.mem_insert_self _ _
    have hj₂S : j₂ ∈ S2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h1 := hmarginal S2 (fun cS ↦ if colDep (cS ⟨j₁, hj₁S⟩) (cS ⟨j₂, hj₂S⟩) then 1 else 0)
    dsimp only [indPair]
    rw [h1]
    -- Bijection `(S2 → Fin n → F) ≃ (Fin n → F) × (Fin n → F)`
    let pairEq : (S2 → Fin n → F) ≃ ((Fin n → F) × (Fin n → F)) :=
      { toFun := fun cS ↦ (cS ⟨j₁, hj₁S⟩, cS ⟨j₂, hj₂S⟩)
        invFun := fun uv j ↦ if j.1 = j₁ then uv.1 else uv.2
        left_inv := fun cS ↦ by
          ext ⟨j, hj⟩
          rcases Finset.mem_insert.mp hj with rfl | hj2
          · simp
          · rcases Finset.mem_singleton.mp hj2 with rfl
            simp [hj_ne.symm]
        right_inv := fun ⟨u, v⟩ ↦ by simp [hj_ne.symm] }
    rw [← Equiv.sum_comp pairEq.symm, Fintype.sum_prod_type]
    have hprod2 : ∀ u v : Fin n → F,
        (∏ j : S2, (P_col (pairEq.symm (u, v) j)).toReal) =
          (P_col u).toReal * (P_col v).toReal := by
      intro u v
      let e2 : Bool ≃ S2 :=
        { toFun := fun b ↦ if b then ⟨j₁, hj₁S⟩ else ⟨j₂, hj₂S⟩
          invFun := fun j ↦ decide (j.1 = j₁)
          left_inv := fun b ↦ by cases b <;> simp [hj_ne.symm]
          right_inv := fun ⟨j, hj⟩ ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · simp
            · rcases Finset.mem_singleton.mp hj2 with rfl
              simp [hj_ne.symm] }
      rw [← Equiv.prod_comp e2, Fintype.prod_bool]
      simp [e2, pairEq, hj_ne.symm]
    simp_rw [hprod2]
    have hcond_uv : ∀ u v : Fin n → F,
        pairEq.symm (u, v) ⟨j₁, hj₁S⟩ = u ∧ pairEq.symm (u, v) ⟨j₂, hj₂S⟩ = v :=
      fun u v ↦ ⟨by simp [pairEq], by simp [pairEq, hj_ne.symm]⟩
    simp_rw [mul_assoc]
    have hsum_u : ∀ u : Fin n → F,
        (∑ v : Fin n → F, (P_col v).toReal *
          (if colDep (pairEq.symm (u, v) ⟨j₁, hj₁S⟩) (pairEq.symm (u, v) ⟨j₂,
            hj₂S⟩) then 1 else 0)) =
        if u ∈ V_sp then p₂ else (∑ v : Fin n →
          F, (P_col v).toReal * (if colDep u v then 1 else 0)) := by
      intro u
      simp only [(hcond_uv u _).1, (hcond_uv u _).2]
      by_cases hu : u ∈ V_sp
      · rw [ite_eq_left hu, hcol_cond u hu]
      · rw [ite_eq_right hu]
    have hzero_out : ∀ u ∉ V_sp, (P_col u).toReal = 0 :=
      fun u hu ↦ by simp [P_col, PMF.uniformOfFinset_apply, hu]
    calc
      (∑ u : Fin n → F, ∑ v : Fin n → F, (P_col u).toReal * ((P_col v).toReal * _))
          = ∑ u ∈ V_sp, (P_col u).toReal * p₂ := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.subset_univ V_sp)]
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              congr 1
              simpa [(hcond_uv u _).1, (hcond_uv u _).2] using hcol_cond u hu
            · intro u _ hu; rw [hzero_out u hu, zero_mul]
      _ = p₂ := by rw [← Finset.sum_mul, hcol_sum1, one_mul]
  -- Pairwise joint expectation `E[indPair p * indPair p'] ≤ p₂ ^ 2` for `p ≠ p'` in `Pairs`!
  have hexp_two_pairs : ∀ p ∈ Pairs, ∀ p' ∈ Pairs, p ≠ p' →
      (∑ cols : Fin m → Fin n → F, (P_pi cols).toReal * (indPair p cols * indPair p' cols)) =
        p₂ ^ 2 := by
    intro ⟨a, b⟩ hp ⟨c, d⟩ hp' hne
    have hab : a < b := (Finset.mem_filter.mp hp).2
    have hcd : c < d := (Finset.mem_filter.mp hp').2
    have hex_fresh : d ∉ ({a, b} : Finset (Fin m)) ∨ c ∉ ({a, b} : Finset (Fin m)) := by
      by_contra hboth; push Not at hboth
      obtain ⟨hd_in, hc_in⟩ := hboth
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in hc_in
      rcases hd_in with rfl | rfl <;> rcases hc_in with rfl | rfl
      · exact lt_irrefl _ hcd
      · exact lt_asymm hab hcd
      · exact hne rfl
      · exact lt_irrefl _ hcd
    have hpeel : ∀ (j_free j_other : Fin m),
        j_free ∉ ({a, b} : Finset (Fin m)) →
        (∀ cols : Fin m → Fin n → F, indPair (c, d) cols =
          if colDep (cols j_other) (cols j_free) then 1 else 0) →
        j_other ≠ j_free →
        (∑ cols : Fin m → Fin n → F,
          (P_pi cols).toReal * (indPair (a, b) cols * indPair (c, d) cols)) = p₂ ^ 2 := by
      intro j_free j_other hj_not hcd_rew hj_ne'
      -- Split `Fin m` into `j_free` and `{j // j ≠ j_free}`!
      let Rest := {j : Fin m // j ≠ j_free}
      let split1 : (Fin m → Fin n → F) ≃ ((Fin n → F) × (Rest → Fin n → F)) :=
        { toFun := fun cols ↦ (cols j_free, fun j ↦ cols j.1)
          invFun := fun p j ↦ if hj : j = j_free then p.1 else p.2 ⟨j, hj⟩
          left_inv := fun cols ↦ by ext j; by_cases hj : j = j_free <;> simp [hj]
          right_inv := fun ⟨v, r⟩ ↦ by
            apply Prod.ext
            · simp
            · ext ⟨j, hj⟩; simp [hj] }
      have hab_rest : ∀ v (r : Rest → Fin n → F),
          indPair (a, b) (split1.symm (v, r)) = indPair (a, b) (split1.symm (0, r)) := by
        intro v r
        have ha : a ≠ j_free := fun h ↦ hj_not (by simp [h])
        have hb : b ≠ j_free := fun h ↦ hj_not (by simp [h])
        simp [indPair, split1, ha, hb]
      have hpi_split : ∀ v (r : Rest → Fin n → F),
          (P_pi (split1.symm (v, r))).toReal =
            (P_col v).toReal * ∏ j : Rest, (P_col (r j)).toReal := by
        intro v r
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j_free)]
        congr 1
        · simp [split1]
        · rw [← Finset.prod_coe_sort (Finset.univ.erase j_free)]
          let eqR : {j // j ∈ Finset.univ.erase j_free} ≃ Rest :=
            { toFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.ne_of_mem_erase hj⟩
              invFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [← Equiv.prod_comp eqR]
          exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by
            simp [split1, eqR, Finset.ne_of_mem_erase hj]
      simp_rw [hcd_rew]
      rw [← Equiv.sum_comp split1.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner_r : ∀ r : Rest → Fin n → F,
          (∑ v : Fin n → F,
            (P_pi (split1.symm (v, r))).toReal *
              (indPair (a, b) (split1.symm (v, r)) *
                if colDep (split1.symm (v, r) j_other) (split1.symm (v, r) j_free) then 1 else 0)) =
          (∏ j : Rest, (P_col (r j)).toReal) * indPair (a, b) (split1.symm (0, r)) * p₂ := by
        intro r
        by_cases huV : r ⟨j_other, hj_ne'⟩ ∈ V_sp
        · calc
            _ = ∑ v : Fin n → F,
                  ((∏ j : Rest, (P_col (r j)).toReal) * indPair (a, b) (split1.symm (0, r))) *
                    ((P_col v).toReal * if colDep (r ⟨j_other, hj_ne'⟩) v then 1 else 0) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [hpi_split v r, hab_rest v r]
                simp only [split1, Equiv.coe_fn_symm_mk, dite_eq_right hj_ne', ↓reduceDIte]
                ring
            _ = _ := by rw [← Finset.mul_sum, hcol_cond _ huV]
        · have hz : (P_col (r ⟨j_other, hj_ne'⟩)).toReal = 0 := by
            simp [P_col, PMF.uniformOfFinset_apply, huV]
          have hprod0 : (∏ j : Rest, (P_col (r j)).toReal) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨j_other, hj_ne'⟩) hz
          rw [hprod0, zero_mul, zero_mul]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [hpi_split v r, hprod0, mul_zero, zero_mul]
      simp_rw [hinner_r, ← Finset.sum_mul]
      -- And `∑ r, (∏ j : Rest, P_col (r j)) * indPair (a, b) (split1.symm (0, r))` equals
      -- `∑ cols, (P_pi cols).toReal * indPair (a, b) cols = p₂`!
      have hrem :
          (∑ r : Rest → Fin n → F,
            (∏ j : Rest, (P_col (r j)).toReal) * indPair (a, b) (split1.symm (0, r))) = p₂ := by
        rw [← hexp_pair (a, b) hp, ← Equiv.sum_comp split1.symm, Fintype.sum_prod_type]
        simp_rw [hpi_split, hab_rest, mul_assoc, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        have hsum_v : (∑ v : Fin n → F, (P_col v).toReal) = 1 := by
          have h1 := congrArg ENNReal.toReal P_col.tsum_coe
          rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
            ENNReal.toReal_one] at h1
        rw [hsum_v, one_mul]
      rw [hrem, sq]
    rcases hex_fresh with hd_not | hc_not
    · exact hpeel d c hd_not (fun _ ↦ rfl) hcd.ne
    · exact hpeel c d hc_not (fun cols ↦ by simp [indPair, hcolDep_symm]) hcd.ne'
  -- Paley–Zygmund / Cauchy–Schwarz on `Z`:
  let μ : ℝ := (Pairs.card : ℝ) * p₂
  have hEZ : (∑ cols : Fin m → Fin n → F, (P_pi cols).toReal * Z cols) = μ := by
    dsimp only [Z, μ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p hp ↦ hexp_pair p hp, Finset.sum_const, nsmul_eq_mul]
  have hEZ2 : (∑ cols : Fin m → Fin n → F, (P_pi cols).toReal * (Z cols) ^ 2) ≤ μ + μ ^ 2 := by
    have hexpand : ∀ cols : Fin m → Fin n → F,
        (Z cols) ^ 2 =
          (∑ p ∈ Pairs, indPair p cols) +
            ∑ p ∈ Pairs, ∑ p' ∈ Pairs.erase p, indPair p cols * indPair p' cols := by
      intro cols
      dsimp only [Z]
      rw [sq, Finset.sum_mul]
      have hdiag : ∀ p ∈ Pairs,
          indPair p cols * ∑ p' ∈ Pairs, indPair p' cols =
            indPair p cols + ∑ p' ∈ Pairs.erase p, indPair p cols * indPair p' cols := by
        intro p hp
        rw [← Finset.add_sum_erase _ _ hp, mul_add, Finset.mul_sum]
        have hidem : indPair p cols * indPair p cols = indPair p cols := by
          dsimp [indPair]; split_ifs <;> ring
        rw [hidem]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
    simp_rw [hexpand, mul_add, Finset.sum_add_distrib]
    rw [hEZ]
    have hoff :
        (∑ cols : Fin m → Fin n → F,
          (P_pi cols).toReal *
            ∑ p ∈ Pairs, ∑ p' ∈ Pairs.erase p, indPair p cols * indPair p' cols) =
        (Pairs.card : ℝ) * ((Pairs.card - 1 : ℕ) : ℝ) * p₂ ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hp_each : ∀ p ∈ Pairs,
          (∑ x : Fin m → Fin n → F,
            ∑ p' ∈ Pairs.erase p, (P_pi x).toReal * (indPair p x * indPair p' x)) =
          ((Pairs.card - 1 : ℕ) : ℝ) * p₂ ^ 2 := by
        intro p hp
        rw [Finset.sum_comm, Finset.sum_congr rfl fun p' hp' ↦
          hexp_two_pairs p hp p' (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp').symm,
          Finset.sum_const, Finset.card_erase_of_mem hp, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hp_each, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    rw [hoff]
    have hcard_le : ((Pairs.card - 1 : ℕ) : ℝ) ≤ (Pairs.card : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le _ 1)
    dsimp [μ]
    have : (Pairs.card : ℝ) * ((Pairs.card - 1 : ℕ) : ℝ) * p₂ ^ 2 ≤
        (Pairs.card : ℝ) * (Pairs.card : ℝ) * p₂ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)) (by positivity)
    linarith [this,
      show (Pairs.card : ℝ) * (Pairs.card : ℝ) * p₂ ^ 2 = ((Pairs.card : ℝ) * p₂) ^ 2 by ring]
  -- Cauchy–Schwarz on `S_pos := Finset.univ.filter fun cols ↦ 0 < Z cols`:
  -- `μ ^ 2 = (∑_{cols ∈ S_pos} P(cols) * Z(cols)) ^ 2 ≤ (∑_{cols ∈ S_pos} P(cols)) * (∑_{cols ∈
  -- S_pos} P(cols) * Z(cols)^2)`!
  let S_pos := Finset.univ.filter fun cols : Fin m → Fin n → F ↦ 0 < Z cols
  have hZ_nonneg : ∀ cols, 0 ≤ Z cols :=
    fun cols ↦ Finset.sum_nonneg fun p _ ↦ by dsimp [indPair]; split_ifs <;> norm_num
  have hEZ_Spos : (∑ cols ∈ S_pos, (P_pi cols).toReal * Z cols) = μ := by
    rw [← hEZ]
    refine Finset.sum_subset (Finset.subset_univ S_pos) fun cols _ hnot ↦ ?_
    have hz : Z cols = 0 := le_antisymm (not_lt.mp fun hgt ↦ hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hgt⟩)) (hZ_nonneg cols)
    rw [hz, mul_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_pos
    (fun cols ↦ Real.sqrt ((P_pi cols).toReal))
    (fun cols ↦ Real.sqrt ((P_pi cols).toReal) * Z cols)
  have hcs_lhs :
      (∑ cols ∈ S_pos, Real.sqrt ((P_pi cols).toReal) *
        (Real.sqrt ((P_pi cols).toReal) * Z cols)) = μ := by
    rw [← hEZ_Spos]
    refine Finset.sum_congr rfl fun cols _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hcs_r1 :
      (∑ cols ∈ S_pos, (Real.sqrt ((P_pi cols).toReal)) ^ 2) =
        (P_pi.toOuterMeasure {cols | 0 < Z cols}).toReal := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
        ((Set.indicator_le_self _ _ x).trans (PMF.coe_le_one _ _)))]
    rw [Finset.sum_congr rfl fun cols _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun cols _ ↦ ?_
    by_cases h : 0 < Z cols <;> simp [h]
  have hcs_r2 :
      (∑ cols ∈ S_pos, (Real.sqrt ((P_pi cols).toReal) * Z cols) ^ 2) ≤ μ + μ ^ 2 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun cols ↦ sq_nonneg _).trans ?_
    refine (le_of_eq ?_).trans hEZ2
    refine Finset.sum_congr rfl fun cols _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hcs_lhs, hcs_r1] at hcs
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    rw [hPairs_card]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hp₂_pos
  have hprob_Z :
      μ / (1 + μ) ≤ (P_pi.toOuterMeasure {cols | 0 < Z cols}).toReal := by
    have h1 : μ ^ 2 ≤ (P_pi.toOuterMeasure {cols | 0 < Z cols}).toReal * (μ + μ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hcs_r2 ENNReal.toReal_nonneg)
    rw [div_le_iff₀ (by positivity)]
    have hmul : μ * μ ≤ ((P_pi.toOuterMeasure {cols | 0 < Z cols}).toReal * (1 + μ)) * μ := by
      linarith [h1, show μ ^ 2 = μ * μ by ring,
        show (P_pi.toOuterMeasure {cols | 0 < Z cols}).toReal * (μ + μ ^ 2) =
          ((P_pi.toOuterMeasure {cols | 0 < Z cols}).toReal * (1 + μ)) * μ by ring]
    exact le_of_mul_le_mul_right hmul hμ_pos
  -- Relate `{cols | 0 < Z cols}` under `P_pi` to `{M | ¬ HasDualDistanceAtLeast M 3}` under
  -- `randomKSparseMatrixPMF`!
  have hprob_M_ge :
      μ / (1 + μ) ≤
        (((randomKSparseMatrixPMF F n m k hkn).toOuterMeasure
          {M | ¬ InformationTheory.HasDualDistanceAtLeast M 3}).toReal) := by
    refine hprob_Z.trans ?_
    rw [randomKSparseMatrixPMF_eq_pi_cols, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
      (measure_mono (μ := P_pi.toOuterMeasure) fun cols hpos ↦ ?_)
    obtain ⟨p, hp, hp_pos⟩ : ∃ p ∈ Pairs, 0 < indPair p cols := by
      by_contra hall; push Not at hall
      have hz : Z cols ≤ 0 := Finset.sum_nonpos hall
      linarith [Set.mem_ofPred.mp hpos]
    have hdep : colDep (cols p.1) (cols p.2) := by
      dsimp [indPair] at hp_pos
      by_contra hnot
      rw [ite_eq_right hnot] at hp_pos
      exact lt_irrefl 0 hp_pos
    exact hdep_imp_bad (Matrix.of fun i j ↦ cols j i) ⟨p, hp, hdep⟩
  -- Lower bound `μ ≥ 2 * c_raw * (k / n ^ δ) ^ (k - 2)`!
  have hμ_lb : 2 * c_raw * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤ μ := by
    dsimp [μ, p₂]
    rw [hPairs_card, card_spVecFinset]
    -- `m.choose 2 ≥ m ^ 2 / 4` for `m ≥ 4`!
    have hm_ch2 : (m : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by
      have h2id : 2 * m.choose 2 = m * (m - 1) := Nat.choose_two_right m ▸
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd)
      have h2R : ((2 * m.choose 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2id
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h2R
      have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      calc
        (m : ℝ) ^ 2 / 4 = (m : ℝ) * ((m : ℝ) / 4) := by ring
        _ ≤ (m : ℝ) * (((m : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = (m.choose 2 : ℝ) := by linarith
    obtain ⟨-, hn_ch_ub⟩ := binomial_approx_bounds (by omega : 1 ≤ k) hkn
    have hm2_ge :
        c_m ^ 2 * (n : ℝ) ^ (2 + ((k - 2 : ℕ) : ℝ) * (1 - δ)) ≤ (m : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hm_ge 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le] at h1
      convert h1 using 3
      rw [Nat.cast_sub (by omega : 2 ≤ k)]
      push_cast
      ring
    -- `((q - 1) : ℝ) / (n.choose k * (q - 1) ^ k) = 1 / (n.choose k * (q - 1) ^ (k - 1))`
    have hq_cancel :
        ((q - 1 : ℕ) : ℝ) / (((n.choose k * (q - 1) ^ k : ℕ)) : ℝ) =
          1 / ((n.choose k : ℝ) * (((q - 1 : ℕ) ^ (k - 1) : ℝ))) := by
      have hpow : (q - 1) ^ k = (q - 1) ^ (k - 1) * (q - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow]
      push_cast
      have hnch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
      field_simp [hq1_pos.ne', hnch_pos.ne']
    rw [hq_cancel]
    have hdenom_ub :
        (n.choose k : ℝ) * ((q - 1 : ℕ) ^ (k - 1) : ℝ) ≤
          (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hn_ch_ub (by positivity)
    have hratio :
        (c_m ^ 2 * (n : ℝ) ^ (2 + ((k - 2 : ℕ) : ℝ) * (1 - δ)) / 4) /
          ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ)) =
        2 * c_raw * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
      dsimp [c_raw]
      have hk2_split : k = 2 + (k - 2) := (Nat.add_sub_of_le (by omega : 2 ≤ k)).symm
      have hpow_ek : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k =
          (Real.exp 1) ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) := by
        rw [div_pow, mul_pow, mul_div_assoc]
      rw [hpow_ek]
      have hn_exp :
          (n : ℝ) ^ (2 + ((k - 2 : ℕ) : ℝ) * (1 - δ)) / (n : ℝ) ^ k =
            ((n : ℝ) ^ δ) ^ (-(((k - 2 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_sub hn_pos,
          ← Real.rpow_mul hn_pos.le]
        congr 1
        rw [Nat.cast_sub (by omega : 2 ≤ k)]
        push_cast
        ring
      have hk_pow : (k : ℝ) ^ k = (k : ℝ) ^ 2 * (k : ℝ) ^ (k - 2) := by
        rw [← pow_add, ← hk2_split]
      have hnd_pow :
          (k : ℝ) ^ (k - 2) * ((n : ℝ) ^ δ) ^ (-(((k - 2 : ℕ) : ℝ))) =
            ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
        rw [Real.rpow_neg hnd_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, div_pow]
      have hden1 : (Real.exp 1) ^ k ≠ 0 := by positivity
      have hden2 : ((q - 1 : ℕ) ^ (k - 1) : ℝ) ≠ 0 := by positivity
      have hden3 : (n : ℝ) ^ k ≠ 0 := by positivity
      have hden4 : (k : ℝ) ^ k ≠ 0 := by positivity
      calc
        (c_m ^ 2 * (n : ℝ) ^ (2 + ((k - 2 : ℕ) : ℝ) * (1 - δ)) / 4) /
            ((Real.exp 1) ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) * ((q - 1 : ℕ) ^ (k - 1) : ℝ))
            = (c_m ^ 2 / 4) * ((k : ℝ) ^ k / ((Real.exp 1) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ))) *
                ((n : ℝ) ^ (2 + ((k - 2 : ℕ) : ℝ) * (1 - δ)) / (n : ℝ) ^ k) := by
              field_simp [hden1, hden2, hden3, hden4]
        _ = 2 * ((c_m ^ 2 / 8) *
              ((k : ℝ) ^ 2 / ((Real.exp 1) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ)))) *
              ((k : ℝ) ^ (k - 2) * ((n : ℝ) ^ δ) ^ (-(((k - 2 : ℕ) : ℝ)))) := by
              rw [hn_exp, hk_pow]; ring
        _ = _ := by rw [hnd_pow]
    rw [← hratio]
    calc
      (c_m ^ 2 * (n : ℝ) ^ (2 + ((k - 2 : ℕ) : ℝ) * (1 - δ)) / 4) /
          ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ))
          ≤ ((m : ℝ) ^ 2 / 4) /
              ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ)) := by
            gcongr
      _ ≤ (m.choose 2 : ℝ) /
            ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((q - 1 : ℕ) ^ (k - 1) : ℝ)) := by
            gcongr
      _ ≤ (m.choose 2 : ℝ) *
            (1 / ((n.choose k : ℝ) * ((q - 1 : ℕ) ^ (k - 1) : ℝ))) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) (by positivity)) hdenom_ub
  -- Conclude `c_lo * (k / n ^ δ) ^ (k - 2) ≤ μ / (1 + μ)` whether `μ ≤ 1` or `1 < μ`!
  have hk_div_le1 : ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hnd_pos).mpr hnd_ge_k)
  refine le_trans ?_ hprob_M_ge
  by_cases hμ1 : μ ≤ 1
  · have h1 : μ / 2 ≤ μ / (1 + μ) :=
      div_le_div_of_nonneg_left hμ_pos.le (add_pos zero_lt_one hμ_pos)
        ((add_le_add le_rfl hμ1).trans_eq (by norm_num : (1 : ℝ) + 1 = 2))
    have h2 : c_lo * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤ μ / 2 := by
      rw [le_div_iff₀ zero_lt_two]
      calc
        c_lo * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) * 2
            = 2 * c_lo * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by ring
        _ ≤ 2 * c_raw * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) (by positivity)
        _ ≤ μ := hμ_lb
    exact h2.trans h1
  · have hμ_gt1 : 1 < μ := not_le.mp hμ1
    have h1 : 1 / 2 ≤ μ / (1 + μ) := by
      rw [div_le_div_iff₀ zero_lt_two (add_pos zero_lt_one hμ_pos)]
      calc
        1 * (1 + μ) = 1 + μ := one_mul _
        _ ≤ μ + μ := add_le_add hμ_gt1.le le_rfl
        _ = μ * 2 := (mul_two μ).symm
    have h2 : c_lo * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤ 1 / 2 :=
      (mul_le_of_le_one_right (le_min (by norm_num) hc_raw_pos.le) hk_div_le1).trans
        (min_le_left _ _)
    exact h2.trans h1

/-! ### Theorem 7.3 & Lemma 7.4: Polynomial-Time Attack on Sparse LPN in the Compression Regime -/

/-- `Finset` of binary column-$k$-sparse $n \times m$ matrices with pairwise distinct columns
(`7-cryptanalysis.tex:68`). -/
@[expose] def distinctSpMatFinset (n m k : ℕ) : Finset (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  Finset.univ.filter fun M ↦
    (∀ j : Fin m, hammingNorm (fun i ↦ M i j) = k) ∧ Function.Injective M.col

theorem distinctSpMatFinset_nonempty {n m k : ℕ} (hm : m ≤ n.choose k) :
    (distinctSpMatFinset n m k).Nonempty := by
  have hcard : m ≤ (spVecFinset (ZMod 2) n k).card := by
    simpa [card_spVecFinset] using hm
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let eS : Fin m ≃ S := (S.equivFinOfCardEq hS_card).symm
  refine ⟨Matrix.of fun i j ↦ (eS j).1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro j
    exact (Finset.mem_filter.mp (hS_sub (eS j).2)).2
  · intro j₁ j₂ hcol
    have hval : (eS j₁).1 = (eS j₂).1 := funext fun i ↦ congrFun hcol i
    exact eS.injective (Subtype.ext hval)

/-- Uniform distribution over $n \times m$ binary matrices with distinct $k$-sparse columns
(`7-cryptanalysis.tex:68`). -/
noncomputable def distinctKSparseMatrixPMF (n m k : ℕ) (hm : m ≤ n.choose k) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2)) :=
  PMF.uniformOfFinset (distinctSpMatFinset n m k) (distinctSpMatFinset_nonempty hm)

/-- Set of column indices $T \subseteq \mathrm{Fin}\,m$ whose support lies inside the first $t$ rows
$S = \{0, \dots, t - 1\}$ (`7-cryptanalysis.tex:72`, `fig:sparse-lpn-attack`). -/
def sparseLpnAttackCols {n m : ℕ} (t : ℕ) (M : Matrix (Fin n) (Fin m) (ZMod 2)) :
    Finset (Fin m) :=
  Finset.univ.filter fun j ↦ ∀ i : Fin n, t ≤ i.1 → M i j = 0

@[simp] theorem mem_sparseLpnAttackCols {n m t : ℕ} {M : Matrix (Fin n) (Fin m) (ZMod 2)}
    {j : Fin m} :
    j ∈ sparseLpnAttackCols t M ↔ ∀ i : Fin n, t ≤ i.1 → M i j = 0 := by
  simp [sparseLpnAttackCols]

/-- **Lemma 7.4 (`lem:sparse-lpn-attack-analysis`, `7-cryptanalysis.tex:79-90`)**: under
`distinctKSparseMatrixPMF n m k`, for any $k \ge 3$, $D > 1$, $\delta \in
(\delta_{\mathrm{compress}}(k, D), 1)$, and $c_0 > 0$, letting $t(n) = \lfloor n^\delta \rfloor$,
whenever $m(n) \ge c_0 \, m_{\mathrm{compress}}(n, k, D, \delta)$ ($m(n) \le \binom{n}{k}$), the
number of columns $|T|$ supported in the first $t(n)$ rows satisfies
$\Pr_M[|T| > t(n)] \to 1$ ($1 - o(1)$) as $n \to \infty$. -/
theorem sparseLpnAttack_high_prob {k : ℕ} (hk : 3 ≤ k) {D δ c_0 : ℝ}
    (hD : 1 < D) (hδ_lo : deltaCompress k D < δ) (hδ_hi : δ < 1) (hc0 : 0 < c_0)
    (m : ℕ → ℕ)
    (hm_lo : ∀ᶠ n in Filter.atTop, c_0 * mCompress n k D δ ≤ (m n : ℝ))
    (hm_hi : ∀ n, k ≤ n → m n ≤ n.choose k) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if hkn : k ≤ n then
          (((distinctKSparseMatrixPMF n (m n) k (hm_hi n hkn)).toOuterMeasure
            {M | ⌊(n : ℝ) ^ δ⌋₊ < (sparseLpnAttackCols ⌊(n : ℝ) ^ δ⌋₊ M).card}).toReal)
        else 1)
      Filter.atTop (nhds 1) := by
  -- Show failure probability `Pr[|T| ≤ t] ≤ 4 / μ(n) → 0` via negative-correlation Chebyshev!
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hδ_half, -⟩ := deltaCompress_mem_Ioo hk hD
  have hδ_pos : 0 < δ := by linarith
  have hexp_excess : 0 < (D - 1) * (k : ℝ) * (1 - δ) :=
    mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)
  have htend_nd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  have htend_1mδ : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - δ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have htend_exc :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp_excess).comp tendsto_natCast_atTop_atTop
  -- Bound `|1 - prob(n)| = Pr[|T| ≤ t] ≤ (4 * (2 * e) ^ k / c_0) * n ^ (-(D - 1) * k * (1 - δ)) →
  -- 0`!
  let C_fail : ℝ := 4 * (2 * Real.exp 1) ^ k / c_0
  have htend_zero :
      Filter.Tendsto
        (fun n : ℕ ↦ 1 - C_fail / (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htend_exc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_zero tendsto_const_nhds ?_ ?_
  · filter_upwards [hm_lo,
      Filter.eventually_ge_atTop (k + 2),
      htend_nd.eventually_ge_atTop ((2 * (k : ℝ)) + 2),
      htend_1mδ.eventually_ge_atTop 2,
      htend_exc.eventually_ge_atTop (4 * (2 * Real.exp 1) ^ k / c_0)]
      with n hm_n hn_k hnd_big h1mδ2 hexc_big
    have hkn : k ≤ n := by omega
    rw [dite_eq_left hkn]
    set t := ⌊(n : ℝ) ^ δ⌋₊
    have ht_ge_k : k ≤ t := by
      have : (k : ℝ) ≤ (n : ℝ) ^ δ := by linarith
      exact Nat.le_floor this
    have ht_le_n : t ≤ n := by
      have hnd_le : (n : ℝ) ^ δ ≤ (n : ℝ) :=
        Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) hδ_hi.le
      have hle := (Nat.floor_le (by positivity)).trans hnd_le
      exact_mod_cast hle
    have ht_half : (n : ℝ) ^ δ / 2 ≤ (t : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ δ)
      linarith
    -- Let `P_D := distinctKSparseMatrixPMF n (m n) k hkn (hm_hi n hkn)`
    let P_D := distinctKSparseMatrixPMF n (m n) k (hm_hi n hkn)
    -- Complement event: `1 - Pr[t < |T|] = Pr[|T| ≤ t]`!
    have hcompl :
        1 - (P_D.toOuterMeasure {M | t < (sparseLpnAttackCols t M).card}).toReal =
          (P_D.toOuterMeasure {M | (sparseLpnAttackCols t M).card ≤ t}).toReal := by
      have hpart :
          (P_D.toOuterMeasure {M | t < (sparseLpnAttackCols t M).card}).toReal +
            (P_D.toOuterMeasure {M | (sparseLpnAttackCols t M).card ≤ t}).toReal = 1 := by
        rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype,
          ENNReal.toReal_sum (fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
            ((Set.indicator_le_self _ _ x).trans (PMF.coe_le_one _ _))),
          ENNReal.toReal_sum (fun x _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
            ((Set.indicator_le_self _ _ x).trans (PMF.coe_le_one _ _))),
          ← Finset.sum_add_distrib]
        have heach : ∀ M,
            (({M | t < (sparseLpnAttackCols t M).card} : Set _).indicator P_D M).toReal +
              (({M | (sparseLpnAttackCols t M).card ≤ t} : Set _).indicator P_D M).toReal =
            (P_D M).toReal := by
          intro M
          by_cases hgt : t < (sparseLpnAttackCols t M).card
          · have hnot : ¬ ((sparseLpnAttackCols t M).card ≤ t) := by omega
            simp [hgt, hnot]
          · have hle : (sparseLpnAttackCols t M).card ≤ t := by omega
            simp [hgt, hle]
        simp_rw [heach]
        have h1 := congrArg ENNReal.toReal P_D.tsum_coe
        rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h1
      linarith
    suffices hfail :
        (P_D.toOuterMeasure {M | (sparseLpnAttackCols t M).card ≤ t}).toReal ≤
          C_fail / (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) by linarith
    -- Symmetry over `distinctSpMatFinset`:
    -- Let `V_all := spVecFinset (ZMod 2) n k` (`card = N = n.choose k`),
    -- `V_S := V_all.filter (fun v ↦ ∀ i, t ≤ i.1 → v i = 0)` (`card = K = t.choose k`).
    let V_all := spVecFinset (ZMod 2) n k
    let V_S := V_all.filter fun v ↦ ∀ i : Fin n, t ≤ i.1 → v i = 0
    have hV_all_card : V_all.card = n.choose k := by simp [V_all, card_spVecFinset]
    have hV_S_card : V_S.card = t.choose k := by
      -- Bijection between `V_S` and `spVecFinset (ZMod 2) t k` via restricting to `Fin t`!
      let eSub : {v // v ∈ V_S} ≃ {w // w ∈ spVecFinset (ZMod 2) t k} :=
        { toFun := fun ⟨v, hv⟩ ↦
            ⟨fun r ↦ v ⟨r.1, r.2.trans_le ht_le_n⟩, by
              obtain ⟨hvA, hsupp⟩ := Finset.mem_filter.mp hv
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hcard_eq :
                  (Finset.univ.filter fun r : Fin t ↦ v ⟨r.1, r.2.trans_le ht_le_n⟩ ≠ 0).card =
                    (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := by
                refine Finset.card_bij (fun r _ ↦ ⟨r.1, r.2.trans_le ht_le_n⟩)
                  (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp hr).2⟩)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun i hi ↦ ?_)
                have hilt : i.1 < t := by
                  by_contra hge; exact (Finset.mem_filter.mp hi).2 (hsupp i (by omega))
                exact ⟨⟨i.1, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩
              exact hcard_eq.trans (Finset.mem_filter.mp hvA).2⟩
          invFun := fun ⟨w, hw⟩ ↦
            ⟨fun i ↦ if hi : i.1 < t then w ⟨i.1, hi⟩ else 0, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                fun i hge ↦ by simp [Nat.not_lt.mpr hge]⟩
              have hcard_eq :
                  (Finset.univ.filter fun i : Fin n ↦
                    (if hi : i.1 < t then w ⟨i.1, hi⟩ else 0) ≠ 0).card =
                  (Finset.univ.filter fun r : Fin t ↦ w r ≠ 0).card := by
                refine Finset.card_bij
                  (fun i hi ↦ ⟨i.1, by
                    have hne := (Finset.mem_filter.mp hi).2
                    by_contra hge; simp [hge] at hne⟩)
                  (fun i hi ↦ by
                    have hne := (Finset.mem_filter.mp hi).2
                    have hilt : i.1 < t := by by_contra hge; simp [hge] at hne
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hilt] using hne⟩)
                  (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                  (fun r hr ↦ ⟨⟨r.1, r.2.trans_le ht_le_n⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      simpa [r.2] using (Finset.mem_filter.mp hr).2⟩, Fin.ext rfl⟩)
              exact hcard_eq.trans (Finset.mem_filter.mp hw).2⟩
          left_inv := fun ⟨v, hv⟩ ↦ by
            apply Subtype.ext; ext i
            by_cases hi : i.1 < t
            · simp [hi]
            · simp [hi, (Finset.mem_filter.mp hv).2 i (by omega)]
          right_inv := fun ⟨w, _⟩ ↦ by apply Subtype.ext; ext r; simp [r.2] }
      exact ((Fintype.card_coe V_S).symm.trans (Fintype.card_congr eSub)).trans
        ((Fintype.card_coe _).trans (by simp [card_spVecFinset]))
    let p_hit : ℝ := (t.choose k : ℝ) / (n.choose k : ℝ)
    let μ_hit : ℝ := (m n : ℝ) * p_hit
    have hmarg1 : ∀ j : Fin (m n),
        (∑ M ∈ distinctSpMatFinset n (m n) k,
          (if j ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0)) =
        (distinctSpMatFinset n (m n) k).card * p_hit := by
      intro j₀
      let fib (v : Fin n → ZMod 2) :=
        (distinctSpMatFinset n (m n) k).filter fun M ↦ M.col j₀ = v
      have hfib_eq : ∀ v₁ ∈ V_all, ∀ v₂ ∈ V_all, (fib v₁).card = (fib v₂).card := by
        intro v₁ hv₁ v₂ hv₂
        classical
        let swapV : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun u ↦
          if u = v₁ then v₂ else if u = v₂ then v₁ else u
        have hswap_inv : ∀ u, swapV (swapV u) = u := by
          intro u; dsimp [swapV]
          by_cases h1 : u = v₁
          · rw [h1]; simp
          · by_cases h2 : u = v₂
            · rw [h2]; by_cases h12 : v₂ = v₁ <;> simp [h12]
            · simp [h1, h2]
        have hswap_inj : Function.Injective swapV :=
          Function.LeftInverse.injective hswap_inv
        have hswap_mem : ∀ u ∈ V_all, swapV u ∈ V_all := by
          intro u hu; dsimp [swapV]; split_ifs <;> assumption
        refine Finset.card_bij (fun M _ ↦ Matrix.of fun i j ↦ swapV (M.col j) i)
          (fun M hM ↦ ?_)
          (fun M₁ _ M₂ _ heq ↦ ?_)
          (fun M hM ↦ ?_)
        · obtain ⟨hMd, hcol1⟩ := Finset.mem_filter.mp hM
          obtain ⟨_, hsp, hinj⟩ := Finset.mem_filter.mp hMd
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · intro j
            have hjV : M.col j ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j⟩
            exact (Finset.mem_filter.mp (hswap_mem _ hjV)).2
          · intro a b hab
            have h1 : swapV (M.col a) = swapV (M.col b) := funext fun i ↦ congrFun hab i
            exact hinj (hswap_inj h1)
          · ext i; change swapV (M.col j₀) i = v₂ i; rw [hcol1]; dsimp [swapV]; simp
        · ext i j
          have hcol : swapV (M₁.col j) = swapV (M₂.col j) :=
            funext fun i' ↦ congrFun (congrFun heq i') j
          exact congrFun (hswap_inj hcol) i
        · obtain ⟨hMd, hcol2⟩ := Finset.mem_filter.mp hM
          obtain ⟨_, hsp, hinj⟩ := Finset.mem_filter.mp hMd
          refine ⟨Matrix.of fun i j ↦ swapV (M.col j) i, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · intro j
              have hjV : M.col j ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j⟩
              exact (Finset.mem_filter.mp (hswap_mem _ hjV)).2
            · intro a b hab
              exact hinj (hswap_inj (funext fun i ↦ congrFun hab i))
            · ext i; change swapV (M.col j₀) i = v₁ i; rw [hcol2]
              dsimp [swapV]; by_cases h12 : v₂ = v₁ <;> simp [h12]
          · ext i j; exact congrFun (hswap_inv (M.col j)) i
      obtain ⟨v₀, hv₀⟩ := spVecFinset_nonempty (ZMod 2) hkn
      have htot_card :
          (distinctSpMatFinset n (m n) k).card = V_all.card * (fib v₀).card := by
        have hpart :
            (distinctSpMatFinset n (m n) k).card = ∑ v ∈ V_all, (fib v).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext M
            simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
            refine ⟨fun hM ↦ ⟨M.col j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hM).2.1 j₀⟩, hM, rfl⟩,
              fun ⟨_, _, hM, _⟩ ↦ hM⟩
          · intro u _ v _ huv
            exact Finset.disjoint_left.mpr fun M hMu hMv ↦
              huv ((Finset.mem_filter.mp hMu).2.symm.trans (Finset.mem_filter.mp hMv).2)
        rw [hpart, Finset.sum_congr rfl fun v hv ↦ hfib_eq v hv v₀ hv₀,
          Finset.sum_const, smul_eq_mul]
      have hhit_card :
          ((distinctSpMatFinset n (m n) k).filter fun M ↦ j₀ ∈ sparseLpnAttackCols t M).card =
            V_S.card * (fib v₀).card := by
        have hpart :
            ((distinctSpMatFinset n (m n) k).filter fun M ↦ j₀ ∈ sparseLpnAttackCols t M).card =
              ∑ v ∈ V_S, (fib v).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext M
            simp only [Finset.mem_filter, Finset.mem_biUnion, fib, V_S, sparseLpnAttackCols,
              Finset.mem_univ, true_and]
            refine ⟨fun ⟨hM, hsupp⟩ ↦ ⟨M.col j₀, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hM).2.1 j₀⟩, hsupp⟩, hM, rfl⟩,
              fun ⟨v, ⟨_, hvS⟩, hM, hcol⟩ ↦ ⟨hM,
                fun i hi ↦ (congrFun hcol i).trans (hvS i hi)⟩⟩
          · intro u _ v _ huv
            exact Finset.disjoint_left.mpr fun M hMu hMv ↦
              huv ((Finset.mem_filter.mp hMu).2.symm.trans (Finset.mem_filter.mp hMv).2)
        rw [hpart, Finset.sum_congr rfl fun v hv ↦ hfib_eq v (Finset.mem_filter.mp hv).1 v₀ hv₀,
          Finset.sum_const, smul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        hhit_card, htot_card, hV_S_card, hV_all_card]
      dsimp [p_hit]
      push_cast
      have hnch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
      field_simp [hnch_pos.ne']
    have hmarg2 : ∀ j₁ j₂ : Fin (m n), j₁ ≠ j₂ →
        (∑ M ∈ distinctSpMatFinset n (m n) k,
          (if j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0)) ≤
        (distinctSpMatFinset n (m n) k).card * p_hit ^ 2 := by
      intro j₁ j₂ hj_ne
      let AllPairs := (V_all ×ˢ V_all).filter fun uv ↦ uv.1 ≠ uv.2
      let HitPairs := (V_S ×ˢ V_S).filter fun uv ↦ uv.1 ≠ uv.2
      let fib2 (uv : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
        (distinctSpMatFinset n (m n) k).filter fun M ↦ M.col j₁ = uv.1 ∧ M.col j₂ = uv.2
      have hfib2_eq : ∀ p₁ ∈ AllPairs, ∀ p₂ ∈ AllPairs, (fib2 p₁).card = (fib2 p₂).card := by
        rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂
        obtain ⟨hp₁_prod, hne1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp hp₁_prod
        obtain ⟨hp₂_prod, hne2⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp hp₂_prod
        -- Bijection `(V_all.erase u₁).erase v₁ ≃ (V_all.erase u₂).erase v₂` by equal cardinality!
        let R1 := (V_all.erase u₁).erase v₁
        let R2 := (V_all.erase u₂).erase v₂
        have hcardR : R1.card = R2.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne1.symm, hv₁⟩),
            Finset.card_erase_of_mem hu₁,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne2.symm, hv₂⟩),
            Finset.card_erase_of_mem hu₂]
        let eRest : R1 ≃ R2 :=
          (R1.equivFinOfCardEq rfl).trans (R2.equivFinOfCardEq hcardR.symm).symm
        classical
        let permV : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun w ↦
          if w = u₁ then u₂
          else if w = v₁ then v₂
          else if hw : w ∈ R1 then (eRest ⟨w, hw⟩).1
          else w
        let permInv : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun w ↦
          if w = u₂ then u₁
          else if w = v₂ then v₁
          else if hw : w ∈ R2 then (eRest.symm ⟨w, hw⟩).1
          else w
        have hleft_V : ∀ w ∈ V_all, permInv (permV w) = w := by
          intro w hwV
          dsimp [permV, permInv]
          by_cases hw_u1 : w = u₁
          · rw [hw_u1]; simp
          · by_cases hw_v1 : w = v₁
            · rw [hw_v1]; simp [hne1.symm, hne2.symm]
            · have hwR1 : w ∈ R1 :=
                Finset.mem_erase.mpr ⟨hw_v1, Finset.mem_erase.mpr ⟨hw_u1, hwV⟩⟩
              simp only [hw_u1, hw_v1, hwR1, ↓reduceIte, ↓reduceDIte]
              have hmem2 := (eRest ⟨w, hwR1⟩).2
              have hnot_v2 : (eRest ⟨w, hwR1⟩).1 ≠ v₂ := Finset.ne_of_mem_erase hmem2
              have hnot_u2 : (eRest ⟨w, hwR1⟩).1 ≠ u₂ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem2)
              simp [hnot_u2, hnot_v2, hmem2]
        have hright_V : ∀ w ∈ V_all, permV (permInv w) = w := by
          intro w hwV
          dsimp [permV, permInv]
          by_cases hw_u2 : w = u₂
          · rw [hw_u2]; simp
          · by_cases hw_v2 : w = v₂
            · rw [hw_v2]; simp [hne1.symm, hne2.symm]
            · have hwR2 : w ∈ R2 :=
                Finset.mem_erase.mpr ⟨hw_v2, Finset.mem_erase.mpr ⟨hw_u2, hwV⟩⟩
              simp only [hw_u2, hw_v2, hwR2, ↓reduceIte, ↓reduceDIte]
              have hmem1 := (eRest.symm ⟨w, hwR2⟩).2
              have hnot_v1 : (eRest.symm ⟨w, hwR2⟩).1 ≠ v₁ := Finset.ne_of_mem_erase hmem1
              have hnot_u1 : (eRest.symm ⟨w, hwR2⟩).1 ≠ u₁ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem1)
              simp [hnot_u1, hnot_v1, hmem1]
        have hperm_mem : ∀ w ∈ V_all, permV w ∈ V_all := by
          intro w hwV; dsimp [permV]
          by_cases h1 : w = u₁
          · rw [ite_eq_left h1]; exact hu₂
          · by_cases h2 : w = v₁
            · rw [ite_eq_right h1, ite_eq_left h2]; exact hv₂
            · have hwR1 : w ∈ R1 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hwV⟩⟩
              simp only [h1, h2, hwR1, ↓reduceIte, ↓reduceDIte]
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eRest ⟨w, hwR1⟩).2)
        have hinv_mem : ∀ w ∈ V_all, permInv w ∈ V_all := by
          intro w hwV; dsimp [permInv]
          by_cases h1 : w = u₂
          · rw [ite_eq_left h1]; exact hu₁
          · by_cases h2 : w = v₂
            · rw [ite_eq_right h1, ite_eq_left h2]; exact hv₁
            · have hwR2 : w ∈ R2 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hwV⟩⟩
              simp only [h1, h2, hwR2, ↓reduceIte, ↓reduceDIte]
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eRest.symm ⟨w, hwR2⟩).2)
        refine Finset.card_bij (fun M _ ↦ Matrix.of fun i j ↦ permV (M.col j) i)
          (fun M hM ↦ ?_)
          (fun M₁ hM₁ M₂ hM₂ heq ↦ ?_)
          (fun M hM ↦ ?_)
        · obtain ⟨hMd, hc1, hc2⟩ := Finset.mem_filter.mp hM
          obtain ⟨_, hsp, hinj⟩ := Finset.mem_filter.mp hMd
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
          · intro j
            exact (Finset.mem_filter.mp (hperm_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hsp j⟩))).2
          · intro a b hab
            have heq_p : permV (M.col a) = permV (M.col b) := funext fun i ↦ congrFun hab i
            have haV : M.col a ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp a⟩
            have hbV : M.col b ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp b⟩
            have := congrArg permInv heq_p
            rw [hleft_V _ haV, hleft_V _ hbV] at this
            exact hinj this
          · ext i; change permV (M.col j₁) i = u₂ i; rw [hc1]; simp [permV]
          · ext i; change permV (M.col j₂) i = v₂ i; rw [hc2]; simp [permV, hne1.symm]
        · obtain ⟨hMd1, _⟩ := Finset.mem_filter.mp hM₁
          obtain ⟨hMd2, _⟩ := Finset.mem_filter.mp hM₂
          ext i j
          have haV : M₁.col j ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hMd1).2.1 j⟩
          have hbV : M₂.col j ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hMd2).2.1 j⟩
          have hcol : permV (M₁.col j) = permV (M₂.col j) :=
            funext fun i' ↦ congrFun (congrFun heq i') j
          have := congrArg permInv hcol
          rw [hleft_V _ haV, hleft_V _ hbV] at this
          exact congrFun this i
        · obtain ⟨hMd, hc1, hc2⟩ := Finset.mem_filter.mp hM
          obtain ⟨_, hsp, hinj⟩ := Finset.mem_filter.mp hMd
          refine ⟨Matrix.of fun i j ↦ permInv (M.col j) i, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
            · intro j
              exact (Finset.mem_filter.mp (hinv_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hsp j⟩))).2
            · intro a b hab
              have heq_p : permInv (M.col a) = permInv (M.col b) := funext fun i ↦ congrFun hab i
              have haV : M.col a ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp a⟩
              have hbV : M.col b ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp b⟩
              have := congrArg permV heq_p
              rw [hright_V _ haV, hright_V _ hbV] at this
              exact hinj this
            · ext i; change permInv (M.col j₁) i = u₁ i; rw [hc1]; simp [permInv]
            · ext i; change permInv (M.col j₂) i = v₁ i; rw [hc2]; simp [permInv, hne2.symm]
          · ext i j
            have hjV : M.col j ∈ V_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j⟩
            exact congrFun (hright_V _ hjV) i
      -- `AllPairs` is nonempty since `V_all.card = n.choose k ≥ (k + 2).choose k ≥ 2`!
      have hAll_card : AllPairs.card = V_all.card * (V_all.card - 1) := by
        have h1 : AllPairs = V_all.biUnion (fun u ↦ (V_all.erase u).map
            ⟨fun v ↦ (u, v), fun _ _ h ↦ Prod.mk.inj h |>.2⟩) := by
          ext ⟨u, v⟩
          simp only [AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_map, Finset.mem_erase]
          refine ⟨fun ⟨⟨hu, hv⟩, hne⟩ ↦ ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl⟩, ?_⟩
          rintro ⟨u', hu', v', ⟨hne, hv'⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hu', hv'⟩, hne.symm⟩
        rw [h1, Finset.card_biUnion (fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun p hpu hpv ↦ by
          obtain ⟨_, _, h1⟩ := Finset.mem_map.mp hpu
          obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hpv
          exact huv ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))]
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [Finset.card_map, Finset.card_erase_of_mem hu],
          Finset.sum_const, smul_eq_mul]
      have hHit_card : HitPairs.card = V_S.card * (V_S.card - 1) := by
        have h1 : HitPairs = V_S.biUnion (fun u ↦ (V_S.erase u).map
            ⟨fun v ↦ (u, v), fun _ _ h ↦ Prod.mk.inj h |>.2⟩) := by
          ext ⟨u, v⟩
          simp only [HitPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_map, Finset.mem_erase]
          refine ⟨fun ⟨⟨hu, hv⟩, hne⟩ ↦ ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl⟩, ?_⟩
          rintro ⟨u', hu', v', ⟨hne, hv'⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hu', hv'⟩, hne.symm⟩
        rw [h1, Finset.card_biUnion (fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun p hpu hpv ↦ by
          obtain ⟨_, _, h1⟩ := Finset.mem_map.mp hpu
          obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hpv
          exact huv ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))]
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [Finset.card_map, Finset.card_erase_of_mem hu],
          Finset.sum_const, smul_eq_mul]
      have hV_ge2 : 2 ≤ V_all.card := by
        rw [hV_all_card]
        have hmono := Nat.choose_le_choose k (by omega : k + 1 ≤ n)
        rw [Nat.choose_succ_self_right] at hmono
        omega
      have hAll_pos : 0 < AllPairs.card := by
        rw [hAll_card]; exact Nat.mul_pos (by omega) (by omega)
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hAll_pos
      have htot2 :
          (distinctSpMatFinset n (m n) k).card = AllPairs.card * (fib2 p₀).card := by
        have hpart :
            (distinctSpMatFinset n (m n) k).card = ∑ p ∈ AllPairs, (fib2 p).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext M
            simp only [Finset.mem_biUnion, fib2, AllPairs, Finset.mem_filter, Finset.mem_product]
            refine ⟨fun hM ↦ ?_, fun ⟨_, _, hM, _⟩ ↦ hM⟩
            obtain ⟨_, hsp, hinj⟩ := Finset.mem_filter.mp hM
            exact ⟨(M.col j₁, M.col j₂), ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j₁⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j₂⟩⟩, fun h ↦ hj_ne (hinj h)⟩,
              hM, rfl, rfl⟩
          · intro p₁ _ p₂ _ hne_p
            exact Finset.disjoint_left.mpr fun M hm1 hm2 ↦ hne_p (Prod.ext
              ((Finset.mem_filter.mp hm1).2.1.symm.trans (Finset.mem_filter.mp hm2).2.1)
              ((Finset.mem_filter.mp hm1).2.2.symm.trans (Finset.mem_filter.mp hm2).2.2))
        rw [hpart, Finset.sum_congr rfl fun p hp ↦ hfib2_eq p hp p₀ hp₀,
          Finset.sum_const, smul_eq_mul]
      have hhit2 :
          ((distinctSpMatFinset n (m n) k).filter fun M ↦
            j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M).card =
          HitPairs.card * (fib2 p₀).card := by
        have hHit_sub : HitPairs ⊆ AllPairs := fun p hp ↦ by
          obtain ⟨hprod, hne_p⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩, hne_p⟩
        have hpart :
            ((distinctSpMatFinset n (m n) k).filter fun M ↦
              j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M).card =
            ∑ p ∈ HitPairs, (fib2 p).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext M
            simp only [Finset.mem_filter, Finset.mem_biUnion, fib2, HitPairs, Finset.mem_product,
              V_S, sparseLpnAttackCols, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hM, hs1, hs2⟩ ↦ ?_,
              fun ⟨⟨u, v⟩, ⟨⟨⟨_, huS⟩, ⟨_, hvS⟩⟩, _⟩, hM, hc1, hc2⟩ ↦
                ⟨hM, fun i hi ↦ (congrFun hc1 i).trans (huS i hi),
                 fun i hi ↦ (congrFun hc2 i).trans (hvS i hi)⟩⟩
            obtain ⟨_, hsp, hinj⟩ := Finset.mem_filter.mp hM
            exact ⟨(M.col j₁, M.col j₂),
              ⟨⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j₁⟩, hs1⟩,
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp j₂⟩, hs2⟩⟩,
               fun h ↦ hj_ne (hinj h)⟩, hM, rfl, rfl⟩
          · intro p₁ _ p₂ _ hne_p
            exact Finset.disjoint_left.mpr fun M hm1 hm2 ↦ hne_p (Prod.ext
              ((Finset.mem_filter.mp hm1).2.1.symm.trans (Finset.mem_filter.mp hm2).2.1)
              ((Finset.mem_filter.mp hm1).2.2.symm.trans (Finset.mem_filter.mp hm2).2.2))
        rw [hpart, Finset.sum_congr rfl fun p hp ↦ hfib2_eq p (hHit_sub hp) p₀ hp₀,
          Finset.sum_const, smul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hhit2, htot2]
      -- Negative correlation: `HitPairs.card / AllPairs.card = (K * (K - 1)) / (N * (N - 1)) ≤ (K /
      -- N) ^ 2`!
      have hneg_corr :
          (HitPairs.card : ℝ) ≤ (AllPairs.card : ℝ) * p_hit ^ 2 := by
        rw [hHit_card, hAll_card, hV_S_card, hV_all_card]
        dsimp [p_hit]
        set K := t.choose k
        set N := n.choose k
        have hKN : K ≤ N := Nat.choose_le_choose k ht_le_n
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by rw [← hV_all_card]; omega)
        rcases Nat.eq_zero_or_pos K with hK0 | hKpos
        · simp [hK0]
        · rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hN_pos),
            Nat.cast_mul, Nat.cast_mul]
          rw [Nat.cast_sub hKpos, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have hKNR : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
          have hdiff_id :
              (N : ℝ) * ((N : ℝ) - 1) * (K : ℝ) ^ 2 -
                (K : ℝ) * ((K : ℝ) - 1) * (N : ℝ) ^ 2 =
              (K : ℝ) * (N : ℝ) * ((N : ℝ) - (K : ℝ)) := by ring
          have hnonneg : 0 ≤ (K : ℝ) * (N : ℝ) * ((N : ℝ) - (K : ℝ)) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hKNR)
          linarith
      push_cast
      exact (mul_le_mul_of_nonneg_right hneg_corr (Nat.cast_nonneg _)).trans_eq (by ring)
    -- Chebyshev's inequality on `X(M) = ((sparseLpnAttackCols t M).card : ℝ)`:
    -- `∑_{M ∈ D} (X(M) - μ_hit) ^ 2 ≤ D.card * μ_hit`!
    let D_fin := distinctSpMatFinset n (m n) k
    have hD_pos : (0 : ℝ) < (D_fin.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (distinctSpMatFinset_nonempty (hm_hi n hkn)))
    have hsum_X : (∑ M ∈ D_fin, ((sparseLpnAttackCols t M).card : ℝ)) =
        (D_fin.card : ℝ) * μ_hit := by
      have hexpX : ∀ M : Matrix (Fin n) (Fin (m n)) (ZMod 2),
          ((sparseLpnAttackCols t M).card : ℝ) =
            ∑ j : Fin (m n), if j ∈ sparseLpnAttackCols t M then 1 else 0 := by
        intro M
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hexpX]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ hmarg1 j,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [μ_hit]; ring
    have hsum_X2 : (∑ M ∈ D_fin, ((sparseLpnAttackCols t M).card : ℝ) ^ 2) ≤
        (D_fin.card : ℝ) * (μ_hit + μ_hit ^ 2) := by
      have hexpX2 : ∀ M : Matrix (Fin n) (Fin (m n)) (ZMod 2),
          ((sparseLpnAttackCols t M).card : ℝ) ^ 2 =
            ((sparseLpnAttackCols t M).card : ℝ) +
              ∑ j₁ : Fin (m n), ∑ j₂ ∈ Finset.univ.erase j₁,
                if j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M then 1 else 0 := by
        intro M
        have h1 : ((sparseLpnAttackCols t M).card : ℝ) =
            ∑ j : Fin (m n), if j ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1, sq, Finset.sum_mul]
        have hdiag : ∀ j₁ : Fin (m n),
            (if j₁ ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0) *
              (∑ j₂ : Fin (m n), if j₂ ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0) =
            (if j₁ ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0) +
              ∑ j₂ ∈ Finset.univ.erase j₁,
                if j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M then 1 else 0 := by
          intro j₁
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), mul_add, Finset.mul_sum]
          congr 1
          · split_ifs <;> ring
          · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            by_cases hA : j₁ ∈ sparseLpnAttackCols t M <;>
              by_cases hB : j₂ ∈ sparseLpnAttackCols t M <;> simp [hA, hB]
        rw [Finset.sum_congr rfl (fun j₁ _ ↦ hdiag j₁), Finset.sum_add_distrib]
      simp_rw [hexpX2]
      rw [Finset.sum_add_distrib, hsum_X]
      have hoff :
          (∑ M ∈ D_fin, ∑ j₁ : Fin (m n), ∑ j₂ ∈ Finset.univ.erase j₁,
            if j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0) ≤
          (D_fin.card : ℝ) * μ_hit ^ 2 := by
        rw [Finset.sum_comm]
        have hj1_le : ∀ j₁ : Fin (m n),
            (∑ M ∈ D_fin, ∑ j₂ ∈ Finset.univ.erase j₁,
              if j₁ ∈ sparseLpnAttackCols t M ∧ j₂ ∈ sparseLpnAttackCols t M then (1 : ℝ) else 0) ≤
            ((m n : ℝ)) * ((D_fin.card : ℝ) * p_hit ^ 2) := by
          intro j₁
          rw [Finset.sum_comm]
          calc
            _ ≤ ∑ _j₂ ∈ Finset.univ.erase j₁, ((D_fin.card : ℝ) * p_hit ^ 2) :=
                Finset.sum_le_sum fun j₂ hj₂ ↦ hmarg2 j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm
            _ = (((Finset.univ.erase j₁).card : ℝ)) * ((D_fin.card : ℝ) * p_hit ^ 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m n : ℝ) * ((D_fin.card : ℝ) * p_hit ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_erase_le.trans_eq (by simp))
        calc
          _ ≤ ∑ _j₁ : Fin (m n), ((m n : ℝ) * ((D_fin.card : ℝ) * p_hit ^ 2)) :=
              Finset.sum_le_sum fun j₁ _ ↦ hj1_le j₁
          _ = (D_fin.card : ℝ) * μ_hit ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, μ_hit]
              ring
      linarith
    have hvar :
        (∑ M ∈ D_fin, (((sparseLpnAttackCols t M).card : ℝ) - μ_hit) ^ 2) ≤
          (D_fin.card : ℝ) * μ_hit := by
      have hexp_sq : ∀ M : Matrix (Fin n) (Fin (m n)) (ZMod 2),
          (((sparseLpnAttackCols t M).card : ℝ) - μ_hit) ^ 2 =
            ((sparseLpnAttackCols t M).card : ℝ) ^ 2 -
              2 * μ_hit * ((sparseLpnAttackCols t M).card : ℝ) + μ_hit ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      rw [hsum_X]
      calc
        (∑ x ∈ D_fin, ((sparseLpnAttackCols t x).card : ℝ) ^ 2) -
            2 * μ_hit * ((D_fin.card : ℝ) * μ_hit) + (D_fin.card : ℝ) * μ_hit ^ 2
            ≤ (D_fin.card : ℝ) * (μ_hit + μ_hit ^ 2) -
                2 * μ_hit * ((D_fin.card : ℝ) * μ_hit) + (D_fin.card : ℝ) * μ_hit ^ 2 := by
              gcongr
        _ = (D_fin.card : ℝ) * μ_hit := by ring
    -- Lower bound `μ_hit ≥ (c_0 / (2 * e) ^ k) * (n ^ δ) * n ^ ((D - 1) * k * (1 - δ)) ≥ 2 * t`!
    have hμ_ge :
        (c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ δ *
          (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) ≤ μ_hit := by
      dsimp [μ_hit, p_hit]
      obtain ⟨ht_ch, -⟩ := binomial_approx_bounds (by omega : 1 ≤ k) ht_ge_k
      obtain ⟨-, hn_ch⟩ := binomial_approx_bounds (by omega : 1 ≤ k) hkn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_ge : ((t : ℝ) / (Real.exp 1 * (n : ℝ))) ^ k ≤
          (t.choose k : ℝ) / (n.choose k : ℝ) := by
        have h1 : ((t : ℝ) / (k : ℝ)) ^ k / ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) =
            ((t : ℝ) / (Real.exp 1 * (n : ℝ))) ^ k := by
          rw [← div_pow]
          congr 1
          field_simp [(by positivity : (k : ℝ) ≠ 0), hn_pos.ne']
        rw [← h1]
        exact div_le_div₀ (by positivity) ht_ch
          (Nat.cast_pos.mpr (Nat.choose_pos hkn)) hn_ch
      have ht_ge_nd :
          ((n : ℝ) ^ δ / (2 * Real.exp 1 * (n : ℝ))) ^ k ≤
            ((t : ℝ) / (Real.exp 1 * (n : ℝ))) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [show (n : ℝ) ^ δ / (2 * Real.exp 1 * (n : ℝ)) =
          ((n : ℝ) ^ δ / 2) / (Real.exp 1 * (n : ℝ)) by ring]
        exact div_le_div_of_nonneg_right ht_half (by positivity)
      have hm_p := mul_le_mul hm_n (ht_ge_nd.trans hp_ge) (by positivity) (Nat.cast_nonneg _)
      refine le_trans ?_ hm_p
      -- Exact exponent simplification!
      rw [mCompress_eq, div_pow, mul_pow (2 * Real.exp 1),
        ← Real.rpow_natCast ((n : ℝ) ^ δ) k, ← Real.rpow_natCast (n : ℝ) k,
        ← Real.rpow_mul hn_pos.le]
      have hexp_eq :
          (n : ℝ) ^ (1 + (D * (k : ℝ) - 1) * (1 - δ)) *
            ((n : ℝ) ^ (δ * (k : ℝ)) / ((2 * Real.exp 1) ^ k * (n : ℝ) ^ (k : ℝ))) =
          (1 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ δ *
            (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) := by
        have hpow_comb :
            (n : ℝ) ^ (1 + (D * (k : ℝ) - 1) * (1 - δ)) * (n : ℝ) ^ (δ * (k : ℝ)) /
              (n : ℝ) ^ (k : ℝ) =
            (n : ℝ) ^ δ * (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
        have hden : (2 * Real.exp 1) ^ k ≠ 0 := by positivity
        calc
          (n : ℝ) ^ (1 + (D * (k : ℝ) - 1) * (1 - δ)) *
              ((n : ℝ) ^ (δ * (k : ℝ)) / ((2 * Real.exp 1) ^ k * (n : ℝ) ^ (k : ℝ)))
              = (1 / (2 * Real.exp 1) ^ k) *
                  ((n : ℝ) ^ (1 + (D * (k : ℝ) - 1) * (1 - δ)) *
                    (n : ℝ) ^ (δ * (k : ℝ)) / (n : ℝ) ^ (k : ℝ)) := by
                field_simp [hden]
          _ = _ := by rw [hpow_comb]; ring
      rw [mul_assoc c_0, hexp_eq]
      exact le_of_eq (by ring)
    have hμ_ge_2t : 2 * (t : ℝ) < μ_hit := by
      have h4 : 4 ≤ (c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) := by
        have h1 := mul_le_mul_of_nonneg_left hexc_big (by positivity : 0 ≤
          c_0 / (2 * Real.exp 1) ^ k)
        have h2 : (c_0 / (2 * Real.exp 1) ^ k) * (4 * (2 * Real.exp 1) ^ k / c_0) = 4 := by
          field_simp [hc0.ne', (by positivity : (2 * Real.exp 1) ^ k ≠ 0)]
        linarith
      have ht_le : (t : ℝ) ≤ (n : ℝ) ^ δ := Nat.floor_le (by positivity)
      have hnd_pos : 0 < (n : ℝ) ^ δ := by linarith
      have h4nd : 4 * (n : ℝ) ^ δ ≤
          (c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ δ *
            (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) :=
        (mul_le_mul_of_nonneg_right h4 hnd_pos.le).trans_eq (by ring)
      linarith [h4nd, hμ_ge]
    -- Chebyshev step: on `{M ∈ D_fin | |T| ≤ t}`, `(X(M) - μ_hit)^2 ≥ (μ_hit / 2)^2 = μ_hit^2 / 4`!
    have hcheb_card :
        ((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ) *
          (μ_hit ^ 2 / 4) ≤ (D_fin.card : ℝ) * μ_hit := by
      calc
        _ = ∑ _M ∈ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t), (μ_hit ^ 2 / 4) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ M ∈ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t),
              (((sparseLpnAttackCols t M).card : ℝ) - μ_hit) ^ 2 := by
            refine Finset.sum_le_sum fun M hM ↦ ?_
            have hle : ((sparseLpnAttackCols t M).card : ℝ) ≤ (t : ℝ) :=
              Nat.cast_le.mpr (Finset.mem_filter.mp hM).2
            have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
            have hsq := pow_le_pow_left₀ (by linarith)
              (by linarith : μ_hit / 2 ≤ μ_hit - ((sparseLpnAttackCols t M).card : ℝ)) 2
            linarith [hsq, show (μ_hit / 2) ^ 2 = μ_hit ^ 2 / 4 by ring,
              show (μ_hit - ((sparseLpnAttackCols t M).card : ℝ)) ^ 2 =
                (((sparseLpnAttackCols t M).card : ℝ) - μ_hit) ^ 2 by ring]
        _ ≤ ∑ M ∈ D_fin, (((sparseLpnAttackCols t M).card : ℝ) - μ_hit) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
        _ ≤ (D_fin.card : ℝ) * μ_hit := hvar
    have hprob_eq :
        (P_D.toOuterMeasure {M | (sparseLpnAttackCols t M).card ≤ t}).toReal =
          ((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ) /
            (D_fin.card : ℝ) := by
      rw [PMF.toOuterMeasure_apply_fintype]
      have hsum :
          (∑ M : Matrix (Fin n) (Fin (m n)) (ZMod 2),
            ({M | (sparseLpnAttackCols t M).card ≤ t} : Set _).indicator P_D M) =
          ((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ≥0∞) *
            (D_fin.card : ℝ≥0∞)⁻¹ := by
        refine (Finset.sum_congr rfl
          (g := fun M ↦ if M ∈ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t) then
            (D_fin.card : ℝ≥0∞)⁻¹ else 0) fun M _ ↦ ?_).trans ?_
        · by_cases h1 : (sparseLpnAttackCols t M).card ≤ t <;> by_cases h2 : M ∈ D_fin
          · have hm : M ∈ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t) :=
              Finset.mem_filter.mpr ⟨h2, h1⟩
            have hs : M ∈ ({M | (sparseLpnAttackCols t M).card ≤ t} : Set _) := h1
            rw [Set.indicator_of_mem hs, ite_eq_left hm]
            simp [P_D, distinctKSparseMatrixPMF, PMF.uniformOfFinset_apply, D_fin, h2]
          · have hnot : M ∉ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t) :=
              fun hm ↦ h2 (Finset.mem_filter.mp hm).1
            have hs : M ∈ ({M | (sparseLpnAttackCols t M).card ≤ t} : Set _) := h1
            rw [Set.indicator_of_mem hs, ite_eq_right hnot]
            simp [P_D, distinctKSparseMatrixPMF, PMF.uniformOfFinset_apply, D_fin, h2]
          · have hnot : M ∉ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t) :=
              fun hm ↦ h1 (Finset.mem_filter.mp hm).2
            have hs : M ∉ ({M | (sparseLpnAttackCols t M).card ≤ t} : Set _) := h1
            rw [Set.indicator_of_notMem hs, ite_eq_right hnot]
          · have hnot : M ∉ D_fin.filter (fun M ↦ (sparseLpnAttackCols t M).card ≤ t) :=
              fun hm ↦ h2 (Finset.mem_filter.mp hm).1
            have hs : M ∉ ({M | (sparseLpnAttackCols t M).card ≤ t} : Set _) := h1
            rw [Set.indicator_of_notMem hs, ite_eq_right hnot]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [hprob_eq]
    have hμ_pos : 0 < μ_hit := by
      have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    have h4_div :
        ((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ) /
          (D_fin.card : ℝ) ≤ 4 / μ_hit := by
      rw [div_le_div_iff₀ hD_pos hμ_pos]
      have hmul : (((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ) *
          (μ_hit / 4)) * μ_hit ≤ (4 * (D_fin.card : ℝ) / 4) * μ_hit := by
        linarith [show ((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ) *
            (μ_hit / 4) * μ_hit =
          ((D_fin.filter fun M ↦ (sparseLpnAttackCols t M).card ≤ t).card : ℝ) *
            (μ_hit ^ 2 / 4) by ring,
          show 4 * (D_fin.card : ℝ) / 4 * μ_hit = (D_fin.card : ℝ) * μ_hit by ring,
          hcheb_card]
      have hdiv4 := le_of_mul_le_mul_right hmul hμ_pos
      linarith
    refine h4_div.trans ?_
    -- `4 / μ_hit ≤ C_fail / n ^ ((D - 1) * k * (1 - δ))` because `(n : ℝ) ^ δ ≥ 1`!
    have hnd1 : 1 ≤ (n : ℝ) ^ δ := by linarith
    have hμ_ge' :
        (c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) ≤ μ_hit := by
      calc
        (c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ))
            = (c_0 / (2 * Real.exp 1) ^ k) * 1 *
                (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) := by ring
        _ ≤ (c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ δ *
              (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnd1 (by positivity)) (by positivity)
        _ ≤ μ_hit := hμ_ge
    calc
      4 / μ_hit ≤ 4 / ((c_0 / (2 * Real.exp 1) ^ k) * (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ))) :=
        div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by positivity) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)) hμ_ge'
      _ = C_fail / (n : ℝ) ^ ((D - 1) * (k : ℝ) * (1 - δ)) := by
        dsimp [C_fail]
        field_simp [hc0.ne', (by positivity : (2 * Real.exp 1) ^ k ≠ 0)]
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    split_ifs with hkn
    · exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _) |>.trans_eq
        ENNReal.toReal_one
    · exact le_rfl

end Papers.arxiv_2402_03633

end
