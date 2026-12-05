module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter,
   "Diagonal poset Ramsey numbers", arXiv:2402.13423v1, https://arxiv.org/abs/2402.13423, DOI:
   https://doi.org/10.1016/j.disc.2025.114858. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_13423.BlobLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Off-Diagonal Upper Bound on $R(Q_m, Q_n)$

Formalization of Section 3, Theorem 1, Corollary 2, and Section 6 (`arXiv:2402.13423v1`) under
standard Lean axioms:
* `epsilon_ineq_of_pow_25_le`: Proposition 8 (lines 432–449).
* `isPosetRamsey2_of_blob_params`, `posetRamsey2_cube_le_of_blob_params`: Section 3.1–3.3
  blue embedding and red truncated-blob dichotomy (lines 466–578).
* `posetRamsey2_cube_le_of_exact_params`, `posetRamsey2_cube_le_add_two_mul`,
  `posetRamsey2_cube_le_of_pow_25_le`: Theorem 1 (lines 195–198).
* `posetRamsey2_diag_eventually_le`, `posetRamseyDiag_two_eventually_le`: Corollary 2 (line 212).
* `posetRamsey2_cube_le_of_1024_le`, `posetRamsey2_cube_le_of_32_le_div_32`: Section 6 (line 852).
* `exists_counterexample_unrounded_blob_params`, `offDiagCube_nonvacuity_witness`: rounding
  counterexample and non-vacuity witnesses.

## Formalization notes

* **Section 3.2–3.3, lines 466–577 (omitted floor/ceiling rounding for general $\varepsilon$)**:
  the proof sets $t_\mu = (1 - \varepsilon)\log_2 m$ and $t_\eta = \frac{n}{m} t_\mu$ as integer
  truncation depths on $[N]$ with $N = n(m - (1 - \varepsilon)^2 \log_2 m)$. When
  $(1 - \varepsilon)\log_2 m$ is non-integral, integer rounding can violate the proof's volume
  inequalities at $\lfloor N \rfloor$ (witnessed at $m = 1024, n = 10240, \varepsilon = 0.2894$ in
  `exists_counterexample_unrounded_blob_params`). The formalization provides the exact-integer
  theorem (`posetRamsey2_cube_le_of_exact_params`), the unconditional real-$\varepsilon$ bound with
  $+2n$ slack (`posetRamsey2_cube_le_add_two_mul`), and verbatim proofs of the $m \ge 2^{25}$,
  diagonal, $m \ge 1024$, and $32 \le m \le n/32$ bounds.
-/

public section

namespace Papers.arxiv_2402_13423

open Order

/-! ### 1. Proposition 8 and Elementary Analytic Bounds -/

section AnalyticBounds

private lemma logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma le_logb_two_of_pow_le {m k : ℕ} (h : 2 ^ k ≤ m) : (k : ℝ) ≤ Real.logb 2 m :=
  logb_two_pow_nat k ▸ Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)

private lemma lt_logb_two_of_pow_lt {m k : ℕ} (h : 2 ^ k < m) : (k : ℝ) < Real.logb 2 m :=
  logb_two_pow_nat k ▸ Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast h)

private lemma logb_two_le_of_le_pow {m k : ℕ} (hm : 1 ≤ m) (h : m ≤ 2 ^ k) :
    Real.logb 2 m ≤ (k : ℝ) :=
  logb_two_pow_nat k ▸
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm) (by exact_mod_cast h)

private lemma logb_two_lt_self {m : ℕ} (hm : 1 ≤ m) : Real.logb 2 m < (m : ℝ) := by
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr hm)
    (by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m) : (m : ℝ) < (2 : ℝ) ^ m)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

private lemma inv_le_one_sub_logb_of_le_one_fifth {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε ≤ 1 / 5) :
    1 - Real.logb 2 ε ≤ 1 / ε := by
  set u : ℝ := 1 / ε; have hu_pos : 0 < u := div_pos one_pos hε0
  have hu5 : 5 ≤ u := (le_div_iff₀ hε0).mpr (by linarith)
  rw [show ε = u⁻¹ by simp [u], Real.logb_inv, sub_neg_eq_add]
  have hlog_u : Real.log u ≤ 2 * Real.log 2 + u / 4 - 1 := by
    rw [show u = 4 * (u / 4) by ring, Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 4))]
  have hlogb : Real.logb 2 u ≤ u - 1 := by
    rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos (by norm_num))]
    exact hlog_u.trans (by nlinarith [Real.log_two_gt_d9])
  linarith

private lemma pow_25_eps_bounds {m : ℕ} (hm : 2 ^ 25 ≤ m) :
    let ε : ℝ := 1 / Real.sqrt (Real.logb 2 m)
    0 < ε ∧ ε ≤ 1 / 5 ∧ Real.logb 2 m = 1 / ε ^ 2 := by
  intro ε
  have h25 : (25 : ℝ) ≤ Real.logb 2 m := by simpa using le_logb_two_of_pow_le hm
  have hsqrt5 : (5 : ℝ) ≤ Real.sqrt (Real.logb 2 m) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
      Real.sqrt_le_sqrt (show (5 : ℝ) ^ 2 ≤ Real.logb 2 m by linarith)
  refine ⟨by positivity, (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith), ?_⟩
  dsimp only [ε]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith), one_div_div, div_one]

private lemma rpow_neg_epsilon_le_half_epsilon {m : ℕ} (hm : 2 ^ 25 ≤ m) :
    let ε : ℝ := 1 / Real.sqrt (Real.logb 2 m); (m : ℝ) ^ (-ε) ≤ ε / 2 := by
  intro ε; obtain ⟨hε0, hε5, hL_eq⟩ := pow_25_eps_bounds hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (m : ℝ) ^ (-ε) = (2 : ℝ) ^ (-(1 / ε)) := by
    rw [(show (m : ℝ) = (2 : ℝ) ^ (1 / ε ^ 2) by
        rw [← hL_eq]; exact (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm),
      ← Real.rpow_mul (by norm_num)]; congr 1; field_simp [hε0.ne']
  have hhalf : ε / 2 = (2 : ℝ) ^ (-1 + Real.logb 2 ε) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_neg_one,
      Real.rpow_logb (by norm_num) (by norm_num) hε0]; ring
  have hlog_inv := inv_le_one_sub_logb_of_le_one_fifth hε0 hε5
  dsimp only [ε] at *; rw [hrpow, hhalf]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- For $2^{25} \le m \le n$ and $\varepsilon = 1 / \sqrt{\log_2 m}$, we have
$0 < \varepsilon \le 1/5$ and
$\frac{n + m}{n} \cdot \frac{1}{(1 - \varepsilon)\log_2 m} + m^{-\varepsilon} \le \varepsilon$. -/
theorem epsilon_ineq_of_pow_25_le {m n : ℕ} (hm : 2 ^ 25 ≤ m) (hmn : m ≤ n) :
    let ε : ℝ := 1 / Real.sqrt (Real.logb 2 m)
    0 < ε ∧ ε ≤ 1 / 5 ∧
      ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε := by
  intro ε; obtain ⟨hε0, hε5, hL_eq⟩ := pow_25_eps_bounds hm
  have hL_pos : 0 < Real.logb 2 m := by rw [hL_eq]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hratio : (n + m : ℝ) / n ≤ 2 :=
    (div_le_iff₀ hn_pos).mpr (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
  have h1ε : 0 < 1 - ε := by linarith
  have hfirst : ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hratio
      (by positivity : 0 ≤ 1 / ((1 - ε) * Real.logb 2 m))
    have h2 : 2 * (1 / ((1 - ε) * Real.logb 2 m)) = (ε / 2) * (4 * ε / (1 - ε)) := by
      rw [show Real.logb 2 m = 1 / ε ^ 2 from hL_eq]; field_simp [h1ε.ne', hε0.ne']; ring
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ε / 2)
      ((div_le_one h1ε).mpr (by linarith) : 4 * ε / (1 - ε) ≤ 1)]
  exact ⟨hε0, hε5, by linarith [rpow_neg_epsilon_le_half_epsilon hm]⟩

private lemma two_pow_neg_le_one_sub_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 : ℝ) ^ (-r) ≤ 1 - r / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : 0 ≤ 1 - r) hr0 (by linarith)
  have hconv' : Real.exp (-r * Real.log 2) ≤ (1 - r) * 1 + r * (1 / 2) := by
    simpa [smul_eq_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      using hconv
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]; linarith

end AnalyticBounds

/-! ### 2. Layer-by-Layer Blue Embedding and Volume Criterion -/

section BlobEmbeddingCriterion

private lemma sum_range_two_pow_add_one (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma sum_fin_succ_two_pow_mul (n k t : ℕ) :
    ∑ i : Fin (k + 1), Fin.cases (n := k) (motive := fun _ ↦ ℕ) n
      (fun j ↦ 2 ^ j.1 * t) i = n + (2 ^ k - 1) * t := by
  rw [Fin.sum_univ_succ, Fin.cases_zero]
  simp only [Fin.cases_succ, Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j * t) k, ← Finset.sum_mul]
  have := sum_range_two_pow_add_one k; rw [show ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 by omega]

private lemma sum_filter_le_two_pow_mul {N n t_η k t_μ : ℕ} (hk : k ≤ t_μ)
    (Y : Fin (t_μ + 1) → Finset (Fin N))
    (hYcard : ∀ i : Fin (t_μ + 1), (Y i).card = Fin.cases n (fun j : Fin t_μ ↦ 2 ^ j.1 * t_η) i)
    (hYdisj : Pairwise fun i j ↦ Disjoint (Y i) (Y j)) :
    ((Finset.univ.filter fun i : Fin (t_μ + 1) ↦ i.1 ≤ k).biUnion Y).card =
      n + (2 ^ k - 1) * t_η := by
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hYdisj hij), Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.val_succ, Nat.succ_le_iff, hYcard 0,
    Fin.cases_zero]
  have hfilt : (Finset.range t_μ).filter (· < k) = Finset.range k := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hYcard j.succ, Fin.cases_succ],
    Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then 2 ^ j * t_η else 0) t_μ,
    ← Finset.sum_filter, hfilt, ← Finset.sum_mul]
  have := sum_range_two_pow_add_one k; rw [show ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 by omega]

private lemma sdiff_biUnion_new_subset {N : ℕ} {X : Finset (Fin N)} {k : ℕ}
    {φ : Finset (Fin N) → Finset (Fin N)} (W : Finset (Fin N)) (hW : W ∈ truncatedCube X k) :
    φ W \ X ⊆ W.powerset.biUnion
      (fun Z ↦ (φ Z \ X) \ (Z.powerset.filter (· ⊂ Z)).biUnion (fun Z' ↦ φ Z' \ X)) := by
  classical
  have hstrong : ∀ (m : ℕ) (Z : Finset (Fin N)), Z.card = m → Z ∈ truncatedCube X k →
      φ Z \ X ⊆ Z.powerset.biUnion
        (fun U ↦ (φ U \ X) \ (U.powerset.filter (· ⊂ U)).biUnion (fun U' ↦ φ U' \ X)) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro Z hZcard hZ x hx
      by_cases hprev : x ∈ (Z.powerset.filter (· ⊂ Z)).biUnion (fun U ↦ φ U \ X)
      · obtain ⟨U, hUmem, hxU⟩ := Finset.mem_biUnion.mp hprev
        obtain ⟨hUpow, hUssub⟩ := Finset.mem_filter.mp hUmem
        have hUcard := Finset.card_lt_card hUssub
        obtain ⟨V, hVmem, hxV⟩ := Finset.mem_biUnion.mp (ih U.card (hZcard ▸ hUcard) U rfl
          (mem_truncatedCube_iff.mpr ⟨(Finset.mem_powerset.mp hUpow).trans
            (mem_truncatedCube_iff.mp hZ).1,
            le_of_lt (hUcard.trans_le (mem_truncatedCube_iff.mp hZ).2)⟩) hxU)
        exact Finset.mem_biUnion.mpr
          ⟨V, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hVmem).trans hUssub.subset), hxV⟩
      · exact Finset.mem_biUnion.mpr
          ⟨Z, Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.mem_sdiff.mpr ⟨hx, hprev⟩⟩
  exact hstrong W.card W rfl hW

/-- Volume criterion for the layer-by-layer blue embedding and red truncated-blob dichotomy:
given `1 ≤ t_μ ≤ m`, `1 ≤ t_η ≤ n`, and `N` satisfying both volume bounds,
`IsPosetRamsey2 N (Finset (Fin m)) (Finset (Fin n))` holds. -/
theorem isPosetRamsey2_of_blob_params {m n t_μ t_η N : ℕ}
    (htμ1 : 1 ≤ t_μ) (htμm : t_μ ≤ m) (htη1 : 1 ≤ t_η) (htηn : t_η ≤ n)
    (hRed : (n - t_η) * m + t_μ + n + (2 ^ t_μ - 1) * t_η ≤ N)
    (hBlue : (m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η ≤ N) :
    IsPosetRamsey2 N (Finset (Fin m)) (Finset (Fin n)) := by
  classical
  rw [isPosetRamsey2_iff]; intro χ
  let B : ℕ := t_μ + n + (2 ^ t_μ - 1) * t_η
  by_cases h_red_blob : ∃ S T : Finset (Fin N),
      Disjoint S T ∧ T.card = n ∧ (S ∪ T).card ≤ B ∧ ∀ Z ∈ truncatedBlob S T t_η, χ Z = true
  · obtain ⟨S, T, hST, hTcard, _, hred⟩ := h_red_blob
    exact hasMonoPosetCopy_of_red_truncatedBlob htη1 htηn hTcard hST hred (by omega)
  · push Not at h_red_blob
    have hstar : ∀ S T : Finset (Fin N), Disjoint S T → T.card = n → (S ∪ T).card ≤ B →
        ∃ W ∈ truncatedBlob S T t_η, χ W = false := fun S T hST hTc hv ↦
      let ⟨W, hWm, hWn⟩ := h_red_blob S T hST hTc hv; ⟨W, hWm, Bool.eq_false_iff.mpr hWn⟩
    obtain ⟨X, hXuniv, hXcard⟩ := Finset.exists_subset_card_eq (show m ≤
      (Finset.univ : Finset (Fin N)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
    let sz : Fin (t_μ + 1) → ℕ := Fin.cases n (fun j : Fin t_μ ↦ 2 ^ j.1 * t_η)
    have hYroom : ∑ i : Fin (t_μ + 1), sz i ≤ (Finset.univ \ X).card := by
      rw [sum_fin_succ_two_pow_mul, Finset.card_sdiff_of_subset hXuniv, Finset.card_univ,
        Fintype.card_fin, hXcard]; omega
    obtain ⟨Y, hYsub, hYcard, hYdisj⟩ := exists_pairwiseDisjoint_subsets_card_eq hYroom
    have hYX : ∀ i, Disjoint (Y i) X :=
      fun i ↦ Disjoint.mono_left (hYsub i) disjoint_sdiff_self_left
    have hlayer : ∀ k : ℕ, k ≤ t_μ → ∃ φ : Finset (Fin N) → Finset (Fin N),
        (∀ Z ∈ truncatedCube X k, χ (φ Z) = false) ∧ (∀ Z ∈ truncatedCube X k, φ Z ∩ X = Z) ∧
        (∀ Z ∈ truncatedCube X k,
          φ Z \ X ⊆ (Finset.univ.filter fun i : Fin (t_μ + 1) ↦ i.1 ≤ Z.card).biUnion Y) ∧
        (∀ Z₁ ∈ truncatedCube X k, ∀ Z₂ ∈ truncatedCube X k, Z₁ ⊆ Z₂ → φ Z₁ ⊆ φ Z₂) ∧
        (∀ Z ∈ truncatedCube X k,
          ((φ Z \ X) \ (Z.powerset.filter (· ⊂ Z)).biUnion (fun Z' ↦ φ Z' \ X)).card ≤ t_η) := by
      intro k hk; induction k with
      | zero =>
        have hY0 : (Y 0).card = n := by simpa [sz] using hYcard 0
        obtain ⟨W₀, hW₀mem, hW₀blue⟩ := hstar ∅ (Y 0) (Finset.disjoint_empty_left _) hY0
          (by rw [Finset.empty_union, hY0]; omega)
        have hW₀sub : W₀ ⊆ Y 0 := by simpa using (mem_truncatedBlob_iff.mp hW₀mem).2.1
        refine ⟨fun _ ↦ W₀, fun _ _ ↦ hW₀blue, fun Z hZ ↦ ?_, fun _ _ ↦
          (Finset.sdiff_subset.trans hW₀sub).trans (Finset.subset_biUnion_of_mem Y
            (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩)),
          fun _ _ _ _ _ ↦ Finset.Subset.refl _, fun _ _ ↦ (Finset.card_le_card
            (Finset.sdiff_subset.trans Finset.sdiff_subset)).trans
              (by simpa using (mem_truncatedBlob_iff.mp hW₀mem).2.2)⟩
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_truncatedCube_iff.mp hZ).2),
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hW₀sub (hYX 0))]
      | succ k ih =>
        obtain ⟨φ₀, hblue₀, hinter₀, hsub₀, hmono₀, hnew₀⟩ := ih (Nat.le_of_succ_le hk)
        let U_k := (Finset.univ.filter fun i : Fin (t_μ + 1) ↦ i.1 ≤ k + 1).biUnion Y
        have hU_k_card : U_k.card = n + (2 ^ (k + 1) - 1) * t_η :=
          sum_filter_le_two_pow_mul hk Y hYcard hYdisj
        have hU_k_X : Disjoint U_k X := (Finset.disjoint_biUnion_left _ _ _).mpr fun i _ ↦ hYX i
        let S_of : Finset (Fin N) → Finset (Fin N) := fun Z ↦
          (Z.powerset.filter (· ⊂ Z)).biUnion (fun Z' ↦ φ₀ Z' \ X)
        have hmem_ssub : ∀ {Z W : Finset (Fin N)}, Z ∈ truncatedCube X (k + 1) →
            W ∈ Z.powerset.filter (· ⊂ Z) → W ∈ truncatedCube X k := fun {Z W} hZ hW ↦ by
          obtain ⟨hWpow, hWssub⟩ := Finset.mem_filter.mp hW
          have hWlt := Finset.card_lt_card hWssub; have hZk := (mem_truncatedCube_iff.mp hZ).2
          exact mem_truncatedCube_iff.mpr
            ⟨(Finset.mem_powerset.mp hWpow).trans (mem_truncatedCube_iff.mp hZ).1, by omega⟩
        have hS_sub_U_of : ∀ Z ∈ truncatedCube X (k + 1), S_of Z ⊆ U_k := fun Z hZ ↦
          Finset.biUnion_subset.mpr fun Z' hZ' ↦ (hsub₀ Z' (hmem_ssub hZ hZ')).trans
            (Finset.biUnion_subset_biUnion_of_subset_left Y fun i hi ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans (by
                have := Finset.card_lt_card (Finset.mem_filter.mp hZ').2
                have := (mem_truncatedCube_iff.mp hZ).2; omega)⟩)
        have hstep : ∀ Z : Finset (Fin N), Z ∈ truncatedCube X (k + 1) → Z.card = k + 1 →
            ∃ T_Z : Finset (Fin N), T_Z ⊆ U_k \ S_of Z ∧ T_Z.card = n ∧
              ∃ W : Finset (Fin N), W ∈ truncatedBlob (Z ∪ S_of Z) T_Z t_η ∧ χ W = false := by
          intro Z hZ hZcard; have hS_sub_U := hS_sub_U_of Z hZ
          have hn_le : n ≤ (U_k \ S_of Z).card := by
            let new₀ : Finset (Fin N) → Finset (Fin N) := fun W ↦
              (φ₀ W \ X) \ (W.powerset.filter (· ⊂ W)).biUnion (fun W' ↦ φ₀ W' \ X)
            have hS_sub_new : S_of Z ⊆ (Z.powerset.filter (· ⊂ Z)).biUnion new₀ :=
              Finset.biUnion_subset.mpr fun Z' hZ' ↦ (sdiff_biUnion_new_subset (k := k) Z'
                (hmem_ssub hZ hZ')).trans (Finset.biUnion_subset_biUnion_of_subset_left new₀
                fun W hW ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                  ((Finset.mem_powerset.mp hW).trans (Finset.mem_filter.mp hZ').2.subset),
                  lt_of_le_of_lt (Finset.mem_powerset.mp hW) (Finset.mem_filter.mp hZ').2⟩)
            have hfilt_card : (Z.powerset.filter (· ⊂ Z)).card = 2 ^ (k + 1) - 1 := by
              rw [show Z.powerset.filter (· ⊂ Z) = Z.powerset.erase Z by
                  ext W; simp [Finset.ssubset_iff_subset_ne]; tauto, Finset.card_erase_of_mem
                (Finset.mem_powerset.mpr Finset.Subset.rfl), Finset.card_powerset, hZcard]
            have hS_card : (S_of Z).card ≤ (2 ^ (k + 1) - 1) * t_η :=
              (Finset.card_le_card hS_sub_new).trans (Finset.card_biUnion_le.trans
                ((Finset.sum_le_sum fun W hW ↦ hnew₀ W (hmem_ssub hZ hW)).trans_eq
                  (by rw [Finset.sum_const, smul_eq_mul, hfilt_card])))
            rw [Finset.card_sdiff_of_subset hS_sub_U, hU_k_card]; omega
          obtain ⟨T_Z, hTZ_sub, hTZ_card⟩ := Finset.exists_subset_card_eq hn_le
          have hST_disj : Disjoint (Z ∪ S_of Z) T_Z := Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono (mem_truncatedCube_iff.mp hZ).1 (hTZ_sub.trans Finset.sdiff_subset)
               hU_k_X.symm, Disjoint.mono_right hTZ_sub disjoint_sdiff_self_right⟩
          have hvol_Z : ((Z ∪ S_of Z) ∪ T_Z).card ≤ B := by
            have := Nat.mul_le_mul_right t_η
              (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hk) 1)
            have hZU := (Finset.card_le_card (Finset.union_subset
              (Finset.union_subset_union_right hS_sub_U)
              ((hTZ_sub.trans Finset.sdiff_subset).trans Finset.subset_union_right))).trans
              (Finset.card_union_le Z U_k)
            rw [hZcard, hU_k_card] at hZU; omega
          exact ⟨T_Z, hTZ_sub, hTZ_card, hstar (Z ∪ S_of Z) T_Z hST_disj hTZ_card hvol_Z⟩
        let φ₁ : Finset (Fin N) → Finset (Fin N) := fun Z ↦
          if h : Z ∈ truncatedCube X (k + 1) ∧ Z.card = k + 1 then
            (hstep Z h.1 h.2).choose_spec.2.2.choose
          else φ₀ Z
        have hspec : ∀ (Z : Finset (Fin N)) (hZ : Z ∈ truncatedCube X (k + 1))
            (hc : Z.card = k + 1), let T_Z := (hstep Z hZ hc).choose
            T_Z ⊆ U_k \ S_of Z ∧
              φ₁ Z ∈ truncatedBlob (Z ∪ S_of Z) T_Z t_η ∧ χ (φ₁ Z) = false := fun Z hZ hc ↦ by
          rw [show φ₁ Z = (hstep Z hZ hc).choose_spec.2.2.choose by
            dsimp only [φ₁]; split_ifs with hc' <;> [rfl; exact (hc' ⟨hZ, hc⟩).elim]]
          obtain ⟨h1, _, h3⟩ := (hstep Z hZ hc).choose_spec; exact ⟨h1, h3.choose_spec⟩
        have hprev : ∀ Z ∈ truncatedCube X (k + 1), Z.card ≠ k + 1 →
            Z ∈ truncatedCube X k ∧ φ₁ Z = φ₀ Z := fun Z hZ hc ↦ ⟨mem_truncatedCube_iff.mpr
          ⟨(mem_truncatedCube_iff.mp hZ).1, by have := (mem_truncatedCube_iff.mp hZ).2; omega⟩,
          by simp [φ₁, hc]⟩
        refine ⟨φ₁, fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, fun Z₁ hZ₁ Z₂ hZ₂ h₁₂ ↦ ?_,
            fun Z hZ ↦ ?_⟩
        · by_cases hc : Z.card = k + 1
          · exact (hspec Z hZ hc).2.2
          · obtain ⟨hZ₀, hφ₁⟩ := hprev Z hZ hc; exact hφ₁ ▸ hblue₀ Z hZ₀
        · by_cases hc : Z.card = k + 1
          · obtain ⟨hTZ, hWmem, _⟩ := hspec Z hZ hc
            obtain ⟨hSZ, hWsub, -⟩ := mem_truncatedBlob_iff.mp hWmem
            refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.subset_inter
              (Finset.subset_union_left.trans hSZ) (mem_truncatedCube_iff.mp hZ).1)
            obtain ⟨hxW, hxX⟩ := Finset.mem_inter.mp hx
            have hmem := hWsub hxW; simp only [Finset.mem_union] at hmem
            rcases hmem with (hxZ | hxS) | hxT
            · exact hxZ
            · exact (Finset.disjoint_left.mp (hU_k_X.mono_left (hS_sub_U_of Z hZ)) hxS hxX).elim
            · exact (Finset.disjoint_left.mp
                (hU_k_X.mono_left (hTZ.trans Finset.sdiff_subset)) hxT hxX).elim
          · obtain ⟨hZ₀, hφ₁⟩ := hprev Z hZ hc; exact hφ₁ ▸ hinter₀ Z hZ₀
        · by_cases hc : Z.card = k + 1
          · obtain ⟨hTZ, hWmem, _⟩ := hspec Z hZ hc; intro x hx
            obtain ⟨hxW, hxX⟩ := Finset.mem_sdiff.mp hx
            have hmem := (mem_truncatedBlob_iff.mp hWmem).2.1 hxW
            simp only [Finset.mem_union] at hmem
            have hxU : x ∈ U_k := by
              rcases hmem with (hxZ | hxS) | hxT
              · exact (hxX ((mem_truncatedCube_iff.mp hZ).1 hxZ)).elim
              · exact hS_sub_U_of Z hZ hxS
              · exact (hTZ.trans Finset.sdiff_subset) hxT
            simpa [U_k, hc] using hxU
          · obtain ⟨hZ₀, hφ₁⟩ := hprev Z hZ hc; exact hφ₁ ▸ hsub₀ Z hZ₀
        · rcases eq_or_ne Z₁ Z₂ with rfl | hne
          · exact Finset.Subset.refl _
          · have hssub : Z₁ ⊂ Z₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h₁₂, hne⟩
            have hlt := Finset.card_lt_card hssub; have hZ₂k := (mem_truncatedCube_iff.mp hZ₂).2
            obtain ⟨hZ₁_mem, hφ₁Z₁⟩ := hprev Z₁ hZ₁ (by omega); rw [hφ₁Z₁]
            by_cases hc₂ : Z₂.card = k + 1
            · obtain ⟨_, hWmem, _⟩ := hspec Z₂ hZ₂ hc₂
              refine Finset.Subset.trans (fun x hx ↦ ?_) (mem_truncatedBlob_iff.mp hWmem).1
              by_cases hxX : x ∈ X
              · exact Finset.mem_union_left _
                  (h₁₂ (hinter₀ Z₁ hZ₁_mem ▸ Finset.mem_inter.mpr ⟨hx, hxX⟩))
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Z₁,
                  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h₁₂, hssub⟩,
                  Finset.mem_sdiff.mpr ⟨hx, hxX⟩⟩)
            · obtain ⟨hZ₂_mem, hφ₁Z₂⟩ := hprev Z₂ hZ₂ hc₂
              exact hφ₁Z₂ ▸ hmono₀ Z₁ hZ₁_mem Z₂ hZ₂_mem h₁₂
        · have hbi_eq : (Z.powerset.filter (· ⊂ Z)).biUnion (fun Z' ↦ φ₁ Z' \ X) = S_of Z :=
            Finset.biUnion_congr rfl fun Z' hZ' ↦ by
              have hZ'lt := Finset.card_lt_card (Finset.mem_filter.mp hZ').2
              have hZk := (mem_truncatedCube_iff.mp hZ).2
              rw [show φ₁ Z' = φ₀ Z' by simp [φ₁, show Z'.card ≠ k + 1 by omega]]
          rw [hbi_eq]; by_cases hc : Z.card = k + 1
          · obtain ⟨_, hWmem, _⟩ := hspec Z hZ hc
            refine (Finset.card_le_card fun x hx ↦ ?_).trans (mem_truncatedBlob_iff.mp hWmem).2.2
            obtain ⟨hxs, hxS⟩ := Finset.mem_sdiff.mp hx
            obtain ⟨hxW, hxX⟩ := Finset.mem_sdiff.mp hxs
            exact Finset.mem_sdiff.mpr ⟨hxW, fun hxZS ↦ (Finset.mem_union.mp hxZS).elim
              (fun h ↦ hxX ((mem_truncatedCube_iff.mp hZ).1 h)) hxS⟩
          · obtain ⟨hZ₀, hφ₁⟩ := hprev Z hZ hc; exact hφ₁ ▸ hnew₀ Z hZ₀
    obtain ⟨φ_fun, hblue, hinter, hsub, hmono, _⟩ := hlayer t_μ le_rfl
    let φ : {Z // Z ∈ truncatedCube X t_μ} ↪o Finset (Fin N) :=
      orderEmbeddingOfInterEq (fun Z ↦ φ_fun Z.1) (fun Z ↦ hinter Z.1 Z.2)
        (fun Z₁ Z₂ h₁₂ ↦ hmono Z₁.1 Z₁.2 Z₂.1 Z₂.2 h₁₂)
    have hvol_le : setFamilyVolume (Finset.univ.image φ) ≤ m + n + (2 ^ t_μ - 1) * t_η := by
      have hbi_card : (Finset.univ.biUnion Y).card = n + (2 ^ t_μ - 1) * t_η := by
        rw [Finset.card_biUnion (fun i _ j _ hij ↦ hYdisj hij),
          Finset.sum_congr rfl fun i _ ↦ hYcard i, sum_fin_succ_two_pow_mul]
      refine (setFamilyVolume_le_of_subset_sup fun W hW ↦ ?_).trans
        ((Finset.card_union_le X (Finset.univ.biUnion Y)).trans (by rw [hXcard, hbi_card]; omega))
      obtain ⟨Z, -, rfl⟩ := Finset.mem_image.mp hW
      intro x hx; rw [orderEmbeddingOfInterEq_apply] at hx
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_left _ hxX
      · obtain ⟨i, _, hxi⟩ :=
          Finset.mem_biUnion.mp (hsub Z.1 Z.2 (Finset.mem_sdiff.mpr ⟨hx, hxX⟩))
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩)
    exact hasMonoPosetCopy_of_blue_goodEmbedding (φ := φ) htμ1 htμm hXcard
      (isGoodEmbedding_iff.mpr fun Z ↦ by simp [φ, hinter Z.1 Z.2]) (fun Z ↦ by
        rw [show φ Z = φ_fun Z.1 from orderEmbeddingOfInterEq_apply _ _ _ Z]; exact hblue Z.1 Z.2)
      (by omega)

/-- Upper bound on `posetRamsey2 (Finset (Fin m)) (Finset (Fin n))` from integer blob
parameters `t_μ, t_η`. -/
theorem posetRamsey2_cube_le_of_blob_params {m n t_μ t_η N : ℕ}
    (htμ1 : 1 ≤ t_μ) (htμm : t_μ ≤ m) (htη1 : 1 ≤ t_η) (htηn : t_η ≤ n)
    (hRed : (n - t_η) * m + t_μ + n + (2 ^ t_μ - 1) * t_η ≤ N)
    (hBlue : (m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η ≤ N) :
    posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) ≤ N :=
  posetRamsey2_le_iff.mpr (isPosetRamsey2_of_blob_params htμ1 htμm htη1 htηn hRed hBlue)

end BlobEmbeddingCriterion

/-! ### 3. Theorem 1 (`thm:QmQn`) -/

section MainTheorem

private lemma nat_red_le_blue_of_mul_le {m n t_μ t_η : ℕ}
    (htμm : t_μ ≤ m) (htηn : t_η ≤ n) (hmul : n * t_μ ≤ m * t_η) :
    (n - t_η) * m + t_μ ≤ (m - t_μ) * n + m := by
  rw [Nat.sub_mul, Nat.sub_mul, mul_comm n m]
  have := mul_comm t_η m ▸ Nat.mul_le_mul_left m htηn
  have := Nat.mul_le_mul_right n htμm; have : t_μ * n ≤ t_η * m := by linarith
  omega

private lemma nat_mul_le_mul_ceil {m n t_μ : ℕ} (hm : 1 ≤ m) :
    n * t_μ ≤ m * Nat.ceil (((n : ℝ) / m) * t_μ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (((n : ℝ) / m) * t_μ)) hm_pos.le
  rw [show (m : ℝ) * (((n : ℝ) / m) * t_μ) = ((n * t_μ : ℕ) : ℝ) by
    rw [Nat.cast_mul]; field_simp [hm_pos.ne']] at hmul
  exact_mod_cast hmul

private lemma ceil_div_le_of_le {m n t_μ : ℕ} (hm : 1 ≤ m) (htμm : t_μ ≤ m) :
    Nat.ceil (((n : ℝ) / m) * t_μ) ≤ n :=
  Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htμm) (by positivity)).trans_eq
    (div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'))

private theorem posetRamsey2_cube_le_of_blob_real_bound {m n t_μ t_η : ℕ} {R : ℝ}
    (htμ1 : 1 ≤ t_μ) (htμm : t_μ ≤ m) (htη1 : 1 ≤ t_η) (htηn : t_η ≤ n)
    (hmul : n * t_μ ≤ m * t_η)
    (hvol : (((m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η : ℕ) : ℝ) ≤ R) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤ R := by
  have hRed : (n - t_η) * m + t_μ + n + (2 ^ t_μ - 1) * t_η ≤ ⌊R⌋₊ := by
    have := nat_red_le_blue_of_mul_le htμm htηn hmul; have := Nat.le_floor hvol; omega
  exact (Nat.cast_le.mpr (posetRamsey2_cube_le_of_blob_params htμ1 htμm htη1 htηn
    hRed (Nat.le_floor hvol))).trans (Nat.floor_le (le_trans (Nat.cast_nonneg _) hvol))

private lemma two_pow_sub_one_le_rpow {m t_μ : ℕ} {ε r : ℝ} (hm : 1 ≤ m)
    (htμ : (t_μ : ℝ) = (1 - ε) * Real.logb 2 m - r) :
    ((2 ^ t_μ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-r) * ((m : ℝ) * (m : ℝ) ^ (-ε)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc ((2 ^ t_μ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t_μ : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ t_μ), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one, ← Real.rpow_natCast]; linarith
    _ = (2 : ℝ) ^ (-r) * (m : ℝ) ^ (1 - ε) := by
        rw [show (t_μ : ℝ) = -r + (1 - ε) * Real.logb 2 m by linarith,
          Real.rpow_add (by norm_num), mul_comm (1 - ε), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hm_pos]
    _ = (2 : ℝ) ^ (-r) * ((m : ℝ) * (m : ℝ) ^ (-ε)) := by
        rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_one]

private lemma cast_blob_volume {m n t_μ t_η : ℕ} (htμm : t_μ ≤ m) :
    (((m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η : ℕ) : ℝ) =
      ((m : ℝ) - t_μ) * n + m + n + ((2 ^ t_μ - 1 : ℕ) : ℝ) * t_η := by
  push_cast [Nat.cast_sub htμm]; ring

private lemma nat_le_of_le_mul_logb {m t_μ : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε0 : 0 ≤ ε)
    (ht : (t_μ : ℝ) ≤ (1 - ε) * Real.logb 2 m) : t_μ ≤ m := by
  have hL0 := Real.logb_nonneg (b := 2) (by norm_num) (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  exact_mod_cast ((ht.trans (mul_le_of_le_one_left hL0 (by linarith))).trans_lt
    (logb_two_lt_self hm)).le

private lemma floor_blob_params_bounds {m n : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hε0 : 0 ≤ ε) (h_gt1 : 1 < (1 - ε) * Real.logb 2 m) :
    let L : ℝ := Real.logb 2 m; let t_μ : ℕ := ⌊(1 - ε) * L⌋₊
    let t_η : ℕ := Nat.ceil (((n : ℝ) / m) * t_μ); let r : ℝ := (1 - ε) * L - t_μ
    1 ≤ t_μ ∧ t_μ ≤ m ∧ 1 ≤ t_η ∧ t_η ≤ n ∧ n * t_μ ≤ m * t_η ∧ 0 ≤ r ∧ r ≤ 1 ∧
      (t_η : ℝ) ≤ ((n : ℝ) / m) * ((1 - ε) * L) + 1 ∧
      ((2 ^ t_μ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-r) * ((m : ℝ) * (m : ℝ) ^ (-ε)) := by
  intro L t_μ t_η r
  have htμ1 : 1 ≤ t_μ := Nat.floor_pos.mpr h_gt1.le
  have htμ_le : (t_μ : ℝ) ≤ (1 - ε) * L := Nat.floor_le (by linarith)
  have htμm : t_μ ≤ m := nat_le_of_le_mul_logb hm hε0 htμ_le
  have htη_lt : (t_η : ℝ) ≤ ((n : ℝ) / m) * ((1 - ε) * L) + 1 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ((n : ℝ) / m) * t_μ),
      mul_le_mul_of_nonneg_left htμ_le (by positivity : 0 ≤ (n : ℝ) / m)]
  exact ⟨htμ1, htμm, Nat.one_le_ceil_iff.mpr (mul_pos
    (div_pos (Nat.cast_pos.mpr (le_trans hm hmn)) (Nat.cast_pos.mpr hm))
    (Nat.cast_pos.mpr htμ1)), ceil_div_le_of_le hm htμm, nat_mul_le_mul_ceil hm,
    sub_nonneg.mpr htμ_le, by linarith [Nat.lt_floor_add_one ((1 - ε) * L)], htη_lt,
    two_pow_sub_one_le_rpow (m := m) (t_μ := t_μ) (ε := ε) (r := r) hm (by dsimp only [r]; ring)⟩

private lemma cond_implies_one_lt {m n : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcond : ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε) :
    1 ≤ Real.logb 2 m ∧ 1 < (1 - ε) * Real.logb 2 m := by
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 m := by
    simpa using le_logb_two_of_pow_le (by omega : 2 ^ 1 ≤ m)
  have h_rpow_pos : 0 < (m : ℝ) ^ (-ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-ε)
  have hle1 := le_mul_of_one_le_left (by positivity : 0 ≤ 1 / ((1 - ε) * Real.logb 2 m))
    ((le_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mpr
      (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]) : 1 ≤ (n + m : ℝ) / n)
  have hinv : ε⁻¹ < (1 - ε) * Real.logb 2 m := by
    rw [inv_eq_one_div, div_lt_iff₀ hε0]
    linarith [(div_lt_iff₀ (mul_pos (sub_pos.mpr hε1) (by linarith))).mp
      (by linarith : 1 / ((1 - ε) * Real.logb 2 m) < ε)]
  exact ⟨hL_ge1, ((one_lt_inv₀ hε0).mpr hε1).trans hinv⟩

private lemma mul_cond_le {m n : ℕ} {ε : ℝ} (hn : 0 < n) (hε1 : ε < 1)
    (hL_pos : 0 < Real.logb 2 m)
    (hcond : ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε) :
    (m : ℝ) + n + (m : ℝ) ^ (-ε) * n * ((1 - ε) * Real.logb 2 m) ≤
      ε * n * ((1 - ε) * Real.logb 2 m) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hmn_id : (m : ℝ) + n = ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) *
      ((n : ℝ) * ((1 - ε) * Real.logb 2 m)) := by
    field_simp [hn_pos.ne', h1ε.ne', hL_pos.ne']; ring
  linarith [mul_le_mul_of_nonneg_right hcond (mul_pos hn_pos (mul_pos h1ε hL_pos)).le]

/-- Exact-integer parameter case: whenever `2 ≤ m ≤ n`, `0 < ε < 1` satisfies the
$\varepsilon$-condition, and `(1 - ε) * Real.logb 2 m` and `(n / m) * (1 - ε) * Real.logb 2 m` are
integers `t_μ, t_η : ℕ`, we have `R(Q_m, Q_n) ≤ n * (m - (1 - ε) ^ 2 * Real.logb 2 m)`. -/
theorem posetRamsey2_cube_le_of_exact_params {m n t_μ t_η : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (htμ : (t_μ : ℝ) = (1 - ε) * Real.logb 2 m)
    (htη : (t_η : ℝ) = ((n : ℝ) / m) * ((1 - ε) * Real.logb 2 m))
    (hcond : ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 - ε) ^ 2 * Real.logb 2 m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨hL_ge1, h_gt1⟩ := cond_implies_one_lt hm hmn hε0 hε1 hcond
  have htμ1 : 1 ≤ t_μ := by exact_mod_cast (htμ ▸ h_gt1).le
  have htμm : t_μ ≤ m := nat_le_of_le_mul_logb (by omega) hε0.le htμ.le
  have htη_eq : (t_η : ℝ) = ((n : ℝ) / m) * t_μ := by rw [htμ, htη]
  have htη1 : 1 ≤ t_η := Nat.succ_le_of_lt (by exact_mod_cast (htη_eq ▸ mul_pos
    (div_pos (Nat.cast_pos.mpr (by omega)) hm_pos) (Nat.cast_pos.mpr htμ1) : (0 : ℝ) < t_η))
  have htηn : t_η ≤ n := by
    exact_mod_cast (htη_eq ▸ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htμm)
      (by positivity)).trans_eq (div_mul_cancel₀ _ hm_pos.ne') : (t_η : ℝ) ≤ n)
  refine posetRamsey2_cube_le_of_blob_real_bound htμ1 htμm htη1 htηn (by exact_mod_cast
    (show ((n * t_μ : ℕ) : ℝ) ≤ ((m * t_η : ℕ) : ℝ) by
      push_cast; rw [htη_eq]; field_simp [hm_pos.ne']; rfl)) ?_
  have hpow_le : ((2 ^ t_μ - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (-ε) := by
    simpa using two_pow_sub_one_le_rpow (m := m) (t_μ := t_μ) (ε := ε) (r := 0) (by omega)
      (by linarith)
  have hmul_eq : (m : ℝ) * (m : ℝ) ^ (-ε) * t_η =
      (m : ℝ) ^ (-ε) * n * ((1 - ε) * Real.logb 2 m) := by
    rw [htη_eq, ← htμ]; field_simp [hm_pos.ne']
  have hrhs_eq : (n : ℝ) * ((m : ℝ) - (1 - ε) ^ 2 * Real.logb 2 m) =
      ((m : ℝ) - t_μ) * n + ε * n * ((1 - ε) * Real.logb 2 m) := by rw [htμ]; ring
  rw [cast_blob_volume htμm, hrhs_eq]
  linarith [mul_cond_le (by omega) hε1 (by linarith) hcond,
    mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg (α := ℝ) t_η)]

/-- General real-`ε` rounding bound: for all `2 ≤ m ≤ n` and `0 < ε < 1` satisfying the
$\varepsilon$-condition, `R(Q_m, Q_n) ≤ n * (m - (1 - ε) ^ 2 * Real.logb 2 m) + 2 * n`. -/
theorem posetRamsey2_cube_le_add_two_mul {m n : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcond : ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 - ε) ^ 2 * Real.logb 2 m) + 2 * n := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.logb 2 m
  obtain ⟨hL_ge1, htμr_gt1⟩ := cond_implies_one_lt hm hmn hε0 hε1 hcond
  obtain ⟨htμ1, htμm, htη1, htηn, hmul, hr0, hr1, htη_lt, hpow_r⟩ :=
    floor_blob_params_bounds (by omega) hmn hε0.le htμr_gt1
  let t_μ : ℕ := ⌊(1 - ε) * L⌋₊; let t_η : ℕ := Nat.ceil (((n : ℝ) / m) * t_μ)
  let r : ℝ := (1 - ε) * L - t_μ
  have hpow_le : ((2 ^ t_μ - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (-ε) :=
    hpow_r.trans (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
  have hprod_eq : ((m : ℝ) * (m : ℝ) ^ (-ε)) * (((n : ℝ) / m) * ((1 - ε) * L) + 1) =
      (m : ℝ) ^ (-ε) * n * ((1 - ε) * L) + m * (m : ℝ) ^ (-ε) := by field_simp [hm_pos.ne']
  have hr_sub : ((m : ℝ) - t_μ) * n = (n : ℝ) * m - n * ((1 - ε) * L) + n * r := by
    dsimp only [r]; ring
  refine posetRamsey2_cube_le_of_blob_real_bound htμ1 htμm htη1 htηn hmul ?_
  rw [cast_blob_volume htμm, hr_sub, show (n : ℝ) * ((m : ℝ) - (1 - ε) ^ 2 * L) + 2 * n =
    (n : ℝ) * m - n * ((1 - ε) * L) + n + ε * n * ((1 - ε) * L) + n by ring]
  linarith [mul_cond_le (by omega) hε1 (by linarith) hcond,
    mul_le_mul hpow_le htη_lt (Nat.cast_nonneg _) (by positivity),
    mul_le_of_le_one_right hn_pos.le hr1,
    (mul_le_of_le_one_right hm_pos.le (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)
      (by linarith : -ε ≤ 0))).trans (Nat.cast_le.mpr hmn)]

/-- For all $2^{25} \le m \le n$,
$$R(Q_m, Q_n) \le n \left(m - \left(1 - \frac{2}{\sqrt{\log_2 m}}\right)\log_2 m\right).$$ -/
theorem posetRamsey2_cube_le_of_pow_25_le {m n : ℕ} (hm : 2 ^ 25 ≤ m) (hmn : m ≤ n) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 - 2 / Real.sqrt (Real.logb 2 m)) * Real.logb 2 m) := by
  let L : ℝ := Real.logb 2 m; let ε : ℝ := 1 / Real.sqrt L
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h25 : (25 : ℝ) ≤ L := by simpa using le_logb_two_of_pow_le hm
  obtain ⟨hε0, hε5, hL_eq⟩ := pow_25_eps_bounds hm
  have hmeps : (m : ℝ) ^ (-ε) ≤ ε / 2 := rpow_neg_epsilon_le_half_epsilon hm
  have hεL_eq : ε * L = 1 / ε := by rw [show L = 1 / ε ^ 2 from hL_eq]; field_simp [hε0.ne']
  have hεL5 : 5 ≤ ε * L := hεL_eq ▸ (le_div_iff₀ hε0).mpr (by linarith)
  have hεεL : ε * (ε * L) = 1 := by rw [hεL_eq, mul_one_div_cancel hε0.ne']
  obtain ⟨htμ1, htμm, htη1, htηn, hmul, hr0, hr1, htη_lt, hpow_le⟩ :=
    floor_blob_params_bounds (by omega) hmn hε0.le (by nlinarith : 1 < (1 - ε) * L)
  let t_μ : ℕ := ⌊(1 - ε) * L⌋₊; let t_η : ℕ := Nat.ceil (((n : ℝ) / m) * t_μ)
  let r : ℝ := (1 - ε) * L - t_μ
  have hprod_le := mul_le_mul hpow_le htη_lt (Nat.cast_nonneg _) (by positivity)
  rw [show ((2 : ℝ) ^ (-r) * ((m : ℝ) * (m : ℝ) ^ (-ε))) * (((n : ℝ) / m) * ((1 - ε) * L) + 1) =
    (2 : ℝ) ^ (-r) * (m : ℝ) ^ (-ε) * n * ((1 - ε) * L) + (2 : ℝ) ^ (-r) * m * (m : ℝ) ^ (-ε)
    by field_simp [hm_pos.ne']] at hprod_le
  change ((2 ^ t_μ - 1 : ℕ) : ℝ) * (t_η : ℝ) ≤ _ at hprod_le
  have h2neg := two_pow_neg_le_one_sub_half hr0 hr1
  have hterm1 : (2 : ℝ) ^ (-r) * (m : ℝ) ^ (-ε) * n * ((1 - ε) * L) ≤
      (1 - r / 2) * (ε / 2) * n * ((1 - ε) * L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h2neg hmeps
      (by positivity) (by linarith)) hn_pos.le) (mul_nonneg (by linarith) (by linarith))
  have hterm2 : (2 : ℝ) ^ (-r) * m * (m : ℝ) ^ (-ε) ≤ (n : ℝ) * (ε / 2) := by
    have h1 := mul_le_mul (by linarith : (2 : ℝ) ^ (-r) ≤ 1)
      (Nat.cast_le.mpr hmn) hm_pos.le (by norm_num)
    linarith [mul_le_mul h1 hmeps (by positivity) (by positivity)]
  have hcore_n : (n : ℝ) * r + 2 * n + (1 - r / 2) * (ε / 2) * n * ((1 - ε) * L) +
      n * (ε / 2) ≤ n * (ε * L) := by
    have hmul' : (1 - r / 2) * (ε / 2) * ((1 - ε) * L) = (2 - r) / 4 * (ε * L - 1) := by
      rw [show (1 - r / 2) * (ε / 2) * ((1 - ε) * L) =
        (2 - r) / 4 * (ε * L - ε * (ε * L)) by ring, hεεL]
    have hcore : r + 2 + (1 - r / 2) * (ε / 2) * ((1 - ε) * L) + ε / 2 ≤ ε * L := by
      linarith [add_nonneg (mul_nonneg (by linarith : 0 ≤ (2 + r) / 4)
        (by linarith : 0 ≤ ε * L - 5)) (by linarith : 0 ≤ 1 - ε / 2),
        show (2 + r) / 4 * (ε * L - 5) + (1 - ε / 2) =
          ε * L - (r + 2 + (2 - r) / 4 * (ε * L - 1) + ε / 2) by ring]
    exact (show _ = n * (r + 2 + (1 - r / 2) * (ε / 2) * ((1 - ε) * L) + ε / 2) by ring).le.trans
      (mul_le_mul_of_nonneg_left hcore hn_pos.le)
  have hr_sub : ((m : ℝ) - t_μ) * n = (n : ℝ) * m - n * ((1 - ε) * L) + n * r := by
    dsimp only [r]; ring
  refine posetRamsey2_cube_le_of_blob_real_bound htμ1 htμm htη1 htηn hmul ?_
  rw [cast_blob_volume htμm]
  change ((m : ℝ) - t_μ) * n + m + n + ((2 ^ t_μ - 1 : ℕ) : ℝ) * t_η ≤ _
  rw [hr_sub, show (n : ℝ) * ((m : ℝ) - (1 - 2 / Real.sqrt L) * L) =
    (n : ℝ) * m - n * ((1 - ε) * L) + n * (ε * L) by
    rw [show 2 / Real.sqrt L = 2 * ε by dsimp only [ε]; ring]; ring]
  linarith [(Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)]

end MainTheorem

/-! ### 4. Corollary 2 and Section 6 Small-$m$ Bounds -/

section Corollaries

/-- For every $\varepsilon > 0$ and sufficiently large $n$,
$R(Q_n, Q_n) \le n^2 - (1 - \varepsilon) n \log_2 n$. -/
theorem posetRamsey2_diag_eventually_le :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (posetRamsey2 (Finset (Fin n)) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) ^ 2 - (1 - ε) * (n : ℝ) * Real.logb 2 n := by
  intro ε hε; refine ⟨2 ^ max 25 (Nat.ceil (4 / ε ^ 2)), fun n hn ↦ ?_⟩
  have h4eps : 4 / ε ^ 2 ≤ Real.logb 2 n :=
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 25 _))).trans (le_logb_two_of_pow_le hn)
  have hsqrt_le : 2 / ε ≤ Real.sqrt (Real.logb 2 n) :=
    (by rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]; congr 1; ring :
      2 / ε = Real.sqrt (4 / ε ^ 2)) ▸ Real.sqrt_le_sqrt h4eps
  have hdiv_le : 2 / Real.sqrt (Real.logb 2 n) ≤ ε :=
    (div_le_iff₀ (by linarith [show 0 < 2 / ε by positivity])).mpr
      (by rw [div_le_iff₀ hε] at hsqrt_le; linarith)
  exact (posetRamsey2_cube_le_of_pow_25_le
    ((Nat.pow_le_pow_right (by decide) (le_max_left 25 _)).trans hn) le_rfl).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hdiv_le (le_trans (by positivity) h4eps),
        Nat.cast_nonneg (α := ℝ) n])

/-- Diagonal poset Ramsey upper bound in terms of `posetRamseyDiag 2`. -/
theorem posetRamseyDiag_two_eventually_le :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (posetRamseyDiag 2 (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) ^ 2 - (1 - ε) * (n : ℝ) * Real.logb 2 n := fun ε hε ↦
  let ⟨n₀, hn₀⟩ := posetRamsey2_diag_eventually_le ε hε
  ⟨n₀, fun n hn ↦ by rw [← posetRamsey2_self]; exact hn₀ n hn⟩

private theorem posetRamsey2_cube_le_of_ceil_half {m n : ℕ} (hm : 32 ≤ m) (hmn : m ≤ n)
    (hstep : let t_μ : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 m)
      let t_η : ℕ := Nat.ceil (((n : ℝ) / m) * t_μ)
      (((m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η : ℕ) : ℝ) ≤
        (n : ℝ) * ((m : ℝ) - (1 / 4 : ℝ) * Real.logb 2 m)) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 / 4 : ℝ) * Real.logb 2 m) := by
  let L : ℝ := Real.logb 2 m; let t_μ : ℕ := Nat.ceil ((1 / 2 : ℝ) * L)
  have h5_le : (5 : ℝ) ≤ L := by simpa using le_logb_two_of_pow_le (by omega : 2 ^ 5 ≤ m)
  have htμ1 : 1 ≤ t_μ := Nat.one_le_ceil_iff.mpr (by linarith)
  have htμm : t_μ ≤ m := by exact_mod_cast
    ((((Nat.ceil_lt_add_one (by linarith : 0 ≤ (1 / 2 : ℝ) * L)).trans_le (by linarith)).trans
      (logb_two_lt_self (by omega))).le)
  exact posetRamsey2_cube_le_of_blob_real_bound htμ1 htμm (Nat.one_le_ceil_iff.mpr
    (mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr htμ1))) (ceil_div_le_of_le (by omega) htμm)
    (nat_mul_le_mul_ceil (by omega)) hstep

private lemma sqrt_blob_term_le {m n t_μ : ℕ} {K : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hK_pos : 0 < K) (hK : K ≤ Real.sqrt m)
    (htμ_hi : (t_μ : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 m + 1) :
    ((2 ^ t_μ - 1 : ℕ) : ℝ) * (Nat.ceil (((n : ℝ) / m) * t_μ) : ℝ) ≤
      (n : ℝ) * ((Real.logb 2 m + 4) / K) := by
  let L : ℝ := Real.logb 2 m; let t_η : ℕ := Nat.ceil (((n : ℝ) / m) * t_μ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL0 : 0 ≤ L := Real.logb_nonneg (b := 2) (by norm_num) (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  have hpow_le : ((2 ^ t_μ - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt m := by
    have h2pow : (2 : ℝ) ^ (t_μ : ℝ) ≤ 2 * Real.sqrt m :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) htμ_hi).trans_eq (by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (1 / 2 : ℝ) L,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm_pos,
          ← Real.sqrt_eq_rpow]; ring)
    rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ t_μ), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, ← Real.rpow_natCast]; linarith
  have htη_hi : (t_η : ℝ) ≤ ((n : ℝ) / m) * ((1 / 2 : ℝ) * L + 1) + 1 := by
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ ((n : ℝ) / m) * t_μ)).le,
      mul_le_mul_of_nonneg_left htμ_hi (by positivity : 0 ≤ (n : ℝ) / m)]
  have hprod_eq : (2 * Real.sqrt m) * (((n : ℝ) / m) * ((1 / 2 : ℝ) * L + 1) + 1) *
      Real.sqrt m = (n : ℝ) * (L + 2) + 2 * (m : ℝ) := by
    field_simp [hm_pos.ne']; nlinarith [Real.mul_self_sqrt hm_pos.le]
  have hK_mul : (n : ℝ) * (L + 4) ≤ (n : ℝ) * ((L + 4) / K) * Real.sqrt m := by
    rw [show (n : ℝ) * (L + 4) = (n : ℝ) * ((L + 4) / K) * K by field_simp [hK_pos.ne']]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hcore : (2 * Real.sqrt m) * (((n : ℝ) / m) * ((1 / 2 : ℝ) * L + 1) + 1) ≤
      (n : ℝ) * ((L + 4) / K) := le_of_mul_le_mul_right (by
    rw [hprod_eq]; linarith [(Nat.cast_le.mpr hmn : (m : ℝ) ≤ n)]) (Real.sqrt_pos.mpr hm_pos)
  exact (mul_le_mul hpow_le htη_hi (Nat.cast_nonneg _) (by positivity)).trans hcore

/-- For all $1024 \le m \le n$, $R(Q_m, Q_n) \le n (m - \tfrac{1}{4}\log_2 m)$. -/
theorem posetRamsey2_cube_le_of_1024_le {m n : ℕ} (hm : 1024 ≤ m) (hmn : m ≤ n) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 / 4 : ℝ) * Real.logb 2 m) := by
  refine posetRamsey2_cube_le_of_ceil_half (le_trans (by decide : 32 ≤ 1024) hm) hmn ?_
  intro t_μ t_η; set L : ℝ := Real.logb 2 m
  have h10 : (10 : ℝ) ≤ L := by simpa using le_logb_two_of_pow_le (by omega : 2 ^ 10 ≤ m)
  have hsqrt32 : (32 : ℝ) ≤ Real.sqrt m := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)] using
      Real.sqrt_le_sqrt (by exact_mod_cast hm : (32 : ℝ) ^ 2 ≤ m)
  have htμ_hi : (t_μ : ℝ) ≤ (1 / 2 : ℝ) * L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have htμm : t_μ ≤ m :=
    by exact_mod_cast ((by linarith : (t_μ : ℝ) < L).trans (logb_two_lt_self (by omega))).le
  have hblob := sqrt_blob_term_le (by omega) hmn (by norm_num : (0 : ℝ) < 32) hsqrt32 htμ_hi
  rw [cast_blob_volume htμm]
  nlinarith [(Nat.le_ceil _ : (1 / 2 : ℝ) * L ≤ t_μ), hblob, h10,
    (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n), Nat.cast_nonneg (α := ℝ) n]

private lemma ceil_half_eq_of_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hlo : 2 ^ (2 * k - 2) < m) (hhi : m ≤ 2 ^ (2 * k)) :
    Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 m) = k := by
  have h1 : 2 * (k : ℝ) - 2 < Real.logb 2 m := by
    have := lt_logb_two_of_pow_lt hlo
    rwa [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat] at this
  have h2 : Real.logb 2 m ≤ 2 * (k : ℝ) := by
    have := logb_two_le_of_le_pow hm hhi; rwa [Nat.cast_mul, Nat.cast_ofNat] at this
  have hk_lt : k - 1 < Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 m) := by
    exact_mod_cast (by rw [Nat.cast_sub hk]; linarith :
      ((k - 1 : ℕ) : ℝ) < (1 / 2 : ℝ) * Real.logb 2 m).trans_le (Nat.le_ceil _)
  exact le_antisymm (Nat.ceil_le.mpr (by linarith)) (by omega)

private lemma ceil_half_const_step {m n k : ℕ} (hk : k ≤ m)
    (htμ_eq : Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 m) = k)
    (hstep : ((2 ^ k - 1 : ℕ) : ℝ) * (((n : ℝ) / m) * k + 1) + m + n +
      (1 / 4 : ℝ) * n * Real.logb 2 m ≤ (k : ℝ) * n) :
    let t_μ : ℕ := Nat.ceil ((1 / 2 : ℝ) * Real.logb 2 m)
    let t_η : ℕ := Nat.ceil (((n : ℝ) / m) * t_μ)
    (((m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η : ℕ) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 / 4 : ℝ) * Real.logb 2 m) := by
  intro t_μ t_η
  have hceil : (t_η : ℝ) ≤ ((n : ℝ) / m) * t_μ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [show t_μ = k from htμ_eq] at hceil
  rw [cast_blob_volume ((show t_μ = k from htμ_eq) ▸ hk), show t_μ = k from htμ_eq]
  linarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) (2 ^ k - 1))]

/-- For all $32 \le m \le n / 32$, $R(Q_m, Q_n) \le n (m - \tfrac{1}{4}\log_2 m)$. -/
theorem posetRamsey2_cube_le_of_32_le_div_32 {m n : ℕ} (hm : 32 ≤ m) (hmn : 32 * m ≤ n) :
    (posetRamsey2 (Finset (Fin m)) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) * ((m : ℝ) - (1 / 4 : ℝ) * Real.logb 2 m) := by
  refine posetRamsey2_cube_le_of_ceil_half hm (by omega) ?_
  intro t_μ t_η; set L : ℝ := Real.logb 2 m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases hm64 : m ≤ 64
  · refine ceil_half_const_step (by omega)
      (ceil_half_eq_of_pow (k := 3) (by omega) (by decide) (by omega) (by omega)) ?_
    set c : ℝ := (m : ℝ) / 32
    have hc1 : 1 ≤ c := (one_le_div (by norm_num)).mpr (by exact_mod_cast hm)
    have hc2 : c ≤ 2 := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hm64)
    have hL_ub : L ≤ 5 + (c - 1) * (100 / 69) := by
      have hlogc : Real.log c / Real.log 2 ≤ (c - 1) * (100 / 69) :=
        (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
          (by nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < c), Real.log_two_gt_d9])
      rw [show L = Real.logb 2 m from rfl,
        show (m : ℝ) = ((2 : ℝ) ^ (5 : ℕ)) * c by dsimp only [c]; ring,
        Real.logb_mul (by norm_num) (by linarith), Real.logb_pow, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num), mul_one, ← Real.log_div_log]; linarith
    have hnm_le : (n : ℝ) / m ≤ (n : ℝ) / 32 * ((3 - c) / 2) := by
      have hinv : 1 / c ≤ (3 - c) / 2 :=
        (div_le_div_iff₀ (by linarith : 0 < c) (by norm_num : (0 : ℝ) < 2)).mpr (by nlinarith)
      rw [show (n : ℝ) / m = (n : ℝ) / 32 * (1 / c) by dsimp only [c]; field_simp [hm_pos.ne']]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have hc_lin : (21 / 64 : ℝ) * (3 - c) + 7 / 1024 + 1 / 32 + 1 + 5 / 4 +
        (c - 1) * (25 / 69) ≤ 3 := by linarith
    have h1024 : (1024 : ℝ) ≤ n := by exact_mod_cast (by omega : 1024 ≤ n)
    have hm_n : 32 * (m : ℝ) ≤ n := by exact_mod_cast hmn
    rw [show ((2 ^ 3 - 1 : ℕ) : ℝ) = 7 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left hc_lin (by linarith : (0 : ℝ) ≤ n),
      mul_le_mul_of_nonneg_left hL_ub (by linarith : (0 : ℝ) ≤ n)]
  · by_cases hm256 : m ≤ 256
    · refine ceil_half_const_step (by omega)
        (ceil_half_eq_of_pow (k := 4) (by omega) (by decide) (by omega) (by omega)) ?_
      have hL8 : L ≤ 8 :=
        by simpa using logb_two_le_of_le_pow (by omega : 1 ≤ m) (by omega : m ≤ 2 ^ 8)
      have hdiv65 : (n : ℝ) / m ≤ (n : ℝ) / 65 := div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast (by omega : 65 ≤ m) : (65 : ℝ) ≤ m)
      have h2080 : (2080 : ℝ) ≤ n := by exact_mod_cast (by omega : 2080 ≤ n)
      have hm_n : 32 * (m : ℝ) ≤ n := by exact_mod_cast hmn
      rw [show ((2 ^ 4 - 1 : ℕ) : ℝ) = 15 by norm_num]
      nlinarith [mul_le_mul_of_nonneg_left hL8 (by linarith : (0 : ℝ) ≤ n)]
    · have h8_lt : (8 : ℝ) < L := by simpa using lt_logb_two_of_pow_lt (by omega : 2 ^ 8 < m)
      have hsqrt16 : (16 : ℝ) ≤ Real.sqrt m := by
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)] using
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ^ 2 ≤ m) : (16 : ℝ) ^ 2 ≤ m)
      have htμ_hi : (t_μ : ℝ) ≤ (1 / 2 : ℝ) * L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have hblob := sqrt_blob_term_le (by omega : 1 ≤ m) (by omega : m ≤ n)
        (by norm_num : (0 : ℝ) < 16) hsqrt16 htμ_hi
      have hm_n : 32 * (m : ℝ) ≤ n := by exact_mod_cast hmn
      rw [cast_blob_volume (by
        exact_mod_cast ((by linarith : (t_μ : ℝ) < L).trans (logb_two_lt_self (by omega))).le)]
      nlinarith [(Nat.le_ceil _ : (1 / 2 : ℝ) * L ≤ t_μ), hblob, h8_lt,
        Nat.cast_nonneg (α := ℝ) n]

end Corollaries

/-! ### 5. Unrounded Volume-Criterion Counterexample and Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Counterexample showing rounding is essential for the volume inequalities: at
`m = 1024`, `n = 10240`, `ε = 2894 / 10000`, the $\varepsilon$-condition holds and
`N = ⌊n * (m - (1 - ε) ^ 2 * Real.logb 2 m)⌋₊ = 10434052`, yet no integers `t_μ, t_η : ℕ`
satisfy both the red-blob and blue-embedding volume inequalities at dimension `N`. -/
theorem exists_counterexample_unrounded_blob_params :
    let m : ℕ := 1024
    let n : ℕ := 10240
    let ε : ℝ := 2894 / 10000
    let N : ℕ := ⌊(n : ℝ) * ((m : ℝ) - (1 - ε) ^ 2 * Real.logb 2 m)⌋₊
    0 < ε ∧ ε < 1 ∧
      ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε ∧
      N = 10434052 ∧
      ¬ ∃ t_μ t_η : ℕ,
        1 ≤ t_μ ∧ t_μ ≤ m ∧ 1 ≤ t_η ∧ t_η ≤ n ∧
        (n - t_η) * m + n + (2 ^ t_μ - 1) * t_η ≤ N ∧
        (m - t_μ) * n + m + n + (2 ^ t_μ - 1) * t_η ≤ N := by
  intro m n ε N
  have hlog : Real.logb 2 (m : ℝ) = 10 := by simpa [m] using logb_two_pow_nat 10
  have hrpow : (m : ℝ) ^ (-ε) ≤ 1346 / 10000 := by
    have hpow_eq : (m : ℝ) ^ (-ε) = (1 / 8 : ℝ) * Real.exp ((106 / 1000 : ℝ) * Real.log 2) := by
      rw [show (m : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num [m], ← Real.rpow_mul (by norm_num),
        show (10 : ℝ) * (-ε) = (-3 : ℝ) + 106 / 1000 by norm_num [ε], Real.rpow_add (by norm_num),
        show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num, Real.rpow_def_of_pos (by norm_num),
        mul_comm (Real.log 2)]
    set x : ℝ := (106 / 1000 : ℝ) * Real.log 2
    have hx0 : 0 ≤ x := mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
    have hx_ub : x ≤ 7348 / 100000 := by dsimp only [x]; linarith [Real.log_two_lt_d9]
    have hexp := Real.exp_bound' hx0 (by linarith : x ≤ 1) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    rw [hpow_eq]; linarith [show x ^ 2 ≤ (7348 / 100000 : ℝ) ^ 2 by nlinarith,
      show x ^ 3 ≤ (7348 / 100000 : ℝ) ^ 3 by nlinarith]
  have hcond : ((n + m : ℝ) / n) * (1 / ((1 - ε) * Real.logb 2 m)) + (m : ℝ) ^ (-ε) ≤ ε := by
    rw [hlog]; dsimp only [m, n, ε] at hrpow ⊢; norm_num at hrpow ⊢; linarith
  have hN_eq : N = 10434052 := by
    dsimp only [N]; rw [hlog]
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.floor_lt' (by decide)).mpr (by norm_num [m, n, ε])))
      (Nat.le_floor (by norm_num [m, n, ε]))
  refine ⟨by norm_num [ε], by norm_num [ε], hcond, hN_eq, ?_⟩
  rintro ⟨t_μ, t_η, -, htμm, -, htηn, hred, hblue⟩
  rw [hN_eq] at hred hblue; dsimp only [m, n] at htμm htηn hred hblue
  by_cases h6 : t_μ ≤ 6
  · have hmul : 10424320 ≤ (1024 - t_μ) * 10240 :=
      (Nat.mul_le_mul_right 10240 (Nat.sub_le_sub_left h6 1024)).trans_eq' (by decide)
    omega
  · by_cases h11 : 11 ≤ t_μ
    · have := Nat.mul_le_mul_right t_η
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) h11) 1)
      rw [Nat.sub_mul, mul_comm t_η 1024] at hred; omega
    · rcases (by omega : t_μ = 7 ∨ t_μ = 8 ∨ t_μ = 9 ∨ t_μ = 10) with rfl | rfl | rfl | rfl <;>
        (norm_num at hred hblue; omega)

/-- Non-vacuity witness instantiating `isPosetRamsey2_of_blob_params`,
`posetRamsey2_cube_le_of_1024_le`, and `posetRamsey2_cube_le_of_pow_25_le`. -/
theorem offDiagCube_nonvacuity_witness :
    IsPosetRamsey2 1045659 (Finset (Fin 1024)) (Finset (Fin 1024)) ∧
      (posetRamsey2 (Finset (Fin 1024)) (Finset (Fin 1024)) : ℝ) ≤ 1046016 ∧
      (posetRamsey2 (Finset (Fin (2 ^ 25))) (Finset (Fin (2 ^ 25))) : ℝ) ≤
        ((2 ^ 25 : ℕ) : ℝ) * (((2 ^ 25 : ℕ) : ℝ) - 15) := by
  refine ⟨isPosetRamsey2_of_blob_params (m := 1024) (n := 1024) (t_μ := 5) (t_η := 5)
    (N := 1045659) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_, ?_⟩
  · have h := posetRamsey2_cube_le_of_1024_le (m := 1024) (n := 1024) le_rfl le_rfl
    rw [show Real.logb 2 ((1024 : ℕ) : ℝ) = 10 by simpa using logb_two_pow_nat 10] at h
    norm_num at h ⊢; linarith
  · have h := posetRamsey2_cube_le_of_pow_25_le (m := 2 ^ 25) (n := 2 ^ 25) le_rfl le_rfl
    rw [show Real.logb 2 (((2 ^ 25 : ℕ) : ℝ)) = 25 by simpa using logb_two_pow_nat 25,
      show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at h
    rwa [show ((1 - 2 / 5 : ℝ) * 25) = 15 by norm_num] at h

end CounterexampleAndWitness

end Papers.arxiv_2402_13423
