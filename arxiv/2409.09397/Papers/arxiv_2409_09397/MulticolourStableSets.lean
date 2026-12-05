module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09397.MulticolourSparsification
public import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirthPower
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multicolour Near-Linear Stable Sets and Tightness

This module formalizes the multicolour extension and its tightness
characterization for finite families of $t$-edge-coloured graphs from Section 4 of
Nguyen–Scott–Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`, `paper.tex`
lines 860–875).

## Main declarations

- `Papers.arxiv_2409_09397.multicolour_sparse_indepNum_ge`
- `Papers.arxiv_2409_09397.multicolour_indepNum_ge_rpow`
- `Papers.arxiv_2409_09397.multicolour_indepNum_ge_one_sub_eps`
- `Papers.arxiv_2409_09397.multicolour_exists_pos_mul_rpow_le_indepNum`
- `Papers.arxiv_2409_09397.HasColouredIndCopy`, `Papers.arxiv_2409_09397.IsColouredIndFree`,
  `Papers.arxiv_2409_09397.IsMonochromaticColor`,
  `Papers.arxiv_2409_09397.hasColouredIndCopy_iff_hasMonochromaticIndCopy_of_isMonochromaticColor`
- `Papers.arxiv_2409_09397.multicolour_near_linear_iff_forall_color_exists_forest`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

/-! ### 1. Local Subtype-Induced Degree Helpers -/

section LocalHelpers

private abbrev mapVal {V : Type*} {S : Set V} (A : Finset S) : Finset V :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_mapVal {V : Type*} {S : Set V} {A : Finset S} {v : V} :
    v ∈ mapVal A ↔ ∃ u ∈ A, u.1 = v := Finset.mem_map

private lemma mapVal_subset {V : Type*} {F : Finset V} (A : Finset (F : Set V)) :
    mapVal A ⊆ F := fun _ hu ↦ let ⟨w, _, h⟩ := mem_mapVal.mp hu; h ▸ w.2

private lemma labelGraph_induce {V κ : Type*} {G : SimpleGraph V} (col : G.EdgeLabeling κ)
    (s : Set V) (γ : κ) : (col.induce s).labelGraph γ = (col.labelGraph γ).induce s := by
  ext u v; simp only [EdgeLabeling.labelGraph_adj, induce_adj, ← EdgeLabeling.get_eq,
    EdgeLabeling.get_induce]

private lemma degree_congr {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by subst h; congr!

private lemma card_coe_finset {V : Type*} (A : Finset V) : Fintype.card (A : Set V) = A.card :=
  Fintype.card_coe A

private lemma degree_induce_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : A ⊆ B) (a : (A : Set V)) :
    (G.induce (A : Set V)).degree a ≤ (G.induce (B : Set V)).degree ⟨a.1, hAB a.2⟩ := by
  classical
  simp only [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun w ↦ ⟨w.1, hAB w.2⟩)
    (fun w hw ↦ (mem_neighborFinset ..).mpr ((mem_neighborFinset _ a w).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (a : (A : Set V)) : (G.induce (A : Set V)).degree a ≤ G.degree a.1 := by
  classical
  simp only [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun w ↦ w.1)
    (fun w hw ↦ (mem_neighborFinset ..).mpr ((mem_neighborFinset _ a w).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_induce_mapVal {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (A' : Finset S) (a : (mapVal A' : Set V)) :
    ∃ a' : (A' : Set S), a'.1.1 = a.1 ∧
      (G.induce (mapVal A' : Set V)).degree a = ((G.induce S).induce (A' : Set S)).degree a' := by
  classical
  obtain ⟨u, huA', hua⟩ := mem_mapVal.mp a.2
  refine ⟨⟨u, huA'⟩, hua, ?_⟩; simp only [← card_neighborFinset_eq_degree]; symm
  exact Finset.card_bij (fun w' _ ↦ ⟨w'.1.1, mem_mapVal.mpr ⟨w'.1, w'.2, rfl⟩⟩)
    (fun w' hw' ↦ (mem_neighborFinset ..).mpr
      (show G.Adj a.1 w'.1.1 from hua ▸ (mem_neighborFinset _ ⟨u, huA'⟩ w').mp hw'))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : _ ↦ x.1) h))) fun w hw ↦
      let ⟨w', hw'A', e⟩ := mem_mapVal.mp w.2; ⟨⟨w', hw'A'⟩, (mem_neighborFinset ..).mpr
        (by change G.Adj u.1 w'.1; rw [hua, e]; exact (mem_neighborFinset _ a w).mp hw),
        Subtype.ext e⟩

end LocalHelpers

/-! ### 2. Iterative Sparsification and Main Multicolour Theorem -/

section MulticolourMain

/-- **Iterative multicolour sparsification with bounded maximum degree.**
For `k, r ≥ 2`, `m ≥ 1`, `q = (k - 1) (r - 1)`, and any finite tree `T` of radius at most `r`,
there exists `b > 0` such that for every real `d ≥ 2` and every finite `Fin m`-edge-coloured graph
`(G, col)` with `G.cliqueNum ≤ k`, maximum degree at most `d`, and no monochromatic induced copy of
`T`, we have `2 ^ (-b * (log_2 d) ^ (1 - 1 / q)) * |V(G)| ≤ α(G)`. -/
theorem multicolour_sparse_indepNum_ge.{u, v} {W : Type u} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {k r m : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hrad : T.radius ≤ (r : ℕ∞)) :
    ∃ b : ℝ, 0 < b ∧
      ∀ (d : ℝ), 2 ≤ d →
        ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (col : G.EdgeLabeling (Fin m)),
          G.cliqueNum ≤ k → (∀ u : V, (G.degree u : ℝ) ≤ d) →
          col.IsMonochromaticIndFree T →
          (2 : ℝ) ^ (-b * (Real.logb 2 d) ^ (1 - (((k - 1) * (r - 1) : ℕ) : ℝ)⁻¹)) *
            (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  set t : ℕ := Fintype.card W; set q : ℕ := (k - 1) * (r - 1)
  have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  by_cases ht2 : t < 2
  · refine ⟨1, zero_lt_one, fun d _ V _ G _ col _ _ hfree ↦ ?_⟩
    have hV0 : Fintype.card V = 0 := by
      by_contra hne; obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hfree ⟨0, hm⟩ ⟨⟨⟨fun _ ↦ v₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ by
        rw [Subsingleton.elim a b]; simp⟩,
        fun u v h ↦ (T.loopless.irrefl u (Subsingleton.elim u v ▸ h)).elim⟩
    simp [hV0]
  push Not at ht2
  let c : ℝ := 20 * (q : ℝ) * (r : ℝ) * (t : ℝ) * ((m : ℝ) ^ 2) * ((k : ℝ) ^ t)
  have ⟨hq_r, hr_r, ht_r, hm_r⟩ : (1 : ℝ) ≤ q ∧ (2 : ℝ) ≤ r ∧ (2 : ℝ) ≤ t ∧ (1 : ℝ) ≤ m :=
    ⟨by exact_mod_cast hq_pos, by exact_mod_cast hr, by exact_mod_cast ht2, by exact_mod_cast hm⟩
  have hc_ge160t : 160 * (t : ℝ) ≤ c := by
    have hkt : (4 : ℝ) ≤ (k : ℝ) ^ t := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le <|
      (pow_le_pow_right₀ (by norm_num) ht2).trans (pow_le_pow_left₀ (by norm_num)
        (by exact_mod_cast hk) t)
    have h1 : (2 : ℝ) ≤ (q : ℝ) * r := by nlinarith
    have h2 : (4 : ℝ) ≤ ((m : ℝ) ^ 2) * ((k : ℝ) ^ t) := by nlinarith [one_le_pow₀ hm_r (n := 2)]
    have h3 : (8 : ℝ) ≤ ((q : ℝ) * r) * (((m : ℝ) ^ 2) * ((k : ℝ) ^ t)) := by nlinarith
    dsimp only [c]; nlinarith
  have ⟨hc_pos, hlogc_pos⟩ : 0 < c ∧ 0 < Real.logb 2 c :=
    ⟨by linarith, Real.logb_pos one_lt_two (by linarith)⟩
  let b₀ : ℝ := Real.logb 2 (4 * c ^ 2)
  have hb₀_eq : b₀ = 2 + 2 * Real.logb 2 c := by
    dsimp only [b₀]; rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    push_cast; ring
  let b : ℝ := (m : ℝ) * b₀
  refine ⟨b, mul_pos (by linarith) (by linarith), fun d hd V _ G _ col hω hdeg hfree ↦ ?_⟩
  have hd_pos : 0 < d := by linarith
  let L : ℝ := Real.logb 2 d; let x : ℝ := L ^ ((q : ℝ)⁻¹)
  have hL_ge1 : 1 ≤ L :=
    Real.logb_self_eq_one one_lt_two ▸ Real.logb_le_logb_of_le one_lt_two zero_lt_two hd
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hL_ge1 (by positivity)
  have ⟨hL_pos, hx_pos⟩ : 0 < L ∧ 0 < x := ⟨by linarith, by linarith⟩
  have hxq : x ^ q = L := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
      inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0), Real.rpow_one]
  have h2L : (2 : ℝ) ^ L = d := Real.rpow_logb zero_lt_two (by norm_num) hd_pos
  have hL_pow : L ^ (1 - (q : ℝ)⁻¹) = L / x := by rw [Real.rpow_sub hL_pos, Real.rpow_one]
  by_cases hx_small : x ≤ b₀ / 2
  · have hbx : 2 ≤ b / x := (le_div_iff₀ hx_pos).mpr (by dsimp [b]; nlinarith)
    have hpow_le : d ^ (-b / x) ≤ (d + 1)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [neg_div]; linarith) :
        d ^ (-b / x) ≤ d ^ (-2 : ℝ)).trans <| by
        rw [Real.rpow_neg hd_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (by nlinarith)
    rw [show (2 : ℝ) ^ (-b * L ^ (1 - (q : ℝ)⁻¹)) = d ^ (-b / x) by
      rw [hL_pow, ← h2L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring]
    exact ((mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans_eq
      (div_eq_inv_mul _ _).symm).trans (indepNum_ge_div_maxDegree_add_one hd_pos.le hdeg)
  · push Not at hx_small
    have hc_lt_2x1 : c < (2 : ℝ) ^ (x - 1) := by
      have h2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : Real.logb 2 c < x - 1)
      rwa [Real.rpow_logb zero_lt_two (by norm_num) hc_pos] at h2
    let y : Fin (q + 1) → ℝ := fun i ↦ (2 : ℝ) ^ (-(x ^ i.val))
    have hy_pos : ∀ i, 0 < y i := fun _ ↦ Real.rpow_pos_of_pos zero_lt_two _
    have hy_lt : ∀ i, y i < 1 := fun i ↦ (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by linarith [pow_pos hx_pos i.val])).trans_eq (Real.rpow_zero 2)
    have hy_ratio : ∀ i : Fin q, y i.succ ≤ y i.castSucc / (3 * (t : ℝ)) := fun i ↦ by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * t)]
      exact (mul_le_mul_of_nonneg_left (((by linarith : 3 * (t : ℝ) ≤ c).trans hc_lt_2x1.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show x - 1 ≤ (x - 1) * x ^ i.val by
          nlinarith [one_le_pow₀ hx_ge1 (n := i.val)]))) (hy_pos _).le).trans_eq (by
        dsimp only [y]; rw [← Real.rpow_add zero_lt_two]
        congr 1; simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring)
    have hy_step_pow : ∀ i : Fin q, y i.succ = (y i.castSucc) ^ x := fun i ↦ by
      dsimp only [y]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    have hy_ge_dinv : ∀ i : Fin q, d⁻¹ ≤ y i.succ := fun i ↦
      (by rw [hxq, Real.rpow_neg (by norm_num), h2L] : d⁻¹ = (2 : ℝ) ^ (-(x ^ q))).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [pow_le_pow_right₀ hx_ge1 (Nat.lt_succ_iff.mp i.succ.isLt)]))
    have hy_le_2x : ∀ i : Fin q, y i.succ ≤ (2 : ℝ) ^ (-x) := fun i ↦
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        linarith [show x ≤ x ^ i.succ.val by simpa using pow_le_pow_right₀ hx_ge1 i.val.succ_pos])
    have hLx_ge1 : 1 ≤ L / x := (le_div_iff₀ hx_pos).mpr (by
      rw [one_mul, ← hxq]; simpa using pow_le_pow_right₀ hx_ge1 hq_pos)
    have hcnt_of_ge1 : ∀ (k_cnt : ℕ) (Dγ : ℝ), 1 ≤ Dγ →
        Dγ ≤ d * ((2 : ℝ) ^ (-x)) ^ k_cnt → (k_cnt : ℝ) ≤ L / x := fun k_cnt Dγ h1 hDexp ↦ by
      have hle_exp : (1 : ℝ) ≤ (2 : ℝ) ^ (L - x * (k_cnt : ℝ)) := by
        have h0 := h1.trans hDexp
        rwa [← h2L, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add zero_lt_two, show L + -x * (k_cnt : ℝ) = L - x * k_cnt by ring] at h0
      refine (le_div_iff₀' hx_pos).mpr (le_of_not_gt fun hneg ↦ ?_)
      linarith [Real.rpow_zero (2 : ℝ) ▸
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hneg)]
    let Inv (S : Finset V) (D : Fin m → ℝ) (counts : Fin m → ℕ) (Z : Fin m → ℝ) : Prop :=
      (∀ γ, 0 < D γ ∧ 0 < Z γ ∧
        (∀ v : (S : Set V), (((col.labelGraph γ).induce (S : Set V)).degree v : ℝ) ≤ D γ) ∧
        D γ = d * (Z γ) ^ x ∧ d⁻¹ ≤ D γ ∧
        D γ ≤ d * ((2 : ℝ) ^ (-x)) ^ (counts γ) ∧ (counts γ : ℝ) ≤ L / x + 1) ∧
      (c ^ (∑ γ : Fin m, counts γ))⁻¹ * (∏ γ : Fin m, Z γ) * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
    have hterm : ∀ S D counts Z, Inv S D counts Z → (∀ γ, D γ < 1) →
        ∃ S_fin : Finset V, G.IsIndepSet (S_fin : Set V) ∧
          (2 : ℝ) ^ (-b * L ^ (1 - (q : ℝ)⁻¹)) * (Fintype.card V : ℝ) ≤ (S_fin.card : ℝ) := by
      rintro S D counts Z ⟨hγ, hScard⟩ hall_lt
      refine ⟨S, fun u hu v hv _ hadj ↦ ?_, ?_⟩
      · let γ := col.get u v hadj
        have h1nat : 1 ≤ ((col.labelGraph γ).induce (S : Set V)).degree ⟨u, hu⟩ := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨⟨v, hv⟩, (mem_neighborFinset ..).mpr
            ((EdgeLabeling.labelGraph_adj u v).mpr ⟨hadj, rfl⟩)⟩
        linarith [(by exact_mod_cast h1nat : (1 : ℝ) ≤ _).trans ((hγ γ).2.2.1 ⟨u, hu⟩), hall_lt γ]
      · set n : ℕ := ∑ γ : Fin m, counts γ
        have hn_le : (n : ℝ) ≤ 2 * (m : ℝ) * L / x := by
          have hle : ∑ γ : Fin m, (counts γ : ℝ) ≤ (m : ℝ) * (2 * L / x) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
              (fun γ : Fin m ↦ (counts γ : ℝ)) (2 * L / x) fun γ _ ↦ by
                linarith [(hγ γ).2.2.2.2.2.2, hLx_ge1, show 2 * L / x = L / x + L / x by ring]
          have : (n : ℝ) = ∑ γ : Fin m, (counts γ : ℝ) := by simp [n]
          linarith [show (m : ℝ) * (2 * L / x) = 2 * (m : ℝ) * L / x by ring]
        have hZ_ge : ∀ γ, d ^ (-2 / x) ≤ Z γ := fun γ ↦ by
          obtain ⟨-, hZpos, -, hDZ, hDinv, -⟩ := hγ γ
          have h1 : d ^ (-2 : ℝ) ≤ (Z γ) ^ x := by
            rw [show d ^ (-2 : ℝ) = d⁻¹ * d⁻¹ by rw [Real.rpow_neg hd_pos.le,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv]]
            have h4 := mul_le_mul_of_nonneg_left (hDZ ▸ hDinv) (inv_pos.mpr hd_pos).le
            rwa [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul] at h4
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) h1 (inv_pos.mpr hx_pos).le
          rwa [← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hZpos.le,
            mul_inv_cancel₀ hx_pos.ne', Real.rpow_one, ← div_eq_mul_inv] at h2
        have hprod_ge : d ^ (-2 * (m : ℝ) / x) ≤ ∏ γ : Fin m, Z γ := by
          have h1 : (d ^ (-2 / x)) ^ m ≤ ∏ γ : Fin m, Z γ := by
            simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
              (fun _ _ ↦ Real.rpow_nonneg hd_pos.le _) (fun γ _ ↦ hZ_ge γ)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
            show (-2 / x) * (m : ℝ) = -2 * (m : ℝ) / x by ring] at h1
        have hc_ge : c ^ (-2 * (m : ℝ) * L / x) ≤ (c ^ n)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hc_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by linarith [show -2 * (m : ℝ) * L / x = -(2 * (m : ℝ) * L / x) by ring])
        rw [show (2 : ℝ) ^ (-b * L ^ (1 - (q : ℝ)⁻¹)) =
            c ^ (-2 * (m : ℝ) * L / x) * d ^ (-2 * (m : ℝ) / x) by
          rw [hL_pow, ← Real.rpow_logb zero_lt_two (by norm_num) hc_pos, ← h2L,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add zero_lt_two]
          congr 1; dsimp only [b]; rw [hb₀_eq]; ring]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul hc_ge hprod_ge (Real.rpow_nonneg hd_pos.le _) (by positivity))
          (Nat.cast_nonneg _)).trans hScard
    let N_max : ℕ := m * (Nat.floor (L / x) + 1)
    have hiter : ∀ fuel S D counts Z, Inv S D counts Z → N_max - ∑ γ : Fin m, counts γ ≤ fuel →
        ∃ S_fin : Finset V, G.IsIndepSet (S_fin : Set V) ∧
          (2 : ℝ) ^ (-b * L ^ (1 - (q : ℝ)⁻¹)) * (Fintype.card V : ℝ) ≤ (S_fin.card : ℝ) := by
      intro fuel; induction fuel with
      | zero =>
        intro S D counts Z hinv hfuel
        by_cases hall_lt : ∀ γ, D γ < 1
        · exact hterm S D counts Z hinv hall_lt
        · exfalso; push Not at hall_lt; obtain ⟨γ, hDγ⟩ := hall_lt
          have hcnt_lt : counts γ < Nat.floor (L / x) + 1 :=
            Nat.lt_succ_of_le (Nat.le_floor (hcnt_of_ge1 _ _ hDγ (hinv.1 γ).2.2.2.2.2.1))
          have hsum_lt : ∑ γ' : Fin m, counts γ' < N_max :=
            (Finset.sum_lt_sum (fun γ' _ ↦ Nat.lt_succ_iff.mp (by
              have h1 : (counts γ' : ℝ) < ((Nat.floor (L / x) + 1 + 1 : ℕ) : ℝ) := by
                push_cast; linarith [(hinv.1 γ').2.2.2.2.2.2, Nat.lt_floor_add_one (L / x)]
              exact_mod_cast h1)) ⟨γ, Finset.mem_univ _, hcnt_lt⟩).trans_eq (by simp [N_max])
          omega
      | succ fuel ih =>
        intro S D counts Z hinv hfuel
        by_cases hall_lt : ∀ γ, D γ < 1
        · exact hterm S D counts Z hinv hall_lt
        · push Not at hall_lt; obtain ⟨hγ, hScard⟩ := hinv
          obtain ⟨γ, p, S', hDγ_ge1, hS'_card, hS'_deg⟩ := exists_multicolour_induce_sparse hT hk hr
            ht2 hm rfl hrad hy_pos hy_lt hy_ratio (hfree.induce (S : Set V))
            ((G.cliqueNum_induce_le _).trans hω) (fun γ ↦ (hγ γ).1)
            (fun γ v ↦ (degree_congr (labelGraph_induce col (S : Set V) γ) v).symm ▸
              (hγ γ).2.2.1 v) hall_lt
          let D_next := Function.update D γ (y p.succ * D γ)
          let Z_next := Function.update Z γ (y p.castSucc * Z γ)
          let counts_next := Function.update counts γ (counts γ + 1)
          have hsum_next : ∑ γ' : Fin m, counts_next γ' = (∑ γ' : Fin m, counts γ') + 1 := by
            rw [Finset.sum_update_of_mem (Finset.mem_univ γ), Finset.sdiff_singleton_eq_erase,
              ← Finset.add_sum_erase _ counts (Finset.mem_univ γ)]; omega
          have hprod_next : ∏ γ' : Fin m, Z_next γ' = y p.castSucc * ∏ γ' : Fin m, Z γ' := by
            rw [Finset.prod_update_of_mem (Finset.mem_univ γ), Finset.sdiff_singleton_eq_erase,
              ← Finset.mul_prod_erase _ Z (Finset.mem_univ γ)]; ring
          refine ih (mapVal S') D_next counts_next Z_next ⟨fun γ' ↦ ?_, ?_⟩ (by omega)
          · obtain ⟨hDpos, hZpos, hSdeg, hDZ, hDinv, hDexp, hcnt⟩ := hγ γ'
            rcases eq_or_ne γ' γ with rfl | h
            · simp only [D_next, Z_next, counts_next, Function.update_self]
              have hcnt_le := hcnt_of_ge1 (counts γ') (D γ') hDγ_ge1 hDexp
              refine ⟨mul_pos (hy_pos _) hDpos, mul_pos (hy_pos _) hZpos, fun v ↦ ?_, ?_,
                (hy_ge_dinv p).trans (le_mul_of_one_le_right (hy_pos _).le hDγ_ge1), ?_,
                by push_cast; linarith⟩
              · obtain ⟨v', -, hdeg_eq⟩ := degree_induce_mapVal (G := col.labelGraph γ') S' v
                rw [hdeg_eq, ← degree_congr (congrArg (SimpleGraph.induce _)
                  (labelGraph_induce col (S : Set V) γ')) v']; exact (hS'_deg v').le
              · rw [hDZ, Real.mul_rpow (hy_pos _).le hZpos.le, ← hy_step_pow]; ring
              · rw [pow_succ]
                exact (mul_le_mul (hy_le_2x p) hDexp hDpos.le (by positivity)).trans_eq (by ring)
            · simp only [D_next, Z_next, counts_next, Function.update_of_ne h]
              exact ⟨hDpos, hZpos, fun v ↦ (Nat.cast_le.mpr (degree_induce_mono
                (col.labelGraph γ') (mapVal_subset S') v)).trans
                (hSdeg ⟨v.1, mapVal_subset S' v.2⟩), hDZ, hDinv, hDexp, hcnt⟩
          · rw [Finset.card_map, hsum_next, hprod_next, pow_succ, mul_inv]
            rw [card_coe_finset] at hS'_card
            exact ((by ring : _ = c⁻¹ * y p.castSucc *
              ((c ^ (∑ γ' : Fin m, counts γ'))⁻¹ * (∏ γ' : Fin m, Z γ') *
                (Fintype.card V : ℝ))).trans_le
              (mul_le_mul_of_nonneg_left hScard (by positivity))).trans hS'_card
    obtain ⟨S_fin, hS_ind, hS_lb⟩ := hiter N_max Finset.univ (fun _ ↦ d) (fun _ ↦ 0) (fun _ ↦ 1)
      ⟨fun γ ↦ ⟨hd_pos, zero_lt_one, fun v ↦ (Nat.cast_le.mpr ((degree_induce_le _ _ v).trans
        (SimpleGraph.degree_le_of_le (fun _ _ h ↦ col.labelGraph_le h)))).trans (hdeg v.1),
        by simp, by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ d)],
        by simp, by simp only [CharP.cast_eq_zero]; positivity⟩, by simp⟩ (by simp)
    exact hS_lb.trans (Nat.cast_le.mpr hS_ind.card_le_indepNum)

/-- **Quantitative multicolour independence bound for trees.**
For `k, r ≥ 2`, `m ≥ 1`, `q = (k - 1) (r - 1)`, and any finite tree `T` of radius at most `r`,
there exists `b > 0` such that every finite `K_{k + 1}`-free `Fin m`-edge-coloured graph `(G, col)`
on at least `2` vertices avoiding monochromatic induced copies of `T` satisfies
`|V(G)| ^ (1 - b * (log_2 |V(G)|) ^ (-1 / q)) ≤ α(G)`. -/
theorem multicolour_indepNum_ge_rpow.{u, v} {W : Type u} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {k r m : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hrad : T.radius ≤ (r : ℕ∞)) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin m)),
        2 ≤ Fintype.card V → G.CliqueFree (k + 1) → col.IsMonochromaticIndFree T →
        (Fintype.card V : ℝ) ^
          (1 - b * (Real.logb 2 (Fintype.card V : ℝ)) ^ (-(((k - 1) * (r - 1) : ℕ) : ℝ)⁻¹)) ≤
          (G.indepNum : ℝ) := by
  classical
  obtain ⟨b, hb, hbound⟩ := multicolour_sparse_indepNum_ge.{u, v} hT hk hr hm hrad
  refine ⟨b, hb, fun {V} _ G col hV hcf hfree ↦ ?_⟩
  have hV_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  set L := Real.logb 2 (Fintype.card V : ℝ); set α := (((k - 1) * (r - 1) : ℕ) : ℝ)⁻¹
  have hL_pos : 0 < L := Real.logb_pos one_lt_two (by linarith)
  have h2L : (2 : ℝ) ^ L = Fintype.card V := Real.rpow_logb zero_lt_two (by norm_num) (by linarith)
  have hω : G.cliqueNum ≤ k := by
    by_contra hlt; push Not at hlt; obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, hts, hc⟩ := Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : k + 1 ≤ _)
    exact hcf t ⟨hs.isClique.subset (Finset.coe_subset.mpr hts), hc⟩
  rw [show (Fintype.card V : ℝ) ^ (1 - b * L ^ (-α)) =
      (2 : ℝ) ^ (-b * L ^ (1 - α)) * (Fintype.card V : ℝ) by
    conv_lhs => rw [← h2L]
    rw [← Real.rpow_mul (by norm_num), ← h2L, ← Real.rpow_add zero_lt_two]; congr 1
    rw [show L ^ (1 - α) = L * L ^ (-α) by rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_one]]
    ring]
  exact hbound (Fintype.card V : ℝ) hV_r G col hω
    (fun u ↦ by exact_mod_cast (G.degree_lt_card_verts u).le) hfree

/-- **Main multicolour near-linear stable-set theorem.**
For every finite forest `H`, all integers `k, t ≥ 1`, and every `ε > 0`, there exists `N₀ : ℕ`
such that every finite `K_{k + 1}`-free graph `G` with `N₀ ≤ |V(G)|` equipped with a
`Fin t`-edge-labeling avoiding monochromatic induced copies of `H` satisfies
`|V(G)| ^ (1 - ε) ≤ α(G)`. -/
theorem multicolour_indepNum_ge_one_sub_eps.{u, v} {W : Type u} [Finite W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
      N₀ ≤ Fintype.card V → G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H →
      (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ) := by
  classical
  obtain ⟨nT, T, hnT, hT, hHT⟩ := hH.exists_isTree_isIndContained_two_le
  set k' : ℕ := max k 2
  have hrad : T.radius ≤ (nT : ℕ∞) := by
    obtain ⟨ρ⟩ := hT.connected.nonempty
    refine (SimpleGraph.radius_le_eccent (G := T) (u := ρ)).trans (iSup_le fun v ↦ ?_)
    let p := hT.uniquePath ρ v
    have h1 : p.support.length ≤ nT := by
      simpa using (List.toFinset_card_of_nodup
        (hT.uniquePath_isPath ρ v).support_nodup).symm.trans_le (Finset.card_le_univ _)
    exact (edist_le p).trans (Nat.cast_le.mpr (by have := Walk.length_support p; omega))
  obtain ⟨b, hb, hbound⟩ := multicolour_indepNum_ge_rpow.{0, v} hT (le_max_right k 2) hnT ht hrad
  set q : ℕ := (k' - 1) * (nT - 1); have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  refine ⟨max 2 (Nat.ceil ((2 : ℝ) ^ ((b / ε) ^ q))), fun {V} _ G col hN₀ hcf hfree ↦ ?_⟩
  have hV2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hN₀
  have hV_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV2
  have hL_ge : (b / ε) ^ q ≤ Real.logb 2 (Fintype.card V : ℝ) := by
    simpa only [Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)] using
      Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hN₀))
  have hL_pos : 0 < Real.logb 2 (Fintype.card V : ℝ) := Real.logb_pos one_lt_two (by linarith)
  have hroot : b / ε ≤ (Real.logb 2 (Fintype.card V : ℝ)) ^ ((q : ℝ)⁻¹) := by
    simpa only [Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ b / ε) (by omega : q ≠ 0)]
      using Real.rpow_le_rpow (by positivity) hL_ge (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
  have herr : b * (Real.logb 2 (Fintype.card V : ℝ)) ^ (-(q : ℝ)⁻¹) ≤ ε := by
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    linarith [(div_le_iff₀ hε).mp hroot]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
    (hbound G col hV2 (hcf.mono (by omega)) (hfree.mono_right hHT))

/-- **Multiplicative-constant variant of `\label{multicolour}`.**
For every finite forest `H`, all integers `k, t ≥ 1`, and every `ε > 0`, there exists `C > 0`
such that every nonempty finite `K_{k + 1}`-free graph `G` with a `Fin t`-edge-labeling avoiding
monochromatic induced copies of `H` satisfies `C * |V(G)| ^ (1 - ε) ≤ α(G)`. -/
theorem multicolour_exists_pos_mul_rpow_le_indepNum.{u, v} {W : Type u} [Finite W]
    {H : SimpleGraph W} (hH : H.IsAcyclic) {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) (col : G.EdgeLabeling (Fin t)),
        G.CliqueFree (k + 1) → col.IsMonochromaticIndFree H →
        C * (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := multicolour_indepNum_ge_one_sub_eps.{u, v} hH hk ht hε
  let M : ℝ := max (N₀ : ℝ) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _; have hM_pos : 0 < M := by linarith
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun {V} _ _ G col hcf hfree ↦ ?_⟩
  by_cases hbig : N₀ ≤ Fintype.card V
  · exact ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM_ge1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (one_mul _)).trans
      (hN₀ G col hbig hcf hfree)
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hrpow_le : (Fintype.card V : ℝ) ^ (1 - ε) ≤ M :=
      ((Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans_eq (Real.rpow_one _)).trans
        ((by exact_mod_cast Nat.le_of_not_ge hbig : (Fintype.card V : ℝ) ≤ N₀).trans
          (le_max_left _ _))
    have hind1 : (1 : ℝ) ≤ (G.indepNum : ℝ) := by
      exact_mod_cast (by simpa using
        (by simp : G.IsIndepSet (({v₀} : Finset V) : Set V)).card_le_indepNum : 1 ≤ G.indepNum)
    exact ((mul_le_mul_of_nonneg_left hrpow_le (inv_pos.mpr hM_pos).le).trans_eq
      (inv_mul_cancel₀ hM_pos.ne')).trans hind1

end MulticolourMain

/-! ### 3. Tightness of `\label{multicolour}` for Finite Edge-Coloured Families -/

section MulticolourTightness

/-- An edge-coloured graph `(G, colG)` contains a **coloured induced copy** of `(H, colH)` if
there exists an induced embedding `f : H ↪g G` preserving every edge colour. -/
def HasColouredIndCopy {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (colG : G.EdgeLabeling κ) (colH : H.EdgeLabeling κ) : Prop :=
  ∃ f : H ↪g G, ∀ ⦃u v : W⦄ (h : H.Adj u v),
    colG.get (f u) (f v) (f.map_adj_iff.mpr h) = colH.get u v h

/-- Definitional expansion of `HasColouredIndCopy`. -/
theorem hasColouredIndCopy_def {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (colG : G.EdgeLabeling κ) (colH : H.EdgeLabeling κ) :
    HasColouredIndCopy colG colH =
      ∃ f : H ↪g G, ∀ ⦃u v : W⦄ (h : H.Adj u v),
        colG.get (f u) (f v) (f.map_adj_iff.mpr h) = colH.get u v h := by rfl

/-- Logical characterization of `HasColouredIndCopy`. -/
@[simp, grind =]
theorem hasColouredIndCopy_iff {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (colG : G.EdgeLabeling κ) (colH : H.EdgeLabeling κ) :
    HasColouredIndCopy colG colH ↔
      ∃ f : H ↪g G, ∀ ⦃u v : W⦄ (h : H.Adj u v),
        colG.get (f u) (f v) (f.map_adj_iff.mpr h) = colH.get u v h := Iff.rfl

/-- `(G, colG)` is **coloured induced-`(H, colH)`-free** if it contains no coloured induced copy of
`(H, colH)`. -/
def IsColouredIndFree {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (colG : G.EdgeLabeling κ) (colH : H.EdgeLabeling κ) : Prop :=
  ¬ HasColouredIndCopy colG colH

/-- Definitional expansion of `IsColouredIndFree`. -/
theorem isColouredIndFree_def {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (colG : G.EdgeLabeling κ) (colH : H.EdgeLabeling κ) :
    IsColouredIndFree colG colH = ¬ HasColouredIndCopy colG colH := by rfl

/-- Logical characterization of `IsColouredIndFree`. -/
@[simp, grind =]
theorem isColouredIndFree_iff {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (colG : G.EdgeLabeling κ) (colH : H.EdgeLabeling κ) :
    IsColouredIndFree colG colH ↔ ¬ HasColouredIndCopy colG colH := Iff.rfl

/-- An edge-labeling `colH` of `H` is **monochromatic of colour `a`** if every edge of `H` has
label `a`. -/
def IsMonochromaticColor {W κ : Type*} {H : SimpleGraph W} (colH : H.EdgeLabeling κ) (a : κ) :
    Prop :=
  ∀ ⦃u v : W⦄ (h : H.Adj u v), colH.get u v h = a

/-- Definitional expansion of `IsMonochromaticColor`. -/
theorem isMonochromaticColor_def {W κ : Type*} {H : SimpleGraph W}
    (colH : H.EdgeLabeling κ) (a : κ) :
    IsMonochromaticColor colH a = ∀ ⦃u v : W⦄ (h : H.Adj u v), colH.get u v h = a := by rfl

/-- Logical characterization of `IsMonochromaticColor`. -/
@[simp, grind =]
theorem isMonochromaticColor_iff {W κ : Type*} {H : SimpleGraph W}
    (colH : H.EdgeLabeling κ) (a : κ) :
    IsMonochromaticColor colH a ↔ ∀ ⦃u v : W⦄ (h : H.Adj u v), colH.get u v h = a := Iff.rfl

/-- For a monochromatic edge-labeling `colH` of colour `a`, coloured induced copies coincide with
monochromatic induced copies of colour `a`. -/
theorem hasColouredIndCopy_iff_hasMonochromaticIndCopy_of_isMonochromaticColor
    {V W κ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {colG : G.EdgeLabeling κ} {colH : H.EdgeLabeling κ} {a : κ}
    (hmono : IsMonochromaticColor colH a) :
    HasColouredIndCopy colG colH ↔ colG.HasMonochromaticIndCopy H a := by
  rw [hasColouredIndCopy_iff, EdgeLabeling.hasMonochromaticIndCopy_def]
  exact exists_congr fun f ↦
    forall₃_congr fun u v h ↦ by rw [(isMonochromaticColor_iff colH a).mp hmono h]

/-- **Tightness of `\label{multicolour}` for finite families of `t`-edge-coloured graphs.**
For `t ≥ 1` and any finite family `(W_j, H_j, colH_j)` (`j : Fin m`) of finite `Fin t`-edge-coloured
graphs, every `K_{k + 1}`-free `Fin t`-edge-coloured graph avoiding all `(H_j, colH_j)` as coloured
induced subgraphs has a near-linear stable set (`α(G) ≥ |V(G)| ^ (1 - ε)` for large `|V(G)|`) if
and only if for every colour `i : Fin t`, the family contains a forest `H_j` whose edges are all
coloured `i`. -/
theorem multicolour_near_linear_iff_forall_color_exists_forest {t m : ℕ} (ht : 1 ≤ t)
    {W : Fin m → Type*} [∀ j, Finite (W j)]
    (H : ∀ j, SimpleGraph (W j)) (colH : ∀ j, (H j).EdgeLabeling (Fin t)) :
    (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (colG : G.EdgeLabeling (Fin t)),
        N₀ ≤ n → G.CliqueFree (k + 1) →
        (∀ j : Fin m, IsColouredIndFree colG (colH j)) →
        (n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) ↔
    (∀ i : Fin t, ∃ j : Fin m, (H j).IsAcyclic ∧ IsMonochromaticColor (colH j) i) := by
  classical
  let : ∀ j, Fintype (W j) := fun j ↦ Fintype.ofFinite (W j)
  constructor
  · intro hall i; by_contra hno; push Not at hno
    let J : Type := {j : Fin m // IsMonochromaticColor (colH j) i}
    obtain ⟨ε, hε, hex⟩ :=
      exists_forall_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
        (fun j : J ↦ H j.1) (fun j hac ↦ hno j.1 hac j.2) (k := 2) le_rfl
    obtain ⟨N₀, hN₀⟩ := hall 2 (by omega) (ε / 2) (by linarith)
    obtain ⟨n, G, hn, hfreeJ, hcf, hind_le⟩ := hex (max N₀ 2)
    let colG : G.EdgeLabeling (Fin t) := fun _ ↦ i
    have hge := hN₀ n G colG ((le_max_left N₀ 2).trans hn) hcf
      fun j ⟨f, hf⟩ ↦ hfreeJ ⟨j, fun _ _ h ↦ (hf h).symm⟩ ⟨f⟩
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith [Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith : 1 - ε < 1 - ε / 2)]
  · intro hex k hk ε hε
    choose j_of h_ac h_mono using hex
    obtain ⟨nT, T, _, hT, hHT⟩ :=
      exists_isTree_forall_isIndContained_of_isAcyclic (fun i ↦ H (j_of i)) h_ac
    obtain ⟨N₀, hN₀⟩ := multicolour_indepNum_ge_one_sub_eps.{0, 0} hT.isAcyclic hk ht hε
    refine ⟨N₀, fun n G colG hn hcf hfree ↦ ?_⟩
    have hfreeT : colG.IsMonochromaticIndFree T := fun i hTi ↦
      hfree (j_of i) ((hasColouredIndCopy_iff_hasMonochromaticIndCopy_of_isMonochromaticColor
        (h_mono i)).mpr (hTi.mono_left (hHT i)))
    simpa only [Fintype.card_fin] using hN₀ G colG (by simpa using hn) hcf hfreeT

end MulticolourTightness

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `pathGraph 3` equipped with the alternating `Fin 2`-edge-labeling
(`{0, 1} ↦ 0`, `{1, 2} ↦ 1`) embeds as a coloured induced copy in `cycleFourAlternatingLabeling`
on `cycleGraph 4`. -/
theorem hasColouredIndCopy_cycleFourAlternatingLabeling_pathGraph_three :
    HasColouredIndCopy cycleFourAlternatingLabeling
      (EdgeLabeling.mk (G := pathGraph 3)
        (fun u v _ ↦ ⟨((u.1 + v.1) / 2) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
        (fun u v _ ↦ by simp [Nat.add_comm])) := by
  let f : pathGraph 3 ↪g cycleGraph 4 :=
    ⟨⟨Fin.castLE (by omega : 3 ≤ 4), Fin.castLE_injective _⟩, fun {u v} ↦ by
      fin_cases u <;> fin_cases v <;> decide⟩
  refine ⟨f, fun u v h ↦ ?_⟩
  rw [get_cycleFourAlternatingLabeling, EdgeLabeling.get_mk]; rfl

/-- Negative witness: `cycleFourAlternatingLabeling` on `cycleGraph 4` is coloured
induced-free of the monochromatic color-`0` `pathGraph 3`. -/
theorem isColouredIndFree_cycleFourAlternatingLabeling_const_pathGraph_three :
    IsColouredIndFree cycleFourAlternatingLabeling
      (EdgeLabeling.mk (G := pathGraph 3) (fun _ _ _ ↦ (0 : Fin 2)) (fun _ _ _ ↦ rfl)) := by
  rw [isColouredIndFree_iff,
    hasColouredIndCopy_iff_hasMonochromaticIndCopy_of_isMonochromaticColor (a := (0 : Fin 2))
      (fun _ _ _ ↦ by rw [EdgeLabeling.get_mk])]
  exact cycleFourAlternatingLabeling_isMonochromaticIndFree_pathGraph_three 0

end Witnesses

end Papers.arxiv_2409_09397
