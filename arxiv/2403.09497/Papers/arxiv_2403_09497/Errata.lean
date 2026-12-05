module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittoria Bonanzinga, Shalom Eliahou, "On
   the Gotzmann threshold of monomials", arXiv:2403.09497, https://arxiv.org/abs/2403.09497,
   DOI: https://doi.org/10.1007/s10801-025-01475-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09497.Defs

/-!
# Case-1 Erratum and Sharp Repair for `Proposition \ref{prop key}`

This module formalizes the counterexamples, universal disproof, sharp repair, and exact
characterization for `Proposition \ref{prop key}` in V. Bonanzinga and S. Eliahou,
*"On the Gotzmann threshold of monomials"* (`arXiv:2403.09497`).

The literal paper statement claims that whenever `u, v ∈ S_n` satisfy `x_n ∣ u`, `u < v`
(of equal degree), and `x_k ∣ μ_n(u, v)` for some `k ≤ n - 1`, there exists `u ≤ v' < v`
with `π_k(μ_n(u, v) / x_k) = π_k(μ_n(u, v'))`. This fails because steps after the last
`x_k`-step `u₁ → lexPred u₁` can cost variables `x_j` with `j < k` (for example, in `S_4`,
`x_3 x_4 → x_3^2 → x_2 x_4 → x_2 x_3 → x_2^2 → x_1 x_4 → x_1 x_3` has an `x_2`-step after
the final `x_3`-step).

## Main declarations

* `Papers.arxiv_2403_09497.exists_maximal_cost_step`,
  `Papers.arxiv_2403_09497.maximal_cost_step_unique`: existence and uniqueness of the maximal
  `x_k`-step `u₁ → lexPred u₁` along `[u, v)`.
* `Papers.arxiv_2403_09497.truncExp_eq_zero_iff`: coordinate characterization of vanishing
  truncated cost.
* `Papers.arxiv_2403_09497.propKey_repaired`,
  `Papers.arxiv_2403_09497.propKey_repaired_truncExp`: sharp repair holding whenever the tail
  cost `lexCost (lexPred u₁) v` vanishes at all indices `j ≤ k`.
* `Papers.arxiv_2403_09497.propKey_iff_tail_zero`,
  `Papers.arxiv_2403_09497.propKey_iff_exists_tail_zero`: exact iff characterization of when
  some `v' ∈ [u, v)` matches `π_k(μ_n(u, v) / x_k)`.
* `Papers.arxiv_2403_09497.propKey_counterexample`,
  `Papers.arxiv_2403_09497.propKey_counterexample_in_init`,
  `Papers.arxiv_2403_09497.propKey_not_forall`: explicit `Fin 4` counterexamples (both
  general and with `v (Fin.last 3) = 0`) and universal disproof.

## Source correspondence

* `main.tex`:
  * Proposition `\label{prop key}` (`lines 647–655`): literally refuted by
    `propKey_counterexample`, `propKey_counterexample_in_init`, and `propKey_not_forall`;
    sharply repaired by `propKey_repaired` and characterized by `propKey_iff_tail_zero`.

## Formalization Notes

* `main.tex:647–655` (`Proposition \ref{prop key}`): the proof invokes Lemma
  `\ref{interval monomials}` to conclude that after the maximal `x_k`-step `u₁ → u₂`, the
  remainder `μ_n(u₂, v)` involves only variables `x_j` with `j > k`. In reality, subsequent
  steps can involve `x_j` with `j < k`; the conclusion holds if and only if
  `∀ j < k, lexCost (lexPred u₁) v j = 0`.
-/

public section

namespace Papers.arxiv_2403_09497

open Finset MvPolynomial PaperLib.MvPolynomial

private lemma degree_eq_sum_univ_err {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma toLex_le_single_zero {n : ℕ} (v : Fin (n + 1) →₀ ℕ) :
    toLex v ≤ toLex (Finsupp.single (0 : Fin (n + 1)) v.degree) := by
  by_contra hlt
  rw [not_le, Finsupp.Lex.lt_iff] at hlt
  obtain ⟨i, hi_eq, hi_lt⟩ := hlt
  simp only [ofLex_toLex] at hi_eq hi_lt
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Finsupp.single_eq_same] at hi_lt
    have hle : v 0 ≤ v.degree := by
      rw [degree_eq_sum_univ_err]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
    omega
  · have h0_lt : 0 < i := Fin.pos_iff_ne_zero.mpr hi0
    have hv0 : v 0 = v.degree := by
      have := (hi_eq 0 h0_lt).symm
      simpa using this
    have hvi : 0 < v i := by
      rw [Finsupp.single_eq_of_ne hi0] at hi_lt
      exact hi_lt
    have hsum : v 0 + v i ≤ v.degree := by
      rw [degree_eq_sum_univ_err]
      have hsub : ({0, i} : Finset (Fin (n + 1))) ⊆ univ := subset_univ _
      have hle := sum_le_sum_of_subset (f := fun j ↦ v j) hsub
      rw [sum_pair hi0.symm] at hle
      exact hle
    omega

private lemma pos_of_lexCost_pos {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k) : 0 < k.val := by
  rw [lexCost_def, maxgenExp_apply, card_pos] at hk
  obtain ⟨w, hw⟩ := hk
  rw [mem_filter, mem_lexInterval] at hw
  rcases hw with ⟨⟨hw_deg, _, hw_v⟩, hw_lv⟩
  by_contra h0
  have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
  have hw_lv0 : lastVarIdx w = 0 := hw_lv.trans hk0
  have hw_single : w = Finsupp.single 0 w.degree := by
    have hw0 : w = Finsupp.single 0 (w 0) := by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · rw [Finsupp.single_eq_of_ne hi]
        exact apply_eq_zero_of_lastVarIdx_lt (hw_lv0 ▸ Fin.pos_iff_ne_zero.mpr hi)
    have hd : w.degree = w 0 := by conv_lhs => rw [hw0, Finsupp.degree_single]
    rwa [← hd] at hw0
  have hv_le : toLex v ≤ toLex w := by
    rw [hw_single, hw_deg, ← hdeg]
    exact toLex_le_single_zero v
  exact hw_v.not_ge hv_le

private lemma ne_single_zero_of_lastVarIdx_pos {n : ℕ} {w : Fin (n + 1) →₀ ℕ}
    (hw : 0 < (lastVarIdx w).val) : w ≠ Finsupp.single 0 w.degree := by
  intro h
  rcases Nat.eq_zero_or_pos w.degree with hd | hd
  · have hw0 : w = 0 := by simpa [hd] using h
    rw [hw0, lastVarIdx_zero] at hw
    simp at hw
  · rw [h, lastVarIdx_single 0 hd] at hw
    simp at hw

private lemma lexCost_decomp {n : ℕ} {u v u₁ : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k)
    (hu₁_deg : u₁.degree = u.degree) (hu_u₁ : toLex u ≤ toLex u₁)
    (hpred_v : toLex (lexPred u₁) ≤ toLex v) (hlv : lastVarIdx u₁ = k) :
    lexCost u v - Finsupp.single k 1 = lexCost u u₁ + lexCost (lexPred u₁) v := by
  have hk_pos : 0 < k.val := pos_of_lexCost_pos hdeg hk
  have hu₁_ne : u₁ ≠ Finsupp.single 0 u₁.degree :=
    ne_single_zero_of_lastVarIdx_pos (hlv ▸ hk_pos)
  have hu₁_pred : toLex u₁ ≤ toLex (lexPred u₁) := le_of_lt (lt_lexPred hu₁_ne)
  have hcost_eq :
      lexCost u v = lexCost u u₁ + Finsupp.single k 1 + lexCost (lexPred u₁) v := by
    rw [lexCost_add_of_le hu₁_deg.symm (hu₁_deg.trans hdeg.symm) hu_u₁
        (le_trans hu₁_pred hpred_v),
      lexCost_add_of_le (degree_lexPred u₁).symm
        ((degree_lexPred u₁).trans (hu₁_deg.trans hdeg.symm)) hu₁_pred hpred_v,
      lexCost_lexPred hu₁_ne, hlv, ← add_assoc]
  rw [hcost_eq]
  ext j
  simp only [Finsupp.tsub_apply, Finsupp.add_apply]
  omega

private lemma eq_of_truncExp_eq {n : ℕ} {k : Fin (n + 1)} {a b : Fin (n + 1) →₀ ℕ}
    (h : truncExp k.isLt a = truncExp k.isLt b) {j : Fin (n + 1)} (hj : j ≤ k) :
    a j = b j := by
  have hi := DFunLike.congr_fun h ⟨j.val, Nat.lt_succ_of_le hj⟩
  simpa [truncExp_apply] using hi

/-! ### 1. Maximal `x_k`-step and sharp repair of `prop key` -/

/-- Whenever variable `k` divides `lexCost u v`, there exists a lexicographically largest step
`u₁` in `lexInterval u v` with `lastVarIdx u₁ = k`, so that `lexCost (lexPred u₁) v` has
zero exponent at `k`. -/
theorem exists_maximal_cost_step {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k) :
    ∃ u₁ : Fin (n + 1) →₀ ℕ,
      u₁.degree = u.degree ∧ toLex u ≤ toLex u₁ ∧ toLex (lexPred u₁) ≤ toLex v ∧
        lastVarIdx u₁ = k ∧ (lexCost (lexPred u₁) v) k = 0 := by
  classical
  let S : Finset (Fin (n + 1) →₀ ℕ) := {w ∈ lexInterval u v | lastVarIdx w = k}
  have hS : S.Nonempty := by
    rw [lexCost_def, maxgenExp_apply] at hk
    exact card_pos.mp hk
  let u₁ : Fin (n + 1) →₀ ℕ := ofLex ((S.image toLex).max' (image_nonempty.mpr hS))
  have hu₁_mem : u₁ ∈ S := by
    have hm := max'_mem (S.image toLex) (image_nonempty.mpr hS)
    rcases mem_image.mp hm with ⟨w, hw, hw_eq⟩
    have hwu : w = u₁ := ofLex.injective hw_eq
    rwa [← hwu]
  have hu₁_int : u₁ ∈ lexInterval u v := (mem_filter.mp hu₁_mem).1
  have hu₁_lv : lastVarIdx u₁ = k := (mem_filter.mp hu₁_mem).2
  obtain ⟨hu₁_deg, hu_u₁, hu₁_v⟩ := mem_lexInterval.mp hu₁_int
  have hpred_v : toLex (lexPred u₁) ≤ toLex v :=
    lexPred_le_of_lt (hdeg.trans hu₁_deg.symm) hu₁_v
  have hk_pos : 0 < k.val := pos_of_lexCost_pos hdeg hk
  have hu₁_ne : u₁ ≠ Finsupp.single 0 u₁.degree :=
    ne_single_zero_of_lastVarIdx_pos (hu₁_lv ▸ hk_pos)
  have hu₁_lt_pred : toLex u₁ < toLex (lexPred u₁) := lt_lexPred hu₁_ne
  refine ⟨u₁, hu₁_deg, hu_u₁, hpred_v, hu₁_lv, ?_⟩
  by_contra hne
  have hpos : 0 < (lexCost (lexPred u₁) v) k := Nat.pos_of_ne_zero hne
  rw [lexCost_def, maxgenExp_apply, card_pos] at hpos
  obtain ⟨w, hw⟩ := hpos
  rw [mem_filter, mem_lexInterval] at hw
  rcases hw with ⟨⟨hw_deg, hpred_w, hw_v⟩, hw_lv⟩
  have hw_mem : w ∈ S := mem_filter.mpr
    ⟨mem_lexInterval.mpr ⟨hw_deg.trans ((degree_lexPred u₁).trans hu₁_deg),
      le_trans hu_u₁ (le_trans (le_of_lt hu₁_lt_pred) hpred_w), hw_v⟩, hw_lv⟩
  have hw_le : toLex w ≤ toLex u₁ :=
    le_max' (S.image toLex) (toLex w) (mem_image_of_mem toLex hw_mem)
  exact (lt_of_lt_of_le hu₁_lt_pred hpred_w).not_ge hw_le

/-- The maximal `x_k`-step along `lexInterval u v` is unique. -/
theorem maximal_cost_step_unique {n : ℕ} {u v u₁ u₂ : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k)
    (hu₁_deg : u₁.degree = u.degree) (hu₁_pred : toLex (lexPred u₁) ≤ toLex v)
    (hlv₁ : lastVarIdx u₁ = k) (hmax₁ : (lexCost (lexPred u₁) v) k = 0)
    (hu₂_deg : u₂.degree = u.degree) (hu₂_pred : toLex (lexPred u₂) ≤ toLex v)
    (hlv₂ : lastVarIdx u₂ = k) (hmax₂ : (lexCost (lexPred u₂) v) k = 0) :
    u₁ = u₂ := by
  have hk_pos : 0 < k.val := pos_of_lexCost_pos hdeg hk
  have hu₁_lt : toLex u₁ < toLex (lexPred u₁) :=
    lt_lexPred (ne_single_zero_of_lastVarIdx_pos (hlv₁ ▸ hk_pos))
  have hu₂_lt : toLex u₂ < toLex (lexPred u₂) :=
    lt_lexPred (ne_single_zero_of_lastVarIdx_pos (hlv₂ ▸ hk_pos))
  have hu₁_v : toLex u₁ < toLex v := lt_of_lt_of_le hu₁_lt hu₁_pred
  have hu₂_v : toLex u₂ < toLex v := lt_of_lt_of_le hu₂_lt hu₂_pred
  rcases lt_trichotomy (toLex u₁) (toLex u₂) with hlt | heq | hgt
  · have hmem : u₂ ∈ lexInterval (lexPred u₁) v :=
      mem_lexInterval.mpr ⟨hu₂_deg.trans (hu₁_deg.symm.trans (degree_lexPred u₁).symm),
        lexPred_le_of_lt (hu₂_deg.trans hu₁_deg.symm) hlt, hu₂_v⟩
    have hpos : 0 < (lexCost (lexPred u₁) v) k := by
      rw [lexCost_def, maxgenExp_apply, card_pos]
      exact ⟨u₂, mem_filter.mpr ⟨hmem, hlv₂⟩⟩
    omega
  · exact ofLex.injective heq
  · have hmem : u₁ ∈ lexInterval (lexPred u₂) v :=
      mem_lexInterval.mpr ⟨hu₁_deg.trans (hu₂_deg.symm.trans (degree_lexPred u₂).symm),
        lexPred_le_of_lt (hu₁_deg.trans hu₂_deg.symm) hgt, hu₁_v⟩
    have hpos : 0 < (lexCost (lexPred u₂) v) k := by
      rw [lexCost_def, maxgenExp_apply, card_pos]
      exact ⟨u₁, mem_filter.mpr ⟨hmem, hlv₁⟩⟩
    omega

/-- A truncated exponent vector vanishes iff all coordinates up to `k` vanish. -/
theorem truncExp_eq_zero_iff {n : ℕ} (k : Fin (n + 1)) (c : Fin (n + 1) →₀ ℕ) :
    truncExp k.isLt c = 0 ↔ ∀ j : Fin (n + 1), j ≤ k → c j = 0 := by
  constructor
  · intro h j hj
    have hi := DFunLike.congr_fun h ⟨j.val, Nat.lt_succ_of_le hj⟩
    simpa [truncExp_apply] using hi
  · intro h
    ext i
    simp only [truncExp_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact h (Fin.castLE k.isLt i) (Fin.le_def.mpr (Nat.lt_succ_iff.mp i.isLt))

/-- Sharp repair of the cost-splitting property: for any `x_k`-step `u₁ → lexPred u₁` along
`[u, v]` whose remaining tail cost vanishes at all indices `j ≤ k`, `u₁` satisfies
`u ≤ u₁ < v` and matches `truncExp k.isLt (lexCost u v - Finsupp.single k 1)`. -/
theorem propKey_repaired {n : ℕ} {u v u₁ : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k)
    (hu₁_deg : u₁.degree = u.degree) (hu_u₁ : toLex u ≤ toLex u₁)
    (hpred_v : toLex (lexPred u₁) ≤ toLex v) (hlv : lastVarIdx u₁ = k)
    (htail : ∀ j : Fin (n + 1), j ≤ k → (lexCost (lexPred u₁) v) j = 0) :
    toLex u ≤ toLex u₁ ∧ toLex u₁ < toLex v ∧
      truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
        truncExp k.isLt (lexCost u u₁) := by
  have hk_pos : 0 < k.val := pos_of_lexCost_pos hdeg hk
  have hu₁_lt_pred : toLex u₁ < toLex (lexPred u₁) :=
    lt_lexPred (ne_single_zero_of_lastVarIdx_pos (hlv ▸ hk_pos))
  refine ⟨hu_u₁, lt_of_lt_of_le hu₁_lt_pred hpred_v, ?_⟩
  rw [lexCost_decomp hdeg hk hu₁_deg hu_u₁ hpred_v hlv, truncExp_add,
    (truncExp_eq_zero_iff k (lexCost (lexPred u₁) v)).mpr htail, add_zero]

/-- Equivalent form of `propKey_repaired` phrased using `truncExp k.isLt (lexCost (lexPred u₁) v)
= 0`. -/
theorem propKey_repaired_truncExp {n : ℕ} {u v u₁ : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k)
    (hu₁_deg : u₁.degree = u.degree) (hu_u₁ : toLex u ≤ toLex u₁)
    (hpred_v : toLex (lexPred u₁) ≤ toLex v) (hlv : lastVarIdx u₁ = k)
    (htail : truncExp k.isLt (lexCost (lexPred u₁) v) = 0) :
    toLex u ≤ toLex u₁ ∧ toLex u₁ < toLex v ∧
      truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
        truncExp k.isLt (lexCost u u₁) :=
  propKey_repaired hdeg hk hu₁_deg hu_u₁ hpred_v hlv
    ((truncExp_eq_zero_iff k (lexCost (lexPred u₁) v)).mp htail)

/-- Exact characterization of when a truncated-cost witness exists: there exists `v' ∈ [u, v)`
matching `truncExp k.isLt (lexCost u v - Finsupp.single k 1)` iff for the maximal `x_k`-step
`u₁ → lexPred u₁`, the tail cost `lexCost (lexPred u₁) v` vanishes at every index `j < k`. -/
theorem propKey_iff_tail_zero {n : ℕ} {u v u₁ : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k)
    (hu₁_deg : u₁.degree = u.degree) (hu_u₁ : toLex u ≤ toLex u₁)
    (hpred_v : toLex (lexPred u₁) ≤ toLex v) (hlv : lastVarIdx u₁ = k)
    (hmax : (lexCost (lexPred u₁) v) k = 0) :
    (∃ v' : Fin (n + 1) →₀ ℕ,
      v'.degree = u.degree ∧ toLex u ≤ toLex v' ∧ toLex v' < toLex v ∧
      truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
        truncExp k.isLt (lexCost u v')) ↔
    (∀ j : Fin (n + 1), j < k → (lexCost (lexPred u₁) v) j = 0) := by
  have hdec := lexCost_decomp hdeg hk hu₁_deg hu_u₁ hpred_v hlv
  constructor
  · rintro ⟨v', hv'_deg, hu_v', hv'_v, htrunc⟩ j hj
    rcases le_or_gt (toLex v') (toLex u₁) with hv'_u₁ | hu₁_v'
    · have hj_eq := eq_of_truncExp_eq htrunc hj.le
      rw [hdec, Finsupp.add_apply] at hj_eq
      have hcost_u₁ : lexCost u u₁ = lexCost u v' + lexCost v' u₁ :=
        lexCost_add_of_le hv'_deg.symm (hv'_deg.trans hu₁_deg.symm) hu_v' hv'_u₁
      have hj_le : (lexCost u v') j ≤ (lexCost u u₁) j := by
        rw [hcost_u₁, Finsupp.add_apply]; exact Nat.le_add_right _ _
      omega
    · have hk_eq := eq_of_truncExp_eq htrunc le_rfl
      rw [hdec, Finsupp.add_apply, hmax, add_zero] at hk_eq
      have hk_pos : 0 < k.val := pos_of_lexCost_pos hdeg hk
      have hu₁_ne : u₁ ≠ Finsupp.single 0 u₁.degree :=
        ne_single_zero_of_lastVarIdx_pos (hlv ▸ hk_pos)
      have hu₁_pred : toLex u₁ ≤ toLex (lexPred u₁) := le_of_lt (lt_lexPred hu₁_ne)
      have hpred_v' : toLex (lexPred u₁) ≤ toLex v' :=
        lexPred_le_of_lt (hv'_deg.trans hu₁_deg.symm) hu₁_v'
      have hcost_v' :
          lexCost u v' = lexCost u u₁ + Finsupp.single k 1 + lexCost (lexPred u₁) v' := by
        rw [lexCost_add_of_le hu₁_deg.symm (hu₁_deg.trans hv'_deg.symm) hu_u₁
            (le_trans hu₁_pred hpred_v'),
          lexCost_add_of_le (degree_lexPred u₁).symm
            ((degree_lexPred u₁).trans (hu₁_deg.trans hv'_deg.symm)) hu₁_pred hpred_v',
          lexCost_lexPred hu₁_ne, hlv, ← add_assoc]
      rw [hcost_v', Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hk_eq
      omega
  · intro hlt_zero
    have htail : ∀ j : Fin (n + 1), j ≤ k → (lexCost (lexPred u₁) v) j = 0 := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj_lt | rfl
      · exact hlt_zero j hj_lt
      · exact hmax
    obtain ⟨_, hu₁_v, htrunc⟩ := propKey_repaired hdeg hk hu₁_deg hu_u₁ hpred_v hlv htail
    exact ⟨u₁, hu₁_deg, hu_u₁, hu₁_v, htrunc⟩

/-- Existential form of `propKey_iff_tail_zero`: a witness `v'` exists iff some `x_k`-step
`u₁ → lexPred u₁` along `[u, v]` has vanishing tail cost on all `j ≤ k`. -/
theorem propKey_iff_exists_tail_zero {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hdeg : v.degree = u.degree) (hk : 0 < lexCost u v k) :
    (∃ v' : Fin (n + 1) →₀ ℕ,
      v'.degree = u.degree ∧ toLex u ≤ toLex v' ∧ toLex v' < toLex v ∧
      truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
        truncExp k.isLt (lexCost u v')) ↔
    (∃ u₁ : Fin (n + 1) →₀ ℕ,
      u₁.degree = u.degree ∧ toLex u ≤ toLex u₁ ∧ toLex (lexPred u₁) ≤ toLex v ∧
      lastVarIdx u₁ = k ∧ ∀ j : Fin (n + 1), j ≤ k → (lexCost (lexPred u₁) v) j = 0) := by
  obtain ⟨u₁, hu₁_deg, hu_u₁, hpred_v, hlv, hmax⟩ := exists_maximal_cost_step hdeg hk
  rw [propKey_iff_tail_zero hdeg hk hu₁_deg hu_u₁ hpred_v hlv hmax]
  constructor
  · intro hlt
    refine ⟨u₁, hu₁_deg, hu_u₁, hpred_v, hlv, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · exact hlt j hj_lt
    · exact hmax
  · rintro ⟨w, hw_deg, _, hw_pred, hw_lv, hw_tail⟩ j hj
    rw [maximal_cost_step_unique hdeg hk hu₁_deg hpred_v hlv hmax
      hw_deg hw_pred hw_lv (hw_tail k le_rfl)]
    exact hw_tail j hj.le

/-! ### 2. Concrete four-variable counterexamples and universal disproof -/

private noncomputable def ceU : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
private noncomputable def ceE1 : Fin 4 →₀ ℕ := Finsupp.single 2 2
private noncomputable def ceE2 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
private noncomputable def ceE3 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
private noncomputable def ceE4 : Fin 4 →₀ ℕ := Finsupp.single 1 2
private noncomputable def ceV1 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1
private noncomputable def ceV2 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1

private lemma lastVarIdx_add_single_of_lt {n : ℕ} {a b : Fin (n + 1)} (hab : a < b) :
    lastVarIdx (Finsupp.single a 1 + Finsupp.single b 1) = b := by
  refine le_antisymm ?_ (le_lastVarIdx_of_apply_pos (by simp))
  by_contra hlt; rw [not_le] at hlt
  have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 b; simp at this
  have hpos := apply_lastVarIdx_pos hne
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (lt_trans hab hlt).ne',
    Finsupp.single_eq_of_ne hlt.ne'] at hpos
  simp at hpos

private lemma ce_degrees :
    ceU.degree = 2 ∧ ceE1.degree = 2 ∧ ceE2.degree = 2 ∧ ceE3.degree = 2 ∧
      ceE4.degree = 2 ∧ ceV1.degree = 2 ∧ ceV2.degree = 2 := by
  simp only [ceU, ceE1, ceE2, ceE3, ceE4, ceV1, ceV2, map_add, Finsupp.degree_single]
  decide

private lemma ce_lastVarIdx :
    lastVarIdx ceU = 3 ∧ lastVarIdx ceE1 = 2 ∧ lastVarIdx ceE2 = 3 ∧
      lastVarIdx ceE3 = 2 ∧ lastVarIdx ceE4 = 1 ∧ lastVarIdx ceV1 = 3 := by
  refine ⟨lastVarIdx_add_single_of_lt (by decide), by simp [ceE1],
    lastVarIdx_add_single_of_lt (by decide), lastVarIdx_add_single_of_lt (by decide),
    by simp [ceE4], lastVarIdx_add_single_of_lt (by decide)⟩

private lemma ce_lexPred :
    lexPred ceU = ceE1 ∧ lexPred ceE1 = ceE2 ∧ lexPred ceE2 = ceE3 ∧
      lexPred ceE3 = ceE4 ∧ lexPred ceE4 = ceV1 ∧ lexPred ceV1 = ceV2 := by
  obtain ⟨hlv0, hlv1, hlv2, hlv3, hlv4, hlv5⟩ := ce_lastVarIdx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first
        | (rw [lexPred_eq (by rw [hlv0]; decide), hlv0])
        | (rw [lexPred_eq (by rw [hlv1]; decide), hlv1])
        | (rw [lexPred_eq (by rw [hlv2]; decide), hlv2])
        | (rw [lexPred_eq (by rw [hlv3]; decide), hlv3])
        | (rw [lexPred_eq (by rw [hlv4]; decide), hlv4])
        | (rw [lexPred_eq (by rw [hlv5]; decide), hlv5])
      ext i; fin_cases i <;> simp [ceU, ceE1, ceE2, ceE3, ceE4, ceV1, ceV2]

private lemma ce_chain_lt :
    toLex ceU < toLex ceE1 ∧ toLex ceE1 < toLex ceE2 ∧ toLex ceE2 < toLex ceE3 ∧
      toLex ceE3 < toLex ceE4 ∧ toLex ceE4 < toLex ceV1 ∧ toLex ceV1 < toLex ceV2 := by
  obtain ⟨hlv0, hlv1, hlv2, hlv3, hlv4, hlv5⟩ := ce_lastVarIdx
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := ce_lexPred
  exact ⟨hp0 ▸ lt_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv0]; decide)),
    hp1 ▸ lt_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv1]; decide)),
    hp2 ▸ lt_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv2]; decide)),
    hp3 ▸ lt_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv3]; decide)),
    hp4 ▸ lt_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv4]; decide)),
    hp5 ▸ lt_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv5]; decide))⟩

private lemma ce_costs :
    lexCost ceU ceV1 =
      Finsupp.single 3 1 + Finsupp.single 2 1 + Finsupp.single 3 1 +
        Finsupp.single 2 1 + Finsupp.single 1 1 ∧
    lexCost ceE4 ceV1 = Finsupp.single 1 1 ∧
    lexCost ceE4 ceV2 = Finsupp.single 1 1 + Finsupp.single 3 1 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩ := ce_degrees
  obtain ⟨hlv0, hlv1, hlv2, hlv3, hlv4, hlv5⟩ := ce_lastVarIdx
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := ce_lexPred
  obtain ⟨hlt0, hlt1, hlt2, hlt3, hlt4, hlt5⟩ := ce_chain_lt
  have hc0 : lexCost ceU ceE1 = Finsupp.single 3 1 := by
    rw [← hp0, lexCost_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv0]; decide)), hlv0]
  have hc1 : lexCost ceE1 ceE2 = Finsupp.single 2 1 := by
    rw [← hp1, lexCost_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv1]; decide)), hlv1]
  have hc2 : lexCost ceE2 ceE3 = Finsupp.single 3 1 := by
    rw [← hp2, lexCost_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv2]; decide)), hlv2]
  have hc3 : lexCost ceE3 ceE4 = Finsupp.single 2 1 := by
    rw [← hp3, lexCost_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv3]; decide)), hlv3]
  have hc4 : lexCost ceE4 ceV1 = Finsupp.single 1 1 := by
    rw [← hp4, lexCost_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv4]; decide)), hlv4]
  have hc5 : lexCost ceV1 ceV2 = Finsupp.single 3 1 := by
    rw [← hp5, lexCost_lexPred (ne_single_zero_of_lastVarIdx_pos (by rw [hlv5]; decide)), hlv5]
  refine ⟨?_, hc4, ?_⟩
  · have h12 : toLex ceU ≤ toLex ceE2 := le_of_lt (lt_trans hlt0 hlt1)
    have h23 : toLex ceU ≤ toLex ceE3 := le_of_lt (lt_trans (lt_trans hlt0 hlt1) hlt2)
    have h34 : toLex ceU ≤ toLex ceE4 :=
      le_of_lt (lt_trans (lt_trans (lt_trans hlt0 hlt1) hlt2) hlt3)
    rw [lexCost_add_of_le (hd0.trans hd4.symm) (hd4.trans hd5.symm) h34 (le_of_lt hlt4),
      lexCost_add_of_le (hd0.trans hd3.symm) (hd3.trans hd4.symm) h23 (le_of_lt hlt3),
      lexCost_add_of_le (hd0.trans hd2.symm) (hd2.trans hd3.symm) h12 (le_of_lt hlt2),
      lexCost_add_of_le (hd0.trans hd1.symm) (hd1.trans hd2.symm)
        (le_of_lt hlt0) (le_of_lt hlt1), hc0, hc1, hc2, hc3, hc4]
  · rw [lexCost_add_of_le (hd4.trans hd5.symm) (hd5.trans hd6.symm)
      (le_of_lt hlt4) (le_of_lt hlt5), hc4, hc5]

/-- Explicit counterexample to the literal cost-splitting property: `u = x_3 x_4`,
`v = x_1 x_4`, and `k = x_3` satisfy every hypothesis while no `v' ∈ [u, v)` matches the
truncated quotient cost `truncExp k.isLt (lexCost u v - Finsupp.single k 1)`. -/
theorem propKey_counterexample :
    let u : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
    let v : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1
    let k : Fin 4 := 2
    0 < k.val ∧ k < Fin.last 3 ∧ 0 < u (Fin.last 3) ∧
      v.degree = u.degree ∧ toLex u < toLex v ∧ 0 < lexCost u v k ∧
      ¬ ∃ v' : Fin 4 →₀ ℕ,
        v'.degree = u.degree ∧ toLex u ≤ toLex v' ∧ toLex v' < toLex v ∧
        truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
          truncExp k.isLt (lexCost u v') := by
  dsimp only
  rw [show (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1) = ceU from rfl,
    show (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1) = ceV1 from rfl]
  obtain ⟨hd0, _, _, hd3, _, hd5, _⟩ := ce_degrees
  obtain ⟨_, _, _, hlv3, _, _⟩ := ce_lastVarIdx
  obtain ⟨_, _, _, hp3, _, _⟩ := ce_lexPred
  obtain ⟨hlt0, hlt1, hlt2, hlt3, hlt4, _⟩ := ce_chain_lt
  obtain ⟨hcost_u_v1, hcost_4_v1, _⟩ := ce_costs
  have hlt_u_v1 : toLex ceU < toLex ceV1 :=
    lt_trans (lt_trans (lt_trans (lt_trans hlt0 hlt1) hlt2) hlt3) hlt4
  have hle_u_e3 : toLex ceU ≤ toLex ceE3 := le_of_lt (lt_trans (lt_trans hlt0 hlt1) hlt2)
  have hk_pos : 0 < lexCost ceU ceV1 2 := by rw [hcost_u_v1]; simp
  have hmax : (lexCost (lexPred ceE3) ceV1) 2 = 0 := by rw [hp3, hcost_4_v1]; simp
  refine ⟨by decide, by decide, by simp [ceU], hd5.trans hd0.symm, hlt_u_v1, hk_pos, ?_⟩
  rw [propKey_iff_tail_zero (hd5.trans hd0.symm) hk_pos (hd3.trans hd0.symm) hle_u_e3
    (by rw [hp3]; exact le_of_lt hlt4) hlv3 hmax]
  intro hzero
  have h1 := hzero 1 (by decide)
  rw [hp3, hcost_4_v1] at h1
  simp at h1

/-- Counterexample to the literal cost-splitting property even when `v (Fin.last 3) = 0`:
`u = x_3 x_4`, `v = x_1 x_3`, and `k = x_3`. -/
theorem propKey_counterexample_in_init :
    let u : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
    let v : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
    let k : Fin 4 := 2
    0 < k.val ∧ k < Fin.last 3 ∧ 0 < u (Fin.last 3) ∧ v (Fin.last 3) = 0 ∧
      v.degree = u.degree ∧ toLex u < toLex v ∧ 0 < lexCost u v k ∧
      ¬ ∃ v' : Fin 4 →₀ ℕ,
        v'.degree = u.degree ∧ toLex u ≤ toLex v' ∧ toLex v' < toLex v ∧
        truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
          truncExp k.isLt (lexCost u v') := by
  dsimp only
  rw [show (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1) = ceU from rfl,
    show (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1) = ceV2 from rfl]
  obtain ⟨hd0, _, _, hd3, _, hd5, hd6⟩ := ce_degrees
  obtain ⟨_, _, _, hlv3, _, _⟩ := ce_lastVarIdx
  obtain ⟨_, _, _, hp3, _, _⟩ := ce_lexPred
  obtain ⟨hlt0, hlt1, hlt2, hlt3, hlt4, hlt5⟩ := ce_chain_lt
  obtain ⟨hcost_u_v1, _, hcost_4_v2⟩ := ce_costs
  have hlt_u_v1 : toLex ceU < toLex ceV1 :=
    lt_trans (lt_trans (lt_trans (lt_trans hlt0 hlt1) hlt2) hlt3) hlt4
  have hlt_u_v2 : toLex ceU < toLex ceV2 := lt_trans hlt_u_v1 hlt5
  have hle_u_e3 : toLex ceU ≤ toLex ceE3 := le_of_lt (lt_trans (lt_trans hlt0 hlt1) hlt2)
  have hk_pos : 0 < lexCost ceU ceV2 2 := by
    rw [lexCost_add_of_le (hd0.trans hd5.symm) (hd5.trans hd6.symm)
      (le_of_lt hlt_u_v1) (le_of_lt hlt5), hcost_u_v1]
    simp
  have hmax : (lexCost (lexPred ceE3) ceV2) 2 = 0 := by rw [hp3, hcost_4_v2]; simp
  refine ⟨by decide, by decide, by simp [ceU], by simp [ceV2],
    hd6.trans hd0.symm, hlt_u_v2, hk_pos, ?_⟩
  rw [propKey_iff_tail_zero (hd6.trans hd0.symm) hk_pos (hd3.trans hd0.symm) hle_u_e3
    (by rw [hp3]; exact le_of_lt (lt_trans hlt4 hlt5)) hlv3 hmax]
  intro hzero
  have h1 := hzero 1 (by decide)
  rw [hp3, hcost_4_v2] at h1
  simp at h1

/-- Universal disproof of the literal cost-splitting property. -/
theorem propKey_not_forall :
    ¬ ∀ (n : ℕ) (k : Fin (n + 1)) (u v : Fin (n + 1) →₀ ℕ),
      0 < k.val → k < Fin.last n → 0 < u (Fin.last n) →
      v.degree = u.degree → toLex u < toLex v → 0 < lexCost u v k →
      ∃ v' : Fin (n + 1) →₀ ℕ,
        v'.degree = u.degree ∧ toLex u ≤ toLex v' ∧ toLex v' < toLex v ∧
        truncExp k.isLt (lexCost u v - Finsupp.single k 1) =
          truncExp k.isLt (lexCost u v') := by
  intro h
  rcases propKey_counterexample with ⟨hk0, hk3, hu3, hdeg, huv, hcost, hno⟩
  exact hno (h 3 2 _ _ hk0 hk3 hu3 hdeg huv hcost)

end Papers.arxiv_2403_09497
