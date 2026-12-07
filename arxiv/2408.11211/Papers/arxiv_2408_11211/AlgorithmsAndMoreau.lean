module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "Approximation
   of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network", arXiv:2408.11211
   (v1), https://arxiv.org/abs/2408.11211v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11211.Defs

import Papers.arxiv_2408_11211.PsiProperties
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort

/-!
# Exact Algorithms, Threshold Equivalence, and Moreau Decomposition

Formalizes Section 3 and Appendices B–C of `arXiv:2408.11211v1`:
1. Exactness of Algorithm 1: `algBaseMinTau_eq_optTau`,
   `algBaseMin_eq_proxLinfty`, `algBaseMin_isProxLinfty`.
2. Lemma C.1 and Theorem 3.2: `lem_repeat_t`,
   `thm_same_t`, `algBaseMinTau_eq_algSimplexTau`.
3. Algorithm 2 and Moreau decompositions:
   `algSimplexProj_eq_simplexProj`, `proxLinfty_eq_moreau_simplex`,
   `l1BallProj_eq_condat`, `proxLinfty_eq_sub_l1BallProj`, `simplexProj_unit_sum_eq_one`,
   `optTau_eq_mul_algSimplexTau_unit`, `proxLinfty_eq_moreau_l1Ball`.
4. Exactness of Algorithm 5 (`main.tex:652–690`, Appendix B): `algDivideConquerTau_eq_optTau`,
   `algDivideConquer_eq_proxLinfty`, `algDivideConquer_isProxLinfty`.
-/

public section

namespace Papers.arxiv_2408_11211

section SortedMagnitudeAndActiveSet

variable {m : ℕ}

private lemma list_ofFn_sortedAbs_eq (x : EuclideanSpace ℝ (Fin m)) :
    List.ofFn (fun i : Fin m ↦ sortedAbs x i) = sortedAbsList x := by
  apply List.ext_getElem (by simp); intro n _ _; simp [sortedAbs_def]

private lemma pos_dim_of_lt_l1Norm {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) : 0 < m := by
  by_contra hm; have hm' : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm'; have hx0 : x = 0 := Subsingleton.elim _ _; rw [hx0, l1Norm_zero] at hx; linarith

private lemma exists_max_abs (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ k₀ : Fin m, linftyNorm x ≤ |x k₀| := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : Fin m ↦ |x k|)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact ⟨k₀, (linftyNorm_le_iff (abs_nonneg _)).mpr fun k ↦ hk₀ k (Finset.mem_univ k)⟩

private lemma pos_card_activeSet_optTau {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    1 ≤ (activeSet x (optTau α x)).card := by
  obtain ⟨_, htau1, _⟩ := hasDerivAt_psi_optTau_eq_zero hα hx
  obtain ⟨k₀, hk₀⟩ := exists_max_abs (pos_dim_of_lt_l1Norm hα hx) x
  exact Finset.card_pos.mpr ⟨k₀, mem_activeSet_iff.mpr (htau1.trans hk₀)⟩

private lemma list_ofFn_filter_card_sum (p : ℝ → Bool) :
    ∀ {n : ℕ} (f : Fin n → ℝ),
      ((List.ofFn f).filter p).length = (Finset.univ.filter fun k : Fin n ↦ p (f k) = true).card ∧
      ((List.ofFn f).filter p).sum =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p (f k) = true), f k
  | 0, _ => by simp
  | n + 1, f => by
    obtain ⟨ihc, ihs⟩ := list_ofFn_filter_card_sum p (fun i : Fin n ↦ f i.succ)
    rw [List.ofFn_succ, List.filter_cons, Finset.sum_filter, Fin.sum_univ_succ]
    rw [← Finset.sum_filter]
    let P : Fin (n + 1) → Prop := fun k ↦ p (f k) = true
    have hbij : ∀ (Q : Fin (n + 1) → Prop) [DecidablePred Q], ¬ Q 0 →
        (Finset.univ.filter Q).card = (Finset.univ.filter fun i : Fin n ↦ Q i.succ).card := by
      intro Q _ h0
      refine Finset.card_bij
        (fun i hi ↦ i.pred (by rintro rfl; exact h0 (Finset.mem_filter.mp hi).2))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hQ := (Finset.mem_filter.mp hi).2; simpa using hQ⟩)
        (fun a ha b hb h ↦ by
          have h1 := Fin.succ_pred a (by rintro rfl; exact h0 (Finset.mem_filter.mp ha).2)
          have h2 := Fin.succ_pred b (by rintro rfl; exact h0 (Finset.mem_filter.mp hb).2)
          exact h1.symm.trans ((congrArg Fin.succ h).trans h2))
        (fun j hj ↦ ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hj).2⟩, Fin.pred_succ j⟩)
    cases hp : p (f 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ⟨ihc.trans (hbij P (by simp [P, hp])).symm, ihs⟩
    · have hins : Finset.univ.filter P =
          insert 0 (Finset.univ.filter fun k : Fin (n + 1) ↦ k ≠ 0 ∧ P k) := by
        ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;> simp [P, hp]
      have hcard_ins := congrArg Finset.card hins
      rw [Finset.card_insert_of_notMem (by simp)] at hcard_ins
      have hbij2 : (Finset.univ.filter fun k : Fin (n + 1) ↦ k ≠ 0 ∧ P k).card =
          (Finset.univ.filter fun i : Fin n ↦ P i.succ).card :=
        (hbij (fun k ↦ k ≠ 0 ∧ P k) (by simp)).trans (by simp)
      simp only [↓reduceIte, List.length_cons, List.sum_cons]
      exact ⟨by rw [ihc, add_comm, ← hbij2, hcard_ins, add_comm], by rw [ihs]⟩

private lemma sortedAbsExt_zero_eq_linftyNorm {x : EuclideanSpace ℝ (Fin m)} (hm : 0 < m) :
    sortedAbsExt x 0 = linftyNorm x := by
  apply le_antisymm
  · rw [sortedAbsExt_of_lt x hm]
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp ((perm_sortedAbsList x).mem_iff.mp (List.getElem_mem _))
    rw [show sortedAbs x ⟨0, hm⟩ = |x k| by rw [sortedAbs_def, hk]]
    exact abs_apply_le_linftyNorm x k
  · rw [linftyNorm_le_iff (sortedAbsExt_nonneg x 0)]; intro k
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp
      ((perm_sortedAbsList x).mem_iff.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
    have hidxm : idx < m := by simpa using hidx
    rw [sortedAbsExt_of_lt x hm]; simpa [sortedAbs_def, hval] using
      sortedAbs_antitone x (show (⟨0, hm⟩ : Fin m) ≤ ⟨idx, hidxm⟩ from Nat.zero_le idx)

private lemma activeSet_card_and_sum (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    let i := (activeSet x t).card
    i ≤ m ∧ sortedAbsExt x i < t ∧ (∀ j < i, t ≤ sortedAbsExt x j) ∧
      ∑ k ∈ activeSet x t, |x k| = ∑ j ∈ Finset.range i, sortedAbsExt x j := by
  let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ t ≤ sortedAbs x r
  have hpermF := ((list_ofFn_sortedAbs_eq x).symm ▸ perm_sortedAbsList x).filter
    (fun v : ℝ ↦ decide (t ≤ v))
  obtain ⟨hc1, hs1⟩ := list_ofFn_filter_card_sum (fun v : ℝ ↦ decide (t ≤ v)) (sortedAbs x)
  obtain ⟨hc2, hs2⟩ :=
    list_ofFn_filter_card_sum (fun v : ℝ ↦ decide (t ≤ v)) (fun k : Fin m ↦ |x k|)
  have hcard : S.card = (activeSet x t).card := by
    simpa [S, activeSet_def, decide_eq_true_eq] using hc1.symm.trans (hpermF.length_eq.trans hc2)
  have hsum : ∑ r ∈ S, sortedAbs x r = ∑ k ∈ activeSet x t, |x k| := by
    simpa [S, activeSet_def, decide_eq_true_eq] using hs1.symm.trans (hpermF.sum_eq.trans hs2)
  set i := (activeSet x t).card
  have him : i ≤ m := by simpa [i] using (Finset.card_le_univ (activeSet x t))
  have hcard_lt : ∀ k ≤ m, (Finset.univ.filter fun r : Fin m ↦ r.1 < k).card = k := by
    intro k hkm
    suffices h : (Finset.univ.filter fun r : Fin m ↦ r.1 < k).card = (Finset.range k).card by
      simpa using h
    refine Finset.card_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hkm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
  have hSeq : S = Finset.univ.filter fun r : Fin m ↦ r.1 < i := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by rw [hcard, hcard_lt i him])
    have hr' : t ≤ sortedAbs x r := (Finset.mem_filter.mp hr).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hge
    have hsub : Finset.univ.filter (fun q : Fin m ↦ q.1 < r.1 + 1) ⊆ S := fun q hq ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hr'.trans (sortedAbs_antitone x (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hq).2))⟩
    have := (hcard_lt (r.1 + 1) r.2).symm.trans_le (Finset.card_le_card hsub); omega
  refine ⟨him, ?_, ?_, ?_⟩
  · by_cases hilt : i < m
    · rw [sortedAbsExt_of_lt x hilt]; by_contra hge
      have hmem : (⟨i, hilt⟩ : Fin m) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
      rw [hSeq] at hmem; simp at hmem
    · rw [sortedAbsExt_of_ge x (not_lt.mp hilt)]; exact ht
  · intro j hj; have hjm : j < m := lt_of_lt_of_le hj him
    rw [sortedAbsExt_of_lt x hjm]
    have hmem : (⟨j, hjm⟩ : Fin m) ∈ S := by rw [hSeq]; simp [hj]
    exact (Finset.mem_filter.mp hmem).2
  · rw [← hsum, hSeq]
    refine Finset.sum_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) him⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
      (fun r _ ↦ (sortedAbsExt_of_lt x r.2).symm)

private lemma activeSet_of_sortedAbsExt_bounds (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hlt : sortedAbsExt x j < t) (hle : t ≤ sortedAbsExt x (j - 1)) :
    (activeSet x t).card = j ∧
      ∑ k ∈ activeSet x t, |x k| = ∑ r ∈ Finset.range j, sortedAbsExt x r := by
  obtain ⟨_, _, hge_i, hsum⟩ := activeSet_card_and_sum x ht
  set i := (activeSet x t).card
  have hji : j ≤ i := by
    by_contra hlt'; linarith [sortedAbsExt_antitone x (Nat.le_sub_one_of_lt (not_le.mp hlt'))]
  have hij : i ≤ j := by by_contra hlt'; linarith [hge_i j (not_le.mp hlt')]
  have heq : i = j := le_antisymm hij hji; exact ⟨heq, heq ▸ hsum⟩

private lemma deriv_psi_at_linftyNorm_imp_alpha_zero {α : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {u : ℝ} (hu0 : 0 < u) (hueq : u = linftyNorm x) (hdu : deriv (psi α x) u = 0) : α = 0 := by
  rw [hueq, deriv_psi_of_pos α x (hueq ▸ hu0)] at hdu
  linarith [show ∑ k : Fin m, min (linftyNorm x - |x k|) 0 = 0 from
    Finset.sum_eq_zero fun k _ ↦ min_eq_right (sub_nonneg.mpr (abs_apply_le_linftyNorm x k))]

private lemma deriv_psi_ne_zero_of_alpha_zero {x : EuclideanSpace ℝ (Fin m)}
    {u : ℝ} (hu0 : 0 < u) (hult : u < linftyNorm x) (hdu : deriv (psi 0 x) u = 0) : False := by
  have hmid : (u + linftyNorm x) / 2 ∈ Set.Ioo 0 (linftyNorm x) := ⟨by linarith, by linarith⟩
  have hmono := strictMonoOn_deriv_psi 0 x ⟨hu0, hult⟩ hmid (by linarith)
  rw [deriv_psi_of_pos 0 x hmid.1, add_zero] at hmono
  linarith [show ∑ k : Fin m, min ((u + linftyNorm x) / 2 - |x k|) 0 ≤ 0 from
    Finset.sum_nonpos fun _ _ ↦ min_le_right _ _]

private lemma deriv_psi_optTau_eq_zero {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    deriv (psi α x) (optTau α x) = 0 := by
  obtain ⟨htau0, _, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hα hx
  rw [(hasDerivAt_psi α x htau0).deriv]; exact htau_deriv

private lemma deriv_psi_eq_zero_iff_of_le_linftyNorm {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ linftyNorm x) :
    deriv (psi α x) t = 0 ↔ t = optTau α x := by
  obtain ⟨htau0, htau1, _⟩ := hasDerivAt_psi_optTau_eq_zero hα hx
  have htau_d0 := deriv_psi_optTau_eq_zero hα hx
  refine ⟨fun hdt ↦ ?_, fun h ↦ h ▸ htau_d0⟩
  by_cases hlt1 : t < linftyNorm x
  · by_cases hlt2 : optTau α x < linftyNorm x
    · by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · linarith [strictMonoOn_deriv_psi α x ⟨ht0, hlt1⟩ ⟨htau0, hlt2⟩ h1]
      · linarith [strictMonoOn_deriv_psi α x ⟨htau0, hlt2⟩ ⟨ht0, hlt1⟩ h2]
    · have hα0 := deriv_psi_at_linftyNorm_imp_alpha_zero htau0
        (le_antisymm htau1 (not_lt.mp hlt2)) htau_d0
      subst hα0; exact False.elim (deriv_psi_ne_zero_of_alpha_zero ht0 hlt1 hdt)
  · have ht_eq : t = linftyNorm x := le_antisymm ht1 (not_lt.mp hlt1)
    by_contra hne; have hα0 := deriv_psi_at_linftyNorm_imp_alpha_zero ht0 ht_eq hdt
    subst hα0; exact False.elim (deriv_psi_ne_zero_of_alpha_zero htau0
      (lt_of_le_of_ne htau1 (ht_eq ▸ Ne.symm hne)) htau_d0)

private lemma deriv_psi_lt_zero_iff {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) {p : ℝ} (hp : 0 < p) :
    deriv (psi α x) p < 0 ↔ p < optTau α x := by
  obtain ⟨htau0, htau1, _⟩ := hasDerivAt_psi_optTau_eq_zero hα hx
  have htau_d0 := deriv_psi_optTau_eq_zero hα hx
  constructor
  · intro hlt; by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · linarith
    · rcases lt_or_ge p (linftyNorm x) with hlt_inf | hge_inf
      · linarith [strictMonoOn_deriv_psi α x ⟨htau0, hgt.trans hlt_inf⟩ ⟨hp, hlt_inf⟩ hgt]
      · rw [deriv_psi_of_pos α x hp] at hlt
        linarith [show ∑ k : Fin m, min (p - |x k|) 0 = 0 from Finset.sum_eq_zero fun k _ ↦
          min_eq_right (sub_nonneg.mpr ((abs_apply_le_linftyNorm x k).trans hge_inf))]
  · intro hlt; have hp_inf : p < linftyNorm x := hlt.trans_le htau1
    by_cases htau_inf : optTau α x < linftyNorm x
    · linarith [strictMonoOn_deriv_psi α x ⟨hp, hp_inf⟩ ⟨htau0, htau_inf⟩ hlt]
    · have hα0 := deriv_psi_at_linftyNorm_imp_alpha_zero htau0
        (le_antisymm htau1 (not_lt.mp htau_inf)) htau_d0
      subst hα0; by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with h0 | hpos
      · exact deriv_psi_ne_zero_of_alpha_zero hp hp_inf h0.symm
      · have hle0 : deriv (psi 0 x) p ≤ 0 := by
          rw [deriv_psi_of_pos 0 x hp, add_zero]; exact Finset.sum_nonpos fun _ _ ↦ min_le_right _ _
        linarith

end SortedMagnitudeAndActiveSet

section Algorithm1Exactness

variable {m : ℕ}

private lemma skipEqualSorted_spec (s : ℕ → ℝ) (m : ℕ) :
    ∀ (fuel i : ℕ), 1 ≤ i → i ≤ m → m - i ≤ fuel →
      let i' := skipEqualSorted s m i fuel
      i ≤ i' ∧ i' ≤ m ∧ ∀ r ∈ Finset.Ico (i - 1) i', s r = s (i - 1)
  | 0, i, _, him, hfuel => by
    have heq : i = m := by omega
    subst heq; rw [skipEqualSorted_zero]
    exact ⟨le_rfl, le_rfl, fun r hr ↦ by
      have : r = i - 1 := by simp only [Finset.mem_Ico] at hr; omega
      rw [this]⟩
  | fuel + 1, i, hi1, him, hfuel => by
    rw [skipEqualSorted_succ]; split_ifs with hcond
    · obtain ⟨hi1m, hseq⟩ := hcond
      obtain ⟨h1, h2, h3⟩ := skipEqualSorted_spec s m fuel (i + 1) (by omega) hi1m (by omega)
      refine ⟨by omega, h2, fun r hr ↦ ?_⟩
      simp only [Finset.mem_Ico] at hr; rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · rfl
      · exact (h3 r (Finset.mem_Ico.mpr ⟨by omega, hr.2⟩)).trans (by simpa using hseq)
    · exact ⟨le_rfl, him, fun r hr ↦ by
        have : r = i - 1 := by simp only [Finset.mem_Ico] at hr; omega
        rw [this]⟩

private lemma algBaseMinLoop_eq_optTau {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin m)}
    (hx : α < l1Norm x) :
    ∀ (fuel i : ℕ) (gamma : ℝ),
      let iStar := (activeSet x (optTau α x)).card
      1 ≤ i → i ≤ iStar → iStar - i < fuel →
      gamma = ∑ r ∈ Finset.range (i - 1), sortedAbsExt x r →
      algBaseMinLoop α (sortedAbsExt x) m fuel i gamma = optTau α x
  | 0, _, _, _, _, hlt, _ => by omega
  | fuel + 1, i, gamma, hi1, hiiStar, hfuel, hgamma => by
    let τ := optTau α x; let iStar := (activeSet x (optTau α x)).card
    obtain ⟨htau0, _, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hα hx
    obtain ⟨hiStarm, hlt_star, hge_star, hsum_star⟩ := activeSet_card_and_sum x htau0
    have hiStar1 : 1 ≤ iStar := pos_card_activeSet_optTau hα hx
    have htau_ge_star : τ ≤ sortedAbsExt x (iStar - 1) := hge_star (iStar - 1) (by omega)
    have htau_formula : τ = (∑ r ∈ Finset.range iStar, sortedAbsExt x r - α) / (iStar : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith [hsum_star]
    rw [algBaseMinLoop_succ]; simp only [hiiStar.trans hiStarm, ↓reduceIte]
    obtain ⟨hii', hi'm, heq_block⟩ :=
      skipEqualSorted_spec (sortedAbsExt x) m (m - i) i hi1 (hiiStar.trans hiStarm) le_rfl
    set i' := skipEqualSorted (sortedAbsExt x) m i (m - i)
    have hsum_block : ((i' - i + 1 : ℕ) : ℝ) * sortedAbsExt x (i - 1) =
        ∑ r ∈ Finset.Ico (i - 1) i', sortedAbsExt x r := by
      rw [← show (Finset.Ico (i - 1) i').card = i' - i + 1 by rw [Nat.card_Ico]; omega,
        ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun r hr ↦ (heq_block r hr).symm
    have hi'le : i' ≤ iStar := by
      by_contra hgt
      linarith [heq_block iStar (Finset.mem_Ico.mpr ⟨by omega, not_le.mp hgt⟩),
        heq_block (iStar - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    rw [hgamma, hsum_block, Finset.sum_range_add_sum_Ico _ (by omega : i - 1 ≤ i')]
    set t₀ := (∑ r ∈ Finset.range i', sortedAbsExt x r - α) / (i' : ℝ)
    rcases eq_or_lt_of_le hi'le with hi'eq | hlt_i'
    · have ht₀_eq : t₀ = τ := by dsimp only [t₀]; rw [hi'eq, ← htau_formula]
      split_ifs with hcond
      · exact ht₀_eq
      · exact False.elim (hcond ⟨ht₀_eq ▸ hi'eq ▸ hlt_star, ht₀_eq ▸ hi'eq ▸ htau_ge_star⟩)
    · have hnot : ¬ (sortedAbsExt x i' < t₀ ∧ t₀ ≤ sortedAbsExt x (i' - 1)) := by
        rintro ⟨hlt₀, hle₀⟩
        have ht₀_pos : 0 < t₀ := (sortedAbsExt_nonneg x i').trans_lt hlt₀
        have ht₀_inf : t₀ ≤ linftyNorm x := hle₀.trans ((sortedAbsExt_antitone x
          (Nat.zero_le _)).trans_eq (sortedAbsExt_zero_eq_linftyNorm (pos_dim_of_lt_l1Norm hα hx)))
        obtain ⟨hcard₀, hsum₀⟩ := activeSet_of_sortedAbsExt_bounds x ht₀_pos hlt₀ hle₀
        have hd₀ : deriv (psi α x) t₀ = 0 := by
          rw [(hasDerivAt_psi α x ht₀_pos).deriv, hcard₀, hsum₀]
          linarith [div_mul_cancel₀ (∑ r ∈ Finset.range i', sortedAbsExt x r - α)
            (Nat.cast_ne_zero.mpr (show i' ≠ 0 by omega))]
        have hi'_eq_star : i' = iStar := by
          rw [← hcard₀, (deriv_psi_eq_zero_iff_of_le_linftyNorm hα hx ht₀_pos ht₀_inf).mp hd₀]
        omega
      simp only [hnot, ↓reduceIte]
      exact algBaseMinLoop_eq_optTau hα hx fuel (i' + 1)
        (∑ r ∈ Finset.range i', sortedAbsExt x r) (by omega) (by omega) (by omega) (by simp)

/-- Algorithm 1 computes the exact optimal threshold `optTau α x`. -/
theorem algBaseMinTau_eq_optTau {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    algBaseMinTau α x = optTau α x := by
  rw [algBaseMinTau_def]; split_ifs with hx
  · exact ((optTau_eq_zero_iff hα x).mpr hx).symm
  · have hx' : α < l1Norm x := not_le.mp hx
    have hm0 := pos_dim_of_lt_l1Norm hα hx'
    obtain ⟨htau0, _, _⟩ := hasDerivAt_psi_optTau_eq_zero hα hx'
    obtain ⟨hiStarm, _, _, _⟩ := activeSet_card_and_sum x htau0
    exact algBaseMinLoop_eq_optTau hα hx' m 1 0 le_rfl (pos_card_activeSet_optTau hα hx')
      (by omega) (by simp)

/-- Algorithm 1 computes the exact proximal operator `proxLinfty α x`. -/
theorem algBaseMin_eq_proxLinfty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    algBaseMin α x = proxLinfty α x := by
  rw [algBaseMin_def, proxLinfty_def]; split_ifs with hx
  · rw [(optTau_eq_zero_iff hα x).mpr hx, vecSigmaClamp_zero]
  · rw [algBaseMinTau_eq_optTau hα x]

/-- The output of Algorithm 1 satisfies `IsProxLinfty α x`. -/
theorem algBaseMin_isProxLinfty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    IsProxLinfty α x (algBaseMin α x) := by
  rw [algBaseMin_eq_proxLinfty hα x]; exact proxLinfty_isProxLinfty hα x

end Algorithm1Exactness

section SameThresholdTheorem

variable {m : ℕ}

private theorem sortedCoordExt_absVec (x : EuclideanSpace ℝ (Fin m)) :
    sortedCoordExt (absVec x) = sortedAbsExt x := by
  ext i
  simp [sortedCoordExt_def, sortedCoordList_def, sortedAbsExt_def, sortedAbsList_def]

/-- Repeated sorted entries equal to `τ` can be peeled successively from the threshold average
without changing `τ` (Lemma C.1, `main.tex:703–709`). -/
theorem lem_repeat_t {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x)
    {r j : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hj1 : 1 ≤ j) (hjr : j ≤ r)
    (hτs : optTau α x = sortedAbsExt x (r - 1))
    (hrep : ∀ d < j, sortedAbsExt x (r - 1 - d) = sortedAbsExt x (r - 1)) :
    j < r ∧ ∀ d ≤ j,
      optTau α x = (∑ k ∈ Finset.range (r - d), sortedAbsExt x k - α) / ((r - d : ℕ) : ℝ) := by
  obtain ⟨htau0, _, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hα.le hx
  obtain ⟨him, hlt_star, hge_star, hsum_star⟩ := activeSet_card_and_sum x htau0
  set rMax := (activeSet x (optTau α x)).card
  have hrMax_le : r ≤ rMax := by
    by_contra hlt
    have hge : rMax ≤ r - 1 := by omega
    linarith [sortedAbsExt_antitone x hge, hlt_star, hτs]
  have hrm_lt : r - 1 < m := by omega
  have hsorted_r : sortedAbsExt x (r - 1) = sortedAbs x ⟨r - 1, hrm_lt⟩ :=
    sortedAbsExt_of_lt x hrm_lt
  have hsum_tail : ∑ k ∈ Finset.Ico r rMax, sortedAbsExt x k =
      ((rMax - r : ℕ) : ℝ) * optTau α x := by
    rw [← show (Finset.Ico r rMax).card = rMax - r by rw [Nat.card_Ico],
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hkr, hkmax⟩ := Finset.mem_Ico.mp hk
    have h1 : optTau α x ≤ sortedAbsExt x k := hge_star k hkmax
    have h2 : sortedAbsExt x k ≤ sortedAbsExt x (r - 1) :=
      sortedAbsExt_antitone x (by omega)
    linarith [hτs]
  have hτsum : optTau α x = (∑ k ∈ Finset.range r, sortedAbsExt x k - α) / (r : ℝ) := by
    have hsplit_max : ∑ k ∈ Finset.range rMax, sortedAbsExt x k =
        (∑ k ∈ Finset.range r, sortedAbsExt x k) + ∑ k ∈ Finset.Ico r rMax, sortedAbsExt x k :=
      (Finset.sum_range_add_sum_Ico _ hrMax_le).symm
    have hcast_max : (rMax : ℝ) - ((rMax - r : ℕ) : ℝ) = (r : ℝ) := by
      rw [Nat.cast_sub hrMax_le]; ring
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]
    have hlin : (rMax : ℝ) * optTau α x - ∑ k ∈ Finset.range rMax, sortedAbsExt x k + α = 0 := by
      linarith [htau_deriv, hsum_star]
    rw [hsplit_max, hsum_tail] at hlin
    linear_combination hlin - optTau α x * hcast_max
  have hjlt : j < r := by
    by_contra hge; have heq : j = r := le_antisymm hjr (not_lt.mp hge); subst heq
    have hsum_eq : ∑ k ∈ Finset.range j, sortedAbsExt x k = (j : ℝ) * optTau α x := by
      rw [← show ∑ _k ∈ Finset.range j, optTau α x = (j : ℝ) * optTau α x by simp [nsmul_eq_mul]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < j := Finset.mem_range.mp hk
      rw [← show j - 1 - (j - 1 - k) = k by omega, hrep (j - 1 - k) (by omega), ← hτs]
    rw [hsum_eq, eq_div_iff (Nat.cast_ne_zero.mpr (by omega))] at hτsum; linarith
  refine ⟨hjlt, fun d hd ↦ ?_⟩
  induction d with
  | zero => simpa using hτsum
  | succ d ih =>
    have hprev := ih (Nat.le_of_succ_le hd)
    have hsplit : ∑ k ∈ Finset.range (r - d), sortedAbsExt x k =
        (∑ k ∈ Finset.range (r - (d + 1)), sortedAbsExt x k) + sortedAbsExt x (r - 1 - d) := by
      rw [show r - d = (r - (d + 1)) + 1 by omega, Finset.sum_range_succ,
        show r - (d + 1) = r - 1 - d by omega]
    have hcast : ((r - d : ℕ) : ℝ) = ((r - (d + 1) : ℕ) : ℝ) + 1 := by
      rw [show r - d = (r - (d + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), hsplit,
      (hrep d (Nat.lt_of_succ_le hd)).trans hτs.symm, hcast] at hprev
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith

private lemma simplex_valid_upper_bound {α : ℝ} (x : EuclideanSpace ℝ (Fin m))
    {iHat : ℕ} (hiHat1 : 1 ≤ iHat)
    (hstep : sortedAbsExt x iHat ≤
      (∑ k ∈ Finset.range iHat, sortedAbsExt x k - α) / (iHat : ℝ)) :
    ∀ q, iHat < q → q ≤ m →
      sortedAbsExt x (q - 1) ≤ (∑ k ∈ Finset.range q, sortedAbsExt x k - α) / (q : ℝ) := by
  intro q hlt hqm
  obtain ⟨d, rfl⟩ : ∃ d, q = iHat + (d + 1) := ⟨q - iHat - 1, by omega⟩
  induction d with
  | zero =>
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))] at hstep
    rw [show iHat + (0 + 1) = iHat + 1 by omega, Nat.add_sub_cancel,
      le_div_iff₀ (Nat.cast_pos.mpr (by omega)), Finset.sum_range_succ, Nat.cast_add,
      Nat.cast_one]; linarith
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    let q' := iHat + (d + 1)
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))] at hprev
    rw [show iHat + (d + 1 + 1) = q' + 1 by omega, Nat.add_sub_cancel,
      le_div_iff₀ (Nat.cast_pos.mpr (by omega)), Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right (sortedAbsExt_antitone x (show q' - 1 ≤ q' by omega))
      (Nat.cast_nonneg (q' : ℕ))]

/-- The optimal threshold `optTau α x` equals the simplex projection threshold
`algSimplexTau α (absVec x)` for `0 < α` and `α < l1Norm x` (Theorem 3.2). -/
theorem thm_same_t {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    optTau α x = algSimplexTau α (absVec x) := by
  rw [algSimplexTau_def, sortedCoordExt_absVec]; dsimp only
  obtain ⟨htau0, _, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hα.le hx
  obtain ⟨him, hlt_i, hge_i, hsum_i⟩ := activeSet_card_and_sum x htau0
  have hi1 : 1 ≤ (activeSet x (optTau α x)).card := pos_card_activeSet_optTau hα.le hx
  set τ := optTau α x; set s := sortedAbsExt x; set i := (activeSet x τ).card
  set valid := (Finset.Icc 1 m).filter fun k ↦
    (∑ r ∈ Finset.range k, s r - α) / (k : ℝ) < s (k - 1)
  have htau_ge : τ ≤ s (i - 1) := hge_i (i - 1) (by omega)
  have htau_formula : τ = (∑ r ∈ Finset.range i, s r - α) / (i : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith [hsum_i]
  have hsup_eq : ∀ iHat : ℕ, 1 ≤ iHat → iHat ≤ m →
      (∑ r ∈ Finset.range iHat, s r - α) / (iHat : ℝ) = τ →
      τ < s (iHat - 1) → s iHat ≤ τ → valid.sup id = iHat := by
    intro iHat hiHat1 hiHatm hform hlt_prev hle_curr
    have hmem : iHat ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hiHat1, hiHatm⟩, hform.trans_lt hlt_prev⟩
    refine le_antisymm (Finset.sup_le fun q hq ↦ ?_) (Finset.le_sup (f := id) hmem)
    simp only [valid, Finset.mem_filter, Finset.mem_Icc] at hq; by_contra hgt
    linarith [simplex_valid_upper_bound x hiHat1 (hle_curr.trans hform.ge) q (not_le.mp hgt) hq.1.2,
      hq.2]
  rcases lt_or_eq_of_le htau_ge with hlt | heq
  · rw [hsup_eq i hi1 him htau_formula.symm hlt hlt_i.le, htau_formula]
  · let D := (Finset.range i).filter fun d ↦ s (i - 1 - d) = s (i - 1)
    have hD_ne : D.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, by simp⟩⟩
    set dMax := D.max' hD_ne
    have hdMax_mem := Finset.mem_filter.mp (Finset.max'_mem D hD_ne)
    have hdMax_lt : dMax < i := Finset.mem_range.mp hdMax_mem.1
    set j := dMax + 1
    have hrep : ∀ d < j, s (i - 1 - d) = s (i - 1) := by
      intro d hd; linarith [sortedAbsExt_antitone x (show i - 1 - dMax ≤ i - 1 - d by omega),
        sortedAbsExt_antitone x (show i - 1 - d ≤ i - 1 by omega), hdMax_mem.2]
    obtain ⟨hjlt, hrep_form⟩ :=
      lem_repeat_t hα hx hi1 him (by omega) (by omega) heq hrep
    set iHat := i - j
    have hform_hat : (∑ r ∈ Finset.range iHat, s r - α) / (iHat : ℝ) = τ :=
      (hrep_form j le_rfl).symm
    have hlt_prev : τ < s (iHat - 1) := by
      refine lt_of_le_of_ne (heq.trans_le (sortedAbsExt_antitone x (by omega))) fun hcontra ↦ ?_
      have hj_mem : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by
        rw [show i - 1 - j = iHat - 1 by omega, ← hcontra, heq]⟩
      have := Finset.le_max' D j hj_mem; omega
    have hle_curr : s iHat ≤ τ := by
      rw [← show i - 1 - dMax = iHat by omega, hdMax_mem.2, ← heq]
    rw [hsup_eq iHat (by omega) (by omega) hform_hat hlt_prev hle_curr, hform_hat]

/-- Equality of thresholds produced by Algorithm 1 and Algorithm 2 (Theorem 3.2). -/
theorem algBaseMinTau_eq_algSimplexTau {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin m)}
    (hx : α < l1Norm x) :
    algBaseMinTau α x = algSimplexTau α (absVec x) :=
  (algBaseMinTau_eq_optTau hα.le x).trans (thm_same_t hα hx)

end SameThresholdTheorem

section Algorithm2AndMoreau

variable {m : ℕ}

private lemma sigmaClamp_eq_sub_realSign_mul_max {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    sigmaClamp t u = u - realSign u * max (|u| - t) 0 := by
  rcases lt_or_ge |u| t with hlt | hge
  · rw [sigmaClamp_of_abs_lt hlt, max_eq_right (sub_nonpos.mpr hlt.le), mul_zero, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr hge)]
    have hmul : realSign u * (|u| - t) = u - realSign u * t := by
      calc realSign u * (|u| - t) = realSign u * |u| - realSign u * t := by ring
        _ = u - realSign u * t := by rw [realSign_mul_abs]
    rw [hmul, sub_sub_cancel]
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · rw [sigmaClamp_of_le_neg ht (by linarith [abs_of_neg hneg]), realSign_def]
      simp only [not_lt.mpr hneg.le, ↓reduceIte, hneg]; ring
    · have ht0 : t = 0 := le_antisymm (by simpa using hge) ht; subst ht0; simp [realSign_def]
    · rw [sigmaClamp_of_ge ht (by linarith [abs_of_pos hpos]), realSign_def]
      simp only [hpos, ↓reduceIte]; ring

private lemma l1Norm_one_div_smul_gt_one {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    1 < l1Norm ((1 / α) • x) := by
  rw [l1Norm_smul_of_nonneg (one_div_nonneg.mpr hα.le)]
  have hmul := mul_lt_mul_of_pos_left hx (one_div_pos.mpr hα)
  rwa [one_div_mul_cancel hα.ne'] at hmul

private lemma sum_max_sub_eq_activeSet_sum (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ∑ k : Fin m, max (|x k| - t) 0 = ∑ k ∈ activeSet x t, (|x k| - t) := by
  rw [activeSet_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · exact max_eq_left (sub_nonneg.mpr hk)
  · exact max_eq_right (sub_nonpos.mpr (not_le.mp hk).le)

private lemma realSign_one_div_mul {α : ℝ} (hα : 0 < α) (u : ℝ) :
    realSign ((1 / α) * u) = realSign u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hneg' : α⁻¹ * u < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hα) hneg
    simp only [realSign_def, one_div, not_lt.mpr hneg.le, not_lt.mpr hneg'.le, hneg, hneg',
      ↓reduceIte]
  · simp [realSign_def]
  · have hpos' : 0 < α⁻¹ * u := mul_pos (inv_pos.mpr hα) hpos
    simp only [realSign_def, one_div, hpos, hpos', ↓reduceIte]

/-- For `0 < α` and `α < l1Norm x`, Algorithm 2 computes the exact Euclidean
projection `simplexProj α (absVec x)` onto the `α`-simplex. -/
theorem algSimplexProj_eq_simplexProj {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin m)}
    (hx : α < l1Norm x) :
    algSimplexProj α (absVec x) = simplexProj α (absVec x) := by
  set l : Fin m → ℝ := fun _ ↦ 0; set u : Fin m → ℝ := fun _ ↦ max α (l1Norm (absVec x))
  set lam := algSimplexTau α (absVec x)
  have htau : lam = optTau α x := (thm_same_t hα hx).symm
  obtain ⟨htau0, _, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hα.le hx
  have hlu : ∀ k : Fin m, l k ≤ u k := fun _ ↦ hα.le.trans (le_max_left _ _)
  have hwf : BoxProjection.waterFillVec l u (absVec x) lam = algSimplexProj α (absVec x) := by
    ext k; rw [BoxProjection.waterFillVec_apply, algSimplexProj_def]
    have hle_u : absVec x k - lam ≤ u k := by
      have hk1 : |x k| ≤ l1Norm x := by
        rw [l1Norm_def]; exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ k)
      have hk2 := (hk1.trans_eq (l1Norm_absVec x).symm).trans (le_max_right α (l1Norm (absVec x)))
      have hlam0 : 0 ≤ lam := htau ▸ htau0.le
      dsimp only [u]; rw [absVec_apply]; linarith
    simp only [l, min_eq_right hle_u]; exact max_comm 0 (absVec x k - lam)
  have hsum : BoxProjection.waterFillSum l u (absVec x) lam = α := by
    rw [BoxProjection.waterFillSum_def, hwf]; simp only [algSimplexProj_def, absVec_apply]
    rw [sum_max_sub_eq_activeSet_sum]
    change ∑ k ∈ activeSet x lam, (|x k| - lam) = α
    rw [htau, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
  rw [← hwf, simplexProj_def]; exact BoxProjection.waterFillVec_eq_boxSimplexProj hlu hsum

/-- Equivalence between the variational `ℓ₁`-ball projection `l1BallProj` and Condat's
simplex-projection formula (`main.tex`, Section 3, lines 178–190). -/
theorem l1BallProj_eq_condat {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℝ (Fin m)) :
    l1BallProj r v =
      if l1Norm v ≤ r then v
      else WithLp.toLp 2 fun k ↦ realSign (v k) * simplexProj r (absVec v) k := by
  split_ifs with hv
  · symm; rw [eq_l1BallProj_iff hr]
    exact ⟨hv, fun y _ ↦ by simp⟩
  · have hv' : r < l1Norm v := not_le.mp hv
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hp0 : l1BallProj 0 v = 0 :=
        (l1Norm_eq_zero_iff _).mp (le_antisymm (l1BallProj_mem le_rfl v) (l1Norm_nonneg _))
      have hne0 : (BoxProjection.boxSimplexSet (fun _ : Fin m ↦ (0 : ℝ))
          (fun _ ↦ max (0 : ℝ) (l1Norm (absVec v))) 0).Nonempty := by
        rw [BoxProjection.boxSimplexSet_nonempty_iff]
        refine ⟨fun _ ↦ le_max_left _ _, by simp, ?_⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
      have hmem0 := BoxProjection.boxSimplexProj_mem hne0 (absVec v)
      rw [← simplexProj_def, BoxProjection.mem_boxSimplexSet_iff,
        BoxProjection.isBoxSimplexFeasible_iff] at hmem0
      have hs0 : ∀ k : Fin m, simplexProj 0 (absVec v) k = 0 := fun k ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hmem0.1 j).1).mp hmem0.2 k (Finset.mem_univ k)
      rw [hp0]; ext k; simp [hs0 k]
    · have hsimp := algSimplexProj_eq_simplexProj hrpos hv'
      have htau_eq : algSimplexTau r (absVec v) = optTau r v := (thm_same_t hrpos hv').symm
      obtain ⟨htau0, _, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hr hv'
      set τ := optTau r v
      let p : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 fun k ↦ realSign (v k) * max (|v k| - τ) 0
      have hp_eq : (WithLp.toLp 2 fun k ↦ realSign (v k) * simplexProj r (absVec v) k) = p := by
        ext k
        change realSign (v k) * simplexProj r (absVec v) k = realSign (v k) * max (|v k| - τ) 0
        rw [← hsimp, algSimplexProj_apply, absVec_apply, htau_eq]
      rw [hp_eq]; symm; rw [eq_l1BallProj_iff hr]
      have hsum_max : ∑ k : Fin m, max (|v k| - τ) 0 = r := by
        rw [sum_max_sub_eq_activeSet_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
      have habs_sign : ∀ u : ℝ, |realSign u| ≤ 1 := fun u ↦ by
        rw [realSign_def]; split_ifs <;> norm_num
      refine ⟨?_, fun y hy ↦ ?_⟩
      · rw [l1Norm_def]
        calc ∑ k : Fin m, |p k| = ∑ k : Fin m, |realSign (v k) * max (|v k| - τ) 0| := rfl
          _ = ∑ k : Fin m, |realSign (v k)| * max (|v k| - τ) 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (le_max_right (|v k| - τ) 0)]
          _ ≤ ∑ k : Fin m, max (|v k| - τ) 0 := Finset.sum_le_sum fun k _ ↦
              mul_le_of_le_one_left (le_max_right _ _) (habs_sign (v k))
          _ = r := hsum_max
      · rw [PiLp.inner_apply]
        simp only [PiLp.sub_apply]
        have hterm1 : ∀ k : Fin m, inner ℝ (v k - p k) (y k - p k) =
            (v k - p k) * y k - (v k - p k) * p k := fun k ↦ by
          rw [← mul_one (v k - p k), ← smul_eq_mul (v k - p k) 1, real_inner_smul_left,
            ← mul_one (y k - p k), ← smul_eq_mul (y k - p k) 1, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          norm_num; ring
        have hle_y : ∀ k : Fin m, (v k - p k) * y k ≤ τ * |y k| := fun k ↦ by
          have hvp : v k - p k = realSign (v k) * (|v k| - max (|v k| - τ) 0) := by
            change v k - realSign (v k) * max (|v k| - τ) 0 = _
            calc v k - realSign (v k) * max (|v k| - τ) 0
                = realSign (v k) * |v k| - realSign (v k) * max (|v k| - τ) 0 := by
                    rw [realSign_mul_abs]
              _ = realSign (v k) * (|v k| - max (|v k| - τ) 0) := by ring
          have hbound : |v k - p k| ≤ τ := by
            rw [hvp, abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) (habs_sign (v k))).trans ?_
            rcases le_total |v k| τ with hle | hge
            · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, abs_of_nonneg (abs_nonneg _)]
              exact hle
            · rw [max_eq_left (sub_nonneg.mpr hge)]
              have hτeq : |v k| - (|v k| - τ) = τ := by ring
              rw [hτeq, abs_of_nonneg htau0.le]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hbound le_rfl (abs_nonneg _) htau0.le
        have heq_p : ∀ k : Fin m, (v k - p k) * p k = τ * max (|v k| - τ) 0 := fun k ↦ by
          change (v k - realSign (v k) * max (|v k| - τ) 0) *
              (realSign (v k) * max (|v k| - τ) 0) = _
          rcases le_total |v k| τ with hle | hge
          · simp [max_eq_right (sub_nonpos.mpr hle)]
          · have hvk0 : v k ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hge; linarith
            have hsign_sq : realSign (v k) * realSign (v k) = 1 := by
              rw [realSign_def]; rcases lt_or_gt_of_ne hvk0 with hn | hp
              · simp [not_lt.mpr hn.le, hn]
              · simp [hp]
            rw [max_eq_left (sub_nonneg.mpr hge)]
            calc (v k - realSign (v k) * (|v k| - τ)) * (realSign (v k) * (|v k| - τ))
                = (realSign (v k) * |v k| - realSign (v k) * (|v k| - τ)) *
                    (realSign (v k) * (|v k| - τ)) := by rw [realSign_mul_abs]
              _ = (realSign (v k) * realSign (v k)) * (τ * (|v k| - τ)) := by ring
              _ = τ * (|v k| - τ) := by rw [hsign_sq, one_mul]
        calc ∑ k : Fin m, inner ℝ (v k - p k) (y k - p k)
            = ∑ k : Fin m, ((v k - p k) * y k - (v k - p k) * p k) :=
                Finset.sum_congr rfl fun k _ ↦ hterm1 k
          _ = ∑ k : Fin m, (v k - p k) * y k - ∑ k : Fin m, (v k - p k) * p k :=
              Finset.sum_sub_distrib _ _
          _ ≤ ∑ k : Fin m, τ * |y k| - ∑ k : Fin m, τ * max (|v k| - τ) 0 :=
              sub_le_sub (Finset.sum_le_sum fun k _ ↦ hle_y k)
                (Finset.sum_congr rfl fun k _ ↦ (heq_p k).symm).le
          _ = τ * l1Norm y - τ * r := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, l1Norm_def, hsum_max]
          _ ≤ 0 := by nlinarith [htau0.le]

/-- Moreau decomposition of `proxLinfty α x` via simplex projection `simplexProj α (absVec x)`. -/
theorem proxLinfty_eq_moreau_simplex {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin m)) :
    proxLinfty α x =
      if l1Norm x ≤ α then 0
      else x - WithLp.toLp 2 fun k ↦ realSign (x k) * simplexProj α (absVec x) k := by
  split_ifs with hx
  · exact proxLinfty_eq_zero_of_l1Norm_le hα.le hx
  · have hx' : α < l1Norm x := not_le.mp hx
    rw [← algSimplexProj_eq_simplexProj hα hx']; ext k
    simp only [proxLinfty_apply, PiLp.sub_apply, algSimplexProj_def, absVec_apply,
      ← thm_same_t hα hx']
    exact sigmaClamp_eq_sub_realSign_mul_max (optTau_nonneg hα.le x) (x k)

/-- Moreau decomposition of `proxLinfty α x` via the variational projection onto the
radius-`α` `ℓ₁` ball (`main.tex`, Section 3, line 183). -/
theorem proxLinfty_eq_sub_l1BallProj {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin m)) :
    proxLinfty α x = x - l1BallProj α x := by
  rw [proxLinfty_eq_moreau_simplex hα x, l1BallProj_eq_condat hα.le x]
  split_ifs with hx <;> simp

/-- Unit-simplex soft-thresholding sum `∑ k, max (|x k| / α - λ) 0 = 1` where
`λ = algSimplexTau 1 (absVec ((1 / α) • x))` (Section 3). -/
theorem simplexProj_unit_sum_eq_one {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    ∑ k : Fin m, max (|x k| / α - algSimplexTau 1 (absVec ((1 / α) • x))) 0 = 1 := by
  have hx1 := l1Norm_one_div_smul_gt_one hα hx
  have hne : (BoxProjection.boxSimplexSet (fun _ : Fin m ↦ (0 : ℝ))
      (fun _ ↦ max 1 (l1Norm (absVec ((1 / α) • x)))) 1).Nonempty := by
    rw [BoxProjection.boxSimplexSet_nonempty_iff]
    refine ⟨fun _ ↦ zero_le_one.trans (le_max_left _ _), by simp, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast pos_dim_of_lt_l1Norm hα.le hx
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (m : ℝ) * max 1 (l1Norm (absVec ((1 / α) • x))) :=
        mul_le_mul hm1 (le_max_left _ _) zero_le_one (Nat.cast_nonneg m)
  have hmem := (BoxProjection.boxSimplexProj_mem hne (absVec ((1 / α) • x))).2
  rw [← simplexProj_def, ← algSimplexProj_eq_simplexProj zero_lt_one hx1] at hmem
  refine Eq.trans ?_ hmem; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [algSimplexProj_def, absVec_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hα), one_div_mul_eq_div]

/-- Threshold scaling relation `optTau α x = α * algSimplexTau 1 (absVec ((1 / α) • x))`
for `0 < α` and `α < l1Norm x` (Section 3). -/
theorem optTau_eq_mul_algSimplexTau_unit {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    optTau α x = α * algSimplexTau 1 (absVec ((1 / α) • x)) := by
  have hx1 := l1Norm_one_div_smul_gt_one hα hx
  set lam := algSimplexTau 1 (absVec ((1 / α) • x))
  have hlam_eq : lam = optTau 1 ((1 / α) • x) := (thm_same_t zero_lt_one hx1).symm
  obtain ⟨hlam0, hlam1, _⟩ := hasDerivAt_psi_optTau_eq_zero zero_le_one hx1
  rw [← hlam_eq] at hlam0 hlam1
  rw [linftyNorm_smul_of_nonneg (one_div_nonneg.mpr hα.le)] at hlam1
  have hpos : 0 < α * lam := mul_pos hα hlam0
  have hle_inf : α * lam ≤ linftyNorm x := by
    have h1 := mul_le_mul_of_nonneg_left (a := α) hlam1 hα.le
    rwa [← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at h1
  have hsumα : ∑ k : Fin m, max (|x k| - α * lam) 0 = α := by
    have hmul := congrArg (α * ·) (simplexProj_unit_sum_eq_one hα hx)
    rw [Finset.mul_sum, mul_one] at hmul; refine Eq.trans ?_ hmul
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_max_of_nonneg _ _ hα.le, mul_zero, mul_sub, mul_div_cancel₀ _ hα.ne']
  have hd : deriv (psi α x) (α * lam) = 0 := by
    rw [(hasDerivAt_psi α x hpos).deriv, sum_max_sub_eq_activeSet_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul] at *; linarith
  exact ((deriv_psi_eq_zero_iff_of_le_linftyNorm hα.le hx hpos hle_inf).mp hd).symm

/-- Moreau decomposition of `proxLinfty α x` via the variational projection onto the
unit `ℓ₁` ball (`main.tex`, Sections 2–3, lines 87 and 182). -/
theorem proxLinfty_eq_moreau_l1Ball {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin m)) :
    proxLinfty α x = x - α • l1BallProj 1 ((1 / α) • x) := by
  rw [proxLinfty_eq_moreau_simplex hα x, l1BallProj_eq_condat zero_le_one]
  have hnorm_iff : l1Norm ((1 / α) • x) ≤ 1 ↔ l1Norm x ≤ α := by
    rw [l1Norm_smul_of_nonneg (one_div_nonneg.mpr hα.le), one_div_mul_eq_div, div_le_one hα]
  by_cases hx1 : l1Norm x ≤ α
  · simp only [hx1, hnorm_iff.mpr hx1, ↓reduceIte]; ext k
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    field_simp [hα.ne']; ring
  · have hx2 : ¬ l1Norm ((1 / α) • x) ≤ 1 := fun h ↦ hx1 (hnorm_iff.mp h)
    simp only [hx1, hx2, ↓reduceIte]
    have hx' : α < l1Norm x := not_le.mp hx1
    have hx1' : 1 < l1Norm ((1 / α) • x) := not_le.mp hx2
    rw [← algSimplexProj_eq_simplexProj hα hx', ← algSimplexProj_eq_simplexProj zero_lt_one hx1']
    ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, algSimplexProj_def,
      absVec_apply, realSign_one_div_mul hα]
    rw [show |(1 / α) * x k| = (1 / α) * |x k| by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hα)], ← thm_same_t hα hx',
      ← thm_same_t zero_lt_one hx1', optTau_eq_mul_algSimplexTau_unit hα hx',
      ← thm_same_t zero_lt_one hx1']
    have hmax : α * max (1 / α * |x k| - optTau 1 ((1 / α) • x)) 0 =
        max (|x k| - α * optTau 1 ((1 / α) • x)) 0 := by
      rw [mul_max_of_nonneg _ _ hα.le, mul_zero, mul_sub, ← mul_assoc,
        mul_one_div_cancel hα.ne', one_mul]
    rw [← mul_assoc, mul_comm α (realSign (x k)), mul_assoc, hmax]

end Algorithm2AndMoreau

section Algorithm5DivideConquer

variable {m : ℕ}

private lemma count_eq_length_filter_eq : ∀ (l : List ℝ) (p : ℝ),
    l.count p = (l.filter fun v ↦ decide (v = p)).length
  | [], _ => rfl
  | a :: tl, p => by
    simp only [List.count_cons, List.filter_cons, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> simp [count_eq_length_filter_eq tl p, Nat.add_comm]

private lemma filter_disj_length_and_sum (q₁ q₂ : ℝ → Bool) :
    ∀ l : List ℝ, (∀ v ∈ l, (q₁ v && q₂ v) = false) →
      (l.filter q₁).length + (l.filter q₂).length = (l.filter fun v ↦ q₁ v || q₂ v).length ∧
      (l.filter q₁).sum + (l.filter q₂).sum = (l.filter fun v ↦ q₁ v || q₂ v).sum
  | [], _ => by simp
  | a :: tl, hdisj => by
    have ha := hdisj a (List.mem_cons_self ..)
    obtain ⟨ihl, ihs⟩ := filter_disj_length_and_sum q₁ q₂ tl
      fun v hv ↦ hdisj v (List.mem_cons_of_mem _ hv)
    simp only [List.filter_cons]
    cases h1 : q₁ a <;> cases h2 : q₂ a
    · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨ihl, ihs⟩
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.sum_cons]
      exact ⟨by omega, by linarith⟩
    · simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.sum_cons]
      exact ⟨by omega, by linarith⟩
    · simp [h1, h2] at ha

private lemma filter_eq_sum_eq_mul_length (p : ℝ) :
    ∀ l : List ℝ, (l.filter fun v ↦ decide (v = p)).sum =
      p * ((l.filter fun v ↦ decide (v = p)).length : ℝ)
  | [] => by simp
  | a :: tl => by
    have ih := filter_eq_sum_eq_mul_length p tl
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with ha
    · subst ha; simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    · exact ih

private lemma length_filter_lt_of_mem {q : ℝ → Bool} {p : ℝ} (hq : q p = false) :
    ∀ l : List ℝ, p ∈ l → (l.filter q).length < l.length
  | [], hp => by simp at hp
  | a :: tl, hp => by
    rcases List.mem_cons.mp hp with rfl | htl
    · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le q tl)
    · have ih := length_filter_lt_of_mem hq tl htl; by_cases hqa : q a = true
      · simp only [List.filter_cons, hqa, ↓reduceIte, List.length_cons]; omega
      · have hqa' : q a = false := Bool.eq_false_iff.mpr hqa
        simp only [List.filter_cons, hqa', Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private lemma filter_perm_of_imp {xs base : List ℝ} {p₀ q r : ℝ → Bool}
    (hperm : xs.Perm (base.filter p₀)) (hiff : ∀ v : ℝ, (q v && p₀ v) = r v) :
    (xs.filter q).Perm (base.filter r) := by
  have h1 := hperm.filter q; rw [List.filter_filter] at h1
  exact h1.trans (List.Perm.of_eq (List.filter_congr fun v _ ↦ hiff v))

private lemma allPos_filter_ge_card_and_sum (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    let allPos := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
    (allPos.filter fun v ↦ decide (t ≤ v)).length = (activeSet x t).card ∧
      (allPos.filter fun v ↦ decide (t ≤ v)).sum = ∑ k ∈ activeSet x t, |x k| := by
  dsimp only
  have hfilter : ((List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)).filter
      (fun v ↦ decide (t ≤ v)) =
      (List.ofFn fun i : Fin m ↦ |x i|).filter (fun v ↦ decide (t ≤ v)) := by
    rw [List.filter_filter]; refine List.filter_congr fun v _ ↦ Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, (ht.trans_le h1).ne'⟩⟩
  rw [hfilter]
  obtain ⟨hc, hs⟩ := list_ofFn_filter_card_sum (fun v : ℝ ↦ decide (t ≤ v)) (fun i : Fin m ↦ |x i|)
  simpa [activeSet_def, decide_eq_true_eq] using ⟨hc, hs⟩

private lemma allPos_gt_and_ge_split (allPos : List ℝ) {p uMin : ℝ}
    (hpu : uMin = 0 ∨ p < uMin) :
    ((allPos.filter fun v ↦ decide (uMin ≠ 0 ∧ uMin ≤ v)).length +
      (allPos.filter fun v ↦ decide (p < v ∧ (uMin = 0 ∨ v < uMin))).length =
      (allPos.filter fun v ↦ decide (p < v)).length ∧
    (allPos.filter fun v ↦ decide (uMin ≠ 0 ∧ uMin ≤ v)).sum +
      (allPos.filter fun v ↦ decide (p < v ∧ (uMin = 0 ∨ v < uMin))).sum =
      (allPos.filter fun v ↦ decide (p < v)).sum) ∧
    ((allPos.filter fun v ↦ decide (p < v)).length +
      (allPos.filter fun v ↦ decide (v = p)).length =
      (allPos.filter fun v ↦ decide (p ≤ v)).length ∧
    (allPos.filter fun v ↦ decide (p < v)).sum +
      (allPos.filter fun v ↦ decide (v = p)).sum =
      (allPos.filter fun v ↦ decide (p ≤ v)).sum) := by
  have hdisj1 : ∀ v ∈ allPos,
      (decide (uMin ≠ 0 ∧ uMin ≤ v) && decide (p < v ∧ (uMin = 0 ∨ v < uMin))) = false := by
    intro v _; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : uMin ≠ 0 ∧ uMin ≤ v
    · right; rintro ⟨_, h0 | hlt⟩
      · exact h1.1 h0
      · linarith [h1.2]
    · exact Or.inl h1
  have hor1 : (allPos.filter fun v ↦
      decide (uMin ≠ 0 ∧ uMin ≤ v) || decide (p < v ∧ (uMin = 0 ∨ v < uMin))) =
      allPos.filter (fun v ↦ decide (p < v)) := by
    refine List.filter_congr fun v _ ↦ Bool.eq_iff_iff.mpr ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨fun h ↦ ?_, fun hpv ↦ ?_⟩
    · rcases h with ⟨hu0, huv⟩ | ⟨hpv, _⟩
      · rcases hpu with rfl | hpu'
        · exact absurd rfl hu0
        · exact hpu'.trans_le huv
      · exact hpv
    · by_cases hu0 : uMin = 0
      · exact Or.inr ⟨hpv, Or.inl hu0⟩
      · rcases lt_or_ge v uMin with hlt | hge
        · exact Or.inr ⟨hpv, Or.inr hlt⟩
        · exact Or.inl ⟨hu0, hge⟩
  have hdisj2 : ∀ v ∈ allPos, (decide (p < v) && decide (v = p)) = false := by
    intro v _; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : p < v
    · right; linarith
    · exact Or.inl h1
  have hor2 : (allPos.filter fun v ↦ decide (p < v) || decide (v = p)) =
      allPos.filter (fun v ↦ decide (p ≤ v)) := by
    refine List.filter_congr fun v _ ↦ Bool.eq_iff_iff.mpr ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ h.elim le_of_lt (fun h ↦ h ▸ le_rfl),
      fun h ↦ (lt_or_eq_of_le h).imp_right Eq.symm⟩
  obtain ⟨hl1, hs1⟩ := filter_disj_length_and_sum _ _ allPos hdisj1
  obtain ⟨hl2, hs2⟩ := filter_disj_length_and_sum _ _ allPos hdisj2
  rw [hor1] at hl1 hs1; rw [hor2] at hl2 hs2; exact ⟨⟨hl1, hs1⟩, ⟨hl2, hs2⟩⟩

private lemma algDivideConquerLoop_eq_optTau {α : ℝ} (hα : 0 ≤ α)
    (pivot : (xs : List ℝ) → xs ≠ [] → ℝ) (hpivot : ∀ xs (h : xs ≠ []), pivot xs h ∈ xs)
    {x : EuclideanSpace ℝ (Fin m)} (hx : α < l1Norm x) :
    ∀ (fuel : ℕ) (xs : List ℝ) (lMax uMin nuTilde : ℝ) (nNuTilde : ℕ),
      let allPos := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
      xs.length < fuel →
      xs.Perm (allPos.filter fun v ↦ decide (lMax < v ∧ (uMin = 0 ∨ v < uMin))) →
      nuTilde = (allPos.filter fun v ↦ decide (uMin ≠ 0 ∧ uMin ≤ v)).sum →
      nNuTilde = (allPos.filter fun v ↦ decide (uMin ≠ 0 ∧ uMin ≤ v)).length →
      0 ≤ lMax → lMax < optTau α x → (uMin = 0 ∨ optTau α x ≤ uMin) →
      algDivideConquerLoop α pivot fuel xs lMax uMin nuTilde nNuTilde = optTau α x
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _ => by omega
  | fuel + 1, xs, lMax, uMin, nuTilde, nNuTilde, hfuel, hperm, hnu, hnNu, hl0, hlτ, huτ => by
    set allPos := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
    set τ := optTau α x
    obtain ⟨htau0, htau1, htau_deriv⟩ := hasDerivAt_psi_optTau_eq_zero hα hx
    rw [algDivideConquerLoop_succ]; split_ifs with hxs
    · subst hxs
      have hnil := hperm.symm.eq_nil
      obtain ⟨k₀, hk₀⟩ := exists_max_abs (pos_dim_of_lt_l1Norm hα hx) x
      have hu_ne : uMin ≠ 0 := by
        intro hu0
        have hmem_filt : |x k₀| ∈ allPos.filter
            (fun v ↦ decide (lMax < v ∧ (uMin = 0 ∨ v < uMin))) := by
          simp only [allPos, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
          exact ⟨⟨⟨k₀, rfl⟩, (htau0.trans_le (htau1.trans hk₀)).ne'⟩,
            hlτ.trans_le (htau1.trans hk₀), Or.inl hu0⟩
        rw [hnil] at hmem_filt; simp at hmem_filt
      have hτu : τ ≤ uMin := huτ.resolve_left hu_ne
      have hfilt_eq : allPos.filter (fun v ↦ decide (uMin ≠ 0 ∧ uMin ≤ v)) =
          allPos.filter (fun v ↦ decide (τ ≤ v)) := by
        refine List.filter_congr fun v hv ↦ Bool.eq_iff_iff.mpr ?_
        simp only [decide_eq_true_eq]
        refine ⟨fun ⟨_, huv⟩ ↦ hτu.trans huv, fun hτv ↦ ⟨hu_ne, ?_⟩⟩
        by_contra hlt_u
        have hmem_filt : v ∈ allPos.filter
            (fun v ↦ decide (lMax < v ∧ (uMin = 0 ∨ v < uMin))) := by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨hv, hlτ.trans_le hτv, Or.inr (not_le.mp hlt_u)⟩
        rw [hnil] at hmem_filt; simp at hmem_filt
      obtain ⟨hcard_eq, hsum_eq⟩ := allPos_filter_ge_card_and_sum x htau0
      have hcard_ne : (activeSet x τ).card ≠ 0 := by
        have := pos_card_activeSet_optTau hα hx; dsimp only [τ]; omega
      have ht₀_eq : (nuTilde - α) / (nNuTilde : ℝ) = τ := by
        rw [hnu, hnNu, hfilt_eq, hsum_eq, hcard_eq, div_eq_iff (Nat.cast_ne_zero.mpr hcard_ne)]
        linarith
      dsimp only; simp only [ht₀_eq, hlτ, hτu, and_self, ↓reduceIte]
    · set p := pivot xs hxs; have hp_mem : p ∈ xs := hpivot xs hxs
      have hp_filt := hperm.mem_iff.mp hp_mem
      simp only [List.mem_filter, decide_eq_true_eq] at hp_filt
      obtain ⟨_, hlp, hpu⟩ := hp_filt; have hp_pos : 0 < p := hl0.trans_lt hlp
      let lower := xs.filter fun v ↦ decide (v < p)
      let upper := xs.filter fun v ↦ decide (p < v)
      let nP := xs.count p; let nu := upper.sum; let nNu := upper.length
      have hupper_perm : upper.Perm
          (allPos.filter fun v ↦ decide (p < v ∧ (uMin = 0 ∨ v < uMin))) :=
        filter_perm_of_imp hperm fun v ↦ Bool.eq_iff_iff.mpr (by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hlp.trans h1, h3⟩⟩)
      have hnP_eq : nP = (allPos.filter fun v ↦ decide (v = p)).length := by
        rw [show nP = xs.count p from rfl, count_eq_length_filter_eq]
        exact (filter_perm_of_imp hperm fun v ↦ Bool.eq_iff_iff.mpr (by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, h1 ▸ hlp, h1 ▸ hpu⟩⟩)).length_eq
      obtain ⟨⟨hgt_len0, hgt_sum0⟩, ⟨hge_len0, hge_sum0⟩⟩ := allPos_gt_and_ge_split allPos hpu
      have hgt_p_len : nNuTilde + nNu = (allPos.filter fun v ↦ decide (p < v)).length := by
        dsimp only [nNu]; rw [hnNu, hupper_perm.length_eq, hgt_len0]
      have hgt_p_sum : nuTilde + nu = (allPos.filter fun v ↦ decide (p < v)).sum := by
        dsimp only [nu]; rw [hnu, hupper_perm.sum_eq, hgt_sum0]
      obtain ⟨hcard_p, hsum_p⟩ := allPos_filter_ge_card_and_sum x hp_pos
      have hpsi_deriv_eq : -(nuTilde + nu) + ((nNuTilde + nNu : ℕ) : ℝ) * p + α =
          deriv (psi α x) p := by
        have hcancel : -((allPos.filter fun v ↦ decide (v = p)).sum) +
            ((allPos.filter fun v ↦ decide (v = p)).length : ℝ) * p = 0 := by
          rw [filter_eq_sum_eq_mul_length p allPos]; ring
        have hlen_split : ((allPos.filter fun v ↦ decide (p ≤ v)).length : ℝ) =
            ((allPos.filter fun v ↦ decide (p < v)).length : ℝ) +
              ((allPos.filter fun v ↦ decide (v = p)).length : ℝ) := by
          rw [← Nat.cast_add, hge_len0]
        rw [(hasDerivAt_psi α x hp_pos).deriv, ← hcard_p, ← hsum_p, hlen_split, ← hge_sum0,
          hgt_p_len, hgt_p_sum]; linarith
      dsimp only; rw [hpsi_deriv_eq]; split_ifs with hderiv_neg
      · exact algDivideConquerLoop_eq_optTau hα pivot hpivot hx fuel upper p uMin nuTilde nNuTilde
          ((length_filter_lt_of_mem (by simp) xs hp_mem).trans_le (Nat.le_of_lt_succ hfuel))
          hupper_perm hnu hnNu hp_pos.le
          ((deriv_psi_lt_zero_iff hα hx hp_pos).mp hderiv_neg) huτ
      · have hτp : τ ≤ p := not_lt.mp fun hlt ↦
          hderiv_neg ((deriv_psi_lt_zero_iff hα hx hp_pos).mpr hlt)
        have hlower_perm : lower.Perm
            (allPos.filter fun v ↦ decide (lMax < v ∧ (p = 0 ∨ v < p))) :=
          filter_perm_of_imp hperm fun v ↦ Bool.eq_iff_iff.mpr (by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨fun h ↦ ⟨h.2.1, Or.inr h.1⟩, fun h ↦ ?_⟩
            have hvp : v < p := h.2.resolve_left hp_pos.ne'
            refine ⟨hvp, ⟨h.1, ?_⟩⟩
            rcases hpu with rfl | hpu'
            · exact Or.inl rfl
            · exact Or.inr (hvp.trans hpu'))
        have hfilt_p : (allPos.filter fun v ↦ decide (p ≠ 0 ∧ p ≤ v)) =
            allPos.filter (fun v ↦ decide (p ≤ v)) :=
          List.filter_congr fun v _ ↦ Bool.eq_iff_iff.mpr (by simp [hp_pos.ne'])
        exact algDivideConquerLoop_eq_optTau hα pivot hpivot hx fuel lower lMax p
          (nuTilde + nu + p * (nP : ℝ)) (nNuTilde + nNu + nP)
          ((length_filter_lt_of_mem (by simp) xs hp_mem).trans_le (Nat.le_of_lt_succ hfuel))
          hlower_perm
          (by rw [hfilt_p, hgt_p_sum, hnP_eq, ← filter_eq_sum_eq_mul_length p allPos, hge_sum0])
          (by rw [hfilt_p, hgt_p_len, hnP_eq, hge_len0]) hl0 hlτ (Or.inr hτp)

/-- The divide-and-conquer Algorithm 5 (`main.tex:652–690`, Appendix B) computes the exact
optimal threshold `optTau α x` for `0 ≤ α` and any valid pivot selector `pivot`. -/
theorem algDivideConquerTau_eq_optTau {α : ℝ} (hα : 0 ≤ α)
    (pivot : (xs : List ℝ) → xs ≠ [] → ℝ) (hpivot : ∀ xs (h : xs ≠ []), pivot xs h ∈ xs)
    (x : EuclideanSpace ℝ (Fin m)) :
    algDivideConquerTau α pivot x = optTau α x := by
  rw [algDivideConquerTau_def]; split_ifs with hx
  · exact ((optTau_eq_zero_iff hα x).mpr hx).symm
  · have hx' : α < l1Norm x := not_le.mp hx
    obtain ⟨htau0, _, _⟩ := hasDerivAt_psi_optTau_eq_zero hα hx'
    set allPos := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
    have hperm0 : allPos.Perm
        (allPos.filter fun v ↦ decide ((0 : ℝ) < v ∧ ((0 : ℝ) = 0 ∨ v < (0 : ℝ)))) := by
      refine List.Perm.of_eq ?_
      have htrue : allPos.filter
          (fun v ↦ decide ((0 : ℝ) < v ∧ ((0 : ℝ) = 0 ∨ v < (0 : ℝ)))) =
          allPos.filter (fun _ ↦ true) := by
        refine List.filter_congr fun v hv ↦ Bool.eq_iff_iff.mpr ?_
        simp only [allPos, List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at hv
        obtain ⟨⟨k, rfl⟩, hne⟩ := hv
        have hpos : 0 < |x k| := lt_of_le_of_ne (abs_nonneg _) hne.symm
        simp only [decide_eq_true_eq]; exact iff_true_intro ⟨hpos, Or.inl trivial⟩
      rw [htrue, List.filter_true]
    exact algDivideConquerLoop_eq_optTau hα pivot hpivot hx' (allPos.length + 1) allPos 0 0 0 0
      (Nat.lt_succ_self _) hperm0 (by simp) (by simp) le_rfl htau0 (Or.inl rfl)

/-- The divide-and-conquer Algorithm 5 (`main.tex:652–690`, Appendix B) computes the exact
proximal operator `proxLinfty α x` for `0 ≤ α` and any valid pivot selector `pivot`. -/
theorem algDivideConquer_eq_proxLinfty {α : ℝ} (hα : 0 ≤ α)
    (pivot : (xs : List ℝ) → xs ≠ [] → ℝ) (hpivot : ∀ xs (h : xs ≠ []), pivot xs h ∈ xs)
    (x : EuclideanSpace ℝ (Fin m)) :
    algDivideConquer α pivot x = proxLinfty α x := by
  rw [algDivideConquer_def, proxLinfty_def]; split_ifs with hx
  · rw [(optTau_eq_zero_iff hα x).mpr hx, vecSigmaClamp_zero]
  · rw [algDivideConquerTau_eq_optTau hα pivot hpivot x]

/-- The output of Algorithm 5 (`main.tex:652–690`, Appendix B) satisfies `IsProxLinfty α x`. -/
theorem algDivideConquer_isProxLinfty {α : ℝ} (hα : 0 ≤ α)
    (pivot : (xs : List ℝ) → xs ≠ [] → ℝ) (hpivot : ∀ xs (h : xs ≠ []), pivot xs h ∈ xs)
    (x : EuclideanSpace ℝ (Fin m)) :
    IsProxLinfty α x (algDivideConquer α pivot x) := by
  rw [algDivideConquer_eq_proxLinfty hα pivot hpivot x]
  exact proxLinfty_isProxLinfty hα x

end Algorithm5DivideConquer

end Papers.arxiv_2408_11211
