module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mass Conditions and Cluster-Pair Domination

Structural consequences of the separated-sign Condition (`SimpleMassCondition`) and the
magnitude-ordered Condition (`OrderMassCondition`) from `arXiv:2402.07316`:

* `SimpleMassCondition` implies `OrderMassCondition` (`simpleMassCondition_to_orderMassCondition`).
* Under `OrderMassCondition` with `n < κ`, every nonempty subset has nonzero mass controlled by its
  largest-magnitude element (`OrderMassCondition.subsetMass_bounds`) and hence
  `NoTranslationCondition` (`OrderMassCondition.noTranslation`,
  `SimpleMassCondition.noTranslation`).
* Cluster-pair weight domination (`OrderMassCondition.clusterPair_domination`) and the resulting
  `NoSpiralCondition` for `4 * n ^ 4 < κ` (`OrderMassCondition.noSpiral`,
  `SimpleMassCondition.noSpiral`).

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Condition 1 (`\label{cond:sumnonzero}`, L166–168), Condition 2 (`\label{cond:nospiral}`,
  L170–183), Condition 10 (`\label{simplecondition}`, L445–447), and Condition 14
  (`\label{morecomplexcondition}`, L592–594), including the weight-domination estimates used in
  Section 6 (L566–575).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

section MassConditions

/-- Any separated-sign mass configuration `SimpleMassCondition κ h m` satisfies the
magnitude-ordered condition `OrderMassCondition κ m`. -/
theorem simpleMassCondition_to_orderMassCondition {n : ℕ} {κ : ℝ} {h : ℕ} {m : Fin n → ℝ}
    (hm : SimpleMassCondition κ h m) :
    OrderMassCondition κ m := by
  classical
  obtain ⟨_, hneg, hpos, hgap⟩ := simpleMassCondition_iff.mp hm
  have hne : ∀ i : Fin n, m i ≠ 0 := fun i ↦ by
    by_cases hi : i.val < h
    · exact (hneg i hi).ne
    · exact (hpos i (Nat.le_of_not_lt hi)).ne'
  let r : Fin n → Fin n → Prop := fun a b ↦ |m a| < |m b| ∨ (|m a| = |m b| ∧ a ≤ b)
  have hr_trans : IsTrans (Fin n) r := ⟨fun a b c hab hbc ↦ by
    rcases hab with hlt | ⟨heq, hle⟩ <;> rcases hbc with hlt' | ⟨heq', hle'⟩
    · exact Or.inl (hlt.trans hlt')
    · exact Or.inl (heq' ▸ hlt)
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq.trans heq', hle.trans hle'⟩⟩
  have hr_anti : Std.Antisymm r := ⟨fun a b hab hba ↦ by
    rcases hab with hlt | ⟨heq, hle⟩ <;> rcases hba with hlt' | ⟨heq', hle'⟩
    · exact False.elim (lt_asymm hlt hlt')
    · exact False.elim (lt_irrefl |m a| (heq' ▸ hlt))
    · exact False.elim (lt_irrefl |m b| (heq ▸ hlt'))
    · exact le_antisymm hle hle'⟩
  have hr_tot : Std.Total r := ⟨fun a b ↦ by
    rcases lt_trichotomy |m a| |m b| with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hle
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
    · exact Or.inr (Or.inl hgt)⟩
  let s : List (Fin n) := Finset.univ.sort r
  have hs_nodup : s.Nodup := Finset.sort_nodup Finset.univ r
  have hs_len : s.length = n := by simp [s]
  let f : Fin n → Fin n := fun i ↦ s[i.val]'(by rw [hs_len]; exact i.isLt)
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <|
    hs_nodup.getElem_inj_iff.mp (by simpa [f] using hij)
  let σ : Fin n ≃ Fin n :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hmono : Monotone (fun i ↦ |m (σ i)|) := by
    intro a b hab
    have hsorted : s.Pairwise r := Finset.pairwise_sort Finset.univ r
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hrab := (List.pairwise_iff_getElem.mp hsorted) a.val b.val
        (by rw [hs_len]; exact a.isLt) (by rw [hs_len]; exact b.isLt) hlt
      rcases hrab with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
  refine orderMassCondition_iff.mpr ⟨hne, σ, hmono, fun i hi hsign ↦ ?_⟩
  let a := σ ⟨i, by omega⟩
  let b := σ ⟨i + 1, hi⟩
  by_cases hκ1 : 1 ≤ κ
  · have hneg_a : a.val < h := by
      by_contra ha
      have ha_pos : 0 < m a := hpos a (Nat.le_of_not_lt ha)
      by_cases hb : b.val < h
      · have hb_neg : m b < 0 := hneg b hb
        have hκ_ab : κ * |m b| < m a := hgap b a hb (Nat.le_of_not_lt ha)
        have hle_ab : |m a| ≤ |m b| := hmono (Fin.mk_le_mk.mpr (Nat.le_succ i))
        have hma : |m a| = m a := abs_of_pos ha_pos
        have hbpos : 0 < |m b| := abs_pos.mpr (hne b)
        nlinarith
      · have hb_pos : 0 < m b := hpos b (Nat.le_of_not_lt hb)
        have hmul : 0 < m a * m b := mul_pos ha_pos hb_pos
        linarith
    have hpos_b : h ≤ b.val := by
      by_contra hb
      have ha_neg : m a < 0 := hneg a hneg_a
      have hb_neg : m b < 0 := hneg b (Nat.lt_of_not_ge hb)
      have hmul : 0 < m a * m b := mul_pos_of_neg_of_neg ha_neg hb_neg
      linarith
    have hlt := hgap a b hneg_a hpos_b
    rwa [abs_of_pos (hpos b hpos_b)]
  · have hle_ab : |m a| ≤ |m b| := hmono (Fin.mk_le_mk.mpr (Nat.le_succ i))
    have hapos : 0 < |m a| := abs_pos.mpr (hne a)
    nlinarith

/-- Any two indices ordered under an `OrderMassCondition` with opposite signs have a multiplicative
gap $\kappa |m(\sigma i)| < |m(\sigma j)|$. -/
private lemma orderMass_opp_sign_lt {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hne : ∀ i : Fin n, m i ≠ 0) (σ : Fin n ≃ Fin n)
    (hmono : Monotone (fun i ↦ |m (σ i)|))
    (hgap : ∀ (i : ℕ) (hi : i + 1 < n),
      m (σ ⟨i, by omega⟩) * m (σ ⟨i + 1, hi⟩) < 0 →
      κ * |m (σ ⟨i, by omega⟩)| < |m (σ ⟨i + 1, hi⟩)|)
    {i j : Fin n} (hij : i < j) (hsign : m (σ i) * m (σ j) < 0) :
    κ * |m (σ i)| < |m (σ j)| := by
  have hex_flip : ∃ r : ℕ, ∃ hr : r + 1 < n,
      i.val ≤ r ∧ r + 1 ≤ j.val ∧
      m (σ ⟨r, by omega⟩) * m (σ ⟨r + 1, hr⟩) < 0 := by
    by_contra hnone
    push Not at hnone
    have hsame : ∀ t : ℕ, ∀ ht : t < n, i.val ≤ t → t ≤ j.val →
        0 < m (σ ⟨t, ht⟩) * m (σ i) := by
      intro t ht hit htj
      induction t with
      | zero =>
        have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hit
        have hieq : (⟨0, ht⟩ : Fin n) = i := Fin.ext hi0.symm
        rw [hieq]
        exact mul_self_pos.mpr (hne (σ i))
      | succ t ih =>
        rcases eq_or_lt_of_le hit with heq | hlt
        · have hieq : (⟨t + 1, ht⟩ : Fin n) = i := Fin.ext heq.symm
          rw [hieq]
          exact mul_self_pos.mpr (hne (σ i))
        · have ht_lt : t < n := by omega
          have ih_t := ih ht_lt (by omega) (by omega)
          have hstep : 0 ≤ m (σ ⟨t, ht_lt⟩) * m (σ ⟨t + 1, ht⟩) :=
            hnone t ht (by omega) htj
          have hne_step : m (σ ⟨t, ht_lt⟩) * m (σ ⟨t + 1, ht⟩) ≠ 0 :=
            mul_ne_zero (hne _) (hne _)
          have hstep_pos : 0 < m (σ ⟨t, ht_lt⟩) * m (σ ⟨t + 1, ht⟩) :=
            lt_of_le_of_ne hstep hne_step.symm
          have hsq : 0 < m (σ ⟨t, ht_lt⟩) ^ 2 := sq_pos_of_ne_zero (hne _)
          nlinarith [mul_pos ih_t hstep_pos]
    have hpos := hsame j.val j.isLt hij.le le_rfl
    have hfin : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.eta j j.isLt
    rw [hfin, mul_comm] at hpos
    linarith
  rcases hex_flip with ⟨r, hr, hir, hrj, hflip⟩
  have hgap_r := hgap r hr hflip
  have h1 : |m (σ i)| ≤ |m (σ ⟨r, by omega⟩)| := hmono (Fin.mk_le_mk.mpr hir)
  have h2 : |m (σ ⟨r + 1, hr⟩)| ≤ |m (σ j)| := hmono (Fin.mk_le_mk.mpr hrj)
  by_cases hκ : 0 ≤ κ
  · nlinarith
  · have hi_nn : 0 ≤ |m (σ i)| := abs_nonneg _
    have hj_pos : 0 < |m (σ j)| := abs_pos.mpr (hne (σ j))
    nlinarith

/-- Under `OrderMassCondition κ m` with `n < κ`, every nonempty subset `S` has nonzero total mass,
controlled by its top index in the `σ`-ordering. -/
theorem OrderMassCondition.subsetMass_bounds {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : (n : ℝ) < κ) (hm : OrderMassCondition κ m) :
    ∃ σ : Fin n ≃ Fin n,
      Monotone (fun i ↦ |m (σ i)|) ∧
      (∀ {i j : Fin n}, i < j → m (σ i) * m (σ j) < 0 → κ * |m (σ i)| < |m (σ j)|) ∧
      ∀ {S : Finset (Fin n)} (hS : S.Nonempty),
        let k_top : Fin n := (S.image σ.symm).max' (hS.image σ.symm)
        σ k_top ∈ S ∧
        (∀ x ∈ S, σ.symm x ≤ k_top) ∧
        (0 < subsetMass m S * m (σ k_top)) ∧
        (1 - (n : ℝ) / κ) * |m (σ k_top)| ≤ |subsetMass m S| ∧
        |subsetMass m S| ≤ (n : ℝ) * |m (σ k_top)| := by
  classical
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp hm
  have hopp : ∀ {i j : Fin n}, i < j → m (σ i) * m (σ j) < 0 → κ * |m (σ i)| < |m (σ j)| :=
    fun hij hsign ↦ orderMass_opp_sign_lt hne σ hmono hgap hij hsign
  refine ⟨σ, hmono, hopp, fun {S} hS ↦ ?_⟩
  let k_top : Fin n := (S.image σ.symm).max' (hS.image σ.symm)
  have hk_mem : σ k_top ∈ S := by
    have hk := Finset.max'_mem (S.image σ.symm) (hS.image σ.symm)
    rcases Finset.mem_image.mp hk with ⟨x, hxS, hxk⟩
    dsimp only [k_top]
    rwa [← hxk, Equiv.apply_symm_apply]
  have hk_max : ∀ x ∈ S, σ.symm x ≤ k_top := fun x hx ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  have hκ_pos : 0 < κ := (Nat.cast_nonneg n).trans_lt hκ
  have hk_ne : m (σ k_top) ≠ 0 := hne _
  have hk_abs_pos : 0 < |m (σ k_top)| := abs_pos.mpr hk_ne
  let sgn : ℝ := if 0 < m (σ k_top) then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : sgn * m (σ k_top) = |m (σ k_top)| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hk_ne)]
  have hlower_each : ∀ x ∈ S.erase (σ k_top), -(|m (σ k_top)| / κ) ≤ sgn * m x := by
    intro x hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    have hxne : x ≠ σ k_top := Finset.ne_of_mem_erase hx
    by_cases hsame : 0 ≤ sgn * m x
    · have : 0 ≤ |m (σ k_top)| / κ := by positivity
      linarith
    · push Not at hsame
      have hsign : m (σ (σ.symm x)) * m (σ k_top) < 0 := by
        rw [Equiv.apply_symm_apply]
        dsimp [sgn] at hsame
        split_ifs at hsame with hpos
        · rw [one_mul] at hsame; exact mul_neg_of_neg_of_pos hsame hpos
        · rw [neg_one_mul, neg_lt_zero] at hsame
          exact mul_neg_of_pos_of_neg hsame (lt_of_le_of_ne (not_lt.mp hpos) hk_ne)
      have hxlt : σ.symm x < k_top :=
        lt_of_le_of_ne (hk_max x hxS) fun h ↦ hxne (by rw [← h, Equiv.apply_symm_apply])
      have hlt := hopp hxlt hsign
      rw [Equiv.apply_symm_apply] at hlt
      have habs : |m x| = -(sgn * m x) := by
        dsimp [sgn] at hsame ⊢
        split_ifs at hsame ⊢
        · rw [one_mul] at hsame ⊢; exact abs_of_neg hsame
        · rw [neg_one_mul, neg_lt_zero] at hsame
          rw [neg_one_mul, neg_neg, abs_of_pos hsame]
      rw [habs] at hlt
      have hdiv : -(sgn * m x) < |m (σ k_top)| / κ := (lt_div_iff₀ hκ_pos).mpr (by linarith)
      linarith
  have hlower : (1 - (n : ℝ) / κ) * |m (σ k_top)| ≤ sgn * subsetMass m S := by
    rw [subsetMass_apply, Finset.mul_sum, ← Finset.add_sum_erase S _ hk_mem, hsgn_mul]
    have hsum_er :
        -((S.erase (σ k_top)).card : ℝ) * (|m (σ k_top)| / κ) ≤
          ∑ x ∈ S.erase (σ k_top), sgn * m x := by
      calc -((S.erase (σ k_top)).card : ℝ) * (|m (σ k_top)| / κ)
          = ∑ _ ∈ S.erase (σ k_top), -(|m (σ k_top)| / κ) := by simp [neg_mul]
        _ ≤ ∑ x ∈ S.erase (σ k_top), sgn * m x := Finset.sum_le_sum hlower_each
    have hcard_le : ((S.erase (σ k_top)).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hnonneg_div : 0 ≤ |m (σ k_top)| / κ := by positivity
    have hn_le : -((n : ℝ) * (|m (σ k_top)| / κ)) ≤
        -((S.erase (σ k_top)).card : ℝ) * (|m (σ k_top)| / κ) := by nlinarith
    have hring : (1 - (n : ℝ) / κ) * |m (σ k_top)| =
        |m (σ k_top)| - (n : ℝ) * (|m (σ k_top)| / κ) := by ring
    linarith
  have hpos_factor : 0 < 1 - (n : ℝ) / κ := by
    rw [sub_pos, div_lt_one hκ_pos]; exact hκ
  have hpos_sgn : 0 < sgn * subsetMass m S := lt_of_lt_of_le (mul_pos hpos_factor hk_abs_pos) hlower
  have hupper : |subsetMass m S| ≤ (n : ℝ) * |m (σ k_top)| := by
    rw [subsetMass_apply]
    calc |∑ x ∈ S, m x| ≤ ∑ x ∈ S, |m x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S, |m (σ k_top)| := Finset.sum_le_sum fun x hx ↦ by
          simpa using hmono (hk_max x hx)
      _ = (S.card : ℝ) * |m (σ k_top)| := by simp
      _ ≤ (n : ℝ) * |m (σ k_top)| := by
          gcongr
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have habs_eq : |subsetMass m S| = sgn * subsetMass m S := by
    calc |subsetMass m S|
        = |sgn| * |subsetMass m S| := by
          rw [show |sgn| = 1 from by dsimp [sgn]; split_ifs <;> norm_num, one_mul]
      _ = |sgn * subsetMass m S| := (abs_mul _ _).symm
      _ = sgn * subsetMass m S := abs_of_pos hpos_sgn
  refine ⟨hk_mem, hk_max, ?_, habs_eq ▸ hlower, hupper⟩
  have hmul_pos : 0 < (sgn * subsetMass m S) * (sgn * m (σ k_top)) :=
    mul_pos hpos_sgn (hsgn_mul ▸ hk_abs_pos)
  calc 0 < (sgn * subsetMass m S) * (sgn * m (σ k_top)) := hmul_pos
    _ = sgn ^ 2 * (subsetMass m S * m (σ k_top)) := by ring
    _ = subsetMass m S * m (σ k_top) := by rw [hsgn_sq, one_mul]

/-- Under `OrderMassCondition κ m` with `n < κ`, every nonempty subset has nonzero mass. -/
theorem OrderMassCondition.noTranslation {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : (n : ℝ) < κ) (hm : OrderMassCondition κ m) :
    NoTranslationCondition m := by
  obtain ⟨_, _, _, hsub⟩ := hm.subsetMass_bounds hκ
  refine noTranslationCondition_iff.mpr fun S hS ↦ ?_
  obtain ⟨_, _, hpos, _, _⟩ := hsub hS
  intro h0
  rw [subsetMass_apply] at hpos
  rw [h0, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- Core cluster-pair weight domination under `OrderMassCondition κ m`: given $k \ge 2$ nonempty
pairwise disjoint subsets $S_0, \dots, S_{k-1}$, there is a positive constant $P > 0$ such that
the total weighted pair sum $D = \sum_{a < b} \Omega_a \Omega_b$ satisfies
$|D| \ge ( (1 - n/\kappa)^2 - k^2 n^2 / \kappa ) P$ and every pairwise product satisfies
$|\Omega_a \Omega_b| \le n^2 P$. -/
theorem OrderMassCondition.clusterPair_domination {n k : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : (n : ℝ) < κ) (hm : OrderMassCondition κ m) (hk : 2 ≤ k)
    {S : Fin k → Finset (Fin n)} (hS_ne : ∀ i, (S i).Nonempty)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    ∃ (c₁ c₂ : Fin k) (P : ℝ), c₁ ≠ c₂ ∧ 0 < P ∧
      let Ω := fun i ↦ subsetMass m (S i)
      let D := ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0
      (∀ i j : Fin k, i ≠ j → |Ω i * Ω j| ≤ (n : ℝ) ^ 2 * P) ∧
      (∀ i j : Fin k, i ≠ j → (Ω i * Ω j) * (Ω c₁ * Ω c₂) < 0 →
        |Ω i * Ω j| ≤ ((n : ℝ) ^ 2 / κ) * P) ∧
      ((1 - (n : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ) * P ≤ |D| ∧
      (0 < Ω c₁ * Ω c₂ →
        ((1 - (n : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ) * P ≤ D) ∧
      (Ω c₁ * Ω c₂ < 0 →
        ((1 - (n : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ) * P ≤ -D) := by
  classical
  obtain ⟨hne, _, _, _⟩ := orderMassCondition_iff.mp hm
  obtain ⟨σ, hmono, hopp, hsub⟩ := hm.subsetMass_bounds hκ
  let k_top : Fin k → Fin n := fun i ↦ ((S i).image σ.symm).max' ((hS_ne i).image σ.symm)
  have hkt_inj : Function.Injective k_top := by
    intro a b hab
    by_contra hne_ab
    have ha_mem : σ (k_top a) ∈ S a := (hsub (hS_ne a)).1
    have hb_mem : σ (k_top b) ∈ S b := (hsub (hS_ne b)).1
    rw [hab] at ha_mem
    exact Finset.disjoint_left.mp (hS_disj hne_ab) ha_mem hb_mem
  have hfin_k : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Pick `c₁` maximizing `k_top` over `Finset.univ`, and `c₂` over `univ.erase c₁`.
  obtain ⟨c₁, _, hc₁⟩ := Finset.exists_max_image Finset.univ k_top hfin_k
  have her_ne : (Finset.univ.erase c₁ : Finset (Fin k)).Nonempty := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = c₁
    · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
      simp [← h0, Fin.ext_iff] at h
    · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩
  obtain ⟨c₂, hc₂_mem, hc₂⟩ := Finset.exists_max_image (Finset.univ.erase c₁) k_top her_ne
  have hc₁₂ : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂_mem).symm
  have hkt₂_lt_₁ : k_top c₂ < k_top c₁ :=
    lt_of_le_of_ne (hc₁ c₂ (Finset.mem_univ _)) (hkt_inj.ne hc₁₂.symm)
  have hkt_le_₂ : ∀ c : Fin k, c ≠ c₁ → k_top c ≤ k_top c₂ := fun c hne_c ↦
    hc₂ c (Finset.mem_erase.mpr ⟨hne_c, Finset.mem_univ _⟩)
  let M₁ := |m (σ (k_top c₁))|
  let M₂ := |m (σ (k_top c₂))|
  let P : ℝ := M₁ * M₂
  have hP_pos : 0 < P := mul_pos (abs_pos.mpr (hne _)) (abs_pos.mpr (hne _))
  have hκ_pos : 0 < κ := (Nat.cast_nonneg n).trans_lt hκ
  have h1nk_pos : 0 < 1 - (n : ℝ) / κ := by rw [sub_pos, div_lt_one hκ_pos]; exact hκ
  have hM_le_₁ : ∀ c : Fin k, |m (σ (k_top c))| ≤ M₁ := fun c ↦
    hmono (hc₁ c (Finset.mem_univ _))
  have hM_le_₂ : ∀ c : Fin k, c ≠ c₁ → |m (σ (k_top c))| ≤ M₂ := fun c hc ↦
    hmono (hkt_le_₂ c hc)
  have hΩ_upper : ∀ c : Fin k, |subsetMass m (S c)| ≤ (n : ℝ) * |m (σ (k_top c))| :=
    fun c ↦ (hsub (hS_ne c)).2.2.2.2
  have hΩ_lower : ∀ c : Fin k, (1 - (n : ℝ) / κ) * |m (σ (k_top c))| ≤ |subsetMass m (S c)| :=
    fun c ↦ (hsub (hS_ne c)).2.2.2.1
  have hΩ_sign : ∀ c : Fin k, 0 < subsetMass m (S c) * m (σ (k_top c)) :=
    fun c ↦ (hsub (hS_ne c)).2.2.1
  have hpair_upper : ∀ i j : Fin k, i ≠ j →
      |subsetMass m (S i) * subsetMass m (S j)| ≤ (n : ℝ) ^ 2 * P := by
    intro i j hij
    rw [abs_mul]
    have hi_le := hΩ_upper i
    have hj_le := hΩ_upper j
    have hmul_M : |m (σ (k_top i))| * |m (σ (k_top j))| ≤ P := by
      by_cases hi1 : i = c₁
      · subst hi1; exact mul_le_mul_of_nonneg_left (hM_le_₂ j hij.symm) (abs_nonneg _)
      · by_cases hj1 : j = c₁
        · subst hj1; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hM_le_₂ i hi1) (abs_nonneg _)
        · exact mul_le_mul (hM_le_₁ i) (hM_le_₂ j hj1) (abs_nonneg _) (abs_nonneg _)
    calc |subsetMass m (S i)| * |subsetMass m (S j)|
        ≤ ((n : ℝ) * |m (σ (k_top i))|) * ((n : ℝ) * |m (σ (k_top j))|) :=
          mul_le_mul hi_le hj_le (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * (|m (σ (k_top i))| * |m (σ (k_top j))|) := by ring
      _ ≤ (n : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hmul_M (by positivity)
  have hsame_sign_c : ∀ a b : Fin k,
      ((subsetMass m (S a) * subsetMass m (S b)) * (m (σ (k_top a)) * m (σ (k_top b))) > 0) := by
    intro a b
    have h1 := hΩ_sign a
    have h2 := hΩ_sign b
    nlinarith [mul_pos h1 h2]
  have hopp_pair : ∀ i j : Fin k, i ≠ j →
      (subsetMass m (S i) * subsetMass m (S j)) *
        (subsetMass m (S c₁) * subsetMass m (S c₂)) < 0 →
      |subsetMass m (S i) * subsetMass m (S j)| ≤ ((n : ℝ) ^ 2 / κ) * P := by
    intro i j hij hneg_prod
    have hsign_m : (m (σ (k_top i)) * m (σ (k_top j))) *
        (m (σ (k_top c₁)) * m (σ (k_top c₂))) < 0 := by
      have ha := hΩ_sign i; have hb := hΩ_sign j
      have hc := hΩ_sign c₁; have hd := hΩ_sign c₂
      have h1 : 0 < (subsetMass m (S i) * m (σ (k_top i))) *
          (subsetMass m (S j) * m (σ (k_top j))) := mul_pos ha hb
      have h2 : 0 < (subsetMass m (S c₁) * m (σ (k_top c₁))) *
          (subsetMass m (S c₂) * m (σ (k_top c₂))) := mul_pos hc hd
      nlinarith [mul_pos h1 h2]
    have hM_prod : |m (σ (k_top i))| * |m (σ (k_top j))| ≤ P / κ := by
      by_cases h12 : m (σ (k_top c₁)) * m (σ (k_top c₂)) < 0
      · -- Opposite signs at top two clusters: `(i, j)` must have same-sign tops!
        have hij_pos : 0 < m (σ (k_top i)) * m (σ (k_top j)) := by
          by_contra hle
          have hne0 : m (σ (k_top i)) * m (σ (k_top j)) ≠ 0 :=
            mul_ne_zero (hne _) (hne _)
          have hneg : m (σ (k_top i)) * m (σ (k_top j)) < 0 := lt_of_le_of_ne (not_lt.mp hle) hne0
          nlinarith [mul_pos_of_neg_of_neg hneg h12]
        have hic1 : i ≠ c₁ ∨ j ≠ c₁ := by
          by_contra hboth; push Not at hboth; exact hij (hboth.1.trans hboth.2.symm)
        -- Case split on whether `m (σ (k_top i))` has same sign as `c₁` or `c₂`.
        by_cases hic : m (σ (k_top i)) * m (σ (k_top c₁)) < 0
        · -- `i` and `j` both have opposite sign to `c₁` (same sign as `c₂`), so `i ≠ c₁, j ≠ c₁`.
          have hi1 : i ≠ c₁ := fun h ↦ by
            rw [h] at hic; linarith [sq_nonneg (m (σ (k_top c₁)))]
          have hj1 : j ≠ c₁ := fun h ↦ by
            rw [h] at hij_pos; nlinarith [sq_pos_of_ne_zero (hne (σ (k_top c₁)))]
          have hi_lt : k_top i < k_top c₁ :=
            lt_of_le_of_ne (hc₁ i (Finset.mem_univ _)) (hkt_inj.ne hi1)
          have hgap_i : κ * |m (σ (k_top i))| < M₁ := hopp hi_lt hic
          have hj_le : |m (σ (k_top j))| ≤ M₂ := hM_le_₂ j hj1
          have hle1 : |m (σ (k_top i))| ≤ M₁ / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
          calc |m (σ (k_top i))| * |m (σ (k_top j))|
              ≤ (M₁ / κ) * M₂ := mul_le_mul hle1 hj_le (abs_nonneg _) (by positivity)
            _ = P / κ := by dsimp [P]; ring
        · -- `i` has same sign as `c₁`; by `hij_pos`, `j` also has same sign as `c₁`.
          have hjc2 : m (σ (k_top j)) * m (σ (k_top c₂)) < 0 := by
            have hne_ic : m (σ (k_top i)) * m (σ (k_top c₁)) ≠ 0 :=
              mul_ne_zero (hne _) (hne _)
            have hic_pos : 0 < m (σ (k_top i)) * m (σ (k_top c₁)) :=
              lt_of_le_of_ne (not_lt.mp hic) hne_ic.symm
            have hsqi : 0 < m (σ (k_top i)) ^ 2 := sq_pos_of_ne_zero (hne _)
            have hjc1 : 0 < m (σ (k_top j)) * m (σ (k_top c₁)) := by
              nlinarith [mul_pos hij_pos hic_pos]
            have hsqc1 : 0 < m (σ (k_top c₁)) ^ 2 := sq_pos_of_ne_zero (hne _)
            nlinarith [mul_neg_of_pos_of_neg hjc1 h12]
          have hi_not_c2 : i ≠ c₂ := fun h ↦ by
            rw [h] at hic
            rw [mul_comm] at h12
            exact hic h12
          have hj_not_c2 : j ≠ c₂ := fun h ↦ by
            rw [h] at hjc2; linarith [sq_nonneg (m (σ (k_top c₂)))]
          rcases hic1 with hi1 | hj1
          · -- `i ≠ c₁` and `i ≠ c₂`, so `k_top i < k_top c₂`, and `i` is opposite to `c₂`!
            have hic2 : m (σ (k_top i)) * m (σ (k_top c₂)) < 0 := by
              have hne_ic : m (σ (k_top i)) * m (σ (k_top c₁)) ≠ 0 :=
                mul_ne_zero (hne _) (hne _)
              have hic_pos : 0 < m (σ (k_top i)) * m (σ (k_top c₁)) :=
                lt_of_le_of_ne (not_lt.mp hic) hne_ic.symm
              have hsqc1 : 0 < m (σ (k_top c₁)) ^ 2 := sq_pos_of_ne_zero (hne _)
              nlinarith [mul_neg_of_pos_of_neg hic_pos h12]
            have hi_lt2 : k_top i < k_top c₂ :=
              lt_of_le_of_ne (hkt_le_₂ i hi1) (hkt_inj.ne hi_not_c2)
            have hgap_i : κ * |m (σ (k_top i))| < M₂ := hopp hi_lt2 hic2
            have hle1 : |m (σ (k_top i))| ≤ M₂ / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
            calc |m (σ (k_top i))| * |m (σ (k_top j))|
                ≤ (M₂ / κ) * M₁ := mul_le_mul hle1 (hM_le_₁ j) (abs_nonneg _) (by positivity)
              _ = P / κ := by dsimp [P]; ring
          · -- `j ≠ c₁` and `j ≠ c₂`, so `k_top j < k_top c₂`!
            have hj_lt2 : k_top j < k_top c₂ :=
              lt_of_le_of_ne (hkt_le_₂ j hj1) (hkt_inj.ne hj_not_c2)
            have hgap_j : κ * |m (σ (k_top j))| < M₂ := hopp hj_lt2 hjc2
            have hle2 : |m (σ (k_top j))| ≤ M₂ / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
            calc |m (σ (k_top i))| * |m (σ (k_top j))|
                ≤ M₁ * (M₂ / κ) := mul_le_mul (hM_le_₁ i) hle2 (abs_nonneg _) (abs_nonneg _)
              _ = P / κ := by dsimp [P]; ring
      · -- Same signs at `c₁` and `c₂`, so `m(σ(k_top c₁))*m(σ(k_top c₂)) > 0`.
        have h12_pos : 0 < m (σ (k_top c₁)) * m (σ (k_top c₂)) :=
          lt_of_le_of_ne (not_lt.mp h12) (mul_ne_zero (hne _) (hne _)).symm
        have hij_neg : m (σ (k_top i)) * m (σ (k_top j)) < 0 := by
          nlinarith [sq_pos_of_ne_zero (hne (σ (k_top c₁))),
            sq_pos_of_ne_zero (hne (σ (k_top c₂)))]
        -- One of `i, j` has opposite sign to BOTH `c₁` and `c₂`!
        by_cases hic : m (σ (k_top i)) * m (σ (k_top c₂)) < 0
        · have hi1 : i ≠ c₁ := fun h ↦ by
            rw [h] at hic; linarith
          have hi2 : i ≠ c₂ := fun h ↦ by
            rw [h] at hic; linarith [sq_nonneg (m (σ (k_top c₂)))]
          have hi_lt2 : k_top i < k_top c₂ :=
            lt_of_le_of_ne (hkt_le_₂ i hi1) (hkt_inj.ne hi2)
          have hgap_i : κ * |m (σ (k_top i))| < M₂ := hopp hi_lt2 hic
          have hle1 : |m (σ (k_top i))| ≤ M₂ / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
          calc |m (σ (k_top i))| * |m (σ (k_top j))|
              ≤ (M₂ / κ) * M₁ := mul_le_mul hle1 (hM_le_₁ j) (abs_nonneg _) (by positivity)
            _ = P / κ := by dsimp [P]; ring
        · have hne_ic : m (σ (k_top i)) * m (σ (k_top c₂)) ≠ 0 :=
            mul_ne_zero (hne _) (hne _)
          have hic_pos : 0 < m (σ (k_top i)) * m (σ (k_top c₂)) :=
            lt_of_le_of_ne (not_lt.mp hic) hne_ic.symm
          have hjc2 : m (σ (k_top j)) * m (σ (k_top c₂)) < 0 := by
            nlinarith [sq_pos_of_ne_zero (hne (σ (k_top i)))]
          have hj1 : j ≠ c₁ := fun h ↦ by
            rw [h] at hjc2; exact h12 hjc2
          have hj2 : j ≠ c₂ := fun h ↦ by
            rw [h] at hjc2; linarith [sq_nonneg (m (σ (k_top c₂)))]
          have hj_lt2 : k_top j < k_top c₂ :=
            lt_of_le_of_ne (hkt_le_₂ j hj1) (hkt_inj.ne hj2)
          have hgap_j : κ * |m (σ (k_top j))| < M₂ := hopp hj_lt2 hjc2
          have hle2 : |m (σ (k_top j))| ≤ M₂ / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
          calc |m (σ (k_top i))| * |m (σ (k_top j))|
              ≤ M₁ * (M₂ / κ) := mul_le_mul (hM_le_₁ i) hle2 (abs_nonneg _) (abs_nonneg _)
            _ = P / κ := by dsimp [P]; ring
    rw [abs_mul]
    calc |subsetMass m (S i)| * |subsetMass m (S j)|
        ≤ ((n : ℝ) * |m (σ (k_top i))|) * ((n : ℝ) * |m (σ (k_top j))|) :=
          mul_le_mul (hΩ_upper i) (hΩ_upper j) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * (|m (σ (k_top i))| * |m (σ (k_top j))|) := by ring
      _ ≤ (n : ℝ) ^ 2 * (P / κ) := mul_le_mul_of_nonneg_left hM_prod (by positivity)
      _ = ((n : ℝ) ^ 2 / κ) * P := by ring
  -- Separate the dominant pair `{c₁, c₂}` from opposite-sign pairs in `D`.
  let Ω := fun i ↦ subsetMass m (S i)
  let D := ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0
  let sgnP : ℝ := if 0 < Ω c₁ * Ω c₂ then 1 else -1
  have hsgnP_sq : sgnP ^ 2 = 1 := by dsimp [sgnP]; split_ifs <;> norm_num
  have hsgnP_pos : 0 < sgnP * (Ω c₁ * Ω c₂) := by
    dsimp [sgnP]; split_ifs with h
    · simpa using h
    · have hne0 : Ω c₁ * Ω c₂ ≠ 0 := by
        have h1 : 0 < |Ω c₁| :=
          lt_of_lt_of_le (mul_pos h1nk_pos (abs_pos.mpr (hne _))) (hΩ_lower c₁)
        have h2 : 0 < |Ω c₂| :=
          lt_of_lt_of_le (mul_pos h1nk_pos (abs_pos.mpr (hne _))) (hΩ_lower c₂)
        exact mul_ne_zero (abs_pos.mp h1) (abs_pos.mp h2)
      have hneg := lt_of_le_of_ne (not_lt.mp h) hne0
      linarith
  have hc12_lower : (1 - (n : ℝ) / κ) ^ 2 * P ≤ sgnP * (Ω c₁ * Ω c₂) := by
    have heq : sgnP * (Ω c₁ * Ω c₂) = |Ω c₁| * |Ω c₂| := by
      rw [← abs_mul, show sgnP * (Ω c₁ * Ω c₂) = |sgnP * (Ω c₁ * Ω c₂)| from
        (abs_of_pos hsgnP_pos).symm]
      rw [abs_mul, show |sgnP| = 1 from by dsimp [sgnP]; split_ifs <;> norm_num, one_mul]
    rw [heq]
    calc (1 - (n : ℝ) / κ) ^ 2 * P
        = ((1 - (n : ℝ) / κ) * M₁) * ((1 - (n : ℝ) / κ) * M₂) := by dsimp [P]; ring
      _ ≤ |Ω c₁| * |Ω c₂| :=
          mul_le_mul (hΩ_lower c₁) (hΩ_lower c₂) (by positivity) (by positivity)
  let a₀ := min c₁ c₂
  let b₀ := max c₁ c₂
  have ha₀b₀ : a₀ < b₀ := min_lt_max.mpr hc₁₂
  have hprod_eq : Ω a₀ * Ω b₀ = Ω c₁ * Ω c₂ := by
    rcases lt_or_gt_of_ne hc₁₂ with h | h
    · simp [a₀, b₀, min_eq_left h.le, max_eq_right h.le]
    · simp [a₀, b₀, min_eq_right h.le, max_eq_left h.le, mul_comm]
  have hterm_lower : ∀ i j : Fin k, i < j → (i, j) ≠ (a₀, b₀) →
      -((n : ℝ) ^ 2 / κ) * P ≤ sgnP * (Ω i * Ω j) := by
    intro i j hij _
    by_cases hsame : 0 ≤ sgnP * (Ω i * Ω j)
    · have : 0 ≤ ((n : ℝ) ^ 2 / κ) * P := by positivity
      linarith
    · push Not at hsame
      have hmul_neg : sgnP ^ 2 * ((Ω i * Ω j) * (Ω c₁ * Ω c₂)) < 0 := by
        have h1 := mul_neg_of_pos_of_neg hsgnP_pos hsame
        nlinarith
      have hopp_ij : (Ω i * Ω j) * (Ω c₁ * Ω c₂) < 0 := by
        rwa [hsgnP_sq, one_mul] at hmul_neg
      have hbound := hopp_pair i j hij.ne hopp_ij
      have habs : |Ω i * Ω j| = -(sgnP * (Ω i * Ω j)) := by
        calc |Ω i * Ω j|
            = |sgnP| * |Ω i * Ω j| := by
              rw [show |sgnP| = 1 from by dsimp [sgnP]; split_ifs <;> norm_num, one_mul]
          _ = |sgnP * (Ω i * Ω j)| := (abs_mul _ _).symm
          _ = -(sgnP * (Ω i * Ω j)) := abs_of_neg hsame
      linarith
  have hD_lower : ((1 - (n : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ) * P ≤ sgnP * D := by
    have hsplit : D = Ω a₀ * Ω b₀ +
        ∑ i : Fin k, ∑ j : Fin k, if i < j ∧ (i, j) ≠ (a₀, b₀) then Ω i * Ω j else 0 := by
      have hsingle : Ω a₀ * Ω b₀ =
          ∑ i : Fin k, ∑ j : Fin k, if i < j ∧ (i, j) = (a₀, b₀) then Ω i * Ω j else 0 := by
        symm
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single b₀]
          · simp [ha₀b₀]
          · intro j _ hjb
            simp [hjb]
          · intro hb; exact absurd (Finset.mem_univ b₀) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with h
          · exact absurd (Prod.ext_iff.mp h.2).1 hia
          · rfl
        · intro ha; exact absurd (Finset.mem_univ a₀) ha
      rw [hsingle]
      dsimp only [D]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : i < j <;> by_cases h2 : (i, j) = (a₀, b₀) <;> simp [h1, h2]
    rw [hsplit, mul_add, hprod_eq]
    have hsum_er :
        -((k : ℝ) ^ 2 * ((n : ℝ) ^ 2 / κ) * P) ≤
          sgnP * ∑ i : Fin k, ∑ j : Fin k,
            if i < j ∧ (i, j) ≠ (a₀, b₀) then Ω i * Ω j else 0 := by
      rw [Finset.mul_sum]
      have hterm_all : ∀ i : Fin k,
          ∑ _j : Fin k, (-((n : ℝ) ^ 2 / κ) * P) ≤
            sgnP * ∑ j : Fin k, if i < j ∧ (i, j) ≠ (a₀, b₀) then Ω i * Ω j else 0 := fun i ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h
        · exact hterm_lower i j h.1 h.2
        · rw [mul_zero]
          have hnn : 0 ≤ ((n : ℝ) ^ 2 / κ) * P := by positivity
          linarith
      calc -((k : ℝ) ^ 2 * ((n : ℝ) ^ 2 / κ) * P)
          = ∑ _i : Fin k, ∑ _j : Fin k, (-((n : ℝ) ^ 2 / κ) * P) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ∑ i : Fin k, sgnP * ∑ j : Fin k,
              if i < j ∧ (i, j) ≠ (a₀, b₀) then Ω i * Ω j else 0 :=
            Finset.sum_le_sum fun i _ ↦ hterm_all i
    have hD_eq : ((1 - (n : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ) * P =
        (1 - (n : ℝ) / κ) ^ 2 * P + -((k : ℝ) ^ 2 * ((n : ℝ) ^ 2 / κ) * P) := by ring
    linarith
  have habs_D : sgnP * D ≤ |D| := by
    calc sgnP * D ≤ |sgnP * D| := le_abs_self _
      _ = |sgnP| * |D| := abs_mul _ _
      _ = |D| := by rw [show |sgnP| = 1 from by dsimp [sgnP]; split_ifs <;> norm_num, one_mul]
  refine ⟨c₁, c₂, P, hc₁₂, hP_pos, hpair_upper, hopp_pair, hD_lower.trans habs_D, ?_, ?_⟩
  · intro hpos
    have hs1 : sgnP = 1 := by dsimp [sgnP]; exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h
    dsimp only [D, Ω] at hD_lower
    simpa [hs1] using hD_lower
  · intro hneg
    have hnot : ¬ (0 < Ω c₁ * Ω c₂) := not_lt.mpr hneg.le
    have hs1 : sgnP = -1 := by dsimp [sgnP]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    dsimp only [D, Ω] at hD_lower
    simpa [hs1] using hD_lower

/-- Under `OrderMassCondition κ m` with `4 * n ^ 4 < κ`, the No Spiral Condition holds. -/
theorem OrderMassCondition.noSpiral {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hκ : 4 * (n : ℝ) ^ 4 < κ) (hm : OrderMassCondition κ m) :
    NoSpiralCondition m := by
  refine noSpiralCondition_iff.mpr fun k S hk hS_ne hS_disj ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, _⟩ := hS_ne ⟨0, by omega⟩; exact x.elim0
  have hkn : k ≤ n := by
    classical
    let pick : Fin k → Fin n := fun i ↦ (hS_ne i).choose
    have hpick_inj : Function.Injective pick := by
      intro a b hab
      by_contra hne
      have ha : pick a ∈ S a := (hS_ne a).choose_spec
      have hb : pick b ∈ S b := (hS_ne b).choose_spec
      rw [hab] at ha
      exact Finset.disjoint_left.mp (hS_disj hne) ha hb
    simpa using Fintype.card_le_of_injective pick hpick_inj
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by omega)
  have hκ_n : (n : ℝ) < κ := by linarith [show 0 < (n : ℝ) ^ 4 by positivity]
  obtain ⟨c₁, c₂, P, _, hP_pos, _, _, hD, _, _⟩ :=
    hm.clusterPair_domination hκ_n hk hS_ne hS_disj
  have hκ_pos : 0 < κ := (Nat.cast_nonneg n).trans_lt hκ_n
  have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnκ : (n : ℝ) / κ < 1 / 4 := by
    rw [div_lt_div_iff₀ hκ_pos zero_lt_four]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3, show (n : ℝ) ^ 4 = n * n ^ 3 by ring]
  have hk2n2 : (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ < 1 / 4 := by
    rw [div_lt_div_iff₀ hκ_pos zero_lt_four]
    have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hkn2 : (k : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
    linarith
  have hcoeff : 0 < (1 - (n : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (n : ℝ) ^ 2 / κ := by nlinarith
  have hpos_abs : 0 < |∑ i : Fin k, ∑ j : Fin k,
      if i < j then subsetMass m (S i) * subsetMass m (S j) else 0| :=
    lt_of_lt_of_le (mul_pos hcoeff hP_pos) hD
  exact abs_pos.mp hpos_abs

/-- Under `SimpleMassCondition κ h m` with `4 * n ^ 4 < κ`, the No Translation Condition holds. -/
theorem SimpleMassCondition.noTranslation {n : ℕ} {κ : ℝ} {h : ℕ} {m : Fin n → ℝ}
    (hκ : 4 * (n : ℝ) ^ 4 < κ) (hm : SimpleMassCondition κ h m) :
    NoTranslationCondition m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine noTranslationCondition_iff.mpr fun S hS ↦ ?_
    obtain ⟨x, _⟩ := hS; exact x.elim0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by omega)
  have hκ_n : (n : ℝ) < κ := by linarith [show 0 < (n : ℝ) ^ 4 by positivity]
  exact (simpleMassCondition_to_orderMassCondition hm).noTranslation hκ_n

/-- Under `SimpleMassCondition κ h m` with `4 * n ^ 4 < κ`, the No Spiral Condition holds. -/
theorem SimpleMassCondition.noSpiral {n : ℕ} {κ : ℝ} {h : ℕ} {m : Fin n → ℝ}
    (hκ : 4 * (n : ℝ) ^ 4 < κ) (hm : SimpleMassCondition κ h m) :
    NoSpiralCondition m :=
  (simpleMassCondition_to_orderMassCondition hm).noSpiral hκ

end MassConditions

end Papers.arxiv_2402_07316

end
