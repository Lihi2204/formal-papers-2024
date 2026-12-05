module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.Defs
import Papers.arxiv_2406_19467.JansonBonferroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampler to Resilience (`lem:resilience-1-1`, Section 4)

Formalizes Section 4 (`AL_june26.tex`, `arXiv:2406.19467`): single-subcircuit influence bound
(`coalitionInfluence_subFun_le`), AND union bound (`coalitionInfluence_alFun_le_sum`), and
Lemma 19 (`lem_resilience_nonzero`, `lem_resilience`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.BitString
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Section 4: Sampler to Resilience (`lem:resilience-1-1`, Lemma 19) -/

/-- Under `bernoulliDist n σ`, the probability that all bits in a subset `S ⊆ Fin n` equal `true`
is `σ ^ #S`. -/
theorem sum_bernoulliDist_all_true {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, (bernoulliDist n σ hσ0 hσ1 x).toReal *
        (if ∀ a ∈ S, x a = true then (1 : ℝ) else 0) = σ ^ #S := by
  rw [sum_bernoulliDist_mul hσ0 hσ1]
  have hprod :
      (fun x : Fin n → Bool => if ∀ a ∈ S, x a = true then (1 : ℝ) else 0) =
        fun x => ∏ a : Fin n, if a ∈ S then (if x a = true then (1 : ℝ) else 0) else 1 := by
    funext x
    by_cases h : ∀ a ∈ S, x a = true
    · rw [ite_eq_left h]
      symm
      refine Finset.prod_eq_one fun a _ => ?_
      by_cases ha : a ∈ S
      · simp [ha, h a ha]
      · simp [ha]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨a, haS, haF⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [haS, haF])
  rw [hprod, bernoulliAverage_prod
    (g := fun a b => if a ∈ S then (if b = true then (1 : ℝ) else 0) else 1)]
  have heq :
      (∏ a : Fin n, ((1 - σ) * (if a ∈ S then (if false = true then (1 : ℝ) else 0) else 1) +
        σ * (if a ∈ S then (if true = true then (1 : ℝ) else 0) else 1))) =
        ∏ a : Fin n, if a ∈ S then σ else 1 := by
    refine Finset.prod_congr rfl fun a _ => by by_cases ha : a ∈ S <;> simp [ha]
  rw [heq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Under `bernoulliDist`, the probability that all disjoint clauses `j ∈ J` evaluate to `false` is
`(1 - σ^w) ^ #J`. -/
private theorem sum_bernoulliDist_all_clauses_false {v w : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (y : Fin w → Fin v) (J : Finset (Fin v)) :
    ∑ x : Fin (v * w) → Bool, (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal *
        (if ∀ j ∈ J, ¬∀ a ∈ shiftedSet y j, x a = true then (1 : ℝ) else 0) =
      (1 - σ ^ w) ^ #J := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one,
      Finset.card_empty, pow_zero]
    exact Cslib.Probability.PMF.sum_toReal (bernoulliDist (v * w) σ hσ0 hσ1)
  | insert j₀ J hj₀ ih =>
    rw [Finset.card_insert_of_notMem hj₀, pow_succ']
    have hdisj : Disjoint (shiftedSet y j₀) (J.biUnion (shiftedSet y)) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact disjoint_shiftedSet y (fun h => hj₀ (h ▸ hj))
    have hdep1 : DependsOn
        (fun x : Fin (v * w) → Bool => if ¬∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0)
        (shiftedSet y j₀ : Set (Fin (v * w))) := by
      intro x1 x2 hxy
      have hiff : (∀ a ∈ shiftedSet y j₀, x1 a = true) ↔ (∀ a ∈ shiftedSet y j₀, x2 a = true) :=
        forall₂_congr fun a ha => by rw [hxy a ha]
      simp [hiff]
    have hdep2 : DependsOn
        (fun x : Fin (v * w) → Bool =>
          if ∀ j ∈ J, ¬∀ a ∈ shiftedSet y j, x a = true then (1 : ℝ) else 0)
        ((J.biUnion (shiftedSet y) : Finset (Fin (v * w))) : Set (Fin (v * w))) := by
      intro x1 x2 hxy
      have hiff : (∀ j ∈ J, ¬∀ a ∈ shiftedSet y j, x1 a = true) ↔
          (∀ j ∈ J, ¬∀ a ∈ shiftedSet y j, x2 a = true) :=
        forall₂_congr fun j hj => not_congr <| forall₂_congr fun a ha => by
          rw [hxy a (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩))]
      exact if_congr hiff rfl rfl
    have hmul := pi_expect_mul_of_disjoint_dependsOn
      (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0 hσ1) hdisj hdep1 hdep2
    have hpt : ∀ x : Fin (v * w) → Bool,
        (if ∀ j ∈ insert j₀ J, ¬∀ a ∈ shiftedSet y j, x a = true then (1 : ℝ) else 0) =
          (if ¬∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0) *
          (if ∀ j ∈ J, ¬∀ a ∈ shiftedSet y j, x a = true then (1 : ℝ) else 0) := by
      intro x
      simp only [Finset.mem_insert, forall_eq_or_imp]
      by_cases h1 : ¬∀ a ∈ shiftedSet y j₀, x a = true <;> simp [h1]
    have hsingle :
        ∑ x : Fin (v * w) → Bool, (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal *
            (if ¬∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0) = 1 - σ ^ w := by
      have hadd :
          (∑ x : Fin (v * w) → Bool, (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal *
              (if ¬∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0)) +
          (∑ x : Fin (v * w) → Bool, (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal *
              (if ∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0)) = 1 := by
        rw [← Finset.sum_add_distrib]
        have : ∀ x : Fin (v * w) → Bool,
            (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal *
              (if ¬∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0) +
            (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal *
              (if ∀ a ∈ shiftedSet y j₀, x a = true then (1 : ℝ) else 0) =
            (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal := fun x => by
          by_cases h : ∀ a ∈ shiftedSet y j₀, x a = true
          · rw [ite_eq_right (not_not.mpr h), ite_eq_left h]; ring
          · rw [ite_eq_left h, ite_eq_right h]; ring
        simp_rw [this]
        exact Cslib.Probability.PMF.sum_toReal (bernoulliDist (v * w) σ hσ0 hσ1)
      have htrue := sum_bernoulliDist_all_true hσ0 hσ1 (shiftedSet y j₀)
      rw [card_shiftedSet] at htrue
      linarith
    simp_rw [hpt]
    change ∑ x, (pi (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0 hσ1) x).toReal * _ = _
    rw [hmul]
    change (∑ x, (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal * _) *
      (∑ x, (bernoulliDist (v * w) σ hσ0 hσ1 x).toReal * _) = _
    rw [hsingle, ih]

/-- Coalition influence bound for a single read-once `OR_v-AND_w` subcircuit `subFun y` under
`B_σ` (`AL_june26.tex:733-760`):
`I_{Q, B_σ}(C_y) ≤ (1 - σ^w)^(v - #Q) · σ^w · ∑_{j : Fin v, |S(y,j) ∩ Q| ≠ 0} σ^(-|S(y,j) ∩ Q|)`. -/
theorem coalitionInfluence_subFun_le {v w : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (y : Fin w → Fin v) (Q : Finset (Fin (v * w))) :
    coalitionInfluence (bernoulliDist (v * w) σ hσ0.le hσ1) Q (subFun y) ≤
      (1 - σ ^ w) ^ (v - #Q) *
        (σ ^ w * ∑ j : Fin v,
          if #(shiftedSet y j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet y j ∩ Q) else 0) := by
  let J_disj : Finset (Fin v) := Finset.univ.filter fun j => Disjoint (shiftedSet y j) Q
  let J_hit : Finset (Fin v) := Finset.univ.filter fun j => ¬Disjoint (shiftedSet y j) Q
  let E : (Fin (v * w) → Bool) → Prop := fun x =>
    ∀ j ∈ J_disj, ¬∀ a ∈ shiftedSet y j, x a = true
  let F : (Fin (v * w) → Bool) → Prop := fun x =>
    ∃ j ∈ J_hit, ∀ a ∈ shiftedSet y j \ Q, x a = true
  have hsub_ev : ∀ x : Fin (v * w) → Bool, IsUndetermined Q (subFun y) x → E x ∧ F x := by
    intro x hx
    obtain ⟨x0, x1, hx0_eq, hx1_eq, hne⟩ := hx
    -- One of `subFun y x0`, `subFun y x1` is `false` and the other is `true`
    have hex : (∃ y0, (∀ a ∉ Q, y0 a = x a) ∧ subFun y y0 = false) ∧
        (∃ y1, (∀ a ∉ Q, y1 a = x a) ∧ subFun y y1 = true) := by
      cases h0 : subFun y x0 <;> cases h1 : subFun y x1
      · exact absurd (h0.trans h1.symm) hne
      · exact ⟨⟨x0, hx0_eq, h0⟩, ⟨x1, hx1_eq, h1⟩⟩
      · exact ⟨⟨x1, hx1_eq, h1⟩, ⟨x0, hx0_eq, h0⟩⟩
      · exact absurd (h0.trans h1.symm) hne
    obtain ⟨⟨y0, hy0, hsub0⟩, ⟨y1, hy1, hsub1⟩⟩ := hex
    have hE : E x := by
      intro j hj hall
      have hdisj : Disjoint (shiftedSet y j) Q := (Finset.mem_filter.mp hj).2
      have hy0_true : ∀ k : Fin w, y0 (finProdFinEquiv (shiftedRow (y k) j, k)) = true := by
        intro k
        have hmem : finProdFinEquiv (shiftedRow (y k) j, k) ∈ shiftedSet y j :=
          (mem_shiftedSet_iff y j _ k).mpr rfl
        have hnotQ : finProdFinEquiv (shiftedRow (y k) j, k) ∉ Q :=
          Finset.disjoint_left.mp hdisj hmem
        rw [hy0 _ hnotQ, hall _ hmem]
      have hsub0_true : subFun y y0 = true := (subFun_eq_true_iff y y0).mpr ⟨j, hy0_true⟩
      rw [hsub0] at hsub0_true; exact absurd hsub0_true (by decide)
    have hF : F x := by
      rw [subFun_eq_true_iff] at hsub1
      obtain ⟨j, hj⟩ := hsub1
      have hj_hit : j ∈ J_hit := by
        simp only [J_hit, mem_filter, mem_univ, true_and]
        intro hdisj
        apply hE j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩)
        intro a ha
        obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective a
        have ha_orig := ha
        rw [mem_shiftedSet_iff] at ha
        rw [ha]
        have hnotQ : finProdFinEquiv (shiftedRow (y k) j, k) ∉ Q :=
          Finset.disjoint_left.mp hdisj (by rwa [ha] at ha_orig)
        rw [← hy1 _ hnotQ]
        exact hj k
      refine ⟨j, hj_hit, fun a ha => ?_⟩
      obtain ⟨haS, haNotQ⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective a
      rw [mem_shiftedSet_iff] at haS
      rw [← hy1 _ haNotQ, haS]
      exact hj k
    exact ⟨hE, hF⟩
  have hdisj_EF : Disjoint (J_disj.biUnion (shiftedSet y)) (J_hit.biUnion (shiftedSet y)) := by
    rw [Finset.disjoint_biUnion_left]
    intro j1 hj1
    rw [Finset.disjoint_biUnion_right]
    intro j2 hj2
    refine disjoint_shiftedSet y fun hEq => ?_
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    exact h2 (hEq ▸ h1)
  have hdepE : DependsOn (fun x => if E x then (1 : ℝ) else 0)
      ((J_disj.biUnion (shiftedSet y) : Finset (Fin (v * w))) : Set (Fin (v * w))) := by
    intro x1 x2 hxy
    have hiff : E x1 ↔ E x2 :=
      forall₂_congr fun j hj => not_congr <| forall₂_congr fun a ha => by
        rw [hxy a (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩))]
    simp [hiff]
  have hdepF : DependsOn (fun x => if F x then (1 : ℝ) else 0)
      ((J_hit.biUnion (shiftedSet y) : Finset (Fin (v * w))) : Set (Fin (v * w))) := by
    intro x1 x2 hxy
    have hiff : F x1 ↔ F x2 := by
      constructor
      · rintro ⟨j, hj, hall⟩
        refine ⟨j, hj, fun a ha => ?_⟩
        have haS := (Finset.mem_sdiff.mp ha).1
        rw [← hxy a (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, haS⟩))]
        exact hall a ha
      · rintro ⟨j, hj, hall⟩
        refine ⟨j, hj, fun a ha => ?_⟩
        have haS := (Finset.mem_sdiff.mp ha).1
        rw [hxy a (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, haS⟩))]
        exact hall a ha
    exact if_congr hiff rfl rfl
  have hprod_EF := pi_expect_mul_of_disjoint_dependsOn
    (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1) hdisj_EF hdepE hdepF
  have hle_EF :
      coalitionInfluence (bernoulliDist (v * w) σ hσ0.le hσ1) Q (subFun y) ≤
        (∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal * (if E x then (1 : ℝ) else 0)) *
        (∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal * (if F x then (1 : ℝ) else 0)) := by
    change ∑ x, (pi (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1) x).toReal *
        (if IsUndetermined Q (subFun y) x then (1 : ℝ) else 0) ≤
      (∑ x, (pi (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1) x).toReal *
        (if E x then (1 : ℝ) else 0)) *
      (∑ x, (pi (fun _ : Fin (v * w) => bernoulliBitPMF σ hσ0.le hσ1) x).toReal *
        (if F x then (1 : ℝ) else 0))
    rw [← hprod_EF]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hx : IsUndetermined Q (subFun y) x
    · obtain ⟨hE, hF⟩ := hsub_ev x hx
      simp [hx, hE, hF]
    · rw [ite_eq_right hx]
      positivity
  -- Bound `P[E] ≤ (1 - σ^w) ^ (v - #Q)`
  have hPE :
      ∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal * (if E x then (1 : ℝ) else 0) ≤
        (1 - σ ^ w) ^ (v - #Q) := by
    rw [sum_bernoulliDist_all_clauses_false hσ0.le hσ1 y J_disj]
    have hhit_le : #J_hit ≤ #Q := by
      have hex : ∀ j ∈ J_hit, ∃ a ∈ Q, a ∈ shiftedSet y j := by
        intro j hj
        have hnot : ¬Disjoint (shiftedSet y j) Q := (Finset.mem_filter.mp hj).2
        rw [Finset.not_disjoint_iff] at hnot
        obtain ⟨a, haS, haQ⟩ := hnot
        exact ⟨a, haQ, haS⟩
      have hsub : J_hit ⊆ Q.image (fun a => unshiftedRow (y (finProdFinEquiv.symm a).2)
          (finProdFinEquiv.symm a).1) := by
        intro j hj
        obtain ⟨a, haQ, haS⟩ := hex j hj
        rw [Finset.mem_image]
        refine ⟨a, haQ, ?_⟩
        obtain ⟨⟨r, k⟩, rfl⟩ := finProdFinEquiv.surjective a
        rw [mem_shiftedSet_iff] at haS
        simp [haS, unshiftedRow_shiftedRow]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hdisj_ge : v - #Q ≤ #J_disj := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
        (p := fun j => Disjoint (shiftedSet y j) Q)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      change #J_disj + #J_hit = v at hadd
      omega
    have h1σ_nn : 0 ≤ 1 - σ ^ w := sub_nonneg.mpr (pow_le_one₀ hσ0.le hσ1)
    have h1σ_le1 : 1 - σ ^ w ≤ 1 := by linarith [pow_nonneg hσ0.le w]
    exact pow_le_pow_of_le_one h1σ_nn h1σ_le1 hdisj_ge
  -- Bound `P[F]` by union bound over `j ∈ J_hit`
  have hPF :
      ∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal * (if F x then (1 : ℝ) else 0) ≤
        σ ^ w * ∑ j : Fin v,
          if #(shiftedSet y j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet y j ∩ Q) else 0 := by
    have hpt : ∀ x : Fin (v * w) → Bool,
        (if F x then (1 : ℝ) else 0) ≤
          ∑ j ∈ J_hit, if ∀ a ∈ shiftedSet y j \ Q, x a = true then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : F x
      · rw [ite_eq_left hx]
        obtain ⟨j0, hj0, htrue⟩ := hx
        exact (ite_eq_left htrue).symm.trans_le
          (Finset.single_le_sum
            (f := fun j => if ∀ a ∈ shiftedSet y j \ Q, x a = true then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hj0)
      · rw [ite_eq_right hx]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc ∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal * (if F x then (1 : ℝ) else 0)
        ≤ ∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal *
            ∑ j ∈ J_hit, if ∀ a ∈ shiftedSet y j \ Q, x a = true then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
      _ = ∑ j ∈ J_hit, ∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal *
            (if ∀ a ∈ shiftedSet y j \ Q, x a = true then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ j ∈ J_hit, σ ^ #(shiftedSet y j \ Q) :=
          Finset.sum_congr rfl fun j _ => sum_bernoulliDist_all_true hσ0.le hσ1 _
      _ = σ ^ w * ∑ j ∈ J_hit, (σ⁻¹) ^ #(shiftedSet y j ∩ Q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcard_add : #(shiftedSet y j \ Q) + #(shiftedSet y j ∩ Q) = w := by
            rw [Finset.card_sdiff_add_card_inter, card_shiftedSet]
          calc σ ^ #(shiftedSet y j \ Q)
              = σ ^ (#(shiftedSet y j \ Q) + #(shiftedSet y j ∩ Q)) *
                  (σ⁻¹) ^ #(shiftedSet y j ∩ Q) := by
                rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow, mul_one]
            _ = σ ^ w * (σ⁻¹) ^ #(shiftedSet y j ∩ Q) := by rw [hcard_add]
      _ = σ ^ w * ∑ j : Fin v,
            if #(shiftedSet y j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet y j ∩ Q) else 0 := by
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [J_hit, mem_filter, mem_univ, true_and, ne_eq, Finset.card_eq_zero,
            Finset.disjoint_iff_inter_eq_empty]
  have hPF_nn : 0 ≤ ∑ x, (bernoulliDist (v * w) σ hσ0.le hσ1 x).toReal *
      (if F x then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  exact hle_EF.trans
    (mul_le_mul hPE hPF hPF_nn (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hσ0.le hσ1)) _))

/-- Union bound on coalition influence for an `AND` of Boolean functions:
`I_Q(⋀_i f_i) ≤ ∑_i I_Q(f_i)`. -/
theorem coalitionInfluence_alFun_le_sum {u v w : ℕ}
    (D : PMF (Fin (v * w) → Bool)) (G : Fin u → Fin w → Fin v) (Q : Finset (Fin (v * w))) :
    coalitionInfluence D Q (alFun G) ≤ ∑ i : Fin u, coalitionInfluence D Q (subFun (G i)) := by
  have hpt : ∀ x : Fin (v * w) → Bool,
      (if IsUndetermined Q (alFun G) x then (1 : ℝ) else 0) ≤
        ∑ i : Fin u, if IsUndetermined Q (subFun (G i)) x then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : IsUndetermined Q (alFun G) x
    · rw [ite_eq_left hx]
      have hex : ∃ i : Fin u, IsUndetermined Q (subFun (G i)) x := by
        by_contra hall
        push Not at hall
        obtain ⟨x0, x1, hx0, hx1, hne⟩ := hx
        apply hne
        rw [Bool.eq_iff_iff, alFun_eq_true_iff, alFun_eq_true_iff]
        refine forall_congr' fun i => ?_
        have hi := hall i
        have hEq : subFun (G i) x0 = subFun (G i) x1 := by
          by_contra hsubne
          exact hi ⟨x0, x1, hx0, hx1, hsubne⟩
        rw [hEq]
      obtain ⟨i0, hi0⟩ := hex
      exact (ite_eq_left hi0).symm.trans_le
        (Finset.single_le_sum
          (f := fun i => if IsUndetermined Q (subFun (G i)) x then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i0))
    · rw [ite_eq_right hx]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  change ∑ x, (D x).toReal * (if IsUndetermined Q (alFun G) x then (1 : ℝ) else 0) ≤ _
  calc ∑ x, (D x).toReal * (if IsUndetermined Q (alFun G) x then (1 : ℝ) else 0)
      ≤ ∑ x, (D x).toReal *
          ∑ i : Fin u, if IsUndetermined Q (subFun (G i)) x then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    _ = ∑ i : Fin u, ∑ x, (D x).toReal *
          (if IsUndetermined Q (subFun (G i)) x then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- **Lemma 19 (`lem:resilience-1-1` / `lem:resilience-1`, `AL_june26.tex:452-460`, `722-778`)**
from `IsSamplerNonzero`: if `G : [u] → [v]^w` satisfies `IsSamplerNonzero G σ⁻¹ β c_s` (`1 ≤ β`,
`1 ≤ c_s`, `σ ∈ (0, 1/2]`, `v ≥ σ⁻¹ ^ w · ln (u / ln 2)`), then `alFun G` is
`(6 * c_s * β * σ^(w - 1))`-tradeoff resilient under `B_σ` for ALL coalitions `Q ⊆ Fin (v * w)`. -/
theorem lem_resilience_nonzero {u v w : ℕ} {G : Fin u → Fin w → Fin v} {σ β c_s : ℝ}
    (hw : 1 ≤ w) (hu : 2 ≤ u) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hβ : 1 ≤ β) (hcs : 1 ≤ c_s)
    (hv_lo : σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) ≤ (v : ℝ))
    (hG : IsSamplerNonzero G σ⁻¹ β c_s) :
    IsTradeoffResilient (bernoulliDist (v * w) σ hσ0.le (by linarith))
      (6 * c_s * β * σ ^ (w - 1)) (alFun G) := by
  have hv_pos : 0 < v := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hdiv : 1 < (u : ℝ) / Real.log 2 := by
      rw [one_lt_div hln2_pos]
      have : (2 : ℝ) ≤ u := by exact_mod_cast hu
      linarith
    have hlog_pos : 0 < Real.log ((u : ℝ) / Real.log 2) := Real.log_pos hdiv
    have hpos : (0 : ℝ) < (v : ℝ) := lt_of_lt_of_le (by positivity) hv_lo
    exact Nat.cast_pos.mp hpos
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hu_pos : (0 : ℝ) < u := by positivity
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlnu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hlnu_le : Real.log (u : ℝ) ≤ Real.log ((u : ℝ) / Real.log 2) :=
    Real.log_le_log hu_pos (by rw [le_div_iff₀ hln2_pos]; nlinarith)
  have hσw_le : σ ^ w ≤ 1 / 2 := by
    calc σ ^ w ≤ (1 / 2 : ℝ) ^ w := pow_le_pow_left₀ hσ0.le hσ1 w
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ = 1 / 2 := pow_one _
  have hσ_split : σ ^ w * σ⁻¹ = σ ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ]
    field_simp [hσ0.ne']
  intro Q
  by_cases hQ_small : (#Q : ℝ) ≤ (σ⁻¹) ^ (w - 1) / β
  · -- Small coalition case: apply `coalitionInfluence_subFun_le` + `IsSamplerNonzero`
    have hQ_le_σw : (#Q : ℝ) * σ ^ w ≤ 1 := by
      have h1 : (#Q : ℝ) * σ ^ w ≤ ((σ⁻¹) ^ (w - 1) / β) * σ ^ w :=
        mul_le_mul_of_nonneg_right hQ_small (pow_nonneg hσ0.le w)
      have h2 : (σ⁻¹) ^ (w - 1) * σ ^ w = σ := by
        have hσw : σ ^ w = σ ^ (w - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hw]
        rw [hσw, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow, one_mul]
      have h3 : ((σ⁻¹) ^ (w - 1) / β) * σ ^ w = σ / β := by
        rw [div_mul_eq_mul_div, h2]
      rw [h3] at h1
      have h4 : σ / β ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hQ_le_v : #Q ≤ v := by
      have hQ_le_real : (#Q : ℝ) ≤ (v : ℝ) := by
        have h1 : (#Q : ℝ) ≤ (σ⁻¹) ^ w := by
          rw [← le_div_iff₀ (pow_pos hσ0 w)] at hQ_le_σw
          simpa [one_div, inv_pow] using hQ_le_σw
        have hln_ge1 : 1 ≤ Real.log ((u : ℝ) / Real.log 2) := by
          have hdiv : Real.exp 1 ≤ (u : ℝ) / Real.log 2 := by
            rw [le_div_iff₀ hln2_pos]
            have h2 : (2 : ℝ) ≤ u := by exact_mod_cast hu
            have he : Real.exp 1 * Real.log 2 ≤ 2 := by
              nlinarith [Real.exp_one_lt_d9, Real.log_two_lt_d9]
            linarith
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hdiv
        calc (#Q : ℝ) ≤ (σ⁻¹) ^ w * 1 := by linarith
          _ ≤ (σ⁻¹) ^ w * Real.log ((u : ℝ) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hln_ge1 (by positivity)
          _ ≤ (v : ℝ) := hv_lo
      exact_mod_cast hQ_le_real
    have hE_bound : (1 - σ ^ w) ^ (v - #Q) ≤ 6 / (u : ℝ) := by
      have hvQ_cast : ((v - #Q : ℕ) : ℝ) = (v : ℝ) - (#Q : ℝ) := Nat.cast_sub hQ_le_v
      have h1 : (1 - σ ^ w) ^ (v - #Q) ≤ Real.exp (-(((v - #Q : ℕ) : ℝ) * σ ^ w)) := by
        calc (1 - σ ^ w) ^ (v - #Q)
            ≤ (Real.exp (-σ ^ w)) ^ (v - #Q) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-σ ^ w)]) _
          _ = Real.exp (-(((v - #Q : ℕ) : ℝ) * σ ^ w)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hvσ : Real.log ((u : ℝ) / Real.log 2) ≤ (v : ℝ) * σ ^ w := by
        have hmul := mul_le_mul_of_nonneg_right hv_lo (pow_nonneg hσ0.le w)
        have hcancel : σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) * σ ^ w =
            Real.log ((u : ℝ) / Real.log 2) := by
          rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow, one_mul]
        rwa [hcancel] at hmul
      have harg : -(((v - #Q : ℕ) : ℝ) * σ ^ w) ≤ -Real.log ((u : ℝ) / Real.log 2) + 1 := by
        rw [hvQ_cast]; nlinarith
      calc (1 - σ ^ w) ^ (v - #Q)
          ≤ Real.exp (-Real.log ((u : ℝ) / Real.log 2) + 1) :=
            h1.trans (Real.exp_le_exp.mpr harg)
        _ = (Real.log 2 / (u : ℝ)) * Real.exp 1 := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ ≤ 6 / (u : ℝ) := by
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ hu_pos.le
            nlinarith [Real.log_two_lt_d9, Real.exp_one_lt_d9]
    -- Apply union bound + swap sums `i, j` + apply `hG` for each `j : Fin v`
    have hsum_ij :
        coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q (alFun G) ≤
          (6 / (u : ℝ)) * σ ^ w * ∑ j : Fin v, ∑ i : Fin u,
            if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0 := by
      calc coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q (alFun G)
          ≤ ∑ i : Fin u, coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q
              (subFun (G i)) := coalitionInfluence_alFun_le_sum _ G Q
        _ ≤ ∑ i : Fin u, (1 - σ ^ w) ^ (v - #Q) *
              (σ ^ w * ∑ j : Fin v,
                if #(shiftedSet (G i) j ∩ Q) ≠ 0 then
                  (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q)
                else 0) :=
            Finset.sum_le_sum fun i _ => coalitionInfluence_subFun_le hσ0 (by linarith) (G i) Q
        _ ≤ ∑ i : Fin u, (6 / (u : ℝ)) *
              (σ ^ w * ∑ j : Fin v,
                if #(shiftedSet (G i) j ∩ Q) ≠ 0 then
                  (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q)
                else 0) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right hE_bound ?_
            exact mul_nonneg (pow_nonneg hσ0.le w)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        _ = (6 / (u : ℝ)) * σ ^ w * ∑ i : Fin u, ∑ j : Fin v,
              if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0 := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ = (6 / (u : ℝ)) * σ ^ w * ∑ j : Fin v, ∑ i : Fin u,
              if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0 := by
            rw [Finset.sum_comm]
    have hper_j : ∀ j : Fin v,
        (1 / (u : ℝ)) * ∑ i : Fin u,
            (if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0) ≤
          c_s * β * σ⁻¹ * ((#Q : ℝ) / (v : ℝ)) := by
      intro j
      let fj : Fin w → Fin v → Bool := fun k r => decide (finProdFinEquiv (shiftedRow r j, k) ∈ Q)
      have hcs : ∀ i : Fin u, coordSum fj (G i) = #(shiftedSet (G i) j ∩ Q) := by
        intro i
        rw [card_inter_shiftedSet_eq_sum, coordSum_eq_sum]
        dsimp only [fj]
        refine Finset.sum_congr rfl fun k _ => by
          by_cases h : finProdFinEquiv (shiftedRow (G i k) j, k) ∈ Q <;> simp [h]
      have hmean : coordMean fj = (#Q : ℝ) / (v : ℝ) := by
        rw [coordMean_eq_sum_card_div]
        congr 1
        have hcomm_row : ∀ r : Fin v, shiftedRow r j = shiftedRow j r := fun r =>
          shiftedRow_comm r j
        let e : Fin w × Fin v ≃ Fin (v * w) :=
          { toFun := fun p => finProdFinEquiv (shiftedRow p.2 j, p.1)
            invFun := fun a =>
              let p := finProdFinEquiv.symm a
              (p.2, unshiftedRow j p.1)
            left_inv := fun ⟨k, r⟩ => by
              simp only [Equiv.symm_apply_apply]
              ext
              · rfl
              · rw [hcomm_row r, unshiftedRow_shiftedRow]
            right_inv := fun a => by
              dsimp only
              rw [hcomm_row, shiftedRow_unshiftedRow]
              exact finProdFinEquiv.apply_symm_apply a }
        have hcard :
            (∑ k : Fin w, #(Finset.univ.filter fun r : Fin v => fj k r = true)) = #Q := by
          have hprod_sum :
              (∑ k : Fin w, #(Finset.univ.filter fun r : Fin v => fj k r = true)) =
                #(Finset.univ.filter fun p : Fin w × Fin v => e p ∈ Q) := by
            simp only [Finset.card_filter, Fintype.sum_prod_type, fj, decide_eq_true_eq, e,
              Equiv.coe_fn_mk]
          rw [hprod_sum]
          refine Finset.card_bij (fun p _ => e p)
            (fun _ hp => (Finset.mem_filter.mp hp).2)
            (fun _ _ _ _ h => e.injective h)
            (fun a ha => ⟨e.symm a, by simp [ha], e.apply_symm_apply a⟩)
        exact_mod_cast hcard
      have hμ_le : coordMean fj ≤ 1 / (σ⁻¹ * β * Real.log (u : ℝ)) := by
        rw [hmean]
        have hv_ge : σ⁻¹ ^ w * Real.log (u : ℝ) ≤ (v : ℝ) :=
          (mul_le_mul_of_nonneg_left hlnu_le (by positivity)).trans hv_lo
        have hnum : (#Q : ℝ) * (σ⁻¹ * β * Real.log (u : ℝ)) ≤ (v : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hQ_small
            (by positivity : 0 ≤ σ⁻¹ * β * Real.log (u : ℝ))
          have hsimp : ((σ⁻¹) ^ (w - 1) / β) * (σ⁻¹ * β * Real.log (u : ℝ)) =
              (σ⁻¹) ^ w * Real.log (u : ℝ) := by
            have hpow : (σ⁻¹) ^ (w - 1) * σ⁻¹ = (σ⁻¹) ^ w := by
              rw [← pow_succ, Nat.sub_add_cancel hw]
            calc ((σ⁻¹) ^ (w - 1) / β) * (σ⁻¹ * β * Real.log (u : ℝ))
                = ((σ⁻¹) ^ (w - 1) * σ⁻¹) * (β / β) * Real.log (u : ℝ) := by ring
              _ = (σ⁻¹) ^ w * Real.log (u : ℝ) := by rw [hpow, div_self (by linarith), mul_one]
          rw [hsimp] at hmul
          exact hmul.trans hv_ge
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hnum
      have hsamp := hG fj hμ_le
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, ← one_div] at hsamp
      simpa only [hcs, hmean] using hsamp
    calc coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q (alFun G)
        ≤ 6 * σ ^ w * ∑ j : Fin v, (1 / (u : ℝ)) * ∑ i : Fin u,
            (if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0) := by
          refine hsum_ij.trans_eq ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ 6 * σ ^ w * ∑ _j : Fin v, (c_s * β * σ⁻¹ * ((#Q : ℝ) / (v : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (by positivity)
      _ = (#Q : ℝ) * (6 * c_s * β * σ ^ (w - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hv_ne : (v : ℝ) ≠ 0 := by positivity
          calc 6 * σ ^ w * ((v : ℝ) * (c_s * β * σ⁻¹ * ((#Q : ℝ) / (v : ℝ))))
              = (#Q : ℝ) * (6 * c_s * β * (σ ^ w * σ⁻¹)) * ((v : ℝ) / (v : ℝ)) := by ring
            _ = (#Q : ℝ) * (6 * c_s * β * σ ^ (w - 1)) := by
                rw [hσ_split, div_self hv_ne, mul_one]
  · -- Large coalition case: `(#Q : ℝ) * (6 * c_s * β * σ ^ (w - 1)) ≥ 6 * c_s ≥ 1 ≥ I_Q(C_G)`
    have hgt : (σ⁻¹) ^ (w - 1) / β < (#Q : ℝ) := lt_of_not_ge hQ_small
    have hprod_ge : 1 ≤ (#Q : ℝ) * (6 * c_s * β * σ ^ (w - 1)) := by
      have hmul := mul_le_mul_of_nonneg_right hgt.le
        (by positivity : 0 ≤ 6 * c_s * β * σ ^ (w - 1))
      have hcancel : (σ⁻¹) ^ (w - 1) / β * (6 * c_s * β * σ ^ (w - 1)) = 6 * c_s := by
        have h1 : (σ⁻¹) ^ (w - 1) * σ ^ (w - 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow]
        calc (σ⁻¹) ^ (w - 1) / β * (6 * c_s * β * σ ^ (w - 1))
            = 6 * c_s * ((σ⁻¹) ^ (w - 1) * σ ^ (w - 1)) * (β / β) := by ring
          _ = 6 * c_s := by rw [h1, div_self (by linarith), mul_one, mul_one]
      rw [hcancel] at hmul
      linarith
    exact (coalitionInfluence_le_one _ Q (alFun G)).trans hprod_ge

/-- **Lemma 19 (`lem:resilience-1-1`, `AL_june26.tex:452-460`)** directly from `IsSampler`:
if `G : [u] → [v]^w` is a `(σ⁻¹, β)`-sampler with constant `c_s > 0` (`1 ≤ β`, `σ ∈ (0, 1/2]`,
`v ≥ σ⁻¹ ^ w · ln (u / ln 2)`), then `alFun G` is tradeoff resilient under `B_σ` with parameter
`6 * max 1 (2 * exp (c_s / ln 2) * c_s) * β * σ ^ (w - 1)`. -/
theorem lem_resilience {u v w : ℕ} {G : Fin u → Fin w → Fin v} {σ β c_s : ℝ}
    (hw : 1 ≤ w) (hu : 2 ≤ u) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hβ : 1 ≤ β) (hcs : 0 < c_s)
    (hv_lo : σ⁻¹ ^ w * Real.log ((u : ℝ) / Real.log 2) ≤ (v : ℝ))
    (hG : IsSampler G σ⁻¹ β c_s) :
    IsTradeoffResilient (bernoulliDist (v * w) σ hσ0.le (by linarith))
      (6 * max 1 (2 * Real.exp (c_s / Real.log 2) * c_s) * β * σ ^ (w - 1)) (alFun G) := by
  have hinv_ge2 : 2 ≤ σ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
  have hnz0 := hG.to_isSamplerNonzero_of_two_le hu hinv_ge2 (by linarith) hcs
  have hnz : IsSamplerNonzero G σ⁻¹ β (max 1 (2 * Real.exp (c_s / Real.log 2) * c_s)) := by
    intro f hμ
    refine (hnz0 f hμ).trans ?_
    have hμ0 := coordMean_nonneg f
    have hmax := le_max_right 1 (2 * Real.exp (c_s / Real.log 2) * c_s)
    gcongr
  exact lem_resilience_nonzero hw hu hσ0 hσ1 hβ (le_max_left _ _) hv_lo hnz

/-- Variant of `lem_resilience_nonzero` driven directly by `u * tribeZeroProb v w σ ≤ 1` (needed
whenever `u` is chosen near `ln 2 / (1 - σ^w)^v` rather than `ln 2 * exp (v σ^w)`): automatically
derives `(1 / 2) * σ⁻¹^w * ln u ≤ v` and proves `(8 * c_s * β * σ ^ (w - 1))`-tradeoff resilience
under `B_σ`. -/
theorem lem_resilience_nonzero_of_prob {u v w : ℕ} {G : Fin u → Fin w → Fin v} {σ β c_s : ℝ}
    (hw : 1 ≤ w) (hu : 3 ≤ u) (hv : 1 ≤ v) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hβ : 1 ≤ β) (hcs : 1 ≤ c_s)
    (hup : (u : ℝ) * tribeZeroProb v w σ ≤ 1)
    (hG : IsSamplerNonzero G σ⁻¹ β c_s) :
    IsTradeoffResilient (bernoulliDist (v * w) σ hσ0.le (by linarith))
      (8 * c_s * β * σ ^ (w - 1)) (alFun G) := by
  have : NeZero v := ⟨by omega⟩
  have hu_pos : (0 : ℝ) < u := by positivity
  have hσw_le : σ ^ w ≤ 1 / 2 := by
    calc σ ^ w ≤ (1 / 2 : ℝ) ^ w := pow_le_pow_left₀ hσ0.le hσ1 w
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
      _ = 1 / 2 := pow_one _
  have h1σ_pos : 0 < 1 - σ ^ w := by linarith
  have hexp_le_1σ : Real.exp (-2 * σ ^ w) ≤ 1 - σ ^ w := by
    have h1 : 1 + 2 * σ ^ w ≤ Real.exp (2 * σ ^ w) := by
      linarith [Real.add_one_le_exp (2 * σ ^ w)]
    have h2 : 1 ≤ (1 - σ ^ w) * (1 + 2 * σ ^ w) := by
      have : (1 - σ ^ w) * (1 + 2 * σ ^ w) - 1 = σ ^ w * (1 - 2 * σ ^ w) := by ring
      have hnn : 0 ≤ σ ^ w * (1 - 2 * σ ^ w) := mul_nonneg (pow_nonneg hσ0.le w) (by linarith)
      linarith
    have h3 : (1 + 2 * σ ^ w)⁻¹ ≤ 1 - σ ^ w := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    calc Real.exp (-2 * σ ^ w) = (Real.exp (2 * σ ^ w))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
      _ ≤ (1 + 2 * σ ^ w)⁻¹ := inv_anti₀ (by positivity) h1
      _ ≤ 1 - σ ^ w := h3
  have hlnu_ge1 : 1 ≤ Real.log (u : ℝ) := by
    have h3 : Real.exp 1 ≤ (u : ℝ) := by
      have : (3 : ℝ) ≤ u := by exact_mod_cast hu
      linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hv_lo : (1 / 2 : ℝ) * σ⁻¹ ^ w * Real.log (u : ℝ) ≤ (v : ℝ) := by
    have hp_ge : Real.exp (-2 * (v : ℝ) * σ ^ w) ≤ tribeZeroProb v w σ := by
      rw [tribeZeroProb_eq_pow]
      calc Real.exp (-2 * (v : ℝ) * σ ^ w) = (Real.exp (-2 * σ ^ w)) ^ v := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - σ ^ w) ^ v := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le_1σ v
    have hu_le : (u : ℝ) ≤ Real.exp (2 * (v : ℝ) * σ ^ w) := by
      have h1 : (u : ℝ) * Real.exp (-2 * (v : ℝ) * σ ^ w) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hp_ge hu_pos.le).trans hup
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * (v : ℝ) * σ ^ w)).le
      rw [mul_assoc, ← Real.exp_add, show -2 * (v : ℝ) * σ ^ w + 2 * (v : ℝ) * σ ^ w = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at h2
      exact h2
    have hlog : Real.log (u : ℝ) ≤ 2 * (v : ℝ) * σ ^ w := by
      simpa [Real.log_exp] using Real.log_le_log hu_pos hu_le
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (1 / 2 : ℝ) * σ⁻¹ ^ w)
    refine hmul.trans_eq ?_
    calc (1 / 2 : ℝ) * σ⁻¹ ^ w * (2 * (v : ℝ) * σ ^ w)
        = (v : ℝ) * ((σ⁻¹ * σ) ^ w) := by rw [mul_pow]; ring
      _ = (v : ℝ) := by rw [inv_mul_cancel₀ hσ0.ne', one_pow, mul_one]
  have hσ_split : σ ^ w * σ⁻¹ = σ ^ (w - 1) := by
    have hσw : σ ^ w = σ ^ (w - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hw]
    rw [hσw, mul_assoc, mul_inv_cancel₀ hσ0.ne', mul_one]
  intro Q
  by_cases hQ_small : (#Q : ℝ) ≤ (1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β
  · have hQ_le_σw : (#Q : ℝ) * σ ^ w ≤ 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hQ_small (pow_nonneg hσ0.le w)
      have h2 : (1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β * σ ^ w = (1 / 2 : ℝ) * (σ / β) := by
        have hσw : σ ^ w = σ ^ (w - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hw]
        calc (1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β * σ ^ w
            = (1 / 2 : ℝ) * ((σ⁻¹ * σ) ^ (w - 1)) * (σ / β) := by rw [hσw, mul_pow]; ring
          _ = (1 / 2 : ℝ) * (σ / β) := by rw [inv_mul_cancel₀ hσ0.ne', one_pow, mul_one]
      rw [h2] at h1
      have h3 : σ / β ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hQ_le_v : #Q ≤ v := by
      have hQ_r : (#Q : ℝ) ≤ (v : ℝ) := by
        have h1 : (#Q : ℝ) ≤ (1 / 2 : ℝ) * (σ⁻¹) ^ w := by
          have hmul := mul_le_mul_of_nonneg_right hQ_le_σw (by positivity : 0 ≤ (σ⁻¹) ^ w)
          have hl : (#Q : ℝ) * σ ^ w * (σ⁻¹) ^ w = (#Q : ℝ) := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow, mul_one]
          rw [hl] at hmul
          have : (0 : ℝ) ≤ (σ⁻¹) ^ w := by positivity
          linarith
        calc (#Q : ℝ) ≤ (1 / 2 : ℝ) * (σ⁻¹) ^ w * 1 := by linarith
          _ ≤ (1 / 2 : ℝ) * (σ⁻¹) ^ w * Real.log (u : ℝ) :=
              mul_le_mul_of_nonneg_left hlnu_ge1 (by positivity)
          _ ≤ (v : ℝ) := hv_lo
      exact_mod_cast hQ_r
    have hE_bound : (1 - σ ^ w) ^ (v - #Q) ≤ 8 / (u : ℝ) := by
      have hsplit : (1 - σ ^ w) ^ v = (1 - σ ^ w) ^ (v - #Q) * (1 - σ ^ w) ^ #Q := by
        rw [← pow_add, Nat.sub_add_cancel hQ_le_v]
      have hQ_pow : Real.exp (-1 / 2) ≤ (1 - σ ^ w) ^ #Q := by
        calc Real.exp (-1 / 2) ≤ Real.exp (-2 * (#Q : ℝ) * σ ^ w) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-2 * σ ^ w)) ^ #Q := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - σ ^ w) ^ #Q := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le_1σ _
      have hp_le : (1 - σ ^ w) ^ v ≤ 1 / (u : ℝ) := by
        rw [le_div_iff₀ hu_pos, mul_comm]; exact hup
      have hdiv : (1 - σ ^ w) ^ (v - #Q) ≤ (1 / (u : ℝ)) / Real.exp (-1 / 2) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        calc (1 - σ ^ w) ^ (v - #Q) * Real.exp (-1 / 2)
            ≤ (1 - σ ^ w) ^ (v - #Q) * (1 - σ ^ w) ^ #Q :=
              mul_le_mul_of_nonneg_left hQ_pow (pow_nonneg h1σ_pos.le _)
          _ = (1 - σ ^ w) ^ v := hsplit.symm
          _ ≤ 1 / (u : ℝ) := hp_le
      refine hdiv.trans ?_
      have he1 : Real.exp (1 / 2) ≤ 8 := by
        calc Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 8 := by linarith [Real.exp_one_lt_d9]
      calc (1 / (u : ℝ)) / Real.exp (-1 / 2)
          = Real.exp (1 / 2) / (u : ℝ) := by
            rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, div_inv_eq_mul,
              one_div_mul_eq_div]
        _ ≤ 8 / (u : ℝ) := div_le_div_of_nonneg_right he1 hu_pos.le
    have hsum_ij :
        coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q (alFun G) ≤
          (8 / (u : ℝ)) * σ ^ w * ∑ j : Fin v, ∑ i : Fin u,
            if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0 := by
      calc coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q (alFun G)
          ≤ ∑ i : Fin u, coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q
              (subFun (G i)) := coalitionInfluence_alFun_le_sum _ G Q
        _ ≤ ∑ i : Fin u, (1 - σ ^ w) ^ (v - #Q) *
              (σ ^ w * ∑ j : Fin v,
                if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0) :=
            Finset.sum_le_sum fun i _ => coalitionInfluence_subFun_le hσ0 (by linarith) (G i) Q
        _ ≤ ∑ i : Fin u, (8 / (u : ℝ)) *
              (σ ^ w * ∑ j : Fin v,
                if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right hE_bound
              (mul_nonneg (pow_nonneg hσ0.le w)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
        _ = (8 / (u : ℝ)) * σ ^ w * ∑ i : Fin u, ∑ j : Fin v,
              if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0 := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ = (8 / (u : ℝ)) * σ ^ w * ∑ j : Fin v, ∑ i : Fin u,
              if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0 := by
            rw [Finset.sum_comm]
    have hper_j : ∀ j : Fin v,
        (1 / (u : ℝ)) * ∑ i : Fin u,
            (if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0) ≤
          c_s * β * σ⁻¹ * ((#Q : ℝ) / (v : ℝ)) := by
      intro j
      let fj : Fin w → Fin v → Bool := fun k r => decide (finProdFinEquiv (shiftedRow r j, k) ∈ Q)
      have hcs : ∀ i : Fin u, coordSum fj (G i) = #(shiftedSet (G i) j ∩ Q) := by
        intro i; rw [card_inter_shiftedSet_eq_sum, coordSum_eq_sum]; dsimp only [fj]
        refine Finset.sum_congr rfl fun k _ => by
          by_cases h : finProdFinEquiv (shiftedRow (G i k) j, k) ∈ Q <;> simp [h]
      have hmean : coordMean fj = (#Q : ℝ) / (v : ℝ) := by
        rw [coordMean_eq_sum_card_div]; congr 1
        have hcomm_row : ∀ r : Fin v, shiftedRow r j = shiftedRow j r := fun r =>
          shiftedRow_comm r j
        let e : Fin w × Fin v ≃ Fin (v * w) :=
          { toFun := fun p => finProdFinEquiv (shiftedRow p.2 j, p.1)
            invFun := fun a => let p := finProdFinEquiv.symm a; (p.2, unshiftedRow j p.1)
            left_inv := fun ⟨k, r⟩ => by
              simp only [Equiv.symm_apply_apply]; ext
              · rfl
              · rw [hcomm_row r, unshiftedRow_shiftedRow]
            right_inv := fun a => by
              dsimp only; rw [hcomm_row, shiftedRow_unshiftedRow]
              exact finProdFinEquiv.apply_symm_apply a }
        have hcard :
            (∑ k : Fin w, #(Finset.univ.filter fun r : Fin v => fj k r = true)) = #Q := by
          have hprod_sum :
              (∑ k : Fin w, #(Finset.univ.filter fun r : Fin v => fj k r = true)) =
                #(Finset.univ.filter fun p : Fin w × Fin v => e p ∈ Q) := by
            simp only [Finset.card_filter, Fintype.sum_prod_type, fj, decide_eq_true_eq, e,
              Equiv.coe_fn_mk]
          rw [hprod_sum]
          exact Finset.card_bij (fun p _ => e p)
            (fun _ hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ _ h => e.injective h)
            (fun a ha => ⟨e.symm a, by simp [ha], e.apply_symm_apply a⟩)
        exact_mod_cast hcard
      have hμ_le : coordMean fj ≤ 1 / (σ⁻¹ * β * Real.log (u : ℝ)) := by
        rw [hmean]
        have hnum : (#Q : ℝ) * (σ⁻¹ * β * Real.log (u : ℝ)) ≤ (v : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hQ_small
            (by positivity : 0 ≤ σ⁻¹ * β * Real.log (u : ℝ))
          have hpow : (σ⁻¹) ^ (w - 1) * σ⁻¹ = (σ⁻¹) ^ w := by
            rw [← pow_succ, Nat.sub_add_cancel hw]
          have hsimp : ((1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β) * (σ⁻¹ * β * Real.log (u : ℝ)) =
              (1 / 2 : ℝ) * (σ⁻¹) ^ w * Real.log (u : ℝ) := by
            calc ((1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β) * (σ⁻¹ * β * Real.log (u : ℝ))
                = (1 / 2 : ℝ) * ((σ⁻¹) ^ (w - 1) * σ⁻¹) * (β / β) * Real.log (u : ℝ) := by ring
              _ = (1 / 2 : ℝ) * (σ⁻¹) ^ w * Real.log (u : ℝ) := by
                  rw [hpow, div_self (by linarith), mul_one]
          rw [hsimp] at hmul
          exact hmul.trans hv_lo
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hnum
      have hsamp := hG fj hμ_le
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, ← one_div] at hsamp
      simpa only [hcs, hmean] using hsamp
    calc coalitionInfluence (bernoulliDist (v * w) σ hσ0.le (by linarith)) Q (alFun G)
        ≤ 8 * σ ^ w * ∑ j : Fin v, (1 / (u : ℝ)) * ∑ i : Fin u,
            (if #(shiftedSet (G i) j ∩ Q) ≠ 0 then (σ⁻¹) ^ #(shiftedSet (G i) j ∩ Q) else 0) := by
          refine hsum_ij.trans_eq ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ 8 * σ ^ w * ∑ _j : Fin v, (c_s * β * σ⁻¹ * ((#Q : ℝ) / (v : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (by positivity)
      _ = (#Q : ℝ) * (8 * c_s * β * σ ^ (w - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hv_ne : (v : ℝ) ≠ 0 := by positivity
          calc 8 * σ ^ w * ((v : ℝ) * (c_s * β * σ⁻¹ * ((#Q : ℝ) / (v : ℝ))))
              = (#Q : ℝ) * (8 * c_s * β * (σ ^ w * σ⁻¹)) * ((v : ℝ) / (v : ℝ)) := by ring
            _ = (#Q : ℝ) * (8 * c_s * β * σ ^ (w - 1)) := by
                rw [hσ_split, div_self hv_ne, mul_one]
  · have hgt : (1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β < (#Q : ℝ) := lt_of_not_ge hQ_small
    have hprod_ge : 1 ≤ (#Q : ℝ) * (8 * c_s * β * σ ^ (w - 1)) := by
      have hmul := mul_le_mul_of_nonneg_right hgt.le
        (by positivity : 0 ≤ 8 * c_s * β * σ ^ (w - 1))
      have h1 : (σ⁻¹) ^ (w - 1) * σ ^ (w - 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow]
      have hcancel : (1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β * (8 * c_s * β * σ ^ (w - 1)) =
          4 * c_s := by
        calc (1 / 2 : ℝ) * (σ⁻¹) ^ (w - 1) / β * (8 * c_s * β * σ ^ (w - 1))
            = 4 * c_s * ((σ⁻¹) ^ (w - 1) * σ ^ (w - 1)) * (β / β) := by ring
          _ = 4 * c_s := by rw [h1, div_self (by linarith), mul_one, mul_one]
      rw [hcancel] at hmul
      linarith
    exact (coalitionInfluence_le_one _ Q (alFun G)).trans hprod_ge


end Papers.arxiv_2406_19467
