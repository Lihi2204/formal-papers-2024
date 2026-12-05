module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.IETSubshift
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic

import Mathlib.NumberTheory.Real.Irrational

/-!
# Pairwise-Independent 3-IET Subshift Counterexample

This module formalizes the explicit counterexample for Example `\ref{exampleIET}` of
`main.tex` (`arXiv:2412.10201v1`) when `{a, b}` is linearly
independent over `ℚ` while `{1, a, b}` is rationally dependent: at `a = √2 / 4` and `b = 1 / 2`,
the 3-interval exchange coding subshift `ietSubshift` admits distinct doubly-asymptotic points.

## Main declarations

- `Papers.«arxiv-2412.10201».exists_doublyAsymptotic_ietSubshift_of_pair_indep`:
  for `a = √2 / 4` and `b = 1 / 2`, `{a, b}` is linearly independent over `ℚ`, yet `ietSubshift`
  admits a distinct doubly-asymptotic pair.

## Source correspondence

- `main.tex`, `\label{exampleIET}` (line 726):
  counterexample showing why `1` cannot be omitted from the rational-independence condition on
  `{1, a, b}`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

noncomputable section

open Filter Function Set Dynamics SymbolicDynamics.FullShift

/-! ### Counterexample when only `{a, b}` is rationally independent -/

section Counterexample

private lemma sqrt_two_div_four_bounds :
    0 < Real.sqrt 2 / 4 ∧ Real.sqrt 2 / 4 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by positivity, by linarith, by norm_num⟩

private lemma sqrt_two_div_four_irrational_comb (p q : ℚ)
    (h : (p : ℝ) + (q : ℝ) * (Real.sqrt 2 / 4) = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hne
    have hneR : (q : ℝ) ≠ 0 := by exact_mod_cast hne
    have hsq : Real.sqrt 2 = ((-4 * p / q : ℚ) : ℝ) := by push_cast; field_simp [hneR]; linarith
    exact irrational_sqrt_two ⟨-4 * p / q, hsq.symm⟩
  subst hq; simp only [Rat.cast_zero, zero_mul, add_zero] at h; exact ⟨by exact_mod_cast h, rfl⟩

private lemma pair_rat_indep_counterexample :
    ∀ q₁ q₂ : ℚ, (q₁ : ℝ) * (Real.sqrt 2 / 4) + (q₂ : ℝ) * (1 / 2) = 0 →
      q₁ = 0 ∧ q₂ = 0 := fun q₁ q₂ h ↦ by
  obtain ⟨hp, hq⟩ := sqrt_two_div_four_irrational_comb (q₂ / 2) q₁ (by push_cast; linarith)
  exact ⟨hq, by linarith⟩

private lemma counterexample_lin_false {c₀ : ℚ} {c₁ : ℤ}
    (heq : (c₀ : ℝ) + ((c₁ : ℚ) : ℝ) * (Real.sqrt 2 / 4) = 0) (h : c₁ = 0 → c₀ ≠ 0) : False := by
  obtain ⟨hp, hq⟩ := sqrt_two_div_four_irrational_comb c₀ c₁ heq
  exact h (by exact_mod_cast hq) hp

private lemma counterexample_one_sub_a_orbit_avoids {m r : ℤ} (hm : 0 ≤ m) :
    (1 - Real.sqrt 2 / 4) + (m : ℝ) * (1 - Real.sqrt 2 / 4) -
        (r : ℝ) * (1 + 1 / 2 - Real.sqrt 2 / 4) ∉
      ({0, Real.sqrt 2 / 4, 1 / 2, 1} : Set ℝ) := by
  have hmQ : (0 : ℚ) ≤ m := by exact_mod_cast hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h0 | ha | hb | h1)
  · exact counterexample_lin_false (c₀ := m + 1 - r * (3 / 2)) (c₁ := r - m - 1)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = m + 1 by exact_mod_cast (by omega : r = m + 1)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := m + 1 - r * (3 / 2)) (c₁ := r - m - 2)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = m + 2 by exact_mod_cast (by omega : r = m + 2)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := m + 1 / 2 - r * (3 / 2)) (c₁ := r - m - 1)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = m + 1 by exact_mod_cast (by omega : r = m + 1)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := m - r * (3 / 2)) (c₁ := r - m - 1)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = m + 1 by exact_mod_cast (by omega : r = m + 1)] at h0'; linarith

private lemma counterexample_a_neg_orbit_avoids {m r : ℤ} (hm : 1 ≤ m) :
    Real.sqrt 2 / 4 - (m : ℝ) * (1 - Real.sqrt 2 / 4) -
        (r : ℝ) * (1 + 1 / 2 - Real.sqrt 2 / 4) ∉
      ({0, Real.sqrt 2 / 4, 1 / 2, 1, 1 - Real.sqrt 2 / 4} : Set ℝ) := by
  have hmQ : (1 : ℚ) ≤ m := by exact_mod_cast hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h0 | ha | hb | h1 | h1a)
  · exact counterexample_lin_false (c₀ := -m - r * (3 / 2)) (c₁ := 1 + m + r)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = -m - 1 by exact_mod_cast (by omega : r = -m - 1)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := -m - r * (3 / 2)) (c₁ := m + r)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = -m by exact_mod_cast (by omega : r = -m)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := -m - 1 / 2 - r * (3 / 2)) (c₁ := 1 + m + r)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = -m - 1 by exact_mod_cast (by omega : r = -m - 1)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := -m - 1 - r * (3 / 2)) (c₁ := 1 + m + r)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = -m - 1 by exact_mod_cast (by omega : r = -m - 1)] at h0'; linarith
  · exact counterexample_lin_false (c₀ := -m - 1 - r * (3 / 2)) (c₁ := 2 + m + r)
      (by push_cast; linarith) fun _ h0' ↦ by
        rw [show (r : ℚ) = -m - 2 by exact_mod_cast (by omega : r = -m - 2)] at h0'; linarith

private lemma tendsto_ietMap_of_ne {a b y : ℝ} (hab : a ≤ b) (hy_a : y ≠ a) (hy_b : y ≠ b)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds y)) :
    Tendsto (fun n ↦ ietMap a b (u n)) atTop (nhds (ietMap a b y)) := by
  rcases lt_or_gt_of_ne hy_a with hlt_a | hgt_a
  · rw [ietMap_of_lt_left hlt_a]; exact ((hu.add tendsto_const_nhds).sub tendsto_const_nhds).congr'
      ((hu.eventually (isOpen_Iio.mem_nhds hlt_a)).mono fun _ h ↦ (ietMap_of_lt_left h).symm)
  · rcases lt_or_gt_of_ne hy_b with hlt_b | hgt_b
    · rw [ietMap_of_le_of_lt hgt_a.le hlt_b]
      exact (((hu.sub tendsto_const_nhds).add tendsto_const_nhds).sub tendsto_const_nhds).congr'
        ((hu.eventually (isOpen_Ioo.mem_nhds ⟨hgt_a, hlt_b⟩)).mono fun _ h ↦
          (ietMap_of_le_of_lt h.1.le h.2).symm)
    · rw [ietMap_of_le_right hab hgt_b.le]; exact (hu.sub tendsto_const_nhds).congr'
        ((hu.eventually (isOpen_Ioi.mem_nhds hgt_b)).mono fun _ h ↦
          (ietMap_of_le_right hab h.le).symm)

private lemma tendsto_ietInvMap_of_ne {a b y : ℝ} (hab : a ≤ b) (hy_b : y ≠ 1 - b)
    (hy_a : y ≠ 1 - a) {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds y)) :
    Tendsto (fun n ↦ ietInvMap a b (u n)) atTop (nhds (ietInvMap a b y)) := by
  rcases lt_or_gt_of_ne hy_b with hlt_b | hgt_b
  · rw [ietInvMap_of_lt_left hlt_b]; exact (hu.add tendsto_const_nhds).congr'
      ((hu.eventually (isOpen_Iio.mem_nhds hlt_b)).mono fun _ h ↦ (ietInvMap_of_lt_left h).symm)
  · rcases lt_or_gt_of_ne hy_a with hlt_a | hgt_a
    · rw [ietInvMap_of_le_of_lt hgt_b.le hlt_a]
      exact (((hu.add tendsto_const_nhds).add tendsto_const_nhds).sub tendsto_const_nhds).congr'
        ((hu.eventually (isOpen_Ioo.mem_nhds ⟨hgt_b, hlt_a⟩)).mono fun _ h ↦
          (ietInvMap_of_le_of_lt h.1.le h.2).symm)
    · rw [ietInvMap_of_le_right hab hgt_a.le]
      exact ((hu.sub tendsto_const_nhds).add tendsto_const_nhds).congr'
        ((hu.eventually (isOpen_Ioi.mem_nhds hgt_a)).mono fun _ h ↦
          (ietInvMap_of_le_right hab h.le).symm)

private lemma eventually_ietSymbol_eq_of_tendsto {a b y : ℝ} (hab : a ≤ b) (hy_a : y ≠ a)
    (hy_b : y ≠ b) {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds y)) :
    ∀ᶠ n in atTop, ietSymbol a b (u n) = ietSymbol a b y := by
  rcases lt_or_gt_of_ne hy_a with hlt_a | hgt_a
  · filter_upwards [hu.eventually (isOpen_Iio.mem_nhds hlt_a)] with n hn
    rw [ietSymbol_of_lt_left hn, ietSymbol_of_lt_left hlt_a]
  · rcases lt_or_gt_of_ne hy_b with hlt_b | hgt_b
    · filter_upwards [hu.eventually (isOpen_Ioo.mem_nhds ⟨hgt_a, hlt_b⟩)] with n hn
      rw [ietSymbol_of_le_of_lt hn.1.le hn.2, ietSymbol_of_le_of_lt hgt_a.le hlt_b]
    · filter_upwards [hu.eventually (isOpen_Ioi.mem_nhds hgt_b)] with n hn
      rw [ietSymbol_of_le_right hab hn.le, ietSymbol_of_le_right hab hgt_b.le]

private lemma tendsto_inv_add_ten : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 10)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private def ceXA : Set.Ico (0 : ℝ) 1 :=
  ⟨Real.sqrt 2 / 4, sqrt_two_div_four_bounds.1.le,
    sqrt_two_div_four_bounds.2.1.trans sqrt_two_div_four_bounds.2.2⟩

private def ceX1A : Set.Ico (0 : ℝ) 1 :=
  ⟨1 - Real.sqrt 2 / 4, by linarith [sqrt_two_div_four_bounds.2.1, sqrt_two_div_four_bounds.2.2],
    by linarith [sqrt_two_div_four_bounds.1]⟩

private def ceT : Set.Ico (0 : ℝ) 1 ≃ Set.Ico (0 : ℝ) 1 :=
  ietEquiv (Real.sqrt 2 / 4) (1 / 2) sqrt_two_div_four_bounds.1
    sqrt_two_div_four_bounds.2.1 sqrt_two_div_four_bounds.2.2

private def ceIt (x : Set.Ico (0 : ℝ) 1) (k : ℤ) : Fin 3 :=
  ietItinerary (Real.sqrt 2 / 4) (1 / 2) sqrt_two_div_four_bounds.1
    sqrt_two_div_four_bounds.2.1 sqrt_two_div_four_bounds.2.2 x k

private def ceP (k : ℤ) : Fin 3 :=
  if k < 0 then ceIt ceXA k else if k = 0 then 0 else if k = 1 then 2
    else if k = 2 then 1 else ceIt ceX1A (k - 3)

private def ceQ (k : ℤ) : Fin 3 :=
  if k < 0 then ceIt ceXA k else if k = 0 then 1 else if k = 1 then 2
    else if k = 2 then 0 else ceIt ceX1A (k - 3)

private lemma ce_tendsto_neg {wSeq : ℕ → Set.Ico (0 : ℝ) 1}
    (hw : Tendsto (fun n ↦ (wSeq n : ℝ)) atTop (nhds (Real.sqrt 2 / 4))) {k : ℤ} (hk : k < 0) :
    ∀ᶠ n in atTop, ceIt (wSeq n) k = ceIt ceXA k := by
  have hab := sqrt_two_div_four_bounds.2.1; have hb1 := sqrt_two_div_four_bounds.2.2
  have hxA_av : ∀ j : ℕ, 1 ≤ j → ((ceT ^ (-(j : ℤ))) ceXA : ℝ) ∉
      ({0, Real.sqrt 2 / 4, 1 / 2, 1, 1 - Real.sqrt 2 / 4} : Set ℝ) := fun j hj hmem ↦ by
    obtain ⟨r, hr⟩ := ietEquiv_zpow_cocycle _ _ sqrt_two_div_four_bounds.1 hab hb1 ceXA (-(j : ℤ))
    have hm1 : 1 ≤ -ietStepSum (ceIt ceXA) (-(j : ℤ)) := by
      have := ietStepSum_neg_le_neg (ceIt ceXA) j; omega
    change ((ceT ^ (-(j : ℤ))) ceXA : ℝ) - ceXA.1 -
        (ietStepSum (ceIt ceXA) (-(j : ℤ)) : ℝ) * (1 - Real.sqrt 2 / 4) =
      (r : ℝ) * (1 + 1 / 2 - Real.sqrt 2 / 4) at hr
    have hz : ((ceT ^ (-(j : ℤ))) ceXA : ℝ) = Real.sqrt 2 / 4 -
        ((-ietStepSum (ceIt ceXA) (-(j : ℤ)) : ℤ) : ℝ) * (1 - Real.sqrt 2 / 4) -
          ((-r : ℤ) : ℝ) * (1 + 1 / 2 - Real.sqrt 2 / 4) := by
      push_cast; linarith [show ceXA.1 = Real.sqrt 2 / 4 from rfl]
    exact counterexample_a_neg_orbit_avoids hm1 (r := -r) (hz ▸ hmem)
  have htend : ∀ j : ℕ, Tendsto (fun n ↦ ((ceT ^ (-(j : ℤ))) (wSeq n) : ℝ))
      atTop (nhds ((ceT ^ (-(j : ℤ))) ceXA : ℝ)) := fun j ↦ by
    induction j with
    | zero => simpa [ceXA] using hw
    | succ j ih =>
      have hstep : ∀ x : Set.Ico (0 : ℝ) 1, ((ceT ^ (-((j + 1 : ℕ) : ℤ))) x : ℝ) =
          ietInvMap (Real.sqrt 2 / 4) (1 / 2) ((ceT ^ (-(j : ℤ))) x : ℝ) := fun x ↦ by
        rw [show (-((j + 1 : ℕ) : ℤ)) = -1 + -(j : ℤ) by omega, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]; rfl
      simp_rw [hstep]
      refine tendsto_ietInvMap_of_ne hab.le ?_ ?_ ih
      · cases j with
        | zero => simp [ceXA]; linarith
        | succ j => exact fun h ↦ hxA_av (j + 1) (by omega) (Or.inr (Or.inr (Or.inl (by linarith))))
      · cases j with
        | zero => simp [ceXA]; linarith [hab, hb1]
        | succ j => exact fun h ↦ hxA_av (j + 1) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
  rw [show k = -(j : ℤ) by omega]
  exact eventually_ietSymbol_eq_of_tendsto hab.le
    (fun h ↦ hxA_av j (by omega) (Or.inr (Or.inl h)))
    (fun h ↦ hxA_av j (by omega) (Or.inr (Or.inr (Or.inl h)))) (htend j)

private lemma ce_tendsto_ge3 {wSeq : ℕ → Set.Ico (0 : ℝ) 1}
    (hw3 : Tendsto (fun n ↦ ((ceT ^ (3 : ℤ)) (wSeq n) : ℝ)) atTop (nhds (1 - Real.sqrt 2 / 4)))
    {k : ℤ} (hk : 3 ≤ k) : ∀ᶠ n in atTop, ceIt (wSeq n) k = ceIt ceX1A (k - 3) := by
  have hab := sqrt_two_div_four_bounds.2.1; have hb1 := sqrt_two_div_four_bounds.2.2
  have hx1A_av : ∀ j : ℕ, ((ceT ^ (j : ℤ)) ceX1A : ℝ) ∉
      ({0, Real.sqrt 2 / 4, 1 / 2} : Set ℝ) := fun j hj ↦ by
    obtain ⟨r, hr⟩ := ietEquiv_zpow_cocycle _ _ sqrt_two_div_four_bounds.1 hab hb1 ceX1A (j : ℤ)
    change ((ceT ^ (j : ℤ)) ceX1A : ℝ) - ceX1A.1 -
        (ietStepSum (ceIt ceX1A) (j : ℤ) : ℝ) * (1 - Real.sqrt 2 / 4) =
      (r : ℝ) * (1 + 1 / 2 - Real.sqrt 2 / 4) at hr
    have hz : ((ceT ^ (j : ℤ)) ceX1A : ℝ) = (1 - Real.sqrt 2 / 4) +
        (ietStepSum (ceIt ceX1A) (j : ℤ) : ℝ) * (1 - Real.sqrt 2 / 4) -
          ((-r : ℤ) : ℝ) * (1 + 1 / 2 - Real.sqrt 2 / 4) := by
      push_cast; linarith [show ceX1A.1 = 1 - Real.sqrt 2 / 4 from rfl]
    rw [hz] at hj
    rcases hj with h0 | ha | hb
    · exact counterexample_one_sub_a_orbit_avoids (ietStepSum_nat_nonneg _ j) (Or.inl h0)
    · exact counterexample_one_sub_a_orbit_avoids (ietStepSum_nat_nonneg _ j) (Or.inr (Or.inl ha))
    · exact counterexample_one_sub_a_orbit_avoids (ietStepSum_nat_nonneg _ j)
        (Or.inr (Or.inr (Or.inl hb)))
  have htend : ∀ j : ℕ, Tendsto (fun n ↦ ((ceT ^ ((j : ℤ) + 3)) (wSeq n) : ℝ))
      atTop (nhds ((ceT ^ (j : ℤ)) ceX1A : ℝ)) := fun j ↦ by
    induction j with
    | zero => simpa [ceX1A] using hw3
    | succ j ih =>
      have hstep : ∀ x : Set.Ico (0 : ℝ) 1, ((ceT ^ (((j + 1 : ℕ) : ℤ) + 3)) x : ℝ) =
          ietMap (Real.sqrt 2 / 4) (1 / 2) ((ceT ^ ((j : ℤ) + 3)) x : ℝ) := fun x ↦ by
        rw [show ((j + 1 : ℕ) : ℤ) + 3 = 1 + ((j : ℤ) + 3) by omega, zpow_add, zpow_one,
          Equiv.Perm.mul_apply]; rfl
      have hstep' : ((ceT ^ ((j + 1 : ℕ) : ℤ)) ceX1A : ℝ) =
          ietMap (Real.sqrt 2 / 4) (1 / 2) ((ceT ^ (j : ℤ)) ceX1A : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
      simp_rw [hstep, hstep']
      exact tendsto_ietMap_of_ne hab.le (fun h ↦ hx1A_av j (Or.inr (Or.inl h)))
        (fun h ↦ hx1A_av j (Or.inr (Or.inr h))) ih
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  rw [show k = (j : ℤ) + 3 by omega, show (j : ℤ) + 3 - 3 = (j : ℤ) by omega]
  exact eventually_ietSymbol_eq_of_tendsto hab.le
    (fun h ↦ hx1A_av j (Or.inr (Or.inl h))) (fun h ↦ hx1A_av j (Or.inr (Or.inr h))) (htend j)

private lemma ce_it_tendsto_piecewise {wSeq : ℕ → Set.Ico (0 : ℝ) 1}
    {f : ℤ → Fin 3} {c0 c1 c2 : Fin 3}
    (ht0 : Tendsto (fun n ↦ (wSeq n : ℝ)) atTop (nhds (Real.sqrt 2 / 4)))
    (ht3 : Tendsto (fun n ↦ ((ceT ^ (3 : ℤ)) (wSeq n) : ℝ)) atTop (nhds (1 - Real.sqrt 2 / 4)))
    (h0 : ∀ n : ℕ, ceIt (wSeq n) 0 = c0) (h1 : ∀ n : ℕ, ceIt (wSeq n) 1 = c1)
    (h2 : ∀ n : ℕ, ceIt (wSeq n) 2 = c2)
    (hf : ∀ k, f k = if k < 0 then ceIt ceXA k else if k = 0 then c0
      else if k = 1 then c1 else if k = 2 then c2 else ceIt ceX1A (k - 3)) :
    ∀ k : ℤ, ∀ᶠ n in atTop, ceIt (wSeq n) k = f k := fun k ↦ by
  rw [hf k]; by_cases hk0 : k < 0
  · rw [ite_eq_left hk0]; exact ce_tendsto_neg ht0 hk0
  · rw [ite_eq_right hk0]; rcases eq_or_ne k 0 with rfl | hk0'
    · rw [ite_eq_left rfl]; exact Eventually.of_forall h0
    · rw [ite_eq_right hk0']; rcases eq_or_ne k 1 with rfl | hk1'
      · rw [ite_eq_left rfl]; exact Eventually.of_forall h1
      · rw [ite_eq_right hk1']; rcases eq_or_ne k 2 with rfl | hk2'
        · rw [ite_eq_left rfl]; exact Eventually.of_forall h2
        · rw [ite_eq_right hk2']; exact ce_tendsto_ge3 ht3 (by omega)

private lemma inv_add_ten_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 10) := by positivity

private lemma ce_mem_subshift :
    ceP ∈ ietSubshift (Real.sqrt 2 / 4) (1 / 2) sqrt_two_div_four_bounds.1
        sqrt_two_div_four_bounds.2.1 sqrt_two_div_four_bounds.2.2 ∧
      ceQ ∈ ietSubshift (Real.sqrt 2 / 4) (1 / 2) sqrt_two_div_four_bounds.1
        sqrt_two_div_four_bounds.2.1 sqrt_two_div_four_bounds.2.2 := by
  have h0a := sqrt_two_div_four_bounds.1; have hab := sqrt_two_div_four_bounds.2.1
  have hb1 := sqrt_two_div_four_bounds.2.2
  have h10 : ∀ n : ℕ, 1 / ((n : ℝ) + 10) < Real.sqrt 2 / 4 ∧
      1 / ((n : ℝ) + 10) < (1 / 2 : ℝ) - Real.sqrt 2 / 4 := fun n ↦ by
    have h2 : Real.sqrt 2 < 8 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2gt : 2 / 5 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : 1 / ((n : ℝ) + 10) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩
  let xSeq : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦ ⟨Real.sqrt 2 / 4 - 1 / ((n : ℝ) + 10),
    by linarith [(h10 n).1], by have := inv_add_ten_pos n; linarith [hab, hb1]⟩
  let ySeq : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦ ⟨Real.sqrt 2 / 4 + 1 / ((n : ℝ) + 10),
    by positivity, by linarith [(h10 n).2, hb1]⟩
  have hx1 : ∀ n : ℕ, (ceT (xSeq n) : ℝ) = 1 - 1 / ((n : ℝ) + 10) := fun n ↦ by
    change ietMap (Real.sqrt 2 / 4) (1 / 2) (xSeq n : ℝ) = _
    rw [ietMap_of_lt_left (by simp only [xSeq]; linarith [inv_add_ten_pos n])]
    simp only [xSeq]; ring
  have hx2 : ∀ n : ℕ, ((ceT ^ (2 : ℤ)) (xSeq n) : ℝ) = (1 / 2 : ℝ) - 1 / ((n : ℝ) + 10) :=
    fun n ↦ by
      rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      change ietMap (Real.sqrt 2 / 4) (1 / 2) (ceT (xSeq n) : ℝ) = _
      rw [ietMap_of_le_right hab.le (by rw [hx1]; linarith [h0a, (h10 n).2]), hx1 n]; ring
  have hx3 : ∀ n : ℕ, ((ceT ^ (3 : ℤ)) (xSeq n) : ℝ) =
      (1 - Real.sqrt 2 / 4) - 1 / ((n : ℝ) + 10) := fun n ↦ by
    rw [show (3 : ℤ) = 1 + 2 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change ietMap (Real.sqrt 2 / 4) (1 / 2) ((ceT ^ (2 : ℤ)) (xSeq n) : ℝ) = _
    rw [ietMap_of_le_of_lt (by rw [hx2]; linarith [(h10 n).2])
      (by rw [hx2]; linarith [inv_add_ten_pos n]), hx2 n]; ring
  have hy1 : ∀ n : ℕ, (ceT (ySeq n) : ℝ) = (1 / 2 : ℝ) + 1 / ((n : ℝ) + 10) := fun n ↦ by
    change ietMap (Real.sqrt 2 / 4) (1 / 2) (ySeq n : ℝ) = _
    rw [ietMap_of_le_of_lt (by simp only [ySeq]; linarith [inv_add_ten_pos n])
      (by simp only [ySeq]; linarith [(h10 n).2])]; simp only [ySeq]; ring
  have hy2 : ∀ n : ℕ, ((ceT ^ (2 : ℤ)) (ySeq n) : ℝ) = 1 / ((n : ℝ) + 10) := fun n ↦ by
    rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change ietMap (Real.sqrt 2 / 4) (1 / 2) (ceT (ySeq n) : ℝ) = _
    rw [ietMap_of_le_right hab.le (by rw [hy1]; linarith [inv_add_ten_pos n]), hy1 n]; ring
  have hy3 : ∀ n : ℕ, ((ceT ^ (3 : ℤ)) (ySeq n) : ℝ) =
      (1 - Real.sqrt 2 / 4) + 1 / ((n : ℝ) + 10) := fun n ↦ by
    rw [show (3 : ℤ) = 1 + 2 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change ietMap (Real.sqrt 2 / 4) (1 / 2) ((ceT ^ (2 : ℤ)) (ySeq n) : ℝ) = _
    rw [ietMap_of_lt_left (by rw [hy2]; exact (h10 n).1), hy2 n]; ring
  have hx_tend := ce_it_tendsto_piecewise (wSeq := xSeq) (f := ceP) (c0 := 0) (c1 := 2) (c2 := 1)
    (by simpa [xSeq] using (tendsto_const_nhds (x := Real.sqrt 2 / 4)).sub tendsto_inv_add_ten)
    (by
      simp_rw [hx3]
      simpa using (tendsto_const_nhds (x := 1 - Real.sqrt 2 / 4)).sub tendsto_inv_add_ten)
    (fun n ↦ by
      rw [ceIt, ietItinerary_zero]; apply ietSymbol_of_lt_left
      simp only [xSeq]; linarith [inv_add_ten_pos n])
    (fun n ↦ by
      rw [ceIt, ietItinerary_apply, zpow_one]; apply ietSymbol_of_le_right hab.le
      change (1 / 2 : ℝ) ≤ (ceT (xSeq n) : ℝ); rw [hx1]; linarith [h0a, (h10 n).2])
    (fun n ↦ by
      rw [ceIt, ietItinerary_apply]; apply ietSymbol_of_le_of_lt
      · change Real.sqrt 2 / 4 ≤ ((ceT ^ (2 : ℤ)) (xSeq n) : ℝ)
        rw [hx2]; linarith [(h10 n).2]
      · change ((ceT ^ (2 : ℤ)) (xSeq n) : ℝ) < 1 / 2
        rw [hx2]; linarith [inv_add_ten_pos n])
    (fun _ ↦ rfl)
  have hy_tend := ce_it_tendsto_piecewise (wSeq := ySeq) (f := ceQ) (c0 := 1) (c1 := 2) (c2 := 0)
    (by simpa [ySeq] using (tendsto_const_nhds (x := Real.sqrt 2 / 4)).add tendsto_inv_add_ten)
    (by
      simp_rw [hy3]
      simpa using (tendsto_const_nhds (x := 1 - Real.sqrt 2 / 4)).add tendsto_inv_add_ten)
    (fun n ↦ by
      rw [ceIt, ietItinerary_zero]; apply ietSymbol_of_le_of_lt
      · simp only [ySeq]; linarith [inv_add_ten_pos n]
      · simp only [ySeq]; linarith [(h10 n).2])
    (fun n ↦ by
      rw [ceIt, ietItinerary_apply, zpow_one]; apply ietSymbol_of_le_right hab.le
      change (1 / 2 : ℝ) ≤ (ceT (ySeq n) : ℝ); rw [hy1]; linarith [inv_add_ten_pos n])
    (fun n ↦ by
      rw [ceIt, ietItinerary_apply]; apply ietSymbol_of_lt_left
      change ((ceT ^ (2 : ℤ)) (ySeq n) : ℝ) < _; rw [hy2]; exact (h10 n).1)
    (fun _ ↦ rfl)
  exact ⟨mem_closure_of_tendsto (tendsto_pi_nhds.mpr fun k ↦
      tendsto_const_nhds.congr' ((hx_tend k).mono fun _ h ↦ h.symm))
      (Eventually.of_forall fun n ↦ ⟨xSeq n, rfl⟩),
    mem_closure_of_tendsto (tendsto_pi_nhds.mpr fun k ↦
      tendsto_const_nhds.congr' ((hy_tend k).mono fun _ h ↦ h.symm))
      (Eventually.of_forall fun n ↦ ⟨ySeq n, rfl⟩)⟩

section CounterexampleMetric

attribute [local instance] twoSidedShiftMetricSpace ietSubshiftMetricSpace

private lemma dist_tendsto_zero_of_shift_agree {x y : ℤ → Fin 3} (s : ℤ)
    (hagree_all : ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℤ, k.natAbs ≤ K →
      x (n * s + k) = y (n * s + k)) :
    Tendsto (fun n : ℕ ↦ dist (shift ((n : ℤ) * s) x) (shift ((n : ℤ) * s) y)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  let B : ℕ := (Finset.range K).sup fun m ↦ (intNatEquiv.symm m).natAbs
  obtain ⟨N, hN⟩ := hagree_all B; refine ⟨N, fun n hn ↦ ?_⟩
  let φ : (ℤ → Fin 3) → (ℕ → Fin 3) := fun z m ↦ z (intNatEquiv.symm m)
  have hle : dist (shift ((n : ℤ) * s) x) (shift ((n : ℤ) * s) y) ≤ (1 / 2 : ℝ) ^ K := by
    change @dist (ℕ → Fin 3) (oneSidedShiftMetricSpace (Fin 3)).toDist
      (φ (shift ((n : ℤ) * s) x)) (φ (shift ((n : ℤ) * s) y)) ≤ (1 / 2 : ℝ) ^ K
    rw [← PiNat.mem_cylinder_iff_dist_le]
    intro m hm
    have hm_le := Finset.le_sup (f := fun m ↦ (intNatEquiv.symm m).natAbs) (Finset.mem_range.mpr hm)
    simpa only [φ, shift_apply] using hN n hn (intNatEquiv.symm m) hm_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; exact hle.trans_lt hK

/-- Counterexample showing that pairwise rational independence of `{a, b}` (without `1`) is
insufficient: for `a = √2 / 4` and `b = 1 / 2`, `{a, b}` is linearly independent over `ℚ`, yet
`ietSubshift` admits a distinct doubly-asymptotic pair. -/
theorem exists_doublyAsymptotic_ietSubshift_of_pair_indep :
    ∃ (h0a : 0 < Real.sqrt 2 / 4) (hab : Real.sqrt 2 / 4 < (1 / 2 : ℝ))
      (hb1 : (1 / 2 : ℝ) < 1),
      (∀ q₁ q₂ : ℚ, (q₁ : ℝ) * (Real.sqrt 2 / 4) + (q₂ : ℝ) * (1 / 2) = 0 →
        q₁ = 0 ∧ q₂ = 0) ∧
      ∃ p q : ietSubshift (Real.sqrt 2 / 4) (1 / 2) h0a hab hb1, p ≠ q ∧
        q ∈ stableSet (ietShift (Real.sqrt 2 / 4) (1 / 2) h0a hab hb1) p ∧
        q ∈ unstableSet (ietShift (Real.sqrt 2 / 4) (1 / 2) h0a hab hb1) p := by
  refine ⟨sqrt_two_div_four_bounds.1, sqrt_two_div_four_bounds.2.1, sqrt_two_div_four_bounds.2.2,
    pair_rat_indep_counterexample, ⟨ceP, ce_mem_subshift.1⟩, ⟨ceQ, ce_mem_subshift.2⟩, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrArg Subtype.val h) 0; simp [ceP, ceQ] at h0
  · rw [mem_stableSet_iff]
    simp_rw [ietSubshift_dist_eq, ietShift_zpow_apply, Subshift.coe_restrictShift]
    have ht := dist_tendsto_zero_of_shift_agree (x := ceP) (y := ceQ) 1 fun K ↦
      ⟨K + 3, fun n hn k hk ↦ by
        simp only [Int.mul_one, ceP, ceQ, ite_eq_right (by omega : ¬ ((n : ℤ) + k < 0)),
          ite_eq_right (by omega : (n : ℤ) + k ≠ 0), ite_eq_right (by omega : (n : ℤ) + k ≠ 1),
          ite_eq_right (by omega : (n : ℤ) + k ≠ 2)]⟩
    simpa using ht
  · rw [mem_unstableSet_iff]
    simp_rw [ietSubshift_dist_eq, ietShift_zpow_apply, Subshift.coe_restrictShift]
    have ht := dist_tendsto_zero_of_shift_agree (x := ceP) (y := ceQ) (-1) fun K ↦
      ⟨K + 1, fun n hn k hk ↦ by
        simp only [Int.mul_neg, Int.mul_one, ceP, ceQ, ite_eq_left (by omega : -(n : ℤ) + k < 0)]⟩
    simpa [mul_neg_one] using ht

end CounterexampleMetric

end Counterexample

end

end Papers.arxiv_2412_10201
