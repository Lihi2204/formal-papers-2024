module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.SingularSequences
public import Mathlib.Tactic.FinCases

/-!
# Roberts' Rational Five-Vortex Singular Sequence Witness and Proposition 4.1 Counterexample

This module constructs Roberts' five-vortex continuum (referenced in Section 5.2, line 858) via
the explicit rational parameterization $a_n = \frac{(n+2)^2 + 1}{2(n+2)}$,
$b_n = \frac{(n+2)^2 - 1}{2(n+2)}$ ($a_n^2 - b_n^2 = 1$) with nonzero real vorticities
$\Gamma = (2, 2, -1, 2, 2)$ and $\Lambda = 1$:

* `robertsSingularSequence`: an unconditional, non-degenerate five-vortex `SingularSequence`
  realizing the $C = 2$ alternating four-cycle diagram of Section 5.2 (Figure 3, right).
* `not_prp_sumT12_reciprocal_literal`: formal standard-Lean-axioms counterexample refuting the
  literal typographical formula $\overline{\Lambda} z_{12} w_{12} \sim 1 / (\Gamma_1 + \Gamma_2)$
  at `finiteness_of_5-VCC-Diagram_by_hand_arxiv.tex:467` (where $\overline{\Lambda} z_{12} w_{12} =
  4 = \Gamma_1 + \Gamma_2$ rather than $\frac{1}{4}$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open Filter Topology
open scoped BigOperators ComplexConjugate

/-- Vorticities $\Gamma = (2, 2, -1, 2, 2)$ for Roberts' five-vortex continuum (ordered so that
vertices `0` and `1` are the $z$-close $z$-circled pair). -/
def robertsVorticities : Fin 5 → ℝ := ![2, 2, -1, 2, 2]

theorem robertsVorticities_ne_zero (i : Fin 5) : robertsVorticities i ≠ 0 := by
  fin_cases i <;> simp [robertsVorticities]

/-- Rational parameter $a_n = \frac{(n+2)^2 + 1}{2(n+2)}$ satisfying $a_n^2 - b_n^2 = 1$. -/
def robertsParamA (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) ^ 2 + 1) / (2 * ((n : ℝ) + 2))

/-- Rational parameter $b_n = \frac{(n+2)^2 - 1}{2(n+2)}$ satisfying $a_n^2 - b_n^2 = 1$. -/
def robertsParamB (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) ^ 2 - 1) / (2 * ((n : ℝ) + 2))

private theorem robertsParam_identities (n : ℕ) :
    robertsParamA n ^ 2 - robertsParamB n ^ 2 = 1 ∧
      2 * robertsParamA n = ((n : ℝ) + 2) + ((n : ℝ) + 2)⁻¹ ∧
      2 * robertsParamB n = ((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹ ∧
      1 / 2 ≤ robertsParamB n ∧ robertsParamB n < robertsParamA n := by
  set t : ℝ := (n : ℝ) + 2
  have ht2 : 2 ≤ t := by dsimp [t]; linarith
  have ht : t ≠ 0 := by linarith
  have h1 : robertsParamA n ^ 2 - robertsParamB n ^ 2 = 1 := by
    unfold robertsParamA robertsParamB; field_simp [ht]; ring
  have h2 : 2 * robertsParamA n = t + t⁻¹ := by
    unfold robertsParamA; field_simp [ht]; ring
  have h3 : 2 * robertsParamB n = t - t⁻¹ := by
    unfold robertsParamB; field_simp [ht]; ring
  have hinv_le : t⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  exact ⟨h1, h2, h3, by linarith, by linarith [show 0 < t⁻¹ from inv_pos.mpr (by linarith)]⟩

/-- Real $z$-coordinate profile $(2a_n, 2b_n, 0, -2a_n, -2b_n)$ of Roberts' continuum. -/
def robertsRealZ (n : ℕ) : Fin 5 → ℝ :=
  ![2 * robertsParamA n, 2 * robertsParamB n, 0, -(2 * robertsParamA n), -(2 * robertsParamB n)]

/-- Real $w$-coordinate profile $(2a_n, -2b_n, 0, -2a_n, 2b_n)$ of Roberts' continuum. -/
def robertsRealW (n : ℕ) : Fin 5 → ℝ :=
  ![2 * robertsParamA n, -(2 * robertsParamB n), 0, -(2 * robertsParamA n), 2 * robertsParamB n]

private theorem robertsRealZ_diff_ge (n : ℕ) {j k : Fin 5} (hjk : j ≠ k) :
    (2 * robertsParamA n)⁻¹ ≤ |robertsRealZ n k - robertsRealZ n j| := by
  obtain ⟨_, h2a, h2b, hb_ge, hba⟩ := robertsParam_identities n
  set t : ℝ := (n : ℝ) + 2
  have ht2 : 2 ≤ t := by dsimp [t]; linarith
  have ha_pos : 0 < robertsParamA n := by linarith
  have hmin1 : (2 * robertsParamA n)⁻¹ ≤ 2 * robertsParamA n - 2 * robertsParamB n := by
    have hd : 2 * robertsParamA n - 2 * robertsParamB n = 2 * t⁻¹ := by linarith
    rw [hd, inv_le_iff_one_le_mul₀ (by positivity), h2a]
    have ht_pos : 0 < t := by linarith
    calc (1 : ℝ) ≤ 2 := by norm_num
      _ ≤ 2 + 2 * t⁻¹ ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = 2 * t⁻¹ * (t + t⁻¹) := by field_simp [ht_pos.ne']
  have hmin2 : (2 * robertsParamA n)⁻¹ ≤ 2 * robertsParamB n := by
    have hinv1 : (2 * robertsParamA n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  fin_cases j <;> fin_cases k
  all_goals try exact absurd rfl hjk
  all_goals {
    dsimp [robertsRealZ]
    first
    | (rw [abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith)]; linarith)
  }

private theorem robertsRealW_eq_perm (n : ℕ) (i : Fin 5) :
    robertsRealW n i = robertsRealZ n (![0, 4, 2, 3, 1] i) := by
  fin_cases i <;> rfl

private theorem robertsRealW_diff_ge (n : ℕ) {j k : Fin 5} (hjk : j ≠ k) :
    (2 * robertsParamA n)⁻¹ ≤ |robertsRealW n k - robertsRealW n j| := by
  rw [robertsRealW_eq_perm, robertsRealW_eq_perm]
  refine robertsRealZ_diff_ge n ?_
  intro heq
  fin_cases j <;> fin_cases k <;> simp at hjk heq

/-- Explicit rational extended configuration $\mathcal{Q}^{(n)}$ of Roberts' continuum on `Fin 5`
with $\Lambda = 1$. -/
def robertsExtendedConfig (n : ℕ) : ExtendedConfig 5 where
  z i := (robertsRealZ n i : ℂ)
  w i := (robertsRealW n i : ℂ)
  Z j k := if j = k then 0 else ((robertsRealW n k - robertsRealW n j : ℝ) : ℂ)⁻¹
  W j k := if j = k then 0 else ((robertsRealZ n k - robertsRealZ n j : ℝ) : ℂ)⁻¹

private theorem robertsRealZ_balance (n : ℕ) (i : Fin 5) :
    robertsRealW n i =
      ∑ j ∈ Finset.univ.erase i,
        robertsVorticities j * (robertsRealZ n i - robertsRealZ n j)⁻¹ := by
  obtain ⟨hsq, _, _, hb_ge, hba⟩ := robertsParam_identities n
  set a : ℝ := robertsParamA n with ha_def
  set b : ℝ := robertsParamB n with hb_def
  have hb_pos : 0 < b := by linarith
  have ha_pos : 0 < a := lt_trans hb_pos hba
  have ha : a ≠ 0 := ha_pos.ne'
  have hb : b ≠ 0 := hb_pos.ne'
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hba.ne
  have hapb : a + b ≠ 0 := by positivity
  have hid_a : 2 * (2 * a - 2 * b)⁻¹ + 2 * (2 * a + 2 * b)⁻¹ = 2 * a := by
    calc 2 * (2 * a - 2 * b)⁻¹ + 2 * (2 * a + 2 * b)⁻¹
      _ = 2 * a / (a ^ 2 - b ^ 2) := by field_simp [hab, hapb]; ring
      _ = 2 * a := by rw [hsq, div_one]
  have hid_b : 2 * (2 * b - 2 * a)⁻¹ + 2 * (2 * b + 2 * a)⁻¹ = -(2 * b) := by
    calc 2 * (2 * b - 2 * a)⁻¹ + 2 * (2 * b + 2 * a)⁻¹
      _ = -(2 * b) / (a ^ 2 - b ^ 2) := by field_simp [hba', hapb]; ring
      _ = -(2 * b) := by rw [hsq, div_one]
  have hcancel : ∀ x : ℝ, x ≠ 0 → (-1 : ℝ) * x⁻¹ + 2 * (2 * x)⁻¹ = 0 := fun x hx ↦ by
    field_simp [hx]
    ring
  have hsum_eq : ∑ j ∈ Finset.univ.erase i,
        robertsVorticities j * (robertsRealZ n i - robertsRealZ n j)⁻¹ =
      ∑ j : Fin 5, if j = i then 0 else
        robertsVorticities j * (robertsRealZ n i - robertsRealZ n j)⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if j = i then (0 : ℝ) else
        robertsVorticities j * (robertsRealZ n i - robertsRealZ n j)⁻¹) (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hsum_eq, Fin.sum_univ_five]
  fin_cases i
  · dsimp [robertsRealW, robertsRealZ, robertsVorticities]
    have hc := hcancel (2 * a) (by positivity)
    rw [show (2 * a - -(2 * a)) = 2 * (2 * a) by ring,
      show (2 * a - -(2 * b)) = 2 * a + 2 * b by ring, sub_zero]
    linarith [hid_a, hc]
  · dsimp [robertsRealW, robertsRealZ, robertsVorticities]
    have hc := hcancel (2 * b) (by positivity)
    rw [show (2 * b - -(2 * b)) = 2 * (2 * b) by ring,
      show (2 * b - -(2 * a)) = 2 * b + 2 * a by ring, sub_zero]
    linarith [hid_b, hc]
  · dsimp [robertsRealW, robertsRealZ, robertsVorticities]
    simp only [zero_sub, inv_neg]
    ring
  · dsimp [robertsRealW, robertsRealZ, robertsVorticities]
    rw [← ha_def, ← hb_def]
    have hc := hcancel (2 * a) (by positivity)
    rw [show (-(2 * a) - 2 * a) = -(2 * (2 * a)) by ring,
      show (-(2 * a) - 2 * b) = -(2 * a + 2 * b) by ring,
      show (-(2 * a) - -(2 * b)) = -(2 * a - 2 * b) by ring, sub_zero]
    simp only [inv_neg]
    linarith [hid_a, hc]
  · dsimp [robertsRealW, robertsRealZ, robertsVorticities]
    rw [← ha_def, ← hb_def]
    have hc := hcancel (2 * b) (by positivity)
    rw [show (-(2 * b) - 2 * b) = -(2 * (2 * b)) by ring,
      show (-(2 * b) - 2 * a) = -(2 * b + 2 * a) by ring,
      show (-(2 * b) - -(2 * a)) = -(2 * b - 2 * a) by ring, sub_zero]
    simp only [inv_neg]
    linarith [hid_b, hc]

private theorem robertsRealW_balance (n : ℕ) (i : Fin 5) :
    robertsRealZ n i =
      ∑ j ∈ Finset.univ.erase i,
        robertsVorticities j * (robertsRealW n i - robertsRealW n j)⁻¹ := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 4
  have hZW : ∀ k : Fin 5, robertsRealW n k = robertsRealZ n (σ k) := by
    intro k; fin_cases k <;> rfl
  have hWZ : robertsRealZ n i = robertsRealW n (σ i) := by
    fin_cases i <;> rfl
  have hvort : ∀ k : Fin 5, robertsVorticities (σ k) = robertsVorticities k := by
    intro k; fin_cases k <;> rfl
  rw [hWZ, robertsRealZ_balance n (σ i)]
  refine Finset.sum_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun k hk ↦ ⟨σ k, ?_, σ.symm_apply_apply k⟩) (fun j _ ↦ ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    intro heq
    exact hj (by simpa using congrArg σ heq)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact σ.injective.ne hk
  · have h1 := hvort (σ.symm j)
    have h2 := hZW (σ.symm j)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, hZW i, h2]

/-- Every `robertsExtendedConfig n` solves System (6) with $\Gamma = (2, 2, -1, 2, 2)$,
$\Lambda = 1$, and has $\|\mathcal{Z}^{(n)}\| = \|\mathcal{W}^{(n)}\| = 2 a_n$. -/
theorem robertsExtendedConfig_isMaxNorm (n : ℕ) :
    IsMaxNormComplexCC robertsVorticities 1 (robertsExtendedConfig n) ∧
      (robertsExtendedConfig n).normZ = 2 * robertsParamA n ∧
      ‖(robertsExtendedConfig n).vecZ (Sum.inl 0)‖ = 2 * robertsParamA n ∧
      ‖(robertsExtendedConfig n).vecW (Sum.inl 0)‖ = 2 * robertsParamA n := by
  obtain ⟨_, _, _, hb_ge, hba⟩ := robertsParam_identities n
  have hb_pos : 0 < robertsParamB n := by linarith
  have ha_pos : 0 < robertsParamA n := lt_trans hb_pos hba
  have h2a_pos : 0 < 2 * robertsParamA n := by positivity
  have hsol : IsExtendedSolution robertsVorticities 1 (robertsExtendedConfig n) := {
    norm_lambda := norm_one
    eq_z := fun i ↦ by
      rw [one_mul]
      have hr := congrArg Complex.ofReal (robertsRealW_balance n i)
      rw [Complex.ofReal_sum] at hr
      refine (by rfl : (robertsExtendedConfig n).z i = (robertsRealZ n i : ℂ)).trans
        (hr.trans (Finset.sum_congr rfl fun j hj ↦ ?_))
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [robertsExtendedConfig, hji]
    eq_w := fun i ↦ by
      rw [map_one, one_mul]
      have hr := congrArg Complex.ofReal (robertsRealZ_balance n i)
      rw [Complex.ofReal_sum] at hr
      refine (by rfl : (robertsExtendedConfig n).w i = (robertsRealW n i : ℂ)).trans
        (hr.trans (Finset.sum_congr rfl fun j hj ↦ ?_))
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [robertsExtendedConfig, hji]
    mul_wDiff := fun j k hjk ↦ by
      have hne : j ≠ k := hjk.ne
      have hd_pos := lt_of_lt_of_le (inv_pos.mpr h2a_pos) (robertsRealW_diff_ge n hne)
      have hd_ne : ((robertsRealW n k - robertsRealW n j : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (abs_pos.mp hd_pos)
      simp only [robertsExtendedConfig, ExtendedConfig.wDiff_apply, hne, ↓reduceIte,
        ← Complex.ofReal_sub]
      exact inv_mul_cancel₀ hd_ne
    mul_zDiff := fun j k hjk ↦ by
      have hne : j ≠ k := hjk.ne
      have hd_pos := lt_of_lt_of_le (inv_pos.mpr h2a_pos) (robertsRealZ_diff_ge n hne)
      have hd_ne : ((robertsRealZ n k - robertsRealZ n j : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (abs_pos.mp hd_pos)
      simp only [robertsExtendedConfig, ExtendedConfig.zDiff_apply, hne, ↓reduceIte,
        ← Complex.ofReal_sub]
      exact inv_mul_cancel₀ hd_ne
    skew_Z := fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [robertsExtendedConfig]
      · have hkj : k ≠ j := Ne.symm hjk
        simp only [robertsExtendedConfig, hjk, hkj, ↓reduceIte]
        have hsub : ((robertsRealW n k - robertsRealW n j : ℝ) : ℂ) =
            -((robertsRealW n j - robertsRealW n k : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, inv_neg]
    skew_W := fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [robertsExtendedConfig]
      · have hkj : k ≠ j := Ne.symm hjk
        simp only [robertsExtendedConfig, hjk, hkj, ↓reduceIte]
        have hsub : ((robertsRealZ n k - robertsRealZ n j : ℝ) : ℂ) =
            -((robertsRealZ n j - robertsRealZ n k : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, inv_neg]
  }
  have hz0 : ‖(robertsExtendedConfig n).vecZ (Sum.inl 0)‖ = 2 * robertsParamA n := by
    change ‖((2 * robertsParamA n : ℝ) : ℂ)‖ = 2 * robertsParamA n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2a_pos]
  have hw0 : ‖(robertsExtendedConfig n).vecW (Sum.inl 0)‖ = 2 * robertsParamA n := by
    change ‖((2 * robertsParamA n : ℝ) : ℂ)‖ = 2 * robertsParamA n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2a_pos]
  have hnormZ : (robertsExtendedConfig n).normZ = 2 * robertsParamA n := by
    apply le_antisymm
    · refine (robertsExtendedConfig n).normZ_le_of_forall h2a_pos.le (fun i ↦ ?_) (fun j k hjk ↦ ?_)
      · fin_cases i <;> simp [robertsExtendedConfig, robertsRealZ, Complex.norm_real,
          abs_of_pos ha_pos, abs_of_pos hb_pos] <;> linarith
      · have hne : j ≠ k := hjk.ne
        simp only [robertsExtendedConfig, hne, ↓reduceIte, norm_inv, Complex.norm_real,
          Real.norm_eq_abs]
        exact inv_le_of_inv_le₀ h2a_pos (robertsRealW_diff_ge n hne)
    · have h := (robertsExtendedConfig n).norm_z_le_normZ 0
      rwa [← ExtendedConfig.vecZ_inl, hz0] at h
  have hnormW : (robertsExtendedConfig n).normW = 2 * robertsParamA n := by
    apply le_antisymm
    · refine ((robertsExtendedConfig n).swapZW).normZ_le_of_forall h2a_pos.le
        (fun i ↦ ?_) (fun j k hjk ↦ ?_)
      · fin_cases i <;> simp [robertsExtendedConfig, robertsRealW, Complex.norm_real,
          abs_of_pos ha_pos, abs_of_pos hb_pos] <;> linarith
      · have hne : j ≠ k := hjk.ne
        simp only [ExtendedConfig.swapZW_Z, robertsExtendedConfig, hne, ↓reduceIte, norm_inv,
          Complex.norm_real, Real.norm_eq_abs]
        exact inv_le_of_inv_le₀ h2a_pos (robertsRealZ_diff_ge n hne)
    · have h := (robertsExtendedConfig n).norm_w_le_normW 0
      rwa [← ExtendedConfig.vecW_inl, hw0] at h
  exact ⟨⟨hsol, hnormZ.trans hnormW.symm⟩, hnormZ, hz0, hw0⟩

/-- Limiting unit vector `limZ` of Roberts' 5-vortex continuum as $n \to \infty$. -/
def robertsLimZ : ExtendedIndex 5 → ℂ
  | Sum.inl 0 => 1
  | Sum.inl 1 => 1
  | Sum.inl 2 => 0
  | Sum.inl 3 => -1
  | Sum.inl 4 => -1
  | Sum.inr ⟨(0, 4), _⟩ => -(1 / 2 : ℂ)
  | Sum.inr ⟨(1, 3), _⟩ => -(1 / 2 : ℂ)
  | Sum.inr _ => 0

/-- Limiting unit vector `limW` of Roberts' 5-vortex continuum as $n \to \infty$. -/
def robertsLimW : ExtendedIndex 5 → ℂ
  | Sum.inl 0 => 1
  | Sum.inl 1 => -1
  | Sum.inl 2 => 0
  | Sum.inl 3 => -1
  | Sum.inl 4 => 1
  | Sum.inr ⟨(0, 1), _⟩ => -(1 / 2 : ℂ)
  | Sum.inr ⟨(3, 4), _⟩ => (1 / 2 : ℂ)
  | Sum.inr _ => 0

private theorem tendsto_roberts_small_pair {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, ((n : ℝ) + 2) / 2 ≤ |f n|) :
    Tendsto (fun n : ℕ ↦ ((2 * robertsParamA n)⁻¹ • (((f n : ℝ) : ℂ))⁻¹)) atTop (nhds 0) := by
  have ht_inv2 : Tendsto (fun n : ℕ ↦ 2 * (((n : ℝ) + 2)⁻¹ : ℝ) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹ : ℝ)) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (h1.pow 2).const_mul 2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht_inv2)
  set t : ℝ := (n : ℝ) + 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  obtain ⟨_, h2a, _, _, _⟩ := robertsParam_identities n
  have ha_ge : t ≤ 2 * robertsParamA n := by rw [h2a]; linarith [show 0 ≤ t⁻¹ by positivity]
  have hf_ge : t / 2 ≤ |f n| := hf n
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_lt_of_le ht_pos ha_ge),
    norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (2 * robertsParamA n)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos ha_ge
  have h2 : |f n|⁻¹ ≤ 2 * t⁻¹ := by
    have hinv := inv_anti₀ (half_pos ht_pos) hf_ge
    rwa [inv_div, div_eq_mul_inv] at hinv
  calc (2 * robertsParamA n)⁻¹ * |f n|⁻¹
    _ ≤ t⁻¹ * (2 * t⁻¹) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * t⁻¹ ^ 2 := by ring

private theorem roberts_aux_limits :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2 : ℂ) - (((n : ℝ) + 2 : ℂ))⁻¹) /
      (((n : ℝ) + 2 : ℂ) + (((n : ℝ) + 2 : ℂ))⁻¹))) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2 : ℂ) + (((n : ℝ) + 2 : ℂ))⁻¹)⁻¹ *
      (-(2 * (((n : ℝ) + 2 : ℂ))⁻¹))⁻¹)) atTop (nhds (-(1 / 2 : ℂ))) := by
  have ht_invR : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹ : ℝ)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_invC : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2 : ℂ))⁻¹) atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp ht_invR
    exact h.congr fun n ↦ by simp only [Function.comp_apply]; push_cast; rfl
  have ht_inv2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2 : ℂ))⁻¹ ^ 2) atTop (nhds 0) := by
    simpa using ht_invC.pow 2
  have h1 : Tendsto (fun n : ℕ ↦ (1 - (((n : ℝ) + 2 : ℂ))⁻¹ ^ 2) /
      (1 + (((n : ℝ) + 2 : ℂ))⁻¹ ^ 2)) atTop (nhds ((1 - 0) / (1 + 0))) :=
    ((tendsto_const_nhds (x := (1 : ℂ))).sub ht_inv2).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add ht_inv2) (by norm_num)
  have hlim1 : ((1 - 0) / (1 + 0) : ℂ) = 1 := by norm_num
  rw [hlim1] at h1
  have h2 : Tendsto (fun n : ℕ ↦ -((1 : ℂ) / (2 * (1 + (((n : ℝ) + 2 : ℂ))⁻¹ ^ 2))))
      atTop (nhds (-((1 : ℂ) / (2 * (1 + 0))))) :=
    (((tendsto_const_nhds (x := (1 : ℂ))).div
      (((tendsto_const_nhds (x := (1 : ℂ))).add ht_inv2).const_mul 2) (by norm_num)).neg)
  have hlim2 : (-((1 : ℂ) / (2 * (1 + 0))) : ℂ) = -(1 / 2 : ℂ) := by norm_num
  rw [hlim2] at h2
  refine ⟨h1.congr fun n ↦ ?_, h2.congr fun n ↦ ?_⟩
  · have htR : ((n : ℝ) + 2) ≠ 0 := by positivity
    have ht : ((n : ℝ) + 2 : ℂ) ≠ 0 := by exact_mod_cast htR
    field_simp [ht]
  · have htR : ((n : ℝ) + 2) ≠ 0 := by positivity
    have ht : ((n : ℝ) + 2 : ℂ) ≠ 0 := by exact_mod_cast htR
    have ht2c : ((n : ℝ) + 2 : ℂ) ^ 2 + 1 ≠ 0 := by
      intro hc
      have hr : ((n : ℝ) + 2) ^ 2 + 1 = 0 := by exact_mod_cast hc
      nlinarith
    field_simp [ht, ht2c]

/-- **Unconditional non-degenerate 5-vortex singular sequence witness**: Roberts' rational
five-vortex continuum forms a genuine `SingularSequence robertsVorticities 1` on `Fin 5` with
nonzero real vorticities. -/
def robertsSingularSequence : SingularSequence robertsVorticities 1 where
  seq := robertsExtendedConfig
  isMaxNorm n := (robertsExtendedConfig_isMaxNorm n).1
  normZ_pos n := by
    rw [(robertsExtendedConfig_isMaxNorm n).2.1]
    have h := (robertsParam_identities n).2.2.2
    linarith [h.1, h.2]
  tendsto_normZ := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    rw [(robertsExtendedConfig_isMaxNorm n).2.1, (robertsParam_identities n).2.1]
    have hpos : 0 ≤ ((n : ℝ) + 2)⁻¹ := by positivity
    have hnB : B ≤ (n : ℝ) + 2 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    linarith
  maxIdxZ := Sum.inl 0
  norm_maxIdxZ n := by
    rw [(robertsExtendedConfig_isMaxNorm n).2.2.1, (robertsExtendedConfig_isMaxNorm n).2.1]
  limZ := robertsLimZ
  tendsto_unitZ := by
    rw [tendsto_pi_nhds]
    obtain ⟨hlim_pos1, hlim_half⟩ := roberts_aux_limits
    rintro (i | ⟨⟨j, k⟩, hjk⟩)
    · fin_cases i
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hpos := (robertsParam_identities n).2.2.2
        have ha : ((2 * robertsParamA n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [hpos.1, hpos.2])
        change (1 : ℂ) = ((robertsExtendedConfig n).normZ)⁻¹ •
          (robertsExtendedConfig n).vecZ (Sum.inl 0)
        rw [(robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecZ_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealZ]
        exact (inv_mul_cancel₀ ha).symm
      · refine hlim_pos1.congr fun n ↦ ?_
        obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
        change _ = ((robertsExtendedConfig n).normZ)⁻¹ •
          (robertsExtendedConfig n).vecZ (Sum.inl 1)
        rw [(robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecZ_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealZ]
        rw [h2a, h2b]
        push_cast; ring
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        change (0 : ℂ) = ((robertsExtendedConfig n).normZ)⁻¹ •
          (robertsExtendedConfig n).vecZ (Sum.inl 2)
        rw [ExtendedConfig.vecZ_inl]
        simp [robertsExtendedConfig, robertsRealZ]
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hpos := (robertsParam_identities n).2.2.2
        have ha : (robertsParamA n : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [hpos.1, hpos.2])
        change (-1 : ℂ) = ((robertsExtendedConfig n).normZ)⁻¹ •
          (robertsExtendedConfig n).vecZ (Sum.inl 3)
        rw [(robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecZ_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealZ]
        push_cast; field_simp [ha]
      · refine hlim_pos1.neg.congr fun n ↦ ?_
        obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
        change _ = ((robertsExtendedConfig n).normZ)⁻¹ •
          (robertsExtendedConfig n).vecZ (Sum.inl 4)
        rw [(robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecZ_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealZ]
        rw [h2a, h2b]
        push_cast; ring
    · have hfun : (fun n ↦ (((robertsExtendedConfig n).normZ)⁻¹ •
            (robertsExtendedConfig n).vecZ) (Sum.inr ⟨(j, k), hjk⟩)) =
          fun n ↦ (2 * robertsParamA n)⁻¹ •
            (((robertsRealW n k - robertsRealW n j : ℝ) : ℂ))⁻¹ := by
        ext n
        rw [Pi.smul_apply, (robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecZ_inr]
        simp only [robertsExtendedConfig, hjk.ne, ↓reduceIte]
      rw [hfun]
      fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
      all_goals {
        first
        | (refine hlim_half.congr fun n ↦ ?_
           obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
           rw [Complex.real_smul, Complex.ofReal_inv]
           dsimp [robertsRealW]
           rw [h2a, h2b]
           push_cast; congr 2; ring)
        | (refine tendsto_roberts_small_pair fun n ↦ ?_
           set t : ℝ := (n : ℝ) + 2
           have ht2 : 2 ≤ t := by dsimp [t]; linarith
           have hinv_le : t⁻¹ ≤ 1 / 2 := by
             rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
           obtain ⟨_, h2a, h2b, hb_ge, hba⟩ := robertsParam_identities n
           dsimp [robertsRealW]
           first
           | (rw [abs_of_nonneg (by linarith)]; linarith)
           | (rw [abs_of_nonpos (by linarith)]; linarith))
      }
  maxIdxW := Sum.inl 0
  norm_maxIdxW n := by
    rw [(robertsExtendedConfig_isMaxNorm n).2.2.2,
      ← ((robertsExtendedConfig_isMaxNorm n).1).2, (robertsExtendedConfig_isMaxNorm n).2.1]
  limW := robertsLimW
  tendsto_unitW := by
    rw [tendsto_pi_nhds]
    obtain ⟨hlim_pos1, hlim_half⟩ := roberts_aux_limits
    rintro (i | ⟨⟨j, k⟩, hjk⟩)
    · fin_cases i
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hpos := (robertsParam_identities n).2.2.2
        have ha : ((2 * robertsParamA n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [hpos.1, hpos.2])
        change (1 : ℂ) = ((robertsExtendedConfig n).normW)⁻¹ •
          (robertsExtendedConfig n).vecW (Sum.inl 0)
        rw [← ((robertsExtendedConfig_isMaxNorm n).1).2,
          (robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecW_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealW]
        exact (inv_mul_cancel₀ ha).symm
      · refine hlim_pos1.neg.congr fun n ↦ ?_
        obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
        change _ = ((robertsExtendedConfig n).normW)⁻¹ •
          (robertsExtendedConfig n).vecW (Sum.inl 1)
        rw [← ((robertsExtendedConfig_isMaxNorm n).1).2,
          (robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecW_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealW]
        rw [h2a, h2b]
        push_cast; ring
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        change (0 : ℂ) = ((robertsExtendedConfig n).normW)⁻¹ •
          (robertsExtendedConfig n).vecW (Sum.inl 2)
        rw [ExtendedConfig.vecW_inl]
        simp [robertsExtendedConfig, robertsRealW]
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hpos := (robertsParam_identities n).2.2.2
        have ha : (robertsParamA n : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [hpos.1, hpos.2])
        change (-1 : ℂ) = ((robertsExtendedConfig n).normW)⁻¹ •
          (robertsExtendedConfig n).vecW (Sum.inl 3)
        rw [← ((robertsExtendedConfig_isMaxNorm n).1).2,
          (robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecW_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealW]
        push_cast; field_simp [ha]
      · refine hlim_pos1.congr fun n ↦ ?_
        obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
        change _ = ((robertsExtendedConfig n).normW)⁻¹ •
          (robertsExtendedConfig n).vecW (Sum.inl 4)
        rw [← ((robertsExtendedConfig_isMaxNorm n).1).2,
          (robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecW_inl,
          Complex.real_smul, Complex.ofReal_inv]
        dsimp [robertsExtendedConfig, robertsRealW]
        rw [h2a, h2b]
        push_cast; ring
    · have hfun : (fun n ↦ (((robertsExtendedConfig n).normW)⁻¹ •
            (robertsExtendedConfig n).vecW) (Sum.inr ⟨(j, k), hjk⟩)) =
          fun n ↦ (2 * robertsParamA n)⁻¹ •
            (((robertsRealZ n k - robertsRealZ n j : ℝ) : ℂ))⁻¹ := by
        ext n
        rw [Pi.smul_apply, ← ((robertsExtendedConfig_isMaxNorm n).1).2,
          (robertsExtendedConfig_isMaxNorm n).2.1, ExtendedConfig.vecW_inr]
        simp only [robertsExtendedConfig, hjk.ne, ↓reduceIte]
      rw [hfun]
      fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
      all_goals {
        first
        | (refine hlim_half.congr fun n ↦ ?_
           obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
           rw [Complex.real_smul, Complex.ofReal_inv]
           dsimp [robertsRealZ]
           rw [h2a, h2b]
           push_cast; congr 2; ring)
        | (have hpos_half : Tendsto (fun n : ℕ ↦ -((((n : ℝ) + 2 : ℂ) +
               (((n : ℝ) + 2 : ℂ))⁻¹)⁻¹ * (-(2 * (((n : ℝ) + 2 : ℂ))⁻¹))⁻¹))
               atTop (nhds (1 / 2 : ℂ)) := by simpa using hlim_half.neg
           refine hpos_half.congr fun n ↦ ?_
           obtain ⟨_, h2a, h2b, _, _⟩ := robertsParam_identities n
           rw [Complex.real_smul, Complex.ofReal_inv, inv_neg, mul_neg, neg_neg]
           dsimp [robertsRealZ]
           rw [h2a, h2b]
           push_cast; congr 2; ring)
        | (refine tendsto_roberts_small_pair fun n ↦ ?_
           set t : ℝ := (n : ℝ) + 2
           have ht2 : 2 ≤ t := by dsimp [t]; linarith
           have hinv_le : t⁻¹ ≤ 1 / 2 := by
             rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
           obtain ⟨_, h2a, h2b, hb_ge, hba⟩ := robertsParam_identities n
           dsimp [robertsRealZ]
           rw [abs_of_nonpos (by linarith)]
           linarith)
      }

/-- **Formal counterexample to the literal reciprocal typo in Proposition 4.1**
(`finiteness_of_5-VCC-Diagram_by_hand_arxiv.tex:467`): on `robertsSingularSequence` (`N = 5`,
nonzero real vorticities $\Gamma = (2, 2, -1, 2, 2)$, $\Lambda = 1$), vertices `0` and `1` satisfy
every hypothesis of Proposition 4.1 ($\Gamma_0 + \Gamma_1 = 4$), and
$\overline{\Lambda} z_{01} w_{01} = 4 = \Gamma_0 + \Gamma_1$ identically rather than
$\frac{1}{\Gamma_0 + \Gamma_1} = \frac{1}{4}$. -/
theorem not_prp_sumT12_reciprocal_literal :
    ¬ (∀ {N : ℕ} (Γ : Fin N → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ) (u v : Fin N),
        (∀ i, Γ i ≠ 0) → u ≠ v →
        S.diagram.zCircle u = true → S.diagram.zCircle v = true →
        S.IsZClose u v →
        (∀ j : Fin N, j ≠ u → j ≠ v → ¬ S.IsZClose u j) →
        AsympSim (fun n ↦ conj Λ * (S.seq n).zDiff u v * (S.seq n).wDiff u v)
          (fun _ ↦ (1 / ((Γ u + Γ v : ℝ) : ℂ)))) := by
  intro hall
  have h := hall robertsVorticities 1 robertsSingularSequence 0 1 robertsVorticities_ne_zero
    (by decide) (by simp [SingularSequence.zLim_apply, robertsSingularSequence, robertsLimZ])
    (by simp [SingularSequence.zLim_apply, robertsSingularSequence, robertsLimZ])
    (by rw [robertsSingularSequence.isZClose_iff_zLim_eq]; rfl)
    (by
      intro j hj0 hj1
      rw [robertsSingularSequence.isZClose_iff_zLim_eq]
      fin_cases j <;> simp_all [SingularSequence.zLim_apply, robertsSingularSequence,
        robertsLimZ] <;> norm_num)
  have hconst : (fun n ↦ (conj (1 : ℂ) * (robertsSingularSequence.seq n).zDiff 0 1 *
        (robertsSingularSequence.seq n).wDiff 0 1) /
        (1 / ((robertsVorticities 0 + robertsVorticities 1 : ℝ) : ℂ))) =
      fun _ ↦ (16 : ℂ) := by
    ext n
    have hsq : (robertsParamA n : ℂ) ^ 2 - (robertsParamB n : ℂ) ^ 2 = 1 := by
      exact_mod_cast (robertsParam_identities n).1
    simp only [robertsSingularSequence, robertsExtendedConfig, ExtendedConfig.zDiff_apply,
      ExtendedConfig.wDiff_apply, robertsRealZ, robertsRealW, Matrix.cons_val_zero,
      Matrix.cons_val_one, robertsVorticities, map_one, one_mul]
    push_cast
    linear_combination 16 * hsq
  rw [AsympSim_def, hconst] at h
  have h16_tend : Tendsto (fun _ : ℕ ↦ (16 : ℂ)) atTop (nhds 16) := tendsto_const_nhds
  have h16 : (16 : ℂ) = 1 := tendsto_nhds_unique h16_tend h
  norm_num at h16

/-- Explicit values of `robertsSingularSequence.diagram` on upper pairs and vertices. -/
theorem robertsSingularSequence_diagram_spec :
    (∀ j k : Fin 5, j < k →
      robertsSingularSequence.diagram.zStroke j k = decide ((j = 0 ∧ k = 4) ∨ (j = 1 ∧ k = 3))) ∧
    (∀ j k : Fin 5, j < k →
      robertsSingularSequence.diagram.wStroke j k = decide ((j = 0 ∧ k = 1) ∨ (j = 3 ∧ k = 4))) ∧
    (∀ i : Fin 5, robertsSingularSequence.diagram.zCircle i = decide (i ≠ 2)) ∧
    (∀ i : Fin 5, robertsSingularSequence.diagram.wCircle i = decide (i ≠ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k hjk
    rw [SingularSequence.diagram_zStroke, robertsSingularSequence.ZLim_of_lt hjk]
    fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
    all_goals { dsimp [robertsSingularSequence, robertsLimZ]; norm_num }
  · intro j k hjk
    have hZ : robertsSingularSequence.WLim j k =
        robertsSingularSequence.limW (Sum.inr ⟨(j, k), hjk⟩) :=
      robertsSingularSequence.swapZW.ZLim_of_lt hjk
    rw [SingularSequence.diagram_wStroke, hZ]
    fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
    all_goals { dsimp [robertsSingularSequence, robertsLimW]; norm_num }
  · intro i
    rw [SingularSequence.diagram_zCircle, SingularSequence.zLim_apply]
    fin_cases i <;> { dsimp [robertsSingularSequence, robertsLimZ]; norm_num }
  · intro i
    rw [SingularSequence.diagram_wCircle, SingularSequence.wLim_apply]
    fin_cases i <;> { dsimp [robertsSingularSequence, robertsLimW]; norm_num }

end Papers.arxiv_2411_09715
