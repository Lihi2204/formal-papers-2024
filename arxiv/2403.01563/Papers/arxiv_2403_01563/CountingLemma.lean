module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.ExtensionPropertyProb
public import Papers.arxiv_2403_01563.TupleCounting
public import Papers.arxiv_2403_01563.TupleMultiplicity
public import Papers.arxiv_2403_01563.MartingaleProcess

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quasiclique Counting Lemma for `arXiv:2403.01563v1`

This module formalizes Section 6.3 and Lemma 3.7 (Counting Lemma) of *The $k$-representation
number of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms:

- Claim 6.7 (`claim6_7_quasiclique_sandwich`, `\label{ref: claim6.3}`): two-sided sandwich between
  $(t - l)! |\mathcal{Q}_G^{\alpha, t}(U)|$ and the $\gamma$-admissible tuple counts
  $|\overrightarrow{\mathcal{B}}_{\alpha/10}(U)|$ and $|\overrightarrow{\mathcal{B}}_\alpha(U)|$
  under Property $\mathscr{P}(\alpha, t)$.
- Sublemma 6.3 (`sublemma6_3_counting_deterministic`, `\label{thm: counting2}`): deterministic
  counting formula for $|\mathcal{Q}_G^{\alpha, t}(U)|$ when $|U| \in \{0, 2\}$ in any graph
  satisfying $\mathscr{P}(\alpha, t)$.
- `isAlphaTGood_of_satisfiesExtensionP`: deterministic implication from $\mathscr{P}(\alpha, t)$
  to $(\alpha, t)$-goodness (`IsAlphaTGood`).
- Lemma 3.7 (`lemma3_7_counting_lemma`, `\label{thm: counting}`): $G(n, 1/2)$ is
  $(\alpha, t)$-good with probability at least $1 - 2\exp(-n^{1/5})$.

## Main declarations

- `Papers.«arxiv-2403.01563».claim6_7_quasiclique_sandwich`
- `Papers.«arxiv-2403.01563».sublemma6_3_counting_deterministic`
- `Papers.«arxiv-2403.01563».isAlphaTGood_of_satisfiesExtensionP`
- `Papers.«arxiv-2403.01563».lemma3_7_counting_lemma`

## Source correspondence

- `Section3.tex` (lines 75–83): `\label{thm: counting}` (Lemma 3.7).
- `Section6.tex` (lines 51–57, 97–102, 137–176):
  `\label{thm: counting2}` (Sublemma 6.3) and `\label{ref: claim6.3}` (Claim 6.7).
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph

/-! ### 1. Tuple Inclusions, Base-Tuple Construction, and Error Bounds -/

private lemma orderedQuasicliques_mono_gamma {V : Type*} [Fintype V] (G : SimpleGraph V)
    {α γ₁ γ₂ : ℝ} {t l : ℕ} (u : Fin l → V) (hγ : γ₁ ≤ γ₂) :
    orderedQuasicliques G α γ₁ t u ⊆ orderedQuasicliques G α γ₂ t u := by
  intro x hx
  rw [mem_orderedQuasicliques_iff] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [mem_admissibleTuples_iff] at hx ⊢
  rcases hx.1 with ⟨j, hj, hxj⟩
  refine ⟨j, ?_, hxj⟩
  rw [mem_backwardDegreeSeqs_iff] at hj ⊢
  refine ⟨hj.1, hj.2.1, fun i hli hlog ↦ ?_, hj.2.2.2⟩
  exact (hj.2.2.1 i hli hlog).mono (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))

private lemma orderedQuasicliques_subset_admissibleTuples {V : Type*} [Fintype V]
    (G : SimpleGraph V) (α γ : ℝ) {t l : ℕ} (u : Fin l → V) :
    orderedQuasicliques G α γ t u ⊆ admissibleTuples G α γ t u := by
  intro x hx
  exact (mem_orderedQuasicliques_iff.mp hx).1

private lemma exists_injective_tupleFinset_eq {V : Type*} {U : Finset V}
    (hU : U.card = 0 ∨ U.card = 2) :
    ∃ u : Fin U.card → V, Function.Injective u ∧ tupleFinset u = U := by
  classical
  rcases hU with h0 | h2
  · have hUe : U = ∅ := Finset.card_eq_zero.mp h0
    have hfalse : ∀ i : Fin U.card, False := fun i ↦ by have hi := i.2; omega
    refine ⟨fun i ↦ (hfalse i).elim, fun i ↦ (hfalse i).elim, ?_⟩
    ext v
    simp only [mem_tupleFinset_iff]
    conv_rhs => rw [hUe]
    simp only [Finset.notMem_empty, iff_false, not_exists]
    intro i
    exact (hfalse i).elim
  · obtain ⟨a, b, hab, hUeq⟩ := Finset.card_eq_two.mp h2
    let u : Fin U.card → V := fun i ↦ if i.1 = 0 then a else b
    refine ⟨u, fun i j hij ↦ ?_, ?_⟩
    · have hi : i.1 < 2 := h2 ▸ i.2
      have hj : j.1 < 2 := h2 ▸ j.2
      dsimp [u] at hij
      split_ifs at hij with hi0 hj0
      · exact Fin.ext (by omega)
      · exact (hab hij).elim
      · exact (hab hij.symm).elim
      · exact Fin.ext (by omega)
    · ext v
      simp only [mem_tupleFinset_iff]
      conv_rhs => rw [hUeq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp [u]
        split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by omega⟩, by simp [u]⟩
        · exact ⟨⟨1, by omega⟩, by simp [u]⟩

private lemma counting_rpow_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄, n₀ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      3 ≤ n ∧ 0 < α ∧ 2 ≤ t ∧
        (n : ℝ) ^ (-constA * α ^ 2) ≤ 1 / 4 ∧
        (n : ℝ) ^ (-(constA / 2)) ≤ 1 / 2 := by
  obtain ⟨n₀, hn₀⟩ := quasiclique_param_bounds hε (by norm_num : (0 : ℝ) ≤ 2)
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log 4 ≤ constA * (Real.log n) ^ (2 * ε) := by
    have h := ((tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).comp htend_log).eventually_ge_atTop
      (Real.log 4 / constA)
    filter_upwards [h] with n hn
    dsimp only [Function.comp_apply] at hn
    have hmul := mul_le_mul_of_nonneg_left hn constA_pos.le
    have hid : constA * (Real.log 4 / constA) = Real.log 4 := by field_simp [constA_pos.ne']
    linarith
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ (constA / 2) * Real.log n := by
    have h := htend_log.eventually_ge_atTop (Real.log 2 / (constA / 2))
    filter_upwards [h] with n hn
    have hc2 : 0 < constA / 2 := div_pos constA_pos (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hn hc2.le
    have hid : (constA / 2) * (Real.log 2 / (constA / 2)) = Real.log 2 :=
      mul_div_cancel₀ (Real.log 2) hc2.ne'
    linarith
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨max n₀ n₁, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  obtain ⟨hn3, _, hα_pos, _, _, hα2_log, _, ht2, _, _⟩ :=
    hn₀ ((le_max_left n₀ n₁).trans hn) hα₁ hα₂ ht
  obtain ⟨hlog4, hlog2⟩ := hn₁ n ((le_max_right n₀ n₁).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_nat : 2 ≤ t := by exact_mod_cast ht2
  have hrpow1 : (n : ℝ) ^ (-constA * α ^ 2) ≤ 1 / 4 := by
    have hexp : Real.log 4 ≤ constA * α ^ 2 * Real.log n := by
      calc Real.log 4 ≤ constA * (Real.log n) ^ (2 * ε) := hlog4
        _ ≤ constA * (α ^ 2 * Real.log n) := mul_le_mul_of_nonneg_left hα2_log constA_pos.le
        _ = constA * α ^ 2 * Real.log n := by ring
    have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ (constA * α ^ 2) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (constA * α ^ 2 * Real.log n) := Real.exp_le_exp.mpr hexp
    rw [show -constA * α ^ 2 = -(constA * α ^ 2) by ring, Real.rpow_neg hn_pos.le,
      show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)).mpr h4_le
  have hrpow2 : (n : ℝ) ^ (-(constA / 2)) ≤ 1 / 2 := by
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (constA / 2) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((constA / 2) * Real.log n) := Real.exp_le_exp.mpr hlog2
    rw [Real.rpow_neg hn_pos.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)).mpr h2_le
  exact ⟨hn3, hα_pos, ht_nat, hrpow1, hrpow2⟩

/-! ### 2. Claim 6.7, Sublemma 6.3, and Lemma 3.7 -/

/-- Claim 6.7 (`\label{ref: claim6.3}`, `Section6.tex:97-102, 137-165`): under
$\mathscr{P}(\alpha, t)$, $(t - l)! |\mathcal{Q}_G^{\alpha, t}(U)|$ is sandwiched between
$(1 - n^{-2A\alpha^2})|\overrightarrow{\mathcal{B}}_{\alpha/10}(U)|$ and
$(1 + n^{-2A\alpha^2})|\overrightarrow{\mathcal{B}}_\alpha(U)|$. -/
theorem claim6_7_quasiclique_sandwich (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ} {t l : ℕ}
      (u : Fin l → V),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      (1 - (Fintype.card V : ℝ) ^ (-2 * constA * α ^ 2)) *
          ((admissibleTuples G α (α / 10) t u).card : ℝ) ≤
        ((t - l).factorial : ℝ) *
          ((quasicliquesContaining G α t (tupleFinset u)).card : ℝ) ∧
      ((t - l).factorial : ℝ) *
          ((quasicliquesContaining G α t (tupleFinset u)).card : ℝ) ≤
        (1 + (Fintype.card V : ℝ) ^ (-2 * constA * α ^ 2)) *
          ((admissibleTuples G α α t u).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := counting_rpow_bounds hε
  obtain ⟨N₁, hN₁⟩ := proposition6_8_ordered_quasicliques_vs_admissible hε
  obtain ⟨N₂, hN₂⟩ := proposition6_9_ordered_quasicliques_count hε
  refine ⟨max N₀ (max N₁ N₂), fun {V} _ G {α t l} u hn hα₁ hα₂ ht hP hl hu ↦ ?_⟩
  set n := Fintype.card V
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hn3, hα_pos, _, hq4, hcA2⟩ := hN₀ hn₀ hα₁ hα₂ ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hprop68 := inPM_iff.mp (hN₁ hn₁ hα₁ hα₂ ht hP hl hu)
  have hprop69 := inPM_iff.mp (hN₂ G u hn₂ hα₁ hα₂ ht hl hu)
  have hQ_mono : ((orderedQuasicliques G α (α / 10) t u).card : ℝ) ≤
      ((orderedQuasicliques G α α t u).card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      (orderedQuasicliques_mono_gamma G u (by linarith : α / 10 ≤ α))
  have hQ_le_B : ((orderedQuasicliques G α α t u).card : ℝ) ≤
      ((admissibleTuples G α α t u).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (orderedQuasicliques_subset_admissibleTuples G α α u)
  set q : ℝ := (n : ℝ) ^ (-constA * α ^ 2)
  set p₁ : ℝ := (n : ℝ) ^ (-constA)
  set p₂ : ℝ := (n : ℝ) ^ (-2 * constA * α ^ 2)
  set p₃ : ℝ := (n : ℝ) ^ (-3 * constA * α ^ 2)
  have hp₂_eq : p₂ = q ^ 2 := by
    dsimp [p₂, q]
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have hp₃_eq : p₃ = q ^ 3 := by
    dsimp [p₃, q]
    rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have hp₂_nn : 0 ≤ p₂ := by rw [hp₂_eq]; positivity
  have hp₃_nn : 0 ≤ p₃ := by rw [hp₃_eq]; positivity
  have hp₁_le : p₁ ≤ (1 / 2 : ℝ) * p₂ := by
    have hα_sq : α ^ 2 ≤ 1 / 4 := by nlinarith
    have hexp : -constA ≤ -(constA / 2) + -2 * constA * α ^ 2 := by
      nlinarith [constA_pos]
    have hrpow : p₁ ≤ (n : ℝ) ^ (-(constA / 2) + -2 * constA * α ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp
    rw [Real.rpow_add hn_pos] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_right hcA2 hp₂_nn)
  have hp₃_le : p₃ ≤ (1 / 2 : ℝ) * p₂ := by
    rw [hp₃_eq, hp₂_eq]
    have hq_cube : q ^ 3 = q * q ^ 2 := by ring
    rw [hq_cube]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
  set B_lo : ℝ := ((admissibleTuples G α (α / 10) t u).card : ℝ)
  set B_hi : ℝ := ((admissibleTuples G α α t u).card : ℝ)
  set M : ℝ := ((t - l).factorial : ℝ) *
    ((quasicliquesContaining G α t (tupleFinset u)).card : ℝ)
  have hB_lo_nn : 0 ≤ B_lo := Nat.cast_nonneg _
  have hM_nn : 0 ≤ M := by positivity
  constructor
  · have hmul_ineq : (1 - p₂) * (1 + p₃) ≤ 1 - p₁ := by
      have hp₂₃ : 0 ≤ p₂ * p₃ := mul_nonneg hp₂_nn hp₃_nn
      linarith
    have hstep1 : (1 + p₃) * ((1 - p₂) * B_lo) ≤ (1 - p₁) * B_lo := by
      rw [← mul_assoc, mul_comm (1 + p₃) (1 - p₂)]
      exact mul_le_mul_of_nonneg_right hmul_ineq hB_lo_nn
    have hstep2 : (1 - p₁) * B_lo ≤ (1 + p₃) * M := by
      linarith [hprop68.1, hQ_mono, hprop69.2]
    have h1p3_pos : 0 < 1 + p₃ := by linarith
    exact le_of_mul_le_mul_left (hstep1.trans hstep2) h1p3_pos
  · have hp₃_mul : p₃ * (1 + p₂) ≤ p₂ := by
      have hq0 : 0 ≤ q := Real.rpow_nonneg hn_pos.le _
      have hp₂_le1 : p₂ ≤ 1 := by
        rw [hp₂_eq]; nlinarith
      have h1 : p₃ * (1 + p₂) ≤ ((1 / 2 : ℝ) * p₂) * 2 :=
        mul_le_mul hp₃_le (by linarith) (by linarith) (by positivity)
      linarith
    have h1_le : 1 ≤ (1 + p₂) * (1 - p₃) := by linarith
    have hM1 : M ≤ (1 + p₂) * ((1 - p₃) * M) := by
      calc M = 1 * M := (one_mul M).symm
        _ ≤ ((1 + p₂) * (1 - p₃)) * M := mul_le_mul_of_nonneg_right h1_le hM_nn
        _ = (1 + p₂) * ((1 - p₃) * M) := by ring
    have hM2 : (1 - p₃) * M ≤ B_hi := by linarith [hprop69.1, hQ_le_B]
    exact hM1.trans (mul_le_mul_of_nonneg_left hM2 (by linarith))

/-- Sublemma 6.3 (`\label{thm: counting2}`, `Section6.tex:51-57, 166-176`): for any graph `G`
satisfying $\mathscr{P}(\alpha, t)$ and any $U \subseteq V(G)$ with $|U| \in \{0, 2\}$,
$|\mathcal{Q}_G^{\alpha, t}(U)| = (1 \pm n^{-A \alpha^2}) N_0(n, t, T, |U|, e(U))$. -/
theorem sublemma6_3_counting_deterministic (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ} {t : ℕ}
      (U : Finset V),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      (U.card = 0 ∨ U.card = 2) →
      InPM ((quasicliquesContaining G α t U).card : ℝ)
        (expectedQuasicliquesContaining (Fintype.card V) t (quasicliqueEdges α t)
          U.card (inducedEdges G U))
        ((Fintype.card V : ℝ) ^ (-constA * α ^ 2) *
          expectedQuasicliquesContaining (Fintype.card V) t (quasicliqueEdges α t)
            U.card (inducedEdges G U)) := by
  obtain ⟨N₀, hN₀⟩ := counting_rpow_bounds hε
  obtain ⟨N₁, hN₁⟩ := claim6_7_quasiclique_sandwich ε hε
  obtain ⟨N₂, hN₂⟩ := proposition6_6_admissible_tuples_count hε
  refine ⟨max N₀ (max N₁ N₂), fun {V} _ G {α t} U hn hα₁ hα₂ ht hP hU ↦ ?_⟩
  set n := Fintype.card V
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hn3, hα_pos, _, hq4, _⟩ := hN₀ hn₀ hα₁ hα₂ ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨u, hu_inj, hu_eq⟩ := exists_injective_tupleFinset_eq hU
  have hsand := hN₁ G u hn₁ hα₁ hα₂ ht hP hU hu_inj
  have hprop66_lo := inPM_iff.mp
    (hN₂ G u hn₂ hα₁ hα₂ ht le_rfl (by linarith : α / 10 ≤ α) hP hU hu_inj)
  have hprop66_hi := inPM_iff.mp
    (hN₂ G u hn₂ hα₁ hα₂ ht (by linarith : α / 10 ≤ α) le_rfl hP hU hu_inj)
  rw [hu_eq] at hsand hprop66_lo hprop66_hi
  set E : ℝ := expectedQuasicliquesContaining n t (quasicliqueEdges α t)
    U.card (inducedEdges G U)
  set F : ℝ := ((t - U.card).factorial : ℝ)
  set q : ℝ := (n : ℝ) ^ (-constA * α ^ 2)
  set p₂ : ℝ := (n : ℝ) ^ (-2 * constA * α ^ 2)
  set p₃ : ℝ := (n : ℝ) ^ (-3 * constA * α ^ 2)
  have hE_nn : 0 ≤ E := by
    dsimp [E]
    rw [expectedQuasicliquesContaining_def]
    split_ifs <;> positivity
  have hF_pos : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos (t - U.card)
  have hq0 : 0 ≤ q := Real.rpow_nonneg hn_pos.le _
  have hp₂_eq : p₂ = q ^ 2 := by
    dsimp [p₂, q]
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have hp₃_eq : p₃ = q ^ 3 := by
    dsimp [p₃, q]
    rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have h1p2_nn : 0 ≤ 1 - p₂ := by rw [hp₂_eq]; nlinarith
  have h1p2_pos : 0 ≤ 1 + p₂ := by rw [hp₂_eq]; positivity
  have hmul_lo : F * ((1 - q) * E) ≤ F * ((quasicliquesContaining G α t U).card : ℝ) := by
    have hq_ineq : 1 - q ≤ (1 - p₂) * (1 - p₃) := by
      rw [hp₂_eq, hp₃_eq]
      have hq2 : q ^ 2 ≤ (1 / 4 : ℝ) * q := by nlinarith
      have hq3 : q ^ 3 ≤ (1 / 16 : ℝ) * q := by nlinarith
      have hp23 : 0 ≤ q ^ 2 * q ^ 3 := by positivity
      linarith
    have h1 : (1 - q) * (F * E) ≤ (1 - p₂) * (1 - p₃) * (F * E) :=
      mul_le_mul_of_nonneg_right hq_ineq (mul_nonneg hF_pos.le hE_nn)
    have h2 : (1 - p₂) * ((1 - p₃) * (F * E)) ≤
        (1 - p₂) * ((admissibleTuples G α (α / 10) t u).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith [hprop66_lo.1]) h1p2_nn
    linarith [h1, h2, hsand.1]
  have hmul_hi : F * ((quasicliquesContaining G α t U).card : ℝ) ≤ F * ((1 + q) * E) := by
    have hq_ineq : (1 + p₂) * (1 + p₃) ≤ 1 + q := by
      rw [hp₂_eq, hp₃_eq]
      have hq2 : q ^ 2 ≤ (1 / 4 : ℝ) * q := by nlinarith
      have hq3 : q ^ 3 ≤ (1 / 16 : ℝ) * q := by nlinarith
      have hq5 : q ^ 2 * q ^ 3 ≤ (1 / 16 : ℝ) * q := by
        have hq2_le : q ^ 2 ≤ 1 := by nlinarith
        nlinarith [pow_nonneg hq0 3]
      linarith
    have h1 : (1 + p₂) * ((admissibleTuples G α α t u).card : ℝ) ≤
        (1 + p₂) * ((1 + p₃) * (F * E)) :=
      mul_le_mul_of_nonneg_left (by linarith [hprop66_hi.2]) h1p2_pos
    have h2 : (1 + p₂) * (1 + p₃) * (F * E) ≤ (1 + q) * (F * E) :=
      mul_le_mul_of_nonneg_right hq_ineq (mul_nonneg hF_pos.le hE_nn)
    linarith [hsand.2, h1, h2]
  rw [inPM_iff]
  refine ⟨?_, ?_⟩
  · have hle := le_of_mul_le_mul_left hmul_lo hF_pos
    linarith
  · have hle := le_of_mul_le_mul_left hmul_hi hF_pos
    linarith

/-- Deterministic bridge: for sufficiently large `n` and valid `(α, t)`, Property
$\mathscr{P}(\alpha, t)$ implies $(\alpha, t)$-goodness (`IsAlphaTGood`). -/
theorem isAlphaTGood_of_satisfiesExtensionP (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ} {t : ℕ},
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      SatisfiesExtensionP G α t →
      IsAlphaTGood G α t := by
  obtain ⟨n₁, hn₁⟩ := sublemma6_3_counting_deterministic ε hε
  refine ⟨n₁, fun {V} _ G {α t} hn hα₁ hα₂ ht hP ↦ ?_⟩
  rw [isAlphaTGood_iff]
  refine ⟨fun U hU2 hUe ↦ ?_, fun U hU2 hUe ↦ ?_, ?_⟩
  · have h := hn₁ G U hn hα₁ hα₂ ht hP (Or.inr hU2)
    rwa [hU2, hUe] at h
  · have h := hn₁ G U hn hα₁ hα₂ ht hP (Or.inr hU2)
    rwa [hU2, hUe] at h
  · have h := hn₁ G ∅ hn hα₁ hα₂ ht hP (Or.inl Finset.card_empty)
    simpa only [quasicliquesContaining_empty, Finset.card_empty, inducedEdges_empty] using h

/-- Lemma 3.7 (`\label{thm: counting}`, `Section3.tex:75-83`): for every `ε > 0`, there exists
`n₁` such that under `n ≥ n₁`, `(1 / Real.log n) ^ (1 / 2 - ε) ≤ α ≤ 1 / 2`, and
`t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊`, `G(n, 1/2)` is $(\alpha, t)$-good with
probability at least `1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ))`. -/
theorem lemma3_7_counting_lemma (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄,
      n₁ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
        (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | IsAlphaTGood G α t} := by
  obtain ⟨N₁, hN₁⟩ := sublemma6_2_extensionProperty_prob ε hε
  obtain ⟨N₂, hN₂⟩ := isAlphaTGood_of_satisfiesExtensionP ε hε
  refine ⟨max N₁ N₂, fun {n t} {α} hn hα₁ hα₂ ht ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hsub : {G : SimpleGraph (Fin n) | SatisfiesExtensionP G α t} ⊆
      {G : SimpleGraph (Fin n) | IsAlphaTGood G α t} := fun G hG ↦ by
    refine hN₂ G (by simpa only [Fintype.card_fin] using hn2) ?_ hα₂ ?_ hG <;>
      simpa only [Fintype.card_fin]
  exact (hN₁ hn1 hα₁ hα₂ ht).trans (measureReal_mono hsub (measure_ne_top _ _))

end Papers.arxiv_2403_01563
