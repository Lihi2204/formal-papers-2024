module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.FisherBound
public import Papers.arxiv_2406_04023.HyperoctahedralOrbits

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperoctahedral Orbit Examples (`\ref{KL}`) and Strength Table (`\ref{GGB}`)

Formalizes the norm spectrum identity for hyperoctahedral unions,
Proposition `\ref{KL}` (`main.tex` lines 858–896), and Corollary `\ref{GGB}` (`main.tex` lines
169–241 and 900–996) of Béla Bajnok, *Orbits of the hyperoctahedral group as Euclidean
designs* (`arXiv:2406.04023v1`).

## Main declarations

* `Papers.«arxiv-2406.04023».normSpectrum_hyperoctUnion`
* `Papers.«arxiv-2406.04023».prop_KL`
* `Papers.«arxiv-2406.04023».HasHyperoctDesignStrength`,
  `Papers.«arxiv-2406.04023».IsMaxHyperoctDesignStrength`,
  `Papers.«arxiv-2406.04023».cor_GGB`
-/

@[expose] public section

namespace Papers.arxiv_2406_04023

open Finset
open scoped BigOperators

/-! ### 1. Norm Spectrum of Hyperoctahedral Unions -/

private lemma baseVec_mem_genHyperoctahedron {n k : ℕ} (hkn : k ≤ n) :
    baseVec n k ∈ genHyperoctahedron n k := by
  classical
  rw [mem_genHyperoctahedron_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [baseVec_apply]; split_ifs <;> simp
  · have hsupp : (Finset.univ.filter fun i : Fin n ↦ baseVec n k i ≠ 0) =
        (Finset.univ : Finset (Fin k)).map
          ⟨fun a : Fin k ↦ ⟨a.1, lt_of_lt_of_le a.2 hkn⟩,
            fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, baseVec_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    rw [hsupp, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem normSpectrum_eq_image {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) :
    normSpectrum X = X.image (fun x ↦ ‖x‖) := rfl

private theorem hyperoctUnion_eq_biUnion (n : ℕ) (J : Finset ℕ) (r : ℕ → ℝ) :
    hyperoctUnion n J r =
      J.biUnion fun k ↦ (genHyperoctahedron n k).image (fun x ↦ (r k / Real.sqrt k) • x) := rfl

/-- For $J \subseteq \{1, \dots, n\}$ and positive radii $r_k > 0$, the norm spectrum of
$\mathcal{X}(J) = \bigcup_{k \in J} \frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$ is $r(J)$. -/
theorem normSpectrum_hyperoctUnion {n : ℕ} {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k) :
    normSpectrum (hyperoctUnion n J r) = J.image r := by
  ext ρ
  rw [normSpectrum_eq_image, hyperoctUnion_eq_biUnion]
  simp only [Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, ⟨k, hk, y, hy, rfl⟩, rfl⟩
    exact ⟨k, hk, (norm_scaled_of_mem_genHyperoctahedron (hJ k hk).1 (hr k hk) hy).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hy := baseVec_mem_genHyperoctahedron (hJ k hk).2
    exact ⟨(r k / Real.sqrt k) • baseVec n k, ⟨k, hk, baseVec n k, hy, rfl⟩,
      norm_scaled_of_mem_genHyperoctahedron (hJ k hk).1 (hr k hk) hy⟩

/-! ### 2. Proposition `\ref{KL}` -/

private lemma polyG_one_n {n : ℕ} :
    polyG n 1 n = -2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  rw [polyG_def]
  simp only [Nat.cast_one]
  ring

private lemma polyG_one_k {n k : ℕ} :
    polyG n 1 k = ((n : ℤ) - 1) * ((n : ℤ) + 4 - 3 * (k : ℤ)) := by
  rw [polyG_def]
  simp only [Nat.cast_one]
  ring

private lemma polyG_k_n {n k : ℕ} :
    polyG n k n = -2 * ((n : ℤ) - 1) * ((n : ℤ) + 4 - 6 * (k : ℤ)) := by
  rw [polyG_def]
  ring

private lemma exists_alpha_case_zero {C₁ C₂ C₃ : ℝ}
    (hC1_neg : C₁ < 0) (hC2_pos : 0 < C₂) (hcyc : C₁ + C₂ + C₃ = 0) :
    ∃ α : ℝ, 0 < α ∧ 1 < α ∧ 0 < -C₁ - C₂ / α ^ 2 ∧
      C₃ / (-C₁ - C₂ / α ^ 2) ≠ 1 ∧ C₃ / (-C₁ - C₂ / α ^ 2) ≠ α ^ 2 := by
  obtain ⟨β, hβ_gt1, hdenβ⟩ : ∃ β : ℝ, 1 < β ∧ 0 < -C₁ - C₂ / β ^ 2 := by
    let β₀ : ℝ := max 2 (Real.sqrt (C₂ / (-C₁)) + 2)
    have hβ₀_gt1 : 1 < β₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hβ₀_pos : 0 < β₀ := by linarith
    have hsq_ge : C₂ / (-C₁) < β₀ ^ 2 := by
      have h1 : Real.sqrt (C₂ / (-C₁)) < β₀ := by
        have hrt : Real.sqrt (C₂ / (-C₁)) + 2 ≤ β₀ := le_max_right _ _
        linarith
      have h2 : Real.sqrt (C₂ / (-C₁)) ^ 2 < β₀ ^ 2 := by
        nlinarith [Real.sqrt_nonneg (C₂ / (-C₁))]
      rwa [Real.sq_sqrt (div_nonneg hC2_pos.le (by linarith))] at h2
    have hlt1 : C₂ < β₀ ^ 2 * (-C₁) := (div_lt_iff₀ (by linarith : 0 < -C₁)).mp hsq_ge
    have hlt2 : C₂ / β₀ ^ 2 < -C₁ :=
      (div_lt_iff₀ (sq_pos_of_pos hβ₀_pos)).mpr (by linarith : C₂ < (-C₁) * β₀ ^ 2)
    exact ⟨β₀, hβ₀_gt1, sub_pos.mpr hlt2⟩
  have hβ_pos : 0 < β := by linarith
  have hβ_sq : 1 < β ^ 2 := by nlinarith
  refine ⟨β, hβ_pos, hβ_gt1, hdenβ, ?_, ?_⟩
  · intro heq1
    rw [div_eq_one_iff_eq hdenβ.ne'] at heq1
    have hlt : C₂ / β ^ 2 < C₂ := div_lt_self hC2_pos hβ_sq
    linarith
  · intro heq2
    rw [div_eq_iff hdenβ.ne'] at heq2
    have h1' : β ^ 2 * (-C₁ - C₂ / β ^ 2) = -C₁ * β ^ 2 - C₂ := by
      field_simp [hβ_pos.ne']
    have hprod : -C₁ < -C₁ * β ^ 2 := by
      have h : 0 < (-C₁) * (β ^ 2 - 1) := mul_pos (by linarith) (by linarith)
      linarith
    linarith

/-- **Proposition `\ref{KL}` (Section 4)**: Explicit existence of Euclidean $5$-designs
($p \in \{1, 2\}$) and Euclidean $7$-designs ($p \in \{1, 2, 3\}$) on unions of generalized
regular hyperoctahedra $\mathcal{X}(J)$ for $n \ge 3$. -/
theorem prop_KL {n : ℕ} (hn : 3 ≤ n) :
    (n % 3 = 1 →
      ∃ r w : ℕ → ℝ, 0 < r ((n + 2) / 3) ∧ 0 < w ((n + 2) / 3) ∧
        (normSpectrum (hyperoctUnion n {(n + 2) / 3} r)).card = 1 ∧
        IsEuclideanDesign (hyperoctUnion n {(n + 2) / 3} r)
          (orbitWeight n {(n + 2) / 3} r w) 5) ∧
    (∀ p ∈ ({1, 2} : Finset ℕ),
      ∃ r w : ℕ → ℝ, 0 < r 1 ∧ 0 < r n ∧ 0 < w 1 ∧ 0 < w n ∧
        (normSpectrum (hyperoctUnion n {1, n} r)).card = p ∧
        IsEuclideanDesign (hyperoctUnion n {1, n} r) (orbitWeight n {1, n} r w) 5) ∧
    ((∀ {k₁ k₂ : ℕ}, 1 ≤ k₁ → k₁ < k₂ → k₂ ≤ n → polyG n k₁ k₂ = 0 →
      ∃ r w : ℕ → ℝ, 0 < r k₁ ∧ 0 < r k₂ ∧ 0 < w k₁ ∧ 0 < w k₂ ∧
        (normSpectrum (hyperoctUnion n {k₁, k₂} r)).card = 1 ∧
        IsEuclideanDesign (hyperoctUnion n {k₁, k₂} r)
          (orbitWeight n {k₁, k₂} r w) 7) ∧
      (n % 3 = 2 → polyG n 1 ((n + 4) / 3) = 0)) ∧
    (∀ k : ℕ, ((n : ℝ) + 4) / 6 < (k : ℝ) → (k : ℝ) < ((n : ℝ) + 4) / 3 →
      ∃ r w : ℕ → ℝ, 0 < r 1 ∧ 0 < r k ∧ 0 < r n ∧ 0 < w 1 ∧ 0 < w k ∧ 0 < w n ∧
        (normSpectrum (hyperoctUnion n {1, k, n} r)).card = 1 ∧
        IsEuclideanDesign (hyperoctUnion n {1, k, n} r)
          (orbitWeight n {1, k, n} r w) 7) ∧
    (n % 3 = 1 →
      ∃ r w : ℕ → ℝ, 0 < r 1 ∧ 0 < r ((n + 2) / 3) ∧ 0 < r n ∧
        0 < w 1 ∧ 0 < w ((n + 2) / 3) ∧ 0 < w n ∧
        (normSpectrum (hyperoctUnion n {1, (n + 2) / 3, n} r)).card = 2 ∧
        IsEuclideanDesign (hyperoctUnion n {1, (n + 2) / 3, n} r)
          (orbitWeight n {1, (n + 2) / 3, n} r w) 7) ∧
    (∀ k : ℕ, ((((n : ℝ) + 4) / 6 < (k : ℝ) ∧ (k : ℝ) < ((n : ℝ) + 2) / 3) ∨
        (n % 3 = 0 ∧ k = (n + 3) / 3)) →
      ∃ r w : ℕ → ℝ, 0 < r 1 ∧ 0 < r k ∧ 0 < r n ∧ 0 < w 1 ∧ 0 < w k ∧ 0 < w n ∧
        (normSpectrum (hyperoctUnion n {1, k, n} r)).card = 3 ∧
        IsEuclideanDesign (hyperoctUnion n {1, k, n} r)
          (orbitWeight n {1, k, n} r w) 7) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- 1 (a)
    intro hmod
    let k := (n + 2) / 3
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := by omega
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, zero_lt_one, zero_lt_one, ?_, ?_⟩
    · rw [normSpectrum_hyperoctUnion
        (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact ⟨hk1, hkn⟩)
        (fun _ _ ↦ zero_lt_one)]
      simp
    · exact (prop_L_card_one hn hk1 hkn zero_lt_one zero_lt_one).mpr ⟨hmod, rfl⟩
  · -- 1 (b)
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hJ : ∀ j ∈ ({1, n} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> omega
    rcases hp with rfl | rfl
    · let r : ℕ → ℝ := fun _ ↦ 1
      let w : ℕ → ℝ := fun k ↦ if k = 1 then (2 : ℝ) ^ n else (n : ℝ) ^ 2
      have hw1 : 0 < w 1 := by simp [w]
      have hwn : 0 < w n := by
        simp only [w, (show n ≠ 1 by omega), ↓reduceIte]; positivity
      refine ⟨r, w, zero_lt_one, zero_lt_one, hw1, hwn, ?_, ?_⟩
      · rw [normSpectrum_hyperoctUnion hJ (fun _ _ ↦ zero_lt_one)]
        have : ({1, n} : Finset ℕ).image r = {1} := by ext x; simp [r]
        rw [this, Finset.card_singleton]
      · refine (prop_L_pair_one_n (by omega) zero_lt_one zero_lt_one hw1 hwn).mpr ?_
        simp only [r, w, (show n ≠ 1 by omega), ↓reduceIte]
        field_simp [(by positivity : (n : ℝ) ≠ 0)]
    · let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 2
      let w : ℕ → ℝ := fun k ↦ if k = 1 then (2 : ℝ) ^ (n + 4) else (n : ℝ) ^ 2
      have hr1 : 0 < r 1 := by simp [r]
      have hrn : 0 < r n := by simp [r, (show n ≠ 1 by omega)]
      have hw1 : 0 < w 1 := by simp [w]
      have hwn : 0 < w n := by
        simp only [w, (show n ≠ 1 by omega), ↓reduceIte]; positivity
      refine ⟨r, w, hr1, hrn, hw1, hwn, ?_, ?_⟩
      · rw [normSpectrum_hyperoctUnion hJ (fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption)]
        have himg : ({1, n} : Finset ℕ).image r = {1, 2} := by
          ext x; simp [r, (show n ≠ 1 by omega)]
        rw [himg, Finset.card_pair (by norm_num)]
      · refine (prop_L_pair_one_n (by omega) hr1 hrn hw1 hwn).mpr ?_
        simp only [r, w, (show n ≠ 1 by omega), ↓reduceIte]
        rw [pow_add]
        field_simp [(by positivity : (n : ℝ) ≠ 0)]
  · -- 2 (a) first part
    intro k₁ k₂ hk1 h12 hk2 hG0
    have hJ : ∀ j ∈ ({k₁, k₂} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> omega
    let r : ℕ → ℝ := fun _ ↦ 1
    obtain ⟨w, hw1, hw2, hdes⟩ :=
      (prop_HHA_card_two (r := r) hn hk1 h12 hk2 zero_lt_one zero_lt_one).mpr ⟨rfl, hG0⟩
    refine ⟨r, w, zero_lt_one, zero_lt_one, hw1, hw2, ?_, hdes⟩
    rw [normSpectrum_hyperoctUnion hJ (fun _ _ ↦ zero_lt_one)]
    have : ({k₁, k₂} : Finset ℕ).image r = {1} := by ext x; simp [r]
    rw [this, Finset.card_singleton]
  · -- 2 (a) second part
    intro hmod
    rw [polyG_one_k]
    have hnat : n + 4 = 3 * ((n + 4) / 3) := by omega
    have hint : (n : ℤ) + 4 - 3 * (((n + 4) / 3 : ℕ) : ℤ) = 0 := by omega
    rw [hint, mul_zero]
  · -- 2 (b)
    intro k hlow hhigh
    have hk_gt1 : 1 < k := by
      have : (7 : ℝ) ≤ (n : ℝ) + 4 := by exact_mod_cast (by omega : 7 ≤ n + 4)
      have : (1 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk_ltn : k < n := by
      have : ((n : ℝ) + 4) / 3 < (n : ℝ) := by
        have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      have : (k : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    have hG1k : 0 < polyG n 1 k := by
      rw [polyG_one_k]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have h2 : (0 : ℤ) < (n : ℤ) + 4 - 3 * (k : ℤ) := by
        have : (0 : ℝ) < (n : ℝ) + 4 - 3 * (k : ℝ) := by linarith
        exact_mod_cast this
      exact mul_pos hn1 h2
    have hGkn : 0 < polyG n k n := by
      rw [polyG_k_n]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have h2 : (n : ℤ) + 4 - 6 * (k : ℤ) < 0 := by
        have : (n : ℝ) + 4 - 6 * (k : ℝ) < 0 := by linarith
        exact_mod_cast this
      nlinarith
    have hG1n : polyG n 1 n < 0 := by
      rw [polyG_one_n]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have hn2 : (0 : ℤ) < (n : ℤ) - 2 := by omega
      nlinarith
    let r : ℕ → ℝ := fun _ ↦ 1
    obtain ⟨w, hw1, hwk, hwn, hdes⟩ :=
      (prop_HHA_card_three_R1 (r := r) hn le_rfl hk_gt1 hk_ltn le_rfl
        zero_lt_one rfl rfl).mpr ⟨hG1k, hGkn, hG1n⟩
    have hJ : ∀ j ∈ ({1, k, n} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> omega
    refine ⟨r, w, zero_lt_one, zero_lt_one, zero_lt_one, hw1, hwk, hwn, ?_, hdes⟩
    rw [normSpectrum_hyperoctUnion hJ (fun _ _ ↦ zero_lt_one)]
    have : ({1, k, n} : Finset ℕ).image r = {1} := by ext x; simp [r]
    rw [this, Finset.card_singleton]
  · -- 2 (c)
    intro hmod
    let k := (n + 2) / 3
    have hn4 : 4 ≤ n := by omega
    have hk_gt1 : 1 < k := by omega
    have hk_ltn : k < n := by omega
    let r : ℕ → ℝ := fun j ↦ if j = k then 2 else 1
    have hr1 : 0 < r 1 := by simp [r, (show (1 : ℕ) ≠ k by omega)]
    have hrk : 0 < r k := by simp [r]
    have hrn : 0 < r n := by simp [r, (show n ≠ k by omega)]
    have hr1n : r 1 = r n := by
      simp [r, (show (1 : ℕ) ≠ k by omega), (show n ≠ k by omega)]
    have hJ : ∀ j ∈ ({1, k, n} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> omega
    have hspec : (normSpectrum (hyperoctUnion n {1, k, n} r)).card = 2 := by
      rw [normSpectrum_hyperoctUnion hJ (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption)]
      have himg : ({1, k, n} : Finset ℕ).image r = {1, 2} := by
        ext x; simp [r, (show (1 : ℕ) ≠ k by omega), (show n ≠ k by omega)]; tauto
      rw [himg, Finset.card_pair (by norm_num)]
    have hR2 : ({r 1, r k, r n} : Finset ℝ).card = 2 := by
      have : ({r 1, r k, r n} : Finset ℝ) = {1, 2} := by
        ext x; simp [r, (show (1 : ℕ) ≠ k by omega), (show n ≠ k by omega)]; tauto
      rw [this, Finset.card_pair (by norm_num)]
    have hG1n : polyG n 1 n < 0 := by
      rw [polyG_one_n]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have hn2 : (0 : ℤ) < (n : ℤ) - 2 := by omega
      nlinarith
    obtain ⟨w, hw1, hwk, hwn, hdes⟩ :=
      (prop_HHA_card_three_R2 hn le_rfl hk_gt1 hk_ltn le_rfl hr1 hrk hrn hR2).mpr
        ⟨hmod, rfl, hr1n, hG1n⟩
    exact ⟨r, w, hr1, hrk, hrn, hw1, hwk, hwn, hspec, hdes⟩
  · -- 2 (d)
    intro k hk_case
    have hk_bounds : 1 < k ∧ k < n ∧ ((n : ℝ) + 4) / 6 < (k : ℝ) ∧
        (k : ℝ) < ((n : ℝ) + 4) / 3 := by
      rcases hk_case with ⟨hlow, hhigh⟩ | ⟨hmod, rfl⟩
      · have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h1 : (1 : ℝ) < (k : ℝ) := by linarith
        have hn' : (k : ℝ) < (n : ℝ) := by linarith
        exact ⟨by exact_mod_cast h1, by exact_mod_cast hn', hlow, by linarith⟩
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · have : (n : ℝ) + 4 < 6 * (((n + 3) / 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + 4 < 6 * ((n + 3) / 3))
          linarith
        · have : 3 * (((n + 3) / 3 : ℕ) : ℝ) < (n : ℝ) + 4 := by
            exact_mod_cast (by omega : 3 * ((n + 3) / 3) < n + 4)
          linarith
    obtain ⟨hk_gt1, hk_ltn, hlow, _hhigh⟩ := hk_bounds
    have hG1k : 0 < polyG n 1 k := by
      rw [polyG_one_k]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have h2 : (0 : ℤ) < (n : ℤ) + 4 - 3 * (k : ℤ) := by
        have : (0 : ℝ) < (n : ℝ) + 4 - 3 * (k : ℝ) := by linarith
        exact_mod_cast this
      exact mul_pos hn1 h2
    have hGkn : 0 < polyG n k n := by
      rw [polyG_k_n]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have h2 : (n : ℤ) + 4 - 6 * (k : ℤ) < 0 := by
        have : (n : ℝ) + 4 - 6 * (k : ℝ) < 0 := by linarith
        exact_mod_cast this
      nlinarith
    have hG1n : polyG n 1 n < 0 := by
      rw [polyG_one_n]
      have hn1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have hn2 : (0 : ℤ) < (n : ℤ) - 2 := by omega
      nlinarith
    let C₁ : ℝ := 1 * ((n : ℝ) + 2 - 3 * 1) * ((k : ℝ) - n) * (polyG n k n : ℝ)
    let C₂ : ℝ := (k : ℝ) * ((n : ℝ) + 2 - 3 * k) * ((n : ℝ) - 1) * (polyG n n 1 : ℝ)
    let C₃ : ℝ := (n : ℝ) * ((n : ℝ) + 2 - 3 * n) * (1 - (k : ℝ)) * (polyG n 1 k : ℝ)
    have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hC1_neg : C₁ < 0 := by
      dsimp only [C₁]
      have h1 : (0 : ℝ) < 1 * ((n : ℝ) + 2 - 3 * 1) := by linarith
      have h2 : (k : ℝ) - n < 0 := by
        have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_ltn; linarith
      have h3 : (0 : ℝ) < (polyG n k n : ℝ) := Int.cast_pos.mpr hGkn
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    have hC3_pos : 0 < C₃ := by
      dsimp only [C₃]
      have h1 : (n : ℝ) + 2 - 3 * n < 0 := by linarith
      have h2 : 1 - (k : ℝ) < 0 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt1
        linarith
      have h3 : (0 : ℝ) < (polyG n 1 k : ℝ) := Int.cast_pos.mpr hG1k
      have hn_pos : (0 : ℝ) < n := by linarith
      exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hn_pos h1) h2) h3
    have hcyc : C₁ + C₂ + C₃ = 0 := by
      simpa [C₁, C₂, C₃] using lemma_LEM_cyclic n 1 k n
    have hJ : ∀ j ∈ ({1, k, n} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> omega
    rcases hk_case with ⟨_, hlt_third⟩ | ⟨hmod, rfl⟩
    · have hC2_neg : C₂ < 0 := by
        dsimp only [C₂]
        rw [polyG_comm]
        have h1 : (0 : ℝ) < (n : ℝ) + 2 - 3 * k := by linarith
        have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have h3 : (polyG n 1 n : ℝ) < 0 := by exact_mod_cast hG1n
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hk_pos h1) h2) h3
      let fα : ℝ → ℝ := fun α ↦ (-C₁) / (C₃ * α ^ 2 + C₂)
      obtain ⟨α, hα_pos, hα_gt1, hf_ne1, hf_ne_inv⟩ :
          ∃ α : ℝ, 0 < α ∧ 1 < α ∧ fα α ≠ 1 ∧ fα α ≠ (1 / α) ^ 2 := by
        by_cases h2 : fα 2 ≠ 1 ∧ fα 2 ≠ (1 / 2 : ℝ) ^ 2
        · exact ⟨2, by norm_num, by norm_num, h2.1, h2.2⟩
        · refine ⟨3, by norm_num, by norm_num, ?_, ?_⟩
          · intro heq3
            have hden2 : C₃ * 2 ^ 2 + C₂ > 0 := by nlinarith
            have hden3 : C₃ * 3 ^ 2 + C₂ > 0 := by nlinarith
            dsimp only [fα] at heq3 h2
            rw [div_eq_one_iff_eq hden3.ne'] at heq3
            push Not at h2
            by_cases h2a : fα 2 = 1
            · dsimp only [fα] at h2a
              rw [div_eq_one_iff_eq hden2.ne'] at h2a
              linarith
            · have h2b := h2 h2a
              rw [div_eq_iff hden2.ne'] at h2b
              linarith
          · intro heq3
            have hden2 : C₃ * 2 ^ 2 + C₂ > 0 := by nlinarith
            have hden3 : C₃ * 3 ^ 2 + C₂ > 0 := by nlinarith
            dsimp only [fα] at heq3 h2
            rw [div_eq_iff hden3.ne'] at heq3
            push Not at h2
            by_cases h2a : fα 2 = 1
            · dsimp only [fα] at h2a
              rw [div_eq_one_iff_eq hden2.ne'] at h2a
              linarith
            · have h2b := h2 h2a
              rw [div_eq_iff hden2.ne'] at h2b
              linarith
      have hα_sq : 1 < α ^ 2 := by nlinarith
      have hden_pos : 0 < C₃ * α ^ 2 + C₂ := by nlinarith
      have hfα_pos : 0 < fα α := div_pos (by linarith) hden_pos
      let r : ℕ → ℝ := fun j ↦
        if j = 1 then Real.sqrt (fα α) else if j = k then 1 else 1 / α
      have hr1 : 0 < r 1 := by simp [r, Real.sqrt_pos.mpr hfα_pos]
      have hrk : 0 < r k := by simp [r, (show k ≠ 1 by omega)]
      have hrn : 0 < r n := by
        simp only [r, (show n ≠ 1 by omega), (show n ≠ k by omega), ↓reduceIte]
        positivity
      have hne1k : r 1 ≠ r k := by
        intro heq
        simp only [r, (show k ≠ 1 by omega), ↓reduceIte] at heq
        have hsq := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt hfα_pos.le, one_pow] at hsq
        exact hf_ne1 hsq
      have hne1n : r 1 ≠ r n := by
        intro heq
        simp only [r, (show n ≠ 1 by omega), (show n ≠ k by omega), ↓reduceIte] at heq
        have hsq := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt hfα_pos.le] at hsq
        exact hf_ne_inv hsq
      have hnekn : r k ≠ r n := by
        intro heq
        simp only [r, (show k ≠ 1 by omega), (show n ≠ 1 by omega),
          (show n ≠ k by omega), ↓reduceIte] at heq
        have : 1 = 1 * α := (div_eq_iff hα_pos.ne').mp heq.symm
        linarith
      have hQ0 : eqQ n 1 k n r = 0 := by
        rw [eqQ_def]
        simp only [r, (show k ≠ 1 by omega), (show n ≠ 1 by omega),
          (show n ≠ k by omega), ↓reduceIte]
        rw [Real.sq_sqrt hfα_pos.le]
        dsimp only [fα]
        field_simp [hC1_neg.ne, hα_pos.ne']
        ring
      obtain ⟨w, hw1, hwk, hwn, hdes⟩ :=
        (prop_HHA_card_three_R3 hn le_rfl hk_gt1 hk_ltn le_rfl hr1 hrk hrn).mpr
          ⟨hG1k, hGkn, hG1n, hQ0⟩
      refine ⟨r, w, hr1, hrk, hrn, hw1, hwk, hwn, ?_, hdes⟩
      rw [normSpectrum_hyperoctUnion hJ (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption)]
      have himg : ({1, k, n} : Finset ℕ).image r = {r 1, r k, r n} := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]
      rw [himg, Finset.card_insert_of_notMem (by simp [hne1k, hne1n]),
        Finset.card_insert_of_notMem (by simp [hnekn]), Finset.card_singleton]
    · let k₀ := (n + 3) / 3
      have hC2_pos : 0 < C₂ := by
        dsimp only [C₂]
        rw [polyG_comm]
        have hnat : n + 3 = 3 * k₀ := by omega
        have h1 : (n : ℝ) + 2 - 3 * k₀ < 0 := by
          have : (n : ℝ) + 3 = 3 * (k₀ : ℝ) := by exact_mod_cast hnat
          linarith
        have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have h3 : (polyG n 1 n : ℝ) < 0 := by exact_mod_cast hG1n
        have hk_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
        exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk_pos h1) h2) h3
      let gα : ℝ → ℝ := fun α ↦ C₃ / (-C₁ - C₂ / α ^ 2)
      obtain ⟨α, hα_pos, hα_gt1, hdenα, hg_ne1, hg_ne_sq⟩ :=
        exists_alpha_case_zero hC1_neg hC2_pos hcyc
      have hgα_pos : 0 < gα α := div_pos hC3_pos hdenα
      let r : ℕ → ℝ := fun j ↦
        if j = 1 then 1 else if j = k₀ then α else Real.sqrt (gα α)
      have hr1 : 0 < r 1 := by simp [r]
      have hrk : 0 < r k₀ := by simp [r, (show k₀ ≠ 1 by omega), hα_pos]
      have hrn : 0 < r n := by
        simp only [r, (show n ≠ 1 by omega), (show n ≠ k₀ by omega), ↓reduceIte]
        exact Real.sqrt_pos.mpr hgα_pos
      have hne1k : r 1 ≠ r k₀ := by
        simp only [r, (show k₀ ≠ 1 by omega), ↓reduceIte]; linarith
      have hne1n : r 1 ≠ r n := by
        intro heq
        simp only [r, (show n ≠ 1 by omega), (show n ≠ k₀ by omega), ↓reduceIte] at heq
        have hsq := congrArg (· ^ 2) heq
        rw [one_pow, Real.sq_sqrt hgα_pos.le] at hsq
        exact hg_ne1 hsq.symm
      have hnekn : r k₀ ≠ r n := by
        intro heq
        simp only [r, (show k₀ ≠ 1 by omega), (show n ≠ 1 by omega),
          (show n ≠ k₀ by omega), ↓reduceIte] at heq
        have hsq := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt hgα_pos.le] at hsq
        exact hg_ne_sq hsq.symm
      have hQ0 : eqQ n 1 k₀ n r = 0 := by
        rw [eqQ_def]
        simp only [r, (show k₀ ≠ 1 by omega), (show n ≠ 1 by omega),
          (show n ≠ k₀ by omega), ↓reduceIte]
        rw [Real.sq_sqrt hgα_pos.le]
        dsimp only [gα]
        field_simp [hC3_pos.ne', hα_pos.ne']
        ring
      obtain ⟨w, hw1, hwk, hwn, hdes⟩ :=
        (prop_HHA_card_three_R3 hn le_rfl hk_gt1 hk_ltn le_rfl hr1 hrk hrn).mpr
          ⟨hG1k, hGkn, hG1n, hQ0⟩
      refine ⟨r, w, hr1, hrk, hrn, hw1, hwk, hwn, ?_, hdes⟩
      rw [normSpectrum_hyperoctUnion hJ (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption)]
      have himg : ({1, k₀, n} : Finset ℕ).image r = {r 1, r k₀, r n} := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]
      rw [himg, Finset.card_insert_of_notMem (by simp [hne1k, hne1n]),
        Finset.card_insert_of_notMem (by simp [hnekn]), Finset.card_singleton]

/-! ### 3. Corollary `\ref{GGB}` and $n = 3, 4$ Classifications -/

/-- Existence of a Euclidean $t$-design formed by the union of $j$ generalized regular
hyperoctahedra on $p$ concentric spheres in $\mathbb{R}^n$. -/
def HasHyperoctDesignStrength (n p j t : ℕ) : Prop :=
  ∃ (J : Finset ℕ) (r w : ℕ → ℝ),
    J.card = j ∧
    (∀ k ∈ J, 1 ≤ k ∧ k ≤ n) ∧
    (∀ k ∈ J, 0 < r k) ∧
    (∀ k ∈ J, 0 < w k) ∧
    (normSpectrum (hyperoctUnion n J r)).card = p ∧
    IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) t

/-- Maximum achievable strength $\tau(p, j) = t$ of a Euclidean design formed by the union of $j$
generalized regular hyperoctahedra on $p$ concentric spheres in $\mathbb{R}^n$
(Corollary `\ref{GGB}`). -/
def IsMaxHyperoctDesignStrength (n p j t : ℕ) : Prop :=
  HasHyperoctDesignStrength n p j t ∧ ∀ t', HasHyperoctDesignStrength n p j t' → t' ≤ t

private lemma hyperoct_strength_le_seven {n p j t : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (h : HasHyperoctDesignStrength n p j t) : t ≤ 7 := by
  rcases h with ⟨J, r, w, hJcard, hJ, hr, hw, _, hdes⟩
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₀, ht₀_mem, _, hmax⟩ := theorem_GGA_strength hn hJne hJ hr hw
  have hle : t ≤ t₀ := hmax t hdes
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht₀_mem
  rcases ht₀_mem with rfl | rfl | rfl <;> omega

private lemma hyperoct_strength_le_five_of_not_seven {n p j t : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (h : HasHyperoctDesignStrength n p j t) (hnot7 : ¬ HasHyperoctDesignStrength n p j 7) :
    t ≤ 5 := by
  have h7 := hyperoct_strength_le_seven hn hj h
  rcases h with ⟨J, r, w, hJcard, hJ, hr, hw, hp, hdes⟩
  by_contra hgt
  have hge6 : 6 ≤ t := by omega
  have h6 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 6 := hdes.mono hge6
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  have h7' : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 7 :=
    isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h6
  exact hnot7 ⟨J, r, w, hJcard, hJ, hr, hw, hp, h7'⟩

private lemma hyperoct_strength_le_three_of_not_five {n p j t : ℕ} (hn : 2 ≤ n) (_hj : 1 ≤ j)
    (h : HasHyperoctDesignStrength n p j t) (hnot5 : ¬ HasHyperoctDesignStrength n p j 5) :
    t ≤ 3 := by
  rcases h with ⟨J, r, w, hJcard, hJ, hr, hw, hp, hdes⟩
  by_contra hgt
  have hge4 : 4 ≤ t := by omega
  have h4 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 4 := hdes.mono hge4
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  have h5' : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 5 :=
    isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h4
  exact hnot5 ⟨J, r, w, hJcard, hJ, hr, hw, hp, h5'⟩

private lemma n4_J3_not_seven_R3 {r w : ℕ → ℝ} {k₁ k₂ k₃ : ℕ}
    (hk1 : 1 ≤ k₁) (h12 : k₁ < k₂) (h23 : k₂ < k₃) (hk3 : k₃ ≤ 4)
    (hr1 : 0 < r k₁) (hr2 : 0 < r k₂) (hr3 : 0 < r k₃)
    (hw1 : 0 < w k₁) (hw2 : 0 < w k₂) (hw3 : 0 < w k₃)
    (hp : (normSpectrum (hyperoctUnion 4 {k₁, k₂, k₃} r)).card = 3) :
    ¬ IsEuclideanDesign (hyperoctUnion 4 {k₁, k₂, k₃} r)
      (orbitWeight 4 {k₁, k₂, k₃} r w) 7 := by
  intro hdes
  have hJ : ∀ j ∈ ({k₁, k₂, k₃} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> omega
  have hr : ∀ j ∈ ({k₁, k₂, k₃} : Finset ℕ), 0 < r j := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  rw [normSpectrum_hyperoctUnion hJ hr] at hp
  have hcond := ((prop_HHA_card_three_R3 (by decide : 3 ≤ 4) hk1 h12 h23 hk3 hr1 hr2 hr3).mp
    ⟨w, hw1, hw2, hw3, hdes⟩)
  rcases hcond with ⟨hG12, hG23, hG13, hQ⟩
  have hk1_le : k₁ ≤ 4 := by omega
  have hk2_le : k₂ ≤ 4 := by omega
  interval_cases k₁ <;> interval_cases k₂ <;> interval_cases k₃
  · rw [eqQ_def, polyG_def, polyG_def, polyG_def] at hQ
    simp only [Nat.cast_ofNat, Nat.cast_one] at hQ
    norm_num at hQ
    have hsq : r 1 ^ 2 = r 3 ^ 2 := by
      field_simp [hr1.ne', hr3.ne'] at hQ
      linarith
    have hr13 : r 1 = r 3 := by nlinarith
    have hsub : (({1, 2, 3} : Finset ℕ).image r) ⊆ {r 1, r 2} := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨j, rfl | rfl | rfl, rfl⟩ <;> simp [hr13]
    have hcard_le : (({1, 2, 3} : Finset ℕ).image r).card ≤ ({r 1, r 2} : Finset ℝ).card :=
      Finset.card_le_card hsub
    have hle2 : ({r 1, r 2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  · rw [eqQ_def, polyG_def, polyG_def, polyG_def] at hQ
    simp only [Nat.cast_ofNat, Nat.cast_one] at hQ
    norm_num at hQ
    have hsq : r 1 ^ 2 = r 4 ^ 2 := by
      field_simp [hr1.ne', hr3.ne'] at hQ
      linarith
    have hr14 : r 1 = r 4 := by nlinarith
    have hsub : (({1, 2, 4} : Finset ℕ).image r) ⊆ {r 1, r 2} := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨j, rfl | rfl | rfl, rfl⟩ <;> simp [hr14]
    have hcard_le : (({1, 2, 4} : Finset ℕ).image r).card ≤ ({r 1, r 2} : Finset ℝ).card :=
      Finset.card_le_card hsub
    have hle2 : ({r 1, r 2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  · rw [polyG_def] at hG12; omega
  · rw [polyG_def] at hG13; omega

instance instDecidableHasPropertyG (n : ℕ) : Decidable (HasPropertyG n) :=
  decidable_of_iff
    (∃ k₁ ∈ Finset.Icc 1 n, ∃ k₂ ∈ Finset.Icc 1 n, polyG n k₁ k₂ = 0)
    ⟨fun ⟨k₁, hk1, k₂, hk2, hG⟩ ↦
      ⟨k₁, k₂, (Finset.mem_Icc.mp hk1).1, (Finset.mem_Icc.mp hk1).2,
        (Finset.mem_Icc.mp hk2).1, (Finset.mem_Icc.mp hk2).2, hG⟩,
     fun ⟨k₁, k₂, hk1, hk1', hk2, hk2', hG⟩ ↦
      ⟨k₁, Finset.mem_Icc.mpr ⟨hk1, hk1'⟩, k₂, Finset.mem_Icc.mpr ⟨hk2, hk2'⟩, hG⟩⟩

/-- **Corollary `\ref{GGB}` (Section 1 & Section 4)**: Maximum achievable strength $\tau(p, j)$
of a Euclidean design formed by the union of $j$ generalized regular hyperoctahedra on $p$
concentric spheres in $\mathbb{R}^n$ for every $n \ge 3$. -/
theorem cor_GGB {n : ℕ} (hn : 3 ≤ n) :
    IsMaxHyperoctDesignStrength n 1 1 (if n % 3 = 1 then 5 else 3) ∧
    IsMaxHyperoctDesignStrength n 2 2 5 ∧
    IsMaxHyperoctDesignStrength n 1 2 (if HasPropertyG n then 7 else 5) ∧
    IsMaxHyperoctDesignStrength n 2 3 (if n % 3 = 1 then 7 else 5) ∧
    IsMaxHyperoctDesignStrength n 1 3 7 ∧
    IsMaxHyperoctDesignStrength n 3 3 (if n = 4 then 5 else 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- τ(1, 1)
    by_cases hmod : n % 3 = 1
    · simp only [hmod, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_five_of_not_seven (by omega) le_rfl ht' ?_⟩
      · obtain ⟨r, w, hr, hw, hp, hdes⟩ := (prop_KL hn).1 hmod
        exact ⟨{(n + 2) / 3}, r, w, Finset.card_singleton _,
          fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; omega,
          fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hr,
          fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hw, hp, hdes⟩
      · rintro ⟨J, r, w, hcard, hJ, hr, hw, _, h7⟩
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
        have hk := hJ k (Finset.mem_singleton_self k)
        exact prop_HHA_card_one hn hk.1 hk.2 (hr k (Finset.mem_singleton_self k))
          (hw k (Finset.mem_singleton_self k)) h7
    · simp only [hmod, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_three_of_not_five (by omega) le_rfl ht' ?_⟩
      · have hJ : ∀ j ∈ ({1} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
          intro j hj; rw [Finset.mem_singleton.mp hj]; omega
        refine ⟨{1}, fun _ ↦ 1, fun _ ↦ 1, Finset.card_singleton _, hJ,
          fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, ?_,
          prop_BBBB_three_design (by omega) hJ (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)⟩
        rw [normSpectrum_hyperoctUnion hJ (fun _ _ ↦ zero_lt_one)]
        simp
      · rintro ⟨J, r, w, hcard, hJ, hr, hw, _, h5⟩
        obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
        have hk := hJ k (Finset.mem_singleton_self k)
        have hcond := (prop_L_card_one hn hk.1 hk.2 (hr k (Finset.mem_singleton_self k))
          (hw k (Finset.mem_singleton_self k))).mp h5
        exact hmod hcond.1
  · -- τ(2, 2) = 5
    refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_five_of_not_seven (by omega) (by omega) ht' ?_⟩
    · obtain ⟨r, w, hr1, hrn, hw1, hwn, hp, hdes⟩ := (prop_KL hn).2.1 2 (by simp)
      refine ⟨{1, n}, r, w, Finset.card_pair (by omega), ?_, ?_, ?_, hp, hdes⟩
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
    · rintro ⟨J, r, w, hcard, hJ, hr, hw, hp, h7⟩
      obtain ⟨k₁, k₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      have hk1 := hJ k₁ (by simp)
      have hk2 := hJ k₂ (by simp)
      have hr1 := hr k₁ (by simp)
      have hr2 := hr k₂ (by simp)
      have hw1 := hw k₁ (by simp)
      have hw2 := hw k₂ (by simp)
      have hreq : r k₁ = r k₂ := by
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact ((prop_HHA_card_two hn hk1.1 h12 hk2.2 hr1 hr2).mp ⟨w, hw1, hw2, h7⟩).1
        · rw [Finset.pair_comm] at h7
          exact ((prop_HHA_card_two hn hk2.1 h21 hk1.2 hr2 hr1).mp ⟨w, hw2, hw1, h7⟩).1.symm
      rw [normSpectrum_hyperoctUnion hJ hr] at hp
      have himg : ({k₁, k₂} : Finset ℕ).image r = {r k₁} := by
        ext x; simp [hreq]
      rw [himg, Finset.card_singleton] at hp
      omega
  · -- τ(1, 2)
    by_cases hG : HasPropertyG n
    · simp only [hG, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_seven (by omega) (by omega) ht'⟩
      rcases hG with ⟨k₁, k₂, hk1, hk1_le, hk2, hk2_le, hG0⟩
      rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
      · obtain ⟨r, w, hr1, hr2, hw1, hw2, hp, hdes⟩ :=
          (prop_KL hn).2.2.1.1 hk1 h12 hk2_le hG0
        refine ⟨{k₁, k₂}, r, w, Finset.card_pair h12.ne, ?_, ?_, ?_, hp, hdes⟩
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> omega
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
      · exfalso
        rw [polyG_def] at hG0
        have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
        nlinarith
      · rw [polyG_comm] at hG0
        obtain ⟨r, w, hr2, hr1, hw2, hw1, hp, hdes⟩ :=
          (prop_KL hn).2.2.1.1 hk2 h21 hk1_le hG0
        refine ⟨{k₂, k₁}, r, w, Finset.card_pair h21.ne, ?_, ?_, ?_, hp, hdes⟩
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> omega
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
    · simp only [hG, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_five_of_not_seven (by omega) (by omega) ht' ?_⟩
      · obtain ⟨r, w, hr1, hrn, hw1, hwn, hp, hdes⟩ := (prop_KL hn).2.1 1 (by simp)
        refine ⟨{1, n}, r, w, Finset.card_pair (by omega), ?_, ?_, ?_, hp, hdes⟩
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> omega
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
      · rintro ⟨J, r, w, hcard, hJ, hr, hw, _, h7⟩
        obtain ⟨k₁, k₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
        have hk1 := hJ k₁ (by simp)
        have hk2 := hJ k₂ (by simp)
        have hr1 := hr k₁ (by simp)
        have hr2 := hr k₂ (by simp)
        have hw1 := hw k₁ (by simp)
        have hw2 := hw k₂ (by simp)
        rcases lt_or_gt_of_ne hne with h12 | h21
        · have hG0 := ((prop_HHA_card_two hn hk1.1 h12 hk2.2 hr1 hr2).mp ⟨w, hw1, hw2, h7⟩).2
          exact hG ⟨k₁, k₂, hk1.1, hk1.2, hk2.1, hk2.2, hG0⟩
        · rw [Finset.pair_comm] at h7
          have hG0 := ((prop_HHA_card_two hn hk2.1 h21 hk1.2 hr2 hr1).mp ⟨w, hw2, hw1, h7⟩).2
          exact hG ⟨k₂, k₁, hk2.1, hk2.2, hk1.1, hk1.2, hG0⟩
  · -- τ(2, 3)
    by_cases hmod : n % 3 = 1
    · simp only [hmod, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_seven (by omega) (by omega) ht'⟩
      obtain ⟨r, w, hr1, hrk, hrn, hw1, hwk, hwn, hp, hdes⟩ := (prop_KL hn).2.2.2.2.1 hmod
      have hn4 : 4 ≤ n := by omega
      have hcard : ({1, (n + 2) / 3, n} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      refine ⟨{1, (n + 2) / 3, n}, r, w, hcard, ?_, ?_, ?_, hp, hdes⟩
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
    · simp only [hmod, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_five_of_not_seven (by omega) (by omega) ht' ?_⟩
      · by_cases hn3 : n = 3
        · subst hn3
          let r : ℕ → ℝ := fun k ↦ if k = 3 then 2 else 1
          let w : ℕ → ℝ := fun k ↦ if k = 1 then 16 else if k = 2 then 16 else 9 / 16
          have hJ : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 1 ≤ j ∧ j ≤ 3 := by decide
          have hr : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 0 < r j := by
            intro j hj; fin_cases hj <;> simp [r]
          have hw : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 0 < w j := by
            intro j hj; fin_cases hj <;> norm_num [w]
          refine ⟨{1, 2, 3}, r, w, by decide, hJ, hr, hw, ?_, ?_⟩
          · rw [normSpectrum_hyperoctUnion hJ hr]
            have : ({1, 2, 3} : Finset ℕ).image r = {1, 2} := by ext x; simp [r]
            rw [this, Finset.card_pair (by norm_num)]
          · rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) hJ hr hw,
              Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            simp only [r, w, ↓reduceIte, show (1 : ℕ) ≠ 3 by decide,
              show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide]
            norm_num
        · have hn4 : 4 ≤ n := by omega
          let r : ℕ → ℝ := fun k ↦ if k = n then 2 else 1
          let c₂ : ℝ := (1 : ℝ) ^ 4 / (2 : ℝ) ^ 2 *
            (2 ^ (2 + 1) * (Nat.choose (n - 1) (2 - 1) : ℝ) *
              (1 - 3 * ((2 : ℝ) - 1) / ((n : ℝ) - 1)))
          let cₙ : ℝ := (2 : ℝ) ^ 4 / (n : ℝ) ^ 2 *
            (2 ^ (n + 1) * (Nat.choose (n - 1) (n - 1) : ℝ) *
              (1 - 3 * ((n : ℝ) - 1) / ((n : ℝ) - 1)))
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4; linarith
          have hcn_neg : cₙ < 0 := by
            dsimp only [cₙ]
            rw [Nat.choose_self, Nat.cast_one]
            have hsub : 1 - 3 * ((n : ℝ) - 1) / ((n : ℝ) - 1) = -2 := by
              field_simp [hn1.ne']; ring
            rw [hsub]
            have hpos : 0 < (2 : ℝ) ^ 4 / (n : ℝ) ^ 2 * (2 ^ (n + 1) * 1) := by positivity
            linarith
          let w : ℕ → ℝ := fun k ↦
            if k = 1 then (|c₂| + 1) / 4
            else if k = 2 then 1
            else (4 * ((|c₂| + 1) / 4) + c₂) / (-cₙ)
          have hw1 : 0 < w 1 := by simp only [w, ↓reduceIte]; positivity
          have hw2 : 0 < w 2 := by simp [w]
          have hnum_pos : 0 < 4 * ((|c₂| + 1) / 4) + c₂ := by
            have := neg_abs_le c₂; linarith
          have hwn : 0 < w n := by
            simp only [w, (show n ≠ 1 by omega), (show n ≠ 2 by omega), ↓reduceIte]
            exact div_pos hnum_pos (neg_pos.mpr hcn_neg)
          have hJ : ∀ j ∈ ({1, 2, n} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl <;> omega
          have hr : ∀ j ∈ ({1, 2, n} : Finset ℕ), 0 < r j := by
            intro _ _
            dsimp only [r]
            split_ifs <;> norm_num
          have hw : ∀ j ∈ ({1, 2, n} : Finset ℕ), 0 < w j := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl <;> assumption
          have hcard : ({1, 2, n} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp; omega),
              Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
          refine ⟨{1, 2, n}, r, w, hcard, hJ, hr, hw, ?_, ?_⟩
          · rw [normSpectrum_hyperoctUnion hJ hr]
            have himg : ({1, 2, n} : Finset ℕ).image r = {1, 2} := by
              ext x
              simp [r, (show (1 : ℕ) ≠ n by omega), (show (2 : ℕ) ≠ n by omega)]
            rw [himg, Finset.card_pair (by norm_num)]
          · rw [isEuclideanDesign_hyperoctUnion_five_iff (by omega) hJ hr hw,
              Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
            simp only [r, w, (show (1 : ℕ) ≠ n by omega), (show (2 : ℕ) ≠ n by omega),
              (show n ≠ 1 by omega), (show n ≠ 2 by omega),
              (show (2 : ℕ) ≠ 1 by decide), ↓reduceIte]
            dsimp only [c₂, cₙ]
            simp only [Nat.cast_one, Nat.cast_ofNat, Nat.sub_self, Nat.choose_zero_right,
              Nat.choose_self, sub_self, one_pow, div_one, mul_one, Nat.reduceAdd]
            field_simp [hcn_neg.ne]
            ring
      · rintro ⟨J, r, w, hcard, hJ, hr, hw, hp, h7⟩
        obtain ⟨k₁, k₂, k₃, h12, h23, rfl⟩ :
            ∃ k₁ k₂ k₃, k₁ < k₂ ∧ k₂ < k₃ ∧ J = {k₁, k₂, k₃} := by
          obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
          rcases lt_trichotomy a b with h1 | rfl | h1
          · rcases lt_trichotomy b c with h2 | rfl | h2
            · exact ⟨a, b, c, h1, h2, rfl⟩
            · exact absurd rfl hbc
            · rcases lt_trichotomy a c with h3 | rfl | h3
              · exact ⟨a, c, b, h3, h2, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
              · exact absurd rfl hac
              · exact ⟨c, a, b, h3, h1, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
          · exact absurd rfl hab
          · rcases lt_trichotomy a c with h2 | rfl | h2
            · exact ⟨b, a, c, h1, h2, by
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
            · exact absurd rfl hac
            · rcases lt_trichotomy b c with h3 | rfl | h3
              · exact ⟨b, c, a, h3, h2, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
              · exact absurd rfl hbc
              · exact ⟨c, b, a, h3, h1, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        have hk1 := hJ k₁ (by simp)
        have hk3 := hJ k₃ (by simp)
        have hr1 := hr k₁ (by simp)
        have hr2 := hr k₂ (by simp)
        have hr3 := hr k₃ (by simp)
        have hw1 := hw k₁ (by simp)
        have hw2 := hw k₂ (by simp)
        have hw3 := hw k₃ (by simp)
        rw [normSpectrum_hyperoctUnion hJ hr] at hp
        have hR2 : ({r k₁, r k₂, r k₃} : Finset ℝ).card = 2 := by
          have himg : ({k₁, k₂, k₃} : Finset ℕ).image r = {r k₁, r k₂, r k₃} := by
            ext x; simp [Finset.mem_insert, Finset.mem_singleton]
          rwa [← himg]
        have hcond := (prop_HHA_card_three_R2 hn hk1.1 h12 h23 hk3.2 hr1 hr2 hr3 hR2).mp
          ⟨w, hw1, hw2, hw3, h7⟩
        exact hmod hcond.1
  · -- τ(1, 3) = 7
    refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_seven (by omega) (by omega) ht'⟩
    let k := n / 3 + 1
    have hlow : ((n : ℝ) + 4) / 6 < (k : ℝ) := by
      have : n + 4 < 6 * k := by omega
      have : (n : ℝ) + 4 < 6 * (k : ℝ) := by exact_mod_cast this
      linarith
    have hhigh : (k : ℝ) < ((n : ℝ) + 4) / 3 := by
      have : 3 * k < n + 4 := by omega
      have : 3 * (k : ℝ) < (n : ℝ) + 4 := by exact_mod_cast this
      linarith
    obtain ⟨r, w, hr1, hrk, hrn, hw1, hwk, hwn, hp, hdes⟩ := (prop_KL hn).2.2.2.1 k hlow hhigh
    have hcard : ({1, k, n} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    refine ⟨{1, k, n}, r, w, hcard, ?_, ?_, ?_, hp, hdes⟩
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> omega
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
  · -- τ(3, 3)
    by_cases hn4 : n = 4
    · subst hn4
      simp only [↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_five_of_not_seven (by decide) (by omega) ht' ?_⟩
      · let r : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 3
        let w : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 1 else 1 / 81
        have hJ : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
        have hr : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 0 < r j := by
          intro j hj; fin_cases hj <;> norm_num [r]
        have hw : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 0 < w j := by
          intro j hj; fin_cases hj <;> norm_num [w]
        refine ⟨{1, 2, 4}, r, w, by decide, hJ, hr, hw, ?_, ?_⟩
        · rw [normSpectrum_hyperoctUnion hJ hr]
          have : ({1, 2, 4} : Finset ℕ).image r = {1, 2, 3} := by ext x; simp [r]
          rw [this, Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
        · rw [isEuclideanDesign_hyperoctUnion_five_iff (by decide) hJ hr hw,
            Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp only [r, w, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
          norm_num
      · rintro ⟨J, r, w, hcard, hJ, hr, hw, hp, h7⟩
        obtain ⟨k₁, k₂, k₃, h12, h23, rfl⟩ :
            ∃ k₁ k₂ k₃, k₁ < k₂ ∧ k₂ < k₃ ∧ J = {k₁, k₂, k₃} := by
          obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
          rcases lt_trichotomy a b with h1 | rfl | h1
          · rcases lt_trichotomy b c with h2 | rfl | h2
            · exact ⟨a, b, c, h1, h2, rfl⟩
            · exact absurd rfl hbc
            · rcases lt_trichotomy a c with h3 | rfl | h3
              · exact ⟨a, c, b, h3, h2, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
              · exact absurd rfl hac
              · exact ⟨c, a, b, h3, h1, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
          · exact absurd rfl hab
          · rcases lt_trichotomy a c with h2 | rfl | h2
            · exact ⟨b, a, c, h1, h2, by
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
            · exact absurd rfl hac
            · rcases lt_trichotomy b c with h3 | rfl | h3
              · exact ⟨b, c, a, h3, h2, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
              · exact absurd rfl hbc
              · exact ⟨c, b, a, h3, h1, by
                  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
        exact n4_J3_not_seven_R3 (hJ k₁ (by simp)).1 h12 h23 (hJ k₃ (by simp)).2
          (hr k₁ (by simp)) (hr k₂ (by simp)) (hr k₃ (by simp))
          (hw k₁ (by simp)) (hw k₂ (by simp)) (hw k₃ (by simp)) hp h7
    · simp only [hn4, ↓reduceIte]
      refine ⟨?_, fun t' ht' ↦ hyperoct_strength_le_seven (by omega) (by omega) ht'⟩
      have hex : ∃ k : ℕ, (((n : ℝ) + 4) / 6 < (k : ℝ) ∧ (k : ℝ) < ((n : ℝ) + 2) / 3) ∨
          (n % 3 = 0 ∧ k = (n + 3) / 3) := by
        by_cases hn3 : n = 3
        · exact ⟨2, Or.inr ⟨by omega, by omega⟩⟩
        · have hn5 : 5 ≤ n := by omega
          refine ⟨(n + 1) / 3, Or.inl ⟨?_, ?_⟩⟩
          · have : n + 4 < 6 * ((n + 1) / 3) := by omega
            have : (n : ℝ) + 4 < 6 * (((n + 1) / 3 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          · have : 3 * ((n + 1) / 3) < n + 2 := by omega
            have : 3 * (((n + 1) / 3 : ℕ) : ℝ) < (n : ℝ) + 2 := by exact_mod_cast this
            linarith
      rcases hex with ⟨k, hk_case⟩
      obtain ⟨r, w, hr1, hrk, hrn, hw1, hwk, hwn, hp, hdes⟩ := (prop_KL hn).2.2.2.2.2 k hk_case
      have hk_gt1 : 1 < k := by
        rcases hk_case with ⟨hlow, _⟩ | ⟨_, rfl⟩
        · have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
          have : (1 : ℝ) < (k : ℝ) := by linarith
          exact_mod_cast this
        · omega
      have hk_ltn : k < n := by
        rcases hk_case with ⟨_, hhigh⟩ | ⟨_, rfl⟩
        · have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
          have : (k : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        · omega
      have hcard : ({1, k, n} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      refine ⟨{1, k, n}, r, w, hcard, ?_, ?_, ?_, hp, hdes⟩
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption


end Papers.arxiv_2406_04023
