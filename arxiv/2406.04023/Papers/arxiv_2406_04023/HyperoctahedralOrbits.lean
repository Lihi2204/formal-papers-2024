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

public import Papers.arxiv_2406_04023.SymmetricHarmonics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean $5$- and $7$-Designs from Generalized Hyperoctahedra and Theorem `\ref{GGA}`

Formalizes Section 3 (Propositions `\ref{L}`, `\ref{HHA}` and Lemma `\ref{LEM}`) and Theorem
`\ref{GGA}` (Section 1) of Béla Bajnok, *Orbits of the hyperoctahedral group as Euclidean designs*
(`arXiv:2406.04023`, lines 112–161 and 648–825):

1. **Euclidean $5$-design classification (`\label{L}`, `\label{M5}`)**:
   `isEuclideanDesign_hyperoctUnion_five_iff`, `prop_L_card_one`, `prop_L_card_ge_two`,
   `prop_L_pair_one_n`, and `prop_L_pair_one_n_counterexample`.
2. **Arithmetic identities and root-separation lemma (`\label{LEM}`, `\label{QA}`)**:
   `lemma_LEM_det`, `lemma_LEM_cyclic`, and `lemma_LEM_ineq`.
3. **Euclidean $7$-design classification
   (`\label{HHA}`, `\label{DB}`, `\label{DBDB}`, `\label{Q}`)**:
   `isEuclideanDesign_hyperoctUnion_seven_iff`, `eqQ`, `prop_HHA_card_one`, `prop_HHA_card_two`,
   `prop_HHA_card_three_R1`, `prop_HHA_card_three_R2`, and `prop_HHA_card_three_R3`.
4. **Main classification theorem (`\label{GGA}`)**:
   `theorem_GGA_strength` and `theorem_GGA`.

## Formalization notes

* In `main.tex` (Section 3, Proposition `\ref{L}` (2)), the
  condition for $(\mathcal{X}(\{1, n\}), w)$ to be a Euclidean $5$-design is printed as
  $(w_1 / w_n)(r_1^4 / r_n^4) = n^2 / 2^n$, which is the reciprocal of the exact condition
  $(w_1 / w_n)(r_1^4 / r_n^4) = 2^n / n^2$ (see `prop_L_pair_one_n` and
  `prop_L_pair_one_n_counterexample`).
-/

@[expose] public section

open Finset MvPolynomial TauCeti
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_04023

/-! ### 1. Euclidean $5$-Design Classification: Proposition `\ref{L}` and `\ref{M5}` -/

private lemma sum_genHyperoctahedron_harmonic_two {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubmodule (Fin n) ℝ 2) :
    ∑ y ∈ genHyperoctahedron n k, evalVec f y = 0 := by
  have hJ : ∀ j ∈ ({k} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
    intro j hj; rw [Finset.mem_singleton.mp hj]; exact ⟨hk1, hkn⟩
  have h3 := (isEuclideanDesign_iff_harmonic_moment (by omega)
    (hyperoctUnion n {k} (fun _ ↦ 1)) (orbitWeight n {k} (fun _ ↦ 1) (fun _ ↦ 1)) 3).mp
    (prop_BBBB_three_design (by omega) hJ (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one))
  have hm := h3.2.2 0 2 (by omega) (by omega) (by omega) f hf
  rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := 0) (w := fun _ ↦ 1) hJ (fun _ _ ↦ zero_lt_one)
    (mem_harmonicSubmodule_iff.mp hf).1, Finset.sum_singleton] at hm
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpref : (1 : ℝ) * 1 ^ (2 * 0) * (1 / Real.sqrt k) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp hm).resolve_left hpref

/-- **Equation `\ref{M5}`**: For $n \ge 2$ and positive radii/weights, $(\mathcal{X}(J), w)$ is a
Euclidean $5$-design if and only if
$\sum_{k \in J} w_k \frac{r_k^4}{k^2} 2^{k+1} \binom{n-1}{k-1}
  \left(1 - 3\frac{k-1}{n-1}\right) = 0$. -/
theorem isEuclideanDesign_hyperoctUnion_five_iff {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k) :
    IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 5 ↔
      ∑ k ∈ J, w k * (r k ^ 4 / (k : ℝ) ^ 2) *
        (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
          (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1))) = 0 := by
  let g₀ : StrictMonoEmb n 2 :=
    ⟨![⟨0, by omega⟩, ⟨1, by omega⟩], by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]⟩
  have h3 := (isEuclideanDesign_iff_harmonic_moment (by omega)
    (hyperoctUnion n J r) (orbitWeight n J r w) 3).mp
    (prop_BBBB_three_design (by omega) hJ hr hw)
  rw [isEuclideanDesign_iff_harmonic_moment (by omega)]
  refine ⟨fun ⟨_, _, hmom⟩ ↦ ?_, fun hM5 ↦ ⟨h3.1, h3.2.1, fun s₁ s hs₁ hs hst f hf ↦ ?_⟩⟩
  · have h4 := hmom 0 4 (by omega) (by omega) (by omega)
      (embedMonotone polyF42 g₀) (embedMonotone_polyF42_mem_harmonicSubmodule g₀)
    have hsum := sum_hyperoctUnion_polyF42 hn hJ hr (w := w) g₀ (s₁ := 0)
    simp only [mul_zero, pow_zero, mul_one, zero_add] at h4 hsum
    rwa [hsum] at h4
  · rcases Nat.even_or_odd s with heven | hodd
    · have hs_le5 : s ≤ 5 := by omega
      interval_cases s
      · rcases heven with ⟨m, hm⟩; omega
      · rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := s₁) (w := w) hJ hr
          (mem_harmonicSubmodule_iff.mp hf).1]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [sum_genHyperoctahedron_harmonic_two hn (hJ k hk).1 (hJ k hk).2 hf, mul_zero]
      · rcases heven with ⟨m, hm⟩; omega
      · have hs1_0 : s₁ = 0 := by omega
        subst hs1_0
        rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := 0) (w := w) hJ hr
          (mem_harmonicSubmodule_iff.mp hf).1]
        simp only [mul_zero, pow_zero, mul_one]
        have hred : ∀ k ∈ J,
            w k * (r k / Real.sqrt k) ^ 4 * ∑ y ∈ genHyperoctahedron n k, evalVec f y =
            ((∑ i : Fin n, f.coeff (Finsupp.single i 4)) / 2) *
              (w k * (r k / Real.sqrt k) ^ 4 *
                ∑ y ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF42 g₀) y) := by
          intro k _
          rw [sum_genHyperoctahedron_harmonic_four hn hf]
          ring
        rw [Finset.sum_congr rfl hred, ← Finset.mul_sum]
        have hhom4 : (embedMonotone polyF42 g₀).IsHomogeneous 4 :=
          (mem_harmonicSubmodule_iff.mp (embedMonotone_polyF42_mem_harmonicSubmodule g₀)).1
        have h5 := sum_hyperoctUnion_orbitWeight_hom (s₁ := 0) (w := w) hJ hr hhom4
        simp only [mul_zero, pow_zero, mul_one] at h5
        have h5' := sum_hyperoctUnion_polyF42 (s₁ := 0) (w := w) hn hJ hr g₀
        simp only [mul_zero, pow_zero, mul_one, zero_add] at h5'
        rw [← h5, h5', hM5, mul_zero]
      · rcases heven with ⟨m, hm⟩; omega
    · rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := s₁) (w := w) hJ hr
        (mem_harmonicSubmodule_iff.mp hf).1]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [sum_genHyperoctahedron_of_odd_deg (Nat.odd_iff.mp hodd)
        (mem_harmonicSubmodule_iff.mp hf).1, mul_zero]

/-- **Proposition `\ref{L}` (1)**: For $n \ge 3$ and a single generalized hyperoctahedron
$J = \{k\}$ ($1 \le k \le n$), $(\mathcal{X}(\{k\}), w)$ is a Euclidean $5$-design for positive
$r_k, w_k$ if and only if $n \equiv 1 \pmod 3$ and $k = (n + 2) / 3$. -/
theorem prop_L_card_one {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) {r w : ℕ → ℝ}
    (hr : 0 < r k) (hw : 0 < w k) :
    IsEuclideanDesign (hyperoctUnion n {k} r) (orbitWeight n {k} r w) 5 ↔
      n % 3 = 1 ∧ k = (n + 2) / 3 := by
  have hJ : ∀ j ∈ ({k} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
    intro j hj; rw [Finset.mem_singleton.mp hj]; exact ⟨hk1, hkn⟩
  rw [isEuclideanDesign_hyperoctUnion_five_iff (by omega) hJ
    (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hr) (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hw),
    Finset.sum_singleton]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hch : (0 : ℝ) < Nat.choose (n - 1) (k - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpref : 0 < w k * (r k ^ 4 / (k : ℝ) ^ 2) *
      (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ)) := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [← mul_assoc, mul_eq_zero, or_iff_right hpref.ne']
  refine ⟨fun h0 ↦ ?_, fun ⟨hmod, hk_eq⟩ ↦ ?_⟩
  · have hlin : ((n : ℝ) - 1) - 3 * ((k : ℝ) - 1) = 0 := by
      field_simp [hn1] at h0
      linarith
    have hnat : n + 2 = 3 * k := by exact_mod_cast (by linarith : (n : ℝ) + 2 = 3 * (k : ℝ))
    omega
  · have hnat : n + 2 = 3 * k := by omega
    have hreal : (n : ℝ) + 2 = 3 * (k : ℝ) := by exact_mod_cast hnat
    field_simp [hn1]
    linarith

/-- **Proposition `\ref{L}` (2)**: For $n \ge 3$ and $|J| \ge 2$ ($J \subseteq \{1, \dots, n\}$),
there exists a positive weight function $w$ for which $(\mathcal{X}(J), w)$ is a Euclidean
$5$-design if and only if there exist $k_1, k_2 \in J$ with $k_1 < \frac{n+2}{3} < k_2$. -/
theorem prop_L_card_ge_two {n : ℕ} (hn : 3 ≤ n) {J : Finset ℕ} (hJcard : 2 ≤ J.card)
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k) :
    (∃ w : ℕ → ℝ, (∀ k ∈ J, 0 < w k) ∧
      IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 5) ↔
    (∃ k₁ ∈ J, ∃ k₂ ∈ J, (k₁ : ℝ) < ((n : ℝ) + 2) / 3 ∧ ((n : ℝ) + 2) / 3 < (k₂ : ℝ)) := by
  let c : ℕ → ℝ := fun k ↦
    (r k ^ 4 / (k : ℝ) ^ 2) *
      (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
        (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1)))
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hc_pos : ∀ k ∈ J, 0 < c k ↔ (k : ℝ) < ((n : ℝ) + 2) / 3 := by
    intro k hk
    have hk1 : 1 ≤ k := (hJ k hk).1
    have hkn : k ≤ n := (hJ k hk).2
    have hrk : 0 < r k := hr k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hch : (0 : ℝ) < Nat.choose (n - 1) (k - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpref : 0 < (r k ^ 4 / (k : ℝ) ^ 2) *
        (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ)) := by positivity
    dsimp only [c]
    rw [← mul_assoc, mul_pos_iff_of_pos_left hpref, sub_pos, div_lt_one hn1]
    constructor <;> intro h <;> linarith
  have hc_neg : ∀ k ∈ J, c k < 0 ↔ ((n : ℝ) + 2) / 3 < (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (hJ k hk).1
    have hkn : k ≤ n := (hJ k hk).2
    have hrk : 0 < r k := hr k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hch : (0 : ℝ) < Nat.choose (n - 1) (k - 1) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpref : 0 < (r k ^ 4 / (k : ℝ) ^ 2) *
        (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ)) := by positivity
    dsimp only [c]
    rw [← mul_assoc, mul_neg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hpref, ?_⟩⟩
    · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [sub_neg, one_lt_div hn1] at h2; linarith
      · linarith
    · rw [sub_neg, one_lt_div hn1]; linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hdes⟩
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by omega) hJ hr hw] at hdes
    have hsum : ∑ k ∈ J, w k * c k = 0 := by
      convert hdes using 2 with k _
      dsimp only [c]; ring
    have hex1 : ∃ k₁ ∈ J, (k₁ : ℝ) < ((n : ℝ) + 2) / 3 := by
      by_contra hnot
      push Not at hnot
      have hle0 : ∀ k ∈ J, w k * c k ≤ 0 := fun k hk ↦ by
        have hck : c k ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact (not_le_of_gt ((hc_pos k hk).mp hgt)) (hnot k hk)
        exact mul_nonpos_of_nonneg_of_nonpos (hw k hk).le hck
      have hall0 : ∀ k ∈ J, w k * c k = 0 := fun k hk ↦
        (Finset.sum_eq_zero_iff_of_nonpos hle0).mp hsum k hk
      have heq_third : ∀ k ∈ J, (k : ℝ) = ((n : ℝ) + 2) / 3 := fun k hk ↦ by
        have hck0 : c k = 0 := (mul_eq_zero.mp (hall0 k hk)).resolve_left (hw k hk).ne'
        have h1 : ¬ (k : ℝ) < ((n : ℝ) + 2) / 3 := fun hlt ↦
          (hc_pos k hk).mpr hlt |>.ne' hck0
        have h2 : ¬ ((n : ℝ) + 2) / 3 < (k : ℝ) := fun hgt ↦
          (hc_neg k hk).mpr hgt |>.ne hck0
        linarith
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      have ha' := heq_third a ha
      have hb' := heq_third b hb
      exact hab (Nat.cast_injective (ha'.trans hb'.symm))
    have hex2 : ∃ k₂ ∈ J, ((n : ℝ) + 2) / 3 < (k₂ : ℝ) := by
      by_contra hnot
      push Not at hnot
      have hge0 : ∀ k ∈ J, 0 ≤ w k * c k := fun k hk ↦ by
        have hck : 0 ≤ c k := by
          by_contra hlt
          push Not at hlt
          exact (not_le_of_gt ((hc_neg k hk).mp hlt)) (hnot k hk)
        exact mul_nonneg (hw k hk).le hck
      have hall0 : ∀ k ∈ J, w k * c k = 0 := fun k hk ↦
        (Finset.sum_eq_zero_iff_of_nonneg hge0).mp hsum k hk
      have heq_third : ∀ k ∈ J, (k : ℝ) = ((n : ℝ) + 2) / 3 := fun k hk ↦ by
        have hck0 : c k = 0 := (mul_eq_zero.mp (hall0 k hk)).resolve_left (hw k hk).ne'
        have h1 : ¬ (k : ℝ) < ((n : ℝ) + 2) / 3 := fun hlt ↦
          (hc_pos k hk).mpr hlt |>.ne' hck0
        have h2 : ¬ ((n : ℝ) + 2) / 3 < (k : ℝ) := fun hgt ↦
          (hc_neg k hk).mpr hgt |>.ne hck0
        linarith
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      have ha' := heq_third a ha
      have hb' := heq_third b hb
      exact hab (Nat.cast_injective (ha'.trans hb'.symm))
    rcases hex1 with ⟨k₁, hk₁, hlt₁⟩
    rcases hex2 with ⟨k₂, hk₂, hlt₂⟩
    exact ⟨k₁, hk₁, k₂, hk₂, hlt₁, hlt₂⟩
  · rintro ⟨k₁, hk₁, k₂, hk₂, hlt₁, hlt₂⟩
    have hc1 : 0 < c k₁ := (hc_pos k₁ hk₁).mpr hlt₁
    have hc2 : c k₂ < 0 := (hc_neg k₂ hk₂).mpr hlt₂
    have hne12 : k₁ ≠ k₂ := fun h ↦ by subst h; linarith
    let J' := (J.erase k₁).erase k₂
    let S_other := ∑ k ∈ J', c k
    let w : ℕ → ℝ := fun k ↦
      if k = k₁ then (|S_other| + 1) / c k₁
      else if k = k₂ then (|S_other| + 1 + S_other) / (-c k₂)
      else 1
    have hw_pos : ∀ k ∈ J, 0 < w k := by
      intro k _
      dsimp only [w]
      split_ifs with h1 h2
      · positivity
      · have hnum : 0 < |S_other| + 1 + S_other := by linarith [neg_abs_le S_other]
        have hden : 0 < -c k₂ := neg_pos.mpr hc2
        positivity
      · norm_num
    refine ⟨w, hw_pos, ?_⟩
    rw [isEuclideanDesign_hyperoctUnion_five_iff (by omega) hJ hr hw_pos]
    have hsum_eq : (∑ k ∈ J, w k * (r k ^ 4 / (k : ℝ) ^ 2) *
        (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
          (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1)))) =
        ∑ k ∈ J, w k * c k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]; ring
    rw [hsum_eq, ← Finset.add_sum_erase J (fun k ↦ w k * c k) hk₁,
      ← Finset.add_sum_erase (J.erase k₁) (fun k ↦ w k * c k)
        (Finset.mem_erase.mpr ⟨hne12.symm, hk₂⟩)]
    have hJ'_sum : ∑ k ∈ J', w k * c k = S_other := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
      have hk_ne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [w, hk_ne1, hk_ne2]
    change w k₁ * c k₁ + (w k₂ * c k₂ + ∑ k ∈ J', w k * c k) = 0
    rw [hJ'_sum]
    have hw1 : w k₁ = (|S_other| + 1) / c k₁ := by simp [w]
    have hw2 : w k₂ = (|S_other| + 1 + S_other) / (-c k₂) := by simp [w, hne12.symm]
    rw [hw1, hw2, div_mul_cancel₀ _ hc1.ne', div_mul_eq_mul_div,
      show -c k₂ = -(c k₂) from rfl, div_neg, mul_div_cancel_right₀ _ hc2.ne]
    ring

/-- **Proposition `\ref{L}` (2), $\{1, n\}$ specialization**: For $n \ge 2$ and positive
$r_1, r_n, w_1, w_n$, $(\mathcal{X}(\{1, n\}), w)$ is a Euclidean $5$-design if and only if
$\frac{w_1}{w_n} \cdot \frac{r_1^4}{r_n^4} = \frac{2^n}{n^2}$. -/
theorem prop_L_pair_one_n {n : ℕ} (hn : 2 ≤ n) {r w : ℕ → ℝ}
    (hr1 : 0 < r 1) (hrn : 0 < r n) (hw1 : 0 < w 1) (hwn : 0 < w n) :
    IsEuclideanDesign (hyperoctUnion n {1, n} r) (orbitWeight n {1, n} r w) 5 ↔
      (w 1 / w n) * (r 1 ^ 4 / r n ^ 4) = (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  have hne : (1 : ℕ) ≠ n := by omega
  have hJ : ∀ k ∈ ({1, n} : Finset ℕ), 1 ≤ k ∧ k ≤ n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> omega
  have hr : ∀ k ∈ ({1, n} : Finset ℕ), 0 < r k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hw : ∀ k ∈ ({1, n} : Finset ℕ), 0 < w k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [isEuclideanDesign_hyperoctUnion_five_iff hn hJ hr hw, Finset.sum_pair hne]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht1 : w 1 * (r 1 ^ 4 / ((1 : ℕ) : ℝ) ^ 2) *
      (2 ^ (1 + 1) * (Nat.choose (n - 1) (1 - 1) : ℝ) *
        (1 - 3 * (((1 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1))) = 4 * w 1 * r 1 ^ 4 := by
    simp only [Nat.cast_one, Nat.sub_self, Nat.choose_zero_right]
    ring
  have htn : w n * (r n ^ 4 / (n : ℝ) ^ 2) *
      (2 ^ (n + 1) * (Nat.choose (n - 1) (n - 1) : ℝ) *
        (1 - 3 * ((n : ℝ) - 1) / ((n : ℝ) - 1))) =
      -4 * w n * r n ^ 4 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
    rw [Nat.choose_self, Nat.cast_one, pow_succ]
    field_simp [hn1]
    ring
  rw [ht1, htn]
  constructor <;> intro h
  · have hmul : 4 * w n * r n ^ 4 * ((w 1 / w n) * (r 1 ^ 4 / r n ^ 4)) =
        4 * w n * r n ^ 4 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
      have hcancel : 4 * w n * r n ^ 4 * ((w 1 / w n) * (r 1 ^ 4 / r n ^ 4)) =
          4 * w 1 * r 1 ^ 4 := by
        field_simp [hwn.ne', hrn.ne']
      linarith
    exact mul_left_cancel₀ (by positivity : 4 * w n * r n ^ 4 ≠ 0) hmul
  · have hcancel : 4 * w n * r n ^ 4 * ((w 1 / w n) * (r 1 ^ 4 / r n ^ 4)) =
        4 * w 1 * r 1 ^ 4 := by
      field_simp [hwn.ne', hrn.ne']
    rw [← hcancel, h]
    ring

/-- Concrete counterexample ($n = 3$, $r_1 = r_3 = 1$, $w_1 = 9$, $w_3 = 8$) showing that the
misprinted condition $(w_1 / w_n)(r_1^4 / r_n^4) = n^2 / 2^n$ in Proposition `\ref{L}` (2) of
`arXiv:2406.04023` does not yield a Euclidean $5$-design. -/
theorem prop_L_pair_one_n_counterexample :
    let r : ℕ → ℝ := fun _ ↦ 1
    let w : ℕ → ℝ := fun k ↦ if k = 1 then 9 else 8
    (w 1 / w 3) * (r 1 ^ 4 / r 3 ^ 4) = (3 : ℝ) ^ 2 / (2 : ℝ) ^ 3 ∧
      ¬ IsEuclideanDesign (hyperoctUnion 3 {1, 3} r) (orbitWeight 3 {1, 3} r w) 5 := by
  intro r w
  refine ⟨by norm_num [r, w], ?_⟩
  rw [prop_L_pair_one_n (by omega) (by norm_num [r]) (by norm_num [r])
    (by norm_num [w]) (by norm_num [w])]
  norm_num [r, w]

/-! ### 2. Lemma `\ref{LEM}` and Cyclic Identity `\ref{QA}` -/

/-- **Lemma `\ref{LEM}` (1)**: For $n \ge 3$,
$p_{k_1} q_{k_2} - p_{k_2} q_{k_1} = \frac{3(n+8)}{(n-1)^2 (n-2)} (k_1 - k_2) G(k_1, k_2)$. -/
theorem lemma_LEM_det {n : ℕ} (hn : 3 ≤ n) (k₁ k₂ : ℕ) :
    polyP n k₁ * polyQ n k₂ - polyP n k₂ * polyQ n k₁ =
      (3 * ((n : ℝ) + 8) / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) *
        ((k₁ : ℝ) - (k₂ : ℝ)) * polyG n k₁ k₂ := by
  simp only [polyP_def, polyQ_def, polyG_def]
  push_cast
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  field_simp [hn1, hn2]
  ring

/-- **Lemma `\ref{LEM}` (2), Equation `\ref{QA}`**: The cyclic $3$-term identity
$\sum_{i=1}^3 k_i (n + 2 - 3 k_i) (k_{i+1} - k_{i+2}) G(k_{i+1}, k_{i+2}) = 0$. -/
theorem lemma_LEM_cyclic (n k₁ k₂ k₃ : ℕ) :
    (k₁ : ℝ) * ((n : ℝ) + 2 - 3 * k₁) * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃ +
    (k₂ : ℝ) * ((n : ℝ) + 2 - 3 * k₂) * ((k₃ : ℝ) - k₁) * polyG n k₃ k₁ +
    (k₃ : ℝ) * ((n : ℝ) + 2 - 3 * k₃) * ((k₁ : ℝ) - k₂) * polyG n k₁ k₂ = 0 := by
  rw [polyG_def, polyG_def, polyG_def]
  push_cast
  ring

private lemma polyG_pos_of_le_third {n a b : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha : (a : ℝ) ≤ ((n : ℝ) + 2) / 3) (hb : (b : ℝ) ≤ ((n : ℝ) + 2) / 3) :
    0 < polyG n a b := by
  rw [polyG_def]
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h1 : 0 ≤ (n : ℝ) + 2 - 3 * (a : ℝ) := by linarith
  have h2 : 0 ≤ (n : ℝ) + 2 - 3 * (b : ℝ) := by linarith
  suffices h : (0 : ℝ) < (((n : ℤ) + 2 - 3 * a) * ((n : ℤ) + 2 - 3 * b) +
      6 * (a - 1) * (b - 1) + 2 * (n - 1) : ℤ) by exact_mod_cast h
  push_cast
  nlinarith

private lemma polyG_pos_of_ge_third {n a b : ℕ} (hn : 3 ≤ n)
    (ha : ((n : ℝ) + 2) / 3 ≤ (a : ℝ)) (hb : ((n : ℝ) + 2) / 3 ≤ (b : ℝ)) :
    0 < polyG n a b := by
  rw [polyG_def]
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h1 : (n : ℝ) + 2 - 3 * (a : ℝ) ≤ 0 := by linarith
  have h2 : (n : ℝ) + 2 - 3 * (b : ℝ) ≤ 0 := by linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  suffices h : (0 : ℝ) < (((n : ℤ) + 2 - 3 * a) * ((n : ℤ) + 2 - 3 * b) +
      6 * (a - 1) * (b - 1) + 2 * (n - 1) : ℤ) by exact_mod_cast h
  push_cast
  nlinarith

private lemma lemma_LEM_pair_bounds {n a b : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (hab : a < b)
    (hG : polyG n a b ≤ 0) :
    (a : ℝ) < ((n : ℝ) + 2) / 3 ∧ ((n : ℝ) + 2) / 3 < (b : ℝ) ∧
      0 < polyP n a ∧ polyP n b < 0 := by
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hb1 : 1 ≤ b := by omega
  have ha_lt : (a : ℝ) < ((n : ℝ) + 2) / 3 := by
    by_contra hge
    push Not at hge
    linarith [polyG_pos_of_ge_third hn hge (hge.trans hab'.le)]
  have hb_gt : ((n : ℝ) + 2) / 3 < (b : ℝ) := by
    by_contra hle
    push Not at hle
    linarith [polyG_pos_of_le_third hn ha1 hb1 (hab'.le.trans hle) hle]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hp_a : 0 < polyP n a := by
    rw [polyP_def]
    refine mul_pos hapos ?_
    rw [sub_pos, div_lt_one hn1]
    linarith
  have hp_b : polyP n b < 0 := by
    rw [polyP_def]
    refine mul_neg_of_pos_of_neg hbpos ?_
    rw [sub_neg, one_lt_div hn1]
    linarith
  exact ⟨ha_lt, hb_gt, hp_a, hp_b⟩

/-- **Lemma `\ref{LEM}` (3)**: If $n \ge 3$, $1 \le k_1 < k_2 < k_3 < k_4 \le n$, and
$G(k_2, k_3) \le 0$, then:
(a) $k_2 < \frac{n+2}{3}$ and $k_3 > \frac{n+2}{3}$,
(b) $p_{k_2} > 0$ and $p_{k_3} < 0$, and
(c) $G(k_1, k_2) > 0$ and $G(k_3, k_4) > 0$. -/
theorem lemma_LEM_ineq {n k₁ k₂ k₃ k₄ : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k₁)
    (h12 : k₁ < k₂) (h23 : k₂ < k₃) (h34 : k₃ < k₄) (hk4 : k₄ ≤ n)
    (hG23 : polyG n k₂ k₃ ≤ 0) :
    ((k₂ : ℝ) < ((n : ℝ) + 2) / 3 ∧ ((n : ℝ) + 2) / 3 < (k₃ : ℝ)) ∧
    (0 < polyP n k₂ ∧ polyP n k₃ < 0) ∧
    (0 < polyG n k₁ k₂ ∧ 0 < polyG n k₃ k₄) := by
  have _ := hk4
  obtain ⟨hk2_lt, hk3_gt, hp2, hp3⟩ := lemma_LEM_pair_bounds hn (by omega) h23 hG23
  have h12' : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr h12
  have h34' : (k₃ : ℝ) < (k₄ : ℝ) := Nat.cast_lt.mpr h34
  have hG12 : 0 < polyG n k₁ k₂ :=
    polyG_pos_of_le_third hn hk1 (by omega) (h12'.le.trans hk2_lt.le) hk2_lt.le
  have hG34 : 0 < polyG n k₃ k₄ :=
    polyG_pos_of_ge_third hn hk3_gt.le (hk3_gt.le.trans h34'.le)
  exact ⟨⟨hk2_lt, hk3_gt⟩, ⟨hp2, hp3⟩, ⟨hG12, hG34⟩⟩

/-! ### 3. Euclidean $7$-Design Classification: Proposition `\ref{HHA}` and `\ref{Q}` -/

/-- **Equations `\ref{DB}` and `\ref{DBDB}`**: For $n \ge 3$ and positive radii/weights,
$(\mathcal{X}(J), w)$ is a Euclidean $7$-design if and only if
$\sum_{k \in J} u_k r_k^4 p_k = 0$, $\sum_{k \in J} u_k r_k^6 q_k = 0$, and
$\sum_{k \in J} u_k r_k^6 p_k = 0$, where $u_k = w_k \frac{2^{k+1}}{k^3} \binom{n-1}{k-1}$. -/
theorem isEuclideanDesign_hyperoctUnion_seven_iff {n : ℕ} (hn : 3 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k) :
    IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 7 ↔
      (∑ k ∈ J, orbitCoeffU n w k * r k ^ 4 * polyP n k = 0) ∧
      (∑ k ∈ J, orbitCoeffU n w k * r k ^ 6 * polyQ n k = 0) ∧
      (∑ k ∈ J, orbitCoeffU n w k * r k ^ 6 * polyP n k = 0) := by
  let g₂ : StrictMonoEmb n 2 :=
    ⟨![⟨0, by omega⟩, ⟨1, by omega⟩], by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]⟩
  let g₃ : StrictMonoEmb n 3 :=
    ⟨![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]⟩
  have h3 := (isEuclideanDesign_iff_harmonic_moment (by omega)
    (hyperoctUnion n J r) (orbitWeight n J r w) 3).mp
    (prop_BBBB_three_design (by omega) hJ hr hw)
  rw [isEuclideanDesign_iff_harmonic_moment (by omega)]
  refine ⟨fun ⟨_, _, hmom⟩ ↦ ?_, fun ⟨heq1, heq2, heq3⟩ ↦
    ⟨h3.1, h3.2.1, fun s₁ s hs₁ hs hst f hf ↦ ?_⟩⟩
  · have h4_0 := hmom 0 4 (by omega) (by omega) (by omega)
      (embedMonotone polyF42 g₂) (embedMonotone_polyF42_mem_harmonicSubmodule g₂)
    have h6_0 := hmom 0 6 (by omega) (by omega) (by omega)
      (embedMonotone polyF63 g₃) (embedMonotone_polyF63_mem_harmonicSubmodule g₃)
    have h4_1 := hmom 1 4 (by omega) (by omega) (by omega)
      (embedMonotone polyF42 g₂) (embedMonotone_polyF42_mem_harmonicSubmodule g₂)
    have hs4_0 := sum_hyperoctUnion_polyF42 (by omega) hJ hr (w := w) g₂ (s₁ := 0)
    have hs6_0 := sum_hyperoctUnion_polyF63 hn hJ hr (w := w) g₃ (s₂ := 0)
    have hs4_1 := sum_hyperoctUnion_polyF42 (by omega) hJ hr (w := w) g₂ (s₁ := 1)
    simp only [mul_zero, pow_zero, mul_one, zero_add] at h4_0 h6_0 hs4_0 hs6_0
    rw [hs4_0] at h4_0
    rw [hs6_0] at h6_0
    rw [hs4_1] at h4_1
    have hconv1 : (∑ k ∈ J, orbitCoeffU n w k * r k ^ 4 * polyP n k) =
        ∑ k ∈ J, w k * (r k ^ 4 / (k : ℝ) ^ 2) *
          (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
            (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := (hJ k hk).1; omega)).ne'
      rw [orbitCoeffU_def, polyP_def]
      field_simp [hkpos]
    have hconv3 : (∑ k ∈ J, orbitCoeffU n w k * r k ^ 6 * polyP n k) =
        ∑ k ∈ J, w k * (r k ^ (2 * 1 + 4) / (k : ℝ) ^ 2) *
          (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
            (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := (hJ k hk).1; omega)).ne'
      rw [orbitCoeffU_def, polyP_def]
      field_simp [hkpos]
      ring
    exact ⟨hconv1.trans h4_0, h6_0, hconv3.trans h4_1⟩
  · have hconv1 : (∑ k ∈ J, w k * (r k ^ 4 / (k : ℝ) ^ 2) *
        (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
          (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1)))) = 0 := by
      rw [← heq1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := (hJ k hk).1; omega)).ne'
      rw [orbitCoeffU_def, polyP_def]
      field_simp [hkpos]
    rcases Nat.even_or_odd s with heven | hodd
    · have hs_le7 : s ≤ 7 := by omega
      interval_cases s
      · rcases heven with ⟨m, hm⟩; omega
      · rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := s₁) (w := w) hJ hr
          (mem_harmonicSubmodule_iff.mp hf).1]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [sum_genHyperoctahedron_harmonic_two (by omega) (hJ k hk).1 (hJ k hk).2 hf, mul_zero]
      · rcases heven with ⟨m, hm⟩; omega
      · rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := s₁) (w := w) hJ hr
          (mem_harmonicSubmodule_iff.mp hf).1]
        have hred : ∀ k ∈ J,
            w k * r k ^ (2 * s₁) * (r k / Real.sqrt k) ^ 4 *
              ∑ y ∈ genHyperoctahedron n k, evalVec f y =
            ((∑ i : Fin n, f.coeff (Finsupp.single i 4)) / 2) *
              (w k * r k ^ (2 * s₁) * (r k / Real.sqrt k) ^ 4 *
                ∑ y ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF42 g₂) y) := by
          intro k _
          rw [sum_genHyperoctahedron_harmonic_four (by omega) hf]
          ring
        rw [Finset.sum_congr rfl hred, ← Finset.mul_sum]
        have hhom4 : (embedMonotone polyF42 g₂).IsHomogeneous 4 :=
          (mem_harmonicSubmodule_iff.mp (embedMonotone_polyF42_mem_harmonicSubmodule g₂)).1
        have hsum4 := sum_hyperoctUnion_orbitWeight_hom (s₁ := s₁) (w := w) hJ hr hhom4
        have hsum4' := sum_hyperoctUnion_polyF42 (s₁ := s₁) (w := w) (by omega) hJ hr g₂
        rw [← hsum4, hsum4']
        have hs1_le : s₁ ≤ 1 := by omega
        interval_cases s₁
        · simp only [mul_zero, zero_add] at hconv1 ⊢
          rw [hconv1, mul_zero]
        · have hconv3 : (∑ k ∈ J, w k * (r k ^ (2 * 1 + 4) / (k : ℝ) ^ 2) *
              (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
                (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1)))) = 0 := by
            rw [← heq3]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkpos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := (hJ k hk).1; omega)).ne'
            rw [orbitCoeffU_def, polyP_def]
            field_simp [hkpos]
            ring
          rw [hconv3, mul_zero]
      · rcases heven with ⟨m, hm⟩; omega
      · have hs1_0 : s₁ = 0 := by omega
        subst hs1_0
        rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := 0) (w := w) hJ hr
          (mem_harmonicSubmodule_iff.mp hf).1]
        simp only [mul_zero, pow_zero, mul_one]
        have hred : ∀ k ∈ J,
            w k * (r k / Real.sqrt k) ^ 6 * ∑ y ∈ genHyperoctahedron n k, evalVec f y =
            ((∑ i : Fin n, f.coeff (Finsupp.single i 6)) / 6) *
              (w k * (r k / Real.sqrt k) ^ 6 *
                ∑ y ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF63 g₃) y) := by
          intro k _
          rw [sum_genHyperoctahedron_harmonic_six hn hf]
          ring
        rw [Finset.sum_congr rfl hred, ← Finset.mul_sum]
        have hhom6 : (embedMonotone polyF63 g₃).IsHomogeneous 6 :=
          (mem_harmonicSubmodule_iff.mp (embedMonotone_polyF63_mem_harmonicSubmodule g₃)).1
        have hsum6 := sum_hyperoctUnion_orbitWeight_hom (s₁ := 0) (w := w) hJ hr hhom6
        simp only [mul_zero, pow_zero, mul_one] at hsum6
        have hsum6' := sum_hyperoctUnion_polyF63 (s₂ := 0) (w := w) hn hJ hr g₃
        simp only [mul_zero, pow_zero, mul_one, zero_add] at hsum6'
        rw [← hsum6, hsum6', heq2, mul_zero]
      · rcases heven with ⟨m, hm⟩; omega
    · rw [sum_hyperoctUnion_orbitWeight_hom (s₁ := s₁) (w := w) hJ hr
        (mem_harmonicSubmodule_iff.mp hf).1]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [sum_genHyperoctahedron_of_odd_deg (Nat.odd_iff.mp hodd)
        (mem_harmonicSubmodule_iff.mp hf).1, mul_zero]

/-- **Proposition `\ref{HHA}` (1)**: For $n \ge 3$ and $|J| = 1$, $(\mathcal{X}(\{k\}), w)$ is
never a Euclidean $7$-design. -/
theorem prop_HHA_card_one {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) {r w : ℕ → ℝ}
    (hr : 0 < r k) (hw : 0 < w k) :
    ¬ IsEuclideanDesign (hyperoctUnion n {k} r) (orbitWeight n {k} r w) 7 := by
  have hJ : ∀ j ∈ ({k} : Finset ℕ), 1 ≤ j ∧ j ≤ n := by
    intro j hj; rw [Finset.mem_singleton.mp hj]; exact ⟨hk1, hkn⟩
  rw [isEuclideanDesign_hyperoctUnion_seven_iff hn hJ
    (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hr) (fun j hj ↦ Finset.mem_singleton.mp hj ▸ hw)]
  simp only [Finset.sum_singleton]
  rintro ⟨hp0, hq0, _⟩
  have hu : 0 < orbitCoeffU n w k := orbitCoeffU_pos hk1 hkn hw
  have hp : polyP n k = 0 := by
    have hmul : orbitCoeffU n w k * r k ^ 4 * polyP n k = 0 := hp0
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hq : polyQ n k = 0 := by
    have hmul : orbitCoeffU n w k * r k ^ 6 * polyQ n k = 0 := hq0
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hkpos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [polyP_def] at hp
  have hpk : (n : ℝ) - 1 = 3 * ((k : ℝ) - 1) := by
    have h1 := (mul_eq_zero.mp hp).resolve_left hkpos
    field_simp [hn1] at h1
    linarith
  rw [polyQ_def] at hq
  field_simp [hn1, hn2] at hq
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hq' : 3 * (((n : ℝ) - 1 - 15 * ((k : ℝ) - 1)) * ((n : ℝ) - 2) +
      ((k : ℝ) - 1) * 30 * ((k : ℝ) - 2)) = 0 := by linarith
  have hfac : -18 * ((k : ℝ) - 1) * ((k : ℝ) + 2) = 0 := by
    calc -18 * ((k : ℝ) - 1) * ((k : ℝ) + 2)
        = 3 * ((3 * ((k : ℝ) - 1) - 15 * ((k : ℝ) - 1)) * (3 * ((k : ℝ) - 1) - 1) +
            ((k : ℝ) - 1) * 30 * (((k : ℝ) - 1) - 1)) := by ring
      _ = 3 * (((n : ℝ) - 1 - 15 * ((k : ℝ) - 1)) * ((n : ℝ) - 2) +
            ((k : ℝ) - 1) * 30 * ((k : ℝ) - 2)) := by
          have hn2' : (n : ℝ) - 2 = 3 * ((k : ℝ) - 1) - 1 := by linarith
          have hk2' : (k : ℝ) - 2 = ((k : ℝ) - 1) - 1 := by ring
          rw [hpk, hn2', hk2']
      _ = 0 := hq'
  nlinarith

/-- **Proposition `\ref{HHA}` (2)**: For $n \ge 3$ and $J = \{k_1, k_2\}$ ($1 \le k_1 < k_2 \le n$),
there exists a positive weight function $w$ for which $(\mathcal{X}(J), w)$ is a Euclidean
$7$-design if and only if $r_{k_1} = r_{k_2}$ and $G(k_1, k_2) = 0$. -/
theorem prop_HHA_card_two {n k₁ k₂ : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k₁) (h12 : k₁ < k₂)
    (hk2 : k₂ ≤ n) {r : ℕ → ℝ} (hr1 : 0 < r k₁) (hr2 : 0 < r k₂) :
    (∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧
      IsEuclideanDesign (hyperoctUnion n {k₁, k₂} r) (orbitWeight n {k₁, k₂} r w) 7) ↔
    r k₁ = r k₂ ∧ polyG n k₁ k₂ = 0 := by
  have hne : k₁ ≠ k₂ := by omega
  have hJ : ∀ k ∈ ({k₁, k₂} : Finset ℕ), 1 ≤ k ∧ k ≤ n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> omega
  have hr : ∀ k ∈ ({k₁, k₂} : Finset ℕ), 0 < r k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw1, hw2, hdes⟩
    have hw : ∀ k ∈ ({k₁, k₂} : Finset ℕ), 0 < w k := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff hn hJ hr hw,
      Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne] at hdes
    obtain ⟨heq1, heq2, heq3⟩ := hdes
    have hu1 : 0 < orbitCoeffU n w k₁ := orbitCoeffU_pos hk1 (by omega) hw1
    have hu2 : 0 < orbitCoeffU n w k₂ := orbitCoeffU_pos (by omega) hk2 hw2
    have hp2_ne : polyP n k₂ ≠ 0 := by
      intro hp2
      rw [hp2, mul_zero, add_zero] at heq1
      have hp1 : polyP n k₁ = 0 := (mul_eq_zero.mp heq1).resolve_left (by positivity)
      rw [polyP_def] at hp1 hp2
      have h1 := (mul_eq_zero.mp hp1).resolve_left (Nat.cast_pos.mpr (by omega)).ne'
      have h2 := (mul_eq_zero.mp hp2).resolve_left (Nat.cast_pos.mpr (by omega)).ne'
      field_simp [hn1] at h1 h2
      have hnat1 : n + 2 = 3 * k₁ := by exact_mod_cast (by linarith : (n : ℝ) + 2 = 3 * (k₁ : ℝ))
      have hnat2 : n + 2 = 3 * k₂ := by exact_mod_cast (by linarith : (n : ℝ) + 2 = 3 * (k₂ : ℝ))
      omega
    have hdiff : orbitCoeffU n w k₂ * r k₂ ^ 4 * (r k₂ ^ 2 - r k₁ ^ 2) * polyP n k₂ = 0 := by
      linear_combination heq3 - r k₁ ^ 2 * heq1
    have hsq : r k₂ ^ 2 - r k₁ ^ 2 = 0 := by
      have h1 := (mul_eq_zero.mp hdiff).resolve_right hp2_ne
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hreq : r k₁ = r k₂ := by nlinarith
    rw [hreq] at heq1 heq2 heq3
    have hp_lin : orbitCoeffU n w k₁ * polyP n k₁ + orbitCoeffU n w k₂ * polyP n k₂ = 0 :=
      mul_left_cancel₀ (by positivity : r k₂ ^ 4 ≠ 0) (by linear_combination heq1)
    have hq_lin : orbitCoeffU n w k₁ * polyQ n k₁ + orbitCoeffU n w k₂ * polyQ n k₂ = 0 :=
      mul_left_cancel₀ (by positivity : r k₂ ^ 6 ≠ 0) (by linear_combination heq2)
    have hdet0 : orbitCoeffU n w k₁ *
        (polyP n k₁ * polyQ n k₂ - polyP n k₂ * polyQ n k₁) = 0 := by
      linear_combination polyQ n k₂ * hp_lin - polyP n k₂ * hq_lin
    have hdet0' : polyP n k₁ * polyQ n k₂ - polyP n k₂ * polyQ n k₁ = 0 :=
      (mul_eq_zero.mp hdet0).resolve_left hu1.ne'
    rw [lemma_LEM_det hn k₁ k₂] at hdet0'
    have hpref_ne : (3 * ((n : ℝ) + 8) / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))) *
        ((k₁ : ℝ) - (k₂ : ℝ)) ≠ 0 := by
      have hk12 : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr h12
      have hnum : 3 * ((n : ℝ) + 8) ≠ 0 := by
        have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      have hden : ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) ≠ 0 := by positivity
      have hdiv : 3 * ((n : ℝ) + 8) / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) ≠ 0 :=
        div_ne_zero hnum hden
      exact mul_ne_zero hdiv (by linarith)
    exact ⟨hreq, by exact_mod_cast (mul_eq_zero.mp hdet0').resolve_left hpref_ne⟩
  · rintro ⟨hreq, hG0⟩
    obtain ⟨_, _, hp1_pos, hp2_neg⟩ := lemma_LEM_pair_bounds hn hk1 h12 hG0.le
    let u₀₁ := orbitCoeffU n (fun _ ↦ 1) k₁
    let u₀₂ := orbitCoeffU n (fun _ ↦ 1) k₂
    have hu₀₁ : 0 < u₀₁ := orbitCoeffU_pos hk1 (by omega) zero_lt_one
    have hu₀₂ : 0 < u₀₂ := orbitCoeffU_pos (by omega) hk2 zero_lt_one
    let w : ℕ → ℝ := fun k ↦
      if k = k₁ then 1 else (u₀₁ * polyP n k₁) / (u₀₂ * (-polyP n k₂))
    have hw1 : 0 < w k₁ := by simp [w]
    have hw2 : 0 < w k₂ := by
      simp only [w, hne.symm, ↓reduceIte]
      have hneg : 0 < -polyP n k₂ := neg_pos.mpr hp2_neg
      positivity
    refine ⟨w, hw1, hw2, ?_⟩
    have hw : ∀ k ∈ ({k₁, k₂} : Finset ℕ), 0 < w k := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff hn hJ hr hw,
      Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    have hu1_eq : orbitCoeffU n w k₁ = u₀₁ := by
      simp [u₀₁, orbitCoeffU_def, w]
    have hu2_eq : orbitCoeffU n w k₂ = (u₀₁ * polyP n k₁) / (-polyP n k₂) := by
      have hc2 : ((n - 1).choose (k₂ - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hk2 : (k₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      simp only [u₀₂, orbitCoeffU_def, w, hne.symm, ↓reduceIte]
      field_simp [hu₀₂.ne', hp2_neg.ne, hc2, hk2]
    have hp_lin : orbitCoeffU n w k₁ * polyP n k₁ + orbitCoeffU n w k₂ * polyP n k₂ = 0 := by
      rw [hu1_eq, hu2_eq]
      field_simp [hp2_neg.ne]
      ring
    have hdet0 : polyP n k₁ * polyQ n k₂ - polyP n k₂ * polyQ n k₁ = 0 := by
      rw [lemma_LEM_det hn k₁ k₂, hG0, Int.cast_zero, mul_zero]
    have hq_lin : orbitCoeffU n w k₁ * polyQ n k₁ + orbitCoeffU n w k₂ * polyQ n k₂ = 0 := by
      have hmul : (orbitCoeffU n w k₁ * polyQ n k₁ + orbitCoeffU n w k₂ * polyQ n k₂) *
          polyP n k₂ = 0 := by
        linear_combination polyQ n k₂ * hp_lin - orbitCoeffU n w k₁ * hdet0
      exact (mul_eq_zero.mp hmul).resolve_right hp2_neg.ne
    rw [hreq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination r k₂ ^ 4 * hp_lin
    · linear_combination r k₂ ^ 6 * hq_lin
    · linear_combination r k₂ ^ 6 * hp_lin

/-- The weighted cyclic $3$-term relation `\ref{Q}` of Proposition `\ref{HHA}` (3)(c) and
Theorem `\ref{GGA}` (4). -/
noncomputable def eqQ (n k₁ k₂ k₃ : ℕ) (r : ℕ → ℝ) : ℝ :=
  (k₁ : ℝ) * ((n : ℝ) + 2 - 3 * k₁) * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃ / r k₁ ^ 2 +
  (k₂ : ℝ) * ((n : ℝ) + 2 - 3 * k₂) * ((k₃ : ℝ) - k₁) * polyG n k₃ k₁ / r k₂ ^ 2 +
  (k₃ : ℝ) * ((n : ℝ) + 2 - 3 * k₃) * ((k₁ : ℝ) - k₂) * polyG n k₁ k₂ / r k₃ ^ 2

/-- Definitional unfolding of `eqQ`. -/
theorem eqQ_def (n k₁ k₂ k₃ : ℕ) (r : ℕ → ℝ) :
    eqQ n k₁ k₂ k₃ r =
      (k₁ : ℝ) * ((n : ℝ) + 2 - 3 * k₁) * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃ / r k₁ ^ 2 +
      (k₂ : ℝ) * ((n : ℝ) + 2 - 3 * k₂) * ((k₃ : ℝ) - k₁) * polyG n k₃ k₁ / r k₂ ^ 2 +
      (k₃ : ℝ) * ((n : ℝ) + 2 - 3 * k₃) * ((k₁ : ℝ) - k₂) * polyG n k₁ k₂ / r k₃ ^ 2 := rfl

/-- **Proposition `\ref{HHA}` (3)(c)**: For $n \ge 3$ and $J = \{k_1, k_2, k_3\}$
($1 \le k_1 < k_2 < k_3 \le n$) with positive radii $r_{k_1}, r_{k_2}, r_{k_3}$, there exists a
positive weight function $w$ for which $(\mathcal{X}(J), w)$ is a Euclidean $7$-design if and only
if $G(k_1, k_2) > 0$, $G(k_2, k_3) > 0$, $G(k_1, k_3) < 0$, and equation `\ref{Q}` holds. -/
theorem prop_HHA_card_three_R3 {n k₁ k₂ k₃ : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k₁) (h12 : k₁ < k₂)
    (h23 : k₂ < k₃) (hk3 : k₃ ≤ n) {r : ℕ → ℝ} (hr1 : 0 < r k₁) (hr2 : 0 < r k₂)
    (hr3 : 0 < r k₃) :
    (∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧ 0 < w k₃ ∧
      IsEuclideanDesign (hyperoctUnion n {k₁, k₂, k₃} r)
        (orbitWeight n {k₁, k₂, k₃} r w) 7) ↔
    0 < polyG n k₁ k₂ ∧ 0 < polyG n k₂ k₃ ∧ polyG n k₁ k₃ < 0 ∧ eqQ n k₁ k₂ k₃ r = 0 := by
  have hne12 : k₁ ≠ k₂ := by omega
  have hne13 : k₁ ≠ k₃ := by omega
  have hne23 : k₂ ≠ k₃ := by omega
  have hJ : ∀ k ∈ ({k₁, k₂, k₃} : Finset ℕ), 1 ≤ k ∧ k ≤ n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> omega
  have hr : ∀ k ∈ ({k₁, k₂, k₃} : Finset ℕ), 0 < r k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  have hsum3 : ∀ φ : ℕ → ℝ,
      ∑ k ∈ ({k₁, k₂, k₃} : Finset ℕ), φ k = φ k₁ + φ k₂ + φ k₃ := by
    intro φ
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, add_assoc]
  let p₁ := polyP n k₁
  let p₂ := polyP n k₂
  let p₃ := polyP n k₃
  let q₁ := polyQ n k₁
  let q₂ := polyQ n k₂
  let q₃ := polyQ n k₃
  let d₁ := p₂ * q₃ - p₃ * q₂
  let d₂ := p₃ * q₁ - p₁ * q₃
  let d₃ := p₁ * q₂ - p₂ * q₁
  let c : ℝ := 3 * ((n : ℝ) + 8) / (((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2))
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    positivity
  have hd1_eq : d₁ = c * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃ := lemma_LEM_det hn k₂ k₃
  have hd2_eq : d₂ = c * ((k₃ : ℝ) - k₁) * polyG n k₃ k₁ := lemma_LEM_det hn k₃ k₁
  have hd3_eq : d₃ = c * ((k₁ : ℝ) - k₂) * polyG n k₁ k₂ := lemma_LEM_det hn k₁ k₂
  have hQ_equiv :
      p₁ * d₁ / r k₁ ^ 2 + p₂ * d₂ / r k₂ ^ 2 + p₃ * d₃ / r k₃ ^ 2 =
        (c / ((n : ℝ) - 1)) * eqQ n k₁ k₂ k₃ r := by
    rw [hd1_eq, hd2_eq, hd3_eq, eqQ_def]
    have hp1' : p₁ = (k₁ : ℝ) * ((n : ℝ) + 2 - 3 * k₁) / ((n : ℝ) - 1) := by
      dsimp only [p₁]; rw [polyP_def]; field_simp [hn1.ne']; ring
    have hp2' : p₂ = (k₂ : ℝ) * ((n : ℝ) + 2 - 3 * k₂) / ((n : ℝ) - 1) := by
      dsimp only [p₂]; rw [polyP_def]; field_simp [hn1.ne']; ring
    have hp3' : p₃ = (k₃ : ℝ) * ((n : ℝ) + 2 - 3 * k₃) / ((n : ℝ) - 1) := by
      dsimp only [p₃]; rw [polyP_def]; field_simp [hn1.ne']; ring
    rw [hp1', hp2', hp3']
    ring
  have hk12' : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr h12
  have hk23' : (k₂ : ℝ) < (k₃ : ℝ) := Nat.cast_lt.mpr h23
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw1, hw2, hw3, hdes⟩
    have hw : ∀ k ∈ ({k₁, k₂, k₃} : Finset ℕ), 0 < w k := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff hn hJ hr hw,
      hsum3, hsum3, hsum3] at hdes
    obtain ⟨heq1, heq2, heq3⟩ := hdes
    let u₁ := orbitCoeffU n w k₁
    let u₂ := orbitCoeffU n w k₂
    let u₃ := orbitCoeffU n w k₃
    have hu1 : 0 < u₁ := orbitCoeffU_pos hk1 (by omega) hw1
    have hu2 : 0 < u₂ := orbitCoeffU_pos (by omega) (by omega) hw2
    have hu3 : 0 < u₃ := orbitCoeffU_pos (by omega) hk3 hw3
    have hrel12 : u₁ * r k₁ ^ 6 * d₂ - u₂ * r k₂ ^ 6 * d₁ = 0 := by
      dsimp only [u₁, u₂, d₁, d₂, p₁, p₂, p₃, q₁, q₂, q₃]
      linear_combination polyP n k₃ * heq2 - polyQ n k₃ * heq3
    have hrel13 : u₁ * r k₁ ^ 6 * d₃ - u₃ * r k₃ ^ 6 * d₁ = 0 := by
      dsimp only [u₁, u₃, d₁, d₃, p₁, p₂, p₃, q₁, q₂, q₃]
      linear_combination polyQ n k₂ * heq3 - polyP n k₂ * heq2
    have hd1_ne : d₁ ≠ 0 := by
      intro hd10
      have hd20 : d₂ = 0 := by
        rw [hd10, mul_zero, sub_zero] at hrel12
        exact (mul_eq_zero.mp hrel12).resolve_left (by positivity)
      have hd30 : d₃ = 0 := by
        rw [hd10, mul_zero, sub_zero] at hrel13
        exact (mul_eq_zero.mp hrel13).resolve_left (by positivity)
      rw [hd1_eq] at hd10
      rw [hd2_eq, polyG_comm] at hd20
      rw [hd3_eq] at hd30
      have hG23_0 : polyG n k₂ k₃ = 0 := by
        exact_mod_cast (mul_eq_zero.mp hd10).resolve_left (mul_ne_zero hc_pos.ne' (by linarith))
      have hG13_0 : polyG n k₁ k₃ = 0 := by
        exact_mod_cast (mul_eq_zero.mp hd20).resolve_left (mul_ne_zero hc_pos.ne' (by linarith))
      have hG12_0 : polyG n k₁ k₂ = 0 := by
        exact_mod_cast (mul_eq_zero.mp hd30).resolve_left (mul_ne_zero hc_pos.ne' (by linarith))
      obtain ⟨_, _, hp1_pos, _⟩ := lemma_LEM_pair_bounds hn hk1 (by omega : k₁ < k₃) hG13_0.le
      obtain ⟨_, _, _, hp2_neg⟩ := lemma_LEM_pair_bounds hn hk1 h12 hG12_0.le
      have hk1_lt : (k₁ : ℝ) < ((n : ℝ) + 2) / 3 :=
        (lemma_LEM_pair_bounds hn hk1 (by omega : k₁ < k₃) hG13_0.le).1
      have hk2_lt : (k₂ : ℝ) < ((n : ℝ) + 2) / 3 :=
        (lemma_LEM_pair_bounds hn (by omega) h23 hG23_0.le).1
      have hG12_pos := polyG_pos_of_le_third hn hk1 (by omega) hk1_lt.le hk2_lt.le
      linarith
    have hQ0 : eqQ n k₁ k₂ k₃ r = 0 := by
      have hlin : d₁ * (u₁ * r k₁ ^ 4 * p₁ + u₂ * r k₂ ^ 4 * p₂ + u₃ * r k₃ ^ 4 * p₃) +
          p₂ / r k₂ ^ 2 * (u₁ * r k₁ ^ 6 * d₂ - u₂ * r k₂ ^ 6 * d₁) +
          p₃ / r k₃ ^ 2 * (u₁ * r k₁ ^ 6 * d₃ - u₃ * r k₃ ^ 6 * d₁) =
          u₁ * r k₁ ^ 6 *
            (p₁ * d₁ / r k₁ ^ 2 + p₂ * d₂ / r k₂ ^ 2 + p₃ * d₃ / r k₃ ^ 2) := by
        dsimp only [u₁, u₂, u₃, d₁, d₂, d₃, p₁, p₂, p₃, q₁, q₂, q₃]
        field_simp [hr1.ne', hr2.ne', hr3.ne']
        ring
      have hzero : u₁ * r k₁ ^ 6 *
          (p₁ * d₁ / r k₁ ^ 2 + p₂ * d₂ / r k₂ ^ 2 + p₃ * d₃ / r k₃ ^ 2) = 0 := by
        rw [← hlin, heq1, hrel12, hrel13]
        ring
      rw [hQ_equiv] at hzero
      have h1 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hprod2 : (polyG n k₁ k₃ : ℝ) * (polyG n k₂ k₃ : ℝ) < 0 := by
      have hpos : 0 < (u₂ * r k₂ ^ 6) / (u₁ * r k₁ ^ 6) := by positivity
      have heq_u2 : (u₂ * r k₂ ^ 6) / (u₁ * r k₁ ^ 6) = d₂ / d₁ := by
        field_simp [hu1.ne', hr1.ne', hd1_ne]
        linarith
      rw [heq_u2, hd2_eq, hd1_eq, polyG_comm n k₃ k₁] at hpos
      have h1 : c * ((k₃ : ℝ) - k₁) * polyG n k₁ k₃ / (c * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃) =
          (((k₃ : ℝ) - k₁) / ((k₂ : ℝ) - k₃)) *
            ((polyG n k₁ k₃ : ℝ) / (polyG n k₂ k₃ : ℝ)) := by
        field_simp [hc_pos.ne', (show (k₂ : ℝ) - k₃ ≠ 0 by linarith)]
      rw [h1] at hpos
      have hrat_neg : ((k₃ : ℝ) - k₁) / ((k₂ : ℝ) - k₃) < 0 :=
        div_neg_of_pos_of_neg (by linarith) (by linarith)
      have hdiv_neg : (polyG n k₁ k₃ : ℝ) / (polyG n k₂ k₃ : ℝ) < 0 := by
        by_contra hge
        push Not at hge
        linarith [mul_nonpos_of_nonpos_of_nonneg hrat_neg.le hge]
      rcases div_neg_iff.mp hdiv_neg with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact mul_neg_of_pos_of_neg h1' h2'
      · exact mul_neg_of_neg_of_pos h1' h2'
    have hprod3 : (polyG n k₁ k₂ : ℝ) * (polyG n k₂ k₃ : ℝ) > 0 := by
      have hpos : 0 < (u₃ * r k₃ ^ 6) / (u₁ * r k₁ ^ 6) := by positivity
      have heq_u3 : (u₃ * r k₃ ^ 6) / (u₁ * r k₁ ^ 6) = d₃ / d₁ := by
        field_simp [hu1.ne', hr1.ne', hd1_ne]
        linarith
      rw [heq_u3, hd3_eq, hd1_eq] at hpos
      have h1 : (c * ((k₁ : ℝ) - k₂) * polyG n k₁ k₂) /
          (c * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃) =
          (((k₁ : ℝ) - k₂) / ((k₂ : ℝ) - k₃)) *
            ((polyG n k₁ k₂ : ℝ) / (polyG n k₂ k₃ : ℝ)) := by
        field_simp [hc_pos.ne', (show (k₂ : ℝ) - k₃ ≠ 0 by linarith)]
      rw [h1] at hpos
      have hrat_pos : 0 < ((k₁ : ℝ) - k₂) / ((k₂ : ℝ) - k₃) :=
        div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hdiv_pos : 0 < (polyG n k₁ k₂ : ℝ) / (polyG n k₂ k₃ : ℝ) := by
        by_contra hle
        push Not at hle
        have hprod_nonpos :
            ((k₁ : ℝ) - k₂) / ((k₂ : ℝ) - k₃) *
              ((polyG n k₁ k₂ : ℝ) / (polyG n k₂ k₃ : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hrat_pos.le hle
        linarith
      rcases div_pos_iff.mp hdiv_pos with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact mul_pos h1' h2'
      · exfalso
        have h2'' : polyG n k₂ k₃ ≤ 0 := Int.cast_nonpos.mp h2'.le
        have hk2_lt := (lemma_LEM_pair_bounds hn (by omega) h23 h2'').1
        have hk1_lt : (k₁ : ℝ) < ((n : ℝ) + 2) / 3 := by linarith
        have hG12_pos : (0 : ℝ) < polyG n k₁ k₂ :=
          Int.cast_pos.mpr (polyG_pos_of_le_third hn hk1 (by omega) hk1_lt.le hk2_lt.le)
        linarith
    have hG23_pos : 0 < polyG n k₂ k₃ := by
      by_contra hle
      push Not at hle
      have hk1_lt : (k₁ : ℝ) < ((n : ℝ) + 2) / 3 := by
        linarith [(lemma_LEM_pair_bounds hn (by omega) h23 hle).1]
      have hk2_lt := (lemma_LEM_pair_bounds hn (by omega) h23 hle).1
      have hG12_pos : (0 : ℝ) < polyG n k₁ k₂ :=
        Int.cast_pos.mpr (polyG_pos_of_le_third hn hk1 (by omega) hk1_lt.le hk2_lt.le)
      have hle' : (polyG n k₂ k₃ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
      have hprod_le : (polyG n k₁ k₂ : ℝ) * (polyG n k₂ k₃ : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hG12_pos.le hle'
      linarith
    have hG23_pos' : (0 : ℝ) < polyG n k₂ k₃ := Int.cast_pos.mpr hG23_pos
    have hG12_pos : 0 < polyG n k₁ k₂ :=
      Int.cast_pos.mp (pos_of_mul_pos_left hprod3 hG23_pos'.le)
    have hG13_neg : polyG n k₁ k₃ < 0 :=
      Int.cast_lt_zero.mp (neg_of_mul_neg_left hprod2 hG23_pos'.le)
    exact ⟨hG12_pos, hG23_pos, hG13_neg, hQ0⟩
  · rintro ⟨hG12, hG23, hG13, hQ0⟩
    have hd1_neg : d₁ < 0 := by
      rw [hd1_eq]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos (by linarith))
        (Int.cast_pos.mpr hG23)
    have hd2_neg : d₂ < 0 := by
      rw [hd2_eq, polyG_comm]
      exact mul_neg_of_pos_of_neg (mul_pos hc_pos (by linarith)) (by exact_mod_cast hG13)
    have hd3_neg : d₃ < 0 := by
      rw [hd3_eq]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos (by linarith))
        (Int.cast_pos.mpr hG12)
    let u₀₁ := orbitCoeffU n (fun _ ↦ 1) k₁
    let u₀₂ := orbitCoeffU n (fun _ ↦ 1) k₂
    let u₀₃ := orbitCoeffU n (fun _ ↦ 1) k₃
    have hu₀₁ : 0 < u₀₁ := orbitCoeffU_pos hk1 (by omega) zero_lt_one
    have hu₀₂ : 0 < u₀₂ := orbitCoeffU_pos (by omega) (by omega) zero_lt_one
    have hu₀₃ : 0 < u₀₃ := orbitCoeffU_pos (by omega) hk3 zero_lt_one
    let w : ℕ → ℝ := fun k ↦
      if k = k₁ then 1
      else if k = k₂ then (d₂ / d₁) * (r k₁ ^ 6 / r k₂ ^ 6) * (u₀₁ / u₀₂)
      else (d₃ / d₁) * (r k₁ ^ 6 / r k₃ ^ 6) * (u₀₁ / u₀₃)
    have hw1 : 0 < w k₁ := by simp [w]
    have hw2 : 0 < w k₂ := by
      simp only [w, hne12.symm, ↓reduceIte]
      have hdiv : 0 < d₂ / d₁ := div_pos_of_neg_of_neg hd2_neg hd1_neg
      positivity
    have hw3 : 0 < w k₃ := by
      simp only [w, hne13.symm, hne23.symm, ↓reduceIte]
      have hdiv : 0 < d₃ / d₁ := div_pos_of_neg_of_neg hd3_neg hd1_neg
      positivity
    refine ⟨w, hw1, hw2, hw3, ?_⟩
    have hw : ∀ k ∈ ({k₁, k₂, k₃} : Finset ℕ), 0 < w k := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff hn hJ hr hw, hsum3, hsum3, hsum3]
    have hu1_eq : orbitCoeffU n w k₁ = u₀₁ := by simp [u₀₁, orbitCoeffU_def, w]
    have hu2_eq : orbitCoeffU n w k₂ = (d₂ / d₁) * (r k₁ ^ 6 / r k₂ ^ 6) * u₀₁ := by
      have hc2 : ((n - 1).choose (k₂ - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hk2 : (k₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      simp only [u₀₂, orbitCoeffU_def, w, hne12.symm, ↓reduceIte]
      field_simp [hu₀₂.ne', hd1_neg.ne, hc2, hk2]
    have hu3_eq : orbitCoeffU n w k₃ = (d₃ / d₁) * (r k₁ ^ 6 / r k₃ ^ 6) * u₀₁ := by
      have hc3 : ((n - 1).choose (k₃ - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hk3' : (k₃ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      simp only [u₀₃, orbitCoeffU_def, w, hne13.symm, hne23.symm, ↓reduceIte]
      field_simp [hu₀₃.ne', hd1_neg.ne, hc3, hk3']
    change orbitCoeffU n w k₁ * r k₁ ^ 4 * p₁ + orbitCoeffU n w k₂ * r k₂ ^ 4 * p₂ +
        orbitCoeffU n w k₃ * r k₃ ^ 4 * p₃ = 0 ∧
      orbitCoeffU n w k₁ * r k₁ ^ 6 * q₁ + orbitCoeffU n w k₂ * r k₂ ^ 6 * q₂ +
        orbitCoeffU n w k₃ * r k₃ ^ 6 * q₃ = 0 ∧
      orbitCoeffU n w k₁ * r k₁ ^ 6 * p₁ + orbitCoeffU n w k₂ * r k₂ ^ 6 * p₂ +
        orbitCoeffU n w k₃ * r k₃ ^ 6 * p₃ = 0
    rw [hu1_eq, hu2_eq, hu3_eq]
    have hQ' : p₁ * d₁ / r k₁ ^ 2 + p₂ * d₂ / r k₂ ^ 2 + p₃ * d₃ / r k₃ ^ 2 = 0 := by
      rw [hQ_equiv, hQ0, mul_zero]
    have hQ'' : p₁ * d₁ * r k₂ ^ 2 * r k₃ ^ 2 + p₂ * d₂ * r k₁ ^ 2 * r k₃ ^ 2 +
        p₃ * d₃ * r k₁ ^ 2 * r k₂ ^ 2 = 0 := by
      have hmul := congrArg (· * (r k₁ ^ 2 * r k₂ ^ 2 * r k₃ ^ 2)) hQ'
      simp only [zero_mul] at hmul
      convert hmul using 1
      field_simp [hr1.ne', hr2.ne', hr3.ne']
    have hqd : q₁ * d₁ + q₂ * d₂ + q₃ * d₃ = 0 := by
      dsimp only [d₁, d₂, d₃]
      ring
    have hpd : p₁ * d₁ + p₂ * d₂ + p₃ * d₃ = 0 := by
      dsimp only [d₁, d₂, d₃]
      ring
    refine ⟨?_, ?_, ?_⟩
    · have hstep : u₀₁ * r k₁ ^ 4 * p₁ +
          d₂ / d₁ * (r k₁ ^ 6 / r k₂ ^ 6) * u₀₁ * r k₂ ^ 4 * p₂ +
          d₃ / d₁ * (r k₁ ^ 6 / r k₃ ^ 6) * u₀₁ * r k₃ ^ 4 * p₃ =
          (u₀₁ * r k₁ ^ 6 / (d₁ * r k₁ ^ 2 * r k₂ ^ 2 * r k₃ ^ 2)) *
            (p₁ * d₁ * r k₂ ^ 2 * r k₃ ^ 2 + p₂ * d₂ * r k₁ ^ 2 * r k₃ ^ 2 +
              p₃ * d₃ * r k₁ ^ 2 * r k₂ ^ 2) := by
        field_simp [hd1_neg.ne, hr1.ne', hr2.ne', hr3.ne']
      rw [hstep, hQ'', mul_zero]
    · have hfac : u₀₁ * r k₁ ^ 6 * q₁ +
          d₂ / d₁ * (r k₁ ^ 6 / r k₂ ^ 6) * u₀₁ * r k₂ ^ 6 * q₂ +
          d₃ / d₁ * (r k₁ ^ 6 / r k₃ ^ 6) * u₀₁ * r k₃ ^ 6 * q₃ =
          (u₀₁ * r k₁ ^ 6 / d₁) * (q₁ * d₁ + q₂ * d₂ + q₃ * d₃) := by
        field_simp [hd1_neg.ne, hr2.ne', hr3.ne']
      rw [hfac, hqd, mul_zero]
    · have hfac : u₀₁ * r k₁ ^ 6 * p₁ +
          d₂ / d₁ * (r k₁ ^ 6 / r k₂ ^ 6) * u₀₁ * r k₂ ^ 6 * p₂ +
          d₃ / d₁ * (r k₁ ^ 6 / r k₃ ^ 6) * u₀₁ * r k₃ ^ 6 * p₃ =
          (u₀₁ * r k₁ ^ 6 / d₁) * (p₁ * d₁ + p₂ * d₂ + p₃ * d₃) := by
        field_simp [hd1_neg.ne, hr2.ne', hr3.ne']
      rw [hfac, hpd, mul_zero]

/-- **Proposition `\ref{HHA}` (3)(a)**: For $n \ge 3$ and $J = \{k_1, k_2, k_3\}$
($1 \le k_1 < k_2 < k_3 \le n$) with equal radii $r_{k_1} = r_{k_2} = r_{k_3} > 0$ ($|R| = 1$),
there exists a positive weight function $w$ for which $(\mathcal{X}(J), w)$ is a Euclidean
$7$-design if and only if $G(k_1, k_2) > 0$, $G(k_2, k_3) > 0$, and $G(k_1, k_3) < 0$. -/
theorem prop_HHA_card_three_R1 {n k₁ k₂ k₃ : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k₁) (h12 : k₁ < k₂)
    (h23 : k₂ < k₃) (hk3 : k₃ ≤ n) {r : ℕ → ℝ} (hr1 : 0 < r k₁) (hr12 : r k₁ = r k₂)
    (hr23 : r k₂ = r k₃) :
    (∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧ 0 < w k₃ ∧
      IsEuclideanDesign (hyperoctUnion n {k₁, k₂, k₃} r)
        (orbitWeight n {k₁, k₂, k₃} r w) 7) ↔
    0 < polyG n k₁ k₂ ∧ 0 < polyG n k₂ k₃ ∧ polyG n k₁ k₃ < 0 := by
  have hr2 : 0 < r k₂ := hr12 ▸ hr1
  have hr3 : 0 < r k₃ := hr23 ▸ hr2
  rw [prop_HHA_card_three_R3 hn hk1 h12 h23 hk3 hr1 hr2 hr3]
  have hQ0 : eqQ n k₁ k₂ k₃ r = 0 := by
    rw [eqQ_def, ← hr23, ← hr12]
    have hcyc := lemma_LEM_cyclic n k₁ k₂ k₃
    field_simp [hr1.ne']
    rw [mul_zero]
    linarith
  simp [hQ0]

/-- **Proposition `\ref{HHA}` (3)(b)**: For $n \ge 3$ and $J = \{k_1, k_2, k_3\}$
($1 \le k_1 < k_2 < k_3 \le n$) with two distinct radii ($\#\{r_{k_1}, r_{k_2}, r_{k_3}\} = 2$),
there exists a positive weight function $w$ for which $(\mathcal{X}(J), w)$ is a Euclidean
$7$-design if and only if $n \equiv 1 \pmod 3$, $k_2 = (n + 2) / 3$, $r_{k_1} = r_{k_3}$, and
$G(k_1, k_3) < 0$. -/
theorem prop_HHA_card_three_R2 {n k₁ k₂ k₃ : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k₁) (h12 : k₁ < k₂)
    (h23 : k₂ < k₃) (hk3 : k₃ ≤ n) {r : ℕ → ℝ} (hr1 : 0 < r k₁) (hr2 : 0 < r k₂)
    (hr3 : 0 < r k₃) (hR2 : ({r k₁, r k₂, r k₃} : Finset ℝ).card = 2) :
    (∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧ 0 < w k₃ ∧
      IsEuclideanDesign (hyperoctUnion n {k₁, k₂, k₃} r)
        (orbitWeight n {k₁, k₂, k₃} r w) 7) ↔
    n % 3 = 1 ∧ k₂ = (n + 2) / 3 ∧ r k₁ = r k₃ ∧ polyG n k₁ k₃ < 0 := by
  rw [prop_HHA_card_three_R3 hn hk1 h12 h23 hk3 hr1 hr2 hr3]
  have hk12' : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr h12
  have hk23' : (k₂ : ℝ) < (k₃ : ℝ) := Nat.cast_lt.mpr h23
  refine ⟨?_, ?_⟩
  · rintro ⟨hG12, hG23, hG13, hQ0⟩
    have hcyc := lemma_LEM_cyclic n k₁ k₂ k₃
    have hk1_lt : (k₁ : ℝ) < ((n : ℝ) + 2) / 3 :=
      (lemma_LEM_pair_bounds hn hk1 (by omega : k₁ < k₃) hG13.le).1
    have hk3_gt : ((n : ℝ) + 2) / 3 < (k₃ : ℝ) :=
      (lemma_LEM_pair_bounds hn hk1 (by omega : k₁ < k₃) hG13.le).2.1
    have hnot1 : (n : ℝ) + 2 - 3 * k₁ ≠ 0 := by linarith
    have hnot3 : (n : ℝ) + 2 - 3 * k₃ ≠ 0 := by linarith
    have hG31_ne : polyG n k₃ k₁ ≠ 0 := by rw [polyG_comm]; exact hG13.ne
    have hnot_r12 : r k₁ ≠ r k₂ := by
      intro hr12
      have hr23 : r k₂ ≠ r k₃ := by
        intro hr23
        have h1 : ({r k₁, r k₂, r k₃} : Finset ℝ) = {r k₃} := by
          ext x; simp [hr12, hr23]
        rw [h1, Finset.card_singleton] at hR2
        omega
      have hdiff : ((k₃ : ℝ) * ((n : ℝ) + 2 - 3 * k₃) * ((k₁ : ℝ) - k₂) * polyG n k₁ k₂) *
          (1 / r k₃ ^ 2 - 1 / r k₂ ^ 2) = 0 := by
        rw [eqQ_def, hr12] at hQ0
        linear_combination hQ0 - hcyc / r k₂ ^ 2
      have hinv_ne : 1 / r k₃ ^ 2 - 1 / r k₂ ^ 2 ≠ 0 := by
        intro heq
        have hsq : r k₂ ^ 2 = r k₃ ^ 2 := by
          field_simp [hr2.ne', hr3.ne'] at heq
          linarith
        exact hr23 (by nlinarith)
      have ht3_0 := (mul_eq_zero.mp hdiff).resolve_right hinv_ne
      have hk3_pos : (k₃ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have h12_ne : (k₁ : ℝ) - k₂ ≠ 0 := by linarith
      have h3 := (mul_eq_zero.mp ht3_0).resolve_right (Int.cast_ne_zero.mpr hG12.ne')
      have h2 := (mul_eq_zero.mp h3).resolve_right h12_ne
      exact hnot3 ((mul_eq_zero.mp h2).resolve_left hk3_pos)
    have hnot_r23 : r k₂ ≠ r k₃ := by
      intro hr23
      have hdiff : ((k₁ : ℝ) * ((n : ℝ) + 2 - 3 * k₁) * ((k₂ : ℝ) - k₃) * polyG n k₂ k₃) *
          (1 / r k₁ ^ 2 - 1 / r k₂ ^ 2) = 0 := by
        rw [eqQ_def, ← hr23] at hQ0
        linear_combination hQ0 - hcyc / r k₂ ^ 2
      have hinv_ne : 1 / r k₁ ^ 2 - 1 / r k₂ ^ 2 ≠ 0 := by
        intro heq
        have hsq : r k₂ ^ 2 = r k₁ ^ 2 := by
          field_simp [hr1.ne', hr2.ne'] at heq
          linarith
        exact hnot_r12 (by nlinarith)
      have ht1_0 := (mul_eq_zero.mp hdiff).resolve_right hinv_ne
      have hk1_pos : (k₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have h23_ne : (k₂ : ℝ) - k₃ ≠ 0 := by linarith
      have h3 := (mul_eq_zero.mp ht1_0).resolve_right (Int.cast_ne_zero.mpr hG23.ne')
      have h2 := (mul_eq_zero.mp h3).resolve_right h23_ne
      exact hnot1 ((mul_eq_zero.mp h2).resolve_left hk1_pos)
    have hr13 : r k₁ = r k₃ := by
      by_contra hnot_r13
      have hcard3 : ({r k₁, r k₂, r k₃} : Finset ℝ).card = 3 := by
        simp [Finset.card_insert_of_notMem, hnot_r12, hnot_r13, hnot_r23]
      omega
    have hdiff : ((k₂ : ℝ) * ((n : ℝ) + 2 - 3 * k₂) * ((k₃ : ℝ) - k₁) * polyG n k₃ k₁) *
        (1 / r k₂ ^ 2 - 1 / r k₁ ^ 2) = 0 := by
      rw [eqQ_def, ← hr13] at hQ0
      linear_combination hQ0 - hcyc / r k₁ ^ 2
    have hinv_ne : 1 / r k₂ ^ 2 - 1 / r k₁ ^ 2 ≠ 0 := by
      intro heq
      have hsq : r k₁ ^ 2 = r k₂ ^ 2 := by
        field_simp [hr1.ne', hr2.ne'] at heq
        linarith
      exact hnot_r12 (by nlinarith)
    have ht2_0 := (mul_eq_zero.mp hdiff).resolve_right hinv_ne
    have hk2_pos : (k₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have h31_ne : (k₃ : ℝ) - k₁ ≠ 0 := by linarith
    have h3 := (mul_eq_zero.mp ht2_0).resolve_right (Int.cast_ne_zero.mpr hG31_ne)
    have h2 := (mul_eq_zero.mp h3).resolve_right h31_ne
    have hmid0 : (n : ℝ) + 2 - 3 * k₂ = 0 := (mul_eq_zero.mp h2).resolve_left hk2_pos
    have hnat : n + 2 = 3 * k₂ := by exact_mod_cast (by linarith : (n : ℝ) + 2 = 3 * (k₂ : ℝ))
    exact ⟨by omega, by omega, hr13, hG13⟩
  · rintro ⟨_hmod, hk2_eq, hr13, hG13⟩
    have hnat : n + 2 = 3 * k₂ := by omega
    have hreal : (k₂ : ℝ) = ((n : ℝ) + 2) / 3 := by
      have : (n : ℝ) + 2 = 3 * (k₂ : ℝ) := by exact_mod_cast hnat
      linarith
    have hG12 : 0 < polyG n k₁ k₂ :=
      polyG_pos_of_le_third hn hk1 (by omega) (hk12'.le.trans hreal.le) hreal.le
    have hG23 : 0 < polyG n k₂ k₃ :=
      polyG_pos_of_ge_third hn hreal.symm.le (hreal.symm.le.trans hk23'.le)
    have hQ0 : eqQ n k₁ k₂ k₃ r = 0 := by
      rw [eqQ_def, ← hr13]
      have hmid0 : (n : ℝ) + 2 - 3 * k₂ = 0 := by linarith
      have hcyc := lemma_LEM_cyclic n k₁ k₂ k₃
      rw [hmid0] at hcyc ⊢
      simp only [mul_zero, zero_mul, zero_div, add_zero] at hcyc ⊢
      field_simp [hr1.ne']
      rw [mul_zero]
      linarith
    exact ⟨hG12, hG23, hG13, hQ0⟩

/-! ### 4. Theorem `\ref{GGA}` (Section 1 Main Classification Theorem) -/

/-- Antipodal parity boost: any antipodal Euclidean $t$-design in $\mathbb{R}^n$ ($n \ge 1$) with
even $t$ is automatically a Euclidean $(t + 1)$-design. -/
theorem isEuclideanDesign_add_one_of_antipodal {n t : ℕ} (hn : 1 ≤ n) (ht : Even t)
    {X : Finset (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hant : IsAntipodal X w) (hdes : IsEuclideanDesign X w t) :
    IsEuclideanDesign X w (t + 1) := by
  rw [isEuclideanDesign_iff_harmonic_moment hn] at hdes ⊢
  refine ⟨hdes.1, hdes.2.1, fun s₁ s hs₁ hs hst f hf ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (show 2 * s₁ + s ≤ t + 1 by omega) with hlt | heq
  · exact hdes.2.2 s₁ s (by omega) hs (by omega) f hf
  · have hs_odd : Odd s := by
      rcases ht with ⟨m, hm⟩
      exact ⟨m - s₁, by omega⟩
    have hhom : f.IsHomogeneous s := (mem_harmonicSubmodule_iff.mp hf).1
    have hneg : ∀ x : EuclideanSpace ℝ (Fin n), evalVec f (-x) = - evalVec f x := by
      intro x
      rw [evalVec_def, evalVec_def, f.as_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg : (m.sum fun _ e ↦ e) = s := by
        simpa [Finsupp.weight_apply] using hhom (Finsupp.mem_support_iff.mp hm)
      have hnegx : ∀ i : Fin n, (-x).ofLp i = - (x.ofLp i) := fun _ ↦ rfl
      simp only [eval_monomial, Finsupp.prod]
      have hprod : (∏ i ∈ m.support, (-x).ofLp i ^ m i) =
          (-1 : ℝ) ^ (m.sum fun _ e ↦ e) * ∏ i ∈ m.support, x.ofLp i ^ m i := by
        have hterm : ∀ i ∈ m.support, (-x).ofLp i ^ m i = (-1 : ℝ) ^ m i * x.ofLp i ^ m i :=
          fun i _ ↦ by rw [hnegx, neg_pow]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod, hdeg, Odd.neg_one_pow hs_odd]
      ring
    have hbij : ∑ x ∈ X, w (-x) * ‖-x‖ ^ (2 * s₁) * evalVec f (-x) =
        ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x := by
      refine Finset.sum_bij (fun x _ ↦ -x)
        (fun x hx ↦ (hant x hx).1)
        (fun _ _ _ _ h ↦ neg_injective h)
        (fun y hy ↦ ⟨-y, (hant y hy).1, neg_neg y⟩)
        (fun _ _ ↦ rfl)
    have hw_neg : ∀ x ∈ X, w (-x) = w x := fun x hx ↦ (hant x hx).2
    have hsum_neg : ∑ x ∈ X, w (-x) * ‖-x‖ ^ (2 * s₁) * evalVec f (-x) =
        - ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hw_neg x hx, norm_neg, hneg x]
      exact mul_neg (w x * ‖x‖ ^ (2 * s₁)) (evalVec f x)
    linarith

/-- **Theorem `\ref{GGA}` (1)**: For $n \ge 2$ and any nonempty $J \subseteq \{1, \dots, n\}$
with positive radii $r_k > 0$ and positive weights $w_k > 0$, the maximum design strength of
$(\mathcal{X}(J), w)$ is $3$, $5$, or $7$. -/
theorem theorem_GGA_strength {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ} (hJne : J.Nonempty)
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (hw : ∀ k ∈ J, 0 < w k) :
    ∃ t ∈ ({3, 5, 7} : Finset ℕ),
      HasMaxStrength (hyperoctUnion n J r) (orbitWeight n J r w) t := by
  have hant : IsAntipodal (hyperoctUnion n J r) (orbitWeight n J r w) :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  have h3 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 3 :=
    prop_BBBB_three_design (by omega) hJ hr hw
  have h9 : ¬ IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 9 :=
    prop_BBBB_not_nine_design hn hJne hJ hr hw
  have h8 : ¬ IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 8 :=
    fun h ↦ h9 (isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h)
  by_cases h4 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 4
  · have h5 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 5 :=
      isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h4
    by_cases h6 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 6
    · have h7 : IsEuclideanDesign (hyperoctUnion n J r) (orbitWeight n J r w) 7 :=
        isEuclideanDesign_add_one_of_antipodal (by omega) (by decide) hant h6
      exact ⟨7, by decide, ⟨h7, fun t' ht' ↦ by
        by_contra hgt; push Not at hgt; exact h8 (ht'.mono (by omega))⟩⟩
    · exact ⟨5, by decide, ⟨h5, fun t' ht' ↦ by
        by_contra hgt; push Not at hgt; exact h6 (ht'.mono (by omega))⟩⟩
  · exact ⟨3, by decide, ⟨h3, fun t' ht' ↦ by
      by_contra hgt; push Not at hgt; exact h4 (ht'.mono (by omega))⟩⟩

/-- **Theorem `\ref{GGA}` (Section 1)**: Complete strength and weight-existence characterization
for unions of generalized regular hyperoctahedra $\mathcal{X}(J) = \bigcup_{k \in J}
\frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$ in dimension $n \ge 3$ across $|R| \in \{1, 2, 3\}$ and
$|J| \in \{1, 2, 3\}$. -/
theorem theorem_GGA {n : ℕ} (hn : 3 ≤ n) :
    (∀ {J : Finset ℕ}, J.Nonempty → (∀ k ∈ J, 1 ≤ k ∧ k ≤ n) →
      ∀ {r w : ℕ → ℝ}, (∀ k ∈ J, 0 < r k) → (∀ k ∈ J, 0 < w k) →
        ∃ t ∈ ({3, 5, 7} : Finset ℕ),
          HasMaxStrength (hyperoctUnion n J r) (orbitWeight n J r w) t) ∧
    (∀ {k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n) {r w : ℕ → ℝ}, 0 < r k → 0 < w k →
      (IsEuclideanDesign (hyperoctUnion n {k} r) (orbitWeight n {k} r w) 5 ↔
        n % 3 = 1 ∧ k = (n + 2) / 3) ∧
      ¬ IsEuclideanDesign (hyperoctUnion n {k} r) (orbitWeight n {k} r w) 7) ∧
    (∀ {k₁ k₂ : ℕ} (_hk1 : 1 ≤ k₁) (_h12 : k₁ < k₂) (_hk2 : k₂ ≤ n) {r : ℕ → ℝ},
      0 < r k₁ → 0 < r k₂ →
      ((∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧
        IsEuclideanDesign (hyperoctUnion n {k₁, k₂} r) (orbitWeight n {k₁, k₂} r w) 5) ↔
        (k₁ : ℝ) < ((n : ℝ) + 2) / 3 ∧ ((n : ℝ) + 2) / 3 < (k₂ : ℝ)) ∧
      ((∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧
        IsEuclideanDesign (hyperoctUnion n {k₁, k₂} r) (orbitWeight n {k₁, k₂} r w) 7) ↔
        r k₁ = r k₂ ∧ polyG n k₁ k₂ = 0)) ∧
    (∀ {k₁ k₂ k₃ : ℕ} (_hk1 : 1 ≤ k₁) (_h12 : k₁ < k₂) (_h23 : k₂ < k₃) (_hk3 : k₃ ≤ n)
      {r : ℕ → ℝ}, 0 < r k₁ → 0 < r k₂ → 0 < r k₃ →
      ((r k₁ = r k₂ ∧ r k₂ = r k₃) →
        ((∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧ 0 < w k₃ ∧
          IsEuclideanDesign (hyperoctUnion n {k₁, k₂, k₃} r)
            (orbitWeight n {k₁, k₂, k₃} r w) 7) ↔
          0 < polyG n k₁ k₂ ∧ 0 < polyG n k₂ k₃ ∧ polyG n k₁ k₃ < 0)) ∧
      (({r k₁, r k₂, r k₃} : Finset ℝ).card = 2 →
        ((∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧ 0 < w k₃ ∧
          IsEuclideanDesign (hyperoctUnion n {k₁, k₂, k₃} r)
            (orbitWeight n {k₁, k₂, k₃} r w) 7) ↔
          n % 3 = 1 ∧ k₂ = (n + 2) / 3 ∧ r k₁ = r k₃ ∧ polyG n k₁ k₃ < 0)) ∧
      ((∃ w : ℕ → ℝ, 0 < w k₁ ∧ 0 < w k₂ ∧ 0 < w k₃ ∧
        IsEuclideanDesign (hyperoctUnion n {k₁, k₂, k₃} r)
          (orbitWeight n {k₁, k₂, k₃} r w) 7) ↔
        0 < polyG n k₁ k₂ ∧ 0 < polyG n k₂ k₃ ∧ polyG n k₁ k₃ < 0 ∧ eqQ n k₁ k₂ k₃ r = 0)) := by
  refine ⟨fun {_} hJne hJ {r w} hr hw ↦ theorem_GGA_strength (by omega) hJne hJ hr hw,
    fun {_} hk1 hkn {r w} hr hw ↦
      ⟨prop_L_card_one hn hk1 hkn hr hw, prop_HHA_card_one hn hk1 hkn hr hw⟩,
    fun {k₁ k₂} hk1 h12 hk2 {r} hr1 hr2 ↦ ⟨?_, prop_HHA_card_two hn hk1 h12 hk2 hr1 hr2⟩,
    fun {_ _ _} hk1 h12 h23 hk3 {r} hr1 hr2 hr3 ↦
      ⟨fun ⟨hr12, hr23⟩ ↦ prop_HHA_card_three_R1 hn hk1 h12 h23 hk3 hr1 hr12 hr23,
       fun hR2 ↦ prop_HHA_card_three_R2 hn hk1 h12 h23 hk3 hr1 hr2 hr3 hR2,
       prop_HHA_card_three_R3 hn hk1 h12 h23 hk3 hr1 hr2 hr3⟩⟩
  have hne : k₁ ≠ k₂ := by omega
  have hJ : ∀ k ∈ ({k₁, k₂} : Finset ℕ), 1 ≤ k ∧ k ≤ n := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> omega
  have hr : ∀ k ∈ ({k₁, k₂} : Finset ℕ), 0 < r k := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hL := prop_L_card_ge_two hn (by rw [Finset.card_pair hne]) hJ hr
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left] at hL
  refine ⟨fun ⟨w, hw1, hw2, hdes⟩ ↦ ?_, fun ⟨hlt1, hlt2⟩ ↦ ?_⟩
  · rcases hL.mp ⟨w, ⟨hw1, hw2⟩, hdes⟩ with
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · exact ⟨h1, h2⟩
    · have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr h12; linarith
    · linarith
  · obtain ⟨w, ⟨hw1, hw2⟩, hdes⟩ := hL.mpr (Or.inl (Or.inr ⟨hlt1, hlt2⟩))
    exact ⟨w, hw1, hw2, hdes⟩

end Papers.arxiv_2406_04023
