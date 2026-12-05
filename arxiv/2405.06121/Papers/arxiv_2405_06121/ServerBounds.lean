module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Papers.arxiv_2405_06121.Defs

import PaperLib.Combinatorics.Additive.LinearSumsetBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Server Lower Bounds and $\mathsf{GASP}_{\mathrm{small}}$ Optimality

This module formalizes Section 4.1 and Appendix Sections D–E of Cartor, D'Oliveira, El Rouayheb,
Heinlein, Karpuk, Slaughter, and Sprintson, *Secure Distributed Matrix Multiplication with
Precomputation* (`arXiv:2405.06121v3`), under standard Lean axioms:

1. **General server lower bounds with precomputation** (Theorem 3, `\label{thm:PrecompBound}`,
   Appendix Section D, `\label{pf:PrecompBound}`):
   * `precompBound_one`: `K * L + max K L + T - 1 ≤ N^{pre}` for any valid precomputation degree
     table with `1 ≤ K, L, T`.
   * `precompBound_two`: `K * L + max K L + T ≤ N^{pre}` whenever `2 ≤ min K (min L T)`.
   * `precompBound_three`: `K * L + K + L + T + m - 2 - m * min K (min L T) ≤ N^{pre}` for every
     `1 ≤ m ≤ T`.
   * `precompBound_three_le_one` and `precompBound_one_le_three_at_one`: monotonicity of the
     third lower bound in `m` (strongest at `m = 1`) and exact comparison against the first lower
     bound (`T < min K L` for strict improvement).
   * `precompTheorem3LowerBound` and `precompTheorem3LowerBound_le`: combined lower bound taking
     the maximum of the three bounds.
2. **Optimality gap of $\mathsf{GASP}_{\mathrm{small}}$** (Theorem 4, `\label{thm:OptimalityGap}`,
   Appendix Section E, `\label{pf:OptimalityGap}`):
   * `optimalityGap_iff`: exact necessary and sufficient characterization proving that
     `\widehat{N}_{small}^{pre}(K, L, T)` achieves the combined Theorem 3 lower bound if and only
     if `K = 1 ∨ L = 1 ∨ T = 1 ∨ (T = 2 ∧ min K L = 2)`.
   * `optimalityGap`: direct statement of Theorem 4 (`K = 1 ∨ L = 1 ∨ T = 1 ∨ (T = 2 ∧ min K L = 2)`
     implies `\widehat{N}_{small}^{pre}(K, L, T) = precompTheorem3LowerBound K L T`).
   * `optimalityGap_not_achieved_332`: witness at `(K, L, T) = (3, 3, 2)` showing
     `\widehat{N}_{small}^{pre}(3, 3, 2) = 15 > 14`, illustrating the necessity of `min K L = 2`
     when `T = 2`.

## Main declarations

* `Papers.«arxiv-2405.06121».precompBound_one`
* `Papers.«arxiv-2405.06121».precompBound_two`
* `Papers.«arxiv-2405.06121».precompBound_three`
* `Papers.«arxiv-2405.06121».precompBound_three_le_one`
* `Papers.«arxiv-2405.06121».precompBound_one_le_three_at_one`
* `Papers.«arxiv-2405.06121».precompTheorem3LowerBound`
* `Papers.«arxiv-2405.06121».precompTheorem3LowerBound_def`
* `Papers.«arxiv-2405.06121».precompTheorem3LowerBound_le`
* `Papers.«arxiv-2405.06121».optimalityGap_iff`
* `Papers.«arxiv-2405.06121».optimalityGap`
* `Papers.«arxiv-2405.06121».optimalityGap_not_achieved_332`

## Source correspondence

`main.tex`:
* Section 4.1, Theorem 3 (`\label{thm:PrecompBound}`, `main.tex:449-468`) and Appendix Section D
  (`\label{pf:PrecompBound}`, `main.tex:1111-1271`): `precompBound_one`, `precompBound_two`,
  `precompBound_three`, `precompBound_three_le_one`, `precompBound_one_le_three_at_one`,
  `precompTheorem3LowerBound`, `precompTheorem3LowerBound_def`, `precompTheorem3LowerBound_le`.
* Section 4.1, Theorem 4 (`\label{thm:OptimalityGap}`, `main.tex:474-478`) and Appendix Section E
  (`\label{pf:OptimalityGap}`, `main.tex:1273-1314`): `optimalityGap_iff`, `optimalityGap`,
  `optimalityGap_not_achieved_332`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2405_06121

private lemma card_add_ge_of_nonempty {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  have hdisj : Disjoint (A.image (· + B.min' hB))
      ((B.erase (B.min' hB)).image (A.max' hA + ·)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, hb, hEq⟩
    have hb_ne : b ≠ B.min' hB := (Finset.mem_erase.mp hb).1
    have hb_lt : B.min' hB < b := lt_of_le_of_ne (Finset.min'_le B b (Finset.mem_erase.mp hb).2)
      hb_ne.symm
    have ha_le : a ≤ A.max' hA := Finset.le_max' A a ha
    linarith
  have hsub : A.image (· + B.min' hB) ∪ (B.erase (B.min' hB)).image (A.max' hA + ·) ⊆ A + B := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.add_mem_add ha (Finset.min'_mem B hB)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact Finset.add_mem_add (Finset.max'_mem A hA) (Finset.mem_erase.mp hb).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective _),
    Finset.card_image_of_injective _ (add_right_injective _),
    Finset.card_erase_of_mem (Finset.min'_mem B hB)] at hcard
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  omega

/-! ### Helper Lemmas on Precomputation Degree Tables and Sumsets -/

private lemma isValidPrecompDegreeTable_swap {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    IsValidPrecompDegreeTable βI βR αI αR := by
  rcases isValidPrecompDegreeTable_iff.mp hvalid with ⟨hinj, hdisj_bg, hinjαR, hinjβR⟩
  rw [isValidPrecompDegreeTable_iff]
  refine ⟨?_, ?_, hinjβR, hinjαR⟩
  · intro ⟨ℓ₁, k₁⟩ ⟨ℓ₂, k₂⟩ hEq
    have hp := hinj (a₁ := (k₁, ℓ₁)) (a₂ := (k₂, ℓ₂)) (by dsimp only at hEq ⊢; linarith)
    exact Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1
  · rw [Finset.disjoint_left]
    intro z hz_red hz_other
    rcases mem_redBlockSet_iff.mp hz_red with ⟨ℓ, k, rfl⟩
    have hz_red' : αI k + βI ℓ ∈ redBlockSet αI βI :=
      mem_redBlockSet_iff.mpr ⟨k, ℓ, rfl⟩
    have hdisj := Finset.disjoint_left.mp hdisj_bg hz_red'
    apply hdisj
    rcases Finset.mem_union.mp hz_other with hz_b | hz_g
    · rcases mem_blueBlockSet_iff.mp hz_b with ⟨ℓ', t, hEq⟩
      apply Finset.mem_union_right
      exact mem_greenBlockSet_iff.mpr ⟨t, ℓ', by linarith⟩
    · rcases mem_greenBlockSet_iff.mp hz_g with ⟨t, k', hEq⟩
      apply Finset.mem_union_left
      exact mem_blueBlockSet_iff.mpr ⟨k', t, by linarith⟩

private lemma precompServerCount_swap {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    precompServerCount βI βR αI αR = precompServerCount αI αR βI βR := by
  rw [precompServerCount_eq_add_union (isValidPrecompDegreeTable_swap hvalid),
    precompServerCount_eq_add_union hvalid]
  have hblue : blueBlockSet βI αR = greenBlockSet αR βI := by
    ext z
    simp only [mem_blueBlockSet_iff, mem_greenBlockSet_iff]
    exact ⟨fun ⟨ℓ, t, h⟩ ↦ ⟨t, ℓ, by linarith⟩, fun ⟨t, ℓ, h⟩ ↦ ⟨ℓ, t, by linarith⟩⟩
  have hgreen : greenBlockSet βR αI = blueBlockSet αI βR := by
    ext z
    simp only [mem_greenBlockSet_iff, mem_blueBlockSet_iff]
    exact ⟨fun ⟨t, k, h⟩ ↦ ⟨k, t, by linarith⟩, fun ⟨k, t, h⟩ ↦ ⟨t, k, by linarith⟩⟩
  rw [hblue, hgreen, Finset.union_comm, Nat.mul_comm L K]

private lemma card_image_alphaI {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {αI : Fin K → ℤ} {βI : Fin L → ℤ}
    (hinj : Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2)) :
    (Finset.univ.image αI).card = K := by
  rw [Finset.card_image_of_injective _ (injective_left_right_of_redBlock_injective hK hL hinj).1,
    Finset.card_univ, Fintype.card_fin]

private lemma card_image_betaI {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {αI : Fin K → ℤ} {βI : Fin L → ℤ}
    (hinj : Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2)) :
    (Finset.univ.image βI).card = L := by
  rw [Finset.card_image_of_injective _ (injective_left_right_of_redBlock_injective hK hL hinj).2,
    Finset.card_univ, Fintype.card_fin]

private lemma card_image_injective_fin {n : ℕ} {f : Fin n → ℤ} (hf : Function.Injective f) :
    (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma blueBlockSet_eq {K T : ℕ} (αI : Fin K → ℤ) (βR : Fin T → ℤ) :
    blueBlockSet αI βR = Finset.univ.image αI + Finset.univ.image βR := by
  ext z
  simp [Finset.mem_add]

private lemma greenBlockSet_eq {L T : ℕ} (αR : Fin T → ℤ) (βI : Fin L → ℤ) :
    greenBlockSet αR βI = Finset.univ.image αR + Finset.univ.image βI := by
  ext z
  simp [Finset.mem_add]

private lemma card_blueBlockSet_ge {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    K + T - 1 ≤ (blueBlockSet αI βR).card := by
  rcases isValidPrecompDegreeTable_iff.mp hvalid with ⟨hinj, _, _, hinjβR⟩
  have hcA : (Finset.univ.image αI).card = K := card_image_alphaI hK hL hinj
  have hcB : (Finset.univ.image βR).card = T := card_image_injective_fin hinjβR
  have hneA : (Finset.univ.image αI).Nonempty := Finset.card_pos.mp (by omega)
  have hneB : (Finset.univ.image βR).Nonempty := Finset.card_pos.mp (by omega)
  have hge := card_add_ge_of_nonempty hneA hneB
  rw [hcA, hcB] at hge
  rw [blueBlockSet_eq]
  exact hge

private lemma card_greenBlockSet_ge {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    T + L - 1 ≤ (greenBlockSet αR βI).card := by
  rcases isValidPrecompDegreeTable_iff.mp hvalid with ⟨hinj, _, hinjαR, _⟩
  have hcA : (Finset.univ.image αR).card = T := card_image_injective_fin hinjαR
  have hcB : (Finset.univ.image βI).card = L := card_image_betaI hK hL hinj
  have hneA : (Finset.univ.image αR).Nonempty := Finset.card_pos.mp (by omega)
  have hneB : (Finset.univ.image βI).Nonempty := Finset.card_pos.mp (by omega)
  have hge := card_add_ge_of_nonempty hneA hneB
  rw [hcA, hcB] at hge
  rw [greenBlockSet_eq]
  exact hge

/-! ### Theorem 3: Lower Bounds on the Number of Servers -/

/-- First precomputation server lower bound: `K * L + max K L + T - 1 ≤ precompServerCount`. -/
theorem precompBound_one {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    K * L + max K L + T - 1 ≤ precompServerCount αI αR βI βR := by
  rw [precompServerCount_eq_add_union hvalid]
  have hb : K + T - 1 ≤ (blueBlockSet αI βR ∪ greenBlockSet αR βI).card :=
    (card_blueBlockSet_ge hK hL hT hvalid).trans
      (Finset.card_le_card Finset.subset_union_left)
  have hg : T + L - 1 ≤ (blueBlockSet αI βR ∪ greenBlockSet αR βI).card :=
    (card_greenBlockSet_ge hK hL hT hvalid).trans
      (Finset.card_le_card Finset.subset_union_right)
  omega

private lemma card_sub_one_le_max'_of_nonneg {S : Finset ℤ} (hS : S.Nonempty)
    (hnonneg : ∀ z ∈ S, 0 ≤ z) :
    (S.card : ℤ) - 1 ≤ S.max' hS := by
  have hsub : S ⊆ Finset.Icc 0 (S.max' hS) := by
    intro z hz
    exact Finset.mem_Icc.mpr ⟨hnonneg z hz, Finset.le_max' S z hz⟩
  have hcard : S.card ≤ (Finset.Icc 0 (S.max' hS)).card := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hmax0 : 0 ≤ S.max' hS := hnonneg _ (Finset.max'_mem S hS)
  omega

private lemma mul_gap_le_max'_of_step_gap {K : ℕ} {S : Finset ℤ}
    (hnonneg : ∀ z ∈ S, 0 ≤ z)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → x + (K : ℤ) ≤ y) :
    ∀ n : ℕ, S.card = n → (hS : S.Nonempty) → ((n : ℤ) - 1) * (K : ℤ) ≤ S.max' hS := by
  intro n
  induction n generalizing S with
  | zero =>
    intro hcard hS
    have := Finset.card_pos.mpr hS
    omega
  | succ n ih =>
    intro hcard hS
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
      exact hnonneg _ (Finset.max'_mem S hS)
    · set m := S.max' hS
      set S' := S.erase m
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hcard' : S'.card = n := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
      set m' := S'.max' hS'
      have hm'_mem_erase : m' ∈ S' := Finset.max'_mem S' hS'
      have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm'_mem_erase).1
      have hm'_mem : m' ∈ S := (Finset.mem_erase.mp hm'_mem_erase).2
      have hm'_lt : m' < m := lt_of_le_of_ne (Finset.le_max' S m' hm'_mem) hm'_ne
      have hstep : m' + (K : ℤ) ≤ m := hgap m' hm'_mem m hm_mem hm'_lt
      have hih := ih (fun z hz ↦ hnonneg z (Finset.mem_of_mem_erase hz))
        (fun x hx y hy hxy ↦ hgap x (Finset.mem_of_mem_erase hx) y
          (Finset.mem_of_mem_erase hy) hxy) hcard' hS'
      have hcast : (((n + 1 : ℕ) : ℤ) - 1) * (K : ℤ) = ((n : ℤ) - 1) * (K : ℤ) + (K : ℤ) := by
        push_cast
        ring
      linarith

private lemma not_precompServerCount_eq_left_of_two_le {K L T : ℕ}
    (hK2 : 2 ≤ K) (hL2 : 2 ≤ L) (hT2 : 2 ≤ T) (hLK : L ≤ K)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    precompServerCount αI αR βI βR ≠ K * L + K + T - 1 := by
  intro hEq
  rcases isValidPrecompDegreeTable_iff.mp hvalid with ⟨hinj, _, hinjαR, hinjβR⟩
  rw [precompServerCount_eq_add_union hvalid] at hEq
  set AI := Finset.univ.image αI
  set AR := Finset.univ.image αR
  set BI := Finset.univ.image βI
  set BR := Finset.univ.image βR
  set B := blueBlockSet αI βR
  set C := greenBlockSet αR βI
  have hcAI : AI.card = K := card_image_alphaI (by omega) (by omega) hinj
  have hcBI : BI.card = L := card_image_betaI (by omega) (by omega) hinj
  have hcAR : AR.card = T := card_image_injective_fin hinjαR
  have hcBR : BR.card = T := card_image_injective_fin hinjβR
  have hBC_card : (B ∪ C).card = K + T - 1 := by omega
  have hB_le : B.card ≤ (B ∪ C).card := Finset.card_le_card Finset.subset_union_left
  have hB_ge : K + T - 1 ≤ B.card := card_blueBlockSet_ge (by omega) (by omega) (by omega) hvalid
  have hB_card : B.card = K + T - 1 := by omega
  have hBC_eq_B : B ∪ C = B :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
  have hC_sub_B : C ⊆ B := by
    rw [← hBC_eq_B]
    exact Finset.subset_union_right
  have hB_eq : B = AI + BR := blueBlockSet_eq αI βR
  have hC_eq : C = AR + BI := greenBlockSet_eq αR βI
  have hC_sub_AI_BR : AR + BI ⊆ AI + BR := by
    rw [← hB_eq, ← hC_eq]
    exact hC_sub_B
  have hsum_eq : (AI + BR).card = AI.card + BR.card - 1 := by
    rw [← hB_eq, hB_card, hcAI, hcBR]
  rcases (Finset.card_add_eq_iff_same_step_arithProg (by omega) (by omega)).mp hsum_eq with
    ⟨a, b, d, hd, hAI_ap, hBR_ap⟩
  rw [hcAI] at hAI_ap
  rw [hcBR] at hBR_ap
  have hB_sub : B ⊆ (Finset.Icc 0 ((K : ℤ) + (T : ℤ) - 2)).image (fun u ↦ (a + b) + d * u) := by
    intro z hz
    rw [hB_eq] at hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [hAI_ap] at hx
    rw [hBR_ap] at hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hi hj
    refine Finset.mem_image.mpr ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ring
  have hBI_ne : BI.Nonempty := Finset.card_pos.mp (by omega)
  have hAR_ne : AR.Nonempty := Finset.card_pos.mp (by omega)
  set x₀ := BI.min' hBI_ne
  set y₀ := AR.min' hAR_ne
  have hyx_mem : y₀ + x₀ ∈ B := by
    rw [hB_eq]
    exact hC_sub_AI_BR (Finset.add_mem_add (Finset.min'_mem AR hAR_ne) (Finset.min'_mem BI hBI_ne))
  rcases Finset.mem_image.mp (hB_sub hyx_mem) with ⟨v, hv_icc, hv_eq⟩
  rw [Finset.mem_Icc] at hv_icc
  set Λ := BI.image (fun β ↦ (β - x₀) / d)
  have hΛ_prop : ∀ β ∈ BI,
      0 ≤ (β - x₀) / d ∧ β = x₀ + d * ((β - x₀) / d) := by
    intro β hβ
    have hyβ_mem : y₀ + β ∈ B := by
      rw [hB_eq]
      exact hC_sub_AI_BR (Finset.add_mem_add (Finset.min'_mem AR hAR_ne) hβ)
    rcases Finset.mem_image.mp (hB_sub hyβ_mem) with ⟨u, hu_icc, hu_eq⟩
    have hdiff : β - x₀ = d * (u - v) := by linarith
    have hdiv : (β - x₀) / d = u - v := by
      rw [hdiff, Int.mul_ediv_cancel_left _ (ne_of_gt hd)]
    have hle : x₀ ≤ β := Finset.min'_le BI β hβ
    have huv0 : 0 ≤ u - v := by
      by_contra hlt
      have : d * (u - v) < 0 := mul_neg_of_pos_of_neg hd (by omega)
      linarith
    rw [hdiv]
    exact ⟨huv0, by linarith⟩
  have hΛ_card : Λ.card = L := by
    rw [Finset.card_image_of_injOn, hcBI]
    intro β₁ hβ₁ β₂ hβ₂ hdiv_eq
    dsimp only at hdiv_eq
    have h1 := (hΛ_prop β₁ hβ₁).2
    have h2 := (hΛ_prop β₂ hβ₂).2
    rw [hdiv_eq] at h1
    linarith
  have hΛ_nonneg : ∀ lam ∈ Λ, 0 ≤ lam := by
    intro lam hlam
    rcases Finset.mem_image.mp hlam with ⟨β, hβ, rfl⟩
    exact (hΛ_prop β hβ).1
  have hΛ_mem_BI : ∀ lam ∈ Λ, x₀ + d * lam ∈ BI := by
    intro lam hlam
    rcases Finset.mem_image.mp hlam with ⟨β, hβ, rfl⟩
    rwa [← (hΛ_prop β hβ).2]
  set M := AR.image (fun α ↦ (α - y₀) / d)
  have hM_prop : ∀ α ∈ AR,
      0 ≤ (α - y₀) / d ∧ α = y₀ + d * ((α - y₀) / d) := by
    intro α hα
    have hαx_mem : α + x₀ ∈ B := by
      rw [hB_eq]
      exact hC_sub_AI_BR (Finset.add_mem_add hα (Finset.min'_mem BI hBI_ne))
    rcases Finset.mem_image.mp (hB_sub hαx_mem) with ⟨w, hw_icc, hw_eq⟩
    have hdiff : α - y₀ = d * (w - v) := by linarith
    have hdiv : (α - y₀) / d = w - v := by
      rw [hdiff, Int.mul_ediv_cancel_left _ (ne_of_gt hd)]
    have hle : y₀ ≤ α := Finset.min'_le AR α hα
    have hwv0 : 0 ≤ w - v := by
      by_contra hlt
      have : d * (w - v) < 0 := mul_neg_of_pos_of_neg hd (by omega)
      linarith
    rw [hdiv]
    exact ⟨hwv0, by linarith⟩
  have hM_card : M.card = T := by
    rw [Finset.card_image_of_injOn, hcAR]
    intro α₁ hα₁ α₂ hα₂ hdiv_eq
    dsimp only at hdiv_eq
    have h1 := (hM_prop α₁ hα₁).2
    have h2 := (hM_prop α₂ hα₂).2
    rw [hdiv_eq] at h1
    linarith
  have hM_nonneg : ∀ mu ∈ M, 0 ≤ mu := by
    intro mu hmu
    rcases Finset.mem_image.mp hmu with ⟨α, hα, rfl⟩
    exact (hM_prop α hα).1
  have hM_mem_AR : ∀ mu ∈ M, y₀ + d * mu ∈ AR := by
    intro mu hmu
    rcases Finset.mem_image.mp hmu with ⟨α, hα, rfl⟩
    rwa [← (hM_prop α hα).2]
  have hΛ_gap : ∀ lam₁ ∈ Λ, ∀ lam₂ ∈ Λ, lam₁ < lam₂ → lam₁ + (K : ℤ) ≤ lam₂ := by
    intro lam₁ hlam₁ lam₂ hlam₂ hlt
    by_contra hcontra
    set j := lam₂ - lam₁
    have hj_mem_AI : a + d * j ∈ AI := by
      rw [hAI_ap]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have ha0_mem_AI : a + d * 0 ∈ AI := by
      rw [hAI_ap]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    rcases Finset.mem_image.mp hj_mem_AI with ⟨k₁, _, hk₁⟩
    rcases Finset.mem_image.mp ha0_mem_AI with ⟨k₂, _, hk₂⟩
    rcases Finset.mem_image.mp (hΛ_mem_BI lam₁ hlam₁) with ⟨ℓ₁, _, hℓ₁⟩
    rcases Finset.mem_image.mp (hΛ_mem_BI lam₂ hlam₂) with ⟨ℓ₂, _, hℓ₂⟩
    have hsum_id : αI k₁ + βI ℓ₁ = αI k₂ + βI ℓ₂ := by
      rw [hk₁, hk₂, hℓ₁, hℓ₂]
      dsimp only [j]
      ring
    have hp := hinj (a₁ := (k₁, ℓ₁)) (a₂ := (k₂, ℓ₂)) hsum_id
    have hk_eq : k₁ = k₂ := (Prod.mk.inj hp).1
    have hval_eq : a + d * j = a + d * 0 := by rw [← hk₁, ← hk₂, hk_eq]
    have : 0 < d * j := mul_pos hd (by omega)
    linarith
  have hΛ_ne : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hΛ_max_ge : ((L : ℤ) - 1) * (K : ℤ) ≤ Λ.max' hΛ_ne :=
    mul_gap_le_max'_of_step_gap hΛ_nonneg hΛ_gap L hΛ_card hΛ_ne
  have hM_max_ge : (T : ℤ) - 1 ≤ M.max' hM_ne := by
    have := card_sub_one_le_max'_of_nonneg hM_ne hM_nonneg
    rw [hM_card] at this
    exact this
  have htop_mem_B : (y₀ + d * M.max' hM_ne) + (x₀ + d * Λ.max' hΛ_ne) ∈ B := by
    rw [hB_eq]
    exact hC_sub_AI_BR (Finset.add_mem_add (hM_mem_AR _ (Finset.max'_mem M hM_ne))
      (hΛ_mem_BI _ (Finset.max'_mem Λ hΛ_ne)))
  rcases Finset.mem_image.mp (hB_sub htop_mem_B) with ⟨u, hu_icc, hu_eq⟩
  rw [Finset.mem_Icc] at hu_icc
  have hmul_eq : d * (M.max' hM_ne + Λ.max' hΛ_ne) = d * (u - v) := by linarith
  have hsum_top_eq : M.max' hM_ne + Λ.max' hΛ_ne = u - v :=
    mul_left_cancel₀ (ne_of_gt hd) hmul_eq
  have hquad : 0 < ((L : ℤ) - 2) * (K : ℤ) + 1 := by
    have hL0 : (0 : ℤ) ≤ (L : ℤ) - 2 := by omega
    have hKpos : (0 : ℤ) < (K : ℤ) := by omega
    nlinarith
  linarith

/-- Second precomputation server lower bound: when `2 ≤ min K (min L T)`,
`K * L + max K L + T ≤ precompServerCount`. -/
theorem precompBound_two {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (h2 : 2 ≤ min K (min L T))
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    K * L + max K L + T ≤ precompServerCount αI αR βI βR := by
  have hb1 := precompBound_one hK hL hT hvalid
  have hK2 : 2 ≤ K := by omega
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  rcases le_total L K with hLK | hKL
  · have hmax : max K L = K := Nat.max_eq_left hLK
    rw [hmax] at hb1 ⊢
    have hne := not_precompServerCount_eq_left_of_two_le hK2 hL2 hT2 hLK hvalid
    omega
  · have hmax : max K L = L := Nat.max_eq_right hKL
    rw [hmax] at hb1 ⊢
    have hne := not_precompServerCount_eq_left_of_two_le hL2 hK2 hT2 hKL
      (isValidPrecompDegreeTable_swap hvalid)
    rw [precompServerCount_swap hvalid] at hne
    have hmul : L * K = K * L := Nat.mul_comm L K
    rw [hmul] at hne
    omega

private lemma card_inter_row_col_le_one {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hinj : Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2))
    (i j : Fin T) :
    (((Finset.univ.image βI).image (αR i + ·)) ∩
      ((Finset.univ.image αI).image (· + βR j))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  rcases Finset.mem_inter.mp hu with ⟨hu_row, hu_col⟩
  rcases Finset.mem_inter.mp hv with ⟨hv_row, hv_col⟩
  rcases Finset.mem_image.mp hu_row with ⟨_, hk, rfl⟩
  rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
  rcases Finset.mem_image.mp hu_col with ⟨_, hℓ, hu_eq⟩
  rcases Finset.mem_image.mp hℓ with ⟨ℓ, _, rfl⟩
  rcases Finset.mem_image.mp hv_row with ⟨_, hk', rfl⟩
  rcases Finset.mem_image.mp hk' with ⟨k', _, rfl⟩
  rcases Finset.mem_image.mp hv_col with ⟨_, hℓ', hv_eq⟩
  rcases Finset.mem_image.mp hℓ' with ⟨ℓ', _, rfl⟩
  have hsum : αI ℓ' + βI k = αI ℓ + βI k' := by linarith
  have hp := hinj (a₁ := (ℓ', k)) (a₂ := (ℓ, k')) hsum
  have hk_eq : k = k' := (Prod.mk.inj hp).2
  rw [hk_eq]

private lemma card_blueBlockSet_inter_row_le {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hinj : Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2))
    (i : Fin T) :
    (blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·))).card ≤ min L T := by
  have hblue_eq : blueBlockSet αI βR =
      Finset.univ.biUnion (fun j : Fin T ↦ (Finset.univ.image αI).image (· + βR j)) := by
    ext z
    simp only [mem_blueBlockSet_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨k, j, rfl⟩
      exact ⟨j, αI k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨j, _, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, j, rfl⟩
  have hinter_eq : blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·)) =
      Finset.univ.biUnion (fun j : Fin T ↦
        ((Finset.univ.image βI).image (αR i + ·)) ∩
          ((Finset.univ.image αI).image (· + βR j))) := by
    rw [hblue_eq]
    ext z
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  have hle_T : (blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·))).card ≤ T := by
    rw [hinter_eq]
    calc
      (Finset.univ.biUnion (fun j : Fin T ↦
          ((Finset.univ.image βI).image (αR i + ·)) ∩
            ((Finset.univ.image αI).image (· + βR j)))).card ≤
          ∑ j : Fin T, (((Finset.univ.image βI).image (αR i + ·)) ∩
            ((Finset.univ.image αI).image (· + βR j))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin T, 1 := Finset.sum_le_sum fun j _ ↦ card_inter_row_col_le_one hinj i j
      _ = T := by simp
  have hle_L : (blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·))).card ≤ L := by
    calc
      (blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·))).card ≤
          ((Finset.univ.image βI).image (αR i + ·)).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ ≤ (Finset.univ.image βI).card := Finset.card_image_le
      _ = L := card_image_betaI hK hL hinj
  exact le_min hle_L hle_T

private lemma precompBound_three_left {K L T m : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hm1 : 1 ≤ m) (hmT : m ≤ T)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    K * L + K + L + T + m - 2 - m * min L T ≤ precompServerCount αI αR βI βR := by
  rcases isValidPrecompDegreeTable_iff.mp hvalid with ⟨hinj, _, hinjαR, _⟩
  rw [precompServerCount_eq_add_union hvalid]
  let emb : Fin m → Fin T := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 hmT⟩
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ hEq
    ext
    exact congrArg (fun x : Fin T ↦ x.1) hEq
  set idxM : Finset (Fin T) := Finset.univ.image emb
  have hidxM_card : idxM.card = m := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
  set αRm := idxM.image αR
  have hαRm_card : αRm.card = m := by
    rw [Finset.card_image_of_injOn hinjαR.injOn, hidxM_card]
  have hαRm_ne : αRm.Nonempty := Finset.card_pos.mp (by omega)
  have hcBI : (Finset.univ.image βI).card = L := card_image_betaI hK hL hinj
  have hBI_ne : (Finset.univ.image βI).Nonempty := Finset.card_pos.mp (by omega)
  set Cm := αRm + Finset.univ.image βI
  have hCm_sub : Cm ⊆ greenBlockSet αR βI := by
    rw [greenBlockSet_eq]
    apply Finset.add_subset_add_right
    exact Finset.image_subset_image (Finset.subset_univ idxM)
  have hCm_card : m + L - 1 ≤ Cm.card := by
    have hge := card_add_ge_of_nonempty hαRm_ne hBI_ne
    rw [hαRm_card, hcBI] at hge
    exact hge
  have hB_card : K + T - 1 ≤ (blueBlockSet αI βR).card := card_blueBlockSet_ge hK hL hT hvalid
  have hCm_eq : Cm = idxM.biUnion (fun i : Fin T ↦ (Finset.univ.image βI).image (αR i + ·)) := by
    ext z
    simp only [Cm, αRm, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨ℓ, rfl⟩, rfl⟩
      exact ⟨i, hi, βI ℓ, ⟨ℓ, rfl⟩, rfl⟩
    · rintro ⟨i, hi, _, ⟨ℓ, rfl⟩, rfl⟩
      exact ⟨αR i, ⟨i, hi, rfl⟩, βI ℓ, ⟨ℓ, rfl⟩, rfl⟩
  have hinter_eq : blueBlockSet αI βR ∩ Cm =
      idxM.biUnion (fun i : Fin T ↦
        blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·))) := by
    rw [hCm_eq]
    ext z
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    tauto
  have hinter_card : (blueBlockSet αI βR ∩ Cm).card ≤ m * min L T := by
    rw [hinter_eq]
    calc
      (idxM.biUnion (fun i : Fin T ↦
          blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·)))).card ≤
          ∑ i ∈ idxM, (blueBlockSet αI βR ∩ ((Finset.univ.image βI).image (αR i + ·))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ idxM, min L T :=
        Finset.sum_le_sum fun i _ ↦ card_blueBlockSet_inter_row_le hK hL hinj i
      _ = m * min L T := by simp [hidxM_card]
  have hunion_le : (blueBlockSet αI βR ∪ Cm).card ≤
      (blueBlockSet αI βR ∪ greenBlockSet αR βI).card :=
    Finset.card_le_card (Finset.union_subset_union_right hCm_sub)
  have hie := Finset.card_union_add_card_inter (blueBlockSet αI βR) Cm
  omega

/-- Third precomputation server lower bound: for every `1 ≤ m ≤ T`,
`K * L + K + L + T + m - 2 - m * min K (min L T) ≤ precompServerCount`. -/
theorem precompBound_three {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR)
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m ≤ T) :
    K * L + K + L + T + m - 2 - m * min K (min L T) ≤ precompServerCount αI αR βI βR := by
  rcases le_total (min L T) (min K T) with hle | hge
  · have hmin : min K (min L T) = min L T := by omega
    rw [hmin]
    exact precompBound_three_left hK hL hT hm1 hmT hvalid
  · have hmin : min K (min L T) = min K T := by omega
    rw [hmin]
    have hsym := precompBound_three_left hL hK hT hm1 hmT (isValidPrecompDegreeTable_swap hvalid)
    rw [precompServerCount_swap hvalid] at hsym
    have hmul : L * K = K * L := Nat.mul_comm L K
    rw [hmul] at hsym
    omega

/-- Monotonicity in `m`: the third lower bound is strongest at `m = 1` (proved for all `m ≥ 1`). -/
theorem precompBound_three_le_one {K L T m : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hm1 : 1 ≤ m) :
    K * L + K + L + T + m - 2 - m * min K (min L T) ≤
      K * L + K + L + T - 1 - min K (min L T) := by
  set x := min K (min L T)
  have hx1 : 1 ≤ x := by omega
  have hmul : (m - 1) * 1 ≤ (m - 1) * x := Nat.mul_le_mul_left (m - 1) hx1
  have hexp : m * x = (m - 1) * x + x := by
    calc
      m * x = (m - 1 + 1) * x := by congr 1; omega
      _ = (m - 1) * x + x := by ring
  omega

/-- Comparison between the third lower bound at `m = 1` and the first lower bound: the bound at
`m = 1` is always at least the first bound, and strictly stronger if and only if `T < min K L`. -/
theorem precompBound_one_le_three_at_one {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    K * L + max K L + T - 1 ≤ K * L + K + L + T - 1 - min K (min L T) ∧
      (K * L + max K L + T - 1 < K * L + K + L + T - 1 - min K (min L T) ↔ T < min K L) := by
  omega

/-- Combined lower bound from the three bounds in the precomputation setting. -/
@[expose] def precompTheorem3LowerBound (K L T : ℕ) : ℕ :=
  max (max (K * L + max K L + T - 1) (if 2 ≤ min K (min L T) then K * L + max K L + T else 0))
    (K * L + K + L + T - 1 - min K (min L T))

/-- Unfolding lemma for `precompTheorem3LowerBound`. -/
theorem precompTheorem3LowerBound_def (K L T : ℕ) :
    precompTheorem3LowerBound K L T =
      max (max (K * L + max K L + T - 1) (if 2 ≤ min K (min L T) then K * L + max K L + T else 0))
        (K * L + K + L + T - 1 - min K (min L T)) :=
  rfl

/-- Every valid precomputation degree table requires at least `precompTheorem3LowerBound K L T`
servers. -/
theorem precompTheorem3LowerBound_le {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    precompTheorem3LowerBound K L T ≤ precompServerCount αI αR βI βR := by
  rw [precompTheorem3LowerBound_def]
  refine max_le (max_le (precompBound_one hK hL hT hvalid) ?_) ?_
  · split_ifs with h2
    · exact precompBound_two hK hL hT h2 hvalid
    · exact Nat.zero_le _
  · have hb3 := precompBound_three hK hL hT hvalid (le_refl 1) hT
    have hrew : K * L + K + L + T - 1 - min K (min L T) =
        K * L + K + L + T + 1 - 2 - 1 * min K (min L T) := by omega
    rw [hrew]
    exact hb3

/-! ### Theorem 4: Closed-Form $\mathsf{GASP}_{\mathrm{small}}$ Count and Sharp Characterization -/

private lemma blueBlockSet_gaspOne {K L T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) :
    blueBlockSet (gaspAlphaI K) (gaspBetaR K L T) =
      Finset.Icc (K * L : ℤ) ((K * L : ℤ) + (K : ℤ) + (T : ℤ) - 2) := by
  ext z
  simp only [mem_blueBlockSet_iff, gaspAlphaI_apply, gaspBetaR_apply, Finset.mem_Icc]
  constructor
  · rintro ⟨k, t, rfl⟩
    have hk := k.2
    have ht := t.2
    omega
  · intro ⟨hlo, hhi⟩
    set d : ℕ := (z - (K * L : ℤ)).toNat
    have hd_cast : (d : ℤ) = z - (K * L : ℤ) := Int.toNat_of_nonneg (by omega)
    by_cases hdk : d < K
    · refine ⟨⟨d, hdk⟩, ⟨0, by omega⟩, ?_⟩
      simp only [Nat.cast_zero, add_zero]
      omega
    · refine ⟨⟨K - 1, by omega⟩, ⟨d - (K - 1), by omega⟩, ?_⟩
      change ((K - 1 : ℕ) : ℤ) + ((K * L : ℤ) + ((d - (K - 1) : ℕ) : ℤ)) = z
      have hcast1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
      have hcast2 : ((d - (K - 1) : ℕ) : ℤ) = (d : ℤ) - ((K : ℤ) - 1) := by omega
      omega

private lemma greenBlockSet_gaspOne {K L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) :
    greenBlockSet (gaspAlphaR K L T 1) (gaspBetaI K L) =
      (Finset.Icc (0 : ℤ) ((T : ℤ) + (L : ℤ) - 2)).image (fun m ↦ (K * L : ℤ) + (K : ℤ) * m) := by
  ext z
  simp only [mem_greenBlockSet_iff, gaspAlphaR_apply, gaspBetaI_apply, Nat.div_one, Nat.mod_one,
    Nat.cast_zero, add_zero, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨t, ℓ, rfl⟩
    have ht := t.2
    have hℓ := ℓ.2
    refine ⟨(t.1 : ℤ) + (ℓ.1 : ℤ), ⟨by omega, by omega⟩, ?_⟩
    ring
  · rintro ⟨m, ⟨hm0, hmhi⟩, rfl⟩
    set n : ℕ := m.toNat
    have hn_cast : (n : ℤ) = m := Int.toNat_of_nonneg hm0
    by_cases hnt : n < T
    · refine ⟨⟨n, hnt⟩, ⟨0, by omega⟩, ?_⟩
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [hn_cast]
      ring
    · refine ⟨⟨T - 1, by omega⟩, ⟨n - (T - 1), by omega⟩, ?_⟩
      have hcast1 : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
      have hcast2 : ((n - (T - 1) : ℕ) : ℤ) = (n : ℤ) - ((T : ℤ) - 1) := by omega
      rw [hcast1, hcast2]
      calc
        (K * L : ℤ) + ((T : ℤ) - 1) * (K : ℤ) + (K : ℤ) * ((n : ℤ) - ((T : ℤ) - 1)) =
            (K * L : ℤ) + (K : ℤ) * (n : ℤ) := by ring
        _ = (K * L : ℤ) + (K : ℤ) * m := by rw [hn_cast]

private lemma card_union_gaspOne {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    (blueBlockSet (gaspAlphaI K) (gaspBetaR K L T) ∪
      greenBlockSet (gaspAlphaR K L T 1) (gaspBetaI K L)).card =
      K + L + 2 * T - 2 - (2 + ((T : ℤ) - 2) / (K : ℤ)).toNat := by
  rw [blueBlockSet_gaspOne hK hT, greenBlockSet_gaspOne hL hT]
  set B := Finset.Icc (K * L : ℤ) ((K * L : ℤ) + (K : ℤ) + (T : ℤ) - 2)
  set G := (Finset.Icc (0 : ℤ) ((T : ℤ) + (L : ℤ) - 2)).image
    (fun m ↦ (K * L : ℤ) + (K : ℤ) * m)
  have hKpos : (0 : ℤ) < (K : ℤ) := by omega
  have hinj : Function.Injective (fun m : ℤ ↦ (K * L : ℤ) + (K : ℤ) * m) := by
    intro m₁ m₂ hEq
    have hmul : (K : ℤ) * m₁ = (K : ℤ) * m₂ := by linarith
    exact mul_left_cancel₀ (ne_of_gt hKpos) hmul
  have hB_card : B.card = K + T - 1 := by
    rw [Int.card_Icc]
    omega
  have hG_card : G.card = T + L - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    omega
  set q : ℤ := 1 + ((T : ℤ) - 2) / (K : ℤ)
  have hq_nonneg : 0 ≤ q := by
    have hdiv : (-1 : ℤ) ≤ ((T : ℤ) - 2) / (K : ℤ) := by
      have : (-1 : ℤ) * (K : ℤ) ≤ (T : ℤ) - 2 := by omega
      exact (Int.le_ediv_iff_mul_le hKpos).mpr this
    omega
  have hq_le_TL : q ≤ (T : ℤ) + (L : ℤ) - 2 := by
    have hdiv : ((T : ℤ) - 2) / (K : ℤ) ≤ (T : ℤ) - 2 := by
      rcases eq_or_lt_of_le hT with rfl | hT2
      · simp only [Nat.cast_one]
        have hneg1 : ((1 : ℤ) - 2) / (K : ℤ) = -1 := by
          apply le_antisymm
          · exact (Int.ediv_le_iff_le_mul hKpos).mpr (by omega)
          · exact (Int.le_ediv_iff_mul_le hKpos).mpr (by omega)
        omega
      · exact Int.ediv_le_self (K : ℤ) (by omega)
    omega
  have hinter_eq : B ∩ G =
      (Finset.Icc (0 : ℤ) q).image (fun m ↦ (K * L : ℤ) + (K : ℤ) * m) := by
    ext z
    simp only [B, G, Finset.mem_inter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hz_lo, hz_hi⟩, m, ⟨hm0, hm_hi⟩, rfl⟩
      refine ⟨m, ⟨hm0, ?_⟩, rfl⟩
      have hmul : (K : ℤ) * m ≤ (K : ℤ) + (T : ℤ) - 2 := by linarith
      have hle_div : m ≤ ((K : ℤ) + (T : ℤ) - 2) / (K : ℤ) :=
        (Int.le_ediv_iff_mul_le hKpos).mpr (by linarith)
      have hdiv_shift : ((K : ℤ) + (T : ℤ) - 2) / (K : ℤ) = q := by
        have : (K : ℤ) + (T : ℤ) - 2 = ((T : ℤ) - 2) + (K : ℤ) * 1 := by ring
        rw [this, Int.add_mul_ediv_left _ _ (ne_of_gt hKpos)]
        omega
      omega
    · rintro ⟨m, ⟨hm0, hmq⟩, rfl⟩
      have hdiv_shift : ((K : ℤ) + (T : ℤ) - 2) / (K : ℤ) = q := by
        have : (K : ℤ) + (T : ℤ) - 2 = ((T : ℤ) - 2) + (K : ℤ) * 1 := by ring
        rw [this, Int.add_mul_ediv_left _ _ (ne_of_gt hKpos)]
        omega
      have hmul : m * (K : ℤ) ≤ (K : ℤ) + (T : ℤ) - 2 :=
        (Int.le_ediv_iff_mul_le hKpos).mp (by omega)
      refine ⟨⟨?_, ?_⟩, m, ⟨hm0, by omega⟩, rfl⟩
      · have : 0 ≤ (K : ℤ) * m := mul_nonneg (le_of_lt hKpos) hm0
        linarith
      · linarith
  have hinter_card : (B ∩ G).card = (2 + ((T : ℤ) - 2) / (K : ℤ)).toNat := by
    rw [hinter_eq, Finset.card_image_of_injective _ hinj, Int.card_Icc]
    congr 1
    dsimp only [q]
    omega
  have hie := Finset.card_union_add_card_inter B G
  omega

private lemma gaspPrecompServers_one_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    gaspPrecompServers K L T 1 =
      if T = 1 then K * L + K + L - 1
      else K * L + K + L + 2 * T - 4 - (T - 2) / K := by
  rw [gaspPrecompServers_def,
    precompServerCount_eq_add_union (gasp_isValidDegreeTable (le_refl 1) hK).toPrecomp,
    card_union_gaspOne hK hL hT]
  split_ifs with hT1
  · subst hT1
    simp only [Nat.cast_one]
    have hKpos : (0 : ℤ) < (K : ℤ) := by omega
    have hdiv_neg : ((1 : ℤ) - 2) / (K : ℤ) = -1 := by
      apply le_antisymm
      · exact (Int.ediv_le_iff_le_mul hKpos).mpr (by omega)
      · exact (Int.le_ediv_iff_mul_le hKpos).mpr (by omega)
    rw [hdiv_neg]
    omega
  · have hT2 : 2 ≤ T := by omega
    have hcast_num : ((T : ℤ) - 2) = ((T - 2 : ℕ) : ℤ) := by omega
    rw [hcast_num, ← Int.natCast_ediv]
    have hcast_sum : (2 + (((T - 2) / K : ℕ) : ℤ)).toNat = 2 + (T - 2) / K := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_add, Int.toNat_natCast]
    rw [hcast_sum]
    set Q := (T - 2) / K
    have hQ_le : Q ≤ T - 2 := Nat.div_le_self (T - 2) K
    have hsub1 : K + L + 2 * T - 2 - (2 + Q) = K + L + 2 * T - (4 + Q) := by
      simp only [Nat.sub_sub]
      congr 1
      ring
    rw [hsub1, ← Nat.add_sub_assoc (by omega)]
    simp only [Nat.sub_sub, add_assoc]

private lemma symmGaspPrecompServers_one_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    symmGaspPrecompServers K L T 1 =
      if T = 1 then K * L + K + L - 1
      else K * L + K + L + 2 * T - 4 - (T - 2) / min K L := by
  rw [symmGaspPrecompServers_def, gaspPrecompServers_one_eq hK hL hT,
    gaspPrecompServers_one_eq hL hK hT]
  split_ifs with hT1
  · have hmul : L * K = K * L := Nat.mul_comm L K
    rw [hmul]
    omega
  · have hmul : L * K = K * L := Nat.mul_comm L K
    rw [hmul]
    rcases le_total K L with hKL | hLK
    · have hmin : min K L = K := min_eq_left hKL
      have hdiv : (T - 2) / L ≤ (T - 2) / K := Nat.div_le_div_left hKL (by omega)
      rw [hmin]
      omega
    · have hmin : min K L = L := min_eq_right hLK
      have hdiv : (T - 2) / K ≤ (T - 2) / L := Nat.div_le_div_left hLK (by omega)
      rw [hmin]
      omega

private lemma add_max_add_left (P A B : ℕ) : max (P + A) (P + B) = P + max A B := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private lemma symmGaspPrecompServers_one_split {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    symmGaspPrecompServers K L T 1 =
      K * L + (if T = 1 then K + L - 1 else K + L + 2 * T - 4 - (T - 2) / min K L) := by
  rw [symmGaspPrecompServers_one_eq hK hL hT]
  by_cases hT1 : T = 1
  · subst hT1
    simp only [↓reduceIte, add_assoc]
    rw [Nat.add_sub_assoc (by omega)]
  · simp only [hT1, ↓reduceIte]
    have hT2 : 2 ≤ T := by omega
    have hdiv : (T - 2) / min K L ≤ T - 2 := Nat.div_le_self (T - 2) (min K L)
    have h1 : K * L + K + L + 2 * T = K * L + (K + L + 2 * T) := by ring
    rw [h1, Nat.add_sub_assoc (by omega), Nat.add_sub_assoc (by omega)]

private lemma precompTheorem3LowerBound_split {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    precompTheorem3LowerBound K L T =
      K * L +
        max (max (max K L + T - 1) (if 2 ≤ min K (min L T) then max K L + T else 0))
          (K + L + T - 1 - min K (min L T)) := by
  rw [precompTheorem3LowerBound_def]
  have h1 : K * L + max K L + T - 1 = K * L + (max K L + T - 1) := by
    rw [add_assoc, Nat.add_sub_assoc (by omega)]
  have h2 :
      max (K * L + (max K L + T - 1))
          (if 2 ≤ min K (min L T) then K * L + max K L + T else 0) =
        K * L + max (max K L + T - 1) (if 2 ≤ min K (min L T) then max K L + T else 0) := by
    by_cases hm : 2 ≤ min K (min L T)
    · simp only [hm, ↓reduceIte, add_assoc]
      exact add_max_add_left (K * L) (max K L + T - 1) (max K L + T)
    · simp only [hm, ↓reduceIte, Nat.max_zero]
  have hmin_le : min K (min L T) ≤ K := min_le_left K (min L T)
  have h3 :
      K * L + K + L + T - 1 - min K (min L T) =
        K * L + (K + L + T - 1 - min K (min L T)) := by
    have hKL : K * L + K + L + T = K * L + (K + L + T) := by ring
    rw [hKL, Nat.add_sub_assoc (by omega), Nat.add_sub_assoc (by omega)]
  rw [h1, h2, h3, add_max_add_left]

private lemma optimalityGap_reduced_iff_of_le {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hKL : K ≤ L) :
    (if T = 1 then K + L - 1 else K + L + 2 * T - 4 - (T - 2) / min K L) =
      max (max (max K L + T - 1) (if 2 ≤ min K (min L T) then max K L + T else 0))
        (K + L + T - 1 - min K (min L T)) ↔
      K = 1 ∨ L = 1 ∨ T = 1 ∨ (T = 2 ∧ min K L = 2) := by
  rw [min_eq_left hKL, max_eq_right hKL]
  by_cases hT1 : T = 1
  · subst hT1
    have hminK1 : min K (min L 1) = 1 := by
      simp only [Nat.min_def]
      split_ifs <;> omega
    simp only [↓reduceIte, hminK1, Nat.add_sub_cancel]
    rw [ite_eq_right_iff.mpr (by omega), Nat.max_zero, max_eq_right (by omega)]
    tauto
  · simp only [hT1, ↓reduceIte]
    have hT2 : 2 ≤ T := by omega
    by_cases hK1 : K = 1
    · subst hK1
      have hmin1 : min 1 (min L T) = 1 := by
        simp only [Nat.min_def]
        split_ifs <;> omega
      rw [hmin1, Nat.div_one, ite_eq_right_iff.mpr (by omega), Nat.max_zero]
      have hlhs : 1 + L + 2 * T - 4 - (T - 2) = L + T - 1 := by omega
      have hrhs : 1 + L + T - 1 - 1 = L + T - 1 := by omega
      rw [hlhs, hrhs, max_self]
      tauto
    · have hK2 : 2 ≤ K := by omega
      have hm2 : 2 ≤ min K (min L T) := by
        simp only [Nat.min_def]
        split_ifs <;> omega
      rw [ite_eq_left_iff.mpr (by omega), max_eq_right (by omega : L + T - 1 ≤ L + T)]
      by_cases hT_eq_2 : T = 2
      · subst hT_eq_2
        have hminK2 : min K (min L 2) = 2 := by
          simp only [Nat.min_def]
          split_ifs <;> omega
        have hdiv0 : (2 - 2) / K = 0 := by simp
        rw [hminK2, hdiv0]
        have hlhs : K + L + 2 * 2 - 4 - 0 = K + L := by omega
        have hrhs : K + L + 2 - 1 - 2 = K + L - 1 := by omega
        rw [hlhs, hrhs]
        constructor
        · intro h
          rcases le_total (L + 2) (K + L - 1) with hle | hge
          · rw [max_eq_right hle] at h
            exfalso
            omega
          · rw [max_eq_left hge] at h
            have hK2' : K = 2 := by omega
            exact Or.inr (Or.inr (Or.inr ⟨rfl, hK2'⟩))
        · intro h
          rcases h with rfl | rfl | hFalse | ⟨_, rfl⟩
          · omega
          · omega
          · exact False.elim hFalse
          · rw [max_eq_left (by omega : 2 + L - 1 ≤ L + 2)]
            omega
      · have hT3 : 3 ≤ T := by omega
        have hdiv_le : (T - 2) / K ≤ (T - 2) / 2 := Nat.div_le_div_left hK2 (by omega)
        have hlt1 : L + T < K + L + 2 * T - 4 - (T - 2) / K := by omega
        have hlt2 : K + L + T - 1 - min K (min L T) < K + L + 2 * T - 4 - (T - 2) / K := by
          simp only [Nat.min_def]
          split_ifs <;> omega
        refine ⟨fun h ↦ absurd h (ne_of_gt (max_lt hlt1 hlt2)), fun h ↦ ?_⟩
        exfalso
        rcases h with rfl | rfl | ⟨⟩ | ⟨hT2', _⟩ <;> omega

private lemma optimalityGap_reduced_iff {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    (if T = 1 then K + L - 1 else K + L + 2 * T - 4 - (T - 2) / min K L) =
      max (max (max K L + T - 1) (if 2 ≤ min K (min L T) then max K L + T else 0))
        (K + L + T - 1 - min K (min L T)) ↔
      K = 1 ∨ L = 1 ∨ T = 1 ∨ (T = 2 ∧ min K L = 2) := by
  rcases le_total K L with hKL | hLK
  · exact optimalityGap_reduced_iff_of_le hK hL hT hKL
  · have hsym := optimalityGap_reduced_iff_of_le hL hK hT hLK
    have hmin : min L K = min K L := Nat.min_comm L K
    have hmax : max L K = max K L := Nat.max_comm L K
    have hmin3 : min L (min K T) = min K (min L T) := Nat.min_left_comm L K T
    have hadd : L + K = K + L := Nat.add_comm L K
    rw [hmin, hmax, hmin3, hadd] at hsym
    exact hsym.trans (by tauto)

/-- Sharp characterization of when `\widehat{N}_{small}^{pre}(K, L, T)` achieves the combined
lower bound: this holds if and only if `K = 1` or `L = 1` or `T = 1` or
`(T = 2 ∧ min K L = 2)`. -/
theorem optimalityGap_iff {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    symmGaspPrecompServers K L T 1 = precompTheorem3LowerBound K L T ↔
      K = 1 ∨ L = 1 ∨ T = 1 ∨ (T = 2 ∧ min K L = 2) := by
  rw [symmGaspPrecompServers_one_split hK hL hT, precompTheorem3LowerBound_split hK hL hT,
    Nat.add_left_cancel_iff]
  exact optimalityGap_reduced_iff hK hL hT

/-- **Theorem 4 (`\label{thm:OptimalityGap}`)**: if `K = 1` or `L = 1` or `T = 1`, or if
`T = 2` and `min K L = 2`, then `\widehat{N}_{\mathrm{small}}^{\mathrm{pre}}` achieves the
lower bounds of Theorem 3 (`precompTheorem3LowerBound`). -/
theorem optimalityGap {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (h : K = 1 ∨ L = 1 ∨ T = 1 ∨ (T = 2 ∧ min K L = 2)) :
    symmGaspPrecompServers K L T 1 = precompTheorem3LowerBound K L T :=
  (optimalityGap_iff hK hL hT).mpr h

/-- Witness at `(K, L, T) = (3, 3, 2)` illustrating the necessity of `min K L = 2` when `T = 2`
in Theorem 4: `\widehat{N}_{\mathrm{small}}^{\mathrm{pre}}(3, 3, 2) = 15` while
`precompTheorem3LowerBound 3 3 2 = 14` (`14 < 15`). -/
theorem optimalityGap_not_achieved_332 :
    symmGaspPrecompServers 3 3 2 1 = 15 ∧
      precompTheorem3LowerBound 3 3 2 = 14 ∧
      precompTheorem3LowerBound 3 3 2 < symmGaspPrecompServers 3 3 2 1 := by
  have hsym : symmGaspPrecompServers 3 3 2 1 = 15 := by
    rw [symmGaspPrecompServers_one_eq (by omega) (by omega) (by omega)]
    decide
  have hlb : precompTheorem3LowerBound 3 3 2 = 14 := by
    rw [precompTheorem3LowerBound_def]
    decide
  omega

end Papers.arxiv_2405_06121
