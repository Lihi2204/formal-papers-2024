module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18177.Defs

import Papers.arxiv_2405_18177.ResistanceEnergy
import Papers.arxiv_2405_18177.SpectralInertia
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Average Resistance Degree Bounds for Resistance Energy and Spectral Radius

Formalizes the extremal average-resistance-degree bounds on `ρ_1(G)` and `E_R(G)`
(Theorems `upperbd`, `lowerbd`, and Corollary) from Section 4 (*Resistance Energy*) of Haritha T
and Chithra A, "On the resistance regular graphs" (`arXiv:2405.18177`).

## Main declarations

- **Index-pair domain helper**: `univ_offDiag_nonempty`.
- **Upper and lower spectral radius bounds**: `resSpectralRadius_le_sup'_sqrt_mul_avgResDegree`,
  `resSpectralRadius_eq_sup'_sqrt_mul_avgResDegree_iff`,
  `inf'_sqrt_mul_avgResDegree_le_resSpectralRadius`,
  `inf'_sqrt_mul_avgResDegree_eq_resSpectralRadius_iff`.
- **Resistance energy corollary**: `resEnergy_avgResDegree_bounds`.

## Source correspondence

- `resreg.tex:552-660` (`\label{upperbd}`, `\label{lowerbd}`, and corollary):
  `resSpectralRadius_le_sup'_sqrt_mul_avgResDegree`,
  `resSpectralRadius_eq_sup'_sqrt_mul_avgResDegree_iff`,
  `inf'_sqrt_mul_avgResDegree_le_resSpectralRadius`,
  `inf'_sqrt_mul_avgResDegree_eq_resSpectralRadius_iff`, `resEnergy_avgResDegree_bounds`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Matrix

section AverageResistanceBounds

/-- For a nontrivial finite type `V`, `(Finset.univ : Finset V).offDiag` is nonempty. -/
theorem univ_offDiag_nonempty {V : Type*} [Fintype V] [Nontrivial V] :
    (Finset.univ : Finset V).offDiag.Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩

private lemma isResRegular_of_card_eq_two {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2) (G : SimpleGraph V) : IsResRegular G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [isResRegular_iff_all_eq]
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hd : ∀ a b : V, a ≠ b → resDegree G a = resDist G a b := fun a b hab ↦ by
      have hp : ({a, b} : Finset V) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, hcard])
      rw [resDegree_def, ← hp, Finset.sum_pair hab, resDist_self, zero_add]
    rw [hd i j hij, hd j i (Ne.symm hij), resDist_symm]

private lemma sum_erase_resDist_mul_resDegree_sub {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ}
    (hRv : resMatrix G *ᵥ v = resSpectralRadius G • v) (u : V) (M : ℝ) :
    ∑ i ∈ Finset.univ.erase u,
        resDist G u i * resDegree G i * (M - v i / resDegree G i) =
      (avgResDegree G u * M - resSpectralRadius G * (v u / resDegree G u)) *
        resDegree G u := by
  have hrow := congrFun hRv u
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, resMatrix_apply] at hrow
  have h1 : ∑ i ∈ Finset.univ.erase u,
      resDist G u i * resDegree G i * (v i / resDegree G i) =
      resSpectralRadius G * resDegree G u * (v u / resDegree G u) := by
    rw [mul_assoc, mul_div_cancel₀ _ (resDegree_pos hG u).ne', ← hrow,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), resDist_self, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, mul_div_cancel₀ _ (resDegree_pos hG i).ne']
  have h2 : ∑ i ∈ Finset.univ.erase u, resDist G u i * resDegree G i * M =
      secondResDegree G u * M := by
    rw [← Finset.sum_mul, secondResDegree_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), resDist_self, zero_mul,
      zero_add]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h2, h1, avgResDegree_def]
  field_simp [(resDegree_pos hG u).ne']

private lemma row_le_of_forall_erase_le {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ}
    (hRv : resMatrix G *ᵥ v = resSpectralRadius G • v) {u : V} {M : ℝ}
    (hM : ∀ i ∈ Finset.univ.erase u, v i / resDegree G i ≤ M) :
    resSpectralRadius G * (v u / resDegree G u) ≤ avgResDegree G u * M := by
  have hnn : 0 ≤ (avgResDegree G u * M - resSpectralRadius G * (v u / resDegree G u)) *
      resDegree G u := by
    rw [← sum_erase_resDist_mul_resDegree_sub hG hRv u M]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg
      (mul_nonneg (resDist_nonneg G u i) (resDegree_nonneg G i)) (sub_nonneg.mpr (hM i hi))
  have hdiv := nonneg_of_mul_nonneg_left hnn (resDegree_pos hG u)
  linarith

private lemma eq_of_row_eq_of_forall_erase_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ}
    (hRv : resMatrix G *ᵥ v = resSpectralRadius G • v) {u : V} {M : ℝ}
    (hM : ∀ i ∈ Finset.univ.erase u, v i / resDegree G i ≤ M)
    (heq : resSpectralRadius G * (v u / resDegree G u) = avgResDegree G u * M) :
    ∀ i : V, i ≠ u → v i / resDegree G i = M := by
  have hsum0 : ∑ i ∈ Finset.univ.erase u,
      resDist G u i * resDegree G i * (M - v i / resDegree G i) = 0 := by
    rw [sum_erase_resDist_mul_resDegree_sub hG hRv u M, heq, sub_self, zero_mul]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg
    (mul_nonneg (resDist_nonneg G u i) (resDegree_nonneg G i))
    (sub_nonneg.mpr (hM i hi))).mp hsum0
  intro i hiu
  have hm := hterm0 i (Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ i⟩)
  have hpos := mul_pos (resDist_pos_of_ne hG hiu.symm) (resDegree_pos hG i)
  linarith [(mul_eq_zero.mp hm).resolve_left hpos.ne']

private lemma row_ge_of_forall_erase_ge {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ}
    (hRv : resMatrix G *ᵥ v = resSpectralRadius G • v) {u : V} {M : ℝ}
    (hM : ∀ i ∈ Finset.univ.erase u, M ≤ v i / resDegree G i) :
    avgResDegree G u * M ≤ resSpectralRadius G * (v u / resDegree G u) := by
  have hnp : (avgResDegree G u * M - resSpectralRadius G * (v u / resDegree G u)) *
      resDegree G u ≤ 0 := by
    rw [← sum_erase_resDist_mul_resDegree_sub hG hRv u M]
    exact Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (resDist_nonneg G u i) (resDegree_nonneg G i)) (sub_nonpos.mpr (hM i hi))
  have hdiv := nonpos_of_mul_nonpos_left hnp (resDegree_pos hG u)
  linarith

private lemma eq_of_row_eq_of_forall_erase_ge {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ}
    (hRv : resMatrix G *ᵥ v = resSpectralRadius G • v) {u : V} {M : ℝ}
    (hM : ∀ i ∈ Finset.univ.erase u, M ≤ v i / resDegree G i)
    (heq : avgResDegree G u * M = resSpectralRadius G * (v u / resDegree G u)) :
    ∀ i : V, i ≠ u → v i / resDegree G i = M := by
  have hsum0 : ∑ i ∈ Finset.univ.erase u,
      resDist G u i * resDegree G i * (v i / resDegree G i - M) = 0 := by
    have hs := sum_erase_resDist_mul_resDegree_sub hG hRv u M
    have hneg : ∑ i ∈ Finset.univ.erase u,
        resDist G u i * resDegree G i * (v i / resDegree G i - M) =
        -(∑ i ∈ Finset.univ.erase u,
          resDist G u i * resDegree G i * (M - v i / resDegree G i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg, hs, heq, sub_self, zero_mul, neg_zero]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg
    (mul_nonneg (resDist_nonneg G u i) (resDegree_nonneg G i))
    (sub_nonneg.mpr (hM i hi))).mp hsum0
  intro i hiu
  have hm := hterm0 i (Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ i⟩)
  have hpos := mul_pos (resDist_pos_of_ne hG hiu.symm) (resDegree_pos hG i)
  linarith [(mul_eq_zero.mp hm).resolve_left hpos.ne']

private lemma isPseudoResRegular_of_const_off_two {V : Type*} [Fintype V]
    (hn3 : 3 ≤ Fintype.card V) {G : SimpleGraph V} (hG : G.Connected) {v : V → ℝ}
    (hv_pos : ∀ i, 0 < v i) (hRv : resMatrix G *ᵥ v = resSpectralRadius G • v)
    {p q : V} (hy_q : ∀ i : V, i ≠ p → v i / resDegree G i = v q / resDegree G q)
    (hy_p : ∀ i : V, i ≠ q → v i / resDegree G i = v p / resDegree G p) :
    IsPseudoResRegular G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hk⟩ : (Finset.univ \ ({p, q} : Finset V)).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h ↦ by
      have := (Finset.card_le_card h).trans Finset.card_le_two
      rw [Finset.card_univ] at this; omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hk
  have hpq : v p / resDegree G p = v q / resDegree G q :=
    (hy_p k hk.2).symm.trans (hy_q k hk.1)
  have hy_const : ∀ i : V, v i / resDegree G i = v p / resDegree G p := fun i ↦ by
    by_cases hip : i = p
    · subst hip; rfl
    · exact (hy_q i hip).trans hpq.symm
  have hv_eq : v = (v p / resDegree G p) • resDegree G := by
    ext i; rw [Pi.smul_apply, smul_eq_mul, ← hy_const i]
    exact (div_mul_cancel₀ _ (resDegree_pos hG i).ne').symm
  have hR_deg : resMatrix G *ᵥ resDegree G = resSpectralRadius G • resDegree G := by
    rw [hv_eq, Matrix.mulVec_smul, smul_comm] at hRv
    exact smul_right_injective (V → ℝ)
      (div_pos (hv_pos p) (resDegree_pos hG p)).ne' hRv
  refine (isPseudoResRegular_def G).mpr ⟨resSpectralRadius G, ?_⟩
  rw [isPseudoResRegularOf_iff]
  intro i
  rw [avgResDegree_def, secondResDegree_eq_mulVec, hR_deg, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (resDegree_pos hG i).ne']

private lemma sqrt_mul_avgResDegree_eq_of_isPseudoResRegular {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hpr : IsPseudoResRegular G)
    (x : V × V) :
    Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2) = resSpectralRadius G := by
  obtain ⟨k, hk⟩ := (isPseudoResRegular_def G).mp hpr
  have hk_eq : k = resSpectralRadius G := (hk.isResRegularOf hG).resSpectralRadius_eq.symm
  rw [(isPseudoResRegularOf_iff G k).mp hk x.1, (isPseudoResRegularOf_iff G k).mp hk x.2,
    hk_eq, ← sq, Real.sqrt_sq (resSpectralRadius_pos hG).le]

/-- **Theorem `upperbd` (`resreg.tex:552-557`, inequality)**:
`ρ_1(G) ≤ max_{i ≠ j} √(R̄_i * R̄_j)`. -/
theorem resSpectralRadius_le_sup'_sqrt_mul_avgResDegree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resSpectralRadius G ≤
      (Finset.univ : Finset V).offDiag.sup' univ_offDiag_nonempty
        (fun p ↦ Real.sqrt (avgResDegree G p.1 * avgResDegree G p.2)) := by
  classical
  obtain ⟨r, -, v, hv_pos, hRv⟩ := (isIrreducible_resMatrix hG).exists_mulVec_eq_smul
  obtain rfl : r = resSpectralRadius G := (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
  let y : V → ℝ := fun i ↦ v i / resDegree G i
  have hy_pos : ∀ i, 0 < y i := fun i ↦ div_pos (hv_pos i) (resDegree_pos hG i)
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have herase_ne : (Finset.univ.erase p).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne p
    exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
  obtain ⟨q, hq_mem, hq⟩ := Finset.exists_max_image (Finset.univ.erase p) y herase_ne
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq_mem
  have hp_row : resSpectralRadius G * y p ≤ avgResDegree G p * y q :=
    row_le_of_forall_erase_le hG hRv hq
  have hq_row : resSpectralRadius G * y q ≤ avgResDegree G q * y p :=
    row_le_of_forall_erase_le hG hRv fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)
  have hsq : (resSpectralRadius G) ^ 2 ≤ avgResDegree G p * avgResDegree G q := by
    have hmul := mul_le_mul hp_row hq_row (mul_pos (resSpectralRadius_pos hG) (hy_pos q)).le
      (mul_pos (avgResDegree_pos hG p) (hy_pos q)).le
    have hypq : 0 < y p * y q := mul_pos (hy_pos p) (hy_pos q)
    nlinarith [hypq]
  have hsqrt : resSpectralRadius G ≤ Real.sqrt (avgResDegree G p * avgResDegree G q) :=
    Real.le_sqrt_of_sq_le hsq
  have hpq_mem : (p, q) ∈ (Finset.univ : Finset V).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hqp.symm⟩
  exact hsqrt.trans (Finset.le_sup'
    (f := fun x : V × V ↦ Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2)) hpq_mem)

/-- **Theorem `upperbd` (`resreg.tex:552-557`, equality)**:
`ρ_1(G) = max_{i ≠ j} √(R̄_i * R̄_j)` iff `G` is pseudo resistance regular. -/
theorem resSpectralRadius_eq_sup'_sqrt_mul_avgResDegree_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resSpectralRadius G =
        (Finset.univ : Finset V).offDiag.sup' univ_offDiag_nonempty
          (fun p ↦ Real.sqrt (avgResDegree G p.1 * avgResDegree G p.2)) ↔
      IsPseudoResRegular G := by
  classical
  constructor
  · intro heq
    by_cases hn2 : Fintype.card V = 2
    · exact (isResRegular_of_card_eq_two hn2 G).isPseudoResRegular hG
    · have hn3 : 3 ≤ Fintype.card V := by have := Fintype.one_lt_card (α := V); omega
      obtain ⟨r, -, v, hv_pos, hRv⟩ := (isIrreducible_resMatrix hG).exists_mulVec_eq_smul
      obtain rfl : r = resSpectralRadius G :=
        (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
      let y : V → ℝ := fun i ↦ v i / resDegree G i
      have hy_pos : ∀ i, 0 < y i := fun i ↦ div_pos (hv_pos i) (resDegree_pos hG i)
      obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
      have herase_ne : (Finset.univ.erase p).Nonempty := by
        obtain ⟨w, hw⟩ := exists_ne p
        exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
      obtain ⟨q, hq_mem, hq⟩ := Finset.exists_max_image (Finset.univ.erase p) y herase_ne
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq_mem
      have hpq_mem : (p, q) ∈ (Finset.univ : Finset V).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hqp.symm⟩
      have hsup_le : Real.sqrt (avgResDegree G p * avgResDegree G q) ≤ resSpectralRadius G := by
        rw [heq]
        exact Finset.le_sup'
          (f := fun x : V × V ↦ Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2)) hpq_mem
      have hp_row : resSpectralRadius G * y p ≤ avgResDegree G p * y q :=
        row_le_of_forall_erase_le hG hRv hq
      have hq_row : resSpectralRadius G * y q ≤ avgResDegree G q * y p :=
        row_le_of_forall_erase_le hG hRv fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)
      have hsq_le : avgResDegree G p * avgResDegree G q ≤ (resSpectralRadius G) ^ 2 := by
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsup_le 2
        rwa [Real.sq_sqrt (mul_pos (avgResDegree_pos hG p) (avgResDegree_pos hG q)).le] at h2
      have hprod_eq : (resSpectralRadius G * y p) * (resSpectralRadius G * y q) =
          (avgResDegree G p * y q) * (avgResDegree G q * y p) := by
        have h1 : (resSpectralRadius G * y p) * (resSpectralRadius G * y q) ≤
            (avgResDegree G p * y q) * (avgResDegree G q * y p) :=
          mul_le_mul hp_row hq_row (mul_pos (resSpectralRadius_pos hG) (hy_pos q)).le
            (mul_pos (avgResDegree_pos hG p) (hy_pos q)).le
        have h2 : (avgResDegree G p * y q) * (avgResDegree G q * y p) ≤
            (resSpectralRadius G * y p) * (resSpectralRadius G * y q) := by
          have hypq : 0 < y p * y q := mul_pos (hy_pos p) (hy_pos q)
          nlinarith [hsq_le, hypq]
        exact le_antisymm h1 h2
      have hp_eq : resSpectralRadius G * y p = avgResDegree G p * y q := by
        by_contra hne
        have hlt : resSpectralRadius G * y p < avgResDegree G p * y q := lt_of_le_of_ne hp_row hne
        have := mul_lt_mul hlt hq_row (mul_pos (resSpectralRadius_pos hG) (hy_pos q))
          (mul_pos (avgResDegree_pos hG p) (hy_pos q)).le
        linarith
      have hq_eq : resSpectralRadius G * y q = avgResDegree G q * y p := by
        rw [← hp_eq] at hprod_eq
        exact mul_left_cancel₀ (mul_pos (resSpectralRadius_pos hG) (hy_pos p)).ne' hprod_eq
      have hy_eq_q : ∀ i : V, i ≠ p → y i = y q :=
        eq_of_row_eq_of_forall_erase_le hG hRv hq hp_eq
      have hy_eq_p : ∀ i : V, i ≠ q → y i = y p :=
        eq_of_row_eq_of_forall_erase_le hG hRv (fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)) hq_eq
      exact isPseudoResRegular_of_const_off_two hn3 hG hv_pos hRv hy_eq_q hy_eq_p
  · intro hpr
    have hconst : ∀ x ∈ (Finset.univ : Finset V).offDiag,
        Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2) = resSpectralRadius G :=
      fun x _ ↦ sqrt_mul_avgResDegree_eq_of_isPseudoResRegular hG hpr x
    obtain ⟨x₀, hx₀⟩ := univ_offDiag_nonempty (V := V)
    refine le_antisymm ?_ ?_
    · exact (hconst x₀ hx₀).symm.trans_le (Finset.le_sup'
        (f := fun x : V × V ↦ Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2)) hx₀)
    · exact Finset.sup'_le _ _ fun x hx ↦ (hconst x hx).le

/-- **Theorem `lowerbd` (`resreg.tex:604-609`, inequality)**:
`min_{i ≠ j} √(R̄_i * R̄_j) ≤ ρ_1(G)`. -/
theorem inf'_sqrt_mul_avgResDegree_le_resSpectralRadius {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (Finset.univ : Finset V).offDiag.inf' univ_offDiag_nonempty
        (fun p ↦ Real.sqrt (avgResDegree G p.1 * avgResDegree G p.2)) ≤
      resSpectralRadius G := by
  classical
  obtain ⟨r, -, v, hv_pos, hRv⟩ := (isIrreducible_resMatrix hG).exists_mulVec_eq_smul
  obtain rfl : r = resSpectralRadius G := (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
  let y : V → ℝ := fun i ↦ v i / resDegree G i
  have hy_pos : ∀ i, 0 < y i := fun i ↦ div_pos (hv_pos i) (resDegree_pos hG i)
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  have herase_ne : (Finset.univ.erase p).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne p
    exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
  obtain ⟨q, hq_mem, hq⟩ := Finset.exists_min_image (Finset.univ.erase p) y herase_ne
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq_mem
  have hp_row : avgResDegree G p * y q ≤ resSpectralRadius G * y p :=
    row_ge_of_forall_erase_ge hG hRv hq
  have hq_row : avgResDegree G q * y p ≤ resSpectralRadius G * y q :=
    row_ge_of_forall_erase_ge hG hRv fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)
  have hsq : avgResDegree G p * avgResDegree G q ≤ (resSpectralRadius G) ^ 2 := by
    have hmul := mul_le_mul hp_row hq_row (mul_pos (avgResDegree_pos hG q) (hy_pos p)).le
      (mul_pos (resSpectralRadius_pos hG) (hy_pos p)).le
    have hypq : 0 < y p * y q := mul_pos (hy_pos p) (hy_pos q)
    nlinarith [hypq]
  have hsqrt : Real.sqrt (avgResDegree G p * avgResDegree G q) ≤ resSpectralRadius G :=
    Real.sqrt_le_iff.mpr ⟨(resSpectralRadius_pos hG).le, hsq⟩
  have hpq_mem : (p, q) ∈ (Finset.univ : Finset V).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hqp.symm⟩
  exact (Finset.inf'_le
    (f := fun x : V × V ↦ Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2)) hpq_mem).trans hsqrt

/-- **Theorem `lowerbd` (`resreg.tex:604-609`, equality)**:
`min_{i ≠ j} √(R̄_i * R̄_j) = ρ_1(G)` iff `G` is pseudo resistance regular. -/
theorem inf'_sqrt_mul_avgResDegree_eq_resSpectralRadius_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (Finset.univ : Finset V).offDiag.inf' univ_offDiag_nonempty
          (fun p ↦ Real.sqrt (avgResDegree G p.1 * avgResDegree G p.2)) =
        resSpectralRadius G ↔
      IsPseudoResRegular G := by
  classical
  constructor
  · intro heq
    by_cases hn2 : Fintype.card V = 2
    · exact (isResRegular_of_card_eq_two hn2 G).isPseudoResRegular hG
    · have hn3 : 3 ≤ Fintype.card V := by have := Fintype.one_lt_card (α := V); omega
      obtain ⟨r, -, v, hv_pos, hRv⟩ := (isIrreducible_resMatrix hG).exists_mulVec_eq_smul
      obtain rfl : r = resSpectralRadius G :=
        (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
      let y : V → ℝ := fun i ↦ v i / resDegree G i
      have hy_pos : ∀ i, 0 < y i := fun i ↦ div_pos (hv_pos i) (resDegree_pos hG i)
      obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
      have herase_ne : (Finset.univ.erase p).Nonempty := by
        obtain ⟨w, hw⟩ := exists_ne p
        exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
      obtain ⟨q, hq_mem, hq⟩ := Finset.exists_min_image (Finset.univ.erase p) y herase_ne
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq_mem
      have hpq_mem : (p, q) ∈ (Finset.univ : Finset V).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hqp.symm⟩
      have hinf_le : resSpectralRadius G ≤ Real.sqrt (avgResDegree G p * avgResDegree G q) := by
        rw [← heq]
        exact Finset.inf'_le
          (f := fun x : V × V ↦ Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2)) hpq_mem
      have hp_row : avgResDegree G p * y q ≤ resSpectralRadius G * y p :=
        row_ge_of_forall_erase_ge hG hRv hq
      have hq_row : avgResDegree G q * y p ≤ resSpectralRadius G * y q :=
        row_ge_of_forall_erase_ge hG hRv fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)
      have hsq_ge : (resSpectralRadius G) ^ 2 ≤ avgResDegree G p * avgResDegree G q := by
        have h2 := pow_le_pow_left₀ (resSpectralRadius_pos hG).le hinf_le 2
        rwa [Real.sq_sqrt (mul_pos (avgResDegree_pos hG p) (avgResDegree_pos hG q)).le] at h2
      have hprod_eq : (avgResDegree G p * y q) * (avgResDegree G q * y p) =
          (resSpectralRadius G * y p) * (resSpectralRadius G * y q) := by
        have h1 : (avgResDegree G p * y q) * (avgResDegree G q * y p) ≤
            (resSpectralRadius G * y p) * (resSpectralRadius G * y q) :=
          mul_le_mul hp_row hq_row (mul_pos (avgResDegree_pos hG q) (hy_pos p)).le
            (mul_pos (resSpectralRadius_pos hG) (hy_pos p)).le
        have h2 : (resSpectralRadius G * y p) * (resSpectralRadius G * y q) ≤
            (avgResDegree G p * y q) * (avgResDegree G q * y p) := by
          have hypq : 0 < y p * y q := mul_pos (hy_pos p) (hy_pos q)
          nlinarith [hsq_ge, hypq]
        exact le_antisymm h1 h2
      have hp_eq : avgResDegree G p * y q = resSpectralRadius G * y p := by
        by_contra hne
        have hlt : avgResDegree G p * y q < resSpectralRadius G * y p := lt_of_le_of_ne hp_row hne
        have := mul_lt_mul hlt hq_row (mul_pos (avgResDegree_pos hG q) (hy_pos p))
          (mul_pos (resSpectralRadius_pos hG) (hy_pos p)).le
        linarith
      have hq_eq : avgResDegree G q * y p = resSpectralRadius G * y q := by
        rw [hp_eq] at hprod_eq
        exact mul_left_cancel₀ (mul_pos (resSpectralRadius_pos hG) (hy_pos p)).ne' hprod_eq
      have hy_eq_q : ∀ i : V, i ≠ p → y i = y q :=
        eq_of_row_eq_of_forall_erase_ge hG hRv hq hp_eq
      have hy_eq_p : ∀ i : V, i ≠ q → y i = y p :=
        eq_of_row_eq_of_forall_erase_ge hG hRv (fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)) hq_eq
      exact isPseudoResRegular_of_const_off_two hn3 hG hv_pos hRv hy_eq_q hy_eq_p
  · intro hpr
    have hconst : ∀ x ∈ (Finset.univ : Finset V).offDiag,
        Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2) = resSpectralRadius G :=
      fun x _ ↦ sqrt_mul_avgResDegree_eq_of_isPseudoResRegular hG hpr x
    obtain ⟨x₀, hx₀⟩ := univ_offDiag_nonempty (V := V)
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le
        (f := fun x : V × V ↦ Real.sqrt (avgResDegree G x.1 * avgResDegree G x.2))
        hx₀).trans (hconst x₀ hx₀).le
    · exact Finset.le_inf' _ _ fun x hx ↦ (hconst x hx).ge

/-- **Corollary (`resreg.tex:655-660`)**: for connected `G` on `n ≥ 2` vertices,
`2 * min_{i ≠ j} √(R̄_i * R̄_j) ≤ E_R(G) ≤ 2 * max_{i ≠ j} √(R̄_i * R̄_j)`. -/
theorem resEnergy_avgResDegree_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 * (Finset.univ : Finset V).offDiag.inf' univ_offDiag_nonempty
          (fun p ↦ Real.sqrt (avgResDegree G p.1 * avgResDegree G p.2)) ≤
        resEnergy G ∧
      resEnergy G ≤
        2 * (Finset.univ : Finset V).offDiag.sup' univ_offDiag_nonempty
          (fun p ↦ Real.sqrt (avgResDegree G p.1 * avgResDegree G p.2)) := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG]
  exact ⟨mul_le_mul_of_nonneg_left (inf'_sqrt_mul_avgResDegree_le_resSpectralRadius hG)
      (by norm_num),
    mul_le_mul_of_nonneg_left (resSpectralRadius_le_sup'_sqrt_mul_avgResDegree hG) (by norm_num)⟩

end AverageResistanceBounds

end Papers.arxiv_2405_18177
