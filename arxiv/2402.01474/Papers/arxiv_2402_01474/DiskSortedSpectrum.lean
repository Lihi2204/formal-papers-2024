module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v1, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.MagneticDirichletSpectrum
public import Papers.arxiv_2402_01474.DiskCompleteness
public import Papers.arxiv_2402_01474.DiskLowSpectrum

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Sorted Disk Eigenvalues, Helffer–Persson Sundqvist Asymptotics, and Single-Disk Pólya Bound

This module identifies the sorted Courant–Fischer variational spectrum
`MagneticDirichlet.eigenvalue (diskDomain R) B n` (`n ≥ 1`, `R > 0`, `B > 0`) with the explicit
Kummer disk branches `diskBranch R m l B` (`arXiv:2402.01474v1`) and derives the sorted spectral
consequences from Matthias Baur and Timo Weidl (*"Eigenvalues of the magnetic Dirichlet Laplacian
with constant magnetic field on disks in the strong field limit"*, `arXiv:2402.01474v1`,
`sn-article.tex`):

1. **Finite sublevel sets (`finite_setOf_diskBranch_le`)**: every sublevel set
   `{idx : DiskMode | diskBranch R idx.1.1 idx.2 B ≤ lam}` is finite.
2. **Eigenbasis identification (`eigenvalue_and_counting_diskDomain`,
   `eigenvalue_diskDomain_neg_field`)**: `countingLe`, `countingLt`, and `eigenvalue` on
   `diskDomain R` match the explicit branches `diskBranch R idx.1.1 idx.2 B`, with field-reversal
   symmetry `B ↦ -B`.
3. **Strong-field sorted lowest eigenvalues (`cor_magnetic_disk_lambda_lowest`)**: for `n ≥ 1`
   and `B ≥ 2 n / R²`, `MagneticDirichlet.eigenvalue (diskDomain R) B n =
   diskBranch R 1 (-(n - 1)) B`.
4. **Helffer–Persson Sundqvist asymptotic (`helffer_perssonSundqvist_disk_asymptotic`)**: exact
   strong-field second-term remainder expansion of `eigenvalue (diskDomain R) B n / B - 1`.
5. **Single-disk strong-field Pólya excess bound
   (`exists_eigenvalue_diskDomain_interval_excess_le`, `magnetic_polya_disk`)**: radius-uniform
   interval bound and strong-field existence of `n ≥ 1` satisfying the `(1 / 2 + η)` Pólya excess
   bound on `diskDomain R`.

All declarations are proved under standard Lean axioms.

## Source correspondence

* `arXiv:2402.01474v1` (`2024-02-02`, `sn-article.tex`):
  - `L285–287`: `helffer_perssonSundqvist_disk_asymptotic`.
  - `\label{cor:magnetic_disk_lambda_lowest}` (`L709–714`): `cor_magnetic_disk_lambda_lowest`.
  - `L803–826`: `exists_eigenvalue_diskDomain_interval_excess_le`, `magnetic_polya_disk`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

namespace Papers.arxiv_2402_01474

/-! ### Section 1: Finite Sublevel Sets of Disk Eigenvalue Branches -/

private lemma abs_ascPochhammer_eval_le {M₀ a : ℝ} (hM₀ : 1 ≤ M₀)
    (ha : a ∈ Set.Icc (-M₀) 0) (k : ℕ) :
    |(ascPochhammer ℝ k).eval a| ≤ M₀ ^ k * (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, abs_mul, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hlin : |a + (j : ℝ)| ≤ M₀ * ((j + 1 : ℕ) : ℝ) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -(M₀ * ((j + 1 : ℕ) : ℝ)) ≤ -M₀ := by
          push_cast; nlinarith [hM₀, hj_nn]
        linarith [ha.1]
      · have h2 : (j : ℝ) ≤ M₀ * ((j + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [hM₀, hj_nn]
        linarith [ha.2]
    calc |(ascPochhammer ℝ j).eval a| * |a + (j : ℝ)|
        ≤ (M₀ ^ j * (j ! : ℝ)) * (M₀ * ((j + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih hlin (abs_nonneg _) (by positivity)
      _ = M₀ ^ j * M₀ * (((j + 1 : ℕ) : ℝ) * (j ! : ℝ)) := by ring

private lemma pow_le_ascPochhammer_eval {b : ℝ} (hb : 0 < b) (k : ℕ) :
    b ^ k ≤ (ascPochhammer ℝ k).eval b := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) j]) hb.le
      (ascPochhammer_pos j b hb).le

private lemma kummerM_pos_of_large_b {M₀ a b z : ℝ} (hM₀ : 1 ≤ M₀) (hz : 0 < z)
    (hb : 4 * M₀ * z < b) (ha : a ∈ Set.Icc (-M₀) 0) :
    0 < Real.kummerM a b z := by
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀
  have hb_pos : 0 < b := lt_trans (by positivity) hb
  let term : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * z ^ k
  have hsum : HasSum term (Real.kummerM a b z) := Real.hasSum_kummerM_of_pos a hb_pos z
  have htail_sum : HasSum (fun k : ℕ ↦ term (k + 1)) (Real.kummerM a b z - 1) := by
    have h0 : term 0 = 1 := by simp [term]
    simpa [h0, add_comm] using (hasSum_nat_add_iff' 1).mpr hsum
  have hterm_bd : ∀ k : ℕ, -((1 / 4 : ℝ) ^ (k + 1)) ≤ term (k + 1) := fun k ↦ by
    have hpoch_pos : 0 < (ascPochhammer ℝ (k + 1)).eval b := ascPochhammer_pos (k + 1) b hb_pos
    have hfac_pos : (0 : ℝ) < ((k + 1)! : ℝ) := by positivity
    have hbk_pos : 0 < b ^ (k + 1) := by positivity
    have habs_le : |term (k + 1)| ≤ (1 / 4 : ℝ) ^ (k + 1) := by
      dsimp only [term]
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hpoch_pos hfac_pos),
        abs_of_pos (pow_pos hz (k + 1))]
      have hratio_le : M₀ * z / b ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      calc |(ascPochhammer ℝ (k + 1)).eval a| /
            ((ascPochhammer ℝ (k + 1)).eval b * ((k + 1)! : ℝ)) * z ^ (k + 1)
          ≤ (M₀ ^ (k + 1) * ((k + 1)! : ℝ)) / (b ^ (k + 1) * ((k + 1)! : ℝ)) *
              z ^ (k + 1) := by
            gcongr
            · exact abs_ascPochhammer_eval_le hM₀ ha (k + 1)
            · exact pow_le_ascPochhammer_eval hb_pos (k + 1)
        _ = (M₀ * z / b) ^ (k + 1) := by
            rw [div_pow, mul_pow]
            field_simp [hfac_pos.ne', hbk_pos.ne']
        _ ≤ (1 / 4 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hratio_le (k + 1)
    linarith [(abs_le.mp habs_le).1]
  have hgeom0 : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) (1 - (1 / 4 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom : HasSum (fun k : ℕ ↦ -((1 / 4 : ℝ) ^ (k + 1))) (-(1 / 3 : ℝ)) := by
    have h1 := hgeom0.mul_left (-(1 / 4 : ℝ))
    have hval : -(1 / 4 : ℝ) * (1 - (1 / 4 : ℝ))⁻¹ = -(1 / 3 : ℝ) := by norm_num
    rw [hval] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [pow_succ']
    ring
  have hle : -(1 / 3 : ℝ) ≤ Real.kummerM a b z - 1 := hasSum_le hterm_bd hgeom htail_sum
  linarith

/-- For `0 < R`, `0 < B`, and any threshold `lam : ℝ`, only finitely many disk modes `(m, l)`
satisfy `diskBranch R m l B ≤ lam`. -/
theorem finite_setOf_diskBranch_le {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (lam : ℝ) :
    {idx : DiskMode | diskBranch R idx.1.1 idx.2 B ≤ lam}.Finite := by
  let z : ℝ := B * R ^ 2 / 2
  have hz : 0 < z := by positivity
  let M₀ : ℝ := max 1 (|lam / B| + 1)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  obtain ⟨M, hM⟩ := exists_nat_gt ((lam / B + 1) / 2)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max M₀ (4 * M₀ * z))
  let K : ℤ := (K₀ : ℤ)
  have hK_M₀ : M₀ < (K : ℝ) := by
    dsimp only [K]
    exact_mod_cast (le_max_left _ _).trans_lt hK₀
  have hK_z : 4 * M₀ * z < (K : ℝ) := by
    dsimp only [K]
    exact_mod_cast (le_max_right _ _).trans_lt hK₀
  have hK_nn : (0 : ℝ) ≤ K := (by positivity : (0 : ℝ) ≤ M₀).trans hK_M₀.le
  let S₁ : Set {m : ℕ // 1 ≤ m} := Subtype.val ⁻¹' Set.Iio M
  have hS₁ : S₁.Finite := (Set.finite_Iio M).preimage Subtype.val_injective.injOn
  let S₂ : Set ℤ := Set.Icc (-K) K
  have hS₂ : S₂.Finite := Set.finite_Icc (-K) K
  refine (hS₁.prod hS₂).subset fun idx (hlam : diskBranch R idx.1.1 idx.2 B ≤ lam) ↦ ?_
  have hlow := eigenvalue_lower_bound_disk idx.1.2 idx.2 hR hB
  have hdiv : diskBranch R idx.1.1 idx.2 B / B ≤ lam / B :=
    div_le_div_of_nonneg_right hlam hB.le
  have hm_lt : idx.1.1 < M := by
    have habs : 0 ≤ (idx.2 : ℝ) + |(idx.2 : ℝ)| := by linarith [neg_abs_le (idx.2 : ℝ)]
    have hm_real : (idx.1.1 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast hm_real
  have hl_mem : idx.2 ∈ S₂ := by
    rcases le_or_gt 0 idx.2 with hl_nn | hl_neg
    · have hl_real : (0 : ℝ) ≤ (idx.2 : ℝ) := by exact_mod_cast hl_nn
      have hm1 : (1 : ℝ) ≤ (idx.1.1 : ℝ) := by exact_mod_cast idx.1.2
      rw [abs_of_nonneg hl_real] at hlow
      have hl_lt_lam : (idx.2 : ℝ) < lam / B := by linarith
      have hl_lt_K : (idx.2 : ℝ) < (K : ℝ) := by
        have h1 : lam / B ≤ M₀ :=
          (le_abs_self _).trans (by linarith [le_max_right (1 : ℝ) (|lam / B| + 1)])
        linarith
      have hl_le_K : idx.2 ≤ K := Int.cast_le.mp hl_lt_K.le
      have hnegK_le : -K ≤ idx.2 := by
        have : ((-K : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
        exact (Int.cast_le.mp (this.trans hl_real))
      exact ⟨hnegK_le, hl_le_K⟩
    · have hl_real : (idx.2 : ℝ) < 0 := by exact_mod_cast hl_neg
      have hb_pos : 0 < |(idx.2 : ℝ)| + 1 := by positivity
      let a : ℝ := Real.kummerParamRoot (|(idx.2 : ℝ)| + 1) idx.1.1 z
      have ha_neg : a < 0 := Real.kummerParamRoot_neg idx.1.2 hb_pos hz
      have hbranch_div : (idx.2 : ℝ) + |(idx.2 : ℝ)| + 1 - 2 * a ≤ lam / B := by
        rwa [diskBranch_div_field R idx.1.1 idx.2 hB.ne'] at hdiv
      rw [abs_of_neg hl_real] at hbranch_div
      have ha_ge : -M₀ ≤ a := by
        have hlam_abs : lam / B ≤ |lam / B| := le_abs_self _
        have hM₀_ge : |lam / B| + 1 ≤ M₀ := le_max_right _ _
        linarith
      have hzero : Real.kummerM a (|(idx.2 : ℝ)| + 1) z = 0 :=
        Real.kummerM_kummerParamRoot idx.1.2 hb_pos hz
      have hle_b : |(idx.2 : ℝ)| + 1 ≤ 4 * M₀ * z := by
        by_contra! hgt
        exact (kummerM_pos_of_large_b hM₀ hz hgt ⟨ha_ge, ha_neg.le⟩).ne' hzero
      have hneg_lt_K : -(idx.2 : ℝ) < (K : ℝ) := by
        rw [abs_of_neg hl_real] at hle_b
        linarith
      have hnegK_le : -K ≤ idx.2 :=
        Int.cast_le.mp (show ((-K : ℤ) : ℝ) ≤ (idx.2 : ℝ) by push_cast; linarith)
      have hl_le_K : idx.2 ≤ K := Int.cast_le.mp (hl_real.le.trans hK_nn)
      exact ⟨hnegK_le, hl_le_K⟩
  exact ⟨hm_lt, hl_mem⟩

/-! ### Section 2: Eigenbasis Bridge to Courant–Fischer Disk Spectrum -/

/-- Full spectral bridge between `diskHilbertBasis` / `diskBranch` and the Courant–Fischer
variational eigenvalues and counting functions on `diskDomain R` (`0 < R`, `0 < B`). -/
theorem eigenvalue_and_counting_diskDomain {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    (∀ lam, MagneticDirichlet.countingLe (diskDomain R) B lam =
      {idx : DiskMode | diskBranch R idx.1.1 idx.2 B ≤ lam}.ncard) ∧
    (∀ lam, MagneticDirichlet.countingLt (diskDomain R) B lam =
      {idx : DiskMode | diskBranch R idx.1.1 idx.2 B < lam}.ncard) ∧
    (∀ k, ∃ idx : DiskMode,
      MagneticDirichlet.eigenvalue (diskDomain R) B (k + 1) = diskBranch R idx.1.1 idx.2 B) ∧
    (∀ idx : DiskMode, ∃ k ≥ 1,
      MagneticDirichlet.eigenvalue (diskDomain R) B k = diskBranch R idx.1.1 idx.2 B) := by
  have : Infinite DiskMode := Prod.infinite_of_right
  have hres := MagneticDirichlet.eigenvalue_and_counting_of_countable_hilbertBasis
    (basis := diskHilbertBasis R B hR hB) (μ := fun idx : DiskMode ↦ diskBranch R idx.1.1 idx.2 B)
    (eigvec := diskEigenvecForm R B hR hB)
    (finite_setOf_diskBranch_le hR hB)
    (fun idx ↦ (diskHilbertBasis_apply R B hR hB idx).symm)
    (fun idx v ↦ energyForm_diskEigenvecForm R B hR hB idx v)
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2.1⟩

/-- Magnetic field-reversal symmetry for variational disk eigenvalues. -/
theorem eigenvalue_diskDomain_neg_field (R B : ℝ) (n : ℕ) :
    MagneticDirichlet.eigenvalue (diskDomain R) (-B) n =
      MagneticDirichlet.eigenvalue (diskDomain R) B n :=
  MagneticDirichlet.eigenvalue_neg_field (diskDomain R) B n

/-! ### Section 3: Lowest Sorted Eigenvalues, Helffer–Persson Sundqvist, and Pólya Bound -/

/-- **Strong-field lowest sorted eigenvalues**: for `n ≥ 1`, `0 < R`, and `B ≥ 2 n / R²`, the
`n`-th sorted magnetic Dirichlet eigenvalue on `diskDomain R` equals
`diskBranch R 1 (-(n - 1)) B`. -/
theorem cor_magnetic_disk_lambda_lowest {R B : ℝ} {n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hB : 2 * (n : ℝ) / R ^ 2 ≤ B) :
    MagneticDirichlet.eigenvalue (diskDomain R) B n = diskBranch R 1 (-((n : ℤ) - 1)) B := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
  have hB_pos : 0 < B := (by positivity : 0 < 2 * (n : ℝ) / R ^ 2).trans_le hB
  obtain ⟨hcountLe, hcountLt, _, _⟩ := eigenvalue_and_counting_diskDomain hR hB_pos
  let lam : ℝ := diskBranch R 1 (-((n : ℤ) - 1)) B
  let ψ₁ : Fin n → DiskMode := fun k ↦ (⟨1, le_rfl⟩, -(k : ℤ))
  have hψ₁_inj : Function.Injective ψ₁ := fun i j h ↦ by
    have hij := (Prod.ext_iff.mp h).2
    dsimp only [ψ₁] at hij
    exact Fin.ext (by omega)
  have hsetLe : {idx : DiskMode | diskBranch R idx.1.1 idx.2 B ≤ lam} = Set.range ψ₁ := by
    ext idx
    refine ⟨fun hle ↦ ?_, ?_⟩
    · have hmem : idx.1.1 = 1 ∧ -((n : ℤ) - 1) ≤ idx.2 ∧ idx.2 ≤ 0 := by
        by_contra hnot
        exact absurd (diskBranch_lowest_lt_other hn idx.1.2 hnot hR hB) hle.not_gt
      refine ⟨⟨(-idx.2).toNat, by omega⟩, Prod.ext (Subtype.ext hmem.1.symm) ?_⟩
      dsimp only [ψ₁]
      omega
    · rintro ⟨k, rfl⟩
      dsimp only [ψ₁, lam]
      rw [Set.mem_ofPred_eq]
      dsimp only
      rcases eq_or_lt_of_le (show (k : ℕ) ≤ n - 1 by omega) with hk_eq | hk_lt
      · have hcast : -((k : ℕ) : ℤ) = -((n : ℤ) - 1) := by omega
        rw [hcast]
      · have hlt : -((n : ℤ) - 1) < -((k : ℕ) : ℤ) := by omega
        exact (diskBranch_one_strictAnti_nonpos hlt (by omega) hR hB_pos).le
  have hLe_eq : MagneticDirichlet.countingLe (diskDomain R) B lam = n := by
    rw [hcountLe lam, hsetLe, ← Set.image_univ, Set.ncard_image_of_injective _ hψ₁_inj,
      Set.ncard_univ, Nat.card_fin]
  let ψ₂ : Fin (n - 1) → DiskMode := fun k ↦ (⟨1, le_rfl⟩, -(k : ℤ))
  have hψ₂_inj : Function.Injective ψ₂ := fun i j h ↦ by
    have hij := (Prod.ext_iff.mp h).2
    dsimp only [ψ₂] at hij
    exact Fin.ext (by omega)
  have hsetLt : {idx : DiskMode | diskBranch R idx.1.1 idx.2 B < lam} = Set.range ψ₂ := by
    ext idx
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · have hmem : idx.1.1 = 1 ∧ -((n : ℤ) - 1) ≤ idx.2 ∧ idx.2 ≤ 0 := by
        by_contra hnot
        exact absurd (diskBranch_lowest_lt_other hn idx.1.2 hnot hR hB) hlt.not_gt
      have hne : idx.2 ≠ -((n : ℤ) - 1) := by
        intro heq
        have hlam_eq : diskBranch R idx.1.1 idx.2 B = lam := by
          dsimp only [lam]; rw [hmem.1, heq]
        have hlt' : diskBranch R idx.1.1 idx.2 B < lam := hlt
        linarith
      refine ⟨⟨(-idx.2).toNat, by omega⟩, Prod.ext (Subtype.ext hmem.1.symm) ?_⟩
      dsimp only [ψ₂]
      omega
    · rintro ⟨k, rfl⟩
      dsimp only [ψ₂, lam]
      rw [Set.mem_ofPred_eq]
      dsimp only
      have hlt : -((n : ℤ) - 1) < -((k : ℕ) : ℤ) := by omega
      exact diskBranch_one_strictAnti_nonpos hlt (by omega) hR hB_pos
  have hLt_eq : MagneticDirichlet.countingLt (diskDomain R) B lam = n - 1 := by
    rw [hcountLt lam, hsetLt, ← Set.image_univ, Set.ncard_image_of_injective _ hψ₂_inj,
      Set.ncard_univ, Nat.card_fin]
  have hne := nonempty_diskDomain hR
  have hfin := volume_diskDomain_ne_top R
  have hle_lam : MagneticDirichlet.eigenvalue (diskDomain R) B n ≤ lam :=
    (MagneticDirichlet.eigenvalue_le_iff_le_countingLe hne hfin B lam hn).mpr (hLe_eq ▸ le_rfl)
  have hlam_le : lam ≤ MagneticDirichlet.eigenvalue (diskDomain R) B n :=
    (MagneticDirichlet.le_eigenvalue_iff_countingLt_lt hne hfin B lam hn).mpr
      (hLt_eq ▸ Nat.sub_lt hn zero_lt_one)
  exact le_antisymm hle_lam hlam_le

/-- **Helffer–Persson Sundqvist strong-field asymptotic**: for fixed `n ≥ 1` and `0 < R`,
`eigenvalue (diskDomain R) B n / B - 1` equals
`(2 / (n - 1)!) (B R² / 2)^n e^{-B R² / 2} (1 + O(B⁻¹))`. -/
theorem helffer_perssonSundqvist_disk_asymptotic {R : ℝ} {n : ℕ} (hn : 1 ≤ n) (hR : 0 < R) :
    (fun B : ℝ ↦
      (MagneticDirichlet.eigenvalue (diskDomain R) B n / B - 1) /
        ((2 / (((n - 1)! : ℕ) : ℝ)) * (B * R ^ 2 / 2) ^ n * Real.exp (-(B * R ^ 2 / 2))) - 1)
      =O[Filter.atTop] fun B : ℝ ↦ B⁻¹ := by
  have hasym := eigenvalue_asymptotics_disk (le_rfl : 1 ≤ 1) (-((n : ℤ) - 1)) hR
  have habs : |((-((n : ℤ) - 1) : ℤ) : ℝ)| = ((n - 1 : ℕ) : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    push_cast
    rw [abs_of_nonpos (by linarith), hsub]
    ring
  have hl_sum : ((-((n : ℤ) - 1) : ℤ) : ℝ) + |((-((n : ℤ) - 1) : ℤ) : ℝ)| + 1 +
      2 * ((1 : ℝ) - 1) = 1 := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [habs, hsub]
    push_cast
    ring
  have hgam : Real.Gamma (|((-((n : ℤ) - 1) : ℤ) : ℝ)| + 1) * Real.Gamma 1 =
      (((n - 1)! : ℕ) : ℝ) := by
    rw [habs, Real.Gamma_one, mul_one, Real.Gamma_nat_eq_factorial]
  have hexp_n : |((-((n : ℤ) - 1) : ℤ) : ℝ)| + 1 + 2 * ((1 : ℝ) - 1) = (n : ℝ) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [habs, hsub]
    ring
  refine hasym.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 * (n : ℝ) / R ^ 2)] with B hB
  rw [cor_magnetic_disk_lambda_lowest hn hR hB]
  simp only [Nat.cast_one]
  rw [hl_sum, hgam, hexp_n, Real.rpow_natCast]

/-- **Radius-uniform single-disk interval Pólya excess bound**: for every `η > 0`, there exist
`ε > 0` and `N₀ ≥ 1` such that for all `R > 0`, `n ≥ N₀`, and
`B ∈ [2 (1 + ε) n / R², 2 (1 + ε)(n + 1) / R²]`, the `n`-th sorted disk eigenvalue satisfies
`eigenvalue (diskDomain R) B n ≤ (1 / 2 + η) (4 π n / |diskDomain R|)`. -/
theorem exists_eigenvalue_diskDomain_interval_excess_le {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {R B : ℝ} {n : ℕ}, 0 < R → N₀ ≤ n →
      2 * (1 + ε) * (n : ℝ) / R ^ 2 ≤ B → B ≤ 2 * (1 + ε) * ((n : ℝ) + 1) / R ^ 2 →
      MagneticDirichlet.eigenvalue (diskDomain R) B n ≤
        (1 / 2 + η) * (4 * Real.pi * (n : ℝ) /
          volume.real (diskDomain R : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨ε, hε, N₀, hN₀, hbr⟩ := exists_diskBranch_interval_excess_le hη
  refine ⟨ε, hε, N₀, hN₀, fun {R B n} hR hn hB_lo hB_hi ↦ ?_⟩
  obtain ⟨h2n, hexcess⟩ := hbr hR hn hB_lo hB_hi
  rw [cor_magnetic_disk_lambda_lowest (hN₀.trans hn) hR h2n, volume_real_diskDomain hR.le]
  exact hexcess

/-- **Single-disk strong-field Pólya excess bound**: for any `0 < R` and `0 < η`, there exists
`B₀ > 0` such that for every `B ≥ B₀`, some `n ≥ 1` satisfies
`eigenvalue (diskDomain R) B n ≤ (1 / 2 + η) (4 π n / |diskDomain R|)`. -/
theorem magnetic_polya_disk {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ n : ℕ, 1 ≤ n ∧
      MagneticDirichlet.eigenvalue (diskDomain R) B n ≤
        (1 / 2 + η) * (4 * Real.pi * (n : ℝ) /
          volume.real (diskDomain R : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨B₀, hB₀, hbr⟩ := exists_diskBranch_excess_le hR hη
  refine ⟨B₀, hB₀, fun B hB ↦ ?_⟩
  obtain ⟨n, hn, h2n, hexcess⟩ := hbr B hB
  refine ⟨n, hn, ?_⟩
  rw [cor_magnetic_disk_lambda_lowest hn hR h2n, volume_real_diskDomain hR.le]
  exact hexcess

end Papers.arxiv_2402_01474
