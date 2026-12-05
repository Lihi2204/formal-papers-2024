module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03423.GaborZak
public import Papers.arxiv_2409_03423.MatrixRankHelpers
public import PaperLib.Analysis.InnerProductSpace.ExactSystem

/-!
# Zak-Transform Characterization of Complete Multi-window Gabor Systems

Formalization of Theorem 1 and the completeness part of the Section 3 Remark from Khachiaa
(`arXiv:2409.03423`).

## Main declarations

- `rank_zakMatrixG_fin_div_iff_int`: periodicity equivalence `(2) ↔ (3)` of Theorem 1 between
  `j ∈ Fin (M / q)`, a.e. `θ ∈ [0, 1)` and `j : ℤ`, a.e. `θ : ℝ`.
- `isCompleteFamily_gaborSystem_iff`: **Theorem 1** (`khachiaa.tex` `\label{prop3.5}`),
  characterizing completeness of `𝒢(g, L, M, N)` in `ℓ²(𝕊)` by
  `rank(Z_g(j, θ)) = card(𝒦_j)` for all `j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)` (equivalently
  for all `j : ℤ` and a.e. `θ : ℝ`).
- `isCompleteFamily_gaborSystem_iff_fin_div`, `isCompleteFamily_gaborSystem_iff_int`: direct
  `(1) ↔ (2)` and `(1) ↔ (3)` forms of Theorem 1.
- `isCompleteFamily_gaborSystem_univ_iff`: specialization of Theorem 1 to `𝕊 = ℤ`
  (Section 3 Remark, lines 568–577), where `rank(Z_g(j, θ)) = p`.

## Source correspondence

From `khachiaa.tex`:
- Section 3, Theorem 1 / `\label{prop3.5}` (lines 347–374): `isCompleteFamily_gaborSystem_iff`,
  `rank_zakMatrixG_fin_div_iff_int`.
- Section 3, unlabelled Remark (lines 568–577): `isCompleteFamily_gaborSystem_univ_iff`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-- Equivalence of the rank condition `rank(Z_g(j, θ)) = card(𝒦_j)` over `j ∈ Fin (M / q)`,
a.e. `θ ∈ [0, 1)` and over `j : ℤ`, a.e. `θ : ℝ` (`khachiaa.tex` Theorem 1 `(2) ↔ (3)`). -/
theorem rank_zakMatrixG_fin_div_iff_int {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) :
    (∀ j : Fin (M / q),
      ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
          (indexSetK S M p (j : ℤ)).card) ↔
    (∀ j : ℤ,
      ∀ᵐ (θ : ℝ) ∂(volume : Measure ℝ),
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) j θ).rank =
          (indexSetK S M p j).card) := by
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  have hs_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
  have hs0 : ((M / q : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
  have hspos : (0 : ℤ) < ((M / q : ℕ) : ℤ) := Nat.cast_pos.mpr hs_pos
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · let r : Fin (M / q) := ⟨(j % ((M / q : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos j hspos
      have h2 := Int.emod_nonneg j hs0
      omega⟩
    have hr_eq : (r : ℤ) = j % ((M / q : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg j hs0)
    have hj_decomp : j = (r : ℤ) + ((M / q : ℕ) : ℤ) * (j / ((M / q : ℕ) : ℤ)) := by
      have hdiv := Int.mul_ediv_add_emod j ((M / q : ℕ) : ℤ)
      rw [← hr_eq] at hdiv; linarith
    refine ae_real_of_ae_Ico_periodic (fun l θ ↦ ?_) ?_
    · rw [rank_zakMatrixG_periodic_theta]
    · filter_upwards [h r] with θ hθ
      rw [hj_decomp, rank_zakMatrixG_periodic_j hM hp hq hcop hratio,
        card_indexSetK_periodic hM hN hq hcop hratio hS]
      exact hθ
  · exact ae_restrict_of_ae (h (j : ℤ))

/-- **Theorem 1** (`khachiaa.tex` Theorem 1 / `\label{prop3.5}`):
For `g : Fin L → ℓ²(𝕊)` (with `N * q = p * M` and `gcd(p, q) = 1`), the multi-window Gabor
system `𝒢(g, L, M, N)` is complete in `ℓ²(𝕊)` if and only if
`rank(Z_g(j, θ)) = card(𝒦_j)` for all `j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)`, equivalently for all
`j : ℤ` and a.e. `θ : ℝ`. -/
theorem isCompleteFamily_gaborSystem_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) :
    InnerProductSpace.IsCompleteFamily ℂ (gaborSystem g M N hS) ↔
      (∀ j : Fin (M / q),
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
            (indexSetK S M p (j : ℤ)).card) ∧
      (∀ j : ℤ,
        ∀ᵐ (θ : ℝ) ∂(volume : Measure ℝ),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) j θ).rank =
            (indexSetK S M p j).card) := by
  have h23 := rank_zakMatrixG_fin_div_iff_int hM hN hp hq hcop hratio hS g
  refine ⟨fun hcomp ↦ ?_, fun ⟨h2, _⟩ ↦ ?_⟩
  · suffices h1 : ∀ j₀ : Fin (M / q),
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ).rank =
            (indexSetK S M p (j₀ : ℤ)).card from ⟨h1, h23.mp h1⟩
    intro j₀
    by_contra hnot
    have hpos : (volume : Measure ℝ) ({θ : ℝ |
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ).rank ≠
          (indexSetK S M p (j₀ : ℤ)).card} ∩ Set.Ico (0 : ℝ) 1) ≠ 0 := by
      rwa [ae_iff, Measure.restrict_apply'] at hnot
      exact measurableSet_Ico
    let K₀ : Finset (Fin p) := indexSetK S M p (j₀ : ℤ)
    let m : ℕ := K₀.card
    let eK : Fin m ≃ K₀ := K₀.equivFin.symm
    let A : ℝ → Matrix (Fin (L * q)) (Fin m) ℂ := fun θ ↦
      Matrix.of fun (r : Fin (L * q)) (i : Fin m) ↦
        zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ
          (finProdFinEquiv.symm r) (eK i).1
    have hA_meas : ∀ (r : Fin (L * q)) (i : Fin m), Measurable fun θ : ℝ ↦ A θ r i := by
      intro r i
      exact measurable_zakFun (p * M) (mul_pos hp hM) _ _
    obtain ⟨w, hw_meas, hw_bdd, hw_ker, hw_rank⟩ :=
      exists_measurable_bounded_ker_vec (L * q) m A hA_meas
    let u : ℝ → (Fin p → ℂ) := fun θ k ↦
      if hk : k ∈ K₀ then w θ (eK.symm ⟨k, hk⟩) else 0
    have hu_meas : ∀ k : Fin p, Measurable fun θ : ℝ ↦ u θ k := by
      intro k
      dsimp only [u]
      split_ifs with hk
      · exact hw_meas _
      · exact measurable_const
    have hu_bdd : ∀ (θ : ℝ) (k : Fin p), ‖u θ k‖ ≤ 1 := by
      intro θ k
      dsimp only [u]
      split_ifs with hk
      · exact hw_bdd θ _
      · simp
    have hu_ker : ∀ θ : ℝ,
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ).mulVec (u θ) = 0 := by
      intro θ
      ext lr
      have hrow := congrFun (hw_ker θ) (finProdFinEquiv lr)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] at hrow ⊢
      have hsplit : (∑ k : Fin p,
          zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ lr k * u θ k) =
          ∑ k : K₀,
            zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ lr k.1 *
              w θ (eK.symm k) := by
        rw [← Finset.sum_subset (Finset.subset_univ K₀), ← Finset.sum_coe_sort K₀]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [u, k.2, ↓reduceDIte]
        · intro k _ hk
          simp only [u, hk, ↓reduceDIte, mul_zero]
      have hbij : (∑ k : K₀,
          zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ lr k.1 *
            w θ (eK.symm k)) =
          ∑ i : Fin m,
            zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ lr (eK i).1 * w θ i := by
        refine Finset.sum_bij (fun x _ ↦ eK.symm x) (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ _ x₂ _ h12 ↦ eK.symm.injective h12)
          (fun i _ ↦ ⟨eK i, Finset.mem_univ _, eK.symm_apply_apply i⟩)
          (fun x _ ↦ by simp)
      rw [hsplit, hbij]
      exact hrow
    have hu_ne : ∀ θ : ℝ,
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ).rank ≠ m → u θ ≠ 0 := by
      intro θ hrank_ne hu0
      have hle := rank_zakMatrixG_le_card_indexSetK hM hp hratio hS g (j₀ : ℤ) θ
      have hlt : (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ).rank < m :=
        lt_of_le_of_ne hle hrank_ne
      have hA_rank : (A θ).rank < m := by
        let M₁ : Matrix (Fin p) (Fin m) ℂ :=
          Matrix.of fun k i ↦ if k = (eK i).1 then 1 else 0
        have hA_eq : A θ =
            ((zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ) * M₁).submatrix
              finProdFinEquiv.symm (Equiv.refl _) := by
          ext r i
          simp only [A, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_apply, M₁,
            Matrix.of_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single (eK i).1]
          · simp
          · intro k _ hne
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [hA_eq, Matrix.rank_submatrix]
        exact (Matrix.rank_mul_le_left _ _).trans_lt hlt
      apply hw_rank θ hA_rank
      ext i
      have hi := congrFun hu0 (eK i).1
      simpa [u, (eK i).2] using hi
    have hj₀_lt_M : (j₀ : ℕ) < M := lt_of_lt_of_le j₀.isLt (Nat.div_le_self M q)
    have hpM_pos : 0 < p * M := mul_pos hp hM
    let Ψ : Fin (p * M) → ℝ → ℂ := fun s θ ↦
      if hmod : (s : ℕ) % M = (j₀ : ℕ) then
        star (u θ ⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
          (by simpa [Nat.mul_comm] using s.isLt)⟩)
      else 0
    have hΨm : ∀ s : Fin (p * M), Measurable (Ψ s) := by
      intro s
      dsimp only [Ψ]
      split_ifs
      · exact continuous_star.measurable.comp (hu_meas _)
      · exact measurable_const
    have hΨL2 : ∀ s : Fin (p * M),
        MemLp (Ψ s) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      intro s
      refine MemLp.of_bound (hΨm s).aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
      dsimp only [Ψ]
      split_ifs
      · rw [norm_star]; exact hu_bdd θ _
      · simp
    have hΨS : ∀ s : Fin (p * M), s ∉ periodSection (p * M) S →
        ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), Ψ s θ = 0 := by
      intro s hs_not
      refine ae_of_all _ fun θ ↦ ?_
      dsimp only [Ψ]
      split_ifs with hmod
      · rw [mem_periodSection_iff] at hs_not
        let k : Fin p := ⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
          (by simpa [Nat.mul_comm] using s.isLt)⟩
        have hs_decomp : (s : ℤ) = (j₀ : ℤ) + (k : ℤ) * (M : ℤ) := by
          have hdiv := Nat.mod_add_div (s : ℕ) M
          rw [hmod] at hdiv
          have hdiv_z : (((j₀ : ℕ) + M * ((s : ℕ) / M) : ℕ) : ℤ) = ((s : ℕ) : ℤ) := by
            exact_mod_cast hdiv
          push_cast at hdiv_z
          dsimp only [k]
          calc (s : ℤ) = (j₀ : ℤ) + (M : ℤ) * (((s : ℕ) / M : ℕ) : ℤ) := hdiv_z.symm
            _ = (j₀ : ℤ) + (((s : ℕ) / M : ℕ) : ℤ) * (M : ℤ) := by ring
        have hu_zero : u θ k = 0 := by
          dsimp only [u]
          split_ifs with hk
          · exfalso
            rw [mem_indexSetK_iff] at hk
            rw [hs_decomp] at hs_not
            exact hs_not hk
          · rfl
        rw [hu_zero, star_zero]
      · rfl
    obtain ⟨f, hf, _⟩ := exists_unique_l2Subspace_of_zakData hpM_pos
      (hS.of_dvd ⟨q, hratio.symm⟩) Ψ hΨm hΨL2 hΨS
    have horth_f : ∀ (m : Fin M) (n : ℤ) (l : Fin L),
        ⟪gaborSystem g M N hS (m, n, l), f⟫_ℂ = 0 := by
      intro m n l
      change ⟪gaborSystemAmbient (fun l' ↦ (g l').1) M N (m, n, l), f.1⟫_ℂ = 0
      refine (orthogonal_gaborSystemAmbient_iff hM hp hq hratio
        (fun l' ↦ (g l').1) f.1).mpr (fun j ↦ ?_) m n l
      have hall_k : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          ∀ k : Fin p, zakColVec M p hM hp f.1 (j : ℤ) θ k =
            if (j : ℕ) = (j₀ : ℕ) then u θ k else 0 := by
        rw [ae_all_iff]
        intro k
        let s : Fin (p * M) := ⟨(j : ℕ) + (k : ℕ) * M, by
          have hj := j.isLt
          have hk : (k : ℕ) + 1 ≤ p := k.isLt
          have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
          linarith⟩
        filter_upwards [hf s] with θ hfs
        rw [zakColVec_apply]
        have hs_val : (s : ℤ) = (j : ℤ) + (k : ℤ) * (M : ℤ) := by dsimp only [s]; push_cast; ring
        rw [← hs_val, hfs]
        have hs_mod : (s : ℕ) % M = (j : ℕ) := by
          dsimp only [s]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hs_div : (s : ℕ) / M = (k : ℕ) := by
          dsimp only [s]
          rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt j.isLt, zero_add]
        dsimp only [Ψ]
        by_cases hj : (j : ℕ) = (j₀ : ℕ)
        · have hmod' : (s : ℕ) % M = (j₀ : ℕ) := hs_mod.trans hj
          simp only [hmod', ↓reduceDIte, hj, ↓reduceIte, star_star]
          congr 1
          exact Fin.ext hs_div
        · have hmod' : (s : ℕ) % M ≠ (j₀ : ℕ) := fun h ↦ hj (hs_mod.symm.trans h)
          simp [hmod', hj]
      filter_upwards [hall_k] with θ hθ
      have hvec : zakColVec M p hM hp f.1 (j : ℤ) θ =
          if (j : ℕ) = (j₀ : ℕ) then u θ else 0 := by
        ext k
        rw [hθ k]
        split_ifs <;> rfl
      rw [hvec]
      by_cases hj : (j : ℕ) = (j₀ : ℕ)
      · simp only [hj, ↓reduceIte]
        exact hu_ker θ
      · simp [hj]
    have hf0 : f = 0 :=
      (InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp hcomp) f
        (fun ⟨m, n, l⟩ ↦ horth_f m n l)
    have hzak0 : ∀ k : Fin p,
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          u θ k = 0 := by
      intro k
      let s : Fin (p * M) := ⟨(j₀ : ℕ) + (k : ℕ) * M, by
        have hk : (k : ℕ) + 1 ≤ p := k.isLt
        have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
        linarith⟩
      filter_upwards [hf s] with θ hfs
      have hf_val : zakFun (p * M) hpM_pos f.1 (s : ℤ) θ = 0 := by
        rw [hf0]
        refine zakFun_eq_zero_of_forall_zero (p * M) hpM_pos 0 _ (fun _ ↦ rfl) θ
      rw [hf_val] at hfs
      have hs_mod : (s : ℕ) % M = (j₀ : ℕ) := by
        dsimp only [s]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₀_lt_M]
      have hs_div : (s : ℕ) / M = (k : ℕ) := by
        dsimp only [s]
        rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hj₀_lt_M, zero_add]
      dsimp only [Ψ] at hfs
      simp only [hs_mod, ↓reduceDIte] at hfs
      have hk_eq : (⟨(s : ℕ) / M, (Nat.div_lt_iff_lt_mul hM).mpr
          (by simpa [Nat.mul_comm] using s.isLt)⟩ : Fin p) = k := Fin.ext hs_div
      rw [hk_eq] at hfs
      exact star_eq_zero.mp hfs.symm
    have hu_ae0 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), u θ = 0 := by
      filter_upwards [ae_all_iff.mpr hzak0] with θ hθ
      exact funext hθ
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hu_ae0
    apply hpos
    have hsub : {θ : ℝ |
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j₀ : ℤ) θ).rank ≠
          (indexSetK S M p (j₀ : ℤ)).card} ∩ Set.Ico (0 : ℝ) 1 ⊆
        {θ : ℝ | u θ ≠ 0} ∩ Set.Ico (0 : ℝ) 1 :=
      fun _ h ↦ ⟨hu_ne _ h.1, h.2⟩
    exact measure_mono_null hsub hu_ae0
  · rw [InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero]
    intro f horth
    have hmul0 := (orthogonal_gaborSystemAmbient_iff hM hp hq hratio
      (fun l ↦ (g l).1) f.1).mp (fun m n l ↦ horth (m, n, l))
    have hcol0 : ∀ j : Fin M,
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          zakColVec M p hM hp f.1 (j : ℤ) θ = 0 := by
      intro j
      have hrank_j : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
            (indexSetK S M p (j : ℤ)).card := by
        have h3 := h23.mp h2 (j : ℤ)
        exact ae_restrict_of_ae h3
      filter_upwards [hmul0 j, hrank_j] with θ hZ0 hrank
      let Kj : Finset (Fin p) := indexSetK S M p (j : ℤ)
      let eK : Fin Kj.card ≃ Kj := Kj.equivFin.symm
      let B : Matrix (Fin (L * q)) (Fin Kj.card) ℂ := Matrix.of fun r i ↦
        zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ
          (finProdFinEquiv.symm r) (eK i).1
      let v : Fin Kj.card → ℂ := fun i ↦ zakColVec M p hM hp f.1 (j : ℤ) θ (eK i).1
      have hZ_fac : zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ =
          (B.submatrix finProdFinEquiv (Equiv.refl _)) *
            Matrix.of fun (i : Fin Kj.card) (k : Fin p) ↦ if (eK i).1 = k then (1 : ℂ) else 0 := by
        ext lr k
        rcases lr with ⟨l, r⟩
        have hmulK := congrFun (congrFun
          (zakMatrixF_mul_projMatrixK hM hp hratio hS (g l) (j : ℤ) θ) r) k
        simp only [Matrix.mul_apply, B, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.refl_apply, Matrix.of_apply, zakMatrixG_apply]
        by_cases hk : k ∈ Kj
        · rw [Finset.sum_eq_single (eK.symm ⟨k, hk⟩)]
          · simp
          · intro i _ hne
            have hne' : (eK i).1 ≠ k := fun h ↦ hne (eK.injective (Subtype.ext
              (h.trans (congrArg Subtype.val (eK.apply_symm_apply ⟨k, hk⟩)).symm)))
            simp [hne']
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        · have hzero : zakMatrixF M N p q hM hp (g l).1 (j : ℤ) θ r k = 0 := by
            rw [← hmulK, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun k' _ ↦ ?_
            simp only [projMatrixK_apply, mul_ite, mul_one, mul_zero]
            split_ifs <;> rfl
          rw [hzero]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : (eK i).1 ≠ k := fun h ↦ hk (h ▸ (eK i).2)
          simp [hne]
      have hB_rank : B.rank = Kj.card := by
        refine le_antisymm (by simpa using Matrix.rank_le_card_width B) ?_
        calc Kj.card = (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank := hrank.symm
          _ ≤ (B.submatrix finProdFinEquiv (Equiv.refl _)).rank := by
              rw [hZ_fac]
              exact Matrix.rank_mul_le_left _ _
          _ = B.rank := Matrix.rank_submatrix _ finProdFinEquiv (Equiv.refl _)
      have hBv0 : B.mulVec v = 0 := by
        ext r
        have hr := congrFun hZ0 (finProdFinEquiv.symm r)
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, v, Pi.zero_apply] at hr ⊢
        have hsplit : (∑ k : Fin p,
            zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ (finProdFinEquiv.symm r) k *
              zakColVec M p hM hp f.1 (j : ℤ) θ k) =
            ∑ k ∈ Kj,
              zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ (finProdFinEquiv.symm r) k *
                zakColVec M p hM hp f.1 (j : ℤ) θ k := by
          rw [← Finset.sum_subset (Finset.subset_univ Kj)]
          intro k _ hk
          rw [zakColVec_eq_zero_of_not_mem_indexSetK hM hp hratio hS f (j : ℤ) θ hk, mul_zero]
        have hbij : (∑ k ∈ Kj,
            zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ (finProdFinEquiv.symm r) k *
              zakColVec M p hM hp f.1 (j : ℤ) θ k) =
            ∑ i : Fin Kj.card,
              zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ
                (finProdFinEquiv.symm r) (eK i).1 *
                zakColVec M p hM hp f.1 (j : ℤ) θ (eK i).1 := by
          rw [← Finset.sum_coe_sort Kj]
          refine Finset.sum_bij (fun x _ ↦ eK.symm x) (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ _ x₂ _ h12 ↦ eK.symm.injective h12)
            (fun i _ ↦ ⟨eK i, Finset.mem_univ _, eK.symm_apply_apply i⟩)
            (fun x _ ↦ by simp)
        rw [← hr, hsplit, hbij]
      have hv0 : v = 0 := mulVec_eq_zero_of_rank_eq_ncols B hB_rank v hBv0
      ext k
      by_cases hk : k ∈ Kj
      · have hi := congrFun hv0 (eK.symm ⟨k, hk⟩)
        simpa [v] using hi
      · exact zakColVec_eq_zero_of_not_mem_indexSetK hM hp hratio hS f (j : ℤ) θ hk
    have hnorm0 : ‖f‖ ^ 2 = 0 := by
      change ‖f.1‖ ^ 2 = 0
      rw [norm_sq_eq_sum_integral_zakColVec M p hM hp f.1]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hcol0 j] with θ hθ
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 := congrFun hθ k
      rw [zakColVec_apply] at hk0
      simp [hk0]
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Direct `(1) ↔ (2)` equivalence of **Theorem 1** (`khachiaa.tex` Theorem 1 /
`\label{prop3.5}`), characterizing completeness of `𝒢(g, L, M, N)` in `ℓ²(𝕊)` over
`j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)`. -/
theorem isCompleteFamily_gaborSystem_iff_fin_div {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) :
    InnerProductSpace.IsCompleteFamily ℂ (gaborSystem g M N hS) ↔
      ∀ j : Fin (M / q),
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
            (indexSetK S M p (j : ℤ)).card :=
  ⟨fun h ↦ ((isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mp h).1,
   fun h ↦ (isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mpr
     ⟨h, (rank_zakMatrixG_fin_div_iff_int hM hN hp hq hcop hratio hS g).mp h⟩⟩

/-- Direct `(1) ↔ (3)` equivalence of **Theorem 1** (`khachiaa.tex` Theorem 1 /
`\label{prop3.5}`), characterizing completeness of `𝒢(g, L, M, N)` in `ℓ²(𝕊)` over
`j : ℤ` and a.e. `θ : ℝ`. -/
theorem isCompleteFamily_gaborSystem_iff_int {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) :
    InnerProductSpace.IsCompleteFamily ℂ (gaborSystem g M N hS) ↔
      ∀ j : ℤ,
        ∀ᵐ (θ : ℝ) ∂(volume : Measure ℝ),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) j θ).rank =
            (indexSetK S M p j).card :=
  (isCompleteFamily_gaborSystem_iff_fin_div hM hN hp hq hcop hratio hS g).trans
    (rank_zakMatrixG_fin_div_iff_int hM hN hp hq hcop hratio hS g)

/-- **Section 3 Remark (completeness)** (`khachiaa.tex` Section 3 Remark, lines 568–577):
When `𝕊 = ℤ`, `𝒦_j = Finset.univ` has cardinality `p`, so `𝒢(g, L, M, N)` is complete in `ℓ²(ℤ)`
if and only if `rank(Z_g(j, θ)) = p` for all `j ∈ Fin (M / q)` and a.e. `θ ∈ [0, 1)`. -/
theorem isCompleteFamily_gaborSystem_univ_iff {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    (g : Fin L → l2Subspace (Set.univ : Set ℤ)) :
    InnerProductSpace.IsCompleteFamily ℂ
        (gaborSystem g M N (⟨Set.univ_nonempty, fun _ _ _ ↦ trivial⟩ : IsPeriodicSet N Set.univ)) ↔
      ∀ j : Fin (M / q),
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank = p := by
  have hcard : ∀ j : ℤ, (indexSetK Set.univ M p j).card = p := by
    intro j
    have huniv : indexSetK Set.univ M p j = Finset.univ := by
      ext k; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  rw [isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio
    (hS := ⟨Set.univ_nonempty, fun _ _ _ ↦ trivial⟩)]
  simp only [hcard]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have h12 : ∀ j : Fin (M / q),
      ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (zakMatrixG M N p q hM hp (fun l ↦ (g l).1) (j : ℤ) θ).rank =
          (indexSetK Set.univ M p (j : ℤ)).card := by
    intro j; simpa only [hcard] using h j
  have h3 := (rank_zakMatrixG_fin_div_iff_int hM hN hp hq hcop hratio
    (⟨Set.univ_nonempty, fun _ _ _ ↦ trivial⟩ : IsPeriodicSet N Set.univ) g).mp h12
  simpa only [hcard] using h3

end Papers.arxiv_2409_03423
