module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.ExpLowerBoundBadMinors

/-!
# Doubly-Exponential Lower Bounds for Solution Types $j \in \{d - 2, d - 1\}$ (Section 3.1, Eq. 15)

This module completes the doubly-exponential lower bound of Section 3.1 of Tobias Hilgart,
*"On split families of Thue equations with linear recurrence sequences as factors"*
(`arXiv:2406.01111v1`) and unifies both solution-type regimes:

1. `cramerCoeffU_bad_j_sub_isBigTheta`:
   $|u_{d-3}(n, j) - u_{d-4}(n, j)| = \Theta(n^{d-3}(\gamma_{d-3}/\gamma)^n)$ for
   $j \in \{d - 2, d - 1\}$;
2. `double_exp_lower_bound_bad_j`: $\log|y| \ge C n^{-(d-4)}(\gamma/\gamma_{d-3})^n$
   (Equation 15);
3. `double_exp_lower_bound`: unified doubly-exponential lower bound
   $\log|y| \ge C n^{-(d-4)}(\gamma/\gamma_{d-3})^n$ valid for every non-trivial solution
   $(x, y)$ ($|y| \ge 2$) of every type $j \in \{0, \dots, d - 1\}$.
-/

@[expose] public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-! ### Asymptotics of $u_{d-3}(n, j) - u_{d-4}(n, j)$ and Equation (15) -/

/-- For $j \in \{d - 2, d - 1\}$, the Cramer linear combination
$|u_{d-3}(n, j) - u_{d-4}(n, j)| = \Theta(n^{d-3} (\gamma_{d-3} / \gamma)^n)$
(`main.tex` line 669). -/
theorem cramerCoeffU_bad_j_sub_isBigTheta {j : Fin d} (hj : d - 2 ≤ j.1) :
    IsBigThetaSeq
      (fun n ↦ F.cramerCoeffU n j ⟨d - 3, by have := F.hd; omega⟩ -
        F.cramerCoeffU n j ⟨d - 4, by have := F.hd; omega⟩)
      (fun n ↦ (n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) := by
  have hd := F.hd
  let kAnte : Fin (d - 1) := ⟨d - 4, by omega⟩
  let kPen : Fin (d - 1) := ⟨d - 3, by omega⟩
  let kLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  let rLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  have hk_ne : kAnte ≠ kPen := by
    intro h; have := congrArg Fin.val h; dsimp [kAnte, kPen] at this; omega
  have hkAnte_last : kAnte ≠ kLast := by
    intro h; have := congrArg Fin.val h; dsimp [kAnte, kLast] at this; omega
  have hkPen_last : kPen ≠ kLast := by
    intro h; have := congrArg Fin.val h; dsimp [kPen, kLast] at this; omega
  have hr_lt_of_ne_rLast : ∀ r : Fin (d - 1), r ≠ rLast → r.1 < d - 2 := by
    intro r hr
    have hne := Fin.val_ne_of_ne hr
    have := r.2
    dsimp [rLast] at hne
    omega
  -- Transform `u_{d-3} - u_{d-4}` into `det W_U` where col `d - 4` is `l_{d-2} - l_{d-1}`,
  -- col `d - 3` is `1`, col `d - 2` is `l_{d-2}`, and cols `0..d-5` are `l_0..l_{d-5}`.
  obtain ⟨WU, hWU_def⟩ : ∃ WU : ℕ → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ,
      ∀ n r c, WU n r c =
        if c = kAnte then
          Real.log |F.eta n (F.skipIdx j r) ⟨d - 2, by omega⟩| -
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 1, by omega⟩|
        else if c = kPen then 1
        else Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by omega⟩| :=
    ⟨fun n ↦ Matrix.of fun r c ↦
      if c = kAnte then
        Real.log |F.eta n (F.skipIdx j r) ⟨d - 2, by omega⟩| -
          Real.log |F.eta n (F.skipIdx j r) ⟨d - 1, by omega⟩|
      else if c = kPen then 1
      else Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by omega⟩|, fun _ _ _ ↦ rfl⟩
  have hWU_det : ∀ n ≥ F.rootThreshold,
      F.cramerCoeffU n j kPen - F.cramerCoeffU n j kAnte = (WU n).det := by
    intro n hn_rt
    let Upen : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      (F.typeSubmatrix n j).updateCol kPen (fun _ ↦ 1)
    let Uante : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      (F.typeSubmatrix n j).updateCol kAnte (fun _ ↦ 1)
    let τ : Equiv.Perm (Fin (d - 1)) := Equiv.swap kAnte kPen
    have hsign : (Equiv.Perm.sign τ : ℝ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap hk_ne]
    let Uante' : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Uante.submatrix id τ
    have hdet_swap : Uante'.det = -Uante.det := by
      have hp := Matrix.det_permute τ Uante.transpose
      rw [Matrix.det_transpose] at hp
      have htr : (Uante.transpose.submatrix τ id).det = Uante'.det := by
        rw [← Matrix.det_transpose (Uante.transpose.submatrix τ id)]
        congr 1
      rw [htr, hsign, neg_one_mul] at hp
      exact hp
    let W1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      Upen.updateCol kAnte
        (fun r ↦ Upen r kAnte + Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|)
    have hW1_det : W1.det = Upen.det + Uante'.det := by
      have hu_ante' : Uante' =
          Upen.updateCol kAnte (fun r ↦ Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|) := by
        ext r c
        simp only [Uante', Matrix.submatrix_apply, id_eq, Matrix.updateCol_apply]
        by_cases hc_ante : c = kAnte
        · rw [hc_ante]
          have hτ : τ kAnte = kPen := Equiv.swap_apply_left kAnte kPen
          have hkPen_eq : (⟨kPen.1, by omega⟩ : Fin d) = ⟨d - 3, by omega⟩ := Fin.ext rfl
          simp only [Uante, Matrix.updateCol_ne hk_ne.symm, typeSubmatrix_def, Matrix.of_apply,
            hτ, ↓reduceIte, hkPen_eq]
        · by_cases hc_pen : c = kPen
          · rw [hc_pen]
            have hτ : τ kPen = kAnte := Equiv.swap_apply_right kAnte kPen
            simp [Uante, Upen, τ, hτ, hk_ne.symm, typeSubmatrix_def]
          · have hτ : τ c = c := Equiv.swap_apply_of_ne_of_ne hc_ante hc_pen
            simp [Uante, Upen, τ, hτ, hc_ante, hc_pen, typeSubmatrix_def]
      have hsum_col : Upen.updateCol kAnte
          (fun r ↦ Upen r kAnte + Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|) =
          Upen.updateCol kAnte (Upen.col kAnte +
            (fun r ↦ Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|)) := by
        ext r c; by_cases hc : c = kAnte <;> simp [hc]
      have hself : Upen.updateCol kAnte (Upen.col kAnte) = Upen := by
        ext r c; by_cases hc : c = kAnte <;> simp [hc]
      dsimp only [W1]
      rw [hsum_col, Matrix.det_updateCol_add, hself, hu_ante']
    let S : Finset (Fin (d - 1)) := ((Finset.univ.erase kAnte).erase kPen).erase kLast
    have hkAnte_not_S : kAnte ∉ S := fun hm ↦
      (Finset.notMem_erase kAnte Finset.univ)
        (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    let W2 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      W1.updateCol kAnte (fun r ↦ W1 r kAnte + ∑ c ∈ S, W1 r c)
    have hW2_det : W2.det = W1.det := det_updateCol_add_sum W1 kAnte S hkAnte_not_S
    let W3 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      W2.updateCol kAnte (fun r ↦ W2 r kAnte + 2 * W2 r kLast)
    have hW3_det : W3.det = W2.det := det_updateCol_add_smul W2 hkAnte_last 2
    have hW3_eq : W3 = WU n := by
      ext r c
      by_cases hc_ante : c = kAnte
      · rw [hc_ante]
        simp only [W3, Matrix.updateCol_self, W2, Matrix.updateCol_ne hkAnte_last.symm, hWU_def,
          ↓reduceIte]
        have hsum_all := F.sum_log_abs_eta_eq_zero hn_rt (F.skipIdx j r)
        have hsplit1 := Finset.add_sum_erase Finset.univ
          (fun k : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) k|)
          (Finset.mem_univ ⟨d - 1, by omega⟩)
        have hpen_mem : (⟨d - 2, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨d - 1, by omega⟩ := by
          rw [Finset.mem_erase]
          exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩
        have hsplit2 := Finset.add_sum_erase (Finset.univ.erase ⟨d - 1, by omega⟩)
          (fun k : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) k|) hpen_mem
        have hante_mem : (⟨d - 3, by omega⟩ : Fin d) ∈
            (Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩ := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
        have hsplit3 := Finset.add_sum_erase
          ((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩)
          (fun k : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) k|) hante_mem
        have hlast3_mem : (⟨d - 4, by omega⟩ : Fin d) ∈
            ((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
              ⟨d - 3, by omega⟩ := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega),
            Fin.ne_of_val_ne (by dsimp; omega)⟩
        have hsplit4 := Finset.add_sum_erase
          (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase ⟨d - 3, by omega⟩)
          (fun k : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) k|) hlast3_mem
        have hsum_S : ∑ col ∈ S, W1 r col =
            ∑ k ∈ (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
              ⟨d - 3, by omega⟩).erase ⟨d - 4, by omega⟩,
              Real.log |F.eta n (F.skipIdx j r) k| := by
          refine Finset.sum_bij
            (fun (col : Fin (d - 1)) (hcol : col ∈ S) ↦ (⟨col.1, by omega⟩ : Fin d))
            ?_ ?_ ?_ ?_
          · intro col hcol
            have hcol2 := col.2
            have hne0 : col.1 ≠ d - 2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hcol).1
            have hne1 : col.1 ≠ d - 3 :=
              Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
            have hne2 : col.1 ≠ d - 4 :=
              Fin.val_ne_of_ne
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).2).1
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; simp only at this; omega
            · intro h; have := congrArg Fin.val h; simp only at this; omega
            · intro h; have := congrArg Fin.val h; simp only at this; omega
            · intro h; have := congrArg Fin.val h; simp only at this; omega
          · intro a _ b _ h
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact Fin.ext hv
          · intro k hk
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
            have h1 : k.1 ≠ d - 4 := Fin.val_ne_of_ne hk.1
            have h2 : k.1 ≠ d - 3 := Fin.val_ne_of_ne hk.2.1
            have h3 : k.1 ≠ d - 2 := Fin.val_ne_of_ne hk.2.2.1
            have h4 : k.1 ≠ d - 1 := Fin.val_ne_of_ne hk.2.2.2
            have hk2 := k.2
            have hlt : k.1 < d - 1 := by omega
            refine ⟨⟨k.1, hlt⟩, ?_, Fin.ext rfl⟩
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨Fin.ne_of_val_ne (by dsimp [kLast]; omega),
              Fin.ne_of_val_ne (by dsimp [kPen]; omega),
              Fin.ne_of_val_ne (by dsimp [kAnte]; omega)⟩
          · intro col hcol
            have hc1 : col ≠ kPen := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
            have hc2 : col ≠ kAnte :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).2).1
            simp [W1, Matrix.updateCol_ne hc2, Upen, Matrix.updateCol_ne hc1, typeSubmatrix_def]
        have hkAnte_eq : (⟨kAnte.1, by omega⟩ : Fin d) = ⟨d - 4, by omega⟩ := Fin.ext rfl
        have hw1_ante : W1 r kAnte =
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 4, by omega⟩| +
              Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩| := by
          simp [W1, Matrix.updateCol_self, Upen, Matrix.updateCol_ne hk_ne, typeSubmatrix_def,
            hkAnte_eq]
        have hw1_last : W1 r kLast =
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 2, by omega⟩| := by
          simp [W1, Matrix.updateCol_ne hkAnte_last.symm, Upen,
            Matrix.updateCol_ne hkPen_last.symm, typeSubmatrix_def, kLast]
        rw [hw1_ante, hsum_S, hw1_last]
        have htot :
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 1, by omega⟩| +
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 2, by omega⟩| +
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩| +
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 4, by omega⟩| +
            ∑ k ∈ (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
              ⟨d - 3, by omega⟩).erase ⟨d - 4, by omega⟩,
              Real.log |F.eta n (F.skipIdx j r) k| = 0 := by
          simp only [add_assoc]
          rw [hsplit4, hsplit3, hsplit2, hsplit1]
          exact hsum_all
        have hsum_eq :
            (∑ k ∈ (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
              ⟨d - 3, by omega⟩).erase ⟨d - 4, by omega⟩,
              Real.log |F.eta n (F.skipIdx j r) k|) =
            -(Real.log |F.eta n (F.skipIdx j r) ⟨d - 1, by omega⟩| +
              Real.log |F.eta n (F.skipIdx j r) ⟨d - 2, by omega⟩| +
              Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩| +
              Real.log |F.eta n (F.skipIdx j r) ⟨d - 4, by omega⟩|) := by
          linarith only [htot]
        rw [hsum_eq]
        ring
      · by_cases hc_pen : c = kPen
        · rw [hc_pen]
          simp [W3, W2, W1, Upen, hWU_def, hk_ne.symm]
        · simp [W3, W2, W1, Upen, typeSubmatrix_def, hWU_def, hc_ante, hc_pen]
    change Upen.det - Uante.det = (WU n).det
    rw [← hW3_eq, hW3_det, hW2_det, hW1_det, hdet_swap]
    ring
  -- Expand `(WU n).det` along column `kAnte` (`d - 4`)
  let eIdx : Fin (d - 1) ≃ Fin ((d - 2) + 1) := finCongr (by omega)
  have hWU_expand : ∀ n, (WU n).det =
      ∑ r : Fin (d - 1),
        (-1 : ℝ) ^ (r.1 + (d - 4)) * (WU n r kAnte) *
          (((WU n).reindex eIdx eIdx).submatrix
            (eIdx r).succAbove (eIdx kAnte).succAbove).det := by
    intro n
    rw [← Matrix.det_reindex_self eIdx (WU n), Matrix.det_succ_column _ (eIdx kAnte)]
    refine Finset.sum_bij (fun r _ ↦ eIdx.symm r) (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ eIdx.symm.injective h)
      (fun r _ ↦ ⟨eIdx r, Finset.mem_univ _, eIdx.symm_apply_apply r⟩)
      (fun r _ ↦ ?_)
    have he_eq : eIdx (eIdx.symm r) = r := eIdx.apply_symm_apply r
    have hval1 : r.1 + (eIdx kAnte).1 = (eIdx.symm r).1 + (d - 4) := rfl
    have hent : ((WU n).reindex eIdx eIdx) r (eIdx kAnte) = WU n (eIdx.symm r) kAnte := by
      simp [Matrix.reindex_apply]
    rw [hval1, hent, he_eq]
  have hsuccAbove_val : ∀ {m : ℕ} (p : Fin (m + 1)) (x : Fin m),
      (p.succAbove x).1 = if x.1 < p.1 then x.1 else x.1 + 1 := by
    intro m p x
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp [Fin.val_succ]
  have hskip_low : ∀ (r : Fin (d - 1)) (hr : r.1 < d - 2),
      F.skipIdx j r = ⟨r.1, by omega⟩ := by
    intro r hr
    ext
    simp only [SplitRecurrenceFamily.skipIdx_def, Fin.val_cast, hsuccAbove_val]
    split_ifs <;> omega
  have heIdx_val : ∀ x : Fin (d - 1), (eIdx x).1 = x.1 := fun _ ↦ rfl
  have heIdx_symm_val : ∀ x : Fin (d - 2 + 1), (eIdx.symm x).1 = x.1 := fun _ ↦ rfl
  have hskip_last : d - 2 ≤ (F.skipIdx j rLast).1 := by
    have hj2 := j.2
    simp only [SplitRecurrenceFamily.skipIdx_def, Fin.val_cast, hsuccAbove_val, rLast]
    split_ifs <;> omega
  have hlast_sub : ∀ n,
      (((WU n).reindex eIdx eIdx).submatrix
        (eIdx rLast).succAbove (eIdx kAnte).succAbove) = F.badJMinor1 n := by
    intro n
    ext r c
    have hr_sub : eIdx.symm ((eIdx rLast).succAbove r) = ⟨r.1, by omega⟩ := by
      ext
      have hr2 := r.2
      simp only [heIdx_symm_val, heIdx_val, hsuccAbove_val, rLast]
      split_ifs; omega
    have hc_sub : eIdx.symm ((eIdx kAnte).succAbove c) =
        ⟨if c.1 < d - 4 then c.1 else c.1 + 1, by have := c.2; split_ifs <;> omega⟩ := by
      ext
      simp only [heIdx_symm_val, heIdx_val, hsuccAbove_val, kAnte]
    have hc_ne_ante : eIdx.symm ((eIdx kAnte).succAbove c) ≠ kAnte := by
      intro h; have hv := congrArg Fin.val h; rw [hc_sub] at hv
      dsimp [kAnte] at hv; split_ifs at hv <;> omega
    have hnot_ante :
        (⟨if c.1 < d - 4 then c.1 else c.1 + 1, by have := c.2; split_ifs <;> omega⟩ :
          Fin (d - 1)) ≠ kAnte := by
      rw [← hc_sub]; exact hc_ne_ante
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, hr_sub, hc_sub, hWU_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_ante),
      hskip_low ⟨r.1, by omega⟩ r.isLt, badJMinor1_def, Matrix.of_apply]
    have hc2 := c.2
    by_cases hc4 : c.1 = d - 4
    · simp only [hc4, ↓reduceIte]
      split_ifs <;> simp [kPen] <;> omega
    · have hnot_pen :
          (⟨if c.1 < d - 4 then c.1 else c.1 + 1, by split_ifs <;> omega⟩ : Fin (d - 1)) ≠
            kPen := by
        intro h; have hv := congrArg Fin.val h; dsimp [kPen] at hv; split_ifs at hv <;> omega
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_pen), ite_eq_right hc4]
      by_cases hc3 : c.1 = d - 3
      · simp only [hc3, ↓reduceIte]
        congr 3; ext; dsimp; split_ifs <;> omega
      · simp only [hc3, ↓reduceIte]
        congr 3; ext; dsimp; split_ifs <;> omega
  have hne_p : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  choose cE hcE nE hnE using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
  let B0 : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cE
  have hB0_pos : 0 < B0 := by
    obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
    have := hcE p; have := Finset.le_sup' cE hp; dsimp [B0]; linarith only [this, ‹0 < cE p›]
  let Cmin : ℝ := ((d - 2).factorial : ℝ) * B0 ^ (d - 3)
  have hCmin_pos : 0 < Cmin := by positivity
  obtain ⟨nMin, hminor_O⟩ : ∃ nMin : ℕ, ∀ (r : Fin (d - 1)) {n : ℕ}, nMin ≤ n →
      |(((WU n).reindex eIdx eIdx).submatrix
        (eIdx r).succAbove (eIdx kAnte).succAbove).det| ≤ Cmin * (n : ℝ) ^ (d - 3) := by
    refine ⟨max (Finset.univ.sup nE) 1, fun r n hn ↦ ?_⟩
    have hn_E : Finset.univ.sup nE ≤ n := le_of_max_le_left hn
    have hn_1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    let cOne : Fin (d - 2) := ⟨d - 4, by omega⟩
    have hcOne_col : ∀ m : Fin (d - 2),
        (((WU n).reindex eIdx eIdx).submatrix
          (eIdx r).succAbove (eIdx kAnte).succAbove) m cOne = 1 := by
      intro m
      have hc_sub : eIdx.symm ((eIdx kAnte).succAbove cOne) = kPen := by
        ext
        simp only [heIdx_symm_val, heIdx_val, hsuccAbove_val, kAnte, kPen, cOne]
        split_ifs <;> omega
      simp only [Matrix.submatrix_apply, Matrix.reindex_apply, hc_sub, hWU_def,
        hk_ne.symm, ↓reduceIte]
    let Msub : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
      ((WU n).reindex eIdx eIdx).submatrix (eIdx r).succAbove (eIdx kAnte).succAbove
    have hMsub_upd : Msub.updateCol cOne (fun _ ↦ 1) = Msub := by
      ext m col
      by_cases hc : col = cOne
      · rw [hc, Matrix.updateCol_self]; exact (hcOne_col m).symm
      · simp [Matrix.updateCol_ne hc]
    have hbound := abs_det_updateCol_bound Msub cOne (fun _ ↦ 1) zero_le_one
      (fun m col hcol ↦ by
        have hc_ne_ante : eIdx.symm ((eIdx kAnte).succAbove col) ≠ kAnte := by
          intro h; have hv := congrArg Fin.val h
          have hcol2 := col.2
          simp only [heIdx_symm_val, heIdx_val, hsuccAbove_val, kAnte] at hv
          split_ifs at hv <;> omega
        have hc_ne_pen : eIdx.symm ((eIdx kAnte).succAbove col) ≠ kPen := by
          intro h; apply hcol; ext
          have hv := congrArg Fin.val h
          have hcol2 := col.2
          have hcol_ne : col.1 ≠ d - 4 := Fin.val_ne_of_ne hcol
          simp only [heIdx_symm_val, heIdx_val, hsuccAbove_val, kAnte, kPen] at hv
          split_ifs at hv <;> omega
        simp only [Msub, Matrix.submatrix_apply, Matrix.reindex_apply, hWU_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc_ne_ante),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc_ne_pen)]
        let p : Fin d × Fin d :=
          (F.skipIdx j (eIdx.symm ((eIdx r).succAbove m)),
           ⟨(eIdx.symm ((eIdx kAnte).succAbove col)).1, by omega⟩)
        have h1 := hnE p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_E)
        dsimp only at h1
        have hc_le : cE p ≤ B0 :=
          (Finset.le_sup' cE (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
        have hp_le : |Real.log (|F.eta n p.1 p.2|)| ≤ B0 * (n : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le)
        dsimp only [p] at hp_le
        exact hp_le)
      (fun _ ↦ by norm_num)
    rw [hMsub_upd, mul_one] at hbound
    have hd_sub : d - 2 - 1 = d - 3 := by omega
    rw [hd_sub, mul_pow] at hbound
    exact hbound.trans_eq (by ring)
  -- Combine main row `rLast` (`Θ(n) * Θ(n^{d-4}(γ_{d-3}/γ)^n)`) and low rows
  -- (`O(n^{d-3}(|δ_{d-1}|/γ)^n)`).
  obtain ⟨⟨cM1O, hcM1O, nM1O, hnM1O⟩, ⟨cM1Ω, hcM1Ω, nM1Ω, hnM1Ω⟩⟩ :=
    F.badJMinor1_det_isBigTheta
  obtain ⟨⟨cHighO, hcHighO, nHighO, hnHighO⟩, ⟨cHighΩ, hcHighΩ, nHighΩ, hnHighΩ⟩⟩ :=
    F.log_abs_eta_last_sub_penult_col_high_isBigTheta (i := F.skipIdx j rLast) hskip_last
  let Sprev : Finset (Fin (d - 1)) := Finset.univ.erase rLast
  have hSprev_ne : Sprev.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_erase.mpr
    ⟨Fin.ne_of_val_ne (by dsimp [rLast]; omega), Finset.mem_univ _⟩⟩
  choose cLow0 hcLow0 nLow0 hnLow0 using fun i : Fin (d - 2) ↦
    F.log_abs_eta_last_sub_penult_col_isBigO (i := ⟨i.1, by omega⟩) (by have := i.2; dsimp; omega)
  let i0Low : Fin (d - 2) := ⟨0, by omega⟩
  let ClowMax : ℝ := Finset.univ.sup' ⟨i0Low, Finset.mem_univ i0Low⟩ cLow0
  have hClow_pos : 0 < ClowMax :=
    lt_of_lt_of_le (hcLow0 i0Low) (Finset.le_sup' cLow0 (Finset.mem_univ i0Low))
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  obtain ⟨nLow, hlow_unif⟩ : ∃ nLow : ℕ, ∀ (i : Fin (d - 2)) {n : ℕ}, nLow ≤ n →
      |Real.log (|F.eta n ⟨i.1, by omega⟩ ⟨d - 1, by omega⟩|) -
        Real.log (|F.eta n ⟨i.1, by omega⟩ ⟨d - 2, by omega⟩|)| ≤
      ClowMax * (|F.δLast| / F.topRoot) ^ n := by
    refine ⟨Finset.univ.sup nLow0, fun i n hn ↦ ?_⟩
    have h1 := hnLow0 i n ((Finset.le_sup (Finset.mem_univ i)).trans hn); dsimp only at h1
    have hcL : cLow0 i ≤ ClowMax := Finset.le_sup' cLow0 (Finset.mem_univ i)
    exact h1.trans (mul_le_mul_of_nonneg_right hcL (by positivity))
  have hδ_nn : 0 ≤ |F.δLast| / F.topRoot := div_nonneg (abs_nonneg _) hγ_pos.le
  have hrB_nn : 0 ≤ F.anteRoot / F.topRoot :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  have hδ_lt_ante : |F.δLast| / F.topRoot < F.anteRoot / F.topRoot :=
    div_lt_div_of_pos_right F.abs_δLast_lt_γAnte hγ_pos
  let Cerr : ℝ := (Sprev.card : ℝ) * ClowMax * Cmin
  obtain ⟨nErr, hnErr⟩ := isLittleOSeq_pow_of_lt hδ_nn hδ_lt_ante
    ((cHighΩ * cM1Ω / 2) / Cerr) (by positivity)
  let Nall : ℕ := max (max (max F.rootThreshold (max nM1O nM1Ω)) (max nHighO nHighΩ))
    (max (max nMin nLow) (max nErr 1))
  have hbounds : ∀ n ≥ Nall,
      (cHighΩ * cM1Ω / 2) * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) ≤
        |F.cramerCoeffU n j kPen - F.cramerCoeffU n j kAnte| ∧
      |F.cramerCoeffU n j kPen - F.cramerCoeffU n j kAnte| ≤
        (cHighO * cM1O + cHighΩ * cM1Ω / 2) *
          ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) := by
    intro n hn
    have hL := le_of_max_le_left hn
    have hR := le_of_max_le_right hn
    have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) hL)
    have hn_1O : nM1O ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
    have hn_1Ω : nM1Ω ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
    have hn_HO : nHighO ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
    have hn_HΩ : nHighΩ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
    have hn_Min : nMin ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) hR)
    have hn_Low : nLow ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) hR)
    have hn_Err : nErr ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    obtain ⟨fTerm, hfTerm_def⟩ : ∃ fTerm : Fin (d - 1) → ℝ,
        ∀ r, fTerm r = (-1 : ℝ) ^ (r.1 + (d - 4)) * (WU n r kAnte) *
          (((WU n).reindex eIdx eIdx).submatrix
            (eIdx r).succAbove (eIdx kAnte).succAbove).det := ⟨_, fun _ ↦ rfl⟩
    rw [hWU_det n hn_rt, hWU_expand n]
    simp_rw [← hfTerm_def]
    rw [← Finset.add_sum_erase Finset.univ fTerm (Finset.mem_univ rLast)]
    have hmain_abs : |fTerm rLast| =
        |Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 1, by omega⟩|) -
          Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 2, by omega⟩|)| *
          |(F.badJMinor1 n).det| := by
      rw [hfTerm_def, hlast_sub n, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, hWU_def]
      simp only [↓reduceIte]
      rw [abs_sub_comm]
    have hHO := hnHighO n hn_HO; dsimp only at hHO
    have hHΩ := hnHighΩ n hn_HΩ; dsimp only at hHΩ
    have h1O := hnM1O n hn_1O; dsimp only at h1O
    have h1Ω := hnM1Ω n hn_1Ω; dsimp only at h1Ω
    have hpow_eq : (n : ℝ) ^ (d - 3) = (n : ℝ) ^ (d - 4) * (n : ℝ) := by
      rw [show d - 3 = (d - 4) + 1 by omega, pow_succ]
    have herr_sum : |∑ r ∈ Sprev, fTerm r| ≤
        (cHighΩ * cM1Ω / 2) * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) := by
      have hterm : ∀ r ∈ Sprev, |fTerm r| ≤
          ClowMax * Cmin * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
        intro r hr
        have hr_lt : r.1 < d - 2 := hr_lt_of_ne_rLast r (Finset.mem_erase.mp hr).1
        have h1 := hlow_unif ⟨r.1, hr_lt⟩ hn_Low
        have h2 := hminor_O r hn_Min
        rw [hfTerm_def, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hwu_r : |WU n r kAnte| =
            |Real.log (|F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩|) -
              Real.log (|F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩|)| := by
          rw [hWU_def]; simp only [↓reduceIte, hskip_low r hr_lt]
          rw [abs_sub_comm]
        rw [hwu_r]
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hdec := hnErr n hn_Err; dsimp only at hdec
      rw [abs_of_nonneg (pow_nonneg hδ_nn n), abs_of_nonneg (pow_nonneg hrB_nn n)] at hdec
      calc |∑ r ∈ Sprev, fTerm r|
          ≤ ∑ r ∈ Sprev, |fTerm r| := Finset.abs_sum_le_sum_abs fTerm Sprev
        _ ≤ ∑ _r ∈ Sprev,
              ClowMax * Cmin * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) :=
            Finset.sum_le_sum hterm
        _ = Cerr * (n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp [Cerr]; ring
        _ ≤ Cerr * (n : ℝ) ^ (d - 3) *
              (((cHighΩ * cM1Ω / 2) / Cerr) * (F.anteRoot / F.topRoot) ^ n) := by gcongr
        _ = (cHighΩ * cM1Ω / 2) * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) := by
            field_simp [show Cerr ≠ 0 by positivity]
    have htri_lo := abs_sub_abs_le_abs_sub (fTerm rLast) (-(∑ r ∈ Sprev, fTerm r))
    rw [sub_neg_eq_add, abs_neg, hmain_abs] at htri_lo
    have htri_hi := abs_add_le (fTerm rLast) (∑ r ∈ Sprev, fTerm r)
    rw [hmain_abs] at htri_hi
    have hmain_ge : cHighΩ * cM1Ω * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) ≤
        |Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 1, by omega⟩|) -
          Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 2, by omega⟩|)| *
          |(F.badJMinor1 n).det| := by
      calc cHighΩ * cM1Ω * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n)
          = (cHighΩ * (n : ℝ)) * (cM1Ω * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n)) := by
            rw [hpow_eq]; ring
        _ ≤ |Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 1, by omega⟩|) -
              Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 2, by omega⟩|)| *
              |(F.badJMinor1 n).det| := mul_le_mul hHΩ h1Ω (by positivity) (abs_nonneg _)
    have hmain_le :
        |Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 1, by omega⟩|) -
          Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 2, by omega⟩|)| *
          |(F.badJMinor1 n).det| ≤
        cHighO * cM1O * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) := by
      calc |Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 1, by omega⟩|) -
              Real.log (|F.eta n (F.skipIdx j rLast) ⟨d - 2, by omega⟩|)| *
            |(F.badJMinor1 n).det|
          ≤ (cHighO * (n : ℝ)) * (cM1O * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n)) :=
            mul_le_mul hHO h1O (abs_nonneg _) (by positivity)
        _ = cHighO * cM1O * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) := by
            rw [hpow_eq]; ring
    exact ⟨by linarith only [htri_lo, herr_sum, hmain_ge],
      by linarith only [htri_hi, herr_sum, hmain_le]⟩
  refine ⟨⟨cHighO * cM1O + cHighΩ * cM1Ω / 2, by positivity, Nall, fun n hn ↦ (hbounds n hn).2⟩,
    ⟨cHighΩ * cM1Ω / 2, by positivity, Nall, fun n hn ↦ (hbounds n hn).1⟩⟩

/-- **Equation (15)**: for any solution $(x, y)$ with $|y| \ge 2$ of type $j \in \{d - 2, d - 1\}$,
$\log|y| \ge C n^{-(d-4)} (\gamma / \gamma_{d-3})^n$. -/
theorem double_exp_lower_bound_bad_j :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∀ {j : Fin d}, d - 2 ≤ j.1 → F.IsSolutionType n x y j →
      C * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / F.anteRoot) ^ n ≤
        Real.log |(y : ℝ)| := by
  have hd := F.hd
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hante_lt_top : F.anteRoot < F.topRoot := by
    change F.γ ⟨d - 3, by omega⟩ < F.γ ⟨d - 1, by omega⟩
    rw [← F.γ_penult_eq_last]
    exact F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
  have hante_pos : 0 < F.anteRoot :=
    lt_of_lt_of_le zero_lt_one F.one_le_anteRoot_and_one_lt_topRoot.1
  obtain ⟨Ccr, hCcr, nCr, hnCr⟩ := F.cramer_lincomb_bound
  obtain ⟨cR₁, _, cI, nReg, hcR₁, _, hcI, hnReg⟩ := F.lem_regNindex
  let hbt := fun j : {j : Fin d // d - 2 ≤ j.1} ↦ F.cramerCoeffU_bad_j_sub_isBigTheta j.2
  choose cU_O hcU_O nU_O hnU_O using fun j ↦ (hbt j).1
  choose cU_Ω hcU_Ω nU_Ω hnU_Ω using fun j ↦ (hbt j).2
  have hne_sub : Nonempty {j : Fin d // d - 2 ≤ j.1} := ⟨⟨⟨d - 1, by omega⟩, by dsimp; omega⟩⟩
  let cUmin : ℝ := Finset.univ.inf' Finset.univ_nonempty cU_Ω
  have hcUmin_pos : 0 < cUmin := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hcU_Ω j
  let cUmax : ℝ := Finset.univ.sup' Finset.univ_nonempty cU_O
  have hcUmax_pos : 0 < cUmax := by
    obtain ⟨j0, hj0⟩ := Finset.univ_nonempty (α := {j : Fin d // d - 2 ≤ j.1})
    exact lt_of_lt_of_le (hcU_O j0) (Finset.le_sup' cU_O hj0)
  let Nu : ℕ := max (Finset.univ.sup nU_O) (Finset.univ.sup nU_Ω)
  let rDecay : ℝ := 1 / (F.topRoot * |F.δLast|)
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  have hrDecay_pos : 0 < rDecay := by positivity
  have hrDecay_lt1 : rDecay < 1 := by
    dsimp [rDecay]
    rw [div_lt_one (by positivity)]
    exact F.one_lt_topRoot_mul_abs_δLast
  obtain ⟨nExp, hnExp⟩ := exists_nat_mul_pow_lt_of_lt_one hrDecay_pos.le hrDecay_lt1
    (show (0 : ℝ) < (cUmin * Real.log 2) / (4 * Ccr) by positivity)
  let C : ℝ := (cR₁ / cI) / (2 * cUmax)
  refine ⟨C, by positivity, max (max (max F.rootThreshold nCr) (max nReg Nu)) (max nExp 1),
    fun n hn x y hsol hy2 j hj hj_type ↦ ?_⟩
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nCr : nCr ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nReg : nReg ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_Nu : Nu ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nExp : nExp ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank; rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
    F.etaUnit hn_rt ⟨c.1, by omega⟩
  obtain ⟨hreg_lo, _, hidx_hi⟩ := hnReg n hn_nReg hn_rt
  have hn_reg : 0 < regOfFamily u := lt_of_lt_of_le (mul_pos hcR₁ (pow_pos hn_pos _)) hreg_lo
  obtain ⟨hidx_pos, b, hb⟩ := F.exists_unit_exponents hn_rt hsol hn_reg
  let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
    (orderUnitsSubgroup (F.orderAlpha hn_rt) ⊔ torsion (F.FieldK n))
  have hidx_real_pos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr hidx_pos
  let kPen : Fin (d - 1) := ⟨d - 3, by omega⟩
  let kAnte : Fin (d - 1) := ⟨d - 4, by omega⟩
  have hk_ne : kPen ≠ kAnte := by
    intro h; have := congrArg Fin.val h; dsimp [kPen, kAnte] at this; omega
  classical
  let lam : Fin (d - 1) → ℤ := fun k ↦ if k = kPen then 1 else if k = kAnte then -1 else 0
  have hcr := hnCr n hn_nCr hn_rt hsol hy2 hj_type b hb 0 lam
  dsimp only at hcr
  have hsum_lam : ∑ i : Fin (d - 1), |(lam i : ℝ)| = 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kPen),
      ← Finset.add_sum_erase (Finset.univ.erase kPen) _
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ kAnte⟩)]
    have hrest0 : ∑ i ∈ (Finset.univ.erase kPen).erase kAnte, |(lam i : ℝ)| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ kAnte := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ kPen := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [lam, hi1, hi2]
    rw [hrest0, add_zero]
    simp [lam, hk_ne.symm]
    norm_num
  have hb_eq : (0 : ℤ) * (idx : ℤ) + ∑ i : Fin (d - 1), lam i * b i = b kPen - b kAnte := by
    rw [zero_mul, zero_add,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kPen),
      ← Finset.add_sum_erase (Finset.univ.erase kPen) _
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ kAnte⟩)]
    have hrest0 : ∑ i ∈ (Finset.univ.erase kPen).erase kAnte, lam i * b i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ kAnte := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ kPen := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [lam, hi1, hi2]
    rw [hrest0, add_zero]
    simp [lam, hk_ne.symm]
    ring
  have hu_eq : ∑ i : Fin (d - 1), (lam i : ℝ) * F.cramerCoeffU n j i =
      F.cramerCoeffU n j kPen - F.cramerCoeffU n j kAnte := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kPen),
      ← Finset.add_sum_erase (Finset.univ.erase kPen) _
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ kAnte⟩)]
    have hrest0 : ∑ i ∈ (Finset.univ.erase kPen).erase kAnte,
        (lam i : ℝ) * F.cramerCoeffU n j i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ kAnte := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ kPen := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [lam, hi1, hi2]
    rw [hrest0, add_zero]
    simp [lam, hk_ne.symm]
    ring
  have hv_eq : ((0 : ℤ) : ℝ) * (F.typeSubmatrix n j).det +
      ∑ i : Fin (d - 1), (lam i : ℝ) * F.cramerCoeffV n j i = 0 := by
    rw [Int.cast_zero, zero_mul, zero_add,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kPen),
      ← Finset.add_sum_erase (Finset.univ.erase kPen) _
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ kAnte⟩)]
    have hrest0 : ∑ i ∈ (Finset.univ.erase kPen).erase kAnte,
        (lam i : ℝ) * F.cramerCoeffV n j i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ kAnte := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ kPen := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [lam, hi1, hi2]
    rw [hrest0, add_zero]
    simp only [lam, ↓reduceIte, hk_ne.symm, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul]
    have hv0 := F.cramerCoeffV_bad_j_sub_eq_zero hj hn_rt
    linarith only [hv0]
  rw [hsum_lam, hb_eq, hu_eq, hv_eq, add_zero] at hcr
  have hdet_eq : |(F.typeSubmatrix n j).det| = regOfFamily u := by
    rw [F.abs_det_typeSubmatrix_eq hn_rt j, ← F.regOfFamily_etaUnit_eq_abs_det hn_rt]
  have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hlogy_ge : Real.log 2 ≤ Real.log |(y : ℝ)| := Real.log_le_log zero_lt_two hy_ge2
  have hlogy_pos : 0 < Real.log |(y : ℝ)| := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogy_ge
  let jSub : {j : Fin d // d - 2 ≤ j.1} := ⟨j, hj⟩
  have hu_lo := hnU_Ω jSub n ((Finset.le_sup (Finset.mem_univ jSub)).trans
    (le_trans (le_max_right _ _) hn_Nu))
  have hu_hi := hnU_O jSub n ((Finset.le_sup (Finset.mem_univ jSub)).trans
    (le_trans (le_max_left _ _) hn_Nu))
  dsimp only at hu_lo hu_hi
  have hpow_nn : 0 ≤ (n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
      (pow_nonneg (div_nonneg hante_pos.le hγ_pos.le) n)
  have hcUmin_le : cUmin ≤ cU_Ω jSub := Finset.inf'_le cU_Ω (Finset.mem_univ jSub)
  have hcUmax_ge : cU_O jSub ≤ cUmax := Finset.le_sup' cU_O (Finset.mem_univ jSub)
  let uDiff : ℝ := F.cramerCoeffU n j kPen - F.cramerCoeffU n j kAnte
  have hu_ge : cUmin * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) ≤ |uDiff| :=
    (mul_le_mul_of_nonneg_right hcUmin_le hpow_nn).trans hu_lo
  have hu_le : |uDiff| ≤ cUmax * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) :=
    hu_hi.trans (mul_le_mul_of_nonneg_right hcUmax_ge hpow_nn)
  have hγe_ge : F.topRoot ^ 2 * |F.δLast| ≤ F.gammaEps j :=
    F.topRoot_sq_mul_abs_δLast_le_gammaEps hj
  have herr_half : 2 * Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n ≤
      (1 / 2) * (|uDiff| * Real.log |(y : ℝ)|) := by
    have hnr_lt := hnExp n hn_nExp
    have hnpow_eq : (n : ℝ) ^ (d - 2) = (n : ℝ) ^ (d - 3) * (n : ℝ) := by
      rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
    calc 2 * Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n
        ≤ 2 * Ccr * (n : ℝ) ^ (d - 2) / (F.topRoot ^ 2 * |F.δLast|) ^ n := by gcongr
      _ = 2 * Ccr * (n : ℝ) ^ (d - 3) * (1 / F.topRoot) ^ n *
            ((n : ℝ) * rDecay ^ n) := by
          dsimp [rDecay]
          have hprod : (1 / F.topRoot) * (1 / (F.topRoot * |F.δLast|)) =
              1 / (F.topRoot ^ 2 * |F.δLast|) := by
            field_simp [hγ_pos.ne', hδ_pos.ne']
          calc 2 * Ccr * (n : ℝ) ^ (d - 2) / (F.topRoot ^ 2 * |F.δLast|) ^ n
              = 2 * Ccr * (n : ℝ) ^ (d - 3) * (n : ℝ) *
                  (1 / (F.topRoot ^ 2 * |F.δLast|)) ^ n := by
                rw [hnpow_eq, one_div_pow]; ring
            _ = 2 * Ccr * (n : ℝ) ^ (d - 3) * (n : ℝ) *
                  ((1 / F.topRoot) * (1 / (F.topRoot * |F.δLast|))) ^ n := by
                rw [hprod]
            _ = 2 * Ccr * (n : ℝ) ^ (d - 3) * (1 / F.topRoot) ^ n *
                  ((n : ℝ) * (1 / (F.topRoot * |F.δLast|)) ^ n) := by
                rw [mul_pow]; ring
      _ ≤ 2 * Ccr * (n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n *
            ((n : ℝ) * rDecay ^ n) := by
          have h1 : (1 : ℝ) ≤ F.anteRoot := F.one_le_anteRoot_and_one_lt_topRoot.1
          gcongr
      _ ≤ 2 * Ccr * (n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n *
            ((cUmin * Real.log 2) / (4 * Ccr)) := by gcongr
      _ = (1 / 2) * (cUmin * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) *
            Real.log 2) := by
          field_simp [hCcr.ne']; norm_num
      _ ≤ (1 / 2) * (|uDiff| * Real.log |(y : ℝ)|) := by gcongr
  have htri_lo := abs_sub_abs_le_abs_sub
    (uDiff * Real.log |(y : ℝ)|)
    ((F.typeSubmatrix n j).det * (((b kPen - b kAnte : ℤ) : ℝ) / (idx : ℝ)))
  rw [abs_sub_comm] at htri_lo
  rw [abs_mul, abs_of_nonneg hlogy_pos.le, abs_mul, abs_div,
    abs_of_pos hidx_real_pos, hdet_eq] at htri_lo
  have htri_hi := abs_sub_abs_le_abs_sub
    ((F.typeSubmatrix n j).det * (((b kPen - b kAnte : ℤ) : ℝ) / (idx : ℝ)))
    (uDiff * Real.log |(y : ℝ)|)
  rw [abs_mul uDiff (Real.log |(y : ℝ)|),
    abs_of_nonneg hlogy_pos.le, abs_mul, abs_div,
    abs_of_pos hidx_real_pos, hdet_eq] at htri_hi
  have hprod_ge : (1 / 2) * (|uDiff| * Real.log |(y : ℝ)|) ≤
      regOfFamily u * (|((b kPen - b kAnte : ℤ) : ℝ)| / (idx : ℝ)) := by
    dsimp [uDiff] at htri_lo ⊢; linarith only [htri_lo, herr_half, hcr]
  have hprod_le : regOfFamily u * (|((b kPen - b kAnte : ℤ) : ℝ)| / (idx : ℝ)) ≤
      (3 / 2) * (|uDiff| * Real.log |(y : ℝ)|) := by
    dsimp [uDiff] at htri_hi ⊢; linarith only [htri_hi, herr_half, hcr]
  have hb_ne_zero : b kPen - b kAnte ≠ 0 := by
    intro hb0; rw [hb0, Int.cast_zero, abs_zero, zero_div, mul_zero] at hprod_ge
    have hu_pos : 0 < |uDiff| := lt_of_lt_of_le (by positivity) hu_ge
    linarith only [hprod_ge, mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos hu_pos hlogy_pos)]
  have hb_ge_one : (1 : ℝ) ≤ |((b kPen - b kAnte : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hb_ne_zero
  have hratio_ge : (cR₁ / cI) * (n : ℝ) ≤ regOfFamily u / (idx : ℝ) := by
    have hpow_eq : (n : ℝ) ^ (d - 1) = (n : ℝ) ^ (d - 2) * (n : ℝ) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hidx_real_pos]
    calc cR₁ * (n : ℝ) * (idx : ℝ)
        ≤ cR₁ * (n : ℝ) * (cI * (n : ℝ) ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left hidx_hi (by positivity)
      _ = (cR₁ * (n : ℝ) ^ (d - 1)) * cI := by rw [hpow_eq]; ring
      _ ≤ regOfFamily u * cI := mul_le_mul_of_nonneg_right hreg_lo hcI.le
  have hmain : (cR₁ / cI) * (n : ℝ) ≤
      (3 / 2) * (cUmax * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) *
        Real.log |(y : ℝ)|) := by
    calc (cR₁ / cI) * (n : ℝ)
        ≤ regOfFamily u / (idx : ℝ) := hratio_ge
      _ ≤ regOfFamily u * (|((b kPen - b kAnte : ℤ) : ℝ)| / (idx : ℝ)) := by
          rw [← mul_div_assoc, ← div_mul_eq_mul_div]
          exact le_mul_of_one_le_right (div_nonneg hn_reg.le hidx_real_pos.le) hb_ge_one
      _ ≤ (3 / 2) * (|uDiff| * Real.log |(y : ℝ)|) := hprod_le
      _ ≤ (3 / 2) * (cUmax * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) *
            Real.log |(y : ℝ)|) := by gcongr
  have hinv_pow : ((F.anteRoot / F.topRoot) ^ n)⁻¹ = (F.topRoot / F.anteRoot) ^ n := by
    rw [div_pow, div_pow, inv_div]
  have hzpow : (n : ℝ) ^ (-((d : ℤ) - 4)) = (n : ℝ) / (n : ℝ) ^ (d - 3) := by
    have hexp : -((d : ℤ) - 4) = 1 - ((d - 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_sub₀ hn_pos.ne', zpow_one, zpow_natCast]
  rw [hzpow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hn_pos (d - 3))]
  calc C * (n : ℝ) * (F.topRoot / F.anteRoot) ^ n
      = ((cR₁ / cI) * (n : ℝ)) /
          (2 * cUmax * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n)) *
          ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) * (F.topRoot / F.anteRoot) ^ n := by
        dsimp [C]
        field_simp [hcUmax_pos.ne', hn_pos.ne', (pow_pos (div_pos hante_pos hγ_pos) n).ne']
    _ ≤ ((3 / 2) * (cUmax * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) *
            Real.log |(y : ℝ)|)) /
          (2 * cUmax * ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n)) *
          ((n : ℝ) ^ (d - 3) * (F.anteRoot / F.topRoot) ^ n) * (F.topRoot / F.anteRoot) ^ n := by
        gcongr
    _ = (3 / 4) * Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 3) *
          (((F.anteRoot / F.topRoot) ^ n) * (F.topRoot / F.anteRoot) ^ n) := by
        field_simp [hcUmax_pos.ne', hn_pos.ne', (pow_pos (div_pos hante_pos hγ_pos) n).ne']; ring
    _ = (3 / 4) * Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 3) := by
        rw [← hinv_pow, mul_inv_cancel₀ (pow_pos (div_pos hante_pos hγ_pos) n).ne', mul_one]
    _ ≤ Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left hlogy_pos.le (by norm_num)) (by positivity)

/-- **Unified doubly-exponential lower bound (`main.tex` line 682)**: for every solution
$(x, y) \in \mathbb{Z}^2$ with $|y| \ge 2$ and $n \ge n_0$,
$\log|y| \ge C n^{-(d-4)} (\gamma / \gamma_{d-3})^n$. -/
theorem double_exp_lower_bound :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      C * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / F.anteRoot) ^ n ≤
        Real.log |(y : ℝ)| := by
  obtain ⟨C1, hC1, n1, hn1⟩ := F.double_exp_lower_bound_good_j
  obtain ⟨C2, hC2, n2, hn2⟩ := F.double_exp_lower_bound_bad_j
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  have hante_pos : 0 < F.anteRoot :=
    lt_of_lt_of_le zero_lt_one F.one_le_anteRoot_and_one_lt_topRoot.1
  have hratio_le : F.topRoot / F.anteRoot ≤ F.topRoot / |F.δLast| :=
    div_le_div_of_nonneg_left hγ_pos.le hδ_pos F.abs_δLast_lt_γAnte.le
  have hmin1 : min C1 C2 ≤ C1 := min_le_left C1 C2
  have hmin2 : min C1 C2 ≤ C2 := min_le_right C1 C2
  refine ⟨min C1 C2, lt_min hC1 hC2, max n1 n2, fun n hn x y hsol hy2 ↦ ?_⟩
  obtain ⟨j, hj_type⟩ := F.exists_solutionType n x y
  by_cases hj : j.1 < d - 2
  · have h1 := hn1 n (le_of_max_le_left hn) hsol hy2 hj hj_type
    have hpow : (F.topRoot / F.anteRoot) ^ n ≤ (F.topRoot / |F.δLast|) ^ n :=
      pow_le_pow_left₀ (div_nonneg hγ_pos.le hante_pos.le) hratio_le n
    have hzpow_nn : 0 ≤ (n : ℝ) ^ (-((d : ℤ) - 4)) := by positivity
    calc min C1 C2 * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / F.anteRoot) ^ n
        ≤ C1 * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / |F.δLast|) ^ n := by gcongr
      _ ≤ Real.log |(y : ℝ)| := h1
  · have h2 := hn2 n (le_of_max_le_right hn) hsol hy2 (by omega) hj_type
    have hzpow_nn : 0 ≤ (n : ℝ) ^ (-((d : ℤ) - 4)) := by positivity
    calc min C1 C2 * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / F.anteRoot) ^ n
        ≤ C2 * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / F.anteRoot) ^ n := by gcongr
      _ ≤ Real.log |(y : ℝ)| := h2

end SplitRecurrenceFamily
end Papers.arxiv_2406_01111
