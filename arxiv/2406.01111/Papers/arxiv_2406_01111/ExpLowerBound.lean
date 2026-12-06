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

public import Papers.arxiv_2406_01111.ExpLowerBoundLead

/-!
# Doubly-Exponential Lower Bounds for Solution Types $j < d - 2$ (Section 3.1, Eqs. 13–14)

This module proves Equations (13) and (14) of Section 3.1 of Tobias Hilgart, *"On split families of
Thue equations with linear recurrence sequences as factors"* (`arXiv:2406.01111v1`):

1. `cramerCoeffU_good_j_isBigTheta`: $|u_{d-2}(n, j)| = \Theta(n^{d-3}(|\delta_{d-1}| / \gamma)^n)$
   (Equation 13);
2. `regOfFamily_etaUnit_eq_abs_det`: $\mathrm{reg}(\eta_0(n), \dots, \eta_{d-2}(n)) =
   |\det B_{d-1}(n)|$;
3. `double_exp_lower_bound_good_j`: $\log|y| \ge C n^{-(d-4)}(\gamma / |\delta_{d-1}|)^n$
   (Equation 14).
-/

@[expose] public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-- **Equation (13)**: for $j < d - 2$,
$|u_{d-2}(n, j)| = \Theta(n^{d-3} (|\delta_{d-1}| / \gamma)^n)$. -/
theorem cramerCoeffU_good_j_isBigTheta {j : Fin d} (hj : j.1 < d - 2) :
    IsBigThetaSeq
      (fun n ↦ F.cramerCoeffU n j ⟨d - 2, by have := F.hd; omega⟩)
      (fun n ↦ (n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
  have hd := F.hd
  let kLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  let rPen : Fin (d - 1) := ⟨d - 3, by omega⟩
  let rLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  let rLast' : Fin ((d - 2) + 1) := ⟨d - 2, by omega⟩
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hr_ne : rLast ≠ rPen := by
    intro h; have := congrArg Fin.val h; dsimp [rLast, rPen] at this; omega
  have hskip_pen : F.skipIdx j rPen = iPen := by
    have hle : j.cast (by omega : d = (d - 1) + 1) ≤ rPen.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_cast, rPen]; omega
    ext
    rw [skipIdx_def, Fin.val_cast, Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    dsimp [rPen, iPen]; omega
  have hskip_last : F.skipIdx j rLast = iLast := by
    have hle : j.cast (by omega : d = (d - 1) + 1) ≤ rLast.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_cast, rLast]; omega
    ext
    rw [skipIdx_def, Fin.val_cast, Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    dsimp [rLast, iLast]; omega
  let rowSuccAbove : Fin (d - 2) → Fin (d - 1) := fun r ↦
    Fin.cast (by omega) (rLast'.succAbove r)
  let colSuccAbove (c : Fin (d - 2)) : Fin (d - 2) → Fin (d - 1) := fun idx ↦
    Fin.cast (by omega) ((Fin.castSucc (n := d - 2) c).succAbove idx)
  let U : ℕ → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun n ↦
    (F.typeSubmatrix n j).updateCol kLast (fun _ ↦ 1)
  have hU_expand : ∀ n, F.cramerCoeffU n j kLast =
      ∑ c : Fin (d - 2),
        (-1 : ℝ) ^ (rLast.1 + c.1) *
          (Real.log |F.eta n iLast ⟨c.1, by omega⟩| - Real.log |F.eta n iPen ⟨c.1, by omega⟩|) *
          ((U n).submatrix rowSuccAbove (colSuccAbove c)).det := by
    intro n
    have hdet_eq : F.cramerCoeffU n j kLast =
        ((U n).updateRow rLast ((U n) rLast - (U n) rPen)).det :=
      (det_updateRow_sub_row (U n) hr_ne).symm
    let eIdx : Fin (d - 1) ≃ Fin ((d - 2) + 1) := finCongr (by omega)
    rw [hdet_eq, ← Matrix.det_reindex_self eIdx,
      Matrix.det_succ_row _ rLast', Fin.sum_univ_castSucc]
    have hlast_zero :
        (-1 : ℝ) ^ (rLast'.1 + (Fin.last (d - 2)).1) *
          (((U n).updateRow rLast ((U n) rLast - (U n) rPen)).reindex eIdx eIdx)
            rLast' (Fin.last (d - 2)) *
          ((((U n).updateRow rLast ((U n) rLast - (U n) rPen)).reindex eIdx eIdx).submatrix
            rLast'.succAbove (Fin.last (d - 2)).succAbove).det = 0 := by
      have hr_eq : eIdx.symm rLast' = rLast := Fin.ext (by simp [eIdx, rLast', rLast])
      have hc_eq : eIdx.symm (Fin.last (d - 2)) = kLast := Fin.ext (by simp [eIdx, kLast])
      simp [Matrix.reindex_apply, hr_eq, hc_eq, U, Matrix.updateRow_self, Matrix.updateCol_self]
    rw [hlast_zero, add_zero]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hr_eq : eIdx.symm rLast' = rLast := Fin.ext (by simp [eIdx, rLast', rLast])
    have hc_eq : eIdx.symm (Fin.castSucc c) = ⟨c.1, by omega⟩ := Fin.ext (by simp [eIdx])
    have hc_ne : (⟨c.1, by omega⟩ : Fin (d - 1)) ≠ kLast := by
      intro h; have := congrArg Fin.val h; dsimp [kLast] at this; omega
    have hent : (((U n).updateRow rLast ((U n) rLast - (U n) rPen)).reindex eIdx eIdx)
          rLast' (Fin.castSucc c) =
        Real.log |F.eta n iLast ⟨c.1, by omega⟩| - Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
      simp [Matrix.reindex_apply, hr_eq, hc_eq, U, Matrix.updateRow_self,
        Matrix.updateCol_ne hc_ne, typeSubmatrix_def, hskip_last, hskip_pen]
    have hsubmat :
        ((((U n).updateRow rLast ((U n) rLast - (U n) rPen)).reindex eIdx eIdx).submatrix
          rLast'.succAbove (Fin.castSucc c).succAbove).det =
        ((U n).submatrix rowSuccAbove (colSuccAbove c)).det := by
      have hmat :
          (((U n).updateRow rLast ((U n) rLast - (U n) rPen)).reindex eIdx eIdx).submatrix
            rLast'.succAbove (Fin.castSucc c).succAbove =
          (U n).submatrix rowSuccAbove (colSuccAbove c) := by
        ext r' c'
        have hr'_eq : eIdx.symm (rLast'.succAbove r') = rowSuccAbove r' := by
          ext; dsimp [eIdx, rowSuccAbove, rLast', Fin.succAbove]
        have hc'_eq : eIdx.symm ((Fin.castSucc c).succAbove c') = colSuccAbove c c' := by
          ext; dsimp [eIdx, colSuccAbove, Fin.succAbove]
        have hr'_ne : rowSuccAbove r' ≠ rLast := by
          intro h
          have hv := congrArg Fin.val h
          have hr'_lt := r'.2
          have hlt : r'.castSucc < rLast' := by
            simp only [Fin.lt_def, Fin.val_castSucc, rLast']; omega
          dsimp [rowSuccAbove, rLast] at hv
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc] at hv
          omega
        simp only [Matrix.submatrix_apply, Matrix.reindex_apply, hr'_eq, hc'_eq]
        simp [Matrix.updateRow_ne hr'_ne]
      rw [hmat]
    have hexp_eq : rLast'.1 + (Fin.castSucc c).1 = rLast.1 + c.1 := rfl
    rw [hexp_eq, hent, hsubmat]
  choose epsM hepsM_o hepsM_eq using fun c : Fin (d - 2) ↦ F.goodJMinor_subBlock_asymp hj c
  let epsL : Fin (d - 2) → ℕ → ℝ := fun c n ↦
    (Real.log |F.eta n iLast ⟨c.1, by omega⟩| - Real.log |F.eta n iPen ⟨c.1, by omega⟩|) -
      (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n
  have hepsL_o : ∀ c : Fin (d - 2), IsLittleOSeq (epsL c) (fun n ↦ (|F.δLast| / F.topRoot) ^ n) :=
    fun c ↦ F.log_abs_eta_last_sub_penult_isLittleO ⟨c.1, by omega⟩ (by dsimp; omega)
  let leadCoeff : ℝ := F.hLast / F.topCoeff
  have hlead_ne : leadCoeff ≠ 0 := div_ne_zero F.hLast_ne_zero F.topCoeff_ne_zero
  obtain ⟨⟨cLeadO, hcLeadO, nLeadO, hnLeadO⟩, ⟨cLeadΩ, hcLeadΩ, nLeadΩ, hnLeadΩ⟩⟩ :=
    F.goodJLeadMatrix_det_isBigTheta hj
  have hSubBlock_O : ∀ c : Fin (d - 2),
      ∃ Csub > 0, ∃ nSub : ℕ, ∀ n ≥ nSub,
        |(F.goodJSubBlock hj c n).det| ≤ Csub * (n : ℝ) ^ (d - 3) := by
    intro c
    have hne_p : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    choose cE hcE nE hnE using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
    let B : ℝ := 2 + 2 * Finset.univ.sup' Finset.univ_nonempty cE
    have hB_pos : 0 < B := by
      obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
      have := hcE p; have := Finset.le_sup' cE hp; dsimp [B]; linarith
    refine ⟨((d - 3).factorial : ℝ) * B ^ (d - 3), by positivity,
      max (Finset.univ.sup nE) 1, fun n hn ↦ ?_⟩
    have hn_E : Finset.univ.sup nE ≤ n := le_of_max_le_left hn
    have hn_1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    rw [Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (d - 3)))),
        |(Equiv.Perm.sign σ : ℝ) * ∏ m : Fin (d - 3), F.goodJSubBlock hj c n (σ m) m| ≤
          (B * (n : ℝ)) ^ (d - 3) := by
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      calc ∏ m : Fin (d - 3), |F.goodJSubBlock hj c n (σ m) m|
          ≤ ∏ _m : Fin (d - 3), (B * (n : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ ?_
            simp only [goodJSubBlock_def, Matrix.of_apply]
            let p1 : Fin d × Fin d :=
              (⟨((⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove (σ m)).1,
                by have := ((⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove (σ m)).2; omega⟩,
               ⟨((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m).1,
                by have := ((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m).2; omega⟩)
            let p2 : Fin d × Fin d := (iPen, ⟨0, by omega⟩)
            have h1 := hnE p1 n ((Finset.le_sup (Finset.mem_univ p1)).trans hn_E)
            have h2 := hnE p2 n ((Finset.le_sup (Finset.mem_univ p2)).trans hn_E)
            dsimp only at h1 h2
            have hc1 : cE p1 ≤ B / 2 := by
              have hsup1 := Finset.le_sup' cE (Finset.mem_univ p1); dsimp [B]; linarith
            have hc2 : cE p2 ≤ B / 2 := by
              have hsup2 := Finset.le_sup' cE (Finset.mem_univ p2); dsimp [B]; linarith
            have hp1 : |Real.log (|F.eta n p1.1 p1.2|)| ≤ B / 2 * (n : ℝ) :=
              h1.trans (mul_le_mul_of_nonneg_right hc1 hn_pos.le)
            have hp2 : |Real.log (|F.eta n p2.1 p2.2|)| ≤ B / 2 * (n : ℝ) :=
              h2.trans (mul_le_mul_of_nonneg_right hc2 hn_pos.le)
            have t := abs_sub (Real.log |F.eta n p1.1 p1.2|) (Real.log |F.eta n p2.1 p2.2|)
            linarith
        _ = (B * (n : ℝ)) ^ (d - 3) := by simp
    calc |∑ σ : Equiv.Perm (Fin (d - 3)), (Equiv.Perm.sign σ : ℝ) *
            ∏ m : Fin (d - 3), F.goodJSubBlock hj c n (σ m) m|
        ≤ ∑ σ : Equiv.Perm (Fin (d - 3)), |(Equiv.Perm.sign σ : ℝ) *
            ∏ m : Fin (d - 3), F.goodJSubBlock hj c n (σ m) m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (d - 3)))), (B * (n : ℝ)) ^ (d - 3) :=
          Finset.sum_le_sum hterm
      _ = ((d - 3).factorial : ℝ) * B ^ (d - 3) * (n : ℝ) ^ (d - 3) := by
          simp [Fintype.card_perm, Fintype.card_fin, mul_pow, mul_assoc]
  choose cSub hcSub nSub hnSub using hSubBlock_O
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  have hU_split : ∀ n, F.cramerCoeffU n j kLast =
      -leadCoeff * (F.δLast / F.topRoot) ^ n * (F.goodJLeadMatrix hj n).det +
        ∑ c : Fin (d - 2),
          ((-1 : ℝ) ^ (rLast.1 + c.1) *
            (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
              leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n)) := by
    intro n
    rw [hU_expand n, F.goodJLeadMatrix_det_eq_sum_subBlock hj n, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1 := hepsM_eq c n
    have h2 : Real.log |F.eta n iLast ⟨c.1, by omega⟩| - Real.log |F.eta n iPen ⟨c.1, by omega⟩| =
        leadCoeff * (F.δLast / F.topRoot) ^ n + epsL c n := by
      dsimp [epsL, leadCoeff]; ring
    have hsign : (-1 : ℝ) ^ (rLast.1 + c.1) = -((-1 : ℝ) ^ ((d - 3) + c.1)) := by
      have hexp : rLast.1 + c.1 = ((d - 3) + c.1) + 1 := by dsimp [rLast]; omega
      rw [hexp, pow_succ]; ring
    rw [h1, h2, hsign]
    ring
  have hne_d2 : Nonempty (Fin (d - 2)) := ⟨⟨0, by omega⟩⟩
  let CmaxSub : ℝ := Finset.univ.sup' Finset.univ_nonempty cSub
  have hCmaxSub_pos : 0 < CmaxSub := by
    obtain ⟨c0, hc0⟩ := Finset.univ_nonempty (α := Fin (d - 2))
    exact lt_of_lt_of_le (hcSub c0) (Finset.le_sup' cSub hc0)
  let η : ℝ := (|leadCoeff| * cLeadΩ) /
    (2 * ((d - 2 : ℕ) : ℝ) * (CmaxSub + 1 + |leadCoeff|))
  have hη_pos : 0 < η := by
    have h1 : 0 < |leadCoeff| := abs_pos.mpr hlead_ne
    have h2 : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  choose nEpsM hnEpsM using fun c : Fin (d - 2) ↦ hepsM_o c (min 1 η) (by positivity)
  choose nEpsL hnEpsL using fun c : Fin (d - 2) ↦ hepsL_o c η hη_pos
  let Nall : ℕ := max (max (max nLeadO nLeadΩ) (max (Finset.univ.sup nSub) 1))
    (max (Finset.univ.sup nEpsM) (Finset.univ.sup nEpsL))
  have hU_bounds : ∀ n ≥ Nall,
      (|leadCoeff| * cLeadΩ / 2) * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) ≤
        |F.cramerCoeffU n j kLast| ∧
      |F.cramerCoeffU n j kLast| ≤
        (|leadCoeff| * cLeadO + |leadCoeff| * cLeadΩ / 2) *
          ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
    intro n hn
    have hn_LO : nLeadO ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_of_max_le_left hn))
    have hn_LΩ : nLeadΩ ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_of_max_le_left hn))
    have hn_Sub : Finset.univ.sup nSub ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    have hLO := hnLeadO n hn_LO; dsimp only at hLO
    have hLΩ := hnLeadΩ n hn_LΩ; dsimp only at hLΩ
    have herr_sum :
        |∑ c : Fin (d - 2),
          ((-1 : ℝ) ^ (rLast.1 + c.1) *
            (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
              leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n))| ≤
          (|leadCoeff| * cLeadΩ / 2) * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
      have hterm : ∀ c ∈ (Finset.univ : Finset (Fin (d - 2))),
          |(-1 : ℝ) ^ (rLast.1 + c.1) *
            (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
              leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n)| ≤
          η * (CmaxSub + 1 + |leadCoeff|) *
            ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
        intro c _
        have hcM := hnEpsM c n ((Finset.le_sup (Finset.mem_univ c)).trans
          (le_trans (le_max_left _ _) (le_of_max_le_right hn)))
        have hcL := hnEpsL c n ((Finset.le_sup (Finset.mem_univ c)).trans
          (le_trans (le_max_right _ _) (le_of_max_le_right hn)))
        have hcS := hnSub c n ((Finset.le_sup (Finset.mem_univ c)).trans hn_Sub)
        dsimp only at hcM hcL hcS
        rw [abs_of_nonneg (pow_nonneg hn_pos.le (d - 3))] at hcM
        rw [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n)] at hcL
        have hcM1 : |epsM c n| ≤ 1 * (n : ℝ) ^ (d - 3) :=
          hcM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hn_pos.le _))
        have hcMη : |epsM c n| ≤ η * (n : ℝ) ^ (d - 3) :=
          hcM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hn_pos.le _))
        have hcSub_le : cSub c ≤ CmaxSub := Finset.le_sup' cSub (Finset.mem_univ c)
        have h1 : |(F.goodJSubBlock hj c n).det + epsM c n| ≤
            (CmaxSub + 1) * (n : ℝ) ^ (d - 3) := by
          have t := abs_add_le (F.goodJSubBlock hj c n).det (epsM c n)
          have hsub_le : cSub c * (n : ℝ) ^ (d - 3) ≤ CmaxSub * (n : ℝ) ^ (d - 3) :=
            mul_le_mul_of_nonneg_right hcSub_le (pow_nonneg hn_pos.le _)
          linarith
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
              leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n|
            ≤ |epsL c n| * |(F.goodJSubBlock hj c n).det + epsM c n| +
                |leadCoeff * (F.δLast / F.topRoot) ^ n| * |epsM c n| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (η * (|F.δLast| / F.topRoot) ^ n) * ((CmaxSub + 1) * (n : ℝ) ^ (d - 3)) +
                (|leadCoeff| * (|F.δLast| / F.topRoot) ^ n) * (η * (n : ℝ) ^ (d - 3)) := by
              rw [abs_mul leadCoeff ((F.δLast / F.topRoot) ^ n),
                abs_pow, abs_div F.δLast F.topRoot, abs_of_pos hγ_pos]
              gcongr
          _ = η * (CmaxSub + 1 + |leadCoeff|) *
                ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by ring
      calc |∑ c : Fin (d - 2),
              ((-1 : ℝ) ^ (rLast.1 + c.1) *
                (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
                  leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n))|
          ≤ ∑ c : Fin (d - 2),
              |(-1 : ℝ) ^ (rLast.1 + c.1) *
                (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
                  leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c : Fin (d - 2),
              η * (CmaxSub + 1 + |leadCoeff|) *
                ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := Finset.sum_le_sum hterm
        _ = ((d - 2 : ℕ) : ℝ) * (η * (CmaxSub + 1 + |leadCoeff|) *
              ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n)) := by simp
        _ = (|leadCoeff| * cLeadΩ / 2) *
              ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
            dsimp [η]
            have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hden : (2 * ((d - 2 : ℕ) : ℝ) * (CmaxSub + 1 + |leadCoeff|)) ≠ 0 := by positivity
            field_simp [hden]
    have hlead_abs : |-leadCoeff * (F.δLast / F.topRoot) ^ n * (F.goodJLeadMatrix hj n).det| =
        |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * |(F.goodJLeadMatrix hj n).det| := by
      rw [abs_mul (-leadCoeff * (F.δLast / F.topRoot) ^ n), abs_mul (-leadCoeff),
        abs_neg, abs_pow, abs_div F.δLast F.topRoot, abs_of_pos hγ_pos]
    rw [hU_split n]
    refine ⟨?_, ?_⟩
    · have htri := abs_sub_abs_le_abs_sub
        (-leadCoeff * (F.δLast / F.topRoot) ^ n * (F.goodJLeadMatrix hj n).det)
        (-(∑ c : Fin (d - 2),
          ((-1 : ℝ) ^ (rLast.1 + c.1) *
            (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
              leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n))))
      rw [sub_neg_eq_add, abs_neg, hlead_abs] at htri
      have hlow : |leadCoeff| * cLeadΩ * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) ≤
          |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * |(F.goodJLeadMatrix hj n).det| := by
        calc |leadCoeff| * cLeadΩ * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n)
            = |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * (cLeadΩ * (n : ℝ) ^ (d - 3)) := by ring
          _ ≤ |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * |(F.goodJLeadMatrix hj n).det| := by
              gcongr
      linarith
    · have htri := abs_add_le
        (-leadCoeff * (F.δLast / F.topRoot) ^ n * (F.goodJLeadMatrix hj n).det)
        (∑ c : Fin (d - 2),
          ((-1 : ℝ) ^ (rLast.1 + c.1) *
            (epsL c n * ((F.goodJSubBlock hj c n).det + epsM c n) +
              leadCoeff * (F.δLast / F.topRoot) ^ n * epsM c n)))
      rw [hlead_abs] at htri
      have hhigh : |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * |(F.goodJLeadMatrix hj n).det| ≤
          |leadCoeff| * cLeadO * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by
        calc |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * |(F.goodJLeadMatrix hj n).det|
            ≤ |leadCoeff| * (|F.δLast| / F.topRoot) ^ n * (cLeadO * (n : ℝ) ^ (d - 3)) := by
              gcongr
          _ = |leadCoeff| * cLeadO * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) := by ring
      linarith
  exact ⟨⟨|leadCoeff| * cLeadO + |leadCoeff| * cLeadΩ / 2, by positivity, Nall,
      fun n hn ↦ (hU_bounds n hn).2⟩,
    ⟨|leadCoeff| * cLeadΩ / 2, by positivity, Nall, fun n hn ↦ (hU_bounds n hn).1⟩⟩

/-- The regulator of the $\eta$-unit family equals $|\det B_{d-1}(n)|$. -/
theorem regOfFamily_etaUnit_eq_abs_det {n : ℕ} (hn_rt : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
    have hr : NumberField.Units.rank (F.FieldK n) = d - 1 := by
      have hfin := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
      have htot := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
      unfold NumberField.Units.rank
      rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
    NumberField.Units.regOfFamily
        (fun c : Fin (NumberField.Units.rank (F.FieldK n)) ↦
          F.etaUnit hn_rt ⟨c.1, by have := F.hd; omega⟩) =
      |(F.etaLogSubmatrix n (d - 1) (by have := F.hd; omega)).det| := by
  have hd := F.hd
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : NumberField.Units.rank (F.FieldK n) = d - 1 := by
    unfold NumberField.Units.rank
    rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (NumberField.Units.rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
    F.etaUnit hn_rt ⟨c.1, by omega⟩
  let wLast : NumberField.InfinitePlace (F.FieldK n) := F.equivPlaceK hn_rt ⟨d - 1, by omega⟩
  let eSub : {w : NumberField.InfinitePlace (F.FieldK n) // w ≠ wLast} ≃
      Fin (NumberField.Units.rank (F.FieldK n)) :=
    { toFun := fun w ↦ ⟨((F.equivPlaceK hn_rt).symm w.1).1, by
        have hne : (F.equivPlaceK hn_rt).symm w.1 ≠ ⟨d - 1, by omega⟩ := by
          intro h; apply w.2
          have := congrArg (F.equivPlaceK hn_rt) h
          simpa [wLast] using this
        have hlt := ((F.equivPlaceK hn_rt).symm w.1).2
        have hv : ((F.equivPlaceK hn_rt).symm w.1).1 ≠ d - 1 := Fin.val_ne_of_ne hne
        omega⟩
      invFun := fun i ↦ ⟨F.equivPlaceK hn_rt ⟨i.1, by omega⟩, by
        intro h
        have hinj := (F.equivPlaceK hn_rt).injective h
        have hv := congrArg Fin.val hinj
        dsimp at hv
        omega⟩
      left_inv := fun w ↦ by ext; simp
      right_inv := fun i ↦ by ext; simp }
  dsimp only
  change NumberField.Units.regOfFamily u =
    |(F.etaLogSubmatrix n (d - 1) (by omega)).det|
  classical
  rw [NumberField.Units.regOfFamily_eq_det u wLast eSub]
  rw [← Matrix.det_reindex_self (finCongr hr.symm) (F.etaLogSubmatrix n (d - 1) (by omega))]
  have hmat_det :
      (Matrix.of fun (i w : {w : NumberField.InfinitePlace (F.FieldK n) // w ≠ wLast}) ↦
        (w : NumberField.InfinitePlace (F.FieldK n)).mult *
          Real.log ((w : NumberField.InfinitePlace (F.FieldK n)) (u (eSub i) : F.FieldK n))).det =
      ((F.etaLogSubmatrix n (d - 1) (by omega)).reindex
        (finCongr hr.symm) (finCongr hr.symm)).det := by
    rw [← Matrix.det_reindex_self eSub, ← Matrix.det_transpose]
    congr 1
    ext w i
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Equiv.apply_symm_apply]
    change (F.equivPlaceK hn_rt ⟨w.1, by omega⟩).mult *
        Real.log ((F.equivPlaceK hn_rt ⟨w.1, by omega⟩)
          (F.etaUnit hn_rt ⟨i.1, by omega⟩ : F.FieldK n)) =
      F.etaLogSubmatrix n (d - 1) (by omega) ⟨w.1, by omega⟩ ⟨i.1, by omega⟩
    rw [F.equivPlaceK_apply_etaUnit]
    simp [etaLogSubmatrix_def, NumberField.IsTotallyReal.mult_eq]
  rw [hmat_det]

/-- **Equation (14)**: for any solution $(x, y)$ with $|y| \ge 2$ of type $j < d - 2$,
$\log|y| \ge C n^{-(d-4)} (\gamma / |\delta_{d-1}|)^n$. -/
theorem double_exp_lower_bound_good_j :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∀ {j : Fin d}, j.1 < d - 2 → F.IsSolutionType n x y j →
      C * (n : ℝ) ^ (-((d : ℤ) - 4)) * (F.topRoot / |F.δLast|) ^ n ≤
        Real.log |(y : ℝ)| := by
  have hd := F.hd
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  obtain ⟨Ccr, hCcr, nCr, hnCr⟩ := F.cramer_lincomb_bound
  obtain ⟨cR₁, _, cI, nReg, hcR₁, _, hcI, hnReg⟩ := F.lem_regNindex
  let hbt := fun j : {j : Fin d // j.1 < d - 2} ↦ F.cramerCoeffU_good_j_isBigTheta j.2
  choose cU_O hcU_O nU_O hnU_O using fun j ↦ (hbt j).1
  choose cU_Ω hcU_Ω nU_Ω hnU_Ω using fun j ↦ (hbt j).2
  have hne_sub : Nonempty {j : Fin d // j.1 < d - 2} := ⟨⟨⟨0, by omega⟩, by simp; omega⟩⟩
  let cUmin : ℝ := Finset.univ.inf' Finset.univ_nonempty cU_Ω
  have hcUmin_pos : 0 < cUmin := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hcU_Ω j
  let cUmax : ℝ := Finset.univ.sup' Finset.univ_nonempty cU_O
  have hcUmax_pos : 0 < cUmax := by
    obtain ⟨j0, hj0⟩ := Finset.univ_nonempty (α := {j : Fin d // j.1 < d - 2})
    exact lt_of_lt_of_le (hcU_O j0) (Finset.le_sup' cU_O hj0)
  let Nu : ℕ := max (Finset.univ.sup nU_O) (Finset.univ.sup nU_Ω)
  let rDecay : ℝ := F.topRoot / (F.topRoot ^ 2 * |F.δLast|)
  have hrDecay_pos : 0 < rDecay := by positivity
  have hrDecay_lt1 : rDecay < 1 := by
    dsimp [rDecay]
    rw [div_lt_one (by positivity)]
    have h1 : 1 < F.topRoot * |F.δLast| := F.one_lt_topRoot_mul_abs_δLast
    calc F.topRoot = F.topRoot * 1 := (mul_one _).symm
      _ < F.topRoot * (F.topRoot * |F.δLast|) := mul_lt_mul_of_pos_left h1 hγ_pos
      _ = F.topRoot ^ 2 * |F.δLast| := by ring
  obtain ⟨nExp, hnExp⟩ := exists_nat_mul_pow_lt_of_lt_one hrDecay_pos.le hrDecay_lt1
    (show (0 : ℝ) < (cUmin * Real.log 2) / (2 * Ccr) by positivity)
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
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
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
  let kLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  classical
  let e_last : Fin (d - 1) → ℤ := Pi.single kLast (1 : ℤ)
  have hcr := hnCr n hn_nCr hn_rt hsol hy2 hj_type b hb 0 e_last
  dsimp only at hcr
  have hsum_lam : ∑ i : Fin (d - 1), |(e_last i : ℝ)| = 1 := by
    rw [Finset.sum_eq_single kLast]
    · simp [e_last]
    · intro i _ hi; simp [e_last, hi]
    · intro h; exact absurd (Finset.mem_univ kLast) h
  have hb_eq : (0 : ℤ) * (idx : ℤ) + ∑ i : Fin (d - 1), e_last i * b i = b kLast := by
    rw [zero_mul, zero_add, Finset.sum_eq_single kLast]
    · simp [e_last]
    · intro i _ hi; simp [e_last, hi]
    · intro h; exact absurd (Finset.mem_univ kLast) h
  have hu_eq : ∑ i : Fin (d - 1), (e_last i : ℝ) * F.cramerCoeffU n j i =
      F.cramerCoeffU n j kLast := by
    rw [Finset.sum_eq_single kLast]
    · simp [e_last]
    · intro i _ hi; simp [e_last, hi]
    · intro h; exact absurd (Finset.mem_univ kLast) h
  have hv_eq : ((0 : ℤ) : ℝ) * (F.typeSubmatrix n j).det +
      ∑ i : Fin (d - 1), (e_last i : ℝ) * F.cramerCoeffV n j i = 0 := by
    rw [Int.cast_zero, zero_mul, zero_add, Finset.sum_eq_single kLast]
    · simp only [e_last, Pi.single_eq_same, Int.cast_one, one_mul]
      exact F.cramerCoeffV_good_j_eq_zero hj n
    · intro i _ hi; simp [e_last, hi]
    · intro h; exact absurd (Finset.mem_univ kLast) h
  rw [hsum_lam, hb_eq, hu_eq, hv_eq, add_zero, one_mul] at hcr
  have hdet_eq : |(F.typeSubmatrix n j).det| = regOfFamily u := by
    rw [F.abs_det_typeSubmatrix_eq hn_rt j, ← F.regOfFamily_etaUnit_eq_abs_det hn_rt]
  have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hlogy_ge : Real.log 2 ≤ Real.log |(y : ℝ)| := Real.log_le_log zero_lt_two hy_ge2
  have hlogy_pos : 0 < Real.log |(y : ℝ)| := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogy_ge
  let jSub : {j : Fin d // j.1 < d - 2} := ⟨j, hj⟩
  have hu_lo := hnU_Ω jSub n ((Finset.le_sup (Finset.mem_univ jSub)).trans
    (le_trans (le_max_right _ _) hn_Nu))
  have hu_hi := hnU_O jSub n ((Finset.le_sup (Finset.mem_univ jSub)).trans
    (le_trans (le_max_left _ _) hn_Nu))
  dsimp only at hu_lo hu_hi
  have hpow_nn : 0 ≤ (n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
      (pow_nonneg (div_nonneg (abs_nonneg _) hγ_pos.le) n)
  have hcUmin_le : cUmin ≤ cU_Ω jSub := Finset.inf'_le cU_Ω (Finset.mem_univ jSub)
  have hcUmax_ge : cU_O jSub ≤ cUmax := Finset.le_sup' cU_O (Finset.mem_univ jSub)
  have hu_ge : cUmin * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) ≤
      |F.cramerCoeffU n j kLast| :=
    (mul_le_mul_of_nonneg_right hcUmin_le hpow_nn).trans hu_lo
  have hu_le : |F.cramerCoeffU n j kLast| ≤
      cUmax * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) :=
    hu_hi.trans (mul_le_mul_of_nonneg_right hcUmax_ge hpow_nn)
  have hγe_ge : F.topRoot ^ 2 ≤ F.gammaEps j := F.topRoot_sq_le_gammaEps_of_lt hj
  have herr_half : Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n ≤
      (1 / 2) * (|F.cramerCoeffU n j kLast| * Real.log |(y : ℝ)|) := by
    have hnr_lt := hnExp n hn_nExp
    have hnpow_eq : (n : ℝ) ^ (d - 2) = (n : ℝ) ^ (d - 3) * (n : ℝ) := by
      rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
    calc Ccr * (n : ℝ) ^ (d - 2) / (F.gammaEps j) ^ n
        ≤ Ccr * (n : ℝ) ^ (d - 2) / (F.topRoot ^ 2) ^ n := by gcongr
      _ = Ccr * (n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n *
            ((n : ℝ) * rDecay ^ n) := by
          dsimp [rDecay]; rw [hnpow_eq, div_pow, div_pow, mul_pow]
          field_simp [(pow_pos hγ_pos n).ne', (pow_pos hδ_pos n).ne']
      _ ≤ Ccr * (n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n *
            ((cUmin * Real.log 2) / (2 * Ccr)) := by gcongr
      _ = (1 / 2) * (cUmin * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) *
            Real.log 2) := by
          field_simp [hCcr.ne']
      _ ≤ (1 / 2) * (|F.cramerCoeffU n j kLast| * Real.log |(y : ℝ)|) := by gcongr
  have htri_lo := abs_sub_abs_le_abs_sub
    (F.cramerCoeffU n j kLast * Real.log |(y : ℝ)|)
    ((F.typeSubmatrix n j).det * ((b kLast : ℝ) / (idx : ℝ)))
  rw [abs_sub_comm] at htri_lo
  rw [abs_mul, abs_of_nonneg hlogy_pos.le, abs_mul, abs_div,
    abs_of_pos hidx_real_pos, hdet_eq] at htri_lo
  have htri_hi := abs_sub_abs_le_abs_sub
    ((F.typeSubmatrix n j).det * ((b kLast : ℝ) / (idx : ℝ)))
    (F.cramerCoeffU n j kLast * Real.log |(y : ℝ)|)
  rw [abs_mul (F.cramerCoeffU n j kLast) (Real.log |(y : ℝ)|),
    abs_of_nonneg hlogy_pos.le, abs_mul, abs_div,
    abs_of_pos hidx_real_pos, hdet_eq] at htri_hi
  have hprod_ge : (1 / 2) * (|F.cramerCoeffU n j kLast| * Real.log |(y : ℝ)|) ≤
      regOfFamily u * (|(b kLast : ℝ)| / (idx : ℝ)) := by linarith
  have hprod_le : regOfFamily u * (|(b kLast : ℝ)| / (idx : ℝ)) ≤
      (3 / 2) * (|F.cramerCoeffU n j kLast| * Real.log |(y : ℝ)|) := by linarith
  have hb_ne_zero : b kLast ≠ 0 := by
    intro hb0; rw [hb0, Int.cast_zero, abs_zero, zero_div, mul_zero] at hprod_ge
    have hu_pos : 0 < |F.cramerCoeffU n j kLast| := lt_of_lt_of_le (by positivity) hu_ge
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos hu_pos hlogy_pos)]
  have hb_ge_one : (1 : ℝ) ≤ |(b kLast : ℝ)| := by exact_mod_cast Int.one_le_abs hb_ne_zero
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
      (3 / 2) * (cUmax * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) *
        Real.log |(y : ℝ)|) := by
    calc (cR₁ / cI) * (n : ℝ)
        ≤ regOfFamily u / (idx : ℝ) := hratio_ge
      _ ≤ regOfFamily u * (|(b kLast : ℝ)| / (idx : ℝ)) := by
          rw [← mul_div_assoc, ← div_mul_eq_mul_div]
          exact le_mul_of_one_le_right (div_nonneg hn_reg.le hidx_real_pos.le) hb_ge_one
      _ ≤ (3 / 2) * (|F.cramerCoeffU n j kLast| * Real.log |(y : ℝ)|) := hprod_le
      _ ≤ (3 / 2) * (cUmax * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) *
            Real.log |(y : ℝ)|) := by gcongr
  have hinv_pow : ((|F.δLast| / F.topRoot) ^ n)⁻¹ = (F.topRoot / |F.δLast|) ^ n := by
    rw [div_pow, div_pow, inv_div]
  have hzpow : (n : ℝ) ^ (-((d : ℤ) - 4)) = (n : ℝ) / (n : ℝ) ^ (d - 3) := by
    have hexp : -((d : ℤ) - 4) = 1 - ((d - 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_sub₀ hn_pos.ne', zpow_one, zpow_natCast]
  rw [hzpow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hn_pos (d - 3))]
  calc C * (n : ℝ) * (F.topRoot / |F.δLast|) ^ n
      = ((cR₁ / cI) * (n : ℝ)) / (2 * cUmax * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n)) *
          ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) * (F.topRoot / |F.δLast|) ^ n := by
        dsimp [C]; field_simp [hcUmax_pos.ne', hn_pos.ne', (pow_pos (div_pos hδ_pos hγ_pos) n).ne']
    _ ≤ ((3 / 2) * (cUmax * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) *
            Real.log |(y : ℝ)|)) / (2 * cUmax * ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n)) *
          ((n : ℝ) ^ (d - 3) * (|F.δLast| / F.topRoot) ^ n) * (F.topRoot / |F.δLast|) ^ n := by
        gcongr
    _ = (3 / 4) * Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 3) *
          (((|F.δLast| / F.topRoot) ^ n) * (F.topRoot / |F.δLast|) ^ n) := by
        field_simp [hcUmax_pos.ne', hn_pos.ne', (pow_pos (div_pos hδ_pos hγ_pos) n).ne']; ring
    _ = (3 / 4) * Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 3) := by
        rw [← hinv_pow, mul_inv_cancel₀ (pow_pos (div_pos hδ_pos hγ_pos) n).ne', mul_one]
    _ ≤ Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left hlogy_pos.le (by norm_num)) (by positivity)

end SplitRecurrenceFamily
end Papers.arxiv_2406_01111
