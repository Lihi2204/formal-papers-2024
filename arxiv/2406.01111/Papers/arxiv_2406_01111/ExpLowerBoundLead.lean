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

public import Papers.arxiv_2406_01111.MatrixHelpers

/-!
# Doubly-Exponential Lower Bounds for Solution Types $j < d - 2$ (Section 3.1, Eqs. 13–14)

This module proves the first half of the doubly-exponential lower bound in Section 3.1 of Tobias
Hilgart, *"On split families of Thue equations with linear recurrence sequences as factors"*
(`arXiv:2406.01111v1`): for non-trivial solutions $(x, y) \in \mathbb{Z}^2$ ($|y| \ge 2$) of type
$j < d - 2$,

1. `cramerCoeffV_good_j_eq_zero`: $v_{d-2}(n, j) = 0$;
2. `goodJLeadMatrix_det_isBigTheta`: leading minor asymptotic $\Theta(n^{d-3})$ used in
   `ExpLowerBound.lean` to derive Equations (13)–(15).
-/

@[expose] public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-! ### Auxiliary Asymptotic Bounds on Entries and Minors -/

/-- Row $i$ vs. row $0$ in the last column $d - 1$ for $c < d - 2$:
$|\log|\eta_c^{(d-1)}(n)| - \log|\eta_0^{(d-1)}(n)|| = O((\gamma_{d-3}/\gamma)^n)$. -/
theorem log_abs_eta_last_row_sub_zero_isBigO (c : Fin d) (hc : c.1 < d - 2) :
    IsBigOSeq
      (fun n ↦ Real.log |F.eta n ⟨d - 1, by have := F.hd; omega⟩ c| -
        Real.log |F.eta n ⟨d - 1, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|)
      (fun n ↦ (F.anteRoot / F.topRoot) ^ n) := by
  have hd := F.hd
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iZero : Fin d := ⟨0, by omega⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hδ_le_rBase : |F.δLast| / F.topRoot ≤ F.anteRoot / F.topRoot :=
    div_le_div_of_nonneg_right F.abs_δLast_lt_γAnte.le hγ_pos.le
  have hpow_le : ∀ n, (|F.δLast| / F.topRoot) ^ n ≤ (F.anteRoot / F.topRoot) ^ n := fun n ↦
    pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hγ_pos.le) hδ_le_rBase n
  obtain ⟨nc, hnc⟩ := (F.log_abs_eta_last_sub_penult_isLittleO c hc) 1 zero_lt_one
  obtain ⟨n0, hn0⟩ := (F.log_abs_eta_last_sub_penult_isLittleO iZero (by dsimp [iZero]; omega))
    1 zero_lt_one
  obtain ⟨cPen, hcPen, nPen, hnPen⟩ := F.log_abs_eta_penult_row_sub_zero_isBigO c hc
  refine ⟨2 + cPen, by positivity, max (max nc n0) nPen, fun n hn ↦ ?_⟩
  dsimp only
  have h1 := hnc n (le_trans (le_max_left _ _) (le_of_max_le_left hn)); dsimp only at h1
  have h2 := hn0 n (le_trans (le_max_right _ _) (le_of_max_le_left hn)); dsimp only at h2
  have h3 := hnPen n (le_of_max_le_right hn); dsimp only at h3
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  rw [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n), one_mul] at h1 h2
  have hδn := hpow_le n
  have heq : Real.log |F.eta n iLast c| - Real.log |F.eta n iLast iZero| =
      ((Real.log |F.eta n iLast c| - Real.log |F.eta n iPen c|) -
        (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n) -
      ((Real.log |F.eta n iLast iZero| - Real.log |F.eta n iPen iZero|) -
        (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n) +
      (Real.log |F.eta n iPen c| - Real.log |F.eta n iPen iZero|) := by ring
  rw [heq]
  have t1 := abs_add_le
    (((Real.log |F.eta n iLast c| - Real.log |F.eta n iPen c|) -
      (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n) -
     ((Real.log |F.eta n iLast iZero| - Real.log |F.eta n iPen iZero|) -
      (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n))
    (Real.log |F.eta n iPen c| - Real.log |F.eta n iPen iZero|)
  have t2 := abs_sub
    ((Real.log |F.eta n iLast c| - Real.log |F.eta n iPen c|) -
      (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n)
    ((Real.log |F.eta n iLast iZero| - Real.log |F.eta n iPen iZero|) -
      (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n)
  linarith

/-- For $j < d - 2$, the sum $\log|\eta_{d-2}^{(j)}(n)| + \log|\eta_{d-1}^{(j)}(n)|$
satisfies $c_1 n \le \log|\eta_{d-2}^{(j)}(n)| + \log|\eta_{d-1}^{(j)}(n)| \le c_2 n$ for large
$n$. -/
private theorem neg_sum_penult_last_row_isBigTheta {j : Fin d} (hj : j.1 < d - 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (n : ℝ) ≤
        Real.log |F.eta n j ⟨d - 2, by have := F.hd; omega⟩| +
          Real.log |F.eta n j ⟨d - 1, by have := F.hd; omega⟩| ∧
      Real.log |F.eta n j ⟨d - 2, by have := F.hd; omega⟩| +
          Real.log |F.eta n j ⟨d - 1, by have := F.hd; omega⟩| ≤
        c₂ * (n : ℝ) := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hne1 : j ≠ iPen := by intro h; have := congrArg Fin.val h; dsimp [iPen] at this; omega
  have hne2 : j ≠ iLast := by intro h; have := congrArg Fin.val h; dsimp [iLast] at this; omega
  obtain ⟨_, ⟨cΩ1, hcΩ1, nΩ1, hnΩ1⟩⟩ := F.eta_offDiag_isBigTheta hne1
  obtain ⟨_, ⟨cΩ2, hcΩ2, nΩ2, hnΩ2⟩⟩ := F.eta_offDiag_isBigTheta hne2
  obtain ⟨cL1, hcL1, nL1, hnL1⟩ := F.log_abs_eta_isBigO j iPen
  obtain ⟨cL2, hcL2, nL2, hnL2⟩ := F.log_abs_eta_isBigO j iLast
  have hset1 : ({j.1, iPen.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : j.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert j.1 _
    simp at hm; omega
  have hset2 : ({j.1, iLast.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : j.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert j.1 _
    simp at hm; omega
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  have hlogγ_pos : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
  obtain ⟨nB, hnB⟩ := exists_nat_gt (2 * (|Real.log cΩ1| + |Real.log cΩ2|) / Real.log F.topRoot + 1)
  refine ⟨Real.log F.topRoot / 2, cL1 + cL2, half_pos hlogγ_pos, by positivity,
    max (max (max nΩ1 nΩ2) (max nL1 nL2)) (max nB 1), fun n hn ↦ ?_⟩
  have hn_nΩ1 : nΩ1 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nΩ2 : nΩ2 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nL1 : nL1 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nL2 : nL2 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nB : nB ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hge1 := hnΩ1 n hn_nΩ1; dsimp only at hge1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset1] at hge1
  have hge2 := hnΩ2 n hn_nΩ2; dsimp only at hge2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset2] at hge2
  have hB1_ge : F.topRoot ≤ max (F.γ j) (F.γ iPen) :=
    le_max_of_le_right (le_of_eq F.γ_penult_eq_last.symm)
  have hB2_ge : F.topRoot ≤ max (F.γ j) (F.γ iLast) :=
    le_max_of_le_right le_rfl
  have hge1' : cΩ1 * F.topRoot ^ n ≤ |F.eta n j iPen| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hB1_ge n) hcΩ1.le).trans hge1
  have hge2' : cΩ2 * F.topRoot ^ n ≤ |F.eta n j iLast| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hB2_ge n) hcΩ2.le).trans hge2
  have hlog1 := Real.log_le_log (mul_pos hcΩ1 (pow_pos hγ_pos n)) hge1'
  have hlog2 := Real.log_le_log (mul_pos hcΩ2 (pow_pos hγ_pos n)) hge2'
  rw [Real.log_mul hcΩ1.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog1
  rw [Real.log_mul hcΩ2.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog2
  have h1 : 2 * (|Real.log cΩ1| + |Real.log cΩ2|) < (n : ℝ) * Real.log F.topRoot := by
    have hnB_real : (nB : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nB
    have hdiv : 2 * (|Real.log cΩ1| + |Real.log cΩ2|) / Real.log F.topRoot < (n : ℝ) := by linarith
    exact (div_lt_iff₀ hlogγ_pos).mp hdiv
  have hhalf : Real.log F.topRoot / 2 * (n : ℝ) = (1 / 2) * ((n : ℝ) * Real.log F.topRoot) := by
    ring
  have hl1 := hnL1 n hn_nL1; dsimp only at hl1
  have hl2 := hnL2 n hn_nL2; dsimp only at hl2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hprod_pos : 0 < (n : ℝ) * Real.log F.topRoot := mul_pos hn_pos hlogγ_pos
  dsimp only [iPen, iLast] at hlog1 hlog2 ⊢
  refine ⟨?_, ?_⟩
  · linarith only [hlog1, hlog2, h1, hhalf, hprod_pos,
      neg_abs_le (Real.log cΩ1), neg_abs_le (Real.log cΩ2)]
  · linarith only [hl1, hl2, le_abs_self (Real.log |F.eta n j ⟨d - 2, by omega⟩|),
      le_abs_self (Real.log |F.eta n j ⟨d - 1, by omega⟩|)]

/-! ### Case 1: Solution Types $j < d - 2$ (Equations (13)–(14)) -/

/-- For $j < d - 2$ and $k = d - 2$ (the last column of $M_j(n)$), the Cramer numerator
$v_{d-2}(n, j)$ vanishes identically because column $j$ already appears in $M_j(n)$. -/
theorem cramerCoeffV_good_j_eq_zero {j : Fin d} (hj : j.1 < d - 2) (n : ℕ) :
    F.cramerCoeffV n j ⟨d - 2, by have := F.hd; omega⟩ = 0 := by
  have hd := F.hd
  let kLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  let cJ : Fin (d - 1) := ⟨j.1, by omega⟩
  have hne : kLast ≠ cJ := by
    intro h; have := congrArg Fin.val h; dsimp [kLast, cJ] at this; omega
  refine Matrix.det_zero_of_column_eq hne fun r ↦ ?_
  simp only [Matrix.updateCol_apply, typeSubmatrix_def, Matrix.of_apply, kLast, cJ, hne.symm,
    ↓reduceIte]

/-- Auxiliary $(d - 2) \times (d - 2)$ matrix appearing in Case $j < d - 2$ (Equation (13)):
rows $0, \dots, d - 4$ are $\log|\eta_c^{(i)}(n)|$ for $i \in \{0, \dots, d - 3\} \setminus \{j\}$
and $c < d - 2$, and the last row is $(1, \dots, 1)$. -/
noncomputable def goodJLeadMatrix {j : Fin d} (hj : j.1 < d - 2) (n : ℕ) :
    Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
  Matrix.of fun r col ↦
    if hr : r.1 = d - 3 then 1
    else
      let r' : Fin (d - 3) := ⟨r.1, by have := r.2; omega⟩
      let iIdx : Fin ((d - 3) + 1) := (⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove r'
      Real.log |F.eta n ⟨iIdx.1, by have := iIdx.2; omega⟩ ⟨col.1, by have := F.hd; omega⟩|

/-- Auxiliary $(d - 3) \times (d - 3)$ shifted minor
$\det(\log|\eta_m^{(i)}(n)| - \log|\eta_0^{(d-2)}(n)|)$ for
$i \in \{0, \dots, d - 3\} \setminus \{j\}$ and $m \in \{0, \dots, d - 3\} \setminus \{c\}$. -/
noncomputable def goodJSubBlock {j : Fin d} (hj : j.1 < d - 2)
    (c : Fin (d - 2)) (n : ℕ) : Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ :=
  Matrix.of fun r m ↦
    let iIdx : Fin ((d - 3) + 1) := (⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove r
    let mIdx : Fin ((d - 3) + 1) := (⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m
    Real.log |F.eta n ⟨iIdx.1, by have := iIdx.2; omega⟩ ⟨mIdx.1, by have := mIdx.2; omega⟩| -
      Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|

theorem goodJSubBlock_def {j : Fin d} (hj : j.1 < d - 2)
    (c : Fin (d - 2)) (n : ℕ) :
    F.goodJSubBlock hj c n =
      Matrix.of fun r m ↦
        let iIdx : Fin ((d - 3) + 1) := (⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove r
        let mIdx : Fin ((d - 3) + 1) := (⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m
        Real.log |F.eta n ⟨iIdx.1, by have := iIdx.2; omega⟩ ⟨mIdx.1, by have := mIdx.2; omega⟩| -
          Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩| := rfl

/-- Expanding `goodJLeadMatrix hj n` along its last row `(1, ..., 1)` after subtracting
$\log|\eta_0^{(d-2)}(n)|$ times the last row from rows $0, \dots, d - 4$. -/
theorem goodJLeadMatrix_det_eq_sum_subBlock {j : Fin d} (hj : j.1 < d - 2) (n : ℕ) :
    (F.goodJLeadMatrix hj n).det =
      ∑ c : Fin (d - 2), (-1 : ℝ) ^ ((d - 3) + c.1) * (F.goodJSubBlock hj c n).det := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let αPen : ℝ := Real.log |F.eta n iPen ⟨0, by omega⟩|
  let rLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let Lshift : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    Matrix.of fun r col ↦
      if hr : r.1 = d - 3 then 1
      else F.goodJLeadMatrix hj n r col - αPen
  have hLshift_det : Lshift.det = (F.goodJLeadMatrix hj n).det := by
    let S : Finset (Fin (d - 2)) := Finset.univ.erase rLast2
    suffices h : ∀ T : Finset (Fin (d - 2)), T ⊆ S →
        (Matrix.of fun r col ↦
          if r ∈ T then F.goodJLeadMatrix hj n r col - αPen
          else F.goodJLeadMatrix hj n r col).det = (F.goodJLeadMatrix hj n).det by
      have heq : Lshift = Matrix.of fun r col ↦
          if r ∈ S then F.goodJLeadMatrix hj n r col - αPen
          else F.goodJLeadMatrix hj n r col := by
        ext r col
        simp only [Lshift, Matrix.of_apply, S, Finset.mem_erase, Finset.mem_univ, and_true,
          goodJLeadMatrix]
        by_cases hr : r = rLast2
        · subst hr; simp [rLast2]
        · have hr' : r.1 ≠ d - 3 := Fin.val_ne_of_ne hr
          simp [hr, hr']
      rw [heq]
      exact h S (Finset.Subset.refl _)
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have heq : (Matrix.of fun r col ↦
          if r ∈ (∅ : Finset (Fin (d - 2))) then F.goodJLeadMatrix hj n r col - αPen
          else F.goodJLeadMatrix hj n r col) = F.goodJLeadMatrix hj n := by
        ext r col; simp
      rw [heq]
    | @insert a T' ha ih =>
      intro hsub
      have ha_ne : a ≠ rLast2 := (Finset.mem_erase.mp (hsub (Finset.mem_insert_self a T'))).1
      let Lprev : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
        Matrix.of fun r col ↦
          if r ∈ T' then F.goodJLeadMatrix hj n r col - αPen
          else F.goodJLeadMatrix hj n r col
      have hstep := det_updateRow_add_smul Lprev ha_ne (-αPen)
      have hprev_rLast : ∀ col, Lprev rLast2 col = 1 := fun col ↦ by
        have hnot : rLast2 ∉ T' := fun hm ↦
          (Finset.notMem_erase rLast2 Finset.univ) (hsub (Finset.mem_insert_of_mem hm))
        dsimp only [Lprev, goodJLeadMatrix, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), dite_eq_left (by dsimp [rLast2])]
      have heq : Lprev.updateRow a (fun col ↦ Lprev a col + (-αPen) * Lprev rLast2 col) =
          Matrix.of fun r col ↦
            if r ∈ insert a T' then F.goodJLeadMatrix hj n r col - αPen
            else F.goodJLeadMatrix hj n r col := by
        ext r col
        by_cases hr : r = a
        · subst hr
          simp only [Matrix.updateRow_self, hprev_rLast, Lprev, Matrix.of_apply, ha, ↓reduceIte,
            Finset.mem_insert_self]
          ring
        · simp [Lprev, hr]
      rw [heq] at hstep
      exact hstep.trans (ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)))
  rw [← hLshift_det]
  let eIdx : Fin (d - 2) ≃ Fin ((d - 3) + 1) := finCongr (by omega)
  have heIdx_symm_val : ∀ x : Fin ((d - 3) + 1), (eIdx.symm x).1 = x.1 := fun _ ↦ rfl
  rw [← Matrix.det_reindex_self eIdx Lshift, Matrix.det_succ_row _ (Fin.last (d - 3))]
  refine Finset.sum_bij (fun c _ ↦ eIdx.symm c) (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ eIdx.symm.injective h)
    (fun c _ ↦ ⟨eIdx c, Finset.mem_univ _, eIdx.symm_apply_apply c⟩)
    (fun c _ ↦ ?_)
  have hr_eq : eIdx.symm (Fin.last (d - 3)) = rLast2 := Fin.ext (by simp [eIdx, rLast2])
  have hc_eq : (eIdx.symm c).1 = c.1 := by simp [eIdx]
  have hent : (Lshift.reindex eIdx eIdx) (Fin.last (d - 3)) c = 1 := by
    simp [Matrix.reindex_apply, hr_eq, Lshift, rLast2]
  rw [hent, mul_one, hc_eq]
  have hsub_eq :
      ((Lshift.reindex eIdx eIdx).submatrix
        (Fin.last (d - 3)).succAbove c.succAbove) =
      F.goodJSubBlock hj (eIdx.symm c) n := by
    ext r m
    have hr_sub : eIdx.symm ((Fin.last (d - 3)).succAbove r) = ⟨r.1, by omega⟩ := by
      ext
      rw [heIdx_symm_val, Fin.succAbove_last]
      rfl
    have hm_sub : eIdx.symm (c.succAbove m) =
        ⟨((⟨c.1, by have := c.2; omega⟩ : Fin ((d - 3) + 1)).succAbove m).1, by
          have := ((⟨c.1, by have := c.2; omega⟩ : Fin ((d - 3) + 1)).succAbove m).2; omega⟩ := by
      ext
      rfl
    have hr_ne : r.1 ≠ d - 3 := by have := r.2; omega
    have hc_fin : eIdx.symm c = ⟨c.1, by have := c.2; omega⟩ := Fin.ext rfl
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, hr_sub, hm_sub, hc_fin, Lshift,
      Matrix.of_apply, dite_eq_right hr_ne, goodJLeadMatrix, goodJSubBlock, αPen, iPen]
  rw [hsub_eq]
  rfl

/-- Helper for `goodJMinor_subBlock_asymp`: replacing row `d - 3` of the column-shifted
$(d - 2) \times (d - 2)$ minor with `(0, ..., 0, 1)` recovers `goodJSubBlock hj c n`. -/
private theorem goodJMinor_ideal_det_eq {j : Fin d} (hj : j.1 < d - 2)
    (c : Fin (d - 2)) (n : ℕ) (Mshift : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ)
    (hMshift_other : ∀ (r : Fin (d - 3)) (m : Fin (d - 3)),
      let iIdx : Fin ((d - 3) + 1) :=
        (⟨j.1, by have := F.hd; omega⟩ : Fin ((d - 3) + 1)).succAbove r
      let mIdx : Fin ((d - 3) + 1) :=
        (⟨c.1, by have := F.hd; omega⟩ : Fin ((d - 3) + 1)).succAbove m
      Mshift ⟨r.1, by have := r.2; omega⟩ ⟨m.1, by have := m.2; omega⟩ =
        Real.log |F.eta n ⟨iIdx.1, by have := iIdx.2; omega⟩ ⟨mIdx.1, by have := mIdx.2; omega⟩| -
          Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|) :
    (Mshift.updateRow ⟨d - 3, by have := F.hd; omega⟩
      (fun col : Fin (d - 2) ↦ if col.1 = d - 3 then 1 else 0)).det =
      (F.goodJSubBlock hj c n).det := by
  have hd := F.hd
  let cLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let rLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let vIdeal : Fin (d - 2) → ℝ := fun col ↦ if col.1 = d - 3 then 1 else 0
  let Mideal : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ := Mshift.updateRow rLast2 vIdeal
  let eIdx : Fin (d - 2) ≃ Fin ((d - 3) + 1) := finCongr (by omega)
  have heIdx_symm_val : ∀ x : Fin ((d - 3) + 1), (eIdx.symm x).1 = x.1 := fun _ ↦ rfl
  rw [← Matrix.det_reindex_self eIdx Mideal, Matrix.det_succ_row _ (Fin.last (d - 3)),
    Fin.sum_univ_castSucc]
  have hfront_zero : ∑ col : Fin (d - 3),
      (-1 : ℝ) ^ ((Fin.last (d - 3)).1 + (Fin.castSucc col).1) *
        (Mideal.reindex eIdx eIdx) (Fin.last (d - 3)) (Fin.castSucc col) *
        ((Mideal.reindex eIdx eIdx).submatrix
          (Fin.last (d - 3)).succAbove (Fin.castSucc col).succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have hr_eq : eIdx.symm (Fin.last (d - 3)) = rLast2 := Fin.ext (by simp [eIdx, rLast2])
    have hc_ne : (eIdx.symm (Fin.castSucc col)).1 ≠ d - 3 := by
      simp [eIdx]; have := col.2; omega
    simp [Matrix.reindex_apply, hr_eq, Mideal, Matrix.updateRow_self, vIdeal, hc_ne]
  rw [hfront_zero, zero_add]
  have hr_eq : eIdx.symm (Fin.last (d - 3)) = rLast2 := Fin.ext (by simp [eIdx, rLast2])
  have hent : (Mideal.reindex eIdx eIdx) (Fin.last (d - 3)) (Fin.last (d - 3)) = 1 := by
    simp [Matrix.reindex_apply, hr_eq, Mideal, Matrix.updateRow_self, vIdeal, rLast2]
  have hsign_even : (-1 : ℝ) ^ ((Fin.last (d - 3)).1 + (Fin.last (d - 3)).1) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hent, hsign_even, one_mul, one_mul]
  congr 1
  ext r m
  have hr_sub : eIdx.symm ((Fin.last (d - 3)).succAbove r) = ⟨r.1, by omega⟩ := by
    ext
    rw [heIdx_symm_val, Fin.succAbove_last]
    rfl
  have hm_sub : eIdx.symm ((Fin.last (d - 3)).succAbove m) = ⟨m.1, by omega⟩ := by
    ext
    rw [heIdx_symm_val, Fin.succAbove_last]
    rfl
  have hr_ne : (⟨r.1, by omega⟩ : Fin (d - 2)) ≠ rLast2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [rLast2] at hv; have := r.2; omega
  simp only [Matrix.submatrix_apply, Matrix.reindex_apply, hr_sub, hm_sub,
    Mideal, Matrix.updateRow_ne hr_ne]
  exact hMshift_other r m

/-- Each $(d - 2) \times (d - 2)$ minor in the row-$(d - 2)$ Laplace expansion of $u_{d-2}(n, j)$
equals $\det(\text{goodJSubBlock } c\ n) + o(n^{d-3})$. -/
theorem goodJMinor_subBlock_asymp {j : Fin d} (hj : j.1 < d - 2) (c : Fin (d - 2)) :
    let kLast : Fin (d - 1) := ⟨d - 2, by have := F.hd; omega⟩
    let rLast' : Fin ((d - 2) + 1) := ⟨d - 2, by have := F.hd; omega⟩
    let rowSuccAbove : Fin (d - 2) → Fin (d - 1) := fun r ↦
      Fin.cast (by have := F.hd; omega) (rLast'.succAbove r)
    let colSuccAbove : Fin (d - 2) → Fin (d - 1) := fun idx ↦
      Fin.cast (by have := F.hd; omega) ((Fin.castSucc (n := d - 2) c).succAbove idx)
    ∃ epsM : ℕ → ℝ,
      IsLittleOSeq epsM (fun n ↦ (n : ℝ) ^ (d - 3)) ∧
      ∀ n, (((F.typeSubmatrix n j).updateCol kLast (fun _ ↦ 1)).submatrix
          rowSuccAbove colSuccAbove).det =
        (F.goodJSubBlock hj c n).det + epsM n := by
  have hd := F.hd
  let kLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  let rLast' : Fin ((d - 2) + 1) := ⟨d - 2, by omega⟩
  let rowSuccAbove : Fin (d - 2) → Fin (d - 1) := fun r ↦ Fin.cast (by omega) (rLast'.succAbove r)
  let colSuccAbove : Fin (d - 2) → Fin (d - 1) := fun idx ↦
    Fin.cast (by omega) ((Fin.castSucc (n := d - 2) c).succAbove idx)
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let cLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let rLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let M0 (n : ℕ) : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    ((F.typeSubmatrix n j).updateCol kLast (fun _ ↦ 1)).submatrix rowSuccAbove colSuccAbove
  have hr_row : ∀ x : Fin (d - 2), rowSuccAbove x = ⟨x.1, by have := x.2; omega⟩ := fun x ↦ by
    ext
    have hrL : rLast' = Fin.last (d - 2) := rfl
    dsimp only [rowSuccAbove, Fin.val_cast]
    rw [hrL, Fin.succAbove_last]
    rfl
  have hcol_last : colSuccAbove cLast2 = kLast := by
    ext
    have hc2 := c.2
    dsimp only [colSuccAbove, cLast2, kLast, Fin.succAbove, Fin.lt_def,
      Fin.castSucc, Fin.castAdd, Fin.succ, Fin.addNat, Fin.castLE, Fin.cast]
    split_ifs <;> simp only [Fin.lt_def] at * <;> omega
  have hM0_lastCol : ∀ n (r : Fin (d - 2)), M0 n r cLast2 = 1 := fun n r ↦ by
    simp [M0, hcol_last, Matrix.updateCol_self]
  have hcol_other : ∀ (col : Fin (d - 2)) (hcol : col ≠ cLast2),
      (colSuccAbove col).1 =
        ((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove
          ⟨col.1, by
            have := col.2; have hne : col.1 ≠ d - 3 := Fin.val_ne_of_ne hcol; omega⟩).1 := by
    intro col hcol
    have hne : col.1 ≠ d - 3 := Fin.val_ne_of_ne hcol
    have hcol2 := col.2
    dsimp only [colSuccAbove, Fin.succAbove, Fin.lt_def,
      Fin.castSucc, Fin.castAdd, Fin.succ, Fin.addNat, Fin.castLE, Fin.cast]
    split_ifs <;> simp only [Fin.lt_def] at * <;> omega
  have hcol_other_ne : ∀ (col : Fin (d - 2)) (hcol : col ≠ cLast2), colSuccAbove col ≠ kLast := by
    intro col hcol h
    have hv := congrArg Fin.val h
    rw [hcol_other col hcol] at hv
    dsimp only [kLast, Fin.succAbove, Fin.lt_def,
      Fin.castSucc, Fin.castAdd, Fin.succ, Fin.addNat, Fin.castLE, Fin.cast] at hv
    have := col.2
    have hne : col.1 ≠ d - 3 := Fin.val_ne_of_ne hcol
    split_ifs at hv <;> simp only [Fin.lt_def] at * <;> omega
  let αPen : ℕ → ℝ := fun n ↦ Real.log |F.eta n iPen ⟨0, by omega⟩|
  let Mshift (n : ℕ) : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    Matrix.of fun r col ↦
      if col = cLast2 then M0 n r cLast2 else M0 n r col - αPen n
  have hMshift_det : ∀ n, (Mshift n).det = (M0 n).det := by
    intro n
    let S : Finset (Fin (d - 2)) := Finset.univ.erase cLast2
    suffices h : ∀ T : Finset (Fin (d - 2)), T ⊆ S →
        (Matrix.of fun r col ↦
          if col ∈ T then M0 n r col - αPen n else M0 n r col).det = (M0 n).det by
      have heq : Mshift n = Matrix.of fun r col ↦
          if col ∈ S then M0 n r col - αPen n else M0 n r col := by
        ext r col
        simp only [Mshift, Matrix.of_apply, S, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hc : col = cLast2 <;> simp [hc]
      rw [heq]
      exact h S (Finset.Subset.refl _)
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have heq : (Matrix.of fun r col ↦ if col ∈ (∅ : Finset (Fin (d - 2))) then
          M0 n r col - αPen n else M0 n r col) = M0 n := by
        ext r col; simp
      rw [heq]
    | @insert a T' ha ih =>
      intro hsub
      have ha_ne : a ≠ cLast2 := (Finset.mem_erase.mp (hsub (Finset.mem_insert_self a T'))).1
      let Mprev : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
        Matrix.of fun r col ↦ if col ∈ T' then M0 n r col - αPen n else M0 n r col
      have hstep := det_updateCol_add_smul Mprev ha_ne (-αPen n)
      have hprev_cLast : ∀ r, Mprev r cLast2 = 1 := fun r ↦ by
        have hnot : cLast2 ∉ T' := fun hm ↦
          (Finset.notMem_erase cLast2 Finset.univ) (hsub (Finset.mem_insert_of_mem hm))
        dsimp only [Mprev, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hM0_lastCol]
      have heq : Mprev.updateCol a (fun r ↦ Mprev r a + (-αPen n) * Mprev r cLast2) =
          Matrix.of fun r col ↦
            if col ∈ insert a T' then M0 n r col - αPen n else M0 n r col := by
        ext r col
        by_cases hc : col = a
        · subst hc
          simp only [Matrix.updateCol_self, hprev_cLast, Mprev, Matrix.of_apply, ha, ↓reduceIte,
            Finset.mem_insert_self]
          ring
        · simp [Mprev, hc]
      rw [heq] at hstep
      exact hstep.trans (ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)))
  let vIdeal : Fin (d - 2) → ℝ := fun col ↦ if col.1 = d - 3 then 1 else 0
  let Mideal (n : ℕ) : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    (Mshift n).updateRow rLast2 vIdeal
  have hMideal_det : ∀ n, (Mideal n).det = (F.goodJSubBlock hj c n).det := by
    intro n
    refine F.goodJMinor_ideal_det_eq hj c n (Mshift n) (fun r m ↦ ?_)
    have hm_ne : (⟨m.1, by omega⟩ : Fin (d - 2)) ≠ cLast2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [cLast2] at hv; have := m.2; omega
    simp only [Mshift, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne),
      M0, Matrix.submatrix_apply, Matrix.updateCol_ne (hcol_other_ne _ hm_ne), typeSubmatrix_def,
      αPen, iPen]
    have hidx1 : F.skipIdx j (rowSuccAbove ⟨r.1, by omega⟩) =
        ⟨((⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove r).1, by
          have := ((⟨j.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove r).2; omega⟩ := by
      ext
      rw [SplitRecurrenceFamily.skipIdx_def]
      dsimp only [Fin.succAbove, Fin.lt_def,
        Fin.castSucc, Fin.castAdd, Fin.succ, Fin.addNat, Fin.castLE, Fin.cast]
      rw [hr_row]
      dsimp only
      split_ifs <;> simp only [Fin.lt_def] at * <;> dsimp at * <;> omega
    have hidx2 : colSuccAbove ⟨m.1, by omega⟩ =
        ⟨((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m).1, by
          have := ((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m).2; omega⟩ := by
      ext
      rw [hcol_other _ hm_ne]
    rw [hidx1, hidx2]
  have hne_p : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  choose cE hcE nE hnE using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
  let CmaxE0 : ℝ := Finset.univ.sup' Finset.univ_nonempty cE
  let B0 : ℝ := 1 + CmaxE0
  have hB0_pos : 0 < B0 := by
    obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
    have := hcE p; have := Finset.le_sup' cE hp; dsimp [B0, CmaxE0]; linarith
  choose cRowPen hcRowPen nRowPen hnRowPen using fun col : Fin (d - 3) ↦
    F.log_abs_eta_penult_row_sub_zero_isBigO
      ⟨((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove col).1,
        by have := ((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove col).2; omega⟩
      (by
        dsimp only [Fin.succAbove, Fin.lt_def]
        have := col.2
        split_ifs <;> simp <;> omega)
  have hne_d3 : Nonempty (Fin (d - 3)) := ⟨⟨0, by omega⟩⟩
  let Cpen : ℝ := Finset.univ.sup' Finset.univ_nonempty cRowPen
  have hCpen_pos : 0 < Cpen := by
    obtain ⟨m0, hm0⟩ := Finset.univ_nonempty (α := Fin (d - 3))
    exact lt_of_lt_of_le (hcRowPen m0) (Finset.le_sup' cRowPen hm0)
  let Nall : ℕ := max (max F.rootThreshold 1) (max (Finset.univ.sup nE) (Finset.univ.sup nRowPen))
  let Cpert : ℝ := ((d - 2).factorial : ℝ) * (2 * B0) ^ (d - 4) * Cpen
  have hCpert_pos : 0 < Cpert := by positivity
  refine ⟨fun n ↦ (M0 n).det - (F.goodJSubBlock hj c n).det, ?_, fun n ↦ by ring⟩
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hrB_nn : 0 ≤ F.anteRoot / F.topRoot :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  have hante_lt_top : F.anteRoot < F.topRoot := by
    change F.γ ⟨d - 3, by omega⟩ < F.γ ⟨d - 1, by omega⟩
    rw [← F.γ_penult_eq_last]
    exact F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
  have hrB_lt1 : F.anteRoot / F.topRoot < 1 := (div_lt_one hγ_pos).mpr hante_lt_top
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / Cpert by positivity) hrB_lt1
  refine ⟨max Nall n₁, fun n hn ↦ ?_⟩
  have hn_N : Nall ≤ n := le_of_max_le_left hn
  have hn_n1 : n₁ ≤ n := le_of_max_le_right hn
  have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
  have hn_E : Finset.univ.sup nE ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_N)
  have hn_P : Finset.univ.sup nRowPen ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_N)
  have hα_le : |αPen n| ≤ B0 * (n : ℝ) := by
    let p0 : Fin d × Fin d := (iPen, ⟨0, by omega⟩)
    have h1 := hnE p0 n ((Finset.le_sup (Finset.mem_univ p0)).trans hn_E)
    dsimp only at h1
    have hc_le : cE p0 ≤ B0 :=
      (Finset.le_sup' cE (Finset.mem_univ p0)).trans (le_add_of_nonneg_left zero_le_one)
    change |Real.log (|F.eta n p0.1 p0.2|)| ≤ B0 * (n : ℝ)
    exact h1.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le)
  have hdiff_mat : (Mshift n).det - (Mideal n).det =
      ((Mshift n).updateRow rLast2 (fun col ↦ Mshift n rLast2 col - vIdeal col)).det := by
    have hv : Mshift n rLast2 = vIdeal + (fun col ↦ Mshift n rLast2 col - vIdeal col) := by
      ext col; simp
    conv_lhs => rw [← Matrix.updateRow_eq_self (Mshift n) rLast2, hv, Matrix.det_updateRow_add]
    ring
  have hbound := abs_det_updateRow_zeroCol_bound (by omega : 2 ≤ d - 2) (Mshift n)
    rLast2 cLast2 (fun col ↦ Mshift n rLast2 col - vIdeal col)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B0) hn_pos.le)
    (mul_nonneg hCpen_pos.le (pow_nonneg hrB_nn n))
    (by simp [Mshift, vIdeal, cLast2, hM0_lastCol])
    (fun r _ ↦ by simp [Mshift, hM0_lastCol])
    (fun r col _ hcol ↦ by
      simp only [Mshift, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcol),
        M0, Matrix.submatrix_apply, Matrix.updateCol_ne (hcol_other_ne col hcol), typeSubmatrix_def]
      let p : Fin d × Fin d :=
        (F.skipIdx j (rowSuccAbove r), ⟨(colSuccAbove col).1, by omega⟩)
      have h1 := hnE p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_E)
      dsimp only at h1
      have hc_le : cE p ≤ B0 :=
        (Finset.le_sup' cE (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
      have hp_le : |Real.log (|F.eta n p.1 p.2|)| ≤ B0 * (n : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le)
      dsimp only [p] at hp_le
      have t := abs_sub (Real.log |F.eta n p.1 p.2|) (αPen n)
      linarith only [t, hp_le, hα_le])
    (fun col ↦ by
      by_cases hcol : col = cLast2
      · subst hcol
        simp only [Mshift, Matrix.of_apply, ↓reduceIte, hM0_lastCol, vIdeal, cLast2, sub_self,
          abs_zero]
        positivity
      · have hcol_lt : col.1 < d - 3 := by
          have := col.2; have hne : col.1 ≠ d - 3 := Fin.val_ne_of_ne hcol; omega
        let m : Fin (d - 3) := ⟨col.1, hcol_lt⟩
        have h1 := hnRowPen m n ((Finset.le_sup (Finset.mem_univ m)).trans hn_P)
        dsimp only at h1
        have hc_le : cRowPen m ≤ Cpen := Finset.le_sup' cRowPen (Finset.mem_univ m)
        have hrow_pen : F.skipIdx j (rowSuccAbove rLast2) = iPen := by
          have hd4 : 4 ≤ d := F.hd
          have hj2 : j.1 < d - 2 := hj
          ext
          rw [SplitRecurrenceFamily.skipIdx_def]
          dsimp only [iPen, Fin.succAbove, Fin.lt_def,
            Fin.castSucc, Fin.castAdd, Fin.succ, Fin.addNat, Fin.castLE, Fin.cast]
          rw [hr_row]
          dsimp only [rLast2]
          split_ifs <;> simp only [Fin.lt_def] at * <;> dsimp at * <;> omega
        simp only [Mshift, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcol),
          vIdeal, hcol_lt.ne, ↓reduceIte, sub_zero, M0, Matrix.submatrix_apply,
          Matrix.updateCol_ne (hcol_other_ne col hcol), typeSubmatrix_def, hrow_pen]
        have hcol_eq : (⟨(colSuccAbove col).1, by omega⟩ : Fin d) =
            ⟨((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m).1,
              by have := ((⟨c.1, by omega⟩ : Fin ((d - 3) + 1)).succAbove m).2; omega⟩ := by
          ext; rw [hcol_other col hcol]
        rw [hcol_eq]
        exact h1.trans (mul_le_mul_of_nonneg_right hc_le (pow_nonneg hrB_nn n)))
  have hd_sub : d - 2 - 2 = d - 4 := by omega
  rw [hd_sub, mul_pow] at hbound
  dsimp only
  rw [← hMshift_det n, ← hMideal_det n, hdiff_mat,
    abs_of_nonneg (pow_nonneg hn_pos.le (d - 3))]
  have hpow_le : (F.anteRoot / F.topRoot) ^ n ≤ ε / Cpert :=
    (pow_le_pow_of_le_one hrB_nn hrB_lt1.le hn_n1).trans hn₁.le
  have hnpow_le : (n : ℝ) ^ (d - 4) ≤ (n : ℝ) ^ (d - 3) :=
    pow_le_pow_right₀ hn_ge1 (by omega)
  calc |((Mshift n).updateRow rLast2 (fun col ↦ Mshift n rLast2 col - vIdeal col)).det|
      ≤ ((d - 2).factorial : ℝ) * ((2 * B0) ^ (d - 4) * (n : ℝ) ^ (d - 4)) *
          (Cpen * (F.anteRoot / F.topRoot) ^ n) := hbound
    _ = Cpert * (F.anteRoot / F.topRoot) ^ n * (n : ℝ) ^ (d - 4) := by dsimp [Cpert]; ring
    _ ≤ Cpert * (ε / Cpert) * (n : ℝ) ^ (d - 3) := by gcongr
    _ = ε * (n : ℝ) ^ (d - 3) := by field_simp [hCpert_pos.ne']

/-- Perturbing row $d - 3$ of `goodJLeadMatrix hj n` to
$\log|\eta_{d-2}^{(c)}(n)| + \log|\eta_{d-1}^{(c)}(n)|$ yields a matrix whose determinant
has absolute value $|\det B_{d-2}(n)|$ (via $\sum_{i=0}^{d-1} \log|\eta_c^{(i)}(n)| = 0$). -/
private theorem goodJLeadMatrix_vSum_det_abs_eq {j : Fin d} (hj : j.1 < d - 2)
    {n : ℕ} (hn_rt : F.rootThreshold ≤ n) :
    let rLast2 : Fin (d - 2) := ⟨d - 3, by have := F.hd; omega⟩
    let iPen : Fin d := ⟨d - 2, by have := F.hd; omega⟩
    let iLast : Fin d := ⟨d - 1, by have := F.hd; omega⟩
    let vSum : Fin (d - 2) → ℝ := fun col ↦
      Real.log |F.eta n iPen ⟨col.1, by have := F.hd; omega⟩| +
        Real.log |F.eta n iLast ⟨col.1, by have := F.hd; omega⟩|
    |((F.goodJLeadMatrix hj n).updateRow rLast2 vSum).det| =
      |(F.etaLogSubmatrix n (d - 2) (by have := F.hd; omega)).det| := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let rLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let jMid : Fin (d - 2) := ⟨j.1, hj⟩
  let Mbase : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ := F.etaLogSubmatrix n (d - 2) (by omega)
  let vSum : Fin (d - 2) → ℝ := fun c' ↦
    Real.log |F.eta n iPen ⟨c'.1, by omega⟩| + Real.log |F.eta n iLast ⟨c'.1, by omega⟩|
  let M2 : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    (F.goodJLeadMatrix hj n).updateRow rLast2 vSum
  let S : Finset (Fin (d - 2)) := Finset.univ.erase rLast2
  let M3 : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    M2.updateRow rLast2 (fun col ↦ M2 rLast2 col + ∑ r ∈ S, M2 r col)
  have hdet3 : M3.det = M2.det :=
    det_updateRow_add_sum M2 rLast2 S (Finset.notMem_erase rLast2 Finset.univ)
  have hlead_apply : ∀ (r col : Fin (d - 2)) (hr : r.1 ≠ d - 3),
      F.goodJLeadMatrix hj n r col =
        Real.log |F.eta n ⟨if r.1 < j.1 then r.1 else r.1 + 1,
            by have := F.hd; have := r.2; split_ifs <;> omega⟩
          ⟨col.1, by have := F.hd; omega⟩| := by
    intro r col hr
    simp only [goodJLeadMatrix, Matrix.of_apply, dite_eq_right hr]
    refine congrArg (fun a : Fin d ↦ Real.log |F.eta n a ⟨col.1, by omega⟩|) (Fin.ext ?_)
    have hr2 : r.1 < d - 2 := r.2
    have hj2 : j.1 < d - 2 := hj
    dsimp only [Fin.succAbove, Fin.lt_def, Fin.castSucc, Fin.castAdd, Fin.succ, Fin.addNat,
      Fin.castLE, Fin.cast]
    split_ifs <;> simp only [Fin.lt_def] at * <;> omega
  have hrow3 : M3 rLast2 = fun col ↦ -Real.log |F.eta n j ⟨col.1, by omega⟩| := by
    ext col
    simp only [M3, Matrix.updateRow_self, M2, vSum]
    have hsum_all := F.sum_log_abs_eta_col_eq_zero hn_rt ⟨col.1, by omega⟩
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun i : Fin d ↦ Real.log |F.eta n i ⟨col.1, by omega⟩|) (Finset.mem_univ iLast)
    have hpen_mem : iPen ∈ Finset.univ.erase iLast := by
      rw [Finset.mem_erase]
      exact ⟨Fin.ne_of_val_ne (by dsimp [iPen, iLast]; omega), Finset.mem_univ _⟩
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase iLast)
      (fun i : Fin d ↦ Real.log |F.eta n i ⟨col.1, by omega⟩|) hpen_mem
    have hj_mem : j ∈ (Finset.univ.erase iLast).erase iPen := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨Fin.ne_of_val_ne (by dsimp [iPen]; omega), Fin.ne_of_val_ne (by dsimp [iLast]; omega)⟩
    have hsplit3 := Finset.add_sum_erase ((Finset.univ.erase iLast).erase iPen)
      (fun i : Fin d ↦ Real.log |F.eta n i ⟨col.1, by omega⟩|) hj_mem
    have hsum_eq : ∑ r ∈ S, M2 r col =
        ∑ x ∈ ((Finset.univ.erase iLast).erase iPen).erase j,
          Real.log |F.eta n x ⟨col.1, by omega⟩| := by
      refine Finset.sum_bij
        (fun (r : Fin (d - 2)) (hr : r ∈ S) ↦
          (⟨if r.1 < j.1 then r.1 else r.1 + 1,
            by have := F.hd; have := r.2; split_ifs <;> omega⟩ : Fin d))
        ?_ ?_ ?_ ?_
      · intro r hr
        have hr_ne : r.1 ≠ d - 3 := Fin.val_ne_of_ne (Finset.mem_erase.mp hr).1
        have hr_lt : r.1 < d - 3 := by have := r.2; omega
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨?_, ?_, ?_⟩
        · intro h1; have hv := congrArg Fin.val h1; dsimp only at hv
          split_ifs at hv <;> omega
        · intro h1; have hv := congrArg Fin.val h1; dsimp only [iPen] at hv
          split_ifs at hv <;> omega
        · intro h1; have hv := congrArg Fin.val h1; dsimp only [iLast] at hv
          split_ifs at hv <;> omega
      · intro a ha b hb h
        have ha_ne : a.1 ≠ d - 3 := Fin.val_ne_of_ne (Finset.mem_erase.mp ha).1
        have hb_ne : b.1 ≠ d - 3 := Fin.val_ne_of_ne (Finset.mem_erase.mp hb).1
        have hv := congrArg Fin.val h; dsimp only at hv
        split_ifs at hv <;> ext <;> omega
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have hnej : i.1 ≠ j.1 := Fin.val_ne_of_ne hi.1
        have hnepen : i.1 ≠ d - 2 := Fin.val_ne_of_ne hi.2.1
        have hnelast : i.1 ≠ d - 1 := Fin.val_ne_of_ne hi.2.2
        have hi_lt : i.1 < d - 2 := by have := i.2; omega
        let r0 : Fin (d - 2) :=
          if h : i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
        have hr0_mem : r0 ∈ S := by
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have hv := congrArg Fin.val h
          dsimp only [r0, rLast2] at hv
          split_ifs at hv <;> dsimp only at hv <;> omega
        refine ⟨r0, hr0_mem, ?_⟩
        ext; dsimp only [r0]
        split_ifs <;> dsimp only at * <;> omega
      · intro r hr
        have hr_ne : r.1 ≠ d - 3 := Fin.val_ne_of_ne (Finset.mem_erase.mp hr).1
        dsimp only [M2]
        rw [Matrix.updateRow_ne (Finset.mem_erase.mp hr).1]
        exact hlead_apply r col hr_ne
    have hsum_all' : ∑ x : Fin d, Real.log |F.eta n x ⟨col.1, by omega⟩| = 0 := hsum_all
    have h123 : Real.log |F.eta n iLast ⟨col.1, by omega⟩| +
        Real.log |F.eta n iPen ⟨col.1, by omega⟩| +
        Real.log |F.eta n j ⟨col.1, by omega⟩| +
        ∑ x ∈ ((Finset.univ.erase iLast).erase iPen).erase j,
          Real.log |F.eta n x ⟨col.1, by omega⟩| = 0 := by
      rw [← hsum_all', ← hsplit1, ← hsplit2, ← hsplit3]
      ring
    rw [hsum_eq]
    exact eq_neg_of_add_eq_zero_left (by linear_combination h123)
  let τ : Equiv.Perm (Fin (d - 2)) :=
    { toFun := fun r ↦ if r.1 = j.1 then rLast2
        else if r.1 < j.1 then ⟨r.1, r.2⟩
        else ⟨r.1 - 1, by omega⟩
      invFun := fun r ↦ if h : r = rLast2 then jMid
        else if r.1 < j.1 then ⟨r.1, r.2⟩
        else ⟨r.1 + 1, by have := r.2; have hne : r.1 ≠ d - 3 := Fin.val_ne_of_ne h; omega⟩
      left_inv := fun r ↦ by
        have hr2 := r.2; have hj2 := j.2; dsimp only [rLast2, jMid]
        split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
      right_inv := fun r ↦ by
        have hr2 := r.2; have hj2 := j.2; dsimp only [rLast2, jMid]
        by_cases hr_eq : r.1 = d - 3
        · have hr_fin : r = ⟨d - 3, by omega⟩ := Fin.ext hr_eq
          rw [hr_fin]; simp
        · have hr_ne : r ≠ ⟨d - 3, by omega⟩ := fun h1 ↦ hr_eq (congrArg Fin.val h1)
          rw [dite_eq_right hr_ne]
          split_ifs <;> simp only [Fin.ext_iff] at * <;> omega }
  have hM3_perm : M3.submatrix τ id = Mbase.updateRow jMid (-Mbase jMid) := by
    ext r col
    by_cases hrj : r = jMid
    · subst hrj
      have hτ : τ jMid = rLast2 := by simp [τ, jMid]
      simp [Matrix.submatrix_apply, Matrix.updateRow_apply, hτ, hrow3, Mbase,
        etaLogSubmatrix_def, Matrix.of_apply, jMid]
    · have hr_ne : r.1 ≠ j.1 := Fin.val_ne_of_ne hrj
      have hτ_ne : τ r ≠ rLast2 := by
        intro h; apply hrj; ext
        have hj2 : j.1 < d := j.2
        have hr2 : r.1 < d - 2 := r.2
        have hv := congrArg Fin.val h
        dsimp only [τ, Equiv.coe_fn_mk, rLast2, jMid] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega
      have hτ_ne_val : (τ r).1 ≠ d - 3 := Fin.val_ne_of_ne hτ_ne
      simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_apply, hrj, ↓reduceIte,
        M3, M2, Mbase, etaLogSubmatrix_def, Matrix.of_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hτ_ne)]
      rw [hlead_apply (τ r) col hτ_ne_val]
      refine congrArg (fun a : Fin d ↦ Real.log |F.eta n a ⟨col.1, by omega⟩|) ?_
      ext
      have hr2 : r.1 < d - 2 := r.2
      have hj2 : j.1 < d := j.2
      have hτ_val : (τ r).1 = if r.1 < j.1 then r.1 else r.1 - 1 := by
        dsimp only [τ, Equiv.coe_fn_mk]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne)]
        split_ifs <;> rfl
      dsimp only
      rw [hτ_val]
      split_ifs <;> omega
  have hdet_perm : (M3.submatrix τ id).det = (Equiv.Perm.sign τ : ℝ) * M3.det :=
    Matrix.det_permute τ M3
  have hdet_neg : (Mbase.updateRow jMid (-Mbase jMid)).det = -Mbase.det := by
    have hneg_row : -Mbase jMid = (-1 : ℝ) • Mbase jMid := by ext col; simp
    rw [hneg_row, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    ring
  rw [hM3_perm, hdet_neg] at hdet_perm
  have habs := congrArg abs hdet_perm
  rw [abs_neg, abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul,
    hdet3] at habs
  exact habs.symm

/-- Uniform linear upper bound $B_0 \cdot n$ on $|\log|\eta_k^{(i)}(n)||$ across all $i, k < d$. -/
private theorem exists_uniform_eta_log_bound :
    ∃ B0 > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (i k : Fin d),
      |Real.log (|F.eta n i k|)| ≤ B0 * (n : ℝ) := by
  have hd := F.hd
  have hne_p : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  choose cE hcE nE hnE using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
  let B0 : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cE
  have hB0_pos : 0 < B0 := by
    obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
    have := hcE p; have := Finset.le_sup' cE hp; dsimp [B0]; linarith
  refine ⟨B0, hB0_pos, max (Finset.univ.sup nE) 1, fun n hn i k ↦ ?_⟩
  have hn_E : Finset.univ.sup nE ≤ n := le_of_max_le_left hn
  have hn_1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  let p : Fin d × Fin d := (i, k)
  have h1 := hnE p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_E)
  dsimp only [p] at h1
  have hc_le : cE p ≤ B0 :=
    (Finset.le_sup' cE (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
  exact h1.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le)

/-- The corner sum $s_0(n) = \log|\eta_0^{(d-2)}(n)| + \log|\eta_0^{(d-1)}(n)|$ satisfies
$c_1 n \le |s_0(n)| \le c_2 n$ for large $n$. -/
private theorem s0_abs_isBigTheta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (n : ℝ) ≤
        |Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩| +
         Real.log (|F.eta n ⟨d - 1, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|)| ∧
      |Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩| +
       Real.log (|F.eta n ⟨d - 1, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|)| ≤
        c₂ * (n : ℝ) := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let iZero : Fin d := ⟨0, by omega⟩
  have hne1 : iPen ≠ iZero := by
    intro h; have := congrArg Fin.val h; dsimp [iPen, iZero] at this; omega
  have hne2 : iLast ≠ iZero := by
    intro h; have := congrArg Fin.val h; dsimp [iLast, iZero] at this; omega
  obtain ⟨_, ⟨cΩ1, hcΩ1, nΩ1, hnΩ1⟩⟩ := F.eta_offDiag_isBigTheta hne1
  obtain ⟨_, ⟨cΩ2, hcΩ2, nΩ2, hnΩ2⟩⟩ := F.eta_offDiag_isBigTheta hne2
  obtain ⟨cL1, hcL1, nL1, hnL1⟩ := F.log_abs_eta_isBigO iPen iZero
  obtain ⟨cL2, hcL2, nL2, hnL2⟩ := F.log_abs_eta_isBigO iLast iZero
  have hset1 : ({iPen.1, iZero.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : iZero.1 ∈ ({d - 2, d - 1} : Set ℕ) :=
      h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp [iZero] at hm; omega
  have hset2 : ({iLast.1, iZero.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : iZero.1 ∈ ({d - 2, d - 1} : Set ℕ) :=
      h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp [iZero] at hm; omega
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  have hlogγ_pos : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
  obtain ⟨nB, hnB⟩ := exists_nat_gt (2 * (|Real.log cΩ1| + |Real.log cΩ2|) / Real.log F.topRoot + 1)
  refine ⟨Real.log F.topRoot / 2, cL1 + cL2, half_pos hlogγ_pos, by positivity,
    max (max (max nΩ1 nΩ2) (max nL1 nL2)) (max nB 1), fun n hn ↦ ?_⟩
  have hn_nΩ1 : nΩ1 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nΩ2 : nΩ2 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have hn_nL1 : nL1 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nL2 : nL2 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nB : nB ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hge1 := hnΩ1 n hn_nΩ1; dsimp only at hge1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset1] at hge1
  have hge2 := hnΩ2 n hn_nΩ2; dsimp only at hge2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset2] at hge2
  have hB1_ge : F.topRoot ≤ max (F.γ iPen) (F.γ iZero) :=
    le_max_of_le_left (le_of_eq F.γ_penult_eq_last.symm)
  have hB2_ge : F.topRoot ≤ max (F.γ iLast) (F.γ iZero) :=
    le_max_of_le_left le_rfl
  have hge1' : cΩ1 * F.topRoot ^ n ≤ |F.eta n iPen iZero| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hB1_ge n) hcΩ1.le).trans hge1
  have hge2' : cΩ2 * F.topRoot ^ n ≤ |F.eta n iLast iZero| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hB2_ge n) hcΩ2.le).trans hge2
  have hlog1 := Real.log_le_log (mul_pos hcΩ1 (pow_pos hγ_pos n)) hge1'
  have hlog2 := Real.log_le_log (mul_pos hcΩ2 (pow_pos hγ_pos n)) hge2'
  rw [Real.log_mul hcΩ1.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog1
  rw [Real.log_mul hcΩ2.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog2
  have h1 : 2 * (|Real.log cΩ1| + |Real.log cΩ2|) < (n : ℝ) * Real.log F.topRoot := by
    have hnB_real : (nB : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nB
    have hdiv : 2 * (|Real.log cΩ1| + |Real.log cΩ2|) / Real.log F.topRoot < (n : ℝ) := by linarith
    exact (div_lt_iff₀ hlogγ_pos).mp hdiv
  have hhalf : Real.log F.topRoot / 2 * (n : ℝ) = (1 / 2) * ((n : ℝ) * Real.log F.topRoot) := by
    ring
  have hl1 := hnL1 n hn_nL1; dsimp only at hl1
  have hl2 := hnL2 n hn_nL2; dsimp only at hl2
  dsimp only [iPen, iLast, iZero] at hlog1 hlog2 hl1 hl2
  have hpos_sum : 0 ≤ Real.log |F.eta n ⟨d - 2, by omega⟩ ⟨0, by omega⟩| +
      Real.log |F.eta n ⟨d - 1, by omega⟩ ⟨0, by omega⟩| := by
    have : 0 < Real.log F.topRoot / 2 * (n : ℝ) := mul_pos (half_pos hlogγ_pos)
      (by exact_mod_cast (le_trans (le_max_right _ _) (le_of_max_le_right hn)))
    linarith [neg_abs_le (Real.log cΩ1), neg_abs_le (Real.log cΩ2)]
  rw [abs_of_nonneg hpos_sum]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log cΩ1), neg_abs_le (Real.log cΩ2)]
  · linarith [le_abs_self (Real.log |F.eta n ⟨d - 2, by omega⟩ ⟨0, by omega⟩|),
      le_abs_self (Real.log |F.eta n ⟨d - 1, by omega⟩ ⟨0, by omega⟩|)]

/-- The scaled determinant $|s_0(n) \det(\text{goodJLeadMatrix } h_j\ n)|$ has order
$\Theta(n^{d-2})$ (`main.tex` line 534). -/
private theorem goodJLeadMatrix_M1_det_isBigTheta {j : Fin d} (hj : j.1 < d - 2) :
    IsBigThetaSeq
      (fun n ↦
        (Real.log |F.eta n ⟨d - 2, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩| +
         Real.log |F.eta n ⟨d - 1, by have := F.hd; omega⟩ ⟨0, by have := F.hd; omega⟩|) *
        (F.goodJLeadMatrix hj n).det)
      (fun n ↦ (n : ℝ) ^ (d - 2)) := by
  have hd := F.hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let rLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let Mbase : ℕ → Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ := fun n ↦
    F.etaLogSubmatrix n (d - 2) (by omega)
  let s0 : ℕ → ℝ := fun n ↦ Real.log |F.eta n iPen ⟨0, by omega⟩| +
    Real.log |F.eta n iLast ⟨0, by omega⟩|
  obtain ⟨⟨cBaseO, hcBaseO, nBaseO, hnBaseO⟩, ⟨cBaseΩ, hcBaseΩ, nBaseΩ, hnBaseΩ⟩⟩ :=
    F.lem_etamatrixdet (by omega : 1 ≤ d - 2) (by omega)
  obtain ⟨M1, hM1_def⟩ : ∃ f : ℕ → Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ,
      ∀ n, f n = (F.goodJLeadMatrix hj n).updateRow rLast2 (fun _ ↦ s0 n) := ⟨_, fun _ ↦ rfl⟩
  have hM1_det : ∀ n, (M1 n).det = s0 n * (F.goodJLeadMatrix hj n).det := by
    intro n
    rw [hM1_def n]
    have h1 : (s0 n • (F.goodJLeadMatrix hj n rLast2)) = fun _ ↦ s0 n := by
      ext col; simp [goodJLeadMatrix, rLast2, smul_eq_mul]
    have hsmul := Matrix.det_updateRow_smul (F.goodJLeadMatrix hj n) rLast2 (s0 n)
      (F.goodJLeadMatrix hj n rLast2)
    rw [Matrix.updateRow_eq_self, h1] at hsmul
    exact hsmul
  obtain ⟨vSum, hvSum_def⟩ : ∃ f : ℕ → Fin (d - 2) → ℝ,
      ∀ n col, f n col =
        Real.log |F.eta n iPen ⟨col.1, by omega⟩| + Real.log |F.eta n iLast ⟨col.1, by omega⟩| :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨M2, hM2_def⟩ : ∃ f : ℕ → Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ,
      ∀ n, f n = (F.goodJLeadMatrix hj n).updateRow rLast2 (vSum n) := ⟨_, fun _ ↦ rfl⟩
  have hM2_abs : ∀ n ≥ F.rootThreshold, |(M2 n).det| = |(Mbase n).det| := by
    intro n hn_rt
    rw [hM2_def n]
    have hv : vSum n = fun col ↦
        Real.log |F.eta n iPen ⟨col.1, by omega⟩| +
          Real.log |F.eta n iLast ⟨col.1, by omega⟩| := by
      ext col; exact hvSum_def n col
    rw [hv]
    exact F.goodJLeadMatrix_vSum_det_abs_eq hj hn_rt
  choose cRowPen hcRowPen nRowPen hnRowPen using fun col : Fin (d - 2) ↦
    F.log_abs_eta_penult_row_sub_zero_isBigO ⟨col.1, by omega⟩ (by dsimp; omega)
  choose cRowLast hcRowLast nRowLast hnRowLast using fun col : Fin (d - 2) ↦
    F.log_abs_eta_last_row_sub_zero_isBigO ⟨col.1, by omega⟩ (by dsimp; omega)
  obtain ⟨B0, hB0_pos, N_E, hN_E⟩ := F.exists_uniform_eta_log_bound
  have hne_d2 : Nonempty (Fin (d - 2)) := ⟨⟨0, by omega⟩⟩
  let Crow : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun col : Fin (d - 2) ↦
    cRowPen col + cRowLast col)
  have hCrow_pos : 0 < Crow := by
    obtain ⟨c0, hc0⟩ := Finset.univ_nonempty (α := Fin (d - 2))
    have := hcRowPen c0; have := hcRowLast c0
    exact lt_of_lt_of_le (by positivity) (Finset.le_sup' _ hc0)
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hrB_nn : 0 ≤ F.anteRoot / F.topRoot :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  have hante_lt_top : F.anteRoot < F.topRoot := by
    change F.γ ⟨d - 3, by omega⟩ < F.γ ⟨d - 1, by omega⟩
    rw [← F.γ_penult_eq_last]
    exact F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
  have hrB_lt1 : F.anteRoot / F.topRoot < 1 := (div_lt_one hγ_pos).mpr hante_lt_top
  let Cpert : ℝ := ((d - 2).factorial : ℝ) * B0 ^ (d - 3) * Crow
  obtain ⟨nDec, hnDec⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (cBaseΩ / 2) / Cpert by positivity) hrB_lt1
  let Nall : ℕ := max (max F.rootThreshold (max nBaseO nBaseΩ))
    (max (max (Finset.univ.sup nRowPen) (Finset.univ.sup nRowLast))
      (max N_E (max nDec 1)))
  have hM1_bounds : ∀ n ≥ Nall,
      (cBaseΩ / 2) * (n : ℝ) ^ (d - 2) ≤ |(M1 n).det| ∧
      |(M1 n).det| ≤ (cBaseO + cBaseΩ / 2) * (n : ℝ) ^ (d - 2) := by
    intro n hn
    have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn_BO : nBaseO ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hn_BΩ : nBaseΩ ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hn_RP : Finset.univ.sup nRowPen ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_of_max_le_right hn))
    have hn_RL : Finset.univ.sup nRowLast ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_of_max_le_right hn))
    have hn_E : N_E ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_right hn))
    have hn_Dec : nDec ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hn)))
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hn)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
    have hpert := abs_det_updateRow_sub_det_le (M1 n) rLast2 (vSum n)
      (mul_nonneg hCrow_pos.le (pow_nonneg hrB_nn n))
      (fun r col hr ↦ by
        have hr_ne : r.1 ≠ d - 3 := Fin.val_ne_of_ne hr
        rw [hM1_def n, Matrix.updateRow_ne hr]
        simp only [goodJLeadMatrix, Matrix.of_apply, dite_eq_right hr_ne]
        exact hN_E n hn_E _ _)
      (fun col ↦ by
        have h1 := hnRowPen col n ((Finset.le_sup (Finset.mem_univ col)).trans hn_RP)
        have h2 := hnRowLast col n ((Finset.le_sup (Finset.mem_univ col)).trans hn_RL)
        dsimp only at h1 h2
        rw [hM1_def n, Matrix.updateRow_self, hvSum_def n col]
        dsimp only [s0]
        have hdiff_id :
            (Real.log |F.eta n iPen ⟨col.1, by omega⟩| +
              Real.log |F.eta n iLast ⟨col.1, by omega⟩|) -
            (Real.log |F.eta n iPen ⟨0, by omega⟩| +
              Real.log |F.eta n iLast ⟨0, by omega⟩|) =
            (Real.log |F.eta n iPen ⟨col.1, by omega⟩| -
                Real.log |F.eta n iPen ⟨0, by omega⟩|) +
              (Real.log |F.eta n iLast ⟨col.1, by omega⟩| -
                Real.log |F.eta n iLast ⟨0, by omega⟩|) := by ring
        rw [hdiff_id]
        have hc_le : cRowPen col + cRowLast col ≤ Crow :=
          Finset.le_sup' (fun c' : Fin (d - 2) ↦ cRowPen c' + cRowLast c') (Finset.mem_univ col)
        have hrB_pow_nn : 0 ≤ (F.anteRoot / F.topRoot) ^ n := pow_nonneg hrB_nn n
        have h1' : |(Real.log |F.eta n iPen ⟨col.1, by omega⟩| -
            Real.log |F.eta n iPen ⟨0, by omega⟩|)| ≤
            cRowPen col * (F.anteRoot / F.topRoot) ^ n := h1
        have h2' : |(Real.log |F.eta n iLast ⟨col.1, by omega⟩| -
            Real.log |F.eta n iLast ⟨0, by omega⟩|)| ≤
            cRowLast col * (F.anteRoot / F.topRoot) ^ n := h2
        calc |(Real.log |F.eta n iPen ⟨col.1, by omega⟩| -
                Real.log |F.eta n iPen ⟨0, by omega⟩|) +
              (Real.log |F.eta n iLast ⟨col.1, by omega⟩| -
                Real.log |F.eta n iLast ⟨0, by omega⟩|)|
            ≤ |(Real.log |F.eta n iPen ⟨col.1, by omega⟩| -
                  Real.log |F.eta n iPen ⟨0, by omega⟩|)| +
              |(Real.log |F.eta n iLast ⟨col.1, by omega⟩| -
                  Real.log |F.eta n iLast ⟨0, by omega⟩|)| := abs_add_le _ _
          _ ≤ cRowPen col * (F.anteRoot / F.topRoot) ^ n +
              cRowLast col * (F.anteRoot / F.topRoot) ^ n := add_le_add h1' h2'
          _ = (cRowPen col + cRowLast col) * (F.anteRoot / F.topRoot) ^ n := by ring
          _ ≤ Crow * (F.anteRoot / F.topRoot) ^ n :=
              mul_le_mul_of_nonneg_right hc_le hrB_pow_nn)
    have hM1_upd : (M1 n).updateRow rLast2 (vSum n) = M2 n := by
      ext r col; rw [hM1_def n, hM2_def n]; simp [Matrix.updateRow_apply]; split_ifs <;> rfl
    rw [hM1_upd] at hpert
    have hd_sub : d - 2 - 1 = d - 3 := by omega
    rw [hd_sub, mul_pow] at hpert
    have hpow_le : (F.anteRoot / F.topRoot) ^ n ≤ (cBaseΩ / 2) / Cpert :=
      (pow_le_pow_of_le_one hrB_nn hrB_lt1.le hn_Dec).trans hnDec.le
    have hnpow_le : (n : ℝ) ^ (d - 3) ≤ (n : ℝ) ^ (d - 2) :=
      pow_le_pow_right₀ hn_ge1 (by omega)
    have herr_le : |(M2 n).det - (M1 n).det| ≤ (cBaseΩ / 2) * (n : ℝ) ^ (d - 2) := by
      calc |(M2 n).det - (M1 n).det|
          ≤ ((d - 2).factorial : ℝ) * (B0 ^ (d - 3) * (n : ℝ) ^ (d - 3)) *
              (Crow * (F.anteRoot / F.topRoot) ^ n) := hpert
        _ = Cpert * (F.anteRoot / F.topRoot) ^ n * (n : ℝ) ^ (d - 3) := by dsimp [Cpert]; ring
        _ ≤ Cpert * ((cBaseΩ / 2) / Cpert) * (n : ℝ) ^ (d - 2) := by gcongr
        _ = (cBaseΩ / 2) * (n : ℝ) ^ (d - 2) := by field_simp [show Cpert ≠ 0 by positivity]
    have hBO := hnBaseO n hn_BO; dsimp only at hBO
    have hBΩ := hnBaseΩ n hn_BΩ; dsimp only at hBΩ
    have t_hi := abs_sub_abs_le_abs_sub (M1 n).det (M2 n).det
    rw [abs_sub_comm (M1 n).det, hM2_abs n hn_rt] at t_hi
    have t_lo := abs_sub_abs_le_abs_sub (M2 n).det (M1 n).det
    rw [hM2_abs n hn_rt] at t_lo
    have hdiff_lo : |(Mbase n).det| - |(M1 n).det| ≤ (cBaseΩ / 2) * (n : ℝ) ^ (d - 2) :=
      t_lo.trans herr_le
    have hdiff_hi : |(M1 n).det| - |(Mbase n).det| ≤ (cBaseΩ / 2) * (n : ℝ) ^ (d - 2) :=
      t_hi.trans herr_le
    exact ⟨by linarith only [hBΩ, hdiff_lo], by linarith only [hBO, hdiff_hi]⟩
  refine ⟨⟨cBaseO + cBaseΩ / 2, by positivity, Nall, fun n hn ↦ ?_⟩,
    ⟨cBaseΩ / 2, by positivity, Nall, fun n hn ↦ ?_⟩⟩
  · dsimp only; rw [← hM1_det n]; exact (hM1_bounds n hn).2
  · dsimp only; rw [← hM1_det n]; exact (hM1_bounds n hn).1

/-- The $(d - 2) \times (d - 2)$ determinant $|\det(\text{goodJLeadMatrix } h_j\ n)|$
has order $\Theta(n^{d-3})$ (`main.tex` line 534). -/
theorem goodJLeadMatrix_det_isBigTheta {j : Fin d} (hj : j.1 < d - 2) :
    IsBigThetaSeq (fun n ↦ (F.goodJLeadMatrix hj n).det) (fun n ↦ (n : ℝ) ^ (d - 3)) := by
  have hd := F.hd
  obtain ⟨cs1, cs2, hcs1, hcs2, ns, hns⟩ := F.s0_abs_isBigTheta
  obtain ⟨⟨cM1O, hcM1O, nM1O, hnM1O⟩, ⟨cM1Ω, hcM1Ω, nM1Ω, hnM1Ω⟩⟩ :=
    F.goodJLeadMatrix_M1_det_isBigTheta hj
  let N0 : ℕ := max ns (max nM1O (max nM1Ω 1))
  refine ⟨⟨cM1O / cs1, by positivity, N0, fun n hn ↦ ?_⟩,
    ⟨cM1Ω / cs2, by positivity, N0, fun n hn ↦ ?_⟩⟩
  · dsimp only
    have hn_ns : ns ≤ n := le_trans (le_max_left _ _) hn
    have hn_O : nM1O ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_right hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    obtain ⟨hs_lo, _⟩ := hns n hn_ns
    have hO := hnM1O n hn_O; dsimp only at hO; rw [abs_mul] at hO
    have hpow_eq : (n : ℝ) ^ (d - 2) = (n : ℝ) ^ (d - 3) * (n : ℝ) := by
      have hd23 : d - 2 = (d - 3) + 1 := by omega
      rw [hd23, pow_succ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcs1]
    refine le_of_mul_le_mul_right ?_ hn_pos
    calc |(F.goodJLeadMatrix hj n).det| * cs1 * (n : ℝ)
        = (cs1 * (n : ℝ)) * |(F.goodJLeadMatrix hj n).det| := by ring
      _ ≤ |Real.log |F.eta n ⟨d - 2, by omega⟩ ⟨0, by omega⟩| +
           Real.log (|F.eta n ⟨d - 1, by omega⟩ ⟨0, by omega⟩|)| *
          |(F.goodJLeadMatrix hj n).det| :=
          mul_le_mul_of_nonneg_right hs_lo (abs_nonneg _)
      _ ≤ cM1O * (n : ℝ) ^ (d - 2) := hO
      _ = cM1O * (n : ℝ) ^ (d - 3) * (n : ℝ) := by rw [hpow_eq]; ring
  · dsimp only
    have hn_ns : ns ≤ n := le_trans (le_max_left _ _) hn
    have hn_Ω : nM1Ω ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_right hn))
    have hn_1 : 1 ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_of_max_le_right hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    obtain ⟨_, hs_hi⟩ := hns n hn_ns
    have hΩ := hnM1Ω n hn_Ω; dsimp only at hΩ; rw [abs_mul] at hΩ
    have hpow_eq : (n : ℝ) ^ (d - 2) = (n : ℝ) ^ (d - 3) * (n : ℝ) := by
      have hd23 : d - 2 = (d - 3) + 1 := by omega
      rw [hd23, pow_succ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hcs2]
    refine le_of_mul_le_mul_right ?_ hn_pos
    calc cM1Ω * (n : ℝ) ^ (d - 3) * (n : ℝ)
        = cM1Ω * (n : ℝ) ^ (d - 2) := by rw [hpow_eq]; ring
      _ ≤ |Real.log |F.eta n ⟨d - 2, by omega⟩ ⟨0, by omega⟩| +
           Real.log (|F.eta n ⟨d - 1, by omega⟩ ⟨0, by omega⟩|)| *
          |(F.goodJLeadMatrix hj n).det| := hΩ
      _ ≤ (cs2 * (n : ℝ)) * |(F.goodJLeadMatrix hj n).det| :=
          mul_le_mul_of_nonneg_right hs_hi (abs_nonneg _)
      _ = |(F.goodJLeadMatrix hj n).det| * cs2 * (n : ℝ) := by ring


end SplitRecurrenceFamily
end Papers.arxiv_2406_01111
