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

public import Papers.arxiv_2406_01111.ExpLowerBound

/-!
# Auxiliary Minors and $v_{d-3} - v_{d-4} = 0$ for Solution Types $j \in \{d - 2, d - 1\}$

This module formalizes the vanishing of $v_{d-3}(n, j) - v_{d-4}(n, j)$ and the determinant
asymptotics of the auxiliary $(d - 3) \times (d - 3)$ and $(d - 2) \times (d - 2)$ minors
appearing in the Laplace expansion of $u_{d-3}(n, j) - u_{d-4}(n, j)$ for
$j \in \{d - 2, d - 1\}$ (Section 3.1 of Hilgart, `arXiv:2406.01111v1`):

1. `cramerCoeffV_bad_j_sub_eq_zero`: $v_{d-3}(n, j) - v_{d-4}(n, j) = 0$ for
   $j \in \{d - 2, d - 1\}$;
2. `badJMinor2` and `badJMinor2_det_isBigTheta`:
   $|\det(\text{badJMinor2 } n)| = \Theta(n^{d-4})$;
3. `badJMinor1` and `badJMinor1_det_isBigTheta`:
   $|\det(\text{badJMinor1 } n)| = \Theta(n^{d-4}(\gamma_{d-3}/\gamma)^n)$.
-/

public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-! ### Vanishing of $v_{d-3}(n, j) - v_{d-4}(n, j)$ for $j \in \{d - 2, d - 1\}$ -/

/-- For $j \in \{d - 2, d - 1\}$ and $n \ge \text{rootThreshold}$, the difference of Cramer
determinants $v_{d-3}(n, j) - v_{d-4}(n, j)$ vanishes identically (`main.tex` lines 555–585). -/
theorem cramerCoeffV_bad_j_sub_eq_zero {j : Fin d} (hj : d - 2 ≤ j.1)
    {n : ℕ} (hn_rt : F.rootThreshold ≤ n) :
    F.cramerCoeffV n j ⟨d - 3, by have := F.hd; omega⟩ -
      F.cramerCoeffV n j ⟨d - 4, by have := F.hd; omega⟩ = 0 := by
  have hd := F.hd
  let kAnte : Fin (d - 1) := ⟨d - 4, by omega⟩
  let kPen : Fin (d - 1) := ⟨d - 3, by omega⟩
  let kLast : Fin (d - 1) := ⟨d - 2, by omega⟩
  let Vpen : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    (F.typeSubmatrix n j).updateCol kPen (fun r ↦ Real.log |F.eta n (F.skipIdx j r) j|)
  let Vante : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    (F.typeSubmatrix n j).updateCol kAnte (fun r ↦ Real.log |F.eta n (F.skipIdx j r) j|)
  have hk_ne : kAnte ≠ kPen := by
    intro h; have := congrArg Fin.val h; dsimp [kAnte, kPen] at this; omega
  rcases Nat.eq_or_lt_of_le hj with hj_pen | hj_gt
  · have hj_eq : j = ⟨d - 2, by omega⟩ := Fin.ext hj_pen.symm
    have hpen_last : kPen ≠ kLast := by
      intro h; have := congrArg Fin.val h; dsimp [kPen, kLast] at this; omega
    have hante_last : kAnte ≠ kLast := by
      intro h; have := congrArg Fin.val h; dsimp [kAnte, kLast] at this; omega
    have hv1 : Vpen.det = 0 := by
      refine Matrix.det_zero_of_column_eq hpen_last fun r ↦ ?_
      simp [Vpen, typeSubmatrix_def, kPen, kLast, hpen_last.symm, hj_eq]
    have hv2 : Vante.det = 0 := by
      refine Matrix.det_zero_of_column_eq hante_last fun r ↦ ?_
      simp [Vante, typeSubmatrix_def, kAnte, kLast, hante_last.symm, hj_eq]
    change Vpen.det - Vante.det = 0
    rw [hv1, hv2, sub_zero]
  · have hj2 := j.2
    have hj_eq : j = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    let τ : Equiv.Perm (Fin (d - 1)) := Equiv.swap kAnte kPen
    have hsign : (Equiv.Perm.sign τ : ℝ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap hk_ne]
    let Vante' : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Vante.submatrix id τ
    have hdet_swap : Vante'.det = -Vante.det := by
      have hp := Matrix.det_permute τ Vante.transpose
      rw [Matrix.det_transpose] at hp
      have htr : (Vante.transpose.submatrix τ id).det = Vante'.det := by
        rw [← Matrix.det_transpose (Vante.transpose.submatrix τ id)]
        congr 1
      rw [htr, hsign, neg_one_mul] at hp
      exact hp
    let W : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      Vpen.updateCol kAnte
        (fun r ↦ Vpen r kAnte + Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|)
    have hW_det : W.det = Vpen.det + Vante'.det := by
      have hv_ante' : Vante' =
          Vpen.updateCol kAnte (fun r ↦ Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|) := by
        ext r c
        simp only [Vante', Matrix.submatrix_apply, id_eq, Matrix.updateCol_apply]
        by_cases hc_ante : c = kAnte
        · rw [hc_ante]
          have hτ : τ kAnte = kPen := Equiv.swap_apply_left kAnte kPen
          have hkPen_eq : (⟨kPen.1, by omega⟩ : Fin d) = ⟨d - 3, by omega⟩ := Fin.ext rfl
          simp only [Vante, Matrix.updateCol_ne hk_ne.symm, typeSubmatrix_def, Matrix.of_apply,
            hτ, ↓reduceIte, hkPen_eq]
        · by_cases hc_pen : c = kPen
          · rw [hc_pen]
            have hτ : τ kPen = kAnte := Equiv.swap_apply_right kAnte kPen
            simp only [Vante, Vpen, τ, hτ, typeSubmatrix_def, Matrix.updateCol_self,
              hk_ne.symm, ↓reduceIte]
          · have hτ : τ c = c := Equiv.swap_apply_of_ne_of_ne hc_ante hc_pen
            simp [Vante, Vpen, τ, hτ, hc_ante, hc_pen, typeSubmatrix_def]
      have hsum_col : Vpen.updateCol kAnte
          (fun r ↦ Vpen r kAnte + Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|) =
          Vpen.updateCol kAnte (Vpen.col kAnte +
            (fun r ↦ Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩|)) := by
        ext r c; by_cases hc : c = kAnte <;> simp [hc]
      have hself : Vpen.updateCol kAnte (Vpen.col kAnte) = Vpen := by
        ext r c; by_cases hc : c = kAnte <;> simp [hc]
      dsimp only [W]
      rw [hsum_col, Matrix.det_updateCol_add, hself, hv_ante']
    let S : Finset (Fin (d - 1)) := Finset.univ.erase kAnte
    let W0 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
      W.updateCol kAnte (fun r ↦ W r kAnte + ∑ c ∈ S, W r c)
    have hW0_det : W0.det = W.det :=
      det_updateCol_add_sum W kAnte S (Finset.notMem_erase kAnte Finset.univ)
    have hcol_ante : ∀ r : Fin (d - 1), W0 r kAnte = 0 := by
      intro r
      simp only [W0, Matrix.updateCol_self]
      have hsum_all := F.sum_log_abs_eta_eq_zero hn_rt (F.skipIdx j r)
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun c : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) c|) (Finset.mem_univ j)
      have hante_mem : (⟨d - 4, by omega⟩ : Fin d) ∈ Finset.univ.erase j := by
        rw [Finset.mem_erase]
        exact ⟨Fin.ne_of_val_ne (by dsimp [hj_eq]; omega), Finset.mem_univ _⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j)
        (fun c : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) c|) hante_mem
      have hpen_mem : (⟨d - 3, by omega⟩ : Fin d) ∈
          (Finset.univ.erase j).erase ⟨d - 4, by omega⟩ := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp [hj_eq]; omega)⟩
      have hsplit3 := Finset.add_sum_erase ((Finset.univ.erase j).erase ⟨d - 4, by omega⟩)
        (fun c : Fin d ↦ Real.log |F.eta n (F.skipIdx j r) c|) hpen_mem
      have hsum_S : ∑ c ∈ S, W r c =
          Real.log |F.eta n (F.skipIdx j r) j| +
          ∑ c ∈ ((Finset.univ.erase j).erase ⟨d - 4, by omega⟩).erase ⟨d - 3, by omega⟩,
            Real.log |F.eta n (F.skipIdx j r) c| := by
        have hkPen_mem : kPen ∈ S := Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ kPen⟩
        rw [← Finset.add_sum_erase S (fun c ↦ W r c) hkPen_mem]
        have hw_pen : W r kPen = Real.log |F.eta n (F.skipIdx j r) j| := by
          simp [W, Matrix.updateCol_ne hk_ne.symm, Vpen]
        rw [hw_pen]
        congr 1
        refine Finset.sum_bij
          (fun (c : Fin (d - 1)) (hc : c ∈ S.erase kPen) ↦ (⟨c.1, by omega⟩ : Fin d))
          ?_ ?_ ?_ ?_
        · intro c hc
          have hc1 : c.1 ≠ d - 3 := Fin.val_ne_of_ne (Finset.mem_erase.mp hc).1
          have hc2 : c.1 ≠ d - 4 :=
            Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [hj_eq] at this; omega
        · intro a _ b _ h
          ext; have hv := congrArg Fin.val h; dsimp at hv; exact hv
        · intro c hc
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
          have hc_lt : c.1 < d - 1 := by
            have := c.2
            have hnej : c.1 ≠ d - 1 := Fin.val_ne_of_ne (by simpa [hj_eq] using hc.2.2)
            omega
          refine ⟨⟨c.1, hc_lt⟩, ?_, Fin.ext rfl⟩
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨Fin.ne_of_val_ne (by intro h; apply hc.1; ext; exact h),
            Fin.ne_of_val_ne (by intro h; apply hc.2.1; ext; exact h)⟩
        · intro c hc
          have hc1 : c ≠ kPen := (Finset.mem_erase.mp hc).1
          have hc2 : c ≠ kAnte := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [W, Matrix.updateCol_ne hc2, Vpen, Matrix.updateCol_ne hc1, typeSubmatrix_def]
      have hkAnte_eq : (⟨kAnte.1, by omega⟩ : Fin d) = ⟨d - 4, by omega⟩ := Fin.ext rfl
      have hw_ante : W r kAnte =
          Real.log |F.eta n (F.skipIdx j r) ⟨d - 4, by omega⟩| +
            Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩| := by
        simp [W, Matrix.updateCol_self, Vpen, Matrix.updateCol_ne hk_ne, typeSubmatrix_def,
          hkAnte_eq]
      rw [hw_ante, hsum_S]
      have htot :
          Real.log |F.eta n (F.skipIdx j r) j| +
          Real.log |F.eta n (F.skipIdx j r) ⟨d - 4, by omega⟩| +
          Real.log |F.eta n (F.skipIdx j r) ⟨d - 3, by omega⟩| +
          ∑ c ∈ ((Finset.univ.erase j).erase ⟨d - 4, by omega⟩).erase ⟨d - 3, by omega⟩,
            Real.log |F.eta n (F.skipIdx j r) c| = 0 := by
        simp only [add_assoc]
        rw [hsplit3, hsplit2, hsplit1]
        exact hsum_all
      linarith only [htot]
    have hW0_zero : W0.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hz : ∏ c : Fin (d - 1), W0 (σ c) c = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ kAnte) (hcol_ante (σ kAnte))
      rw [hz, smul_zero]
    change Vpen.det - Vante.det = 0
    linarith only [hdet_swap, hW_det, hW0_det, hW0_zero]

/-! ### Auxiliary $(d - 3) \times (d - 3)$ and $(d - 2) \times (d - 2)$ Minors -/

/-- The $(d - 3) \times (d - 3)$ matrix whose columns $0, \dots, d - 5$ are
$(\log|\eta_c^{(r)}(n)|)_{r < d - 3}$ and whose last column $d - 4$ is $(1, \dots, 1)$. -/
noncomputable def badJMinor2 (n : ℕ) : Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ :=
  Matrix.of fun r c ↦
    if c.1 = d - 4 then 1
    else Real.log |F.eta n ⟨r.1, by have := F.hd; have := r.2; omega⟩
      ⟨c.1, by have := F.hd; have := c.2; omega⟩|

/-- The $(d - 2) \times (d - 2)$ minor obtained from $W_U$ by deleting the last row and column
$d - 4$: columns $0, \dots, d - 5$ are $\mathbf{l}_0, \dots, \mathbf{l}_{d-5}$, column $d - 4$ is
$\mathbf{1}$, and column $d - 3$ is $\mathbf{l}_{d-2}$, on rows $0, \dots, d - 3$. -/
@[expose] noncomputable def badJMinor1 (n : ℕ) : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
  Matrix.of fun r c ↦
    if c.1 = d - 4 then 1
    else if c.1 = d - 3 then
      Real.log |F.eta n ⟨r.1, by have := F.hd; have := r.2; omega⟩ ⟨d - 2, by have := F.hd; omega⟩|
    else
      Real.log |F.eta n ⟨r.1, by have := F.hd; have := r.2; omega⟩
        ⟨c.1, by have := F.hd; have := c.2; omega⟩|

theorem badJMinor1_def (n : ℕ) :
    F.badJMinor1 n =
      Matrix.of fun r c ↦
        if c.1 = d - 4 then 1
        else if c.1 = d - 3 then
          Real.log |F.eta n ⟨r.1, by have := F.hd; have := r.2; omega⟩
            ⟨d - 2, by have := F.hd; omega⟩|
        else
          Real.log |F.eta n ⟨r.1, by have := F.hd; have := r.2; omega⟩
            ⟨c.1, by have := F.hd; have := c.2; omega⟩| := rfl

/-- For $5 \le d$ and $r < d - 3$, the difference
$\log|\eta_{d-3}^{(r)}(n)| - \log|\eta_{d-3}^{(0)}(n)|$ decays exponentially in $n$. -/
private theorem log_abs_eta_ante_col_sub_zero_isBigO (hd5 : 5 ≤ d) {r : Fin d} (hr : r.1 < d - 3) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      IsBigOSeq
        (fun n ↦ Real.log |F.eta n r ⟨d - 3, by omega⟩| -
          Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩|)
        (fun n ↦ q ^ n) := by
  let iAnte : Fin d := ⟨d - 3, by omega⟩
  let iPrev : Fin d := ⟨d - 4, by omega⟩
  let iZero : Fin d := ⟨0, by omega⟩
  have hγPrev_pos : 0 < F.γ iPrev :=
    lt_of_le_of_lt (F.γ_nonneg iZero)
      (F.γ_lt_of_lt_of_lt_sub_two (i := iZero) (j := iPrev)
        (Fin.lt_def.mpr (by dsimp [iZero, iPrev]; omega)) (by dsimp [iZero]; omega))
  have hγPrev_ge1 : 1 ≤ F.γ iPrev :=
    (IsSimpleDominantRecurrence.abs_isBigTheta_and_one_le (F.dominant iPrev) hγPrev_pos).2
  have hγAnte_pos : 0 < F.anteRoot :=
    lt_of_lt_of_le zero_lt_one F.one_le_anteRoot_and_one_lt_topRoot.1
  have hγPrev_lt_Ante : F.γ iPrev < F.anteRoot :=
    F.γ_lt_of_lt_of_lt_sub_two (i := iPrev) (j := iAnte)
      (Fin.lt_def.mpr (by dsimp [iPrev, iAnte]; omega)) (by dsimp [iPrev]; omega)
  obtain ⟨_, ⟨hγA0, _⟩ | ⟨_, hgA_ne, ρA, hρA0, hρA_lt, hremA⟩⟩ := F.dominant iAnte
  · change 0 < F.γ iAnte at hγAnte_pos
    rw [hγA0] at hγAnte_pos
    exact absurd hγAnte_pos (lt_irrefl 0)
  let q : ℝ := max (F.γ iPrev / F.anteRoot) (ρA / F.anteRoot)
  have hq0 : 0 ≤ q := le_max_of_le_left (div_nonneg hγPrev_pos.le hγAnte_pos.le)
  have hq1 : q < 1 := max_lt ((div_lt_one hγAnte_pos).mpr hγPrev_lt_Ante)
    ((div_lt_one hγAnte_pos).mpr hρA_lt)
  have hrow_exp : ∀ (i : Fin d) (hi : i.1 < d - 3),
      ∃ M > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∃ u : ℝ, |u| ≤ M * q ^ n ∧
          F.approxRoot n i - (F.G iAnte n : ℝ) = -(F.g iAnte * F.anteRoot ^ n) * (1 + u) := by
    intro i hi
    have hGi_O : IsBigOSeq (fun n ↦ (F.G i n : ℝ)) (fun n ↦ (F.γ i) ^ n) := by
      obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hγi, _, _⟩⟩ := F.dominant i
      · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
        dsimp only; rw [hn₀ n hn, Int.cast_zero, abs_zero]
        exact mul_nonneg zero_le_one (pow_nonneg (F.γ_nonneg i) n)
      · exact ((F.dominant i).abs_isBigTheta_and_one_le hγi).1.1
    obtain ⟨cGi, hcGi, nGi, hnGi⟩ := hGi_O
    obtain ⟨cA, hcA, nA, hnA⟩ := hremA
    let M : ℝ := (cGi + 1 + cA) / |F.g iAnte|
    refine ⟨M, by positivity, max (max F.rootThreshold nGi) nA, fun n hn ↦ ?_⟩
    have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn_nGi : nGi ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
    have hn_nA : nA ≤ n := le_of_max_le_right hn
    have hγi_le : F.γ i ≤ F.γ iPrev := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
      · exact (F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr hlt) (by omega)).le
      · have hieq : i = iPrev := Fin.ext heq; rw [hieq]
    have h1 := hnGi n hn_nGi; dsimp only at h1
    have h2 : |F.approxRoot n i - (F.G i n : ℝ)| ≤ 1 :=
      (F.abs_approxRoot_sub_G_le hn_rt i).trans (by norm_num)
    have hα_le : |F.approxRoot n i| ≤ (cGi + 1) * (F.γ iPrev) ^ n := by
      have htri : |F.approxRoot n i| ≤ |F.approxRoot n i - (F.G i n : ℝ)| + |(F.G i n : ℝ)| := by
        simpa using abs_add_le (F.approxRoot n i - (F.G i n : ℝ)) (F.G i n : ℝ)
      have hpow1 : (1 : ℝ) ≤ (F.γ iPrev) ^ n := one_le_pow₀ hγPrev_ge1
      have hpow2 : (F.γ i) ^ n ≤ (F.γ iPrev) ^ n := pow_le_pow_left₀ (F.γ_nonneg i) hγi_le n
      calc |F.approxRoot n i| ≤ |F.approxRoot n i - (F.G i n : ℝ)| + |(F.G i n : ℝ)| := htri
        _ ≤ 1 + cGi * (F.γ i) ^ n := add_le_add h2 h1
        _ ≤ (F.γ iPrev) ^ n + cGi * (F.γ iPrev) ^ n :=
            add_le_add hpow1 (mul_le_mul_of_nonneg_left hpow2 hcGi.le)
        _ = (cGi + 1) * (F.γ iPrev) ^ n := by ring
    have hA := hnA n hn_nA; dsimp only at hA
    have hden : F.g iAnte * F.anteRoot ^ n ≠ 0 :=
      mul_ne_zero hgA_ne (pow_pos hγAnte_pos n).ne'
    let u : ℝ := ((F.G iAnte n : ℝ) - F.g iAnte * F.anteRoot ^ n - F.approxRoot n i) /
      (F.g iAnte * F.anteRoot ^ n)
    refine ⟨u, ?_, by dsimp [u]; field_simp [hden]; ring⟩
    dsimp [u]
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hγAnte_pos, div_le_iff₀ (by positivity)]
    have htri := abs_sub ((F.G iAnte n : ℝ) - F.g iAnte * F.anteRoot ^ n) (F.approxRoot n i)
    have hr1 : (F.γ iPrev / F.anteRoot) ^ n ≤ q ^ n :=
      pow_le_pow_left₀ (div_nonneg hγPrev_pos.le hγAnte_pos.le) (le_max_left _ _) n
    have hr2 : (ρA / F.anteRoot) ^ n ≤ q ^ n :=
      pow_le_pow_left₀ (div_nonneg hρA0 hγAnte_pos.le) (le_max_right _ _) n
    calc |(F.G iAnte n : ℝ) - F.g iAnte * F.anteRoot ^ n - F.approxRoot n i|
        ≤ |(F.G iAnte n : ℝ) - F.g iAnte * F.anteRoot ^ n| + |F.approxRoot n i| := htri
      _ ≤ cA * ρA ^ n + (cGi + 1) * (F.γ iPrev) ^ n := add_le_add hA hα_le
      _ = (cA * (ρA / F.anteRoot) ^ n + (cGi + 1) * (F.γ iPrev / F.anteRoot) ^ n) *
            F.anteRoot ^ n := by
          rw [div_pow, div_pow]; field_simp [(pow_pos hγAnte_pos n).ne']
      _ ≤ (cA * q ^ n + (cGi + 1) * q ^ n) * F.anteRoot ^ n := by gcongr
      _ = M * q ^ n * (|F.g iAnte| * F.anteRoot ^ n) := by
          dsimp [M]; field_simp [(abs_pos.mpr hgA_ne).ne']; ring
  obtain ⟨Mr, hMr, nr, hnr⟩ := hrow_exp r hr
  obtain ⟨M0, hM0, n0, hn0⟩ := hrow_exp iZero (by dsimp [iZero]; omega)
  let M : ℝ := max Mr M0
  have hM_pos : 0 < M := lt_of_lt_of_le hMr (le_max_left _ _)
  obtain ⟨nsm, hnsm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * M) by positivity) hq1
  refine ⟨q, hq0, hq1, 4 * M ^ 2 + 2 * M, by positivity,
    max (max F.rootThreshold (max nr n0)) (max nsm 1), fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_nr : nr ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_n0 : n0 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nsm : nsm ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  obtain ⟨ur, hur_le, hur_eq⟩ := hnr n hn_nr
  obtain ⟨u0, hu0_le, hu0_eq⟩ := hn0 n hn_n0
  have hur_M : |ur| ≤ M * q ^ n :=
    hur_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0 n))
  have hu0_M : |u0| ≤ M * q ^ n :=
    hu0_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq0 n))
  have hq_sm : q ^ n ≤ 1 / (2 * M) :=
    (pow_le_pow_of_le_one hq0 hq1.le hn_nsm).trans hnsm.le
  have hur_half : |ur| ≤ 1 / 2 := by
    calc |ur| ≤ M * q ^ n := hur_M
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hq_sm hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hu0_half : |u0| ≤ 1 / 2 := by
    calc |u0| ≤ M * q ^ n := hu0_M
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hq_sm hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have h1ur_ne : |1 + ur| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hur_half; exact ne_of_gt (abs_pos.mpr (by linarith))
  have h1u0_ne : |1 + u0| ≠ 0 := by
    obtain ⟨hlo, _⟩ := abs_le.mp hu0_half; exact ne_of_gt (abs_pos.mpr (by linarith))
  have hg_ne : |-(F.g iAnte * F.anteRoot ^ n)| ≠ 0 :=
    abs_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hgA_ne (pow_pos hγAnte_pos n).ne'))
  have hlog_eq : Real.log |F.eta n r iAnte| - Real.log |F.eta n iZero iAnte| =
      Real.log |1 + ur| - Real.log |1 + u0| := by
    rw [eta_def, eta_def, hur_eq, hu0_eq, abs_mul, abs_mul,
      Real.log_mul hg_ne h1ur_ne, Real.log_mul hg_ne h1u0_ne]
    ring
  rw [hlog_eq]
  have htaylor := log_one_add_sub_log_one_add_le hur_half hu0_half
  have hq_nn : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hq_le1 : q ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hur_sq : ur ^ 2 ≤ M ^ 2 * q ^ n := by
    calc ur ^ 2 = |ur| ^ 2 := (sq_abs ur).symm
      _ ≤ (M * q ^ n) ^ 2 := by gcongr
      _ = M ^ 2 * q ^ n * q ^ n := by ring
      _ ≤ M ^ 2 * q ^ n * 1 := mul_le_mul_of_nonneg_left hq_le1 (by positivity)
      _ = M ^ 2 * q ^ n := mul_one _
  have hu0_sq : u0 ^ 2 ≤ M ^ 2 * q ^ n := by
    calc u0 ^ 2 = |u0| ^ 2 := (sq_abs u0).symm
      _ ≤ (M * q ^ n) ^ 2 := by gcongr
      _ = M ^ 2 * q ^ n * q ^ n := by ring
      _ ≤ M ^ 2 * q ^ n * 1 := mul_le_mul_of_nonneg_left hq_le1 (by positivity)
      _ = M ^ 2 * q ^ n := mul_one _
  have htri : |Real.log (|1 + ur|) - Real.log (|1 + u0|)| ≤
      |(Real.log (|1 + ur|) - Real.log (|1 + u0|)) - (ur - u0)| + |ur - u0| := by
    simpa using abs_add_le ((Real.log (|1 + ur|) - Real.log (|1 + u0|)) - (ur - u0)) (ur - u0)
  have hsub : |ur - u0| ≤ |ur| + |u0| := abs_sub _ _
  linarith only [htaylor, hur_sq, hu0_sq, htri, hsub, hur_M, hu0_M]

/-- For $5 \le d$, the sum
$s_2(n) = \log|\eta_{d-3}^{(0)}(n)| + \log|\eta_{d-2}^{(0)}(n)| + \log|\eta_{d-1}^{(0)}(n)|$
satisfies $c_1 n \le |s_2(n)| \le c_2 n$ for large $n$ (`main.tex` line 637). -/
private theorem s2_abs_isBigTheta (hd5 : 5 ≤ d) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (n : ℝ) ≤
        |Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩| +
         Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| +
         Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|)| ∧
      |Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩| +
       Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| +
       Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|)| ≤
        c₂ * (n : ℝ) := by
  let iZero : Fin d := ⟨0, by omega⟩
  let iAnte : Fin d := ⟨d - 3, by omega⟩
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  obtain ⟨cL1, hcL1, nL1, hnL1⟩ := F.log_abs_eta_isBigO iZero iAnte
  obtain ⟨cL2, hcL2, nL2, hnL2⟩ := F.log_abs_eta_isBigO iZero iPen
  obtain ⟨cL3, hcL3, nL3, hnL3⟩ := F.log_abs_eta_isBigO iZero iLast
  have hne1 : iZero ≠ iAnte := by
    intro h; have := congrArg Fin.val h; dsimp [iZero, iAnte] at this; omega
  have hne2 : iZero ≠ iPen := by
    intro h; have := congrArg Fin.val h; dsimp [iZero, iPen] at this; omega
  have hne3 : iZero ≠ iLast := by
    intro h; have := congrArg Fin.val h; dsimp [iZero, iLast] at this; omega
  obtain ⟨_, ⟨cΩ1, hcΩ1, nΩ1, hnΩ1⟩⟩ := F.eta_offDiag_isBigTheta hne1
  obtain ⟨_, ⟨cΩ2, hcΩ2, nΩ2, hnΩ2⟩⟩ := F.eta_offDiag_isBigTheta hne2
  obtain ⟨_, ⟨cΩ3, hcΩ3, nΩ3, hnΩ3⟩⟩ := F.eta_offDiag_isBigTheta hne3
  have hset1 : ({iZero.1, iAnte.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : iZero.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert iZero.1 _
    simp [iZero] at hm; omega
  have hset2 : ({iZero.1, iPen.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : iZero.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert iZero.1 _
    simp [iZero] at hm; omega
  have hset3 : ({iZero.1, iLast.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : iZero.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert iZero.1 _
    simp [iZero] at hm; omega
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  have hγAnte_pos : 0 < F.anteRoot :=
    lt_of_lt_of_le zero_lt_one F.one_le_anteRoot_and_one_lt_topRoot.1
  have hlog_sum_pos : 0 < Real.log F.anteRoot + 2 * Real.log F.topRoot := by
    have h1 : 0 ≤ Real.log F.anteRoot := Real.log_nonneg F.one_le_anteRoot_and_one_lt_topRoot.1
    have h2 : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
    linarith only [h1, h2]
  obtain ⟨nB, hnB⟩ := exists_nat_gt
    (2 * (|Real.log cΩ1| + |Real.log cΩ2| + |Real.log cΩ3|) /
      (Real.log F.anteRoot + 2 * Real.log F.topRoot) + 1)
  refine ⟨(Real.log F.anteRoot + 2 * Real.log F.topRoot) / 2, cL1 + cL2 + cL3,
    half_pos hlog_sum_pos, by positivity,
    max (max (max nΩ1 (max nΩ2 nΩ3)) (max nL1 (max nL2 nL3))) (max nB 1), fun n hn ↦ ?_⟩
  have hL := le_of_max_le_left hn
  have hR := le_of_max_le_right hn
  have hn_nΩ1 : nΩ1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hn_nΩ2 : nΩ2 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
  have hn_nΩ3 : nΩ3 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
  have hn_nL1 : nL1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hn_nL2 : nL2 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hn_nL3 : nL3 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hn_nB : nB ≤ n := le_trans (le_max_left _ _) hR
  have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have hge1 := hnΩ1 n hn_nΩ1; dsimp only at hge1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset1] at hge1
  have hge2 := hnΩ2 n hn_nΩ2; dsimp only at hge2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset2] at hge2
  have hge3 := hnΩ3 n hn_nΩ3; dsimp only at hge3
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset3] at hge3
  have hB1 : F.anteRoot ≤ max (F.γ iZero) (F.γ iAnte) := le_max_right _ _
  have hB2 : F.topRoot ≤ max (F.γ iZero) (F.γ iPen) :=
    le_max_of_le_right (le_of_eq F.γ_penult_eq_last.symm)
  have hB3 : F.topRoot ≤ max (F.γ iZero) (F.γ iLast) := le_max_right _ _
  have hge1' : cΩ1 * F.anteRoot ^ n ≤ |F.eta n iZero iAnte| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγAnte_pos.le hB1 n) hcΩ1.le).trans hge1
  have hge2' : cΩ2 * F.topRoot ^ n ≤ |F.eta n iZero iPen| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hB2 n) hcΩ2.le).trans hge2
  have hge3' : cΩ3 * F.topRoot ^ n ≤ |F.eta n iZero iLast| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hB3 n) hcΩ3.le).trans hge3
  have hlog1 := Real.log_le_log (mul_pos hcΩ1 (pow_pos hγAnte_pos n)) hge1'
  have hlog2 := Real.log_le_log (mul_pos hcΩ2 (pow_pos hγ_pos n)) hge2'
  have hlog3 := Real.log_le_log (mul_pos hcΩ3 (pow_pos hγ_pos n)) hge3'
  rw [Real.log_mul hcΩ1.ne' (pow_pos hγAnte_pos n).ne', Real.log_pow] at hlog1
  rw [Real.log_mul hcΩ2.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog2
  rw [Real.log_mul hcΩ3.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog3
  have h1 : 2 * (|Real.log cΩ1| + |Real.log cΩ2| + |Real.log cΩ3|) <
      (n : ℝ) * (Real.log F.anteRoot + 2 * Real.log F.topRoot) := by
    have hnB_real : (nB : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nB
    have hdiv : 2 * (|Real.log cΩ1| + |Real.log cΩ2| + |Real.log cΩ3|) /
        (Real.log F.anteRoot + 2 * Real.log F.topRoot) < (n : ℝ) := by linarith only [hnB, hnB_real]
    exact (div_lt_iff₀ hlog_sum_pos).mp hdiv
  have hl1 := hnL1 n hn_nL1; dsimp only at hl1
  have hl2 := hnL2 n hn_nL2; dsimp only at hl2
  have hl3 := hnL3 n hn_nL3; dsimp only at hl3
  dsimp only [iZero, iAnte, iPen, iLast] at hlog1 hlog2 hlog3 hl1 hl2 hl3
  have hprod_pos : 0 < (n : ℝ) * (Real.log F.anteRoot + 2 * Real.log F.topRoot) :=
    mul_pos hn_pos hlog_sum_pos
  have hsum_ge :
      (Real.log F.anteRoot + 2 * Real.log F.topRoot) / 2 * (n : ℝ) ≤
        Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩| +
        Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| +
        Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩| := by
    have hring : (Real.log F.anteRoot + 2 * Real.log F.topRoot) / 2 * (n : ℝ) =
        (1 / 2) * ((n : ℝ) * (Real.log F.anteRoot + 2 * Real.log F.topRoot)) := by ring
    have hring2 : (n : ℝ) * Real.log F.anteRoot + (n : ℝ) * Real.log F.topRoot +
        (n : ℝ) * Real.log F.topRoot =
        (n : ℝ) * (Real.log F.anteRoot + 2 * Real.log F.topRoot) := by ring
    linarith only [hlog1, hlog2, hlog3, h1, hprod_pos, hring, hring2,
      neg_abs_le (Real.log cΩ1), neg_abs_le (Real.log cΩ2), neg_abs_le (Real.log cΩ3)]
  have hsum_nn :
      0 ≤ Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩| +
        Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| +
        Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩| :=
    le_trans (mul_nonneg (half_pos hlog_sum_pos).le hn_pos.le) hsum_ge
  rw [abs_of_nonneg hsum_nn]
  refine ⟨hsum_ge, ?_⟩
  linarith only [hl1, hl2, hl3,
    le_abs_self (Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩|),
    le_abs_self (Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|),
    le_abs_self (Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|)]

/-- Perturbing column `d - 4` of `badJMinor2 n` (for `5 ≤ d`) to
$\log|\eta_{d-3}^{(r)}(n)| + \log|\eta_{d-2}^{(r)}(n)| + \log|\eta_{d-1}^{(r)}(n)|$ yields a
matrix whose determinant has absolute value $|\det B_{d-3}(n)|$. -/
private theorem badJMinor2_vSum_det_abs_eq (hd5 : 5 ≤ d)
    {n : ℕ} (hn_rt : F.rootThreshold ≤ n) :
    let cLast3 : Fin (d - 3) := ⟨d - 4, by omega⟩
    let vSum : Fin (d - 3) → ℝ := fun r ↦
      Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| +
      Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| +
      Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩|
    |((F.badJMinor2 n).updateCol cLast3 vSum).det| =
      |(F.etaLogSubmatrix n (d - 3) (by omega)).det| := by
  let cLast3 : Fin (d - 3) := ⟨d - 4, by omega⟩
  let vSum : Fin (d - 3) → ℝ := fun r ↦
    Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| +
    Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| +
    Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩|
  let M2 : Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ := (F.badJMinor2 n).updateCol cLast3 vSum
  let S : Finset (Fin (d - 3)) := Finset.univ.erase cLast3
  let M3 : Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ :=
    M2.updateCol cLast3 (fun r ↦ M2 r cLast3 + ∑ c ∈ S, M2 r c)
  have hdet3 : M3.det = M2.det :=
    det_updateCol_add_sum M2 cLast3 S (Finset.notMem_erase cLast3 Finset.univ)
  have hM3_eq : M3 = (F.etaLogSubmatrix n (d - 3) (by omega)).updateCol cLast3
      (fun r ↦ (-1 : ℝ) * (F.etaLogSubmatrix n (d - 3) (by omega)) r cLast3) := by
    ext r c
    by_cases hc : c = cLast3
    · subst hc
      simp only [M3, Matrix.updateCol_self, M2, vSum, etaLogSubmatrix_def, Matrix.of_apply]
      have hsum_all := F.sum_log_abs_eta_eq_zero hn_rt ⟨r.1, by omega⟩
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun k : Fin d ↦ Real.log |F.eta n ⟨r.1, by omega⟩ k|)
        (Finset.mem_univ ⟨d - 1, by omega⟩)
      have hpen_mem : (⟨d - 2, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨d - 1, by omega⟩ := by
        rw [Finset.mem_erase]
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase ⟨d - 1, by omega⟩)
        (fun k : Fin d ↦ Real.log |F.eta n ⟨r.1, by omega⟩ k|) hpen_mem
      have hante_mem : (⟨d - 3, by omega⟩ : Fin d) ∈
          (Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩ := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega)⟩
      have hsplit3 := Finset.add_sum_erase
        ((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩)
        (fun k : Fin d ↦ Real.log |F.eta n ⟨r.1, by omega⟩ k|) hante_mem
      have hlast3_mem : (⟨d - 4, by omega⟩ : Fin d) ∈
          ((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
            ⟨d - 3, by omega⟩ := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega),
          Fin.ne_of_val_ne (by dsimp; omega)⟩
      have hsplit4 := Finset.add_sum_erase
        (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase ⟨d - 3, by omega⟩)
        (fun k : Fin d ↦ Real.log |F.eta n ⟨r.1, by omega⟩ k|) hlast3_mem
      have hsum_S : ∑ col ∈ S, M2 r col =
          ∑ k ∈ (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
            ⟨d - 3, by omega⟩).erase ⟨d - 4, by omega⟩,
            Real.log |F.eta n ⟨r.1, by omega⟩ k| := by
        refine Finset.sum_bij
          (fun (col : Fin (d - 3)) (hcol : col ∈ S) ↦ (⟨col.1, by omega⟩ : Fin d))
          ?_ ?_ ?_ ?_
        · intro col hcol
          have hne : col.1 ≠ d - 4 := Fin.val_ne_of_ne (Finset.mem_erase.mp hcol).1
          have hlt : col.1 < d - 3 := col.2
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro a _ b _ h; ext; have hv := congrArg Fin.val h; dsimp at hv; exact hv
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          have h1 : k.1 ≠ d - 4 := Fin.val_ne_of_ne hk.1
          have h2 : k.1 ≠ d - 3 := Fin.val_ne_of_ne hk.2.1
          have h3 : k.1 ≠ d - 2 := Fin.val_ne_of_ne hk.2.2.1
          have h4 : k.1 ≠ d - 1 := Fin.val_ne_of_ne hk.2.2.2
          have hlt : k.1 < d - 3 := by have := k.2; omega
          refine ⟨⟨k.1, hlt⟩, Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by dsimp [cLast3]; omega), Finset.mem_univ _⟩, Fin.ext rfl⟩
        · intro col hcol
          have hne_fin := (Finset.mem_erase.mp hcol).1
          have hne_val : col.1 ≠ d - 4 := Fin.val_ne_of_ne hne_fin
          simp [M2, Matrix.updateCol_ne hne_fin, badJMinor2, hne_val]
      rw [hsum_S]
      have htot :
          Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| +
          Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| +
          Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| +
          Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 4, by omega⟩| +
          ∑ k ∈ (((Finset.univ.erase ⟨d - 1, by omega⟩).erase ⟨d - 2, by omega⟩).erase
            ⟨d - 3, by omega⟩).erase ⟨d - 4, by omega⟩,
            Real.log |F.eta n ⟨r.1, by omega⟩ k| = 0 := by
        simp only [add_assoc]
        rw [hsplit4, hsplit3, hsplit2, hsplit1]
        exact hsum_all
      dsimp [cLast3]
      linarith only [htot]
    · have hc_val : c.1 ≠ d - 4 := Fin.val_ne_of_ne hc
      simp [M3, M2, Matrix.updateCol_ne hc, badJMinor2, hc_val, etaLogSubmatrix_def]
  have hdet_neg : M3.det = -(F.etaLogSubmatrix n (d - 3) (by omega)).det := by
    have hsmul :
        (fun r ↦ (-1 : ℝ) * (F.etaLogSubmatrix n (d - 3) (by omega)) r cLast3) =
        (-1 : ℝ) • fun r ↦ (F.etaLogSubmatrix n (d - 3) (by omega)) r cLast3 := rfl
    have hself : (F.etaLogSubmatrix n (d - 3) (by omega)).updateCol cLast3
        (fun r ↦ F.etaLogSubmatrix n (d - 3) (by omega) r cLast3) =
        F.etaLogSubmatrix n (d - 3) (by omega) := Matrix.updateCol_eq_self _ _
    rw [hM3_eq, hsmul, Matrix.det_updateCol_smul, hself]
    ring
  dsimp only
  rw [← hdet3, hdet_neg, abs_neg]

/-- The $(d - 3) \times (d - 3)$ determinant $|\det(\text{badJMinor2 } n)|$ has order
$\Theta(n^{d-4})$ (`main.tex` line 654). -/
theorem badJMinor2_det_isBigTheta :
    IsBigThetaSeq (fun n ↦ (F.badJMinor2 n).det) (fun n ↦ (n : ℝ) ^ (d - 4)) := by
  have hd := F.hd
  rcases Nat.eq_or_lt_of_le hd with hd4 | hd5
  · subst hd4
    have : Subsingleton (Fin (4 - 3)) :=
      ⟨fun a b ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩
    have hdet1 : ∀ n, (F.badJMinor2 n).det = 1 := by
      intro n
      rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, by omega⟩]
      simp [badJMinor2]
    refine ⟨⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩, ⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩⟩
    · dsimp only; rw [hdet1 n]; norm_num
    · dsimp only; rw [hdet1 n]; norm_num
  · let cLast3 : Fin (d - 3) := ⟨d - 4, by omega⟩
    let Mbase : ℕ → Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ := fun n ↦
      F.etaLogSubmatrix n (d - 3) (by omega)
    let s2 : ℕ → ℝ := fun n ↦
      Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩| +
      Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| +
      Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|
    obtain ⟨cs1, cs2, hcs1, hcs2, ns, hns⟩ := F.s2_abs_isBigTheta hd5
    obtain ⟨⟨cBaseO, hcBaseO, nBaseO, hnBaseO⟩, ⟨cBaseΩ, hcBaseΩ, nBaseΩ, hnBaseΩ⟩⟩ :=
      F.lem_etamatrixdet (by omega : 1 ≤ d - 3) (by omega)
    let M1 : ℕ → Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ := fun n ↦
      (F.badJMinor2 n).updateCol cLast3 (fun _ ↦ s2 n)
    have hM1_det : ∀ n, (M1 n).det = s2 n * (F.badJMinor2 n).det := by
      intro n
      dsimp [M1]
      have h1 : (fun _ : Fin (d - 3) ↦ s2 n) =
          s2 n • fun r ↦ (F.badJMinor2 n) r cLast3 := by
        ext r; simp [badJMinor2, cLast3]
      have hself : (F.badJMinor2 n).updateCol cLast3 (fun r ↦ (F.badJMinor2 n) r cLast3) =
          F.badJMinor2 n := Matrix.updateCol_eq_self _ _
      rw [h1, Matrix.det_updateCol_smul, hself]
    let vSum : ℕ → Fin (d - 3) → ℝ := fun n r ↦
      Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| +
      Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| +
      Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩|
    let M2 : ℕ → Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ := fun n ↦
      (F.badJMinor2 n).updateCol cLast3 (vSum n)
    have hM2_abs : ∀ n ≥ F.rootThreshold, |(M2 n).det| = |(Mbase n).det| := fun n hn_rt ↦
      F.badJMinor2_vSum_det_abs_eq hd5 hn_rt
    choose qAnte hq0 hq1 hAnte using fun r : Fin (d - 3) ↦
      F.log_abs_eta_ante_col_sub_zero_isBigO hd5 (r := ⟨r.1, by omega⟩) (by dsimp; omega)
    choose cAnte hcAnte nAnte hnAnte using hAnte
    have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
    have hpenCol_O : ∀ r : Fin (d - 3),
        IsBigOSeq
          (fun n ↦ Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
            Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)
          (fun n ↦ (F.anteRoot / F.topRoot) ^ n) := by
      intro r
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
      · refine ⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩
        have hidx : (⟨r.1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext hr0
        dsimp only
        rw [hidx, sub_self, abs_zero, one_mul]
        exact pow_nonneg (div_nonneg
          (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le) n
      · obtain ⟨c, hc, n₀, hn₀⟩ :=
          (F.log_abs_eta_penult_col_sub_zero_isBigTheta
            (i := ⟨r.1, by omega⟩) hr_pos (by dsimp; omega)).1
        have hγr_le : F.γ ⟨r.1, by omega⟩ ≤ F.anteRoot :=
          (F.γ_lt_of_lt_of_lt_sub_two (i := ⟨r.1, by omega⟩) (j := ⟨d - 3, by omega⟩)
            (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)).le
        refine ⟨c, hc, n₀, fun n hn ↦ (hn₀ n hn).trans ?_⟩
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (F.γ_nonneg _) hγ_pos.le)
            (div_le_div_of_nonneg_right hγr_le hγ_pos.le) n) hc.le
    have hlastCol_O : ∀ r : Fin (d - 3),
        IsBigOSeq
          (fun n ↦ Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
            Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|)
          (fun n ↦ (F.anteRoot / F.topRoot) ^ n) := by
      intro r
      obtain ⟨cR, hcR, nR, hnR⟩ :=
        F.log_abs_eta_last_sub_penult_col_isBigO ⟨r.1, by omega⟩ (by dsimp; omega)
      obtain ⟨c0, hc0, n0, hn0⟩ :=
        F.log_abs_eta_last_sub_penult_col_isBigO ⟨0, by omega⟩ (by dsimp; omega)
      obtain ⟨cP, hcP, nP, hnP⟩ := hpenCol_O r
      have hδ_le : |F.δLast| / F.topRoot ≤ F.anteRoot / F.topRoot :=
        div_le_div_of_nonneg_right F.abs_δLast_lt_γAnte.le hγ_pos.le
      have hδ_nn : 0 ≤ |F.δLast| / F.topRoot := div_nonneg (abs_nonneg _) hγ_pos.le
      refine ⟨cR + cP + c0, by positivity, max nR (max nP n0), fun n hn ↦ ?_⟩
      have h1 := hnR n (le_of_max_le_left hn); dsimp only at h1
      have h2 := hnP n (le_trans (le_max_left _ _) (le_of_max_le_right hn)); dsimp only at h2
      have h3 := hn0 n (le_trans (le_max_right _ _) (le_of_max_le_right hn)); dsimp only at h3
      have h1' : |Real.log (|F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩|) -
            Real.log (|F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩|)| ≤
          cR * (F.anteRoot / F.topRoot) ^ n :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_nn hδ_le n) hcR.le)
      have h3' : |Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|) -
            Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| ≤
          c0 * (F.anteRoot / F.topRoot) ^ n :=
        h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_nn hδ_le n) hc0.le)
      have hid : Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
            Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩| =
          ((Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
              Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩|) +
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
              Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)) -
            (Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩| -
              Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) := by ring
      dsimp only
      rw [hid]
      have t1 := abs_sub
        ((Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
            Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩|) +
          (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
            Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|))
        (Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩| -
          Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)
      have t2 := abs_add_le
        (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
          Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩|)
        (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
          Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)
      linarith [show (cR + cP + c0) * (F.anteRoot / F.topRoot) ^ n =
        cR * (F.anteRoot / F.topRoot) ^ n + cP * (F.anteRoot / F.topRoot) ^ n +
        c0 * (F.anteRoot / F.topRoot) ^ n by ring]
    choose cPen hcPen nPen hnPen using hpenCol_O
    choose cLast hcLast nLast hnLast using hlastCol_O
    have hne_p : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    choose cE hcE nE hnE using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
    have hne_d3 : Nonempty (Fin (d - 3)) := ⟨⟨0, by omega⟩⟩
    let B0 : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cE
    have hB0_pos : 0 < B0 := by
      obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
      have := hcE p; have := Finset.le_sup' cE hp; dsimp [B0]; linarith only [this, ‹0 < cE p›]
    let Ccol : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (d - 3) ↦
      cAnte r + cPen r + cLast r)
    have hCcol_pos : 0 < Ccol := by
      obtain ⟨r0, hr0⟩ := Finset.univ_nonempty (α := Fin (d - 3))
      have := hcAnte r0; have := hcPen r0; have := hcLast r0
      exact lt_of_lt_of_le (by positivity) (Finset.le_sup' _ hr0)
    have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
    have hante_lt_top : F.anteRoot < F.topRoot := by
      change F.γ ⟨d - 3, by omega⟩ < F.γ ⟨d - 1, by omega⟩
      rw [← F.γ_penult_eq_last]
      exact F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
    let qMax : ℝ := max (F.anteRoot / F.topRoot) (Finset.univ.sup' Finset.univ_nonempty qAnte)
    have hqMax0 : 0 ≤ qMax := le_max_of_le_left (div_nonneg
      (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le)
    have hqMax1 : qMax < 1 := by
      refine max_lt ((div_lt_one hγ_pos).mpr hante_lt_top) ?_
      rw [Finset.sup'_lt_iff]; intro r _; exact hq1 r
    let Cpert : ℝ := ((d - 3).factorial : ℝ) * B0 ^ (d - 4) * Ccol
    obtain ⟨nDec, hnDec⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < (cBaseΩ / 2) / Cpert by positivity) hqMax1
    let Nall : ℕ := max (max F.rootThreshold (max nBaseO nBaseΩ))
      (max (max (Finset.univ.sup nAnte) (max (Finset.univ.sup nPen) (Finset.univ.sup nLast)))
        (max (Finset.univ.sup nE) (max nDec 1)))
    have hM1_bounds : ∀ n ≥ Nall,
        (cBaseΩ / 2) * (n : ℝ) ^ (d - 3) ≤ |(M1 n).det| ∧
        |(M1 n).det| ≤ (cBaseO + cBaseΩ / 2) * (n : ℝ) ^ (d - 3) := by
      intro n hn
      have hL := le_of_max_le_left hn
      have hR := le_of_max_le_right hn
      have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) hL
      have hn_BO : nBaseO ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
      have hn_BΩ : nBaseΩ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
      have hn_A : Finset.univ.sup nAnte ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) hR)
      have hn_P : Finset.univ.sup nPen ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
      have hn_L : Finset.univ.sup nLast ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
      have hn_E : Finset.univ.sup nE ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) hR)
      have hn_Dec : nDec ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
      have hn_1 : 1 ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
      have hpert := abs_det_updateCol_sub_det_le (M1 n) cLast3 (vSum n)
        (mul_nonneg hCcol_pos.le (pow_nonneg hqMax0 n))
        (fun r col hcol ↦ by
          have hc_val : col.1 ≠ d - 4 := Fin.val_ne_of_ne hcol
          dsimp [M1]
          rw [Matrix.updateCol_ne hcol]
          simp only [badJMinor2, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hc_val)]
          let p : Fin d × Fin d := (⟨r.1, by omega⟩, ⟨col.1, by omega⟩)
          have h1 := hnE p n ((Finset.le_sup (Finset.mem_univ p)).trans hn_E)
          dsimp only at h1
          have hc_le : cE p ≤ B0 :=
            (Finset.le_sup' cE (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
          exact h1.trans (mul_le_mul_of_nonneg_right hc_le hn_pos.le))
        (fun r ↦ by
          have h1 := hnAnte r n ((Finset.le_sup (Finset.mem_univ r)).trans hn_A)
          have h2 := hnPen r n ((Finset.le_sup (Finset.mem_univ r)).trans hn_P)
          have h3 := hnLast r n ((Finset.le_sup (Finset.mem_univ r)).trans hn_L)
          dsimp only at h1 h2 h3
          dsimp [M1, vSum, s2]
          rw [Matrix.updateCol_self]
          have hdiff_id :
              (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| +
               Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| +
               Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩|) -
              (Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩| +
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| +
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|) =
              (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| -
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩|) +
              (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) +
              (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|) := by ring
          rw [hdiff_id]
          have hqA_pow : (qAnte r) ^ n ≤ qMax ^ n :=
            pow_le_pow_left₀ (hq0 r) (le_max_of_le_right
              (Finset.le_sup' qAnte (Finset.mem_univ r))) n
          have hqB_pow : (F.anteRoot / F.topRoot) ^ n ≤ qMax ^ n :=
            pow_le_pow_left₀ (div_nonneg (zero_le_one.trans
              F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le) (le_max_left _ _) n
          have hc_le : cAnte r + cPen r + cLast r ≤ Ccol :=
            Finset.le_sup' (fun r' : Fin (d - 3) ↦ cAnte r' + cPen r' + cLast r')
              (Finset.mem_univ r)
          have htri1 := abs_add_le
            ((Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| -
              Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩|) +
             (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
              Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|))
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|)
          have htri2 := abs_add_le
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩|)
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)
          calc |(Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 3, by omega⟩| -
                  Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 3, by omega⟩|) +
                (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
                  Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) +
                (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 1, by omega⟩| -
                  Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 1, by omega⟩|)|
              ≤ cAnte r * (qAnte r) ^ n + cPen r * (F.anteRoot / F.topRoot) ^ n +
                  cLast r * (F.anteRoot / F.topRoot) ^ n := by
                linarith only [htri1, htri2, h1, h2, h3]
            _ ≤ cAnte r * qMax ^ n + cPen r * qMax ^ n + cLast r * qMax ^ n := by
                gcongr
                · exact (hcAnte r).le
                · exact (hcPen r).le
                · exact (hcLast r).le
            _ = (cAnte r + cPen r + cLast r) * qMax ^ n := by ring
            _ ≤ Ccol * qMax ^ n := mul_le_mul_of_nonneg_right hc_le (pow_nonneg hqMax0 n))
      have hM1_upd : (M1 n).updateCol cLast3 (vSum n) = M2 n := by
        ext r col; dsimp [M1, M2]; simp [Matrix.updateCol_apply]; split_ifs <;> rfl
      rw [hM1_upd] at hpert
      have hd_sub : d - 3 - 1 = d - 4 := by omega
      rw [hd_sub, mul_pow] at hpert
      have hpow_le : qMax ^ n ≤ (cBaseΩ / 2) / Cpert :=
        (pow_le_pow_of_le_one hqMax0 hqMax1.le hn_Dec).trans hnDec.le
      have hnpow_le : (n : ℝ) ^ (d - 4) ≤ (n : ℝ) ^ (d - 3) :=
        pow_le_pow_right₀ hn_ge1 (by omega)
      have herr_le : |(M2 n).det - (M1 n).det| ≤ (cBaseΩ / 2) * (n : ℝ) ^ (d - 3) := by
        calc |(M2 n).det - (M1 n).det|
            ≤ ((d - 3).factorial : ℝ) * (B0 ^ (d - 4) * (n : ℝ) ^ (d - 4)) *
                (Ccol * qMax ^ n) := hpert
          _ = Cpert * qMax ^ n * (n : ℝ) ^ (d - 4) := by dsimp [Cpert]; ring
          _ ≤ Cpert * ((cBaseΩ / 2) / Cpert) * (n : ℝ) ^ (d - 3) := by gcongr
          _ = (cBaseΩ / 2) * (n : ℝ) ^ (d - 3) := by field_simp [show Cpert ≠ 0 by positivity]
      have hBO := hnBaseO n hn_BO; dsimp only at hBO
      have hBΩ := hnBaseΩ n hn_BΩ; dsimp only at hBΩ
      have t_hi := abs_sub_abs_le_abs_sub (M1 n).det (M2 n).det
      rw [abs_sub_comm (M1 n).det, hM2_abs n hn_rt] at t_hi
      have t_lo := abs_sub_abs_le_abs_sub (M2 n).det (M1 n).det
      rw [hM2_abs n hn_rt] at t_lo
      exact ⟨by linarith only [hBΩ, t_lo.trans herr_le],
        by linarith only [hBO, t_hi.trans herr_le]⟩
    let N0 : ℕ := max ns (max Nall 1)
    refine ⟨⟨(cBaseO + cBaseΩ / 2) / cs1, by positivity, N0, fun n hn ↦ ?_⟩,
      ⟨(cBaseΩ / 2) / cs2, by positivity, N0, fun n hn ↦ ?_⟩⟩
    · dsimp only
      have hn_ns : ns ≤ n := le_trans (le_max_left _ _) hn
      have hn_N : Nall ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
      have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
      obtain ⟨hs_lo, _⟩ := hns n hn_ns
      have hO := (hM1_bounds n hn_N).2; rw [hM1_det n, abs_mul] at hO
      have hpow_eq : (n : ℝ) ^ (d - 3) = (n : ℝ) ^ (d - 4) * (n : ℝ) := by
        rw [show d - 3 = (d - 4) + 1 by omega, pow_succ]
      rw [div_mul_eq_mul_div, le_div_iff₀ hcs1]
      refine le_of_mul_le_mul_right ?_ hn_pos
      calc |(F.badJMinor2 n).det| * cs1 * (n : ℝ)
          = (cs1 * (n : ℝ)) * |(F.badJMinor2 n).det| := by ring
        _ ≤ |s2 n| * |(F.badJMinor2 n).det| :=
            mul_le_mul_of_nonneg_right hs_lo (abs_nonneg _)
        _ ≤ (cBaseO + cBaseΩ / 2) * (n : ℝ) ^ (d - 3) := hO
        _ = (cBaseO + cBaseΩ / 2) * (n : ℝ) ^ (d - 4) * (n : ℝ) := by rw [hpow_eq]; ring
    · dsimp only
      have hn_ns : ns ≤ n := le_trans (le_max_left _ _) hn
      have hn_N : Nall ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
      have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
      obtain ⟨_, hs_hi⟩ := hns n hn_ns
      have hΩ := (hM1_bounds n hn_N).1; rw [hM1_det n, abs_mul] at hΩ
      have hpow_eq : (n : ℝ) ^ (d - 3) = (n : ℝ) ^ (d - 4) * (n : ℝ) := by
        rw [show d - 3 = (d - 4) + 1 by omega, pow_succ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hcs2]
      refine le_of_mul_le_mul_right ?_ hn_pos
      calc (cBaseΩ / 2) * (n : ℝ) ^ (d - 4) * (n : ℝ)
          = (cBaseΩ / 2) * (n : ℝ) ^ (d - 3) := by rw [hpow_eq]; ring
        _ ≤ |s2 n| * |(F.badJMinor2 n).det| := hΩ
        _ ≤ (cs2 * (n : ℝ)) * |(F.badJMinor2 n).det| :=
            mul_le_mul_of_nonneg_right hs_hi (abs_nonneg _)
        _ = |(F.badJMinor2 n).det| * cs2 * (n : ℝ) := by ring

/-- The $(d - 2) \times (d - 2)$ determinant $|\det(\text{badJMinor1 } n)|$ has order
$\Theta(n^{d-4} (\gamma_{d-3} / \gamma)^n)$ (`main.tex` line 663). -/
theorem badJMinor1_det_isBigTheta :
    IsBigThetaSeq (fun n ↦ (F.badJMinor1 n).det)
      (fun n ↦ (n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by
  have hd := F.hd
  let cLast2 : Fin (d - 2) := ⟨d - 3, by omega⟩
  let cAnte2 : Fin (d - 2) := ⟨d - 4, by omega⟩
  have hc_ne : cLast2 ≠ cAnte2 := by
    intro h; have := congrArg Fin.val h; dsimp [cLast2, cAnte2] at this; omega
  let α0 (n : ℕ) : ℝ := Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|
  let Mshift (n : ℕ) : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ :=
    (F.badJMinor1 n).updateCol cLast2
      (fun r ↦ F.badJMinor1 n r cLast2 + (-α0 n) * F.badJMinor1 n r cAnte2)
  have hMshift_det : ∀ n, (Mshift n).det = (F.badJMinor1 n).det := fun n ↦
    det_updateCol_add_smul (F.badJMinor1 n) hc_ne (-α0 n)
  let eIdx : Fin (d - 2) ≃ Fin ((d - 3) + 1) := finCongr (by omega)
  have heIdx_symm_val : ∀ x : Fin ((d - 3) + 1), (eIdx.symm x).1 = x.1 := fun _ ↦ rfl
  have hMshift_expand : ∀ n, (Mshift n).det =
      (∑ r : Fin (d - 3),
        (-1 : ℝ) ^ (r.1 + (d - 3)) *
          (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
           Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
          (((Mshift n).reindex eIdx eIdx).submatrix
            (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det) +
      (-1 : ℝ) ^ ((d - 3) + (d - 3)) *
        (Real.log |F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩| -
         Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
        (((Mshift n).reindex eIdx eIdx).submatrix
          (Fin.last (d - 3)).succAbove (Fin.last (d - 3)).succAbove).det := by
    intro n
    rw [← Matrix.det_reindex_self eIdx (Mshift n), Matrix.det_succ_column _ (Fin.last (d - 3)),
      Fin.sum_univ_castSucc]
    have hne34 : d - 3 ≠ d - 4 := by omega
    have hc_eq : eIdx.symm (Fin.last (d - 3)) = cLast2 := Fin.ext rfl
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_eq : eIdx.symm (Fin.castSucc r) = ⟨r.1, by omega⟩ := Fin.ext rfl
      have hent : ((Mshift n).reindex eIdx eIdx) (Fin.castSucc r) (Fin.last (d - 3)) =
          Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
          Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| := by
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, hr_eq, hc_eq]
        dsimp only [Mshift, badJMinor1, cLast2, cAnte2, α0]
        rw [Matrix.updateCol_self]
        simp only [Matrix.of_apply, ↓reduceIte, hne34]
        ring
      have hexp_eq : (Fin.castSucc r).1 + (Fin.last (d - 3)).1 = r.1 + (d - 3) := rfl
      rw [hexp_eq, hent]
    · have hr_last : eIdx.symm (Fin.last (d - 3)) = ⟨d - 3, by omega⟩ := Fin.ext rfl
      have hent_last : ((Mshift n).reindex eIdx eIdx) (Fin.last (d - 3)) (Fin.last (d - 3)) =
          Real.log |F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩| -
          Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩| := by
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, hr_last]
        dsimp only [Mshift, badJMinor1, cLast2, cAnte2, α0]
        rw [Matrix.updateCol_self]
        dsimp only [Matrix.of_apply]
        simp only [↓reduceIte, hne34]
        ring
      have hexp_last : (Fin.last (d - 3)).1 + (Fin.last (d - 3)).1 = (d - 3) + (d - 3) := rfl
      rw [hexp_last, hent_last]
  have hmain_sub : ∀ n,
      ((Mshift n).reindex eIdx eIdx).submatrix
        (Fin.last (d - 3)).succAbove (Fin.last (d - 3)).succAbove =
      F.badJMinor2 n := by
    intro n
    ext r c
    have hr_sub : eIdx.symm ((Fin.last (d - 3)).succAbove r) = ⟨r.1, by omega⟩ := by
      ext; simp only [heIdx_symm_val, Fin.succAbove_last, Fin.val_castSucc]
    have hc_sub : eIdx.symm ((Fin.last (d - 3)).succAbove c) = ⟨c.1, by omega⟩ := by
      ext; simp only [heIdx_symm_val, Fin.succAbove_last, Fin.val_castSucc]
    have hc_ne2 : (⟨c.1, by omega⟩ : Fin (d - 2)) ≠ cLast2 := by
      intro h; have := congrArg Fin.val h; dsimp [cLast2] at this; have := c.2; omega
    have hc_ne3 : c.1 ≠ d - 3 := by have := c.2; omega
    dsimp only [Matrix.submatrix_apply, Matrix.reindex_apply, Mshift, badJMinor1, badJMinor2]
    rw [hr_sub, hc_sub, Matrix.updateCol_ne hc_ne2]
    simp only [Matrix.of_apply, hc_ne3, ↓reduceIte]
  have hminor_O : ∀ r : Fin (d - 3),
      ∃ Cmin > 0, ∃ nMin : ℕ, ∀ n ≥ nMin,
        |(((Mshift n).reindex eIdx eIdx).submatrix
          (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det| ≤
          Cmin * (n : ℝ) ^ (d - 4) := by
    intro r
    have hne_p : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    choose cE hcE nE hnE using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
    let B0 : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cE
    have hB0_pos : 0 < B0 := by
      obtain ⟨p, hp⟩ := Finset.univ_nonempty (α := Fin d × Fin d)
      have := hcE p; have := Finset.le_sup' cE hp; dsimp [B0]; linarith only [this, ‹0 < cE p›]
    refine ⟨((d - 3).factorial : ℝ) * B0 ^ (d - 4), by positivity,
      max (Finset.univ.sup nE) 1, fun n hn ↦ ?_⟩
    have hn_E : Finset.univ.sup nE ≤ n := le_of_max_le_left hn
    have hn_1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    let cOne : Fin (d - 3) := ⟨d - 4, by omega⟩
    have hcOne_col : ∀ m : Fin (d - 3),
        (((Mshift n).reindex eIdx eIdx).submatrix
          (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove) m cOne = 1 := by
      intro m
      have hc_sub : eIdx.symm ((Fin.last (d - 3)).succAbove cOne) = cAnte2 := by
        ext; simp only [heIdx_symm_val, Fin.succAbove_last, Fin.val_castSucc, cOne, cAnte2]
      dsimp only [Matrix.submatrix_apply, Matrix.reindex_apply, Mshift, badJMinor1]
      rw [hc_sub, Matrix.updateCol_ne hc_ne.symm]
      simp only [Matrix.of_apply, cAnte2, ↓reduceIte]
    let Msub : Matrix (Fin (d - 3)) (Fin (d - 3)) ℝ :=
      ((Mshift n).reindex eIdx eIdx).submatrix
        (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove
    have hMsub_upd : Msub.updateCol cOne (fun _ ↦ 1) = Msub := by
      ext m col
      by_cases hc : col = cOne
      · dsimp only [Msub]; rw [hc, Matrix.updateCol_self, hcOne_col]
      · simp [Matrix.updateCol_ne hc]
    have hbound := abs_det_updateCol_bound Msub cOne (fun _ ↦ 1) zero_le_one
      (fun m col hcol ↦ by
        have hc_ne_val : (eIdx.symm ((Fin.last (d - 3)).succAbove col)).1 ≠ d - 4 := by
          simp only [heIdx_symm_val, Fin.succAbove_last, Fin.val_castSucc]
          intro h; apply hcol; ext; exact h
        have hc_ne_last : eIdx.symm ((Fin.last (d - 3)).succAbove col) ≠ cLast2 := by
          intro h; have hv := congrArg Fin.val h
          simp only [heIdx_symm_val, Fin.succAbove_last, Fin.val_castSucc, cLast2] at hv
          have := col.2; omega
        have hc_ne_pen_val : (eIdx.symm ((Fin.last (d - 3)).succAbove col)).1 ≠ d - 3 :=
          Fin.val_ne_of_ne hc_ne_last
        dsimp only [Msub, Matrix.submatrix_apply, Matrix.reindex_apply, Mshift, badJMinor1]
        rw [Matrix.updateCol_ne hc_ne_last]
        simp only [Matrix.of_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc_ne_val),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc_ne_pen_val)]
        let p : Fin d × Fin d :=
          (⟨(eIdx.symm ((Fin.castSucc r).succAbove m)).1, by omega⟩,
           ⟨(eIdx.symm ((Fin.last (d - 3)).succAbove col)).1, by omega⟩)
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
    have hd_sub : d - 3 - 1 = d - 4 := by omega
    rw [hd_sub, mul_pow] at hbound
    have hsub_eq : (((Mshift n).reindex eIdx eIdx).submatrix
        (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det = Msub.det := rfl
    rw [hsub_eq]
    exact hbound.trans_eq (by ring)
  -- Combine the main term `r = d - 3` (`Θ(n^{d-4} (γ_{d-3}/γ)^n)`) and earlier rows `r < d - 3`
  obtain ⟨⟨cM2O, hcM2O, nM2O, hnM2O⟩, ⟨cM2Ω, hcM2Ω, nM2Ω, hnM2Ω⟩⟩ :=
    F.badJMinor2_det_isBigTheta
  obtain ⟨⟨cMainO, hcMainO, nMainO, hnMainO⟩, ⟨cMainΩ, hcMainΩ, nMainΩ, hnMainΩ⟩⟩ :=
    F.log_abs_eta_penult_col_sub_zero_isBigTheta (i := ⟨d - 3, by omega⟩) (by dsimp; omega)
      (by dsimp; omega)
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hrB_nn : 0 ≤ F.anteRoot / F.topRoot :=
    div_nonneg (zero_le_one.trans F.one_le_anteRoot_and_one_lt_topRoot.1) hγ_pos.le
  rcases Nat.eq_or_lt_of_le hd with hd4 | hd5
  · subst hd4
    have hsum0 : ∀ n,
        (∑ r : Fin (4 - 3),
          (-1 : ℝ) ^ (r.1 + (4 - 3)) *
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨4 - 2, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨4 - 2, by omega⟩|) *
            (((Mshift n).reindex eIdx eIdx).submatrix
              (Fin.castSucc r).succAbove (Fin.last (4 - 3)).succAbove).det) = 0 := by
      intro n; rw [Fin.sum_univ_one]; simp
    have h44 : (4 - 4 : ℕ) = 0 := rfl
    refine ⟨⟨cMainO * cM2O, by positivity, max nMainO nM2O, fun n hn ↦ ?_⟩,
      ⟨cMainΩ * cM2Ω, by positivity, max nMainΩ nM2Ω, fun n hn ↦ ?_⟩⟩
    · dsimp only
      rw [← hMshift_det n, hMshift_expand n, hsum0 n, zero_add, hmain_sub n]
      have h1 := hnMainO n (le_of_max_le_left hn); dsimp only at h1
      have h2 := hnM2O n (le_of_max_le_right hn); dsimp only at h2
      rw [h44, pow_zero, mul_one] at h2
      rw [h44, pow_zero, one_mul]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |Real.log (|F.eta n ⟨4 - 3, by omega⟩ ⟨4 - 2, by omega⟩|) -
              Real.log (|F.eta n ⟨0, by omega⟩ ⟨4 - 2, by omega⟩|)| * |(F.badJMinor2 n).det|
          ≤ (cMainO * (F.anteRoot / F.topRoot) ^ n) * cM2O :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hcMainO.le (pow_nonneg hrB_nn n))
        _ = cMainO * cM2O * (F.anteRoot / F.topRoot) ^ n := by ring
    · dsimp only
      rw [← hMshift_det n, hMshift_expand n, hsum0 n, zero_add, hmain_sub n]
      have h1 := hnMainΩ n (le_of_max_le_left hn); dsimp only at h1
      have h2 := hnM2Ω n (le_of_max_le_right hn); dsimp only at h2
      rw [h44, pow_zero, mul_one] at h2
      rw [h44, pow_zero, one_mul]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc cMainΩ * cM2Ω * (F.anteRoot / F.topRoot) ^ n
          = (cMainΩ * (F.anteRoot / F.topRoot) ^ n) * cM2Ω := by ring
        _ ≤ |Real.log (|F.eta n ⟨4 - 3, by omega⟩ ⟨4 - 2, by omega⟩|) -
              Real.log (|F.eta n ⟨0, by omega⟩ ⟨4 - 2, by omega⟩|)| * |(F.badJMinor2 n).det| :=
            mul_le_mul h1 h2 hcM2Ω.le (abs_nonneg _)
  · choose cMin hcMin nMin hnMin using hminor_O
    have hne_d3 : (Finset.univ : Finset (Fin (d - 3))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hrow_O : ∀ r : Fin (d - 3),
        IsBigOSeq
          (fun n ↦ Real.log |F.eta n ⟨r.1, by have := r.2; omega⟩ ⟨d - 2, by omega⟩| -
            Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)
          (fun n ↦ (F.γ ⟨r.1, by have := r.2; omega⟩ / F.topRoot) ^ n) := by
      intro r
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
      · refine ⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩
        have hidx : (⟨r.1, by have := r.2; omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext hr0
        dsimp only
        rw [hidx, sub_self, abs_zero, one_mul]
        exact pow_nonneg (div_nonneg (F.γ_nonneg _) hγ_pos.le) n
      · exact (F.log_abs_eta_penult_col_sub_zero_isBigTheta
          (i := ⟨r.1, by have := r.2; omega⟩) hr_pos (by have := r.2; dsimp only; omega)).1
    choose cRow hcRow nRow hnRow using hrow_O
    let CminMax : ℝ := Finset.univ.sup' hne_d3 cMin
    let CrowMax : ℝ := Finset.univ.sup' hne_d3 cRow
    have hCmin_pos : 0 < CminMax := by
      obtain ⟨r0, hr0⟩ := hne_d3
      exact lt_of_lt_of_le (hcMin r0) (Finset.le_sup' cMin hr0)
    have hCrow_pos : 0 < CrowMax := by
      obtain ⟨r0, hr0⟩ := hne_d3
      exact lt_of_lt_of_le (hcRow r0) (Finset.le_sup' cRow hr0)
    let rPrev : ℝ := F.γ ⟨d - 4, by omega⟩ / F.topRoot
    have hrPrev_nn : 0 ≤ rPrev := div_nonneg (F.γ_nonneg _) hγ_pos.le
    have hrPrev_lt : rPrev < F.anteRoot / F.topRoot :=
      div_lt_div_of_pos_right
        (F.γ_lt_of_lt_of_lt_sub_two (i := ⟨d - 4, by omega⟩) (j := ⟨d - 3, by omega⟩)
          (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)) hγ_pos
    have hd3_pos : (0 : ℝ) < ((d - 3 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < d - 3 by omega)
    let Cerr : ℝ := ((d - 3 : ℕ) : ℝ) * CrowMax * CminMax
    have hCerr_pos : 0 < Cerr := by positivity
    obtain ⟨nErr, hnErr⟩ := isLittleOSeq_pow_of_lt hrPrev_nn hrPrev_lt
      ((cMainΩ * cM2Ω / 2) / Cerr) (by positivity)
    let Nall : ℕ := max (max (max nM2O nM2Ω) (max nMainO nMainΩ))
      (max (max (Finset.univ.sup nMin) (Finset.univ.sup nRow)) (max nErr 1))
    have hbounds : ∀ n ≥ Nall,
        (cMainΩ * cM2Ω / 2) * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) ≤
          |(F.badJMinor1 n).det| ∧
        |(F.badJMinor1 n).det| ≤
          (cMainO * cM2O + cMainΩ * cM2Ω / 2) *
            ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by
      intro n hn
      have hL := le_of_max_le_left hn
      have hR := le_of_max_le_right hn
      have hn_2O : nM2O ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
      have hn_2Ω : nM2Ω ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
      have hn_MO : nMainO ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
      have hn_MΩ : nMainΩ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
      have hn_Min : Finset.univ.sup nMin ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) hR)
      have hn_Row : Finset.univ.sup nRow ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) hR)
      have hn_Err : nErr ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
      have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
      rw [← hMshift_det n, hMshift_expand n, hmain_sub n]
      have hmain_abs :
          |(-1 : ℝ) ^ ((d - 3) + (d - 3)) *
            (Real.log |F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
            (F.badJMinor2 n).det| =
          |Real.log (|F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩|) -
            Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| * |(F.badJMinor2 n).det| := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hMO := hnMainO n hn_MO; dsimp only at hMO
      have hMΩ := hnMainΩ n hn_MΩ; dsimp only at hMΩ
      have h2O := hnM2O n hn_2O; dsimp only at h2O
      have h2Ω := hnM2Ω n hn_2Ω; dsimp only at h2Ω
      have herr_sum :
          |∑ r : Fin (d - 3),
            (-1 : ℝ) ^ (r.1 + (d - 3)) *
              (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
              (((Mshift n).reindex eIdx eIdx).submatrix
                (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det| ≤
            (cMainΩ * cM2Ω / 2) * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by
        have hterm : ∀ r ∈ (Finset.univ : Finset (Fin (d - 3))),
            |(-1 : ℝ) ^ (r.1 + (d - 3)) *
              (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
               Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
              (((Mshift n).reindex eIdx eIdx).submatrix
                (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det| ≤
            CrowMax * CminMax * ((n : ℝ) ^ (d - 4) * rPrev ^ n) := by
          intro r hr
          have hr_lt : r.1 < d - 3 := r.2
          have h1 := hnRow r n ((Finset.le_sup (Finset.mem_univ r)).trans hn_Row); dsimp only at h1
          have h2 := hnMin r n ((Finset.le_sup (Finset.mem_univ r)).trans hn_Min)
          have hγr_le : F.γ ⟨r.1, by omega⟩ ≤ F.γ ⟨d - 4, by omega⟩ := by
            rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hr_lt) with hlt | heq
            · exact (F.γ_lt_of_lt_of_lt_sub_two (i := ⟨r.1, by omega⟩) (j := ⟨d - 4, by omega⟩)
                (Fin.lt_def.mpr hlt) (by dsimp; omega)).le
            · have heq' : (⟨r.1, by omega⟩ : Fin d) = ⟨d - 4, by omega⟩ := Fin.ext heq
              rw [heq']
          have hr_nn : 0 ≤ (F.γ ⟨r.1, by omega⟩ / F.topRoot) ^ n :=
            pow_nonneg (div_nonneg (F.γ_nonneg _) hγ_pos.le) n
          have hr_pow : (F.γ ⟨r.1, by omega⟩ / F.topRoot) ^ n ≤ rPrev ^ n :=
            pow_le_pow_left₀ (div_nonneg (F.γ_nonneg _) hγ_pos.le)
              (div_le_div_of_nonneg_right hγr_le hγ_pos.le) n
          have hcR : cRow r ≤ CrowMax := Finset.le_sup' cRow hr
          have hcM : cMin r ≤ CminMax := Finset.le_sup' cMin hr
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc |Real.log (|F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩|) -
                  Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| *
                |(((Mshift n).reindex eIdx eIdx).submatrix
                  (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det|
              ≤ (cRow r * (F.γ ⟨r.1, by omega⟩ / F.topRoot) ^ n) *
                  (cMin r * (n : ℝ) ^ (d - 4)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (hcRow r).le hr_nn)
            _ ≤ (CrowMax * rPrev ^ n) * (CminMax * (n : ℝ) ^ (d - 4)) :=
                mul_le_mul
                  (mul_le_mul hcR hr_pow hr_nn hCrow_pos.le)
                  (mul_le_mul_of_nonneg_right hcM (pow_nonneg hn_pos.le _))
                  (mul_nonneg (hcMin r).le (pow_nonneg hn_pos.le _))
                  (mul_nonneg hCrow_pos.le (pow_nonneg hrPrev_nn n))
            _ = CrowMax * CminMax * ((n : ℝ) ^ (d - 4) * rPrev ^ n) := by ring
        have hdec := hnErr n hn_Err; dsimp only at hdec
        rw [abs_of_nonneg (pow_nonneg hrPrev_nn n),
          abs_of_nonneg (pow_nonneg hrB_nn n)] at hdec
        calc |∑ r : Fin (d - 3),
                (-1 : ℝ) ^ (r.1 + (d - 3)) *
                  (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
                   Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
                  (((Mshift n).reindex eIdx eIdx).submatrix
                    (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det|
            ≤ ∑ r : Fin (d - 3), |(-1 : ℝ) ^ (r.1 + (d - 3)) *
                (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
                 Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
                (((Mshift n).reindex eIdx eIdx).submatrix
                  (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin (d - 3), CrowMax * CminMax * ((n : ℝ) ^ (d - 4) * rPrev ^ n) :=
              Finset.sum_le_sum hterm
          _ = Cerr * (n : ℝ) ^ (d - 4) * rPrev ^ n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [Cerr]; ring
          _ ≤ Cerr * (n : ℝ) ^ (d - 4) *
                (((cMainΩ * cM2Ω / 2) / Cerr) * (F.anteRoot / F.topRoot) ^ n) := by gcongr
          _ = (cMainΩ * cM2Ω / 2) * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by
              calc Cerr * (n : ℝ) ^ (d - 4) *
                    (((cMainΩ * cM2Ω / 2) / Cerr) * (F.anteRoot / F.topRoot) ^ n)
                  = (Cerr * ((cMainΩ * cM2Ω / 2) / Cerr)) *
                      ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by ring
                _ = (cMainΩ * cM2Ω / 2) *
                      ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by
                    rw [mul_div_cancel₀ _ hCerr_pos.ne']
      have htri_lo := abs_sub_abs_le_abs_sub
        ((-1 : ℝ) ^ ((d - 3) + (d - 3)) *
          (Real.log |F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩| -
           Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
          (F.badJMinor2 n).det)
        (-(∑ r : Fin (d - 3),
          (-1 : ℝ) ^ (r.1 + (d - 3)) *
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
            (((Mshift n).reindex eIdx eIdx).submatrix
              (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det))
      rw [sub_neg_eq_add, add_comm, abs_neg, hmain_abs] at htri_lo
      conv_rhs at htri_lo => rw [add_comm]
      have htri_hi := abs_add_le
        (∑ r : Fin (d - 3),
          (-1 : ℝ) ^ (r.1 + (d - 3)) *
            (Real.log |F.eta n ⟨r.1, by omega⟩ ⟨d - 2, by omega⟩| -
             Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
            (((Mshift n).reindex eIdx eIdx).submatrix
              (Fin.castSucc r).succAbove (Fin.last (d - 3)).succAbove).det)
        ((-1 : ℝ) ^ ((d - 3) + (d - 3)) *
          (Real.log |F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩| -
           Real.log |F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|) *
          (F.badJMinor2 n).det)
      rw [hmain_abs] at htri_hi
      have hmain_ge : cMainΩ * cM2Ω * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) ≤
          |Real.log (|F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩|) -
            Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| * |(F.badJMinor2 n).det| := by
        calc cMainΩ * cM2Ω * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n)
            = (cMainΩ * (F.anteRoot / F.topRoot) ^ n) * (cM2Ω * (n : ℝ) ^ (d - 4)) := by ring
          _ ≤ |Real.log (|F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩|) -
                Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| * |(F.badJMinor2 n).det| :=
              mul_le_mul hMΩ h2Ω (mul_nonneg hcM2Ω.le (pow_nonneg hn_pos.le _)) (abs_nonneg _)
      have hmain_le :
          |Real.log (|F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩|) -
            Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| * |(F.badJMinor2 n).det| ≤
          cMainO * cM2O * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by
        calc |Real.log (|F.eta n ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩|) -
                Real.log (|F.eta n ⟨0, by omega⟩ ⟨d - 2, by omega⟩|)| * |(F.badJMinor2 n).det|
            ≤ (cMainO * (F.anteRoot / F.topRoot) ^ n) * (cM2O * (n : ℝ) ^ (d - 4)) :=
              mul_le_mul hMO h2O (abs_nonneg _)
                (mul_nonneg hcMainO.le (pow_nonneg (div_nonneg (F.γ_nonneg _) hγ_pos.le) n))
          _ = cMainO * cM2O * ((n : ℝ) ^ (d - 4) * (F.anteRoot / F.topRoot) ^ n) := by ring
      exact ⟨by linarith only [htri_lo, herr_sum, hmain_ge],
        by linarith only [htri_hi, herr_sum, hmain_le]⟩
    refine ⟨⟨cMainO * cM2O + cMainΩ * cM2Ω / 2, by positivity, Nall, fun n hn ↦ (hbounds n hn).2⟩,
      ⟨cMainΩ * cM2Ω / 2, by positivity, Nall, fun n hn ↦ (hbounds n hn).1⟩⟩

end SplitRecurrenceFamily
end Papers.arxiv_2406_01111
