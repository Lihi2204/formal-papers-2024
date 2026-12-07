module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.GECPLDU

/-!
# GECP Growth Factor and Volume Lower Bound (`arXiv:2405.04330`)

Formalizes the GECP growth factor `gecpGrowth` (`ρ_p`, with `1 ≤ gecpGrowth p ≤ 2^(p - 1)`) and
the repaired GECP pivot volume lower bound (`lem:GECPvolume`) from Section 5.1 of Anil Damle,
Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"*
(`arXiv:2405.04330`).

## Formalization Notes

In Section 5.1 (`lem:GECPvolume`), the displayed inequality omits the exponent `k` on the factor
`(4^{k+1}(k + ρ_{k+1})√((m - k)(n - k)))^k` and implicitly assumes `k < min m n`. This module
proves the repaired bound with the missing exponent `k`; a concrete counterexample to the literal
exponent-1 bound is formalized in `Papers.arxiv_2405_04330.GECPComplexity`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### GECP Growth Factor (`ρ_p`) and Repaired Volume Bound (`lem:GECPvolume`) -/

section GECPGrowthAndVolume

/-- **GECP growth factor `ρ_p`** (`lem:GECPvolume`, Wilkinson 1961): supremum over all
`q ≤ p`, `s < q`, nonzero `q × q` matrices `B`, and `s`-step GECP factorizations `G` of
`‖S_s‖_max / ‖B‖_max`. Satisfies `1 ≤ gecpGrowth p ≤ 2^(p - 1)` for `1 ≤ p`. -/
@[expose]
noncomputable def gecpGrowth (p : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (q s : ℕ) (_ : q ≤ p) (_ : s < q) (B : Matrix (Fin q) (Fin q) ℝ)
    (G : PartialLU B s), B ≠ 0 ∧ IsGECPPivot G ∧
      r = Matrix.entryMaxNorm G.schur / Matrix.entryMaxNorm B}

private lemma entryMaxNorm_pos_of_ne_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B ≠ 0) : 0 < Matrix.entryMaxNorm B := by
  refine lt_of_le_of_ne (Matrix.entryMaxNorm_nonneg B) fun h0 ↦ hB ?_
  ext i j
  have hle := Matrix.abs_entry_le_entryMaxNorm B i j
  rw [← h0] at hle
  exact abs_nonpos_iff.mp hle

private lemma entryMaxNorm_gecp_schur_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {F : PartialLU A k} (hG : IsGECPPivot F) (r : ℕ) (hr : r ≤ k) :
    Matrix.entryMaxNorm (hG.prefixLU hr).schur ≤ (2 : ℝ) ^ r * Matrix.entryMaxNorm F.permuted := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, Matrix.entryMaxNorm_le_iff]
    refine ⟨Matrix.entryMaxNorm_nonneg _, fun i j ↦ ?_⟩
    rw [partialLU_schur_apply_zero]
    exact Matrix.abs_entry_le_entryMaxNorm _ _ _
  | succ r ih =>
    have hrk : r ≤ k := Nat.le_of_succ_le hr
    have hrm : r < m := lt_of_lt_of_le hr F.hk_m
    have hrn : r < n := lt_of_lt_of_le hr F.hk_n
    have hih := ih hrk
    obtain ⟨hpiv_ne, hstep⟩ := schur_step_eq hG hr
    rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨mul_nonneg (pow_nonneg zero_le_two _) (Matrix.entryMaxNorm_nonneg _), fun a b ↦ ?_⟩
    rw [hstep a b]
    have htri : |(hG.prefixLU hrk).schur ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ -
        ((hG.prefixLU hrk).schur ⟨a.1 + 1, by omega⟩ ⟨0, by omega⟩ /
          (hG.prefixLU hrk).schur ⟨0, by omega⟩ ⟨0, by omega⟩) *
          (hG.prefixLU hrk).schur ⟨0, by omega⟩ ⟨b.1 + 1, by omega⟩| ≤
        2 * Matrix.entryMaxNorm (hG.prefixLU hrk).schur := by
      have hpiv := hG.hpivot r hr ⟨a.1 + 1, by omega⟩ ⟨0, by omega⟩
      have hdiv : |(hG.prefixLU hrk).schur ⟨a.1 + 1, by omega⟩ ⟨0, by omega⟩ /
          (hG.prefixLU hrk).schur ⟨0, by omega⟩ ⟨0, by omega⟩| ≤ 1 := by
        rw [abs_div]
        exact (div_le_one (abs_pos.mpr hpiv_ne)).mpr hpiv
      have h1 := Matrix.abs_entry_le_entryMaxNorm (hG.prefixLU hrk).schur
        ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
      have h2 := Matrix.abs_entry_le_entryMaxNorm (hG.prefixLU hrk).schur
        ⟨0, by omega⟩ ⟨b.1 + 1, by omega⟩
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hm := mul_le_mul hdiv h2 (abs_nonneg _) zero_le_one
      linarith
    refine htri.trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hih zero_le_two

theorem gecpGrowth_bddAbove (p : ℕ) :
    BddAbove {r : ℝ | ∃ (q s : ℕ) (_ : q ≤ p) (_ : s < q) (B : Matrix (Fin q) (Fin q) ℝ)
      (G : PartialLU B s), B ≠ 0 ∧ IsGECPPivot G ∧
        r = Matrix.entryMaxNorm G.schur / Matrix.entryMaxNorm B} := by
  refine ⟨(2 : ℝ) ^ (p - 1), ?_⟩
  rintro _ ⟨q, s, hqp, hsq, B, G, hB, hG, rfl⟩
  have hBpos : 0 < Matrix.entryMaxNorm B := entryMaxNorm_pos_of_ne_zero hB
  have hsch := entryMaxNorm_gecp_schur_le hG s le_rfl
  have hperm_norm : Matrix.entryMaxNorm G.permuted = Matrix.entryMaxNorm B := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.entryMaxNorm_le_iff]
      refine ⟨Matrix.entryMaxNorm_nonneg _, fun i j ↦ ?_⟩
      rw [PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
      exact Matrix.abs_entry_le_entryMaxNorm _ _ _
    · rw [Matrix.entryMaxNorm_le_iff]
      refine ⟨Matrix.entryMaxNorm_nonneg _, fun i j ↦ ?_⟩
      have hinv := permMatrix_mul_mul_permMatrix_apply G.rowPerm G.colPerm B
        (G.rowPerm.symm i) (G.colPerm j)
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hinv
      rw [← hinv]
      exact Matrix.abs_entry_le_entryMaxNorm _ _ _
  rw [hperm_norm] at hsch
  have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (p - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact (div_le_iff₀ hBpos).mpr (hsch.trans (mul_le_mul_of_nonneg_right hpow hBpos.le))

theorem one_le_gecpGrowth {p : ℕ} (hp : 1 ≤ p) : 1 ≤ gecpGrowth p := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hB : B ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [B] at this
  have hdet : IsUnit (((1 : Equiv.Perm (Fin 1)).permMatrix ℝ * B *
      (1 : Equiv.Perm (Fin 1)).permMatrix ℝ).submatrix
      (headEmb (Nat.zero_le 1)) (headEmb (Nat.zero_le 1))).det := by
    rw [Matrix.det_isEmpty]; exact isUnit_one
  let G : PartialLU B 0 := ⟨Nat.zero_le 1, Nat.zero_le 1, 1, 1, hdet⟩
  have hG : IsGECPPivot G :=
    ⟨fun r hr ↦ by
      have : r = 0 := Nat.le_zero.mp hr
      subst this; rw [Matrix.det_isEmpty]; exact isUnit_one,
     fun r hr ↦ False.elim (Nat.not_lt_zero r hr)⟩
  have hmaxB : Matrix.entryMaxNorm B = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.entryMaxNorm_le_iff]; exact ⟨zero_le_one, fun i j ↦ by
        fin_cases i; fin_cases j; simp [B]⟩
    · simpa [B] using Matrix.abs_entry_le_entryMaxNorm B 0 0
  have hmaxG : Matrix.entryMaxNorm G.schur = 1 := by
    have hGsch : G.schur = B := by
      ext i j; fin_cases i; fin_cases j
      rw [partialLU_schur_apply_zero, PartialLU.permuted_def, Matrix.permMatrix_one,
        Matrix.one_mul, Matrix.mul_one]
    rw [hGsch, hmaxB]
  refine le_csSup (gecpGrowth_bddAbove p) ⟨1, 0, hp, zero_lt_one, B, G, hB, hG, ?_⟩
  rw [hmaxG, hmaxB, div_one]

theorem gecpGrowth_le_two_pow {p : ℕ} (hp : 1 ≤ p) : gecpGrowth p ≤ (2 : ℝ) ^ (p - 1) := by
  refine csSup_le ?_ (gecpGrowth_bddAbove p |> fun _ ↦ ?_)
  · let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    have hB : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 0) 0
    have hdet : IsUnit (((1 : Equiv.Perm (Fin 1)).permMatrix ℝ * B *
        (1 : Equiv.Perm (Fin 1)).permMatrix ℝ).submatrix
        (headEmb (Nat.zero_le 1)) (headEmb (Nat.zero_le 1))).det := by
      rw [Matrix.det_isEmpty]; exact isUnit_one
    let G : PartialLU B 0 := ⟨Nat.zero_le 1, Nat.zero_le 1, 1, 1, hdet⟩
    refine ⟨1, 1, 0, hp, zero_lt_one, B, G, hB,
      ⟨fun r hr ↦ by obtain rfl := Nat.le_zero.mp hr; rw [Matrix.det_isEmpty]; exact isUnit_one,
       fun r hr ↦ False.elim (Nat.not_lt_zero r hr)⟩, ?_⟩
    have h1 : Matrix.entryMaxNorm B = 1 := by
      refine le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun i j ↦ by
        fin_cases i; fin_cases j; simp [B]⟩)
        (by simpa [B] using Matrix.abs_entry_le_entryMaxNorm B 0 0)
    have hG1 : G.schur = 1 := by
      ext i j; fin_cases i; fin_cases j
      rw [partialLU_schur_apply_zero, PartialLU.permuted_def, Matrix.permMatrix_one,
        Matrix.one_mul, Matrix.mul_one]
    rw [hG1, h1, div_one]
  · rintro r ⟨q, s, hqp, hsq, B, G, hB, hG, rfl⟩
    have hBpos : 0 < Matrix.entryMaxNorm B := entryMaxNorm_pos_of_ne_zero hB
    have hsch := entryMaxNorm_gecp_schur_le hG s le_rfl
    have hperm_norm : Matrix.entryMaxNorm G.permuted = Matrix.entryMaxNorm B := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.entryMaxNorm_le_iff]
        refine ⟨Matrix.entryMaxNorm_nonneg _, fun i j ↦ ?_⟩
        rw [PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
        exact Matrix.abs_entry_le_entryMaxNorm _ _ _
      · rw [Matrix.entryMaxNorm_le_iff]
        refine ⟨Matrix.entryMaxNorm_nonneg _, fun i j ↦ ?_⟩
        have hinv := permMatrix_mul_mul_permMatrix_apply G.rowPerm G.colPerm B
          (G.rowPerm.symm i) (G.colPerm j)
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hinv
        rw [← hinv]
        exact Matrix.abs_entry_le_entryMaxNorm _ _ _
    rw [hperm_norm] at hsch
    have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (p - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (div_le_iff₀ hBpos).mpr (hsch.trans (mul_le_mul_of_nonneg_right hpow hBpos.le))

private lemma prefixLU_schur_eq_of_eq {m n k r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {F : PartialLU A k} (hG : IsGECPPivot F) (hr : r = k)
    (a : Fin (m - r)) (b : Fin (n - r)) :
    (hG.prefixLU hr.le).schur a b = F.schur ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
  subst hr
  rfl

private def gecpSubEmb (p s' q tailIdx : ℕ) (hs : s' ≤ p) (hq : q = s' + 1)
    (ht : tailIdx < p) (hle : s' ≤ tailIdx) : Fin q ↪ Fin p where
  toFun a := if h : a.1 < s' then ⟨a.1, lt_of_lt_of_le h hs⟩ else ⟨tailIdx, ht⟩
  inj' a b hab := by
    dsimp only at hab
    by_cases ha : a.1 < s' <;> by_cases hb : b.1 < s'
    · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      exact Fin.ext hab
    · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      omega
    · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      omega

private lemma gecpSubEmb_of_lt {p s' q tailIdx : ℕ} (hs : s' ≤ p) (hq : q = s' + 1)
    (ht : tailIdx < p) (hle : s' ≤ tailIdx) (a : Fin q) (ha : a.1 < s') :
    (gecpSubEmb p s' q tailIdx hs hq ht hle a).1 = a.1 := by
  change (if h : a.1 < s' then (⟨a.1, lt_of_lt_of_le h hs⟩ : Fin p) else ⟨tailIdx, ht⟩).1 = a.1
  split_ifs
  rfl

private lemma gecpSubEmb_of_eq {p s' q tailIdx : ℕ} (hs : s' ≤ p) (hq : q = s' + 1)
    (ht : tailIdx < p) (hle : s' ≤ tailIdx) (a : Fin q) (ha : a.1 = s') :
    (gecpSubEmb p s' q tailIdx hs hq ht hle a).1 = tailIdx := by
  have hnot : ¬ a.1 < s' := by omega
  change (if h : a.1 < s' then (⟨a.1, lt_of_lt_of_le h hs⟩ : Fin p) else ⟨tailIdx, ht⟩).1 =
    tailIdx
  split_ifs
  rfl

private lemma gecp_schur_le_gecpGrowth {m n k : ℕ} (_hk : 1 ≤ k) (hk_mn : k < min m n)
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) (hG : IsGECPPivot F) (t0 : Fin k) :
    let Ft0 := hG.prefixLU t0.2.le
    let d0 := Ft0.schur ⟨0, by have := Ft0.hk_m; omega⟩ ⟨0, by have := Ft0.hk_n; omega⟩
    Matrix.entryMaxNorm F.schur ≤ gecpGrowth (k + 1) * |d0| := by
  intro Ft0 d0
  have hm_pos : 0 < m - k := by omega
  have hn_pos : 0 < n - k := by omega
  obtain ⟨iStar, jStar, hStar⟩ := Matrix.exists_abs_apply_eq_maxSubdet_one hm_pos hn_pos F.schur
  have hmax_eq : Matrix.entryMaxNorm F.schur = |F.schur iStar jStar| :=
    (Matrix.entryMaxNorm_eq_maxSubdet_one F.schur).trans hStar.symm
  let s := t0.1
  let s' := k - s
  let q := s' + 1
  have hq_le : q ≤ k + 1 := by omega
  have hs'_lt : s' < q := Nat.lt_succ_self s'
  have hs'_m : s' ≤ m - s := by omega
  have hs'_n : s' ≤ n - s := by omega
  let rowSub : Fin q ↪ Fin (m - s) :=
    gecpSubEmb (m - s) s' q (s' + iStar.1) hs'_m rfl (by omega) (by omega)
  let colSub : Fin q ↪ Fin (n - s) :=
    gecpSubEmb (n - s) s' q (s' + jStar.1) hs'_n rfl (by omega) (by omega)
  let B : Matrix (Fin q) (Fin q) ℝ := Ft0.schur.submatrix rowSub colSub
  have hd0_ne : d0 ≠ 0 := (schur_step_eq hG t0.2).1
  have hB00 : B 0 0 = d0 := by
    have h0lt : (0 : Fin q).1 < s' := by dsimp [s']; omega
    have hr0 : rowSub 0 = ⟨0, by have := F.hk_m; have := t0.2; omega⟩ :=
      Fin.ext (gecpSubEmb_of_lt hs'_m rfl _ _ 0 h0lt)
    have hc0 : colSub 0 = ⟨0, by have := F.hk_n; have := t0.2; omega⟩ :=
      Fin.ext (gecpSubEmb_of_lt hs'_n rfl _ _ 0 h0lt)
    simp only [B, Matrix.submatrix_apply, hr0, hc0]
    rfl
  have hB_ne : B ≠ 0 := fun h0 ↦ hd0_ne (by simpa [hB00] using congrFun (congrFun h0 0) 0)
  have hB_max : Matrix.entryMaxNorm B = |d0| := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.entryMaxNorm_le_iff]
      refine ⟨abs_nonneg _, fun a b ↦ ?_⟩
      exact hG.hpivot s t0.2 (rowSub a) (colSub b)
    · rw [← hB00]; exact Matrix.abs_entry_le_entryMaxNorm B 0 0
  have hsub_schur : ∀ (r : ℕ) (hr : r ≤ s'),
      let hrm : r ≤ m - s := hr.trans hs'_m
      let hrn : r ≤ n - s := hr.trans hs'_n
      let hrq : r ≤ q := hr.trans hs'_lt.le
      let Fsr := hG.prefixLU (by omega : s + r ≤ k)
      let rowTail : Fin (q - r) ↪ Fin (m - s - r) :=
        gecpSubEmb (m - s - r) (s' - r) (q - r) (s' - r + iStar.1)
          (by omega) (by omega) (by omega) (by omega)
      let colTail : Fin (q - r) ↪ Fin (n - s - r) :=
        gecpSubEmb (n - s - r) (s' - r) (q - r) (s' - r + jStar.1)
          (by omega) (by omega) (by omega) (by omega)
      IsUnit (B.submatrix (headEmb hrq) (headEmb hrq)).det ∧
      ∀ (hdet : IsUnit (((1 : Equiv.Perm (Fin q)).permMatrix ℝ * B *
          (1 : Equiv.Perm (Fin q)).permMatrix ℝ).submatrix (headEmb hrq) (headEmb hrq)).det),
        let Gr : PartialLU B r := ⟨hrq, hrq, 1, 1, hdet⟩
        ∀ (i : Fin (q - r)) (j : Fin (q - r)),
          Gr.schur i j = Fsr.schur ⟨(rowTail i).1, by omega⟩ ⟨(colTail j).1, by omega⟩ := by
    intro r hr hrm hrn hrq Fsr rowTail colTail
    have hhead_sub : B.submatrix (headEmb hrq) (headEmb hrq) =
        Ft0.schur.submatrix (headEmb hrm) (headEmb hrn) := by
      ext i j
      have hri : rowSub (headEmb hrq i) = headEmb hrm i := by
        ext
        simp only [headEmb_apply, Fin.val_castLE]
        exact gecpSubEmb_of_lt hs'_m rfl _ _ (headEmb hrq i) (by simp; omega)
      have hcj : colSub (headEmb hrq j) = headEmb hrn j := by
        ext
        simp only [headEmb_apply, Fin.val_castLE]
        exact gecpSubEmb_of_lt hs'_n rfl _ _ (headEmb hrq j) (by simp; omega)
      simp only [B, Matrix.submatrix_apply, hri, hcj]
    have hunit_Ft0 : IsUnit (Ft0.schur.submatrix (headEmb hrm) (headEmb hrn)).det :=
      (partialLU_schur_quotient Ft0 Fsr rfl rfl).1.1
    have hunit_B : IsUnit (B.submatrix (headEmb hrq) (headEmb hrq)).det := by
      rwa [hhead_sub]
    refine ⟨hunit_B, fun hdet i j ↦ ?_⟩
    let Gr : PartialLU B r := ⟨hrq, hrq, 1, 1, hdet⟩
    have hGperm : Gr.permuted = B := by
      rw [PartialLU.permuted_def, Matrix.permMatrix_one, Matrix.one_mul, Matrix.mul_one]
    have hdet_r : IsUnit (((1 : Equiv.Perm (Fin (m - s))).permMatrix ℝ * Ft0.schur *
        (1 : Equiv.Perm (Fin (n - s))).permMatrix ℝ).submatrix
        (headEmb hrm) (headEmb hrn)).det := by
      simpa [Matrix.permMatrix_one] using hunit_Ft0
    let Gfull : PartialLU Ft0.schur r := ⟨hrm, hrn, 1, 1, hdet_r⟩
    have hGfull_perm : Gfull.permuted = Ft0.schur := by
      rw [PartialLU.permuted_def, Matrix.permMatrix_one, Matrix.one_mul, Matrix.permMatrix_one,
        Matrix.mul_one]
    have hcomm := schur_submatrix_head_eq hrm hrn hrq hrq Ft0.schur rowSub colSub
      (fun a ↦ Fin.ext (by
        simp only [headEmb_apply, Fin.val_castLE]
        exact gecpSubEmb_of_lt hs'_m rfl _ _ (headEmb hrq a) (by simp; omega)))
      (fun b ↦ Fin.ext (by
        simp only [headEmb_apply, Fin.val_castLE]
        exact gecpSubEmb_of_lt hs'_n rfl _ _ (headEmb hrq b) (by simp; omega)))
      hunit_Ft0 rowTail colTail
      (fun a ↦ by
        ext
        simp only [tailEmb_apply]
        by_cases ha : r + a.1 < s'
        · have ha' : a.1 < s' - r := by omega
          rw [gecpSubEmb_of_lt hs'_m rfl _ _ (tailEmb hrq a)
              (by simp only [tailEmb_apply]; exact ha),
            gecpSubEmb_of_lt (by omega) (by omega) _ _ a ha', tailEmb_apply]
        · have ha_eq : (tailEmb hrq a).1 = s' := by simp only [tailEmb_apply]; omega
          have ha'_eq : a.1 = s' - r := by omega
          rw [gecpSubEmb_of_eq hs'_m rfl _ _ (tailEmb hrq a) ha_eq,
            gecpSubEmb_of_eq (by omega) (by omega) _ _ a ha'_eq]
          omega)
      (fun b ↦ by
        ext
        simp only [tailEmb_apply]
        by_cases hb : r + b.1 < s'
        · have hb' : b.1 < s' - r := by omega
          rw [gecpSubEmb_of_lt hs'_n rfl _ _ (tailEmb hrq b)
              (by simp only [tailEmb_apply]; exact hb),
            gecpSubEmb_of_lt (by omega) (by omega) _ _ b hb', tailEmb_apply]
        · have hb_eq : (tailEmb hrq b).1 = s' := by simp only [tailEmb_apply]; omega
          have hb'_eq : b.1 = s' - r := by omega
          rw [gecpSubEmb_of_eq hs'_n rfl _ _ (tailEmb hrq b) hb_eq,
            gecpSubEmb_of_eq (by omega) (by omega) _ _ b hb'_eq]
          omega)
    have hGr_eq : Gr.schur = Gfull.schur.submatrix rowTail colTail := by
      have hGr_lhs : Gr.schur =
          B.submatrix (tailEmb hrq) (tailEmb hrq) -
            B.submatrix (tailEmb hrq) (headEmb hrq) *
              (B.submatrix (headEmb hrq) (headEmb hrq))⁻¹ *
              B.submatrix (headEmb hrq) (tailEmb hrq) := by
        rw [PartialLU.schur_def Gr, PartialLU.A22_def Gr, PartialLU.A21_def Gr,
          PartialLU.A11_def Gr, PartialLU.A12_def Gr, hGperm]
      have hGfull_rhs : Gfull.schur =
          Ft0.schur.submatrix (tailEmb hrm) (tailEmb hrn) -
            Ft0.schur.submatrix (tailEmb hrm) (headEmb hrn) *
              (Ft0.schur.submatrix (headEmb hrm) (headEmb hrn))⁻¹ *
              Ft0.schur.submatrix (headEmb hrm) (tailEmb hrn) := by
        rw [PartialLU.schur_def Gfull, PartialLU.A22_def Gfull, PartialLU.A21_def Gfull,
          PartialLU.A11_def Gfull, PartialLU.A12_def Gfull, hGfull_perm]
      rw [hGr_lhs, hGfull_rhs]
      exact hcomm
    rw [hGr_eq, Matrix.submatrix_apply]
    exact (partialLU_schur_quotient Ft0 Fsr rfl rfl).2 hdet_r ⟨(rowTail i).1, by omega⟩
      ⟨(colTail j).1, by omega⟩
  have hprefix_B : ∀ (r : ℕ) (hr : r ≤ s'),
      IsUnit (((1 : Equiv.Perm (Fin q)).permMatrix ℝ * B *
        (1 : Equiv.Perm (Fin q)).permMatrix ℝ).submatrix
        (headEmb (hr.trans hs'_lt.le)) (headEmb (hr.trans hs'_lt.le))).det := fun r hr ↦ by
    simpa [Matrix.permMatrix_one] using (hsub_schur r hr).1
  let G : PartialLU B s' := ⟨hs'_lt.le, hs'_lt.le, 1, 1, hprefix_B s' le_rfl⟩
  have hG_piv : IsGECPPivot G := by
    refine ⟨fun r hr ↦ by
      simpa [G, PartialLU.permuted_def, Matrix.permMatrix_one] using hprefix_B r hr,
      fun r hr a b ↦ ?_⟩
    have hr1 : r ≤ s' := hr.le
    obtain ⟨_, hsch_eq⟩ := hsub_schur r hr1
    dsimp only at hsch_eq
    have hGr_00 := hsch_eq (hprefix_B r hr1) ⟨0, by omega⟩ ⟨0, by omega⟩
    have hGr_ab := hsch_eq (hprefix_B r hr1) a b
    have h0_lt : (0 : ℕ) < s' - r := by omega
    have hrt0 : (⟨(gecpSubEmb (m - s - r) (s' - r) (q - r) (s' - r + iStar.1)
        (by omega) (by omega) (by omega) (by omega) ⟨0, by omega⟩).1,
        by omega⟩ : Fin (m - (s + r))) = ⟨0, by have := F.hk_m; omega⟩ :=
      Fin.ext (gecpSubEmb_of_lt (by omega) (by omega) _ _ ⟨0, by omega⟩ h0_lt)
    have hct0 : (⟨(gecpSubEmb (n - s - r) (s' - r) (q - r) (s' - r + jStar.1)
        (by omega) (by omega) (by omega) (by omega) ⟨0, by omega⟩).1,
        by omega⟩ : Fin (n - (s + r))) = ⟨0, by have := F.hk_n; omega⟩ :=
      Fin.ext (gecpSubEmb_of_lt (by omega) (by omega) _ _ ⟨0, by omega⟩ h0_lt)
    rw [hGr_00, hGr_ab, hrt0, hct0]
    exact hG.hpivot (s + r) (by omega) _ _
  let z0 : Fin (q - s') := ⟨0, by omega⟩
  have hG_schur : |G.schur z0 z0| = |F.schur iStar jStar| := by
    obtain ⟨_, hsch_eq⟩ := hsub_schur s' le_rfl
    dsimp only at hsch_eq
    have h00 := hsch_eq (hprefix_B s' le_rfl) z0 z0
    have hss : s + s' = k := by dsimp [s']; omega
    have hrt_star : (⟨(gecpSubEmb (m - s - s') (s' - s') (q - s') (s' - s' + iStar.1)
        (by omega) (by omega) (by omega) (by omega) z0).1,
        by omega⟩ : Fin (m - (s + s'))) = ⟨iStar.1, by omega⟩ := by
      ext
      have hz_eq : z0.1 = s' - s' := by simp [z0]
      dsimp only
      rw [gecpSubEmb_of_eq (by omega) (by omega) _ _ z0 hz_eq]
      omega
    have hct_star : (⟨(gecpSubEmb (n - s - s') (s' - s') (q - s') (s' - s' + jStar.1)
        (by omega) (by omega) (by omega) (by omega) z0).1,
        by omega⟩ : Fin (n - (s + s'))) = ⟨jStar.1, by omega⟩ := by
      ext
      have hz_eq : z0.1 = s' - s' := by simp [z0]
      dsimp only
      rw [gecpSubEmb_of_eq (by omega) (by omega) _ _ z0 hz_eq]
      omega
    rw [h00, hrt_star, hct_star, prefixLU_schur_eq_of_eq hG hss]
  have hG_max : Matrix.entryMaxNorm G.schur = Matrix.entryMaxNorm F.schur := by
    have hG1 : Matrix.entryMaxNorm G.schur = |G.schur z0 z0| := by
      refine le_antisymm ?_ (Matrix.abs_entry_le_entryMaxNorm G.schur z0 z0)
      rw [Matrix.entryMaxNorm_le_iff]
      refine ⟨abs_nonneg _, fun i j ↦ ?_⟩
      have hi0 : i = z0 := Fin.ext (by omega)
      have hj0 : j = z0 := Fin.ext (by omega)
      rw [hi0, hj0]
    rw [hG1, hG_schur, hmax_eq]
  have hmem : Matrix.entryMaxNorm G.schur / Matrix.entryMaxNorm B ≤ gecpGrowth (k + 1) :=
    le_csSup (gecpGrowth_bddAbove (k + 1)) ⟨q, s', hq_le, hs'_lt, B, G, hB_ne, hG_piv, rfl⟩
  rw [hG_max, hB_max] at hmem
  exact (div_le_iff₀ (abs_pos.mpr hd0_ne)).mp hmem

/-- **GECP pivot volume lower bound (repaired `lem:GECPvolume`)**:
for any `k < min m n` and any GECP pivot `F : PartialLU A k`,
`1 / (4^(k + 1) * (k + ρ_{k+1}) * √((m - k)(n - k)))^k * ∏ j < k, σ_j(A) ≤ vol(A₁₁)`. -/
theorem gecp_volume_lower_bound_repaired {m n k : ℕ} (hk_mn : k < min m n)
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) (hG : IsGECPPivot F) :
    (1 / ((4 : ℝ) ^ (k + 1) * ((k : ℝ) + gecpGrowth (k + 1)) *
      Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))) ^ k) *
      (∏ j : Fin k, Matrix.matrixSingularValue A j.1) ≤ Matrix.matrixVolume F.A11 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [Matrix.matrixVolume_eq_one_of_min_eq_zero (min_self 0)]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hmk_pos : 0 < m - k := by omega
    have hnk_pos : 0 < n - k := by omega
    have hm_r : (1 : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast hmk_pos
    have hn_r : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_pos
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hρ : 1 ≤ gecpGrowth (k + 1) := one_le_gecpGrowth (by omega)
    obtain ⟨d, hd_spec, hU_f, hL_f, hA11_inv⟩ := partialLU_gecp_ldu_bounds F hG
    have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
    obtain ⟨t0, _, ht0⟩ := Finset.exists_min_image Finset.univ (fun t : Fin k ↦ |d t|)
      Finset.univ_nonempty
    have hA11_le := hA11_inv t0 fun t ↦ ht0 t (Finset.mem_univ t)
    have hS_max := gecp_schur_le_gecpGrowth hk1 hk_mn F hG t0
    dsimp only at hS_max
    have hd0_eq : (hG.prefixLU t0.2.le).schur
        ⟨0, by have := F.hk_m; have := t0.2; omega⟩
        ⟨0, by have := F.hk_n; have := t0.2; omega⟩ = d t0 := (hd_spec t0).1.symm
    rw [hd0_eq] at hS_max
    have hd0_pos : 0 < |d t0| := abs_pos.mpr (hd_spec t0).2
    have hS_l2 : l2OpNorm F.schur ≤
        Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) * (gecpGrowth (k + 1) * |d t0|) :=
      (l2OpNorm_le_sqrt_mul_entryMaxNorm F.schur).trans
        (mul_le_mul_of_nonneg_left hS_max (Real.sqrt_nonneg _))
    have hgap : l2OpNorm F.schur * l2OpNorm F.A11⁻¹ ≤
        (4 : ℝ) ^ k * gecpGrowth (k + 1) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
      calc l2OpNorm F.schur * l2OpNorm F.A11⁻¹
          ≤ (Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) *
              (gecpGrowth (k + 1) * |d t0|)) * ((4 : ℝ) ^ k / |d t0|) :=
            mul_le_mul hS_l2 hA11_le (l2OpNorm_nonneg _) (by positivity)
        _ = (4 : ℝ) ^ k * gecpGrowth (k + 1) *
              Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
            field_simp [hd0_pos.ne']
    let M_gap := (4 : ℝ) ^ k * gecpGrowth (k + 1) *
      Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))
    let M_B := 2 ^ k * Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ))
    let M_C := 2 ^ k * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))
    have hB : l2OpNorm (F.A21 * F.A11⁻¹) ≤ M_B := (l2OpNorm_le_frobNorm _).trans hL_f
    have hC : l2OpNorm (F.A11⁻¹ * F.A12) ≤ M_C := (l2OpNorm_le_frobNorm _).trans hU_f
    let C := (4 : ℝ) ^ (k + 1) * ((k : ℝ) + gecpGrowth (k + 1)) *
      Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))
    have hC_pos : 0 < C := by positivity
    have hfac_le : M_gap + Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2)) ≤ C := by
      have hMB2 : M_B ^ 2 = (4 : ℝ) ^ k * (k : ℝ) * ((m - k : ℕ) : ℝ) := by
        dsimp [M_B]
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
        norm_num; ring
      have hMC2 : M_C ^ 2 = (4 : ℝ) ^ k * (k : ℝ) * ((n - k : ℕ) : ℝ) := by
        dsimp [M_C]
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
        norm_num; ring
      have hf4 : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk1
      have h1a : 1 + M_B ^ 2 ≤ 2 * (4 : ℝ) ^ k * (k : ℝ) * ((m - k : ℕ) : ℝ) := by
        rw [hMB2]
        have hmul : (1 : ℝ) ≤ (4 : ℝ) ^ k * (k : ℝ) * ((m - k : ℕ) : ℝ) := by
          nlinarith [mul_le_mul hf4 hk_r zero_le_one (by positivity)]
        linarith
      have h1b : 1 + M_C ^ 2 ≤ 2 * (4 : ℝ) ^ k * (k : ℝ) * ((n - k : ℕ) : ℝ) := by
        rw [hMC2]
        have hmul : (1 : ℝ) ≤ (4 : ℝ) ^ k * (k : ℝ) * ((n - k : ℕ) : ℝ) := by
          nlinarith [mul_le_mul hf4 hk_r zero_le_one (by positivity)]
        linarith
      have hsqrt_prod : Real.sqrt ((1 + M_B ^ 2) * (1 + M_C ^ 2)) ≤
          2 * (4 : ℝ) ^ k * (k : ℝ) * Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by
        have hmul := mul_le_mul h1a h1b (by positivity) (by positivity)
        have hre : (2 * (4 : ℝ) ^ k * (k : ℝ) * ((m - k : ℕ) : ℝ)) *
            (2 * (4 : ℝ) ^ k * (k : ℝ) * ((n - k : ℕ) : ℝ)) =
            (2 * (4 : ℝ) ^ k * (k : ℝ)) ^ 2 * (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
        rw [hre] at hmul
        refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hsum : M_gap + 2 * (4 : ℝ) ^ k * (k : ℝ) *
          Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) ≤ C := by
        dsimp [M_gap, C]
        rw [pow_succ']
        have hsqrt_nn : 0 ≤ Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have h4k_nn : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
        nlinarith [mul_nonneg h4k_nn hsqrt_nn]
      linarith
    have hA_perm : ∀ j : Fin k,
        Matrix.matrixSingularValue A j.1 = Matrix.matrixSingularValue F.permuted j.1 := fun j ↦ by
      rw [PartialLU.permuted_def,
        Matrix.matrixSingularValue_mul_orthogonal _ (permMatrix_mem_orthogonalGroup F.colPerm),
        Matrix.matrixSingularValue_orthogonal_mul (permMatrix_mem_orthogonalGroup F.rowPerm)]
    have hsv_le : ∀ j : Fin k,
        Matrix.matrixSingularValue A j.1 ≤ C * Matrix.matrixSingularValue F.A11 j.1 := fun j ↦ by
      rw [hA_perm j]
      have hup := leading_sv_upper_of_blockSchur F.hk_m F.hk_n F.permuted F.A11 F.hA11_det
        (F.A21 * F.A11⁻¹) (F.A11⁻¹ * F.A12) F.schur (permuted_block_decomp_gecp F)
        hgap hB hC j.2
      exact hup.trans (mul_le_mul_of_nonneg_right hfac_le (Matrix.matrixSingularValue_nonneg _ _))
    have hprod : ∏ j : Fin k, Matrix.matrixSingularValue A j.1 ≤
        C ^ k * Matrix.matrixVolume F.A11 := by
      have h1 : ∏ j : Fin k, Matrix.matrixSingularValue A j.1 ≤
          ∏ j : Fin k, (C * Matrix.matrixSingularValue F.A11 j.1) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Matrix.matrixSingularValue_nonneg _ _) fun j _ ↦ hsv_le j
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have hvol : Matrix.matrixVolume F.A11 =
          ∏ j : Fin k, Matrix.matrixSingularValue F.A11 j.1 := by
        rw [Matrix.matrixVolume_def, ← (finCongr (min_self k)).prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rfl
      rwa [← hvol] at h1
    have hCk_pos : 0 < C ^ k := pow_pos hC_pos k
    rw [one_div_mul_eq_div, div_le_iff₀ hCk_pos, mul_comm]
    exact hprod

end GECPGrowthAndVolume

end Papers.arxiv_2405_04330
