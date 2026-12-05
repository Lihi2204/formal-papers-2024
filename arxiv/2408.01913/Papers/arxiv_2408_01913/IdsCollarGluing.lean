module

public import Papers.arxiv_2408_01913.IdsFoundation
public import Papers.arxiv_2408_01913.Step23Theorems

/-!
# Off-Strip Resolvent and Right-Collar Elimination for the Integrated Density of States

This module formalizes the first two components of Section 7 of `arXiv:2408.01913v1`
(`ShiWen-manuscript.tex`):

1. **Off-strip resolvent estimate (`ids_off_strip_greenOp_lt`)**: when
   `(E : ℂ) ∉ v '' complexStrip (R / 2)`, the real-axis distance bound `η_v > 0` from
   `exists_mem_image_complexStrip_of_dist_le` yields uniform invertibility and
   `sobolevNorm 0 (greenOp Λ T) ≤ ENNReal.ofReal (2 * η_v⁻¹)` on every finite `Λ`.
2. **Right-collar elimination (`ids_right_collar_MN_exists`)**: transfers lower-scale gluing on the
   annular collar `Ω̃_k^{s+1} \ Ω_k^{s+1}` via `transposeOp` and `right_collar_MN_exists`, without
   constructing a second multiscale hierarchy.

## Main declarations

- `ids_off_strip_greenOp_lt`: off-strip resolvent invertibility and `0`-Sobolev bound.
- `ids_sobolevNorm_le_of_rows_inv`: row-to-operator Sobolev norm transfer with inverse row constant.
- `ids_caseB_K0_box_le`: scale-box algebraic envelope for Case B row bounds.
- `ids_right_collar_MN_exists`: right-collar gluing elimination via `transposeOp`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 7 (lines 2893–3025).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Off-Strip Resolvent Estimate -/

section OffStripCase

variable {d : ℕ}

private lemma ids_diagOp_inv_restrictSub {f : (Fin d → ℤ) → ℂ} {Λ : Set (Fin d → ℤ)}
    (hf : BddAbove (Set.range fun n ↦ ‖f n‖))
    (hg : BddAbove (Set.range fun n ↦ ‖Set.indicator Λ (fun k ↦ (f k)⁻¹) n‖))
    (hne : ∀ n ∈ Λ, f n ≠ 0) :
    let D := restrictSub (diagOp f) Λ
    let Dinv := diagOp (Set.indicator Λ fun n ↦ (f n)⁻¹)
    InBlockOp Λ Λ Dinv ∧ Dinv ∘L D = restrictOp Λ ∧ D ∘L Dinv = restrictOp Λ := by
  intro D Dinv
  refine ⟨inBlockOp_iff_opEntry.mpr fun m n hmn ↦ ?_, ext_opEntry fun m n ↦ ?_,
    ext_opEntry fun m n ↦ ?_⟩
  · rw [opEntry_diagOp hg]
    by_cases heq : m = n
    · subst heq; rcases hmn with hm | hm <;> simp [hm]
    · simp [heq]
  · rw [opEntry_comp, tsum_eq_single m (fun k hk ↦ by rw [opEntry_diagOp hg]; simp [Ne.symm hk]),
      opEntry_diagOp hg, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hm : m ∈ Λ
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      by_cases hmn : m = n
      · subst hmn; rw [Set.indicator_of_mem hm, opEntry_diagOp hf]
        simp [inv_mul_cancel₀ (hne m hm)]
      · by_cases hn : n ∈ Λ
        · rw [Set.indicator_of_mem hn, opEntry_diagOp hf]; simp [hmn]
        · rw [Set.indicator_of_notMem hn]; simp [hmn]
    · simp [hm]
  · rw [opEntry_comp, tsum_eq_single n (fun k hk ↦ by rw [opEntry_diagOp hg]; simp [hk]),
      opEntry_diagOp hg, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hn : n ∈ Λ
    · rw [Set.indicator_of_mem hn]
      by_cases hmn : m = n
      · subst hmn
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, Set.indicator_of_mem hn,
          opEntry_diagOp hf]; simp [mul_inv_cancel₀ (hne m hn)]
      · by_cases hm : m ∈ Λ
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn, Set.indicator_of_mem hm,
            opEntry_diagOp hf]; simp [hmn]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
    · rw [Set.indicator_of_notMem hn, mul_zero]
      by_cases hm : m ∈ Λ
      · rw [Set.indicator_of_mem hm]; simp [show m ≠ n from fun h ↦ hn (h ▸ hm)]
      · rw [Set.indicator_of_notMem hm]

/-- Off-strip Green's function estimate: if `E : ℝ` satisfies `(E : ℂ) ∉ v '' complexStrip (R / 2)`
and `η_v > 0` witnesses the open-mapping strip neighborhood `v '' complexStrip (R / 2)` of `v '' ℝ`,
then under `‖ε‖ * η_v⁻¹ * W_norm ≤ 1 / 2`, `shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)` is invertible on
every finite `Λ` with `sobolevNorm 0 (greenOp Λ T) ≤ ENNReal.ofReal (2 * η_v⁻¹)` (and hence
`< ENNReal.ofReal ((1 / 2) * η⁻¹)` whenever `0 < η < η_v / 4`). -/
theorem ids_off_strip_greenOp_lt {R κ₁ κ₂ α W_norm η_v : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hα : 0 ≤ α) (hηv : 0 < η_v)
    (hstrip : ∀ E : ℂ, (∃ x : ℝ, ‖E - v (x : ℂ)‖ ≤ η_v) → ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = E)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ}
    (hW : sobolevNorm α (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hsmall : ‖ε‖ * η_v⁻¹ * W_norm ≤ 1 / 2) {E : ℝ}
    (hNot : ¬ ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = (E : ℂ)) (θ : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) ∧
      sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ))) ≤
        ENNReal.ofReal (2 * η_v⁻¹) ∧
      ∀ η : ℝ, 0 < η → η < η_v / 4 →
        sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ))) <
          ENNReal.ofReal ((1 / 2) * η⁻¹) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩
      exact norm_le_stripSupNorm hper hv.continuousOn
        (by simpa [Complex.ofReal_add] using
          ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩
  let f : (Fin d → ℤ) → ℂ := fun n ↦ v ((θ : ℂ) + (dotOmega n ω : ℂ)) - (E : ℂ)
  have hfbdd : BddAbove (Set.range fun n ↦ ‖f n‖) := bddAbove_potential_sub_const (E : ℂ) hvbdd
  have hf_lb (n : Fin d → ℤ) : η_v < ‖f n‖ := by
    by_contra hle; push Not at hle
    exact hNot (hstrip (E : ℂ) ⟨θ + dotOmega n ω, by
      rw [Complex.ofReal_add]; rwa [norm_sub_rev] at hle⟩)
  let g : (Fin d → ℤ) → ℂ := Set.indicator (Λ : Set (Fin d → ℤ)) fun n ↦ (f n)⁻¹
  have hg_norm (n : Fin d → ℤ) : ‖g n‖ ≤ η_v⁻¹ := by
    by_cases hn : n ∈ (Λ : Set (Fin d → ℤ))
    · simp only [g, Set.indicator_of_mem hn, norm_inv]
      exact inv_anti₀ hηv (hf_lb n).le
    · simp only [g, Set.indicator_of_notMem hn, norm_zero]; positivity
  have hgbdd : BddAbove (Set.range fun n ↦ ‖g n‖) :=
    ⟨η_v⁻¹, by rintro _ ⟨n, rfl⟩; exact hg_norm n⟩
  let D : L2Op d := restrictSub (diagOp f) (Λ : Set (Fin d → ℤ))
  let Dinv : L2Op d := diagOp g
  let W : L2Op d := restrictSub (ε • hoppingOp φ) (Λ : Set (Fin d → ℤ))
  have hT_split :
      restrictSub (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) (Λ : Set (Fin d → ℤ)) = D + W := by
    rw [shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε (θ : ℂ) (E : ℂ) hvbdd]
    simp only [D, W, restrictSub_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      add_comm]; rfl
  obtain ⟨hDinv_blk, hDinv_D, hD_Dinv⟩ := ids_diagOp_inv_restrictSub hfbdd hgbdd
    fun n _ ↦ norm_pos_iff.mp (hηv.trans (hf_lb n))
  have hDinv_0 : sobolevNorm 0 Dinv ≤ ENNReal.ofReal η_v⁻¹ := by
    rw [sobolevNorm_diagOp 0 hgbdd]
    exact iSup_le fun n ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hg_norm n)
  have hW_0 : sobolevNorm 0 W ≤ ENNReal.ofReal (‖ε‖ * W_norm) :=
    calc sobolevNorm 0 W ≤ sobolevNorm α W := sobolevNorm_mono hα W
      _ ≤ sobolevNorm α (ε • hoppingOp φ) := sobolevNorm_restrictSub_le α _ _
      _ = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α (hoppingOp φ) := sobolevNorm_smul α ε _
      _ ≤ (‖ε‖₊ : ℝ≥0∞) * ENNReal.ofReal W_norm := by gcongr
      _ = ENNReal.ofReal (‖ε‖ * W_norm) := by
          rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  let K : L2Op d := Dinv ∘L W
  have hK_blk : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) K :=
    inBlockOp_comp hDinv_blk (inBlockOp_restrictSub _ _)
  have hK0 : sobolevNorm 0 K ≤ ENNReal.ofReal (1 / 2) :=
    calc sobolevNorm 0 K ≤ sobolevNorm 0 Dinv * sobolevNorm 0 W := sobolevNorm_zero_comp_le _ _
      _ ≤ ENNReal.ofReal η_v⁻¹ * ENNReal.ofReal (‖ε‖ * W_norm) := mul_le_mul' hDinv_0 hW_0
      _ = ENNReal.ofReal (‖ε‖ * η_v⁻¹ * W_norm) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hsmall
  obtain ⟨S, hS_blk, hS_L, hS_R, hS0, _⟩ := one_add_inv_sobolevNorm_le hK_blk hK0
  let G : L2Op d := S ∘L Dinv
  have hG_blk : InBlockOp (Λ : Set (Fin d → ℤ)) (Λ : Set (Fin d → ℤ)) G :=
    inBlockOp_comp hS_blk hDinv_blk
  have hDW_eq : D + W = D ∘L (restrictOp (Λ : Set (Fin d → ℤ)) + K) := by
    rw [ContinuousLinearMap.comp_add, inBlockOp_comp_restrictOp_right (inBlockOp_restrictSub _ _),
      ← ContinuousLinearMap.comp_assoc, hD_Dinv,
      inBlockOp_comp_restrictOp_left (inBlockOp_restrictSub _ _)]
  have hG_L : G ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) (Λ : Set (Fin d → ℤ)) =
      restrictOp (Λ : Set (Fin d → ℤ)) := by
    rw [hT_split, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add, hDinv_D, hS_L]
  have hG_R : restrictSub (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) (Λ : Set (Fin d → ℤ)) ∘L G =
      restrictOp (Λ : Set (Fin d → ℤ)) := by
    rw [hT_split, hDW_eq, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (restrictOp (Λ : Set (Fin d → ℤ)) + K), hS_R,
      inBlockOp_comp_restrictOp_left hDinv_blk, hD_Dinv]
  have hg0 : sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ))) ≤
      ENNReal.ofReal (2 * η_v⁻¹) := by
    rw [← greenOp_unique hG_blk hG_L hG_R]
    calc sobolevNorm 0 (S ∘L Dinv) ≤ sobolevNorm 0 S * sobolevNorm 0 Dinv :=
          sobolevNorm_zero_comp_le S Dinv
      _ ≤ 2 * ENNReal.ofReal η_v⁻¹ := mul_le_mul' hS0 hDinv_0
      _ = ENNReal.ofReal (2 * η_v⁻¹) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨(isInvertibleOn_def _ _).mpr ⟨G, hG_blk, hG_L, hG_R⟩, hg0, fun η hη hη_lt ↦ ?_⟩
  have hlt : 2 * η_v⁻¹ < (1 / 2) * η⁻¹ := by
    have hinv : (η_v / 4)⁻¹ < η⁻¹ := inv_strictAnti₀ hη hη_lt
    have heq : (η_v / 4)⁻¹ = 4 * η_v⁻¹ := by field_simp [hηv.ne']
    linarith
  exact hg0.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)

end OffStripCase

/-! ### 2. Right-Collar Elimination via `transposeOp` -/

section RightCollarGluing

variable {d : ℕ}

private def idsZetaPrev (H : ScaleHierarchy d) (s : ℕ) : ℝ :=
  if s = 0 then 1 else zetaSeq H s

private def idsL0Prev (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) else step23L0 d τ γ α₀ ε₀ s

private def idsKPosPrev (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 else step23KPos d τ γ α₀ α₁ W_norm ε₀ s

private def idsLPosPrev (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) else step23LPos d τ γ α₀ ε₀ s

private lemma idsZetaPrev_ge_one (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {s : ℕ} (hA_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t) :
    1 ≤ idsZetaPrev H s ∧ idsZetaPrev H s ≤ 4 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
  dsimp only [idsZetaPrev]; split_ifs with hs0
  · subst hs0; norm_num
  · have h1 := (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow (by omega)
      (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2.1
    have h2 := (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow (by omega)
      (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2.2.1
    have h3 := one_add_zetaTildeSeq_le hd hτ hγ hε₀ hδ0 hN_grow (by omega)
      (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    exact ⟨h1, h2.trans (by linarith)⟩

private lemma idsL0Prev_le {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    0 ≤ idsL0Prev d τ γ α₀ ε₀ s ∧ idsL0Prev d τ γ α₀ ε₀ s ≤ step23L0 d τ γ α₀ ε₀ s := by
  dsimp only [idsL0Prev]; split_ifs
  · exact ⟨Real.rpow_nonneg (deltaSeq_pos hγ hε₀ 0).le _,
      delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s⟩
  · exact ⟨step23L0_nonneg hdα₀ hτ hγ hε₀ hδ0 s, le_rfl⟩

private lemma idsKPosPrev_le (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) :
    1 ≤ idsKPosPrev d τ γ α₀ α₁ W_norm ε₀ s ∧
      idsKPosPrev d τ γ α₀ α₁ W_norm ε₀ s ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s := by
  dsimp only [idsKPosPrev]; split_ifs
  · exact ⟨le_rfl, one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ s⟩
  · exact ⟨one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ s, le_rfl⟩

private lemma idsLPosPrev_le {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) ≤ idsLPosPrev d τ γ α₀ ε₀ s ∧
      idsLPosPrev d τ γ α₀ ε₀ s ≤ step23LPos d τ γ α₀ ε₀ s := by
  dsimp only [idsLPosPrev]; split_ifs
  · exact ⟨le_rfl, (delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s).trans
      (step23L0_le_step23LPos hγ hγ1 hε₀ hδ0 s)⟩
  · exact ⟨(delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s).trans
      (step23L0_le_step23LPos hγ hγ1 hε₀ hδ0 s), le_rfl⟩

private lemma ids_nonres_phase_inv_le {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ}
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) {t : ℕ} {θ : ℝ} {j : Fin d → ℝ}
    (hjP : j ∈ H.P_set θ t) (hjQ : j ∉ QSet H ω γ ε₀ θ t) :
    (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
      (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ ≤
    (deltaSeq γ ε₀ t) ^ (-(31 : ℝ) / 15) := by
  have hq := hjQ
  simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and, not_or, not_lt] at hq
  have hds := deltaSeq_pos hγ hε₀ t
  have hneg : (deltaSeq γ ε₀ t)⁻¹ = (deltaSeq γ ε₀ t) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hds hq.2) (by positivity))
    (inv_anti₀ hds hq.1) (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (by positivity)).trans_eq
    (by rw [hneg, ← Real.rpow_add hds, ← Real.rpow_add hds]; congr 1; norm_num)

/-- Transfers a uniform row-wise `(α + α₀)`-Sobolev bound scaled by `(rowsConst d α₀).toReal⁻¹`
to an `α`-Sobolev bound for an operator supported in `B × C`. -/
theorem ids_sobolevNorm_le_of_rows_inv {B C : Set (Fin d → ℤ)} {M : L2Op d}
    (hM : InBlockOp B C M) {α α₀ cap : ℝ} (hdα₀ : (d : ℝ) < α₀)
    (hrows : ∀ l ∈ B, sobolevNorm (α + α₀) (rowRestrict M l) ≤
      ENNReal.ofReal ((rowsConst d α₀).toReal⁻¹ * cap)) :
    sobolevNorm α M ≤ ENNReal.ofReal cap := by
  have hRc : (rowsConst d α₀).toReal ≠ 0 :=
    (zero_lt_one.trans_le (one_le_rowsConst_toReal d hdα₀)).ne'
  simpa only [mul_inv_cancel_left₀ hRc] using gluing_sobolevNorm_bounds hM hdα₀ hrows

/-- Algebraic box envelope used to bound Case B zero-order gluing rows in terms of the scale
separation parameters `r` and `r'`. -/
theorem ids_caseB_K0_box_le {d : ℕ} {α₀ α₁ W_norm z c r r' del : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₀ : α₀ ≤ α₁) (hW0 : 0 ≤ W_norm) (hc : 0 ≤ c) (hr : 0 ≤ r) (hr' : 0 < r')
    (hdel : 0 ≤ del) (hz_nn : 0 ≤ z) (hz_le : z ≤ c * r) :
    (rowsConst d α₀).toReal * (rowBoundConstB α₁ α₀ * W_norm * z ^ α₁ *
      (1 + (1 / 2) * r') ^ (-α₁ + α₀) * del) ≤
    (rowsConst d α₀).toReal * rowBoundConstB α₁ α₀ * W_norm *
      c ^ α₁ * 2 ^ (α₁ - α₀) * (r ^ α₁ * r' ^ (-α₁ + α₀)) * del := by
  have hr1 : (1 + (1 / 2) * r') ^ (-α₁ + α₀) ≤ (2 : ℝ) ^ (α₁ - α₀) * r' ^ (-α₁ + α₀) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hr')
      (by linarith : (1 / 2) * r' ≤ 1 + (1 / 2) * r') (by linarith : -α₁ + α₀ ≤ 0)
    have h2 : ((1 / 2 : ℝ) * r') ^ (-α₁ + α₀) = (2 : ℝ) ^ (α₁ - α₀) * r' ^ (-α₁ + α₀) := by
      rw [Real.mul_rpow (by norm_num) hr'.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (-1 : ℝ) * (-α₁ + α₀) = α₁ - α₀ by ring]
    exact h1.trans_eq h2
  have hbox : (c * r) ^ α₁ * (1 + (1 / 2) * r') ^ (-α₁ + α₀) ≤
      c ^ α₁ * 2 ^ (α₁ - α₀) * (r ^ α₁ * r' ^ (-α₁ + α₀)) := by
    rw [Real.mul_rpow hc hr]
    exact (mul_le_mul_of_nonneg_left hr1
      (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hr _))).trans_eq (by ring)
  have hRc : 0 ≤ (rowsConst d α₀).toReal := ENNReal.toReal_nonneg
  have hCbB := (rowBoundConstB_pos α₁ α₀).le
  have hz_pow : z ^ α₁ ≤ (c * r) ^ α₁ := Real.rpow_le_rpow hz_nn hz_le hα₁
  have hpre : 0 ≤ (rowsConst d α₀).toReal * (rowBoundConstB α₁ α₀ * W_norm) :=
    mul_nonneg hRc (mul_nonneg hCbB hW0)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hz_pow (by positivity)).trans hbox) hdel) hpre
  linarith

private lemma ids_good_gluing_KL_exists {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v)
    (hd : 1 ≤ d) (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ_op : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {ε₀ : ℝ}
    {m : ℕ} (hω : IsDiophantine τ γ ω)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ_op) ≤ ENNReal.ofReal W_norm)
    (hε₀ : 0 < ε₀) (hb : Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀)
    (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2)) (hE : E = v θ₀) (hθ0_eq : H.θ_seq 0 = θ₀)
    (hA : ∀ t ∈ Finset.Icc 1 m, ScalePropA H ω τ γ ε₀ t)
    (hB : ∀ t ∈ Finset.Icc 1 m, ScalePropB H ω γ ε₀ t)
    (hD_gz : ∀ t ∈ Finset.Icc 1 m, ∀ θ' : ℝ, ∀ j ∈ H.P_set θ' t,
      torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t) ≠ 0 →
      torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t) ≠ 0 →
      IsInvertibleOn (omegaTildeBlock H t j : Set (Fin d → ℤ))
        (shiftedOp v ω φ_op ε (θ' : ℂ) E) ∧
      sobolevNorm 0 (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
          (shiftedOp v ω φ_op ε (θ' : ℂ) E)) <
        ENNReal.ofReal ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹))
    (hE_blk : ∀ t ∈ Finset.Icc 1 m, ∀ θ' : ℝ, ∀ j ∈ H.P_set θ' t, j ∉ QSet H ω γ ε₀ θ' t →
      IsInvertibleOn (omegaTildeBlock H t j : Set (Fin d → ℤ))
        (shiftedOp v ω φ_op ε (θ' : ℂ) E) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
          (shiftedOp v ω φ_op ε (θ' : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H t) ^ α * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)))
    {θ : ℝ} {Λ X : Finset (Fin d → ℤ)} (hΛX : Λ ⊆ X) (hgood : IsGoodAtScale H ω γ ε₀ m θ Λ)
    (hStay : ∀ l ∈ Λ, ∀ q ∈ X, ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 →
      intToReal q ∈ QSet H ω γ ε₀ θ 0 → q ∈ Λ)
    {ζ_cap K0_cap L0_cap K_pos_cap L_pos_cap : ℝ}
    (hK0_A : (rowsConst d α₀).toReal * (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
      (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) *
      (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀)) ≤ K0_cap)
    (hK0_B : ∀ t ∈ Finset.Icc 1 m, 1 / 4 ≤ K0_cap)
    (hL0_A : (rowsConst d α₀).toReal *
      (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) ≤ L0_cap)
    (hL0_B : ∀ t ∈ Finset.Icc 1 m, ∀ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t →
      omegaTildeBlock H t j ⊆ Λ → (rowsConst d α₀).toReal * ((1 + zetaTildeSeq H t) ^ α₀ *
        ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹)) ≤ L0_cap)
    (hKp_A : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
        (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2)) ≤ ζ_cap ^ α * K_pos_cap)
    (hKp_B : ∀ t ∈ Finset.Icc 1 m, ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      (rowBoundConstB α₁ α₀ * W_norm * (zetaSeq H t) ^ α * (1 + zetaTildeSeq H t) ^ α₀ *
        (2 * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3))) ≤ ζ_cap ^ α * K_pos_cap)
    (hLp_A : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2) ≤ ζ_cap ^ α * L_pos_cap)
    (hLp_B : ∀ t ∈ Finset.Icc 1 m, ∀ α ∈ Set.Ioc (0 : ℝ) α₁, (rowsConst d α₀).toReal *
      ((1 + zetaTildeSeq H t) ^ α₀ * (zetaSeq H t) ^ α *
        (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) ≤ ζ_cap ^ α * L_pos_cap) :
    ∃ U : (Fin d → ℤ) → Finset (Fin d → ℤ),
      (∀ l ∈ Λ, l ∈ U l ∧ U l ⊆ X ∧
        IsInvertibleOn (U l : Set (Fin d → ℤ)) (shiftedOp v ω φ_op ε (θ : ℂ) E)) ∧
      let T := shiftedOp v ω φ_op ε (θ : ℂ) E
      let K_op := gluingKOp Λ X U φ_op ε T
      let L_op := gluingLOp Λ U T
      InBlockOp (Λ : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op ∧
      InBlockOp (Λ : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op ∧
      L_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (Λ : Set (Fin d → ℤ)) + K_op ∧
      sobolevNorm 0 K_op ≤ ENNReal.ofReal K0_cap ∧
      sobolevNorm 0 L_op ≤ ENNReal.ofReal L0_cap ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤ ENNReal.ofReal (ζ_cap ^ α * K_pos_cap)) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤ ENNReal.ofReal (ζ_cap ^ α * L_pos_cap)) := by
  classical
  subst hE
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hε1 : ‖ε‖ ≤ 1 := hε.trans hb.eps_le_one
  have hRc_pos : 0 < (rowsConst d α₀).toReal :=
    zero_lt_one.trans_le (one_le_rowsConst_toReal d hdα₀)
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  have hθ_mem : (θ : ℂ) ∈ complexStrip (R / 2) := mem_complexStrip.mpr (by simp; linarith)
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by
      rintro _ ⟨n, rfl⟩
      exact norm_le_stripSupNorm hper hana.continuousOn
        (by simpa [Complex.ofReal_add] using
          ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩
  have hU_ex (l : Fin d → ℤ) (hl : l ∈ Λ) : ∃ U : Finset (Fin d → ℤ),
      l ∈ U ∧ U ⊆ X ∧
      ((U = X.filter (fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) ∧
        zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U : Set (Fin d → ℤ)) ∧
        ∀ l' ∈ X \ U, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
      (∃ t ∈ Finset.Icc 1 m, ∃ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t ∧
        l ∈ omegaBlock H t j ∧ U = omegaTildeBlock H t j ∧ U ⊆ Λ)) := by
    rcases exists_good_patch_of_isGoodAtScale hd hω hτ hγ hγ1 hε₀ hδ0 hb.N_grow
        (hb.sep_dio 0) (fun t ht ↦ ⟨hA t ht, hB t ht⟩) hΛX hgood hStay hl with
      ⟨hlU, hUX, hzg, hdist⟩ | ⟨t, htm, j, hjP, hjQ, _, hlB, hsubΛ, hsubX⟩
    · exact ⟨X.filter fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2, hlU, hUX,
        Or.inl ⟨rfl, hθ0_eq ▸ hzg, hdist⟩⟩
    · exact ⟨omegaTildeBlock H t j,
        intBlockOfTemplate_mono (hA t htm).B_sub_Btilde j hlB,
        hsubX, Or.inr ⟨t, htm, j, hjP, hjQ, hlB, rfl, hsubΛ⟩⟩
  let U : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun l ↦
    if hl : l ∈ Λ then Classical.choose (hU_ex l hl) else ∅
  have hU_spec {l : Fin d → ℤ} (hl : l ∈ Λ) :
      l ∈ U l ∧ U l ⊆ X ∧
      ((U l = X.filter (fun q ↦ ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2) ∧
        zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U l : Set (Fin d → ℤ)) ∧
        ∀ l' ∈ X \ U l, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) ∨
      (∃ t ∈ Finset.Icc 1 m, ∃ j ∈ H.P_set θ t, j ∉ QSet H ω γ ε₀ θ t ∧
        l ∈ omegaBlock H t j ∧ U l = omegaTildeBlock H t j ∧ U l ⊆ Λ)) := by
    simpa only [U, hl, ↓reduceDIte] using Classical.choose_spec (hU_ex l hl)
  let T : L2Op d := shiftedOp v ω φ_op ε (θ : ℂ) (v θ₀)
  let K_op : L2Op d := gluingKOp Λ X U φ_op ε T; let L_op : L2Op d := gluingLOp Λ U T
  have hzm : 2 * tameConst 2 (α₁ + α₀) * ‖ε‖ * κ₁⁻¹ *
      (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W_norm ≤ 1 / 2 := by
    have hc := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
    have h1 : 2 * tameConst 2 (α₁ + α₀) * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 ≤
        2 * tameConst 2 (α₁ + α₀) * ε₀ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_right h1 hW0).trans hb.zeroGood_small
  have hU_inv : ∀ l ∈ Λ, IsInvertibleOn (U l : Set (Fin d → ℤ)) T := fun l hl ↦ by
    rcases (hU_spec hl).2.2 with ⟨_, hU_zg, _⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩
    · exact (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
        (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).1
    · rw [hU_eq]; exact (hE_blk t htm θ j hjP hjQ).1
  have hB0 : 0 ≤ zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by
    have := (zeroGoodConst_pos (α₁ + α₀)).le; positivity
  have hN1_nn : 0 ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 := by positivity
  have hrowA {l : Fin d → ℤ} (hl : l ∈ Λ)
      (hU_zg : zeroGoodSet ω (θ : ℂ) θ₀ (deltaSeq γ ε₀ 0) (U l : Set (Fin d → ℤ)))
      (hU_dist : ∀ l' ∈ X \ U l, (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ ‖l - l'‖) :=
    gluing_row_bounds_zeroGood (U := U) (ε := ε) (T := T) hα₀_pos (by linarith) hW0 hB0 hN1_nn
      hW hl (sobolevNorm_greenOp_zeroGood_le hv (by positivity) hθ_mem hθ₀
        (deltaSeq_pos hγ hε₀ 0) hW0 hW hzm hU_zg).2 hU_dist
  have hrowB {l : Fin d → ℤ} (hl : l ∈ Λ) {t : ℕ} (htm : t ∈ Finset.Icc 1 m) {j : Fin d → ℝ}
      (hjP : j ∈ H.P_set θ t) (hjQ : j ∉ QSet H ω γ ε₀ θ t)
      (hU_eq : U l = omegaTildeBlock H t j) {r_in : ℝ} (hr : 0 ≤ r_in)
      (hdist : ∀ l' ∈ X \ U l, r_in ≤ ‖l - l'‖) := by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htm).1
    have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow ht1 (hA t htm)
    have hq := hjQ
    simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and, not_or, not_lt] at hq
    have hds := deltaSeq_pos hγ hε₀ t
    have hg0 : sobolevNorm 0 (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ)) T) ≤
        ENNReal.ofReal ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹) :=
      (hD_gz t htm θ j hjP (ne_of_gt (lt_of_lt_of_le hds hq.2))
        (ne_of_gt (lt_of_lt_of_le hds hq.1))).2.le
    have hBz_le : (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ ≤
        (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3) :=
      (ids_nonres_phase_inv_le hγ hε₀ hjP hjQ).trans (Real.rpow_le_rpow_of_exponent_ge hds
        (deltaSeq_lt_one hγ hγ1 hε₀ hδ0 t).le (by norm_num))
    have hdiam : ∀ x ∈ omegaTildeBlock H t j, ∀ y ∈ omegaTildeBlock H t j,
        ‖x - y‖ ≤ zetaTildeSeq H t := fun x hx y hy ↦ by
      have hsub : (intToReal x - j) - (intToReal y - j) = intToReal x - intToReal y := by abel
      rw [← norm_intToReal_sub, ← hsub]
      exact hgu.2.2.2.2.2.2 _ (mem_omegaTildeBlock.mp hx) _ (mem_omegaTildeBlock.mp hy)
    have hBz_nn : 0 ≤ (deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
        (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hds.le _)
        (inv_nonneg.mpr (torusComplexNorm_nonneg _))) (inv_nonneg.mpr (torusComplexNorm_nonneg _))
    exact And.intro hBz_le (gluing_row_bounds_block (U := U) (T := T)
      (B_pos := (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) hα₀_pos (by linarith) hε1
      hW0 hgu.2.1 (zetaTildeSeq_nonneg H _) hr hBz_nn (Real.rpow_nonneg hds.le _) hW hl
      (by simpa [hU_eq] using hdiam) hdist (by simpa [hU_eq] using hg0)
      (fun α hα ↦ by simpa [hU_eq] using ((hE_blk t htm θ j hjP hjQ).2 α hα).le))
  refine ⟨U, fun l hl ↦ ⟨(hU_spec hl).1, (hU_spec hl).2.1, hU_inv l hl⟩,
    inBlockOp_gluingKOp Λ X U φ_op ε T, inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T,
    gluing_L_comp_T_eq hΛX (fun l hl ↦ (hU_spec hl).1) (fun l hl ↦ (hU_spec hl).2.1) hvbdd hU_inv,
    ids_sobolevNorm_le_of_rows_inv (inBlockOp_gluingKOp Λ X U φ_op ε T) hdα₀ (fun l hl ↦ ?_),
    ids_sobolevNorm_le_of_rows_inv
      (inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T) hdα₀ (fun l hl ↦ ?_),
    fun α hα ↦ ids_sobolevNorm_le_of_rows_inv
      (inBlockOp_gluingKOp Λ X U φ_op ε T) hdα₀ (fun l hl ↦ ?_),
    fun α hα ↦ ids_sobolevNorm_le_of_rows_inv
      (inBlockOp_gluingLOp (fun l hl ↦ (hU_spec hl).2.1) T) hdα₀ (fun l hl ↦ ?_)⟩
  · have hl' := Finset.mem_coe.mp hl; rw [zero_add]
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, hlB, hU_eq, _⟩
    · refine (hrowA hl' hU_zg hU_dist).1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hc := (rowBoundConstA_pos α₁ α₀).le
      exact (mul_le_mul_of_nonneg_left (by gcongr) hRc_pos.le).trans hK0_A
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp htm).1)
      have hAt := hA (t' + 1) htm
      by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 t'
      · obtain ⟨_, hz2, _, _, hdist⟩ :=
          block_geom_c2 hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAt hc2
        refine ((hrowB hl' htm hjP hjQ hU_eq
          (r_in := (1 / 2) * (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 5)
          (by positivity) fun x hx ↦ hdist θ j hjP l hlB x
          (by rw [← hU_eq]; exact (Finset.mem_sdiff.mp hx).2)).2.1).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [le_inv_mul_iff₀ hRc_pos]
        exact (ids_caseB_K0_box_le (c := 201) (r := (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 3)
          (del := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₁_pos.le (by linarith) hW0
          (by norm_num) (by positivity)
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (t' + 1)) 5)
          (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (t' + 1)).le _)
          (zetaSeq_nonneg H _) hz2).trans ((hb.caseB_c2_small t').trans (hK0_B (t' + 1) htm))
      · obtain ⟨_, hz2, _, _, hdist⟩ :=
          block_geom_c1 hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAt
            ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 t').mp hc2)
        refine ((hrowB hl' htm hjP hjQ hU_eq
          (r_in := (1 / 2) * (scaleN τ γ ε₀ (t' + 1) : ℝ) ^ 3)
          (by positivity) fun x hx ↦ hdist θ j hjP l hlB x
          (by rw [← hU_eq]; exact (Finset.mem_sdiff.mp hx).2)).2.1).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [le_inv_mul_iff₀ hRc_pos]
        exact (ids_caseB_K0_box_le (c := 11 / 5) (r := (scaleN τ γ ε₀ (t' + 1) : ℝ))
          (del := (deltaSeq γ ε₀ (t' + 1)) ^ (-(7 : ℝ) / 3)) hα₁_pos.le (by linarith) hW0
          (by norm_num) (by positivity)
          (pow_pos (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (t' + 1)) 3)
          (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ (t' + 1)).le _)
          (zetaSeq_nonneg H _) hz2).trans ((hb.caseB_c1_small t').trans (hK0_B (t' + 1) htm))
  · have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, hU_sub⟩
    · refine ((hrowA hl' hU_zg hU_dist).2.2 0 ⟨le_rfl, hα₁_pos.le⟩).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hL0_A
    · rw [zero_add]
      refine ((hrowB hl' htm hjP hjQ hU_eq le_rfl fun _ _ ↦ norm_nonneg _).2.2.2.1).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hL0_B t htm j hjP hjQ (hU_eq ▸ hU_sub)
  · have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩
    · refine ((hrowA hl' hU_zg hU_dist).2.1 α ⟨hα.1.le, hα.2⟩).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hc := (rowBoundConstA_pos α₁ α₀).le
      exact (mul_le_mul_of_nonneg_left (by gcongr) hRc_pos.le).trans (hKp_A α hα)
    · obtain ⟨hBz_le, hrb⟩ := hrowB hl' htm hjP hjQ hU_eq le_rfl fun _ _ ↦ norm_nonneg _
      refine (hrb.2.1 α hα).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; have hCbB := (rowBoundConstB_pos α₁ α₀).le
      have hfac : 0 ≤ rowBoundConstB α₁ α₀ * W_norm * (zetaSeq H t) ^ α *
          (1 + zetaTildeSeq H t) ^ α₀ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCbB hW0) (Real.rpow_nonneg (zetaSeq_nonneg H t) _))
          (Real.rpow_nonneg (by linarith [zetaTildeSeq_nonneg H t]) _)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hfac)
        hRc_pos.le).trans (hKp_B t htm α hα)
  · have hl' := Finset.mem_coe.mp hl
    rcases (hU_spec hl').2.2 with ⟨_, hU_zg, hU_dist⟩ | ⟨t, htm, j, hjP, hjQ, _, hU_eq, _⟩
    · refine ((hrowA hl' hU_zg hU_dist).2.2 α ⟨hα.1.le, hα.2⟩).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hLp_A α hα
    · refine ((hrowB hl' htm hjP hjQ hU_eq le_rfl fun _ _ ↦ norm_nonneg _).2.2.2.2 α hα).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [le_inv_mul_iff₀ hRc_pos]; exact hLp_B t htm α hα

/-- Right-collar elimination on `G₁ := Ω̃_k^{s+1} \ Ω_k^{s+1}` inside `X := Ω̃_k^{s+1}` via
`transposeOp` and `right_collar_MN_exists`, without constructing a second multiscale hierarchy. -/
theorem ids_right_collar_MN_exists {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hτ : 0 < τ)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {ε₀ : ℝ}
    {s : ℕ} (hω : IsDiophantine τ γ ω)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hε₀ : 0 < ε₀) (hb : Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀)
    (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2)) (hE : E = v θ₀) (hθ0_eq : H.θ_seq 0 = θ₀)
    (hP : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hBs1 : ScalePropB H ω γ ε₀ (s + 1))
    (hCs1 : ScalePropC H ω γ ε₀ (s + 1))
    {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ (s + 1)) :
    let X := omegaTildeBlock H (s + 1) k
    let Z₀ := omegaBlock H (s + 1) k
    let G₁ := X \ Z₀
    let T := shiftedOp v ω φ ε (θ : ℂ) E
    ∃ M_right N_right : L2Op d,
      InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) M_right ∧
      InBlockOp (Z₀ : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) N_right ∧
      restrictSub T (X : Set (Fin d → ℤ)) ∘L M_right =
        restrictOp (G₁ : Set (Fin d → ℤ)) + N_right ∧
      sobolevNorm 0 M_right ≤ ENNReal.ofReal (2 * step23L0 d τ γ α₀ ε₀ s) ∧
      sobolevNorm α₁ M_right ≤ ENNReal.ofReal
        (tameConst 2 α₁ * (3 + neumannSeriesConst α₁) * (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
          (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
            step23LPos d τ γ α₀ ε₀ s)) ∧
      sobolevNorm α₁ N_right ≤ ENNReal.ofReal
        (tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
          (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
          (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s)) := by
  intro X Z₀ G₁ T
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hA_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t := fun t ht ↦ (hP t ht).propA
  have hB_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropB H ω γ ε₀ t := fun t ht ↦ (hP t ht).propB
  have hAC_s1 : ∀ t ∈ Finset.Icc 1 (s + 1), ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t := by
    intro t ht
    rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp ht).2 with hlt | rfl
    · have ht' : t ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩
      exact ⟨hA_prev t ht', (hP t ht').propC⟩
    · exact ⟨hAs1, hCs1⟩
  have hgoodG : IsGoodAtScale H ω γ ε₀ s θ G₁ := by
    simpa [G₁, X, Z₀] using isGoodAtScale_collar_of_abc (s := s + 1) (by omega) hAC_s1 hk
  have hStay : ∀ l ∈ G₁, ∀ q ∈ X, ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 →
      intToReal q ∈ QSet H ω γ ε₀ θ 0 → q ∈ G₁ := by
    have hA1 : ScalePropA H ω τ γ ε₀ 1 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact hAs1
      · exact hA_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩)
    have hB1 : ScalePropB H ω γ ε₀ 1 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact hBs1
      · exact hB_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩)
    intro l hl q hqX hlq hqQ
    simpa [G₁, Z₀] using stay_in_sdiff_blocks hd hω hτ hγ hγ1 hε₀ hδ0 hb.N_grow (hb.sep_dio 0)
      hA1 hB1 (S := {(s + 1, k)}) (by simp [hk, hAs1]) (by simpa [G₁, Z₀] using hl) hqX hlq hqQ
  let φ' : (Fin d → ℤ) → ℂ := fun m ↦ φ (-m)
  have hW' : sobolevNorm (α₁ + α₀) (hoppingOp φ') ≤ ENNReal.ofReal W_norm := by
    rw [← transposeOp_hoppingOp φ, sobolevNorm_transposeOp]; exact hW
  have hD_gz' : ∀ t ∈ Finset.Icc 1 s, ∀ θ' : ℝ, ∀ j ∈ H.P_set θ' t,
      torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t) ≠ 0 →
      torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t) ≠ 0 →
      IsInvertibleOn (omegaTildeBlock H t j : Set (Fin d → ℤ))
        (shiftedOp v ω φ' ε (θ' : ℂ) E) ∧
      sobolevNorm 0 (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
          (shiftedOp v ω φ' ε (θ' : ℂ) E)) <
        ENNReal.ofReal ((deltaSeq γ ε₀ t) ^ (-(1 : ℝ) / 15) *
          (torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq t))⁻¹ *
          (torusComplexNorm (((θ' + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq t))⁻¹) := by
    intro t ht θ' j hj h1 h2
    rw [← transposeOp_shiftedOp v ω φ ε (θ' : ℂ) E, isInvertibleOn_transposeOp_iff,
      ← transposeOp_greenOp, sobolevNorm_transposeOp]
    exact (hP t ht).propD.green_zero θ' j hj h1 h2
  have hE_blk' : ∀ t ∈ Finset.Icc 1 s, ∀ θ' : ℝ, ∀ j ∈ H.P_set θ' t, j ∉ QSet H ω γ ε₀ θ' t →
      IsInvertibleOn (omegaTildeBlock H t j : Set (Fin d → ℤ))
        (shiftedOp v ω φ' ε (θ' : ℂ) E) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α (greenOp (omegaTildeBlock H t j : Set (Fin d → ℤ))
          (shiftedOp v ω φ' ε (θ' : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H t) ^ α * (deltaSeq γ ε₀ t) ^ (-(7 : ℝ) / 3)) := by
    intro t ht θ' j hj hjQ
    obtain ⟨hinv, hgα⟩ := (hP t ht).propE.nonres_block θ' j hj hjQ
    refine ⟨?_, fun α hα ↦ ?_⟩
    · rw [← transposeOp_shiftedOp v ω φ ε (θ' : ℂ) E, isInvertibleOn_transposeOp_iff]; exact hinv
    · rw [← transposeOp_shiftedOp v ω φ ε (θ' : ℂ) E, ← transposeOp_greenOp,
        sobolevNorm_transposeOp]
      exact hgα α hα
  let K_base := (rowsConst d α₀).toReal * (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2))
  let K0_cap := if s = 0 then K_base * (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀) else 1 / 2
  have hK0_half : K0_cap ≤ 1 / 2 := by
    dsimp only [K0_cap, K_base]; split_ifs
    · rw [mul_assoc]; exact hb.caseA_K0_small
    · exact le_rfl
  obtain ⟨hζp1, hζp_ub⟩ := idsZetaPrev_ge_one hd hτ hγ hε₀ hδ0 hb.N_grow hA_prev
  obtain ⟨hL0_nn, hL0_le⟩ := idsL0Prev_le hdα₀ hτ hγ hε₀ hδ0 s
  obtain ⟨hKp1, hKp_le⟩ := idsKPosPrev_le d τ γ α₀ α₁ W_norm ε₀ s
  obtain ⟨hLp_ge, hLp_le⟩ := idsLPosPrev_le hdα₀ hτ hγ hγ1 hε₀ hδ0 s
  have hLp_nn : 0 ≤ idsLPosPrev d τ γ α₀ ε₀ s :=
    (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ 0).le _).trans hLp_ge
  obtain ⟨U, _, hK_blk, hL_blk, hgl, hK0, hL0, hKα, hLα⟩ :=
    ids_good_gluing_KL_exists hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 hω hW' hε₀ hb hε hθ₀ hE
      hθ0_eq hA_prev hB_prev hD_gz' hE_blk' Finset.sdiff_subset hgoodG hStay
      (K0_cap := K0_cap) (L0_cap := idsL0Prev d τ γ α₀ ε₀ s) (ζ_cap := idsZetaPrev H s)
      (K_pos_cap := idsKPosPrev d τ γ α₀ α₁ W_norm ε₀ s)
      (L_pos_cap := idsLPosPrev d τ γ α₀ ε₀ s)
      (by dsimp only [K0_cap, K_base]; split_ifs; · exact le_of_eq (by ring)
          · exact hb.caseA_K0_small)
      (fun t htm ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        dsimp only [K0_cap]; rw [ite_eq_right hs_ne]; norm_num)
      (by refine hb.caseA_L0_collar_lt.trans ?_
          dsimp only [idsL0Prev]; split_ifs; · exact le_rfl
          · exact delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s)
      (fun t htm j hjP hjQ _ ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        dsimp only [idsL0Prev]; rw [ite_eq_right hs_ne]
        exact mono_caseB_L0_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow ht1 hts
          (hA_prev t htm) (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hjP hjQ)
      (fun α hα ↦ hb.caseA_Kpos_small.trans
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hζp1 hα.1.le) hKp1))
      (fun t htm α hα ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        dsimp only [idsZetaPrev, idsKPosPrev]; rw [ite_eq_right hs_ne, ite_eq_right hs_ne]
        exact mono_caseB_Kp_le hd hτ hα₀_pos hγ hε₀ hδ0 hW0 hb.N_grow ht1 hts
          (hA_prev t htm) (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hα.1)
      (fun α hα ↦ (hb.caseA_L0_collar_lt.trans hLp_ge).trans
        (le_mul_of_one_le_left hLp_nn (Real.one_le_rpow hζp1 hα.1.le)))
      (fun t htm α hα ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        dsimp only [idsZetaPrev, idsLPosPrev]; rw [ite_eq_right hs_ne, ite_eq_right hs_ne]
        exact mono_caseB_Lp_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow ht1 hts
          (hA_prev t htm) (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hα.1)
  have hT_tr : transposeOp T = shiftedOp v ω φ' ε (θ : ℂ) E :=
    transposeOp_shiftedOp v ω φ ε (θ : ℂ) E
  let K_right := transposeOp (gluingKOp G₁ X U φ' ε (shiftedOp v ω φ' ε (θ : ℂ) E))
  let L_right := transposeOp (gluingLOp G₁ U (shiftedOp v ω φ' ε (θ : ℂ) E))
  have hK_r_blk : InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) K_right :=
    inBlockOp_transposeOp_iff.mpr hK_blk
  have hL_r_blk : InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) L_right :=
    inBlockOp_transposeOp_iff.mpr hL_blk
  have hgl_r : restrictSub T (X : Set (Fin d → ℤ)) ∘L L_right =
      restrictOp (G₁ : Set (Fin d → ℤ)) + K_right := by
    dsimp only [K_right, L_right]
    simpa only [← hT_tr, transposeOp_comp, transposeOp_restrictSub, transposeOp_transposeOp,
      transposeOp_add, transposeOp_restrictOp] using congrArg transposeOp hgl
  have hK0_r : sobolevNorm 0 K_right ≤ ENNReal.ofReal (1 / 2) := by
    rw [sobolevNorm_transposeOp]
    exact hK0.trans (ENNReal.ofReal_le_ofReal hK0_half)
  have hL0_r : sobolevNorm 0 L_right ≤ ENNReal.ofReal (idsL0Prev d τ γ α₀ ε₀ s) := by
    rw [sobolevNorm_transposeOp]
    exact hL0
  have hKα_r : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_right ≤
      ENNReal.ofReal ((idsZetaPrev H s) ^ α * idsKPosPrev d τ γ α₀ α₁ W_norm ε₀ s) := by
    intro α hα
    rw [sobolevNorm_transposeOp]
    exact hKα α hα
  have hLα_r : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_right ≤
      ENNReal.ofReal ((idsZetaPrev H s) ^ α * idsLPosPrev d τ γ α₀ ε₀ s) := by
    intro α hα
    rw [sobolevNorm_transposeOp]
    exact hLα α hα
  obtain ⟨M_right, N_right, hM_blk, hN_blk, hMN, _, _, hM0, hNα, hMα⟩ :=
    right_collar_MN_exists
      (Finset.union_sdiff_of_subset (intBlockOfTemplate_mono hAs1.B_sub_Btilde k)).symm
      disjoint_sdiff_self_right hK_r_blk hL_r_blk hgl_r hζp1 hL0_nn (zero_le_one.trans hKp1)
      hLp_nn hK0_r hL0_r hKα_r hLα_r
  have hα₁_mem : α₁ ∈ Set.Ioc (0 : ℝ) α₁ := ⟨hα₁_pos, le_rfl⟩
  have hζ_pow : (idsZetaPrev H s) ^ α₁ ≤ (4 * (scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ :=
    Real.rpow_le_rpow (zero_le_one.trans hζp1) hζp_ub hα₁_pos.le
  have hCt_nn : 0 ≤ tameConst 2 α₁ := (tameConst_pos (n := 2) (by omega) α₁).le
  have hCs_nn : 0 ≤ neumannSeriesConst α₁ := (neumannSeriesConst_pos α₁).le
  have hL0s_nn : 0 ≤ step23L0 d τ γ α₀ ε₀ s := hL0_nn.trans hL0_le
  have h1Ks_nn : 0 ≤ 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s := by
    linarith [one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ s]
  refine ⟨M_right, N_right, hM_blk, hN_blk, hMN,
    hM0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL0_le zero_le_two)), ?_, ?_⟩
  · refine (hMα α₁ hα₁_mem).trans (ENNReal.ofReal_le_ofReal ?_)
    have hinner : idsL0Prev d τ γ α₀ ε₀ s * (1 + idsKPosPrev d τ γ α₀ α₁ W_norm ε₀ s) +
        idsLPosPrev d τ γ α₀ ε₀ s ≤
        step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
          step23LPos d τ γ α₀ ε₀ s :=
      add_le_add (mul_le_mul hL0_le (add_le_add_right hKp_le 1) (by linarith) hL0s_nn) hLp_le
    have hmul := mul_le_mul hζ_pow hinner
      (add_nonneg (mul_nonneg hL0_nn (by linarith)) hLp_nn) (by positivity)
    rw [mul_assoc (tameConst 2 α₁ * (3 + neumannSeriesConst α₁)),
      mul_assoc (tameConst 2 α₁ * (3 + neumannSeriesConst α₁))]
    exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hCt_nn (by linarith))
  · refine (hNα α₁ hα₁_mem).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul := mul_le_mul hζ_pow (add_le_add_right hKp_le 1) (by linarith) (by positivity)
    rw [mul_assoc (tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2)),
      mul_assoc (tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2))]
    exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hCt_nn (by linarith))

end RightCollarGluing

end Papers.arxiv_2408_01913
