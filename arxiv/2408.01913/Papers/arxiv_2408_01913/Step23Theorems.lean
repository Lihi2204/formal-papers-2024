module

public import Papers.arxiv_2408_01913.Step23Assembly

/-!
# Multiscale Step 2 & Step 3 Theorems and Unified `ScalePropE` Induction

Proves the collar-elimination, block-reduction, truncated left-inverse, non-resonant enlarged-block
Green's function, and good-set Green's function theorems of Section 4.2 Steps 2–3 (base scale
`s = 0 → 1`) and Section 4.3 Steps 2–3 (inductive scale `s → s + 1`) of `arXiv:2408.01913v1`,
together with the arbitrary-separation variant `remt_sobolevNorm_greenOp_le` (also used in
Section 7) and the unified single-step induction `scalePropE_succ` with a scale-, energy-, and
phase-uniform smallness threshold `ε_bound > 0`.

## Main declarations

- **Unified single-step `ScalePropE` induction**: `scalePropE_succ`.
- **Base scale (`s = 0 → 1`)**: `step2_base_mn_exists`, `step2_base_tz_props`,
  `step2_base_leftInv_V_exists`, `step2_base_nonres_block`, `step3_base_good_set`.
- **Inductive scale (`s → s + 1`) & general phase separation**: `step2_succ_mn_exists`,
  `step2_succ_tz_props`, `step2_succ_leftInv_V_exists`, `remt_sobolevNorm_greenOp_le`,
  `step2_succ_nonres_block`, `step3_succ_good_set`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 4.2 Step 2 & Step 3 (Lemmas
`\label{mn}`, Theorem `\label{psq1}`, `\eqref{eq1}`–`\eqref{eq3}`,
Theorem `\label{1g}`, lines 1200–1600) and Section 4.3 Step 2 & Step 3 (Lemmas `\label{mn2}`,
Theorem `\label{psqs}`, Remark `\label{remt}`,
`\eqref{eql1}`–`\eqref{eql3}`, Theorem `\label{s+1gt}`, lines 2295–2680) of Yunfeng Shi and Li Wen,
*Green's function estimates for quasi-periodic operators on `ℤ^d` with power-law long-range
hopping* (`arXiv:2408.01913v1`).

## Formalization notes

Theorem `\label{1g}` and Theorem `\label{s+1gt}` of `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`)
are formalized with `max 1 (goodResonantSup ...)` in `ScalePropE.good_set` (matching
`ScaleBlocks.lean`) so the `0`-Sobolev upper bound remains positive when no enlarged block at scale
`s + 1` is contained in `Λ`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Core Collar Elimination, Constructive Block Inverse, and Good-Set Induction -/

section CoreStep23

variable {d : ℕ}

private def step23ZetaPrev (H : ScaleHierarchy d) (s : ℕ) : ℝ :=
  if s = 0 then 1 else zetaSeq H s

private def step23L0Prev (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) else step23L0 d τ γ α₀ ε₀ s

private def step23KPosPrev (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 else step23KPos d τ γ α₀ α₁ W_norm ε₀ s

private def step23LPosPrev (d : ℕ) (τ γ α₀ ε₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) else step23LPos d τ γ α₀ ε₀ s

private lemma step23ZetaPrev_zero (H : ScaleHierarchy d) : step23ZetaPrev H 0 = 1 := rfl

private lemma step23ZetaPrev_of_ne_zero (H : ScaleHierarchy d) {s : ℕ} (hs : s ≠ 0) :
    step23ZetaPrev H s = zetaSeq H s := ite_eq_right hs

private lemma step23L0Prev_zero (d : ℕ) (τ γ α₀ ε₀ : ℝ) :
    step23L0Prev d τ γ α₀ ε₀ 0 = (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) := rfl

private lemma step23L0Prev_of_ne_zero (d : ℕ) (τ γ α₀ ε₀ : ℝ) {s : ℕ} (hs : s ≠ 0) :
    step23L0Prev d τ γ α₀ ε₀ s = step23L0 d τ γ α₀ ε₀ s := ite_eq_right hs

private lemma step23KPosPrev_zero (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) :
    step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ 0 = 1 := rfl

private lemma step23KPosPrev_of_ne_zero (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) {s : ℕ} (hs : s ≠ 0) :
    step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s = step23KPos d τ γ α₀ α₁ W_norm ε₀ s := ite_eq_right hs

private lemma step23LPosPrev_zero (d : ℕ) (τ γ α₀ ε₀ : ℝ) :
    step23LPosPrev d τ γ α₀ ε₀ 0 = (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) := rfl

private lemma step23LPosPrev_of_ne_zero (d : ℕ) (τ γ α₀ ε₀ : ℝ) {s : ℕ} (hs : s ≠ 0) :
    step23LPosPrev d τ γ α₀ ε₀ s = step23LPos d τ γ α₀ ε₀ s := ite_eq_right hs

private lemma one_le_step23ZetaPrev (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {s : ℕ} (hA_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t) :
    1 ≤ step23ZetaPrev H s := by
  dsimp only [step23ZetaPrev]; split_ifs with hs0
  · exact le_rfl
  · exact (block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow (by omega)
      (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2.1

private lemma step23L0Prev_nonneg {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    0 ≤ step23L0Prev d τ γ α₀ ε₀ s := by
  dsimp only [step23L0Prev]; split_ifs
  · exact Real.rpow_nonneg (deltaSeq_pos hγ hε₀ 0).le _
  · exact step23L0_nonneg hdα₀ hτ hγ hε₀ hδ0 s

private lemma step23L0Prev_le {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    step23L0Prev d τ γ α₀ ε₀ s ≤ step23L0 d τ γ α₀ ε₀ s := by
  dsimp only [step23L0Prev]; split_ifs
  · exact delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s
  · exact le_rfl

private lemma one_le_step23KPosPrev (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) :
    1 ≤ step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s := by
  dsimp only [step23KPosPrev]; split_ifs
  · exact le_rfl
  · exact one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ s

private lemma step23KPosPrev_nonneg (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) :
    0 ≤ step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s :=
  zero_le_one.trans (one_le_step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s)

private lemma step23KPosPrev_le (d : ℕ) (τ γ α₀ α₁ W_norm ε₀ : ℝ) (s : ℕ) :
    step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s := by
  dsimp only [step23KPosPrev]; split_ifs
  · exact one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ s
  · exact le_rfl

private lemma step23LPosPrev_nonneg {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    0 ≤ step23LPosPrev d τ γ α₀ ε₀ s := by
  dsimp only [step23LPosPrev]; split_ifs
  · exact Real.rpow_nonneg (deltaSeq_pos hγ hε₀ 0).le _
  · exact step23LPos_nonneg hdα₀ hτ hγ hγ1 hε₀ hδ0 s

private lemma delta0_le_step23LPosPrev {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) ≤ step23LPosPrev d τ γ α₀ ε₀ s := by
  dsimp only [step23LPosPrev]; split_ifs
  · exact le_rfl
  · exact (delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s).trans
      (step23L0_le_step23LPos hγ hγ1 hε₀ hδ0 s)

private lemma step23LPosPrev_le {d : ℕ} {τ γ α₀ ε₀ : ℝ} (hdα₀ : (d : ℝ) < α₀) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    step23LPosPrev d τ γ α₀ ε₀ s ≤ step23LPos d τ γ α₀ ε₀ s := by
  dsimp only [step23LPosPrev]; split_ifs
  · exact (delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s).trans
      (step23L0_le_step23LPos hγ hγ1 hε₀ hδ0 s)
  · exact le_rfl

private lemma step2_collar_MN_core {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} {hv : IsCosineTypePotentialOn R κ₁ κ₂ v}
    {hd : 1 ≤ d} {hτ : 0 < τ} {hdα₀ : (d : ℝ) < α₀} {hα₀ : α₀ < τ} {hα₁ : 2200 * τ < α₁}
    {hγ : 0 < γ} {hγ1 : γ ≤ 1} {hκ₁ : 0 < κ₁} {hW0 : 0 ≤ W_norm}
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ}
    (ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ s)
    (hθ0_eq : H.θ_seq 0 = θ₀)
    (hC_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropC H ω γ ε₀ t)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hBs1 : ScalePropB H ω γ ε₀ (s + 1))
    (hCs1 : ScalePropC H ω γ ε₀ (s + 1))
    {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ (s + 1)) :
    ∃ M_op N_op K_op L_op : L2Op d,
      InBlockOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) M_op ∧
      InBlockOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) (omegaBlock H (s + 1) k : Set (Fin d → ℤ)) N_op ∧
      M_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E)
          (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) =
        restrictOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
          Set (Fin d → ℤ)) + N_op ∧
      sobolevNorm 0 N_op ≤ 1 ∧
      (s = 0 → sobolevNorm 0 N_op ≤ ENNReal.ofReal ((scaleN τ γ ε₀ 1 : ℝ) ^ (-α₁ + α₀))) ∧
      sobolevNorm 0 M_op ≤ ENNReal.ofReal (2 * step23L0Prev d τ γ α₀ ε₀ s) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α N_op ≤
        ENNReal.ofReal (tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
          (step23ZetaPrev H s) ^ α * (1 + step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s))) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α M_op ≤
        ENNReal.ofReal (tameConst 2 α₁ * (3 + neumannSeriesConst α₁) * (step23ZetaPrev H s) ^ α *
          (step23L0Prev d τ γ α₀ ε₀ s * (1 + step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s) +
            step23LPosPrev d τ γ α₀ ε₀ s))) ∧
      InBlockOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) K_op ∧
      InBlockOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) L_op ∧
      L_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E)
          (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) =
        restrictOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
          Set (Fin d → ℤ)) + K_op ∧
      sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2) ∧
      sobolevNorm 0 L_op ≤ ENNReal.ofReal (step23L0Prev d τ γ α₀ ε₀ s) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤
        ENNReal.ofReal ((step23ZetaPrev H s) ^ α * step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s)) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤
        ENNReal.ofReal ((step23ZetaPrev H s) ^ α * step23LPosPrev d τ γ α₀ ε₀ s)) := by
  let X := omegaTildeBlock H (s + 1) k
  let B := omegaBlock H (s + 1) k
  let G := X \ B
  have hω := ctx.hω; have hε₀ := ctx.hε₀; have hb := ctx.hb
  have hA_prev := ctx.hA; have hB_prev := ctx.hB
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hAC_s1 : ∀ t ∈ Finset.Icc 1 (s + 1), ScalePropA H ω τ γ ε₀ t ∧ ScalePropC H ω γ ε₀ t := by
    intro t ht
    rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp ht).2 with hlt | rfl
    · have ht' : t ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩
      exact ⟨hA_prev t ht', hC_prev t ht'⟩
    · exact ⟨hAs1, hCs1⟩
  have hgoodG : IsGoodAtScale H ω γ ε₀ s θ G := by
    simpa [G, X, B] using isGoodAtScale_collar_of_abc (s := s + 1) (by omega) hAC_s1 hk
  have hStay : ∀ l ∈ G, ∀ q ∈ X, ‖l - q‖ ≤ (scaleN τ γ ε₀ 1 : ℝ) / 2 →
      intToReal q ∈ QSet H ω γ ε₀ θ 0 → q ∈ G := by
    have hA1 : ScalePropA H ω τ γ ε₀ 1 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact hAs1
      · exact hA_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩)
    have hB1 : ScalePropB H ω γ ε₀ 1 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact hBs1
      · exact hB_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩)
    intro l hl q hqX hlq hqQ
    simpa [G, B] using stay_in_sdiff_blocks hd hω hτ hγ hγ1 hε₀ hδ0 hb.N_grow (hb.sep_dio 0) hA1
      hB1 (S := {(s + 1, k)}) (by simp [hk, hAs1]) (by simpa [G, B] using hl) hqX hlq hqQ
  let K_base := (rowsConst d α₀).toReal * (rowBoundConstA α₁ α₀ * ε₀ * W_norm *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2))
  let K0_cap := if s = 0 then K_base * (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀) else 1 / 2
  have hK0_half : K0_cap ≤ 1 / 2 := by
    dsimp only [K0_cap, K_base]; split_ifs
    · rw [mul_assoc]; exact hb.caseA_K0_small
    · exact le_rfl
  have hζp1 : 1 ≤ step23ZetaPrev H s :=
    one_le_step23ZetaPrev hd hτ hγ hε₀ hδ0 hb.N_grow hA_prev
  have hL0_nn : 0 ≤ step23L0Prev d τ γ α₀ ε₀ s :=
    step23L0Prev_nonneg hdα₀ hτ hγ hε₀ hδ0 s
  have hKp1 : 1 ≤ step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s :=
    one_le_step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s
  have hLp_nn : 0 ≤ step23LPosPrev d τ γ α₀ ε₀ s :=
    step23LPosPrev_nonneg hdα₀ hτ hγ hγ1 hε₀ hδ0 s
  have hLp_ge : (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15) ≤ step23LPosPrev d τ γ α₀ ε₀ s :=
    delta0_le_step23LPosPrev hdα₀ hτ hγ hγ1 hε₀ hδ0 s
  obtain ⟨K_op, L_op, hK_blk, hL_blk, hgl, hK0, hL0, hKα, hLα⟩ :=
    gluing_good_subset_bounds ctx hθ0_eq (X := X) (Λ := G) Finset.sdiff_subset hgoodG hStay
      (K0_cap := K0_cap) (L0_cap := step23L0Prev d τ γ α₀ ε₀ s) (ζ_cap := step23ZetaPrev H s)
      (K_pos_cap := step23KPosPrev d τ γ α₀ α₁ W_norm ε₀ s)
      (L_pos_cap := step23LPosPrev d τ γ α₀ ε₀ s)
      (by dsimp only [K0_cap, K_base]; split_ifs; · exact le_of_eq (by ring)
          · exact hb.caseA_K0_small)
      (fun t htm ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm
        have hs_ne : s ≠ 0 := by omega
        dsimp only [K0_cap]; rw [ite_eq_right hs_ne]; norm_num)
      (by refine hb.caseA_L0_collar_lt.trans ?_
          dsimp only [step23L0Prev]; split_ifs; · exact le_rfl
          · exact delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 s)
      (fun t htm j hjP hjQ _ ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        rw [step23L0Prev_of_ne_zero _ _ _ _ _ hs_ne]
        exact mono_caseB_L0_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow ht1 hts
          (hA_prev t htm) (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hjP hjQ)
      (fun α hα ↦ hb.caseA_Kpos_small.trans
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hζp1 hα.1.le) hKp1))
      (fun t htm α hα ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        rw [step23ZetaPrev_of_ne_zero _ hs_ne, step23KPosPrev_of_ne_zero _ _ _ _ _ _ _ hs_ne]
        exact mono_caseB_Kp_le hd hτ hα₀_pos hγ hε₀ hδ0 hW0 hb.N_grow ht1 hts
          (hA_prev t htm) (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hα.1)
      (fun α hα ↦ (hb.caseA_L0_collar_lt.trans hLp_ge).trans
        (le_mul_of_one_le_left hLp_nn (Real.one_le_rpow hζp1 hα.1.le)))
      (fun t htm α hα ↦ by
        obtain ⟨ht1, hts⟩ := Finset.mem_Icc.mp htm; have hs_ne : s ≠ 0 := by omega
        rw [step23ZetaPrev_of_ne_zero _ hs_ne, step23LPosPrev_of_ne_zero _ _ _ _ _ hs_ne]
        exact mono_caseB_Lp_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow ht1 hts
          (hA_prev t htm) (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hα.1)
  have hK0_half_norm : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2) :=
    hK0.trans (ENNReal.ofReal_le_ofReal hK0_half)
  obtain ⟨M_op, N_op, hM_blk, hN_blk, hMN, hN0_two, hN0_one, hM0, hNα, hMα⟩ :=
    gluing_collar_MN_exists
      (Finset.union_sdiff_of_subset (intBlockOfTemplate_mono hAs1.B_sub_Btilde k)).symm
      disjoint_sdiff_self_right hK_blk hL_blk hgl hζp1 hL0_nn (zero_le_one.trans hKp1) hLp_nn
      hK0_half_norm hL0 hKα hLα
  refine ⟨M_op, N_op, K_op, L_op, hM_blk, hN_blk, hMN, hN0_one, fun hs0 ↦ ?_, hM0, hNα, hMα,
    hK_blk, hL_blk, hgl, hK0_half_norm, hL0, hKα, hLα⟩
  subst hs0; have hK0' : sobolevNorm 0 K_op ≤ ENNReal.ofReal
      (K_base * (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀)) := by simpa [K0_cap] using hK0
  refine (hN0_two.trans (mul_le_mul' le_rfl hK0')).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; refine ENNReal.ofReal_le_ofReal ?_
  have hd0_eq := eps0_mul_delta0_inv_sq hγ hε₀
  have hN1_pos : (0 : ℝ) < (scaleN τ γ ε₀ 1 : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 1
  have hr1 := Real.rpow_le_rpow_of_nonpos (div_pos hN1_pos zero_lt_two)
    (by linarith : (scaleN τ γ ε₀ 1 : ℝ) / 2 ≤ 1 + (scaleN τ γ ε₀ 1 : ℝ) / 2)
    (by linarith : -α₁ + α₀ ≤ 0)
  have hr2 : ((scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀) =
      (2 : ℝ) ^ (α₁ - α₀) * (scaleN τ γ ε₀ 1 : ℝ) ^ (-α₁ + α₀) := by
    rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr zero_le_two) hN1_pos.le,
      ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two,
      show (-1 : ℝ) * (-α₁ + α₀) = α₁ - α₀ by ring]
  have hcb := (rowBoundConstA_pos α₁ α₀).le; have hzg := (zeroGoodConst_pos (α₁ + α₀)).le
  have hKb_nn : 0 ≤ K_base := mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hcb hε₀.le) hW0)
      (mul_nonneg (mul_nonneg hzg (inv_nonneg.mpr hκ₁.le)) (sq_nonneg _)))
  calc 2 * (K_base * (1 + (scaleN τ γ ε₀ 1 : ℝ) / 2) ^ (-α₁ + α₀))
      ≤ 2 * (K_base * ((2 : ℝ) ^ (α₁ - α₀) * (scaleN τ γ ε₀ 1 : ℝ) ^ (-α₁ + α₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr1.trans_eq hr2) hKb_nn)
            zero_le_two
    _ = (2 * (rowsConst d α₀).toReal * rowBoundConstA α₁ α₀ * W_norm *
          zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (2 : ℝ) ^ (α₁ - α₀) *
          (deltaSeq γ ε₀ 0) ^ (28 : ℝ)) * (scaleN τ γ ε₀ 1 : ℝ) ^ (-α₁ + α₀) := by
        dsimp only [K_base]; rw [← hd0_eq]; ring
    _ ≤ 1 * (scaleN τ γ ε₀ 1 : ℝ) ^ (-α₁ + α₀) :=
        mul_le_mul_of_nonneg_right hb.caseA_N0_le_one (Real.rpow_nonneg hN1_pos.le _)
    _ = _ := one_mul _

private lemma remt_small_aux {d : ℕ} {τ γ α₀ α₁ W_norm R ε₀ z1 zp Kp BX0 : ℝ} {v : ℂ → ℂ} {s : ℕ}
    (hτ : 0 < τ) (hα₁ : 0 < α₁) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hW0 : 0 ≤ W_norm) (hz1_N : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ z1) (hz1_1 : 1 ≤ z1) (hzp_1 : 1 ≤ zp)
    (hzp_ub : zp ^ α₁ ≤ (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁))
    (hKp_le : Kp ≤ step23KPos d τ γ α₀ α₁ W_norm ε₀ s) (hBX0_nn : 0 ≤ BX0)
    (hBX0_31 : BX0 ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15))
    (hrat : (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
      (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 6) < 1)
    (hli : 2 * constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) *
      (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) * (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 10) < 1) :
    constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) * (1 + Kp) *
      (1 + z1) ^ (-α₁) * zp ^ α₁ * BX0 ≤ 1 / 2 := by
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hNs_pos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 s
  have hNs1_pos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 (s + 1)
  have hCs_nn := (constructiveSmallConst_pos α₁).le
  have hTv_nn : 0 ≤ W_norm + 2 * stripSupNorm R v := by linarith [stripSupNorm_nonneg R v]
  have h1 : (1 + z1) ^ (-α₁) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) :=
    Real.rpow_le_rpow_of_nonpos hNs1_pos (by linarith) (by linarith)
  have hδ_split : (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) =
      (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 6) * (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hds1]; congr 1; norm_num
  have hmul1 : constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) * (1 + Kp) ≤
      constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) *
        (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hKp_le 1) (mul_nonneg hCs_nn hTv_nn)
  have hmul2 : (1 + z1) ^ (-α₁) * zp ^ α₁ * BX0 ≤
      ((201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
        (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 6)) *
      (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 10) :=
    (mul_le_mul (mul_le_mul h1 hzp_ub (Real.rpow_nonneg (zero_le_one.trans hzp_1) _)
      (Real.rpow_nonneg hNs1_pos.le _)) (hBX0_31.trans_eq hδ_split) hBX0_nn
      (mul_nonneg (Real.rpow_nonneg hNs1_pos.le _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hNs_pos.le _)))).trans_eq
      (by ring)
  have hprod_nn : 0 ≤ (1 + z1) ^ (-α₁) * zp ^ α₁ * BX0 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (zero_le_one.trans hzp_1) _)) hBX0_nn
  have hrhs_nn : 0 ≤ (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
      (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 6) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hNs_pos.le _)) (Real.rpow_nonneg hNs1_pos.le _))
      (Real.rpow_nonneg hds1.le _)
  have h1Ks_nn : 0 ≤ 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s :=
    add_nonneg zero_le_one (step23KPos_nonneg d τ γ α₀ α₁ W_norm ε₀ s)
  calc _ = (constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) * (1 + Kp)) *
          ((1 + z1) ^ (-α₁) * zp ^ α₁ * BX0) := by ring
    _ ≤ (constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) *
          (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) * (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 10)) *
        ((201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
          (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 6)) :=
        (mul_le_mul hmul1 hmul2 hprod_nn (mul_nonneg (mul_nonneg hCs_nn hTv_nn) h1Ks_nn)).trans_eq
          (by ring)
    _ ≤ (1 / 2) * 1 := mul_le_mul (by linarith) hrat.le hrhs_nn (by norm_num)
    _ = 1 / 2 := mul_one _

private lemma remt_algebraic_step {Cb Tv Kp L0 Lp Ks L0s Lps BX0 zα d15 d3 M1 : ℝ}
    (hCb : 0 ≤ Cb) (hTv : 0 ≤ Tv) (hKp : 0 ≤ Kp) (hKs : 0 ≤ Ks)
    (hL0 : 0 ≤ L0) (hLp : 0 ≤ Lp) (hL0s : 0 ≤ L0s) (hLps : 0 ≤ Lps)
    (hBX0 : 0 ≤ BX0) (hzα : 0 < zα) (hM1 : 0 < M1)
    (hKp_le : Kp ≤ Ks) (hL0_le : L0 ≤ L0s) (hLp_le : Lp ≤ Lps)
    (h1BX0 : 1 + BX0 ≤ 2 * d15 * M1)
    (hsob : Cb * Tv * (1 + Ks) * (1 + L0s * (1 + Ks) + Lps) * 2 * d15 < d3) :
    Cb * zα * Tv * (1 + Kp) * (1 + L0 * (1 + Kp) + Lp) * (1 + BX0) < zα * d3 * M1 := by
  have h1Ks : 0 ≤ 1 + Ks := by linarith
  have h1L_s : 0 ≤ 1 + L0s * (1 + Ks) + Lps := add_nonneg (add_nonneg zero_le_one
    (mul_nonneg hL0s h1Ks)) hLps
  have hinner : (1 + Kp) * (1 + L0 * (1 + Kp) + Lp) ≤
      (1 + Ks) * (1 + L0s * (1 + Ks) + Lps) :=
    mul_le_mul (by linarith) (add_le_add (add_le_add_right
      (mul_le_mul hL0_le (by linarith) (by linarith) hL0s) 1) hLp_le)
      (add_nonneg (add_nonneg zero_le_one (mul_nonneg hL0 (by linarith))) hLp) h1Ks
  have hpre : Cb * Tv * ((1 + Kp) * (1 + L0 * (1 + Kp) + Lp)) ≤
      Cb * Tv * ((1 + Ks) * (1 + L0s * (1 + Ks) + Lps)) :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg hCb hTv)
  have hmain : Cb * Tv * ((1 + Kp) * (1 + L0 * (1 + Kp) + Lp)) * (1 + BX0) < d3 * M1 := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hsob hM1)
    exact (mul_le_mul hpre h1BX0 (by linarith)
      (mul_nonneg (mul_nonneg hCb hTv) (mul_nonneg h1Ks h1L_s))).trans_eq (by ring)
  calc Cb * zα * Tv * (1 + Kp) * (1 + L0 * (1 + Kp) + Lp) * (1 + BX0)
      = zα * (Cb * Tv * ((1 + Kp) * (1 + L0 * (1 + Kp) + Lp)) * (1 + BX0)) := by ring
    _ < zα * (d3 * M1) := mul_lt_mul_of_pos_left hmain hzα
    _ = zα * d3 * M1 := (mul_assoc _ _ _).symm

private lemma remt_core {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    {hv : IsCosineTypePotentialOn R κ₁ κ₂ v} {hd : 1 ≤ d} {hτ : 0 < τ} {hdα₀ : (d : ℝ) < α₀}
    {hα₀ : α₀ < τ} {hα₁ : 2200 * τ < α₁} {hγ : 0 < γ} {hγ1 : γ ≤ 1} {hκ₁ : 0 < κ₁}
    {hW0 : 0 ≤ W_norm} {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ}
    (ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ s)
    (hθ0_eq : H.θ_seq 0 = θ₀)
    (hC_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropC H ω γ ε₀ t)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hBs1 : ScalePropB H ω γ ε₀ (s + 1))
    (hCs1 : ScalePropC H ω γ ε₀ (s + 1)) (hDs1 : ScalePropD H R v ω φ ε E γ ε₀ (s + 1))
    {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ (s + 1))
    {A : ℝ} (hA_pos : 0 < A) (hA_ge : deltaSeq γ ε₀ (s + 1) ≤ A)
    (hminus : A ≤ torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1)))
    (hplus : A ≤ torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1))) :
    IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) *
          max 1 (A⁻¹ ^ 2)) := by
  obtain ⟨_, _, K_op, L_op, _, _, _, _, _, _, _, _, hK_blk, hL_blk, hgl, hK0, hL0, hKα, hLα⟩ :=
    step2_collar_MN_core ctx hθ0_eq hC_prev hAs1 hBs1 hCs1 hk
  have hW := ctx.hW; have hε₀ := ctx.hε₀; have hb := ctx.hb; have hε := ctx.hε
  have hθ₀ := ctx.hθ₀; have hE := ctx.hE; have hA_prev := ctx.hA
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  have hθ_mem : (θ : ℂ) ∈ complexStrip R := mem_complexStrip.mpr (by simp [hR.le])
  obtain ⟨hinv, hg0⟩ := hDs1.green_zero θ k hk (ne_of_gt (lt_of_lt_of_le hA_pos hminus))
    (ne_of_gt (lt_of_lt_of_le hA_pos hplus))
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hAinv_nn : 0 ≤ A⁻¹ := inv_nonneg.mpr hA_pos.le
  obtain ⟨B_X0, hBX0_def⟩ :
      ∃ b : ℝ, b = (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * A⁻¹ ^ 2 := ⟨_, rfl⟩
  have hBX0_nn : 0 ≤ B_X0 := by
    rw [hBX0_def]; exact mul_nonneg (Real.rpow_nonneg hds1.le _) (sq_nonneg _)
  have hGX0 : sobolevNorm 0 (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) (v θ₀))) ≤ ENNReal.ofReal B_X0 := by
    rw [← hE]
    refine hg0.le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 := Real.rpow_nonneg hds1.le (-(1 : ℝ) / 15)
    calc _ ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * A⁻¹ * A⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hA_pos hminus) h4)
            (inv_anti₀ hA_pos hplus) (inv_nonneg.mpr (torusComplexNorm_nonneg _))
            (mul_nonneg h4 hAinv_nn)
      _ = B_X0 := by rw [hBX0_def]; ring
  have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAs1
  have hζp1 : 1 ≤ step23ZetaPrev H s :=
    one_le_step23ZetaPrev hd hτ hγ hε₀ hδ0 hb.N_grow hA_prev
  have hζ_le_s1 : step23ZetaPrev H s ≤ zetaSeq H (s + 1) := by
    dsimp only [step23ZetaPrev]; split_ifs
    · exact hgu.2.1
    · exact zetaSeq_mono_of_propA hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) (by omega)
        (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hAs1
  have hBX0_31 : B_X0 ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) := by
    have hinv_le : A⁻¹ ^ 2 ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hds1.le, Real.rpow_natCast,
        ← inv_pow]
      exact pow_le_pow_left₀ hAinv_nn (inv_anti₀ hds1 hA_ge) 2
    calc B_X0 = (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * A⁻¹ ^ 2 := hBX0_def
      _ ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * (deltaSeq γ ε₀ (s + 1)) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hds1.le _)
      _ = _ := by rw [← Real.rpow_add hds1]; congr 1; norm_num
  have hKp_nn := step23KPosPrev_nonneg d τ γ α₀ α₁ W_norm ε₀ s
  have hL0_nn := step23L0Prev_nonneg hdα₀ hτ hγ hε₀ hδ0 s
  have hLp_nn := step23LPosPrev_nonneg hdα₀ hτ hγ hγ1 hε₀ hδ0 s
  have hL0_le := step23L0Prev_le hdα₀ hτ hγ hε₀ hδ0 s
  have hKp_le := step23KPosPrev_le d τ γ α₀ α₁ W_norm ε₀ s
  have hLp_le := step23LPosPrev_le hdα₀ hτ hγ hγ1 hε₀ hδ0 s
  have hzp_ub : (step23ZetaPrev H s) ^ α₁ ≤ (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) := by
    have hNs_pos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 s
    dsimp only [step23ZetaPrev]; split_ifs
    · rw [Real.one_rpow]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hα₁_pos.le)
        (Real.one_le_rpow (by exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0 s) (by positivity))
    · have hub := (block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow (by omega)
        (hA_prev s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2.2.2.1
      calc (zetaSeq H s) ^ α₁ ≤ (201 * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ α₁ :=
            Real.rpow_le_rpow (zetaSeq_nonneg H s) hub hα₁_pos.le
        _ = (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) := by
            rw [Real.mul_rpow (by norm_num) (pow_nonneg hNs_pos.le 3), ← Real.rpow_natCast _ 3,
              ← Real.rpow_mul hNs_pos.le]; push_cast; rfl
  have hsmall := remt_small_aux hτ hα₁_pos hγ hε₀ hδ0 hW0 hgu.1 hgu.2.1 hζp1 hzp_ub hKp_le hBX0_nn
    hBX0_31 (hb.remt_delta_ratio_lt s) (hb.remt_leftInv_lt s)
  have hinv_v : IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) (v θ₀)) := by rw [← hE]; exact hinv
  have hgl_v : L_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) (v θ₀))
      (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) =
      restrictOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) + K_op := by rw [← hE]; exact hgl
  have hcb := constructive_block_sobolev_bound_shiftedOp (ω := ω) hper hana.continuousOn hθ_mem
    (complexStrip_mono (by linarith : R / 2 ≤ R) hθ₀) (hε.trans hb.eps_le_one) hα₁_pos hW0
    ((sobolevNorm_mono (by linarith : α₁ ≤ α₁ + α₀) (hoppingOp φ)).trans hW)
    (Finset.union_sdiff_of_subset (intBlockOfTemplate_mono hAs1.B_sub_Btilde k)).symm
    disjoint_sdiff_self_right (ζ := zetaSeq H (s + 1)) hζp1 hζ_le_s1
    (fun b hbB ↦ by rw [← intToReal_def b]; exact hgu.2.2.2.2.2.1 θ k hk b hbB)
    hBX0_nn hL0_nn hKp_nn hLp_nn hinv_v hGX0 hK_blk hL_blk hgl_v hK0 hL0 hKα hLα hsmall
  have hmax1_pos : 0 < max 1 (A⁻¹ ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h1BX0 : 1 + B_X0 ≤ 2 * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * max 1 (A⁻¹ ^ 2) := by
    have h1_le : 1 ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * max (1 : ℝ) (A⁻¹ ^ 2) :=
      one_le_mul_of_one_le_of_one_le
        (delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -(1 : ℝ) / 15) (by norm_num) (s + 1))
        (le_max_left (1 : ℝ) (A⁻¹ ^ 2))
    have hB_le : B_X0 ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * max 1 (A⁻¹ ^ 2) := by
      rw [hBX0_def]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (Real.rpow_nonneg hds1.le _)
    linarith
  refine ⟨hinv, fun α hα ↦ ?_⟩
  rw [hE, omegaTildeBlock_def]
  have hζ1_pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hgu.2.1) α
  have hrhs_pos : 0 < (zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) *
      max 1 (A⁻¹ ^ 2) :=
    mul_pos (mul_pos hζ1_pos (Real.rpow_pos_of_pos hds1 (-(1 : ℝ) / 3))) hmax1_pos
  exact (hcb α hα).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr
    (remt_algebraic_step (constructiveBlockConst_pos α₁).le
      (by linarith [stripSupNorm_nonneg R v]) hKp_nn
      (step23KPos_nonneg d τ γ α₀ α₁ W_norm ε₀ s) hL0_nn hLp_nn
      (step23L0_nonneg hdα₀ hτ hγ hε₀ hδ0 s) (step23LPos_nonneg hdα₀ hτ hγ hγ1 hε₀ hδ0 s)
      hBX0_nn hζ1_pos hmax1_pos hKp_le hL0_le hLp_le h1BX0 (hb.remt_sobolev_lt s)))

private lemma Step23Ctx.ofPredAndSucc {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hτ : 0 < τ) (hdα₀ : (d : ℝ) < α₀)
    (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hκ₁ : 0 < κ₁)
    (hW0 : 0 ≤ W_norm) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ}
    (hω : IsDiophantine τ γ ω) (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hε₀ : 0 < ε₀) (hb : Step23EpsBounds d τ γ α₀ α₁ κ₁ W_norm R v ε₀)
    (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2)) (hE : E = v θ₀)
    (hP : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hBs1 : ScalePropB H ω γ ε₀ (s + 1))
    (hDs1 : ScalePropD H R v ω φ ε E γ ε₀ (s + 1))
    (hEs1 : ∀ θ' : ℝ, ∀ j ∈ H.P_set θ' (s + 1), j ∉ QSet H ω γ ε₀ θ' (s + 1) →
      IsInvertibleOn (omegaTildeBlock H (s + 1) j : Set (Fin d → ℤ))
        (shiftedOp v ω φ ε (θ' : ℂ) E) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) j : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ' : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3))) :
    Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ (s + 1) := by
  have lift {P : ℕ → Prop} (hp : ∀ t ∈ Finset.Icc 1 s, P t) (hs1 : P (s + 1)) :
      ∀ t ∈ Finset.Icc 1 (s + 1), P t := fun t ht ↦ by
    rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp ht).2 with hlt | rfl
    · exact hp t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_of_lt_succ hlt⟩)
    · exact hs1
  exact ⟨hω, hW, hε₀, hb, hε, hθ₀, hE,
    lift (fun t ht ↦ (hP t ht).propA) hAs1, lift (fun t ht ↦ (hP t ht).propB) hBs1,
    lift (fun t ht ↦ (hP t ht).propD) hDs1, lift (fun t ht ↦ (hP t ht).propE.nonres_block) hEs1⟩

private lemma step3_good_set_core {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    {hv : IsCosineTypePotentialOn R κ₁ κ₂ v} {hd : 1 ≤ d} {hτ : 0 < τ} {hdα₀ : (d : ℝ) < α₀}
    {hα₀ : α₀ < τ} {hα₁ : 2200 * τ < α₁} {hγ : 0 < γ} {hγ1 : γ ≤ 1} {hκ₁ : 0 < κ₁}
    {hW0 : 0 ≤ W_norm} {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ}
    (ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ (s + 1))
    (hθ0_eq : H.θ_seq 0 = θ₀)
    {θ : ℝ} {Λ : Finset (Fin d → ℤ)} (hgood : IsGoodAtScale H ω γ ε₀ (s + 1) θ Λ) :
    IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
      ENNReal.ofReal ((deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) *
        max 1 (goodResonantSup H ω θ (s + 1) Λ)) ∧
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
      ENNReal.ofReal ((deltaSeq γ ε₀ (s + 1)) ^ (-(32 : ℝ) / 15)) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
  have hε₀ := ctx.hε₀; have hb := ctx.hb; have hA_all := ctx.hA
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hds := deltaSeq_pos hγ hε₀ s; have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hAs1 := hA_all (s + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hζ1 := (block_geom_uniform hd hτ hγ hε₀ hδ0 hb.N_grow (by omega) hAs1).2.1
  have hRc := one_le_rowsConst_toReal d hdα₀; have hRc0 : 0 ≤ (rowsConst d α₀).toReal := by linarith
  let B_base := (rowsConst d α₀).toReal *
    (zeroGoodConst (α₁ + α₀) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2)
  let M_sup := max 1 (goodResonantSup H ω θ (s + 1) Λ)
  let B_curr := (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
    (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * M_sup
  let L0_cap := max B_base (max (step23L0 d τ γ α₀ ε₀ s) B_curr)
  have hM_sup_ge1 : 1 ≤ M_sup := le_max_left 1 _
  have hM_sup_le_d2 : M_sup ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-2 : ℝ) := by
    refine max_le (delta_neg_ge_one hγ hγ1 hε₀ hδ0 (r := -2) (by norm_num) (s + 1))
      (goodResonantSup_le (Real.rpow_nonneg hds1.le _) fun j hjP hsub ↦ ?_)
    have hnot := hgood.2 j hjP hsub
    simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hjP, true_and,
      not_or, not_lt] at hnot
    have h2 := inv_nonneg.mpr
      (torusComplexNorm_nonneg (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq (s + 1)))
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hds1.le,
      Real.rpow_natCast, sq, mul_inv]
    exact mul_le_mul (inv_anti₀ hds1 hnot.2) (inv_anti₀ hds1 hnot.1) h2 (inv_nonneg.mpr hds1.le)
  have hL0_le_s1 : L0_cap ≤ step23L0 d τ γ α₀ ε₀ (s + 1) := by
    refine max_le (hb.caseA_L0_collar_lt.trans (delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 (s + 1)))
      (max_le ?_ ?_)
    · have hNs : (scaleN τ γ ε₀ s : ℝ) ^ 5 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (scaleN_mono_of_five_lt hτ hγ hε₀ hδ0 hb.N_grow (Nat.le_succ s))) 5
      have hδs := Real.rpow_le_rpow_of_nonpos hds1
        (deltaSeq_antitone hγ hε₀ hδ0 (Nat.le_succ s)) (by norm_num : -(31 : ℝ) / 15 ≤ 0)
      rw [step23L0_def, step23L0_def]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 5) hNs hα₀_pos.le)
        (mul_nonneg hRc0 (Real.rpow_nonneg (by norm_num) _))) hδs
        (Real.rpow_nonneg hds.le _) (mul_nonneg (mul_nonneg hRc0 (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) _))
    · dsimp only [B_curr]; rw [step23L0_def]
      have hpre : 0 ≤ (rowsConst d α₀).toReal * 4 ^ α₀ *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) :=
        mul_nonneg (mul_nonneg (mul_nonneg hRc0 (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) _)) (Real.rpow_nonneg hds1.le _)
      calc _ ≤ (rowsConst d α₀).toReal * 4 ^ α₀ * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
              ((deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * (deltaSeq γ ε₀ (s + 1)) ^ (-2 : ℝ)) :=
            (mul_le_mul_of_nonneg_left hM_sup_le_d2 hpre).trans_eq (by ring)
        _ = _ := by rw [← Real.rpow_add hds1]; congr 2; norm_num
  have hB_base_nn : 0 ≤ B_base := mul_nonneg hRc0
    (mul_nonneg (mul_nonneg (zeroGoodConst_pos _).le (inv_nonneg.mpr hκ₁.le)) (sq_nonneg _))
  obtain ⟨K_op, L_op, hK_blk, hL_blk, hgl, hK0, hL0, hKα, hLα⟩ :=
    gluing_good_subset_bounds ctx hθ0_eq Subset.rfl hgood (fun _ _ _ hq _ _ ↦ hq)
      (K0_cap := 1 / 2) (L0_cap := L0_cap) (ζ_cap := zetaSeq H (s + 1))
      (K_pos_cap := step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1))
      (L_pos_cap := step23LPos d τ γ α₀ ε₀ (s + 1))
      hb.caseA_K0_small (fun _ _ ↦ by norm_num) (le_max_left _ _)
      (fun t htm j hjP hjQ hsub ↦ by
        rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp htm).2 with hlt | rfl
        · have ht1 := (Finset.mem_Icc.mp htm).1
          exact (mono_caseB_L0_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow ht1
            (Nat.le_of_lt_succ hlt) (hA_all t htm)
            (hA_all s (Finset.mem_Icc.mpr ⟨by omega, Nat.le_succ s⟩)) hjP hjQ).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
          have hzt := (mono_scale_cap hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow
            (by omega) le_rfl hAs1 hAs1).2.1
          have hgr := (le_goodResonantSup_of_isGoodAtScale hgood hds1 hjP hsub).trans
            (le_max_right 1 _)
          have hprod : (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) *
              (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) - H.θ_seq (s + 1)))⁻¹ *
              (torusComplexNorm (((θ + realDotOmega j ω : ℝ) : ℂ) + H.θ_seq (s + 1)))⁻¹ ≤
              (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * M_sup := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgr (Real.rpow_nonneg hds1.le _)
          dsimp only [B_curr, M_sup]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul hzt hprod
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hds1.le _)
              (inv_nonneg.mpr (torusComplexNorm_nonneg _)))
              (inv_nonneg.mpr (torusComplexNorm_nonneg _)))
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) _))) hRc0).trans_eq (by ring))
      (fun α hα ↦ hb.caseA_Kpos_small.trans
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hζ1 hα.1.le)
          (one_le_step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1))))
      (fun t htm α hα ↦ mono_caseB_Kp_le hd hτ hα₀_pos hγ hε₀ hδ0 hW0 hb.N_grow
        (Finset.mem_Icc.mp htm).1 (Finset.mem_Icc.mp htm).2 (hA_all t htm) hAs1 hα.1)
      (fun α hα ↦ hb.caseA_L0_collar_lt.trans
        (((delta0_to_scale0_le hdα₀ hτ hγ hε₀ hδ0 (s + 1)).trans
        (step23L0_le_step23LPos hγ hγ1 hε₀ hδ0 (s + 1))).trans
        (le_mul_of_one_le_left (step23LPos_nonneg hdα₀ hτ hγ hγ1 hε₀ hδ0 (s + 1))
          (Real.one_le_rpow hζ1 hα.1.le))))
      (fun t htm α hα ↦ mono_caseB_Lp_le hd hτ hα₀_pos hγ hε₀ hδ0 hb.N_grow
        (Finset.mem_Icc.mp htm).1 (Finset.mem_Icc.mp htm).2 (hA_all t htm) hAs1 hα.1)
  obtain ⟨hinv, hg0, hgα⟩ := greenOp_bounds_of_gluing_cover hK_blk hL_blk hgl hζ1
    (hB_base_nn.trans (le_max_left _ _)) (step23KPos_nonneg d τ γ α₀ α₁ W_norm ε₀ (s + 1))
    (step23LPos_nonneg hdα₀ hτ hγ hγ1 hε₀ hδ0 (s + 1)) hK0 hL0 hKα hLα
  have h2L0_lt : 2 * L0_cap < (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) * M_sup := by
    have h1 := (hb.good_zero_base_lt s).trans_le
      (le_mul_of_one_le_right (Real.rpow_nonneg hds1.le _) hM_sup_ge1)
    have h2 := (hb.good_zero_prev_lt s).trans_le
      (le_mul_of_one_le_right (Real.rpow_nonneg hds1.le _) hM_sup_ge1)
    have h3 : 2 * B_curr < (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) * M_sup := by
      have h := mul_lt_mul_of_pos_right (hb.good_zero_curr_lt s)
        (lt_of_lt_of_le zero_lt_one hM_sup_ge1)
      simpa only [B_curr, mul_assoc] using h
    have hm1 : L0_cap < ((deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) * M_sup) / 2 :=
      max_lt (by linarith) (max_lt (by linarith) (by linarith))
    linarith
  have hg0_lt : sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
      ENNReal.ofReal ((deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) * M_sup) :=
    hg0.trans_lt (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.rpow_pos_of_pos hds1 _)
      (lt_of_lt_of_le zero_lt_one hM_sup_ge1)) |>.mpr h2L0_lt)
  refine ⟨hinv, hg0_lt, hg0_lt.trans_le (ENNReal.ofReal_le_ofReal ?_), fun α hα ↦
    (hgα α hα).trans_lt (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hζ1) α)
        (Real.rpow_pos_of_pos hds1 _)) |>.mpr ?_)⟩
  · calc (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) * M_sup
        ≤ (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) * (deltaSeq γ ε₀ (s + 1)) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hM_sup_le_d2 (Real.rpow_nonneg hds1.le _)
      _ = _ := by rw [← Real.rpow_add hds1]; congr 1; norm_num
  · have hgc := (gluingCoverConst_pos α₁).le
    have h1Kp_nn : 0 ≤ 1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1) :=
      add_nonneg zero_le_one (step23KPos_nonneg d τ γ α₀ α₁ W_norm ε₀ (s + 1))
    have hζ_pos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hζ1) α
    have hL_le : L0_cap * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1)) +
        step23LPos d τ γ α₀ ε₀ (s + 1) ≤
        step23L0 d τ γ α₀ ε₀ (s + 1) * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1)) +
        step23LPos d τ γ α₀ ε₀ (s + 1) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hL0_le_s1 h1Kp_nn) _
    calc _ = (zetaSeq H (s + 1)) ^ α * (gluingCoverConst α₁ *
            (L0_cap * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ (s + 1)) +
              step23LPos d τ γ α₀ ε₀ (s + 1))) := by ring
      _ < (zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) :=
          mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left hL_le hgc).trans_lt
            (hb.good_alpha_lt s)) hζ_pos

end CoreStep23

/-! ### 2. Section 4.2 & 4.3 Theorems and Unified `ScalePropE` Induction -/

section MultiscaleStep23Theorems

variable {d : ℕ}

private lemma nonres_of_remt {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    {hv : IsCosineTypePotentialOn R κ₁ κ₂ v} {hd : 1 ≤ d} {hτ : 0 < τ} {hdα₀ : (d : ℝ) < α₀}
    {hα₀ : α₀ < τ} {hα₁ : 2200 * τ < α₁} {hγ : 0 < γ} {hγ1 : γ ≤ 1} {hκ₁ : 0 < κ₁}
    {hW0 : 0 ≤ W_norm} {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ}
    (ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ s)
    (hθ0_eq : H.θ_seq 0 = θ₀)
    (hC_prev : ∀ t ∈ Finset.Icc 1 s, ScalePropC H ω γ ε₀ t)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hBs1 : ScalePropB H ω γ ε₀ (s + 1))
    (hCs1 : ScalePropC H ω γ ε₀ (s + 1)) (hDs1 : ScalePropD H R v ω φ ε E γ ε₀ (s + 1))
    {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H.P_set θ (s + 1)) (hkQ : k ∉ QSet H ω γ ε₀ θ (s + 1)) :
    IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3)) := by
  have hq := hkQ
  simp only [qSet_def, Set.mem_union, mem_QPlus, mem_QMinus, hk, true_and, not_or, not_lt] at hq
  obtain ⟨hinv, hgα⟩ := remt_core ctx hθ0_eq hC_prev hAs1 hBs1 hCs1 hDs1 hk
    (deltaSeq_pos hγ ctx.hε₀ _) le_rfl hq.2 hq.1
  refine ⟨hinv, fun α hα ↦ (hgα α hα).trans_eq ?_⟩
  have hds := deltaSeq_pos hγ ctx.hε₀ (s + 1)
  have hδ0 : deltaSeq γ ε₀ 0 < γ := ctx.hb.δ0_lt.trans_le (min_le_left _ _)
  have hneg2 : (deltaSeq γ ε₀ (s + 1))⁻¹ ^ 2 = (deltaSeq γ ε₀ (s + 1)) ^ (-2 : ℝ) := by
    rw [inv_pow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hds.le,
      Real.rpow_natCast]
  rw [hneg2, max_eq_right (delta_neg_ge_one hγ hγ1 ctx.hε₀ hδ0 (r := -2) (by norm_num) (s + 1)),
    mul_assoc, ← Real.rpow_add hds]; congr 2; norm_num

/-- Unified single-step induction `ScalePropE` at scale `s + 1` for all `s : ℕ` (`s = 0` base step
and `s ≥ 1` inductive step) with a scale-, energy-, and phase-uniform threshold `ε_bound > 0`. -/
theorem scalePropE_succ {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ},
      IsDiophantine τ γ ω → sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ScalePropA H ω τ γ ε₀ (s + 1) → ScalePropB H ω γ ε₀ (s + 1) →
      ScalePropC H ω γ ε₀ (s + 1) → ScalePropD H R v ω φ ε E γ ε₀ (s + 1) →
      ScalePropE H v ω φ ε E γ ε₀ α₁ (s + 1) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  obtain ⟨ε_bound, hεb, hthr⟩ :=
    exists_step23_eps_threshold (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  refine ⟨ε_bound, hεb, fun {H ω φ ε E θ₀ ε₀ s} hω hW hε₀ hle hε hθ₀ hE hθ0_eq hP
    hAs1 hBs1 hCs1 hDs1 ↦ ?_⟩
  have hγ1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hb := hthr ε₀ hε₀ hle hγ1
  let ctx0 : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ s :=
    ⟨hω, hW, hε₀, hb, hε, hθ₀, hE, fun t ht ↦ (hP t ht).propA, fun t ht ↦ (hP t ht).propB,
      fun t ht ↦ (hP t ht).propD, fun t ht ↦ (hP t ht).propE.nonres_block⟩
  have hnonres : ∀ θ : ℝ, ∀ k ∈ H.P_set θ (s + 1), k ∉ QSet H ω γ ε₀ θ (s + 1) →
      IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
        (shiftedOp v ω φ ε (θ : ℂ) E) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
            (shiftedOp v ω φ ε (θ : ℂ) E)) <
          ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3)) :=
    fun θ k hk hkQ ↦
      nonres_of_remt ctx0 hθ0_eq (fun t ht ↦ (hP t ht).propC) hAs1 hBs1 hCs1 hDs1 hk hkQ
  exact ⟨hnonres, fun θ Λ hgood ↦ step3_good_set_core (Step23Ctx.ofPredAndSucc hv hd hτ hdα₀ hα₀
    hα₁ hγ hγ1 hκ₁ hW0 hω hW hε₀ hb hε hθ₀ hE hP hAs1 hBs1 hDs1 hnonres) hθ0_eq hgood⟩

/-- Existence of collar-eliminating operators `M_op, N_op` on `Ω̃_k^1 \ Ω_k^1` (`k ∈ P_1(θ)`) at the
base scale `s = 0 → 1`. -/
theorem step2_base_mn_exists {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω → sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      ScalePropA H ω τ γ ε₀ 1 → ScalePropB H ω γ ε₀ 1 → ScalePropC H ω γ ε₀ 1 →
      ∀ θ : ℝ, ∀ k ∈ H.P_set θ 1,
        let X := omegaTildeBlock H 1 k; let B := omegaBlock H 1 k; let G := X \ B
        ∃ M_op N_op : L2Op d,
          InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) M_op ∧
          InBlockOp (G : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) N_op ∧
          M_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E) (X : Set (Fin d → ℤ)) =
            restrictOp (G : Set (Fin d → ℤ)) + N_op ∧
          sobolevNorm 0 N_op ≤ ENNReal.ofReal ((scaleN τ γ ε₀ 1 : ℝ) ^ (-α₁ + α₀)) ∧
          sobolevNorm 0 M_op ≤ ENNReal.ofReal (2 * (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15)) ∧
          (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α N_op ≤
            ENNReal.ofReal (tameConst 2 α₁ * (5 + neumannSeriesConst α₁))) ∧
          (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α M_op ≤
            ENNReal.ofReal (tameConst 2 α₁ * (3 + neumannSeriesConst α₁) *
              (3 * (deltaSeq γ ε₀ 0) ^ (-(31 : ℝ) / 15)))) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  obtain ⟨ε_bound, hεb, hthr⟩ :=
    exists_step23_eps_threshold (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  refine ⟨ε_bound, hεb, fun {H ω φ ε E θ₀ ε₀} hω hW hε₀ hle hε hθ₀ hE hθ0_eq hA1 hB1 hC1
    θ k hk ↦ ?_⟩
  have hγ1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  let ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ 0 :=
    ⟨hω, hW, hε₀, hthr ε₀ hε₀ hle hγ1, hε, hθ₀, hE,
      fun _ ht ↦ by simp at ht, fun _ ht ↦ by simp at ht,
      fun _ ht ↦ by simp at ht, fun _ ht ↦ by simp at ht⟩
  obtain ⟨M_op, N_op, _, _, hM_b, hN_b, hMN, _, hN0, hM0, hNα, hMα, _⟩ :=
    step2_collar_MN_core ctx hθ0_eq (fun _ ht ↦ by simp at ht) hA1 hB1 hC1 hk
  refine ⟨M_op, N_op, hM_b, hN_b, hMN, hN0 rfl, by simpa [step23L0Prev_zero] using hM0,
    fun α hα ↦ (hNα α hα).trans_eq ?_, fun α hα ↦ (hMα α hα).trans_eq ?_⟩
  · rw [step23ZetaPrev_zero, step23KPosPrev_zero, Real.one_rpow]; congr 1; ring
  · rw [step23ZetaPrev_zero, step23L0Prev_zero, step23KPosPrev_zero, step23LPosPrev_zero,
      Real.one_rpow]
    congr 1; ring

/-- Block reduction `Z ∘L T_X = T'` and left-inverse identity on `Ω_k^1` (`k ∈ P_1(θ)`). -/
theorem step2_base_tz_props {H : ScaleHierarchy d} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ} {θ : ℝ} {k : Fin d → ℝ} {M_op N_op : L2Op d}
    (hsub : H.B_tpl 1 ⊆ H.Btilde_tpl 1)
    (hinvX : IsInvertibleOn (omegaTildeBlock H 1 k : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E))
    (hM_blk : InBlockOp ((omegaTildeBlock H 1 k \ omegaBlock H 1 k : Finset (Fin d → ℤ)) :
      Set (Fin d → ℤ)) (omegaTildeBlock H 1 k : Set (Fin d → ℤ)) M_op)
    (hN_blk : InBlockOp ((omegaTildeBlock H 1 k \ omegaBlock H 1 k : Finset (Fin d → ℤ)) :
      Set (Fin d → ℤ)) (omegaBlock H 1 k : Set (Fin d → ℤ)) N_op)
    (hMN : M_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E)
      (omegaTildeBlock H 1 k : Set (Fin d → ℤ)) =
      restrictOp ((omegaTildeBlock H 1 k \ omegaBlock H 1 k : Finset (Fin d → ℤ)) :
        Set (Fin d → ℤ)) + N_op) :
    let X := omegaTildeBlock H 1 k; let B := omegaBlock H 1 k; let G := X \ B
    let T_X := restrictSub (shiftedOp v ω φ ε (θ : ℂ) E) (X : Set (Fin d → ℤ))
    let T' := T_X ∘L restrictOp (B : Set (Fin d → ℤ)) -
      T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L N_op
    let Z := restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L M_op
    InBlockOp (X : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) T' ∧
    InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) Z ∧ Z ∘L T_X = T' ∧
    IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T'
      (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ))
        (shiftedOp v ω φ ε (θ : ℂ) E)) :=
  gluing_block_TZ_props (Finset.union_sdiff_of_subset (intBlockOfTemplate_mono hsub k)).symm
    disjoint_sdiff_self_right hinvX hM_blk hN_blk hMN

/-- Existence of a truncated left inverse `V` for `T'` on `Ω_k^1` (`k ∈ P_1(θ)`). -/
theorem step2_base_leftInv_V_exists {B X : Finset (Fin d → ℤ)} {T' N₀ : L2Op d} {k : Fin d → ℝ}
    {ζ α₁ T'_α₁ B_X0 : ℝ} (hα₁ : 0 ≤ α₁) (hζ : 1 ≤ ζ)
    (hB_box : ∀ b ∈ B, ‖(fun i ↦ (b i : ℝ)) - k‖ ≤ ζ)
    (hleft₀ : IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T' N₀)
    (hN₀_0 : sobolevNorm 0 N₀ ≤ ENNReal.ofReal B_X0)
    (hT'_bound : sobolevNorm α₁ T' ≤ ENNReal.ofReal T'_α₁)
    (hsmall : (1 + ζ) ^ (-α₁) * T'_α₁ * B_X0 ≤ 1 / 2) :
    ∃ V : L2Op d, IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T' V ∧
      sobolevNorm 0 V ≤ ENNReal.ofReal (2 * B_X0) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) α₁,
        sobolevNorm α V ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ max 0 α₁ * ζ ^ α * B_X0) :=
  gluing_leftInverse_V_exists hα₁ hζ hB_box hleft₀ hN₀_0 hT'_bound hsmall

/-- Off-diagonal Sobolev Green's function estimate on `Ω̃_k^1` for non-resonant `k ∈ P_1 \ Q_1`. -/
theorem step2_base_nonres_block {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω → sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      ScalePropA H ω τ γ ε₀ 1 → ScalePropB H ω γ ε₀ 1 →
      ScalePropC H ω γ ε₀ 1 → ScalePropD H R v ω φ ε E γ ε₀ 1 →
      ∀ θ : ℝ, ∀ k ∈ H.P_set θ 1, k ∉ QSet H ω γ ε₀ θ 1 →
        IsInvertibleOn (omegaTildeBlock H 1 k : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (omegaTildeBlock H 1 k : Set (Fin d → ℤ))
              (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((zetaSeq H 1) ^ α * (deltaSeq γ ε₀ 1) ^ (-(7 : ℝ) / 3)) := by
  obtain ⟨ε_bound, hεb, hE⟩ := scalePropE_succ hv hd hdα₀ hα₀ hα₁ hγ hκ₁ hW0
  exact ⟨ε_bound, hεb, fun hω hW hε₀ hle hε hθ₀ hE0 hθ0_eq hA1 hB1 hC1 hD1 θ k hk hkQ ↦
    (hE (s := 0) hω hW hε₀ hle hε hθ₀ hE0 hθ0_eq (fun _ ht ↦ by simp at ht)
      hA1 hB1 hC1 hD1).nonres_block θ k hk hkQ⟩

/-- Invertibility, `0`-Sobolev, and `α`-Sobolev Green's function bounds on every `1`-good set
`Λ`. -/
theorem step3_base_good_set {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω → sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      ScalePropA H ω τ γ ε₀ 1 → ScalePropB H ω γ ε₀ 1 → ScalePropD H R v ω φ ε E γ ε₀ 1 →
      (∀ θ' : ℝ, ∀ j ∈ H.P_set θ' 1, j ∉ QSet H ω γ ε₀ θ' 1 →
        IsInvertibleOn (omegaTildeBlock H 1 j : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ' : ℂ) E) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (omegaTildeBlock H 1 j : Set (Fin d → ℤ))
            (shiftedOp v ω φ ε (θ' : ℂ) E)) <
          ENNReal.ofReal ((zetaSeq H 1) ^ α * (deltaSeq γ ε₀ 1) ^ (-(7 : ℝ) / 3))) →
      ∀ θ : ℝ, ∀ Λ : Finset (Fin d → ℤ), IsGoodAtScale H ω γ ε₀ 1 θ Λ →
        IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
        sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
          ENNReal.ofReal ((deltaSeq γ ε₀ 1) ^ (-(2 : ℝ) / 15) *
            max 1 (goodResonantSup H ω θ 1 Λ)) ∧
        sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
          ENNReal.ofReal ((deltaSeq γ ε₀ 1) ^ (-(32 : ℝ) / 15)) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((zetaSeq H 1) ^ α * (deltaSeq γ ε₀ 1) ^ (-(14 : ℝ) / 3)) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  obtain ⟨ε_bound, hεb, hthr⟩ :=
    exists_step23_eps_threshold (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  refine ⟨ε_bound, hεb, fun {H ω φ ε E θ₀ ε₀} hω hW hε₀ hle hε hθ₀ hE hθ0_eq hA1 hB1 hD1 hE1
    θ Λ hgood ↦ ?_⟩
  have hγ1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  exact step3_good_set_core (Step23Ctx.ofPredAndSucc hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 (s := 0)
    hω hW hε₀ (hthr ε₀ hε₀ hle hγ1) hε hθ₀ hE (fun _ ht ↦ by simp at ht) hA1 hB1 hD1 hE1)
    hθ0_eq hgood

/-- Existence of collar-eliminating operators `M_op, N_op` on `Ω̃_k^{s+1} \ Ω_k^{s+1}`
(`k ∈ P_{s+1}(θ)`, `1 ≤ s`). -/
theorem step2_succ_mn_exists {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ},
      1 ≤ s → IsDiophantine τ γ ω →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ScalePropA H ω τ γ ε₀ (s + 1) → ScalePropB H ω γ ε₀ (s + 1) →
      ScalePropC H ω γ ε₀ (s + 1) →
      ∀ θ : ℝ, ∀ k ∈ H.P_set θ (s + 1),
        let X := omegaTildeBlock H (s + 1) k; let B := omegaBlock H (s + 1) k; let G := X \ B
        ∃ M_op N_op : L2Op d,
          InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) M_op ∧
          InBlockOp (G : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) N_op ∧
          M_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E) (X : Set (Fin d → ℤ)) =
            restrictOp (G : Set (Fin d → ℤ)) + N_op ∧
          sobolevNorm 0 N_op ≤ 1 ∧
          sobolevNorm 0 M_op ≤ ENNReal.ofReal (2 * step23L0 d τ γ α₀ ε₀ s) ∧
          (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α N_op ≤
            ENNReal.ofReal (tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) *
              (zetaSeq H s) ^ α * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s))) ∧
          (∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α M_op ≤
            ENNReal.ofReal (tameConst 2 α₁ * (3 + neumannSeriesConst α₁) * (zetaSeq H s) ^ α *
              (step23L0 d τ γ α₀ ε₀ s * (1 + step23KPos d τ γ α₀ α₁ W_norm ε₀ s) +
                step23LPos d τ γ α₀ ε₀ s))) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  obtain ⟨ε_bound, hεb, hthr⟩ :=
    exists_step23_eps_threshold (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  refine ⟨ε_bound, hεb, fun {H ω φ ε E θ₀ ε₀ s} hs1 hω hW hε₀ hle hε hθ₀ hE hθ0_eq hP
    hAs1 hBs1 hCs1 θ k hk ↦ ?_⟩
  have hγ1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hs_ne : s ≠ 0 := by omega
  let ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ s :=
    ⟨hω, hW, hε₀, hthr ε₀ hε₀ hle hγ1, hε, hθ₀, hE,
      fun t ht ↦ (hP t ht).propA, fun t ht ↦ (hP t ht).propB,
      fun t ht ↦ (hP t ht).propD, fun t ht ↦ (hP t ht).propE.nonres_block⟩
  obtain ⟨M_op, N_op, _, _, hM_b, hN_b, hMN, hN0, _, hM0, hNα, hMα, _⟩ :=
    step2_collar_MN_core ctx hθ0_eq (fun t ht ↦ (hP t ht).propC) hAs1 hBs1 hCs1 hk
  exact ⟨M_op, N_op, hM_b, hN_b, hMN, hN0,
    by simpa [step23L0Prev_of_ne_zero _ _ _ _ _ hs_ne] using hM0,
    fun α hα ↦ by
      simpa [step23ZetaPrev_of_ne_zero _ hs_ne,
        step23KPosPrev_of_ne_zero _ _ _ _ _ _ _ hs_ne] using hNα α hα,
    fun α hα ↦ by
      simpa [step23ZetaPrev_of_ne_zero _ hs_ne, step23L0Prev_of_ne_zero _ _ _ _ _ hs_ne,
        step23KPosPrev_of_ne_zero _ _ _ _ _ _ _ hs_ne,
        step23LPosPrev_of_ne_zero _ _ _ _ _ hs_ne] using hMα α hα⟩

/-- Block reduction `Z ∘L T_X = T'` and left-inverse identity on `Ω_k^{s+1}` (`k ∈ P_{s+1}(θ)`). -/
theorem step2_succ_tz_props {H : ScaleHierarchy d} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ} {s : ℕ} {θ : ℝ} {k : Fin d → ℝ} {M_op N_op : L2Op d}
    (hsub : H.B_tpl (s + 1) ⊆ H.Btilde_tpl (s + 1))
    (hinvX : IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E))
    (hM_blk : InBlockOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k :
      Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
      (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) M_op)
    (hN_blk : InBlockOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k :
      Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
      (omegaBlock H (s + 1) k : Set (Fin d → ℤ)) N_op)
    (hMN : M_op ∘L restrictSub (shiftedOp v ω φ ε (θ : ℂ) E)
      (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ)) =
      restrictOp ((omegaTildeBlock H (s + 1) k \ omegaBlock H (s + 1) k :
        Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) + N_op) :
    let X := omegaTildeBlock H (s + 1) k; let B := omegaBlock H (s + 1) k; let G := X \ B
    let T_X := restrictSub (shiftedOp v ω φ ε (θ : ℂ) E) (X : Set (Fin d → ℤ))
    let T' := T_X ∘L restrictOp (B : Set (Fin d → ℤ)) -
      T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L N_op
    let Z := restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L M_op
    InBlockOp (X : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) T' ∧
    InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) Z ∧ Z ∘L T_X = T' ∧
    IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T'
      (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ))
        (shiftedOp v ω φ ε (θ : ℂ) E)) :=
  gluing_block_TZ_props (Finset.union_sdiff_of_subset (intBlockOfTemplate_mono hsub k)).symm
    disjoint_sdiff_self_right hinvX hM_blk hN_blk hMN

/-- Existence of a truncated left inverse `V` for `T'` on `Ω_k^{s+1}` (`k ∈ P_{s+1}(θ)`). -/
theorem step2_succ_leftInv_V_exists {B X : Finset (Fin d → ℤ)} {T' N₀ : L2Op d} {k : Fin d → ℝ}
    {ζ α₁ T'_α₁ B_X0 : ℝ} (hα₁ : 0 ≤ α₁) (hζ : 1 ≤ ζ)
    (hB_box : ∀ b ∈ B, ‖(fun i ↦ (b i : ℝ)) - k‖ ≤ ζ)
    (hleft₀ : IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T' N₀)
    (hN₀_0 : sobolevNorm 0 N₀ ≤ ENNReal.ofReal B_X0)
    (hT'_bound : sobolevNorm α₁ T' ≤ ENNReal.ofReal T'_α₁)
    (hsmall : (1 + ζ) ^ (-α₁) * T'_α₁ * B_X0 ≤ 1 / 2) :
    ∃ V : L2Op d, IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T' V ∧
      sobolevNorm 0 V ≤ ENNReal.ofReal (2 * B_X0) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) α₁,
        sobolevNorm α V ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ max 0 α₁ * ζ ^ α * B_X0) :=
  gluing_leftInverse_V_exists hα₁ hζ hB_box hleft₀ hN₀_0 hT'_bound hsmall

/-- Off-diagonal Sobolev Green's function estimate on `Ω̃_k^{s+1}` whenever the phase separation
from `∓θ_{s+1}` is bounded below by `A ≥ δ_{s+1}`. -/
theorem remt_sobolevNorm_greenOp_le {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ},
      IsDiophantine τ γ ω → sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ScalePropA H ω τ γ ε₀ (s + 1) → ScalePropB H ω γ ε₀ (s + 1) →
      ScalePropC H ω γ ε₀ (s + 1) → ScalePropD H R v ω φ ε E γ ε₀ (s + 1) →
      ∀ θ : ℝ, ∀ k ∈ H.P_set θ (s + 1), ∀ A : ℝ, 0 < A → deltaSeq γ ε₀ (s + 1) ≤ A →
        A ≤ torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1)) →
        A ≤ torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)) →
        IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
              (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) *
              max 1 (A⁻¹ ^ 2)) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  obtain ⟨ε_bound, hεb, hthr⟩ :=
    exists_step23_eps_threshold (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  refine ⟨ε_bound, hεb, fun {H ω φ ε E θ₀ ε₀ s} hω hW hε₀ hle hε hθ₀ hE hθ0_eq hP
    hAs1 hBs1 hCs1 hDs1 θ k hk A hA hAge hm hp ↦ ?_⟩
  have hγ1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  let ctx : Step23Ctx hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0 H ω φ ε E θ₀ ε₀ s :=
    ⟨hω, hW, hε₀, hthr ε₀ hε₀ hle hγ1, hε, hθ₀, hE,
      fun t ht ↦ (hP t ht).propA, fun t ht ↦ (hP t ht).propB,
      fun t ht ↦ (hP t ht).propD, fun t ht ↦ (hP t ht).propE.nonres_block⟩
  exact remt_core ctx hθ0_eq (fun t ht ↦ (hP t ht).propC) hAs1 hBs1 hCs1 hDs1 hk hA hAge hm hp

/-- Off-diagonal Sobolev Green's function estimate on `Ω̃_k^{s+1}` for non-resonant
`k ∈ P_{s+1} \ Q_{s+1}` (`1 ≤ s`). -/
theorem step2_succ_nonres_block {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ},
      1 ≤ s → IsDiophantine τ γ ω →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ScalePropA H ω τ γ ε₀ (s + 1) → ScalePropB H ω γ ε₀ (s + 1) →
      ScalePropC H ω γ ε₀ (s + 1) → ScalePropD H R v ω φ ε E γ ε₀ (s + 1) →
      ∀ θ : ℝ, ∀ k ∈ H.P_set θ (s + 1), k ∉ QSet H ω γ ε₀ θ (s + 1) →
        IsInvertibleOn (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) k : Set (Fin d → ℤ))
              (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3)) := by
  obtain ⟨ε_bound, hεb, hE⟩ := scalePropE_succ hv hd hdα₀ hα₀ hα₁ hγ hκ₁ hW0
  exact ⟨ε_bound, hεb, fun _ hω hW hε₀ hle hε hθ₀ hE0 hθ0_eq hP hAs1 hBs1 hCs1 hDs1 ↦
    (hE hω hW hε₀ hle hε hθ₀ hE0 hθ0_eq hP hAs1 hBs1 hCs1 hDs1).nonres_block⟩

/-- Invertibility, `0`-Sobolev, and `α`-Sobolev Green's function bounds on every `(s + 1)`-good
set `Λ` (`1 ≤ s`). -/
theorem step3_succ_good_set {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d) (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hκ₁ : 0 < κ₁) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {H : ScaleHierarchy d} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
      {ε E θ₀ : ℂ} {ε₀ : ℝ} {s : ℕ},
      1 ≤ s → IsDiophantine τ γ ω →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ → θ₀ ∈ complexStrip (R / 2) → E = v θ₀ →
      H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ScalePropA H ω τ γ ε₀ (s + 1) → ScalePropB H ω γ ε₀ (s + 1) →
      ScalePropD H R v ω φ ε E γ ε₀ (s + 1) →
      (∀ θ' : ℝ, ∀ j ∈ H.P_set θ' (s + 1), j ∉ QSet H ω γ ε₀ θ' (s + 1) →
        IsInvertibleOn (omegaTildeBlock H (s + 1) j : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ' : ℂ) E) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (omegaTildeBlock H (s + 1) j : Set (Fin d → ℤ))
              (shiftedOp v ω φ ε (θ' : ℂ) E)) <
            ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α * (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3))) →
      ∀ θ : ℝ, ∀ Λ : Finset (Fin d → ℤ), IsGoodAtScale H ω γ ε₀ (s + 1) θ Λ →
        IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
        sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
          ENNReal.ofReal ((deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) *
            max 1 (goodResonantSup H ω θ (s + 1) Λ)) ∧
        sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
          ENNReal.ofReal ((deltaSeq γ ε₀ (s + 1)) ^ (-(32 : ℝ) / 15)) ∧
        ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
          sobolevNorm α (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
            ENNReal.ofReal ((zetaSeq H (s + 1)) ^ α *
              (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  obtain ⟨ε_bound, hεb, hthr⟩ :=
    exists_step23_eps_threshold (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  refine ⟨ε_bound, hεb, fun {H ω φ ε E θ₀ ε₀ s} _ hω hW hε₀ hle hε hθ₀ hE hθ0_eq hP
    hAs1 hBs1 hDs1 hEs1 θ Λ hgood ↦ ?_⟩
  have hγ1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  exact step3_good_set_core (Step23Ctx.ofPredAndSucc hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0
    hω hW hε₀ (hthr ε₀ hε₀ hle hγ1) hε hθ₀ hE hP hAs1 hBs1 hDs1 hEs1) hθ0_eq hgood

end MultiscaleStep23Theorems

end Papers.arxiv_2408_01913
