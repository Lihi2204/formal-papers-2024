module

public import Papers.arxiv_2408_01913.GluingEngine

/-!
# Constructive Block-Inverse Estimates via Collar Elimination

This module formalizes the constructive block-inverse engine (`X = B ∪ G`, `Disjoint B G`)
underlying the multiscale Green's function estimates of `arXiv:2408.01913v1`:

Given a finite lattice decomposition `X = B ∪ G` into a singular core `B` contained in a box of
radius `ζ` and a good collar `G`, row-gluing bounds on `G` (`gluingLOp`, `gluingKOp`) together with
an initial `0`-norm bound `sobolevNorm 0 (greenOp X T) ≤ B_X0` yield explicit `α`-Sobolev norm
bounds on `greenOp X T` (`α ∈ (0, α₁]`) via three reduction steps:

1. **Collar elimination (`gluing_collar_MN_exists`)**: inverts `R_G + K_G` by Neumann series on `G`
   to construct `M ∈ M_X^G` and `N ∈ M_B^G` satisfying `M ∘ T_X = R_G + N`.
2. **Block reduction (`gluing_block_TZ_props`)**: forms `Z = R_X - T_X ∘ R_G ∘ M ∈ M_X^X` and
   `T' = T_X ∘ R_B - T_X ∘ R_G ∘ N ∈ M_B^X` satisfying `Z ∘ T_X = T'` and
   `IsLeftInverse B X T' (R_B ∘ greenOp X T)`.
3. **Truncated left inverse & master assembly (`gluing_leftInverse_V_exists`,
   `constructive_block_sobolev_bound`)**: truncates `T'` to a `2 ζ`-neighborhood of `B` using the
   perturbation lemma to build a left inverse `V ∈ M_X^B` with `‖V‖_α ≲ ζ ^ α B_X0`, and assembles
   `greenOp X T = M - N ∘ V ∘ Z + V ∘ Z`.

## Main declarations

- **Collar elimination & block reduction**: `gluing_collar_MN_exists`,
  `gluing_block_TZ_props`, `gluing_leftInverse_V_exists`.
- **Master constructive block-inverse bounds**: `constructive_block_sobolev_bound`,
  `constructive_block_sobolev_bound_shiftedOp`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 4.2 Step 2 & Step 3
(Lemmas `\label{mn}`, Theorem `\label{psq1}`, lines 1200–1520) and
Section 4.3 Step 2 & Step 3 (Theorem `\label{psqs}`, Remark `\label{remt}`, Lemmas
`\label{mn2}`, lines 2295–2610).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

section ConstructiveBlockInverse

variable {d : ℕ}

/-! ### 1. Block-Restriction and Sobolev Norm Helper Lemmas -/

private lemma inBlockOp_comp_restrictOp_any {A C : Set (Fin d → ℤ)} {M : L2Op d}
    (hM : InBlockOp A C M) (B : Set (Fin d → ℤ)) : InBlockOp A B (M ∘L restrictOp B) := by
  rw [inBlockOp_iff_opEntry]; rintro m n (hm | hn) <;> rw [opEntry_comp_restrictOp]
  · simp [inBlockOp_iff_opEntry.mp hM m n (Or.inl hm)]
  · exact Set.indicator_of_notMem hn _

private lemma inBlockOp_restrictOp_comp_any {C B : Set (Fin d → ℤ)} {M : L2Op d}
    (A : Set (Fin d → ℤ)) (hM : InBlockOp C B M) : InBlockOp A B (restrictOp A ∘L M) := by
  rw [inBlockOp_iff_opEntry]; rintro m n (hm | hn) <;> rw [opEntry_restrictOp_comp]
  · exact Set.indicator_of_notMem hm _
  · simp [inBlockOp_iff_opEntry.mp hM m n (Or.inr hn)]

private lemma inBlockOp_restrictOp_comp_preserve {A B : Set (Fin d → ℤ)} {M : L2Op d}
    (S : Set (Fin d → ℤ)) (hM : InBlockOp A B M) : InBlockOp A B (restrictOp S ∘L M) := by
  rw [inBlockOp_iff_opEntry]; intro m n hmn
  simp [opEntry_restrictOp_comp, inBlockOp_iff_opEntry.mp hM m n hmn]

private lemma inBlockOp_comp_restrictOp_preserve {A B : Set (Fin d → ℤ)} {M : L2Op d}
    (hM : InBlockOp A B M) (S : Set (Fin d → ℤ)) : InBlockOp A B (M ∘L restrictOp S) := by
  rw [inBlockOp_iff_opEntry]; intro m n hmn
  simp [opEntry_comp_restrictOp, inBlockOp_iff_opEntry.mp hM m n hmn]

private lemma inBlockOp_of_subset {A A' B B' : Set (Fin d → ℤ)} {M : L2Op d}
    (hA : A ⊆ A') (hB : B ⊆ B') (hM : InBlockOp A B M) : InBlockOp A' B' M := by
  rw [inBlockOp_iff_opEntry]; rintro m n (hm | hn)
  · exact inBlockOp_iff_opEntry.mp hM m n (Or.inl fun h ↦ hm (hA h))
  · exact inBlockOp_iff_opEntry.mp hM m n (Or.inr fun h ↦ hn (hB h))

private lemma sobolevNorm_comp_restrictOp_le (β : ℝ) (M : L2Op d) (S : Set (Fin d → ℤ)) :
    sobolevNorm β (M ∘L restrictOp S) ≤ sobolevNorm β M := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine tsum_le_tsum fun k ↦ mul_le_mul' (iSup_le fun l ↦ ?_) le_rfl
  rw [opEntry_comp_restrictOp]
  by_cases hl : l ∈ S
  · rw [Set.indicator_of_mem hl]; exact le_iSup (fun j ↦ (‖opEntry M (k + j) j‖₊ : ℝ≥0∞)) l
  · simp [hl]

private lemma sobolevNorm_restrictOp_comp_le (β : ℝ) (S : Set (Fin d → ℤ)) (M : L2Op d) :
    sobolevNorm β (restrictOp S ∘L M) ≤ sobolevNorm β M := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine tsum_le_tsum fun k ↦ mul_le_mul' (iSup_le fun l ↦ ?_) le_rfl
  rw [opEntry_restrictOp_comp]
  by_cases hkl : k + l ∈ S
  · rw [Set.indicator_of_mem hkl]; exact le_iSup (fun j ↦ (‖opEntry M (k + j) j‖₊ : ℝ≥0∞)) l
  · simp [hkl]

private lemma sobolevNorm_sub_le (β : ℝ) (M N : L2Op d) :
    sobolevNorm β (M - N) ≤ sobolevNorm β M + sobolevNorm β N := by
  rw [sub_eq_add_neg]; refine (sobolevNorm_add_le β M (-N)).trans ?_; rw [sobolevNorm_neg]

private lemma norm_intCast_fn_eq (k : Fin d → ℤ) : ‖(fun i ↦ (k i : ℝ))‖ = ‖k‖ := by
  simp only [Pi.norm_def]; congr 1

private lemma norm_int_pi_sub (m n : Fin d → ℤ) :
    ‖(fun i ↦ (m i : ℝ)) - (fun i ↦ (n i : ℝ))‖ = ‖m - n‖ := by
  have heq : ((fun i ↦ (m i : ℝ)) - (fun i ↦ (n i : ℝ))) =
      fun i ↦ (((m - n) i : ℤ) : ℝ) := by ext i; simp
  rw [heq, norm_intCast_fn_eq]

/-! ### 2. Collar Elimination, Block Reduction, and Truncated Left Inverse -/

/-- Collar elimination via Neumann series on `G`: given `X = B ∪ G` (`Disjoint B G`) and
`K_op, L_op ∈ M_X^G` satisfying `L_op ∘L restrictSub T X = restrictOp G + K_op` and
`sobolevNorm 0 K_op ≤ 1 / 2`, there exist `M_op ∈ M_X^G` and `N_op ∈ M_B^G` satisfying
`M_op ∘L restrictSub T X = restrictOp G + N_op` together with explicit `0`-norm and `α`-norm
bounds. -/
theorem gluing_collar_MN_exists {X B G : Finset (Fin d → ℤ)} (hX : X = B ∪ G)
    (hdisj : Disjoint B G) {T K_op L_op : L2Op d} {α₁ ζ_prev L_0 K_pos L_pos : ℝ}
    (hK_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op)
    (hL_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op)
    (hgl : L_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (G : Set (Fin d → ℤ)) + K_op)
    (hζp : 1 ≤ ζ_prev) (hL0_nn : 0 ≤ L_0) (hKp_nn : 0 ≤ K_pos) (hLp_nn : 0 ≤ L_pos)
    (hK0 : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2))
    (hL0 : sobolevNorm 0 L_op ≤ ENNReal.ofReal L_0)
    (hKα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤ ENNReal.ofReal (ζ_prev ^ α * K_pos))
    (hLα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤ ENNReal.ofReal (ζ_prev ^ α * L_pos)) :
    let C_t := tameConst 2 α₁
    let C_s := neumannSeriesConst α₁
    ∃ M_op N_op : L2Op d,
      InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) M_op ∧
      InBlockOp (G : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) N_op ∧
      M_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (G : Set (Fin d → ℤ)) + N_op ∧
      sobolevNorm 0 N_op ≤ 2 * sobolevNorm 0 K_op ∧
      sobolevNorm 0 N_op ≤ 1 ∧
      sobolevNorm 0 M_op ≤ ENNReal.ofReal (2 * L_0) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α N_op ≤
          ENNReal.ofReal (C_t * ((5 + C_s) / 2) * ζ_prev ^ α * (1 + K_pos))) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α M_op ≤
          ENNReal.ofReal (C_t * (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos))) := by
  intro C_t C_s
  let K_G : L2Op d := restrictSub K_op (G : Set (Fin d → ℤ))
  have hKG0 : sobolevNorm 0 K_G ≤ ENNReal.ofReal (1 / 2) :=
    (sobolevNorm_restrictSub_le 0 K_op _).trans hK0
  obtain ⟨S, hS_blk, hS_left, _, hS0, hSα⟩ :=
    one_add_inv_sobolevNorm_le (inBlockOp_restrictSub K_op _) hKG0
  let M_op : L2Op d := S ∘L L_op
  let N_op : L2Op d := S ∘L (K_op ∘L restrictOp (B : Set (Fin d → ℤ)))
  have hRX_split : restrictOp (X : Set (Fin d → ℤ)) =
      restrictOp (B : Set (Fin d → ℤ)) + restrictOp (G : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact restrictOp_union_of_disjoint (Finset.disjoint_coe.mpr hdisj)
  have hK_split : K_op = K_G + K_op ∘L restrictOp (B : Set (Fin d → ℤ)) := by
    calc K_op = restrictOp (G : Set (Fin d → ℤ)) ∘L K_op ∘L restrictOp (X : Set (Fin d → ℤ)) :=
          (inBlockOp_iff.mp hK_blk).symm
      _ = restrictOp (G : Set (Fin d → ℤ)) ∘L K_op ∘L
            (restrictOp (B : Set (Fin d → ℤ)) + restrictOp (G : Set (Fin d → ℤ))) := by
          rw [hRX_split]
      _ = (restrictOp (G : Set (Fin d → ℤ)) ∘L K_op) ∘L restrictOp (B : Set (Fin d → ℤ)) + K_G := by
          rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
            ← ContinuousLinearMap.comp_assoc, ← restrictSub_def]
      _ = K_G + K_op ∘L restrictOp (B : Set (Fin d → ℤ)) := by
          rw [inBlockOp_comp_restrictOp_left hK_blk, add_comm]
  have hMN_eq : M_op ∘L restrictSub T (X : Set (Fin d → ℤ)) =
      restrictOp (G : Set (Fin d → ℤ)) + N_op := by
    calc (S ∘L L_op) ∘L restrictSub T (X : Set (Fin d → ℤ))
        = S ∘L (restrictOp (G : Set (Fin d → ℤ)) + K_op) := by
          rw [ContinuousLinearMap.comp_assoc, hgl]
      _ = S ∘L ((restrictOp (G : Set (Fin d → ℤ)) + K_G) +
            K_op ∘L restrictOp (B : Set (Fin d → ℤ))) := by nth_rw 1 [hK_split]; rw [← add_assoc]
      _ = restrictOp (G : Set (Fin d → ℤ)) + N_op := by rw [ContinuousLinearMap.comp_add, hS_left]
  have hN0_two : sobolevNorm 0 N_op ≤ 2 * sobolevNorm 0 K_op :=
    (sobolevNorm_zero_comp_le S _).trans (mul_le_mul' hS0 (sobolevNorm_comp_restrictOp_le 0 K_op _))
  have hN0_one : sobolevNorm 0 N_op ≤ 1 := by
    calc sobolevNorm 0 N_op ≤ 2 * ENNReal.ofReal (1 / 2) := hN0_two.trans (mul_le_mul' le_rfl hK0)
      _ = 1 := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; norm_num
  have hM0 : sobolevNorm 0 M_op ≤ ENNReal.ofReal (2 * L_0) :=
    calc sobolevNorm 0 M_op ≤ sobolevNorm 0 S * sobolevNorm 0 L_op := sobolevNorm_zero_comp_le _ _
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal L_0 := mul_le_mul' (by simpa using hS0) hL0
      _ = ENNReal.ofReal (2 * L_0) := (ENNReal.ofReal_mul zero_le_two).symm
  have hS0' : sobolevNorm 0 S ≤ ENNReal.ofReal 2 := by simpa using hS0
  have ht_nn := (tameConst_pos (n := 2) (by omega) α₁).le
  have hc_nn := (neumannSeriesConst_pos α₁).le
  have hS_bound (α : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) α₁) :
      sobolevNorm α S ≤ ENNReal.ofReal (ζ_prev ^ α * (1 + C_s * K_pos)) := by
    calc sobolevNorm α S
        ≤ 1 + ENNReal.ofReal (neumannSeriesConst α) * sobolevNorm α K_G := by
          rw [ofReal_neumannSeriesConst]; exact hSα α hα.1.le
      _ ≤ ENNReal.ofReal (ζ_prev ^ α) + ENNReal.ofReal C_s * ENNReal.ofReal (ζ_prev ^ α * K_pos) :=
          add_le_add (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_rpow hζp hα.1.le))
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (neumannSeriesConst_mono hα.2))
              ((sobolevNorm_restrictSub_le α K_op _).trans (hKα α hα)))
      _ = ENNReal.ofReal (ζ_prev ^ α * (1 + C_s * K_pos)) := by
          rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine ⟨M_op, N_op, inBlockOp_comp hS_blk hL_blk,
    inBlockOp_comp hS_blk (inBlockOp_comp_restrictOp_any hK_blk _),
    hMN_eq, hN0_two, hN0_one, hM0, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · have ht := tameConst_mono_right 2 (by omega) hα.2
    calc sobolevNorm α N_op
        ≤ ENNReal.ofReal (tameConst 2 α) *
            (sobolevNorm 0 (K_op ∘L restrictOp (B : Set (Fin d → ℤ))) * sobolevNorm α S +
              sobolevNorm 0 S * sobolevNorm α (K_op ∘L restrictOp (B : Set (Fin d → ℤ)))) :=
          sobolevNorm_comp_le hα.1.le S _
      _ ≤ ENNReal.ofReal C_t *
            (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ζ_prev ^ α * (1 + C_s * K_pos)) +
              ENNReal.ofReal 2 * ENNReal.ofReal (ζ_prev ^ α * K_pos)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal ht) (add_le_add
            (mul_le_mul' ((sobolevNorm_comp_restrictOp_le 0 K_op _).trans hK0) (hS_bound α hα))
            (mul_le_mul' hS0' ((sobolevNorm_comp_restrictOp_le α K_op _).trans (hKα α hα))))
      _ ≤ ENNReal.ofReal (C_t * ((5 + C_s) / 2) * ζ_prev ^ α * (1 + K_pos)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ht_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ ζ_prev ^ α := by positivity
          have hsub : 1 / 2 * (ζ_prev ^ α * (1 + C_s * K_pos)) + 2 * (ζ_prev ^ α * K_pos) ≤
              (5 + C_s) / 2 * ζ_prev ^ α * (1 + K_pos) := by
            nlinarith [mul_nonneg h1 hKp_nn, mul_nonneg hc_nn h1,
              mul_nonneg hc_nn (mul_nonneg h1 hKp_nn)]
          nlinarith
  · have ht := tameConst_mono_right 2 (by omega) hα.2
    calc sobolevNorm α M_op
        ≤ ENNReal.ofReal (tameConst 2 α) *
            (sobolevNorm 0 L_op * sobolevNorm α S + sobolevNorm 0 S * sobolevNorm α L_op) :=
          sobolevNorm_comp_le hα.1.le S L_op
      _ ≤ ENNReal.ofReal C_t *
            (ENNReal.ofReal L_0 * ENNReal.ofReal (ζ_prev ^ α * (1 + C_s * K_pos)) +
              ENNReal.ofReal 2 * ENNReal.ofReal (ζ_prev ^ α * L_pos)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal ht) (add_le_add
            (mul_le_mul' hL0 (hS_bound α hα)) (mul_le_mul' hS0' (hLα α hα)))
      _ ≤ ENNReal.ofReal (C_t * (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos)) := by
          rw [← ENNReal.ofReal_mul hL0_nn, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ht_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ ζ_prev ^ α := by positivity
          have h2 := mul_nonneg (mul_nonneg hL0_nn hc_nn) (mul_nonneg h1 hKp_nn)
          have hsub : L_0 * (ζ_prev ^ α * (1 + C_s * K_pos)) + 2 * (ζ_prev ^ α * L_pos) ≤
              (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos) := by
            nlinarith [mul_nonneg hL0_nn h1, h2, mul_nonneg hc_nn (mul_nonneg h1 hLp_nn),
              mul_nonneg h1 hLp_nn, mul_nonneg (mul_nonneg hL0_nn h1) hKp_nn]
          nlinarith

/-- Block reduction from `T_X` to `T' ∈ M_B^X` via `Z ∈ M_X^X`: given
`M_op ∘L restrictSub T X = restrictOp G + N_op` on `X = B ∪ G` (`Disjoint B G`) with `T` invertible
on `X`, the operators `Z = R_X - T_X ∘L R_G ∘L M_op` and
`T' = T_X ∘L R_B - T_X ∘L R_G ∘L N_op` satisfy `Z ∘L T_X = T'` and
`IsLeftInverse B X T' (R_B ∘L greenOp X T)`. -/
theorem gluing_block_TZ_props {X B G : Finset (Fin d → ℤ)} (hX : X = B ∪ G)
    (hdisj : Disjoint B G) {T M_op N_op : L2Op d}
    (hinvX : IsInvertibleOn (X : Set (Fin d → ℤ)) T)
    (hM_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) M_op)
    (hN_blk : InBlockOp (G : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) N_op)
    (hMN : M_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (G : Set (Fin d → ℤ)) + N_op) :
    let T_X := restrictSub T (X : Set (Fin d → ℤ))
    let T' := T_X ∘L restrictOp (B : Set (Fin d → ℤ)) -
      T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L N_op
    let Z := restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L M_op
    InBlockOp (X : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) T' ∧
    InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) Z ∧
    Z ∘L T_X = T' ∧
    IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T'
      (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ)) T) := by
  intro T_X T' Z
  have hBX : (B : Set (Fin d → ℤ)) ⊆ (X : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact Set.subset_union_left
  have hGX : (G : Set (Fin d → ℤ)) ⊆ (X : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact Set.subset_union_right
  have hRX_split : restrictOp (X : Set (Fin d → ℤ)) =
      restrictOp (B : Set (Fin d → ℤ)) + restrictOp (G : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact restrictOp_union_of_disjoint (Finset.disjoint_coe.mpr hdisj)
  have hTX_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T_X :=
    inBlockOp_restrictSub T _
  have hT'_eq : T' = T_X ∘L restrictOp (B : Set (Fin d → ℤ)) - T_X ∘L N_op := by
    change T_X ∘L restrictOp (B : Set (Fin d → ℤ)) -
      T_X ∘L (restrictOp (G : Set (Fin d → ℤ)) ∘L N_op) = _
    rw [inBlockOp_comp_restrictOp_left hN_blk]
  have hZ_eq : Z = restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L M_op := by
    change restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L (restrictOp (G : Set (Fin d → ℤ)) ∘L M_op) = _
    rw [inBlockOp_comp_restrictOp_left hM_blk]
  have hT'_blk : InBlockOp (X : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) T' := by
    rw [hT'_eq, sub_eq_add_neg]
    exact inBlockOp_add (inBlockOp_comp_restrictOp_any hTX_blk _)
      (inBlockOp_neg (inBlockOp_comp hTX_blk (inBlockOp_of_subset hGX Subset.rfl hN_blk)))
  have hZ_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) Z := by
    rw [hZ_eq, sub_eq_add_neg]
    exact inBlockOp_add (inBlockOp_restrictOp _)
      (inBlockOp_neg (inBlockOp_comp hTX_blk (inBlockOp_of_subset hGX Subset.rfl hM_blk)))
  have hTX_split : T_X = T_X ∘L restrictOp (B : Set (Fin d → ℤ)) +
      T_X ∘L restrictOp (G : Set (Fin d → ℤ)) := by
    conv_lhs => rw [← inBlockOp_comp_restrictOp_right hTX_blk, hRX_split]
    exact ContinuousLinearMap.comp_add _ _ _
  have hZTX : Z ∘L T_X = T' := by
    calc Z ∘L T_X = restrictOp (X : Set (Fin d → ℤ)) ∘L T_X - T_X ∘L (M_op ∘L T_X) := by
          rw [hZ_eq, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
      _ = T_X - (T_X ∘L restrictOp (G : Set (Fin d → ℤ)) + T_X ∘L N_op) := by
          rw [inBlockOp_comp_restrictOp_left hTX_blk, hMN, ContinuousLinearMap.comp_add]
      _ = T' := by rw [hT'_eq]; nth_rw 1 [hTX_split]; abel
  refine ⟨hT'_blk, hZ_blk, hZTX, isLeftInverse_iff.mpr
    ⟨hT'_blk, inBlockOp_restrictOp_comp_any _ (greenOp_inBlockOp _ T), ?_⟩⟩
  rw [hT'_eq, ContinuousLinearMap.comp_sub]
  have h1 : (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ)) T) ∘L
      (T_X ∘L restrictOp (B : Set (Fin d → ℤ))) = restrictOp (B : Set (Fin d → ℤ)) := by
    calc (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ)) T) ∘L
          (T_X ∘L restrictOp (B : Set (Fin d → ℤ)))
        = restrictOp (B : Set (Fin d → ℤ)) ∘L
            ((greenOp (X : Set (Fin d → ℤ)) T ∘L T_X) ∘L restrictOp (B : Set (Fin d → ℤ))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = restrictOp (B : Set (Fin d → ℤ)) ∘L
            (restrictOp (X : Set (Fin d → ℤ)) ∘L restrictOp (B : Set (Fin d → ℤ))) := by
          rw [greenOp_comp_restrictSub hinvX]
      _ = restrictOp (B : Set (Fin d → ℤ)) := by
          rw [restrictOp_comp_of_subset_right hBX, restrictOp_comp_self]
  have h2 : (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ)) T) ∘L
      (T_X ∘L N_op) = 0 := by
    calc (restrictOp (B : Set (Fin d → ℤ)) ∘L greenOp (X : Set (Fin d → ℤ)) T) ∘L (T_X ∘L N_op)
        = restrictOp (B : Set (Fin d → ℤ)) ∘L
            ((greenOp (X : Set (Fin d → ℤ)) T ∘L T_X) ∘L N_op) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (restrictOp (B : Set (Fin d → ℤ)) ∘L restrictOp (X : Set (Fin d → ℤ))) ∘L
            (restrictOp (G : Set (Fin d → ℤ)) ∘L N_op) := by
          rw [greenOp_comp_restrictSub hinvX, ← ContinuousLinearMap.comp_assoc]
          nth_rw 1 [← inBlockOp_comp_restrictOp_left hN_blk]
      _ = (restrictOp (B : Set (Fin d → ℤ)) ∘L restrictOp (G : Set (Fin d → ℤ))) ∘L N_op := by
          rw [restrictOp_comp_of_subset hBX, ← ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [restrictOp_comp_disjoint (Finset.disjoint_coe.mpr hdisj),
          ContinuousLinearMap.zero_comp]
  rw [h1, h2, sub_zero]

/-- Truncated left inverse `V` of `T'` with polynomial diameter growth `ζ ^ α`: if `T' ∈ M_B^X`
has a left inverse `N₀ ∈ M_X^B` with `sobolevNorm 0 N₀ ≤ B_X0`, every `b ∈ B` lies within distance
`ζ ≥ 1` of `k : ℝ^d`, and `(1 + ζ)^{-α₁} * T'_α₁ * B_X0 ≤ 1 / 2`, then `T'` admits a left inverse
`V ∈ M_X^B` satisfying `sobolevNorm 0 V ≤ 2 * B_X0` and
`sobolevNorm α V ≤ 2 * 4^{max 0 α₁} * ζ ^ α * B_X0` for all `α ∈ [0, α₁]`. -/
theorem gluing_leftInverse_V_exists {B X : Finset (Fin d → ℤ)} {T' N₀ : L2Op d}
    {k : Fin d → ℝ} {ζ α₁ T'_α₁ B_X0 : ℝ}
    (hα₁ : 0 ≤ α₁) (hζ : 1 ≤ ζ) (hB_box : ∀ b ∈ B, ‖(fun i ↦ (b i : ℝ)) - k‖ ≤ ζ)
    (hleft₀ : IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T' N₀)
    (hN₀_0 : sobolevNorm 0 N₀ ≤ ENNReal.ofReal B_X0)
    (hT'_bound : sobolevNorm α₁ T' ≤ ENNReal.ofReal T'_α₁)
    (hsmall : (1 + ζ) ^ (-α₁) * T'_α₁ * B_X0 ≤ 1 / 2) :
    ∃ V : L2Op d,
      IsLeftInverse (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) T' V ∧
      sobolevNorm 0 V ≤ ENNReal.ofReal (2 * B_X0) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) α₁,
        sobolevNorm α V ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ max 0 α₁ * ζ ^ α * B_X0) := by
  rcases isLeftInverse_iff.mp hleft₀ with ⟨hT'_blk, hN₀_blk, hN₀T'⟩
  let Y : Set (Fin d → ℤ) := latticeBox (2 * ζ) k
  let E_op : L2Op d := restrictOp Y ∘L T'
  let P_op : L2Op d := T' - E_op
  have hP_eq : P_op = restrictOp Yᶜ ∘L T' := by
    have hY_union : restrictOp Y + restrictOp Yᶜ = ContinuousLinearMap.id ℂ (L2Lattice d) := by
      rw [← restrictOp_union_of_disjoint disjoint_compl_right, Set.union_compl_self,
        restrictOp_univ]
    calc P_op = ContinuousLinearMap.id ℂ (L2Lattice d) ∘L T' - restrictOp Y ∘L T' := by
          rw [ContinuousLinearMap.id_comp]
      _ = (restrictOp Y + restrictOp Yᶜ) ∘L T' - restrictOp Y ∘L T' := by rw [hY_union]
      _ = restrictOp Yᶜ ∘L T' := by rw [ContinuousLinearMap.add_comp, add_sub_cancel_left]
  have hP_blk : InBlockOp (X : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) P_op := by
    rw [hP_eq]; exact inBlockOp_restrictOp_comp_preserve _ hT'_blk
  have hP_van : ∀ m n, ‖m - n‖ ≤ ζ → opEntry P_op m n = 0 := by
    intro m n hmn; rw [hP_eq, opEntry_restrictOp_comp]
    by_cases hm : m ∈ Yᶜ
    · rw [Set.indicator_of_mem hm]
      by_cases hn : n ∈ B
      · exfalso
        have hmY : ¬ (‖(fun i ↦ (m i : ℝ)) - k‖ ≤ 2 * ζ) := by
          simpa [Y, mem_latticeBox_iff] using hm
        push Not at hmY
        have hnB : ‖(fun i ↦ (n i : ℝ)) - k‖ ≤ ζ := hB_box n hn
        have hmnR : ‖(fun i ↦ (m i : ℝ)) - (fun i ↦ (n i : ℝ))‖ ≤ ζ := by rwa [norm_int_pi_sub]
        have htri : ‖(fun i ↦ (m i : ℝ)) - k‖ ≤
            ‖(fun i ↦ (m i : ℝ)) - (fun i ↦ (n i : ℝ))‖ + ‖(fun i ↦ (n i : ℝ)) - k‖ := by
          simpa using norm_add_le ((fun i ↦ (m i : ℝ)) - (fun i ↦ (n i : ℝ)))
            ((fun i ↦ (n i : ℝ)) - k)
        linarith
      · exact inBlockOp_iff_opEntry.mp hT'_blk m n (Or.inr (Finset.mem_coe.mp.mt hn))
    · simp [hm]
  have hP_0 : sobolevNorm 0 P_op ≤ ENNReal.ofReal ((1 + ζ) ^ (-α₁)) * ENNReal.ofReal T'_α₁ := by
    have hsm := sobolevNorm_le_of_vanish_le (α' := 0) (α := α₁) hα₁ (by linarith) hP_van
    rw [sub_zero] at hsm
    refine hsm.trans (mul_le_mul' le_rfl ?_)
    rw [hP_eq]; exact (sobolevNorm_restrictOp_comp_le α₁ Yᶜ T').trans hT'_bound
  have hNP_small : sobolevNorm 0 N₀ * sobolevNorm 0 (-P_op) ≤ ENNReal.ofReal (1 / 2) := by
    rw [sobolevNorm_neg]
    by_cases hB0_nn : 0 ≤ B_X0
    · by_cases hT1_nn : 0 ≤ T'_α₁
      · calc sobolevNorm 0 N₀ * sobolevNorm 0 P_op
            ≤ ENNReal.ofReal B_X0 * (ENNReal.ofReal ((1 + ζ) ^ (-α₁)) * ENNReal.ofReal T'_α₁) :=
              mul_le_mul' hN₀_0 hP_0
          _ = ENNReal.ofReal ((1 + ζ) ^ (-α₁) * T'_α₁ * B_X0) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB0_nn]
              congr 1; ring
          _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hsmall
      · push Not at hT1_nn
        have hz : sobolevNorm 0 P_op = 0 :=
          le_antisymm (hP_0.trans_eq (by rw [ENNReal.ofReal_of_nonpos hT1_nn.le, mul_zero])) zero_le
        simp [hz]
    · push Not at hB0_nn
      have hz : sobolevNorm 0 N₀ = 0 :=
        le_antisymm (hN₀_0.trans_eq (ENNReal.ofReal_of_nonpos hB0_nn.le)) zero_le
      simp [hz]
  obtain ⟨V₀, hV₀_left, hV₀_0, _⟩ :=
    perturbation_leftInverse hleft₀ (inBlockOp_neg hP_blk) hNP_small
  have hTP_eq : T' + -P_op = E_op := by change T' + -(T' - E_op) = E_op; abel
  rw [hTP_eq] at hV₀_left
  rcases isLeftInverse_iff.mp hV₀_left with ⟨_, hV₀_blk, hV₀E⟩
  let V : L2Op d := V₀ ∘L restrictOp Y
  have hV_blk : InBlockOp (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) V :=
    inBlockOp_comp_restrictOp_preserve hV₀_blk Y
  have hVT' : V ∘L T' = restrictOp (B : Set (Fin d → ℤ)) := by
    change (V₀ ∘L restrictOp Y) ∘L T' = _; rwa [ContinuousLinearMap.comp_assoc]
  have hV_van : ∀ m n, 3 * ζ < ‖m - n‖ → opEntry V m n = 0 := by
    intro m n hmn; change opEntry (V₀ ∘L restrictOp Y) m n = 0; rw [opEntry_comp_restrictOp]
    by_cases hnY : n ∈ Y
    · rw [Set.indicator_of_mem hnY]
      by_cases hmB : m ∈ B
      · exfalso
        have hm_le : ‖(fun i ↦ (m i : ℝ)) - k‖ ≤ ζ := hB_box m hmB
        have hn_le : ‖(fun i ↦ (n i : ℝ)) - k‖ ≤ 2 * ζ := by
          simpa [Y, mem_latticeBox_iff] using hnY
        have hmnR : ‖m - n‖ ≤ 3 * ζ := by
          rw [← norm_int_pi_sub]
          calc ‖(fun i ↦ (m i : ℝ)) - (fun i ↦ (n i : ℝ))‖
              = ‖((fun i ↦ (m i : ℝ)) - k) - ((fun i ↦ (n i : ℝ)) - k)‖ := by congr 1; abel
            _ ≤ ‖(fun i ↦ (m i : ℝ)) - k‖ + ‖(fun i ↦ (n i : ℝ)) - k‖ := norm_sub_le _ _
            _ ≤ 3 * ζ := by linarith
        linarith
      · exact inBlockOp_iff_opEntry.mp hV₀_blk m n (Or.inl (Finset.mem_coe.mp.mt hmB))
    · simp [hnY]
  have hV_le_V0 (β : ℝ) : sobolevNorm β V ≤ sobolevNorm β V₀ :=
    sobolevNorm_comp_restrictOp_le β V₀ Y
  have hV_0 : sobolevNorm 0 V ≤ ENNReal.ofReal (2 * B_X0) := by
    by_cases hB0_nn : 0 ≤ B_X0
    · calc sobolevNorm 0 V ≤ 2 * sobolevNorm 0 N₀ := (hV_le_V0 0).trans hV₀_0
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal B_X0 := mul_le_mul' (by simp) hN₀_0
        _ = ENNReal.ofReal (2 * B_X0) := (ENNReal.ofReal_mul zero_le_two).symm
    · push Not at hB0_nn
      have hz : sobolevNorm 0 N₀ = 0 :=
        le_antisymm (hN₀_0.trans_eq (ENNReal.ofReal_of_nonpos hB0_nn.le)) zero_le
      have hV0z : sobolevNorm 0 V = 0 :=
        le_antisymm ((hV_le_V0 0).trans (hV₀_0.trans (by simp [hz]))) zero_le
      simp [hV0z]
  refine ⟨V, isLeftInverse_iff.mpr ⟨hT'_blk, hV_blk, hVT'⟩, hV_0, fun α hα ↦ ?_⟩
  by_cases hB0_nn : 0 ≤ B_X0
  · have hsm := sobolevNorm_le_of_vanish_gt (α' := 0) (α := α) hα.1 (by linarith) hV_van
    rw [sub_zero] at hsm
    have h4ζ : (1 + 3 * ζ) ^ α ≤ (4 : ℝ) ^ max 0 α₁ * ζ ^ α := by
      calc (1 + 3 * ζ) ^ α ≤ (4 * ζ) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα.1
        _ = (4 : ℝ) ^ α * ζ ^ α := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ (4 : ℝ) ^ max 0 α₁ * ζ ^ α :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hα.2.trans (le_max_right 0 α₁)))
              (by positivity)
    calc sobolevNorm α V ≤ ENNReal.ofReal ((1 + 3 * ζ) ^ α) * sobolevNorm 0 V := hsm
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ max 0 α₁ * ζ ^ α) * ENNReal.ofReal (2 * B_X0) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal h4ζ) hV_0
      _ = ENNReal.ofReal (2 * (4 : ℝ) ^ max 0 α₁ * ζ ^ α * B_X0) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · push Not at hB0_nn
    have hz : sobolevNorm 0 V = 0 :=
      le_antisymm (hV_0.trans_eq (ENNReal.ofReal_of_nonpos (by linarith))) zero_le
    simp [(sobolevNorm_eq_zero_iff 0 V).mp hz]

/-! ### 3. Master Constructive Block-Inverse Theorem -/

private lemma constructive_T'_sobolevNorm_le {B G : Finset (Fin d → ℤ)}
    {T_X N_op : L2Op d} {α₁ ζ_prev T_norm_α₁ K_pos : ℝ}
    (hα₁ : 0 < α₁) (hζp : 1 ≤ ζ_prev) (hTN_nn : 0 ≤ T_norm_α₁) (hKp_nn : 0 ≤ K_pos)
    (hN_blk : InBlockOp (G : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) N_op)
    (hTX_norm : sobolevNorm α₁ T_X ≤ ENNReal.ofReal T_norm_α₁)
    (hN0_one : sobolevNorm 0 N_op ≤ 1)
    (hNα₁ : sobolevNorm α₁ N_op ≤ ENNReal.ofReal
      (tameConst 2 α₁ * ((5 + neumannSeriesConst α₁) / 2) * ζ_prev ^ α₁ * (1 + K_pos))) :
    sobolevNorm α₁ (T_X ∘L restrictOp (B : Set (Fin d → ℤ)) -
      T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L N_op) ≤
      ENNReal.ofReal (constructiveSmallConst α₁ * T_norm_α₁ * (1 + K_pos) * ζ_prev ^ α₁) := by
  let C_t := tameConst 2 α₁
  let C_s := neumannSeriesConst α₁
  have hCt1 : 1 ≤ C_t := one_le_tameConst (by omega) α₁
  have hCs0 : 0 < C_s := neumannSeriesConst_pos α₁
  rw [inBlockOp_comp_restrictOp_left hN_blk]
  have hTX0 : sobolevNorm 0 T_X ≤ ENNReal.ofReal T_norm_α₁ :=
    (sobolevNorm_mono hα₁.le T_X).trans hTX_norm
  have hcompN : sobolevNorm α₁ (T_X ∘L N_op) ≤
      ENNReal.ofReal C_t * (ENNReal.ofReal 1 * ENNReal.ofReal T_norm_α₁ +
        ENNReal.ofReal T_norm_α₁ *
          ENNReal.ofReal (C_t * ((5 + C_s) / 2) * ζ_prev ^ α₁ * (1 + K_pos))) := by
    refine (sobolevNorm_comp_le hα₁.le T_X N_op).trans (mul_le_mul' le_rfl ?_)
    exact add_le_add (mul_le_mul' (by simpa using hN0_one) hTX_norm) (mul_le_mul' hTX0 hNα₁)
  calc sobolevNorm α₁ (T_X ∘L restrictOp (B : Set (Fin d → ℤ)) - T_X ∘L N_op)
      ≤ sobolevNorm α₁ (T_X ∘L restrictOp (B : Set (Fin d → ℤ))) +
          sobolevNorm α₁ (T_X ∘L N_op) := sobolevNorm_sub_le α₁ _ _
    _ ≤ ENNReal.ofReal T_norm_α₁ + ENNReal.ofReal C_t *
          (ENNReal.ofReal 1 * ENNReal.ofReal T_norm_α₁ +
            ENNReal.ofReal T_norm_α₁ *
              ENNReal.ofReal (C_t * ((5 + C_s) / 2) * ζ_prev ^ α₁ * (1 + K_pos))) :=
        add_le_add ((sobolevNorm_comp_restrictOp_le α₁ T_X _).trans hTX_norm) hcompN
    _ ≤ ENNReal.ofReal (constructiveSmallConst α₁ * T_norm_α₁ * (1 + K_pos) * ζ_prev ^ α₁) := by
        rw [← ENNReal.ofReal_mul zero_le_one, ← ENNReal.ofReal_mul hTN_nn,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hTN_nn (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [constructiveSmallConst_def]
        have hζp1 : 1 ≤ ζ_prev ^ α₁ := Real.one_le_rpow hζp hα₁.le
        have h1 : T_norm_α₁ ≤ T_norm_α₁ * (1 + K_pos) * ζ_prev ^ α₁ := by
          calc T_norm_α₁ = T_norm_α₁ * 1 * 1 := by ring
            _ ≤ T_norm_α₁ * (1 + K_pos) * ζ_prev ^ α₁ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hTN_nn) hζp1
                  zero_le_one (by positivity)
        have hCt2 : C_t ≤ C_t ^ 2 := by nlinarith
        have hTN_pos : 0 ≤ T_norm_α₁ * (1 + K_pos) * ζ_prev ^ α₁ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hCt2 hTN_pos,
          mul_nonneg (sq_nonneg C_t) hTN_pos,
          mul_nonneg (mul_nonneg (sq_nonneg C_t) hCs0.le) hTN_pos]

private lemma constructive_greenOp_eq_Ginv {X B G : Finset (Fin d → ℤ)}
    (hX : X = B ∪ G) (hdisj : Disjoint B G) {T M_op N_op T' Z V : L2Op d}
    (hM_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) M_op)
    (hN_blk : InBlockOp (G : Set (Fin d → ℤ)) (B : Set (Fin d → ℤ)) N_op)
    (hV_blk : InBlockOp (B : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) V)
    (hZ_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) Z)
    (hMN_eq : M_op ∘L restrictSub T (X : Set (Fin d → ℤ)) =
      restrictOp (G : Set (Fin d → ℤ)) + N_op)
    (hZTX : Z ∘L restrictSub T (X : Set (Fin d → ℤ)) = T')
    (hVT' : V ∘L T' = restrictOp (B : Set (Fin d → ℤ))) :
    greenOp (X : Set (Fin d → ℤ)) T = M_op - N_op ∘L (V ∘L Z) + V ∘L Z := by
  have hBX_sub : (B : Set (Fin d → ℤ)) ⊆ (X : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact Set.subset_union_left
  have hGX_sub : (G : Set (Fin d → ℤ)) ⊆ (X : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact Set.subset_union_right
  have hRX_split : restrictOp (X : Set (Fin d → ℤ)) =
      restrictOp (B : Set (Fin d → ℤ)) + restrictOp (G : Set (Fin d → ℤ)) := by
    rw [hX, Finset.coe_union]; exact restrictOp_union_of_disjoint (Finset.disjoint_coe.mpr hdisj)
  have hVZ_blk := inBlockOp_comp hV_blk hZ_blk
  have hGinv_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ))
      (M_op - N_op ∘L (V ∘L Z) + V ∘L Z) := by
    rw [sub_eq_add_neg]
    exact inBlockOp_add
      (inBlockOp_add (inBlockOp_of_subset hGX_sub Subset.rfl hM_blk)
        (inBlockOp_neg (inBlockOp_of_subset hGX_sub Subset.rfl (inBlockOp_comp hN_blk hVZ_blk))))
      (inBlockOp_of_subset hBX_sub Subset.rfl hVZ_blk)
  have hGinv_left : IsLeftInverse (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ))
      (restrictSub T (X : Set (Fin d → ℤ))) (M_op - N_op ∘L (V ∘L Z) + V ∘L Z) := by
    refine isLeftInverse_iff.mpr ⟨inBlockOp_restrictSub T _, hGinv_blk, ?_⟩
    have hVZT : (V ∘L Z) ∘L restrictSub T (X : Set (Fin d → ℤ)) =
        restrictOp (B : Set (Fin d → ℤ)) := by rw [ContinuousLinearMap.comp_assoc, hZTX, hVT']
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp, hMN_eq,
      ContinuousLinearMap.comp_assoc N_op, hVZT, inBlockOp_comp_restrictOp_right hN_blk, hRX_split]
    abel
  exact (isInvertibleOn_of_leftInverse_finite hGinv_left).2

private lemma constructive_Z_bounds {X G : Finset (Fin d → ℤ)}
    {T_X M_op : L2Op d} {α α₁ ζ ζ_prev T_norm_α₁ L_0 K_pos L_pos : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) α₁) (hζp : 1 ≤ ζ_prev) (hζ : ζ_prev ≤ ζ)
    (hTN_nn : 0 ≤ T_norm_α₁) (hL0_nn : 0 ≤ L_0) (hKp_nn : 0 ≤ K_pos) (hLp_nn : 0 ≤ L_pos)
    (hM_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) M_op)
    (hTX_norm : sobolevNorm α₁ T_X ≤ ENNReal.ofReal T_norm_α₁)
    (hM0 : sobolevNorm 0 M_op ≤ ENNReal.ofReal (2 * L_0))
    (hMα : sobolevNorm α M_op ≤ ENNReal.ofReal (tameConst 2 α₁ * (3 + neumannSeriesConst α₁) *
      ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos))) :
    let Z := restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L restrictOp (G : Set (Fin d → ℤ)) ∘L M_op
    let F_L := 1 + L_0 * (1 + K_pos) + L_pos
    sobolevNorm 0 Z ≤ ENNReal.ofReal (2 * (1 + T_norm_α₁) * F_L) ∧
    sobolevNorm α Z ≤ ENNReal.ofReal (tameConst 2 α₁ ^ 2 * (5 + neumannSeriesConst α₁) *
      ζ ^ α * (1 + T_norm_α₁) * F_L) := by
  intro Z F_L
  let C_t := tameConst 2 α₁; let C_s := neumannSeriesConst α₁
  have hCt1 : 1 ≤ C_t := one_le_tameConst (by omega) α₁
  have hCs0 : 0 < C_s := neumannSeriesConst_pos α₁
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le hα.1 hα.2
  have ht := tameConst_mono_right 2 (by omega) hα.2
  have hζ1 : 1 ≤ ζ := hζp.trans hζ
  have hζp_le_ζα : ζ_prev ^ α ≤ ζ ^ α := Real.rpow_le_rpow (by linarith) hζ hα.1.le
  have h1_le_ζα : 1 ≤ ζ ^ α := Real.one_le_rpow hζ1 hα.1.le
  have hFL_pos : 1 ≤ F_L := by change 1 ≤ 1 + L_0 * (1 + K_pos) + L_pos; nlinarith
  have hL0_le_FL : L_0 ≤ F_L := by change L_0 ≤ 1 + L_0 * (1 + K_pos) + L_pos; nlinarith
  have hLL_le_FL : L_0 * (1 + K_pos) + L_pos ≤ F_L := by
    change L_0 * (1 + K_pos) + L_pos ≤ 1 + L_0 * (1 + K_pos) + L_pos; linarith
  have hZ_eq : Z = restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L M_op := by
    change restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L (restrictOp (G : Set (Fin d → ℤ)) ∘L M_op) = _
    rw [inBlockOp_comp_restrictOp_left hM_blk]
  have hTX0 : sobolevNorm 0 T_X ≤ ENNReal.ofReal T_norm_α₁ :=
    (sobolevNorm_mono hα₁_pos.le T_X).trans hTX_norm
  have hTXα : sobolevNorm α T_X ≤ ENNReal.ofReal T_norm_α₁ :=
    (sobolevNorm_mono hα.2 T_X).trans hTX_norm
  refine ⟨?_, ?_⟩
  · rw [hZ_eq]
    calc sobolevNorm 0 (restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L M_op)
        ≤ 1 + sobolevNorm 0 T_X * sobolevNorm 0 M_op :=
          (sobolevNorm_sub_le 0 _ _).trans
            (add_le_add (sobolevNorm_restrictOp_le_one 0 _) (sobolevNorm_zero_comp_le _ _))
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal T_norm_α₁ * ENNReal.ofReal (2 * L_0) := by
          rw [ENNReal.ofReal_one]; exact add_le_add le_rfl (mul_le_mul' hTX0 hM0)
      _ ≤ ENNReal.ofReal (2 * (1 + T_norm_α₁) * F_L) := by
          rw [← ENNReal.ofReal_mul hTN_nn, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [hZ_eq]
    have hTM : sobolevNorm α (T_X ∘L M_op) ≤ ENNReal.ofReal C_t *
        (ENNReal.ofReal (2 * L_0) * ENNReal.ofReal T_norm_α₁ + ENNReal.ofReal T_norm_α₁ *
          ENNReal.ofReal (C_t * (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos))) :=
      (sobolevNorm_comp_le hα.1.le T_X M_op).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ht)
        (add_le_add (mul_le_mul' hM0 hTXα) (mul_le_mul' hTX0 hMα)))
    calc sobolevNorm α (restrictOp (X : Set (Fin d → ℤ)) - T_X ∘L M_op)
        ≤ ENNReal.ofReal 1 + sobolevNorm α (T_X ∘L M_op) := by
          rw [ENNReal.ofReal_one]
          exact (sobolevNorm_sub_le α _ _).trans
            (add_le_add (sobolevNorm_restrictOp_le_one α _) le_rfl)
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal C_t *
            (ENNReal.ofReal (2 * L_0) * ENNReal.ofReal T_norm_α₁ + ENNReal.ofReal T_norm_α₁ *
              ENNReal.ofReal (C_t * (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos))) :=
          add_le_add le_rfl hTM
      _ ≤ ENNReal.ofReal (C_t ^ 2 * (5 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hTN_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hp1 : 1 ≤ C_t ^ 2 * (5 + C_s) * ζ ^ α * F_L := by
            have hzF := one_le_mul_of_one_le_of_one_le h1_le_ζα hFL_pos
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (C_t ^ 2 * (5 + C_s)) * (ζ ^ α * F_L) :=
                  mul_le_mul (by nlinarith) hzF zero_le_one (by positivity)
              _ = _ := by ring
          have hp2 : C_t * (2 * L_0 * T_norm_α₁) ≤ 2 * C_t ^ 2 * ζ ^ α * T_norm_α₁ * F_L := by
            have hLF := hL0_le_FL.trans (le_mul_of_one_le_left (by positivity) h1_le_ζα)
            calc C_t * (2 * L_0 * T_norm_α₁) = T_norm_α₁ * ((2 * C_t) * L_0) := by ring
              _ ≤ T_norm_α₁ * ((2 * C_t ^ 2) * (ζ ^ α * F_L)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) hLF hL0_nn (by positivity))
                    hTN_nn
              _ = _ := by ring
          have hp3 : C_t * (T_norm_α₁ * (C_t * (3 + C_s) * ζ_prev ^ α *
              (L_0 * (1 + K_pos) + L_pos))) ≤ C_t ^ 2 * (3 + C_s) * ζ ^ α * T_norm_α₁ * F_L := by
            have hM_sub := mul_le_mul hζp_le_ζα hLL_le_FL (by positivity) (by positivity)
            calc C_t * (T_norm_α₁ * (C_t * (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos)))
                = (C_t ^ 2 * (3 + C_s) * T_norm_α₁) *
                    (ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos)) := by ring
              _ ≤ (C_t ^ 2 * (3 + C_s) * T_norm_α₁) * (ζ ^ α * F_L) :=
                  mul_le_mul_of_nonneg_left hM_sub (by positivity)
              _ = _ := by ring
          linarith

private lemma constructive_VZ_NVZ_bounds {V Z N_op : L2Op d}
    {α α₁ ζ ζ_prev T_norm_α₁ F_L B_X0 K_pos : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) α₁) (hζp : 1 ≤ ζ_prev) (hζ : ζ_prev ≤ ζ)
    (hTN_nn : 0 ≤ T_norm_α₁) (hFL_pos : 1 ≤ F_L) (hBX0_nn : 0 ≤ B_X0) (hKp_nn : 0 ≤ K_pos)
    (hV_0 : sobolevNorm 0 V ≤ ENNReal.ofReal (2 * B_X0))
    (hV_α : sobolevNorm α V ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ max 0 α₁ * ζ ^ α * B_X0))
    (hZ_0 : sobolevNorm 0 Z ≤ ENNReal.ofReal (2 * (1 + T_norm_α₁) * F_L))
    (hZ_α : sobolevNorm α Z ≤ ENNReal.ofReal (tameConst 2 α₁ ^ 2 * (5 + neumannSeriesConst α₁) *
      ζ ^ α * (1 + T_norm_α₁) * F_L))
    (hN0_one : sobolevNorm 0 N_op ≤ 1)
    (hNα : sobolevNorm α N_op ≤ ENNReal.ofReal (tameConst 2 α₁ *
      ((5 + neumannSeriesConst α₁) / 2) * ζ_prev ^ α * (1 + K_pos))) :
    let C_4 := (4 : ℝ) ^ max 0 α₁
    let C_t := tameConst 2 α₁
    let C_s := neumannSeriesConst α₁
    sobolevNorm α (V ∘L Z) ≤
      ENNReal.ofReal (14 * C_4 * C_t ^ 3 * (1 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0) ∧
    sobolevNorm α (N_op ∘L (V ∘L Z)) ≤
      ENNReal.ofReal (24 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * ζ ^ α *
        (1 + T_norm_α₁) * (1 + K_pos) * F_L * B_X0) := by
  intro C_4 C_t C_s
  have hCt1 : 1 ≤ C_t := one_le_tameConst (by omega) α₁
  have hCs0 : 0 < C_s := neumannSeriesConst_pos α₁
  have hC4_1 : 1 ≤ C_4 := Real.one_le_rpow (by norm_num) (le_max_left 0 α₁)
  have ht := tameConst_mono_right 2 (by omega) hα.2
  have hζp_le_ζα : ζ_prev ^ α ≤ ζ ^ α := Real.rpow_le_rpow (by linarith) hζ hα.1.le
  have hζ_nn : 0 ≤ ζ ^ α := by have := hζp.trans hζ; positivity
  have hVZ_0 : sobolevNorm 0 (V ∘L Z) ≤ ENNReal.ofReal (4 * (1 + T_norm_α₁) * F_L * B_X0) := by
    calc sobolevNorm 0 (V ∘L Z) ≤ sobolevNorm 0 V * sobolevNorm 0 Z := sobolevNorm_zero_comp_le _ _
      _ ≤ ENNReal.ofReal (2 * B_X0) * ENNReal.ofReal (2 * (1 + T_norm_α₁) * F_L) :=
          mul_le_mul' hV_0 hZ_0
      _ = ENNReal.ofReal (4 * (1 + T_norm_α₁) * F_L * B_X0) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  let W_VZ : ℝ := 14 * C_4 * C_t ^ 3 * (1 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0
  have hVZ_α : sobolevNorm α (V ∘L Z) ≤ ENNReal.ofReal W_VZ := by
    calc sobolevNorm α (V ∘L Z)
        ≤ ENNReal.ofReal C_t * (sobolevNorm 0 Z * sobolevNorm α V +
            sobolevNorm 0 V * sobolevNorm α Z) :=
          (sobolevNorm_comp_le hα.1.le V Z).trans
            (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl)
      _ ≤ ENNReal.ofReal C_t *
            (ENNReal.ofReal (2 * (1 + T_norm_α₁) * F_L) *
                ENNReal.ofReal (2 * C_4 * ζ ^ α * B_X0) +
              ENNReal.ofReal (2 * B_X0) *
                ENNReal.ofReal (C_t ^ 2 * (5 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L)) :=
          mul_le_mul' le_rfl (add_le_add (mul_le_mul' hZ_0 hV_α) (mul_le_mul' hV_0 hZ_α))
      _ ≤ ENNReal.ofReal W_VZ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hbase_nn : 0 ≤ ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0 := by positivity
          have h1 : 4 * C_4 * C_t ≤ 4 * C_4 * C_t ^ 3 * (1 + C_s) := by
            have hsub := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hCt1)
              (by linarith : 1 ≤ 1 + C_s)
            calc 4 * C_4 * C_t = 4 * C_4 * C_t * 1 := by ring
              _ ≤ 4 * C_4 * C_t * (C_t ^ 2 * (1 + C_s)) :=
                  mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = _ := by ring
          have h2 : 2 * C_t ^ 3 * (5 + C_s) ≤ 10 * C_4 * C_t ^ 3 * (1 + C_s) := by
            have hc : 2 * C_t ^ 3 ≤ 2 * C_4 * C_t ^ 3 := by
              have : 0 ≤ 2 * C_t ^ 3 := by positivity
              nlinarith
            calc 2 * C_t ^ 3 * (5 + C_s) ≤ (2 * C_4 * C_t ^ 3) * (5 * (1 + C_s)) :=
                  mul_le_mul hc (by linarith) (by positivity) (by positivity)
              _ = _ := by ring
          change C_t * (2 * (1 + T_norm_α₁) * F_L * (2 * C_4 * ζ ^ α * B_X0) +
              2 * B_X0 * (C_t ^ 2 * (5 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L)) ≤
            14 * C_4 * C_t ^ 3 * (1 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0
          nlinarith [mul_le_mul_of_nonneg_right h1 hbase_nn,
            mul_le_mul_of_nonneg_right h2 hbase_nn]
  refine ⟨hVZ_α, ?_⟩
  calc sobolevNorm α (N_op ∘L (V ∘L Z))
      ≤ ENNReal.ofReal C_t * (sobolevNorm 0 (V ∘L Z) * sobolevNorm α N_op +
          sobolevNorm 0 N_op * sobolevNorm α (V ∘L Z)) :=
        (sobolevNorm_comp_le hα.1.le N_op _).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl)
    _ ≤ ENNReal.ofReal C_t *
          (ENNReal.ofReal (4 * (1 + T_norm_α₁) * F_L * B_X0) *
              ENNReal.ofReal (C_t * ((5 + C_s) / 2) * ζ_prev ^ α * (1 + K_pos)) +
            ENNReal.ofReal 1 * ENNReal.ofReal W_VZ) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' hVZ_0 hNα)
          (mul_le_mul' (by simpa using hN0_one) hVZ_α))
    _ ≤ ENNReal.ofReal (24 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * ζ ^ α *
          (1 + T_norm_α₁) * (1 + K_pos) * F_L * B_X0) := by
        have hW_nn : 0 ≤ W_VZ := by
          change 0 ≤ 14 * C_4 * C_t ^ 3 * (1 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0
          positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_one,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hterm1 : C_t * (4 * (1 + T_norm_α₁) * F_L * B_X0 *
            (C_t * ((5 + C_s) / 2) * ζ_prev ^ α * (1 + K_pos))) ≤
            10 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * ζ ^ α *
              (1 + T_norm_α₁) * (1 + K_pos) * F_L * B_X0 := by
          have h12 := one_le_mul_of_one_le_of_one_le hC4_1 (one_le_pow₀ (n := 2) hCt1)
          have hc : C_t ^ 2 ≤ C_4 * C_t ^ 4 := by
            calc C_t ^ 2 = C_t ^ 2 * 1 := by ring
              _ ≤ C_t ^ 2 * (C_4 * C_t ^ 2) := mul_le_mul_of_nonneg_left h12 (sq_nonneg C_t)
              _ = _ := by ring
          have hcoef : 2 * C_t ^ 2 * (5 + C_s) ≤ 10 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 := by
            nlinarith [mul_le_mul hc (by nlinarith : 5 + C_s ≤ 5 * (1 + C_s) ^ 2)
              (by positivity) (by positivity)]
          calc C_t * (4 * (1 + T_norm_α₁) * F_L * B_X0 *
                (C_t * ((5 + C_s) / 2) * ζ_prev ^ α * (1 + K_pos)))
              = (2 * C_t ^ 2 * (5 + C_s)) * ζ_prev ^ α *
                  ((1 + T_norm_α₁) * (1 + K_pos) * F_L * B_X0) := by ring
            _ ≤ (10 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2) * ζ ^ α *
                  ((1 + T_norm_α₁) * (1 + K_pos) * F_L * B_X0) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hcoef hζp_le_ζα (by positivity) (by positivity)) (by positivity)
            _ = _ := by ring
        have hterm2 : C_t * (1 * W_VZ) ≤ 14 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * ζ ^ α *
            (1 + T_norm_α₁) * (1 + K_pos) * F_L * B_X0 := by
          have hcoef := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + C_s)
            (by linarith : 1 ≤ 1 + K_pos)
          calc C_t * (1 * W_VZ)
              = (14 * C_4 * C_t ^ 4 * (1 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0) * 1 := by
                change C_t * (1 * (14 * C_4 * C_t ^ 3 * (1 + C_s) * ζ ^ α *
                  (1 + T_norm_α₁) * F_L * B_X0)) = _; ring
            _ ≤ (14 * C_4 * C_t ^ 4 * (1 + C_s) * ζ ^ α * (1 + T_norm_α₁) * F_L * B_X0) *
                  ((1 + C_s) * (1 + K_pos)) := mul_le_mul_of_nonneg_left hcoef (by positivity)
            _ = _ := by ring
        linarith

private lemma constructive_final_real_bound {C_t C_s C_4 z_p z T_n K_p LL F_L B_0 : ℝ}
    (hCt : 1 ≤ C_t) (hCs : 0 ≤ C_s) (hC4 : 1 ≤ C_4) (hzp : 0 ≤ z_p) (hz : z_p ≤ z)
    (hTn : 0 ≤ T_n) (hKp : 0 ≤ K_p) (hLL0 : 0 ≤ LL) (hLL : LL ≤ F_L) (hFL : 1 ≤ F_L)
    (hB0 : 0 ≤ B_0) :
    C_t * (3 + C_s) * z_p * LL +
      24 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * B_0 +
      14 * C_4 * C_t ^ 3 * (1 + C_s) * z * (1 + T_n) * F_L * B_0 ≤
      60 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0) := by
  have hz0 : 0 ≤ z := hzp.trans hz
  have hM1 : C_t * (3 + C_s) ≤ 3 * (C_4 * C_t ^ 4 * (1 + C_s) ^ 2) := by
    have h1 : C_t ≤ C_4 * C_t ^ 4 := by
      have : 1 ≤ C_4 * C_t ^ 3 := one_le_mul_of_one_le_of_one_le hC4 (one_le_pow₀ hCt)
      nlinarith
    calc C_t * (3 + C_s) ≤ (C_4 * C_t ^ 4) * (3 * (1 + C_s) ^ 2) :=
          mul_le_mul h1 (by nlinarith) (by positivity) (by positivity)
      _ = 3 * (C_4 * C_t ^ 4 * (1 + C_s) ^ 2) := by ring
  have hM2 : z_p * LL ≤ z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0) := by
    have h1 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + T_n) (by linarith : 1 ≤ 1 + K_p))
      (by linarith : 1 ≤ 1 + B_0)
    calc z_p * LL ≤ (z * F_L) * 1 := by rw [mul_one]; exact mul_le_mul hz hLL hLL0 hz0
      _ ≤ (z * F_L) * ((1 + T_n) * (1 + K_p) * (1 + B_0)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h1 : C_t * (3 + C_s) * z_p * LL ≤
      3 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0) := by
    calc C_t * (3 + C_s) * z_p * LL = (C_t * (3 + C_s)) * (z_p * LL) := by ring
      _ ≤ (3 * (C_4 * C_t ^ 4 * (1 + C_s) ^ 2)) *
            (z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0)) :=
          mul_le_mul hM1 hM2 (by positivity) (by positivity)
      _ = _ := by ring
  have h2 : 24 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * B_0 ≤
      24 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 14 * C_4 * C_t ^ 3 * (1 + C_s) * z * (1 + T_n) * F_L * B_0 ≤
      14 * C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0) := by
    have hc1 := mul_le_mul (pow_le_pow_right₀ hCt (by omega : 3 ≤ 4))
      (by nlinarith : 1 + C_s ≤ (1 + C_s) ^ 2) (by positivity) (by positivity)
    calc 14 * C_4 * C_t ^ 3 * (1 + C_s) * z * (1 + T_n) * F_L * B_0
        = ((C_t ^ 3 * (1 + C_s)) * B_0) * (14 * C_4 * z * (1 + T_n) * F_L) := by ring
      _ ≤ ((C_t ^ 4 * (1 + C_s) ^ 2) * ((1 + K_p) * (1 + B_0))) *
            (14 * C_4 * z * (1 + T_n) * F_L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc1 (by nlinarith) hB0 (by positivity))
            (by positivity)
      _ = _ := by ring
  have h4 : 0 ≤ C_4 * C_t ^ 4 * (1 + C_s) ^ 2 * z * (1 + T_n) * (1 + K_p) * F_L * (1 + B_0) := by
    positivity
  linarith

/-- Master constructive block-inverse Sobolev bound: given `X = B ∪ G` (`Disjoint B G`), `B`
contained in `latticeBox ζ k` (`ζ ≥ ζ_prev ≥ 1`), `T` invertible on `X` with
`sobolevNorm 0 (greenOp X T) ≤ B_X0`, `sobolevNorm α₁ (restrictSub T X) ≤ T_norm_α₁`, and
row-glued operators `K_op, L_op ∈ M_X^G` on the collar `G` satisfying the smallness hypothesis
`constructiveSmallConst α₁ * T_norm_α₁ * (1 + K_pos) * (1 + ζ)^{-α₁} * ζ_prev^{α₁} * B_X0 ≤ 1 / 2`,
every `α ∈ (0, α₁]` satisfies the explicit polynomial-diameter Sobolev bound controlled by
`constructiveBlockConst α₁`. -/
theorem constructive_block_sobolev_bound {X B G : Finset (Fin d → ℤ)} (hX : X = B ∪ G)
    (hdisj : Disjoint B G) {k : Fin d → ℝ} {ζ ζ_prev α₁ T_norm_α₁ B_X0 L_0 K_pos L_pos : ℝ}
    {T K_op L_op : L2Op d}
    (hα₁ : 0 < α₁) (hζp : 1 ≤ ζ_prev) (hζ : ζ_prev ≤ ζ)
    (hB_box : ∀ b ∈ B, ‖(fun i ↦ (b i : ℝ)) - k‖ ≤ ζ)
    (hTN_nn : 0 ≤ T_norm_α₁) (hBX0_nn : 0 ≤ B_X0)
    (hL0_nn : 0 ≤ L_0) (hKp_nn : 0 ≤ K_pos) (hLp_nn : 0 ≤ L_pos)
    (hinvX : IsInvertibleOn (X : Set (Fin d → ℤ)) T)
    (hGX0 : sobolevNorm 0 (greenOp (X : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal B_X0)
    (hTX_norm : sobolevNorm α₁ (restrictSub T (X : Set (Fin d → ℤ))) ≤ ENNReal.ofReal T_norm_α₁)
    (hK_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op)
    (hL_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op)
    (hgl : L_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (G : Set (Fin d → ℤ)) + K_op)
    (hK0 : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2))
    (hL0 : sobolevNorm 0 L_op ≤ ENNReal.ofReal L_0)
    (hKα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤ ENNReal.ofReal (ζ_prev ^ α * K_pos))
    (hLα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤ ENNReal.ofReal (ζ_prev ^ α * L_pos))
    (hsmall : constructiveSmallConst α₁ * T_norm_α₁ * (1 + K_pos) *
      (1 + ζ) ^ (-α₁) * ζ_prev ^ α₁ * B_X0 ≤ 1 / 2) :
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (X : Set (Fin d → ℤ)) T) ≤
        ENNReal.ofReal (constructiveBlockConst α₁ * ζ ^ α * (1 + T_norm_α₁) * (1 + K_pos) *
          (1 + L_0 * (1 + K_pos) + L_pos) * (1 + B_X0)) := by
  obtain ⟨M_op, N_op, hM_blk, hN_blk, hMN_eq, _, hN0_one, hM0, hNα, hMα⟩ :=
    gluing_collar_MN_exists hX hdisj hK_blk hL_blk hgl hζp hL0_nn hKp_nn hLp_nn hK0 hL0 hKα hLα
  obtain ⟨_, hZ_blk, hZTX, hleft₀⟩ := gluing_block_TZ_props hX hdisj hinvX hM_blk hN_blk hMN_eq
  have hT'_α1 := constructive_T'_sobolevNorm_le hα₁ hζp hTN_nn hKp_nn hN_blk hTX_norm hN0_one
    (hNα α₁ ⟨hα₁, le_rfl⟩)
  have hN0_left : sobolevNorm 0 (restrictOp (B : Set (Fin d → ℤ)) ∘L
      greenOp (X : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal B_X0 := by
    simpa only [one_mul] using (sobolevNorm_zero_comp_le _ _).trans
      (mul_le_mul' (sobolevNorm_restrictOp_le_one 0 _) hGX0)
  obtain ⟨V, hV_left, hV_0, hV_α⟩ := gluing_leftInverse_V_exists hα₁.le (hζp.trans hζ) hB_box
    hleft₀ hN0_left hT'_α1 (by linarith)
  rcases isLeftInverse_iff.mp hV_left with ⟨_, hV_blk, hVT'⟩
  intro α hα
  rw [constructive_greenOp_eq_Ginv hX hdisj hM_blk hN_blk hV_blk hZ_blk hMN_eq hZTX hVT']
  have hFL_pos : 1 ≤ 1 + L_0 * (1 + K_pos) + L_pos := by nlinarith
  obtain ⟨hZ_0, hZ_α⟩ := constructive_Z_bounds hα hζp hζ hTN_nn hL0_nn hKp_nn hLp_nn
    hM_blk hTX_norm hM0 (hMα α hα)
  obtain ⟨hVZ_α, hNVZ_α⟩ := constructive_VZ_NVZ_bounds hα hζp hζ hTN_nn hFL_pos hBX0_nn hKp_nn
    hV_0 (hV_α α ⟨hα.1.le, hα.2⟩) hZ_0 hZ_α hN0_one (hNα α hα)
  have hζp_nn : 0 ≤ ζ_prev ^ α := by positivity
  have hζp_le : ζ_prev ^ α ≤ ζ ^ α := Real.rpow_le_rpow (by linarith) hζ hα.1.le
  have hζ_nn : 0 ≤ ζ ^ α := hζp_nn.trans hζp_le
  have hC4_1 : 1 ≤ (4 : ℝ) ^ max 0 α₁ := Real.one_le_rpow (by norm_num) (le_max_left 0 α₁)
  have hCt1 : 1 ≤ tameConst 2 α₁ := one_le_tameConst (by omega) α₁
  have hCs0 : 0 ≤ neumannSeriesConst α₁ := (neumannSeriesConst_pos α₁).le
  refine (((sobolevNorm_add_le α _ _).trans (add_le_add (sobolevNorm_sub_le α _ _) le_rfl)).trans
    (add_le_add (add_le_add (hMα α hα) hNVZ_α) hVZ_α)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), constructiveBlockConst_def]
  exact ENNReal.ofReal_le_ofReal (constructive_final_real_bound hCt1 hCs0 hC4_1 hζp_nn hζp_le
    hTN_nn hKp_nn (by positivity) (by linarith) hFL_pos hBX0_nn)

/-- Specialization of `constructive_block_sobolev_bound` to `T = shiftedOp v ω φ ε θ (v θ₀)` with
the universal scale- and `(ε, θ, θ₀)`-independent operator bound
`T_norm_α₁ = W_norm + 2 * stripSupNorm R v`. -/
theorem constructive_block_sobolev_bound_shiftedOp {R : ℝ} {v : ℂ → ℂ}
    (hper : ∀ z, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip R))
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε θ θ₀ : ℂ}
    (hθ : θ ∈ complexStrip R) (hθ₀ : θ₀ ∈ complexStrip R) (hε : ‖ε‖ ≤ 1)
    {α₁ W_norm : ℝ} (hα₁ : 0 < α₁) (hW0 : 0 ≤ W_norm)
    (hW : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {X B G : Finset (Fin d → ℤ)} (hX : X = B ∪ G) (hdisj : Disjoint B G)
    {k : Fin d → ℝ} {ζ ζ_prev B_X0 L_0 K_pos L_pos : ℝ}
    (hζp : 1 ≤ ζ_prev) (hζ : ζ_prev ≤ ζ)
    (hB_box : ∀ b ∈ B, ‖(fun i ↦ (b i : ℝ)) - k‖ ≤ ζ)
    (hBX0_nn : 0 ≤ B_X0) (hL0_nn : 0 ≤ L_0) (hKp_nn : 0 ≤ K_pos) (hLp_nn : 0 ≤ L_pos)
    {K_op L_op : L2Op d}
    (hinvX : IsInvertibleOn (X : Set (Fin d → ℤ)) (shiftedOp v ω φ ε θ (v θ₀)))
    (hGX0 : sobolevNorm 0 (greenOp (X : Set (Fin d → ℤ)) (shiftedOp v ω φ ε θ (v θ₀))) ≤
      ENNReal.ofReal B_X0)
    (hK_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op)
    (hL_blk : InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op)
    (hgl : L_op ∘L restrictSub (shiftedOp v ω φ ε θ (v θ₀)) (X : Set (Fin d → ℤ)) =
      restrictOp (G : Set (Fin d → ℤ)) + K_op)
    (hK0 : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2))
    (hL0 : sobolevNorm 0 L_op ≤ ENNReal.ofReal L_0)
    (hKα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤ ENNReal.ofReal (ζ_prev ^ α * K_pos))
    (hLα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤ ENNReal.ofReal (ζ_prev ^ α * L_pos))
    (hsmall : constructiveSmallConst α₁ * (W_norm + 2 * stripSupNorm R v) * (1 + K_pos) *
      (1 + ζ) ^ (-α₁) * ζ_prev ^ α₁ * B_X0 ≤ 1 / 2) :
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (X : Set (Fin d → ℤ)) (shiftedOp v ω φ ε θ (v θ₀))) ≤
        ENNReal.ofReal (constructiveBlockConst α₁ * ζ ^ α *
          (1 + W_norm + 2 * stripSupNorm R v) * (1 + K_pos) *
          (1 + L_0 * (1 + K_pos) + L_pos) * (1 + B_X0)) := by
  have hθn_mem (n : Fin d → ℤ) : θ + (dotOmega n ω : ℂ) ∈ complexStrip R :=
    mem_complexStrip.mpr (by simpa using mem_complexStrip.mp hθ)
  have hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, by rintro _ ⟨n, rfl⟩; exact norm_le_stripSupNorm hper hcont (hθn_mem n)⟩
  have hv_nn := stripSupNorm_nonneg R v
  have hTX_norm : sobolevNorm α₁
      (restrictSub (shiftedOp v ω φ ε θ (v θ₀)) (X : Set (Fin d → ℤ))) ≤
      ENNReal.ofReal (W_norm + 2 * stripSupNorm R v) := by
    calc sobolevNorm α₁ (restrictSub (shiftedOp v ω φ ε θ (v θ₀)) (X : Set (Fin d → ℤ)))
        ≤ sobolevNorm α₁ (shiftedOp v ω φ ε θ (v θ₀)) := sobolevNorm_restrictSub_le α₁ _ _
      _ ≤ (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α₁ (hoppingOp φ) +
            ⨆ n : Fin d → ℤ, (‖v (θ + (dotOmega n ω : ℂ)) - v θ₀‖₊ : ℝ≥0∞) :=
          sobolevNorm_shiftedOp_le α₁ ε θ (v θ₀) hvbdd
      _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal W_norm + ENNReal.ofReal (2 * stripSupNorm R v) := by
          refine add_le_add ?_ (iSup_le fun n ↦ ?_)
          · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hε) hW
          · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
            linarith [norm_le_stripSupNorm hper hcont (hθn_mem n),
              norm_le_stripSupNorm hper hcont hθ₀]
      _ = ENNReal.ofReal (W_norm + 2 * stripSupNorm R v) := by
          rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add hW0 (by positivity)]
  simpa only [add_assoc] using constructive_block_sobolev_bound hX hdisj hα₁ hζp hζ hB_box
    (by positivity) hBX0_nn hL0_nn hKp_nn hLp_nn hinvX hGX0 hTX_norm hK_blk hL_blk hgl hK0 hL0
    hKα hLα hsmall

end ConstructiveBlockInverse

end Papers.arxiv_2408_01913
