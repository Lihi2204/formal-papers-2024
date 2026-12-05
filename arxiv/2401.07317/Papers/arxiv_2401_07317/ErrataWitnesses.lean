module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Papers.arxiv_2401_07317.FormsAndDeterminants
public import Papers.arxiv_2401_07317.IdempotentSpaces
public import Papers.arxiv_2401_07317.TrigAndComplex
public import Papers.arxiv_2401_07317.LimitLines
public import Papers.arxiv_2401_07317.ParallelAndHyperplanes

/-!
# Formalization Notes Counterexamples

Collects machine-checked counterexamples on genuine canonical carriers satisfying the standing and
local hypotheses of `main.tex` (`arXiv:2401.07317v1`) for each
statement discrepancy documented in `README.md#formalization-notes`. The corresponding sharp
repaired theorems are proved under standard Lean axioms in `IdempotentSpaces.lean`,
`TrigAndComplex.lean`, `LimitLines.lean`, and `ParallelAndHyperplanes.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_07317

/-! ### Item 1: Pseudo-sine orientation and `[7, 8]` branch (`lines 1697–1702`, `1743–1745`) -/

/-- At `θ = 15 / 2 ∈ [7, 8]`, `sin_∞(α⁻¹(θ), e₁) = 1 / 2` whereas `sin_∞(e₁, α⁻¹(θ)) = -1 / 2`
and the literal Eq. (1702) formula `paperPsin θ = 8 - θ = 1 / 2` fails the complex polar
decomposition `z = |z|_∞ (pcos θ + i · psin θ)` at `z = 1 - (1 / 2) i` (`lines 1697–1702`,
`1743–1745` of `arXiv:2401.07317`). -/
theorem erratum_1_paperPsin_not_polar :
    let θ₀ : ℝ := 15 / 2
    let z₀ : ℂ := ⟨1, -(1 / 2 : ℝ)⟩
    boxSin (alphaInv θ₀) e1Vec = 1 / 2 ∧
    psin θ₀ = -(1 / 2) ∧
    paperPsin θ₀ = 1 / 2 ∧
    z₀ = (cBoxNorm z₀ : ℂ) * ⟨pcos θ₀, psin θ₀⟩ ∧
    ¬ ∃ θ : ℝ, z₀ = (cBoxNorm z₀ : ℂ) * ⟨pcos θ, paperPsin θ⟩ := by
  intro θ₀ z₀
  have hθ₀_Icc : θ₀ ∈ Icc (7 : ℝ) 8 := ⟨by norm_num [θ₀], by norm_num [θ₀]⟩
  have hθ₀_Ioo : θ₀ ∈ Ioo (7 : ℝ) 8 := ⟨by norm_num [θ₀], by norm_num [θ₀]⟩
  have halpha : alphaInv θ₀ = ![1, -(1 / 2 : ℝ)] := by
    rw [alphaInv_def]; norm_num [θ₀]
  have hsin_swap : boxSin (alphaInv θ₀) e1Vec = 1 / 2 := by
    rw [halpha, boxSin_def, boxDet_fin_two, norm_e1Vec, mul_one]
    have hn : ‖(![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ)‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i
        · simp
        · simp; norm_num
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ) 0
    rw [hn, div_one]; simp [e1Vec_def, boxminus_def]
  have hpsin : psin θ₀ = -(1 / 2) := by
    have h := (psin_branches θ₀ 0).2.2.2.2 hθ₀_Icc; norm_num [θ₀] at h; exact h
  have hpcos : pcos θ₀ = 1 := by
    have h := (pcos_branches θ₀ 0).2.2.2.2 hθ₀_Icc; norm_num [θ₀] at h; exact h
  have hpaper : paperPsin θ₀ = 1 / 2 := by
    have h := (paperPsin_branches θ₀ 0).2.2.2.2 hθ₀_Ioo; norm_num [θ₀] at h; exact h
  have hnorm_z : cBoxNorm z₀ = 1 := by simp [z₀, cBoxNorm_def]; norm_num
  refine ⟨hsin_swap, hpsin, hpaper, ?_, ?_⟩
  · rw [hnorm_z, hpcos, hpsin]; apply Complex.ext <;> simp [z₀]
  · rintro ⟨θ, hz⟩
    rw [hnorm_z] at hz
    have hre : pcos θ = 1 := by
      have h := congrArg Complex.re hz; simp [z₀] at h; linarith
    have him : paperPsin θ = -(1 / 2) := by
      have h := congrArg Complex.im hz; simp [z₀] at h; linarith
    let k : ℤ := ⌊θ / 8⌋
    let φ : ℝ := θ - 8 * (k : ℝ)
    have hθ_eq : θ = φ + 8 * (k : ℝ) := by ring
    have hφ : φ ∈ Ico (0 : ℝ) 8 :=
      ⟨by linarith [Int.floor_le (θ / 8)], by linarith [Int.lt_floor_add_one (θ / 8)]⟩
    rw [hθ_eq, pcos_periodic_int] at hre
    rw [hθ_eq, paperPsin_periodic_int] at him
    have hp := pcos_branches φ 0
    have hps := paperPsin_branches φ 0
    simp only [Int.cast_zero, mul_zero, add_zero] at hp hps
    by_cases h1 : φ ≤ 1
    · have := hps.1 ⟨hφ.1, h1⟩; linarith [hφ.1]
    · by_cases h3 : φ ≤ 3
      · have := hp.2.1 ⟨by linarith, h3⟩; have hφ1 : φ = 1 := by linarith
        have := hps.1 ⟨by linarith, hφ1.le⟩; linarith
      · by_cases h5 : φ ≤ 5
        · have := hp.2.2.1 ⟨by linarith, h5⟩; linarith
        · by_cases h7 : φ ≤ 7
          · have := hp.2.2.2.1 ⟨by linarith, h7⟩; have hφ7 : φ = 7 := by linarith
            have := hps.2.2.2.1 ⟨by linarith, hφ7.le⟩; linarith
          · have := hps.2.2.2.2 ⟨by linarith, hφ.2⟩; linarith [hφ.2]

/-! ### Item 2: Degree-`(2p + 1)` vs degree-`1` homogeneity of `φ_p^♮` (`lines 1720–1721`) -/

/-- At `p = 1`, `ρ = 2`, `z = 1` (`θ = 0`), `φ_1^♮(2 · 1) = 8 ≠ 2 = 2 · φ_1^♮(1)` and
`(φ_1^♮)⁻¹(2 e^{i · 0}) = 2^{1/3} ≠ 2` (`lines 1720–1721` of `arXiv:2401.07317`). -/
theorem erratum_2_phiNatural_not_one_homogeneous :
    phiNatural 1 ((2 : ℝ) * (1 : ℂ)) ≠ (2 : ℝ) * phiNatural 1 (1 : ℂ) ∧
    phiNaturalInv 1 ((2 : ℝ) * Complex.exp ((0 : ℝ) * Complex.I)) ≠
      (2 : ℝ) * ⟨realOddRoot 1 (Real.cos 0), realOddRoot 1 (Real.sin 0)⟩ := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp [phiNatural_def, realOddPow_def] at hre
    norm_num at hre
  · intro h
    have hre := congrArg Complex.re h
    simp only [mul_zero, mul_one, phiNaturalInv_re, Complex.ofReal_re, Real.cos_zero,
      Real.sin_zero, realOddRoot_one, realOddRoot_zero, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    have hp := congrArg (realOddPow 1) hre
    rw [realOddPow_realOddRoot] at hp
    norm_num [realOddPow_def] at hp

/-! ### Item 3: Limit complex inverse requires `⊠` rather than ordinary `·` (`line 1746`) -/

/-- For `z = 1 + i ≠ 0`, `|z|_∞ = 1`, so `z · (|z|_∞⁻² · z̄) = (1 + i)(1 - i) = 2 ≠ 1`, whereas
`z ⊠ (|z|_∞⁻² · z̄) = 1` (`line 1746` of `arXiv:2401.07317`). -/
theorem erratum_3_complex_inv_ordinary_mul_ne_one :
    let z : ℂ := 1 + Complex.I
    z ≠ 0 ∧
    z * (((cBoxNorm z ^ 2)⁻¹ : ℝ) • star z) = (2 : ℂ) ∧
    z * (((cBoxNorm z ^ 2)⁻¹ : ℝ) • star z) ≠ 1 ∧
    cBoxMul z (((cBoxNorm z ^ 2)⁻¹ : ℝ) • star z) = 1 := by
  intro z
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this
  have hnorm : cBoxNorm z = 1 := by simp [z, cBoxNorm_def]
  have hprod : z * (((cBoxNorm z ^ 2)⁻¹ : ℝ) • star z) = (2 : ℂ) := by
    rw [hnorm]; apply Complex.ext
    · simp [z]; norm_num
    · simp [z]
  exact ⟨hz, hprod, by rw [hprod]; norm_num, cBoxMul_inv_cancel hz⟩

/-! ### Item 4: Subspace inclusion of `𝒟^∞(x, y)` requires `x, y ∈ Y` (`line 2258`) -/

/-- For the genuine idempotent symmetric subspace `Y = {z ∈ ℝ² | z₀ = z₁}`, taking `x = (1, 0)` and
`y = (0, 1)` gives `x ≠ y`, yet `x ∈ 𝒟^∞(x, y)` and `x ∉ Y` (`line 2258` of
`arXiv:2401.07317`). -/
theorem erratum_4_subspace_line_requires_endpoints_mem :
    let Y : Set (Fin 2 → ℝ) := {z | z 0 = z 1}
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    IsIdempotentSymmSubspace (K := ℝ) Y ∧ x ≠ y ∧ ¬ limitLine x y ⊆ Y := by
  intro Y x y
  refine ⟨fun u hu v hv t ↦ ?_,
    fun h ↦ by have := congrFun h 0; norm_num [x, y] at this,
    fun hsub ↦ ?_⟩
  · simp only [Y, mem_ofPred_eq] at hu hv ⊢
    simp only [real_pi_sadd, real_pi_ssmul, vecBoxplus_apply, Pi.smul_apply, smul_eq_mul, hu, hv]
  · have hx : x ∈ Y := hsub (left_mem_limitLine x y)
    simp [Y, x] at hx

/-! ### Item 5: 3D `z_δ` example (`lines 1991–2005`) and half-line (`lines 2431–2445`) -/

/-- For `x = (3, -2, 1)` and `y = (1, -1, 1)` (`lines 1991–2005` and `2418–2447`), at `δ = 0` we
have `(0, 0, 1) ∉ 𝒟^∞(x, y)` and `z_0 = 1 x ⊞ 0 x ⊞ (-0) y ⊞ 0 y = x ≠ (0, 0, 1)`, while at
`δ = -1` we have `z_{-1} = 1 x ⊞ (-1) x ⊞ 1 y ⊞ 0 y = y = (1, -1, 1) ≠ (-3, 2, 1)`
(`arXiv:2401.07317v1`). -/
theorem erratum_5_halfLine_3d_zero_not_mem :
    let x : Fin 3 → ℝ := ![3, -2, 1]
    let y : Fin 3 → ℝ := ![1, -1, 1]
    (![3 * (0 : ℝ), -2 * (0 : ℝ), 1] : Fin 3 → ℝ) ∉ limitLine x y ∧
    vecBoxplus4 ((1 : ℝ) • x) ((0 : ℝ) • x) ((-(0 : ℝ)) • y) ((0 : ℝ) • y) = x ∧
    vecBoxplus4 ((1 : ℝ) • x) ((0 : ℝ) • x) ((-(0 : ℝ)) • y) ((0 : ℝ) • y) ≠
      ![3 * (0 : ℝ), -2 * (0 : ℝ), 1] ∧
    vecBoxplus4 ((1 : ℝ) • x) ((-1 : ℝ) • x) ((-(-1 : ℝ)) • y) ((0 : ℝ) • y) = y ∧
    vecBoxplus4 ((1 : ℝ) • x) ((-1 : ℝ) • x) ((-(-1 : ℝ)) • y) ((0 : ℝ) • y) ≠
      ![3 * (-1 : ℝ), -2 * (-1 : ℝ), 1] := by
  intro x y
  have hb4_zero (a : ℝ) : boxplus4 a 0 0 0 = a :=
    tendsto_nhds_unique (tendsto_phiAdd4_boxplus4 a 0 0 0) (by simp)
  have hb4_cancel (a c : ℝ) : boxplus4 a (-a) c 0 = c :=
    tendsto_nhds_unique (tendsto_phiAdd4_boxplus4 a (-a) c 0) (by simp)
  have hz0 : vecBoxplus4 ((1 : ℝ) • x) ((0 : ℝ) • x) ((-(0 : ℝ)) • y) ((0 : ℝ) • y) = x := by
    ext i; rw [vecBoxplus4_apply]
    simp only [Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, neg_zero, hb4_zero]
  have hzm1 : vecBoxplus4 ((1 : ℝ) • x) ((-1 : ℝ) • x) ((-(-1 : ℝ)) • y) ((0 : ℝ) • y) = y := by
    ext i; rw [vecBoxplus4_apply]
    simp only [Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul, neg_neg, zero_mul, hb4_cancel]
  refine ⟨fun hmem ↦ ?_, hz0, fun h ↦ ?_, hzm1, fun h ↦ ?_⟩
  · have h0 : (![3 * (0 : ℝ), -2 * (0 : ℝ), 1] : Fin 3 → ℝ) = ![0, 0, 1] := by
      ext i; fin_cases i <;> norm_num
    rw [h0] at hmem; exact not_zero_point_mem_limitLine_expl hmem
  · rw [hz0] at h; have hc := congrFun h 0; norm_num [x] at hc
  · rw [hzm1] at h; have hc := congrFun h 0; norm_num [y] at hc

/-! ### Item 6: Inverted normal signs in 2D `𝒟^∞(x, y)` inequality (`lines 2657`, `2705–2708`) -/

/-- At `x₁ = (2, 0), y₁ = (0, 1)`, `x₁ ∈ 𝒟^∞(x₁, y₁)` violates the literal Eq. (2657) inequality
`⟨(x₁_1 ⊟ y₁_1, y₁_0 ⊟ x₁_0), z⟩_∞⁻ ≤ |x₁, y₁|_∞ ≤ ⟨(x₁_1 ⊟ y₁_1, y₁_0 ⊟ x₁_0), z⟩_∞⁺`, and at
`x₂ = (3, 1), y₂ = (1, -2)` (`lines 2690–2708`), `x₂ ∈ 𝒟^∞(x₂, y₂)` violates Eq. (2708)'s
`2 z₀ ◡⁻ (-3) z₁ ≤ -6` (`lines 2657`, `2705–2708` of `arXiv:2401.07317`). -/
theorem erratum_6_planar_line_sign_inversion :
    let x₁ : Fin 2 → ℝ := ![2, 0]
    let y₁ : Fin 2 → ℝ := ![0, 1]
    let x₂ : Fin 2 → ℝ := ![3, 1]
    let y₂ : Fin 2 → ℝ := ![1, -2]
    x₁ ≠ y₁ ∧ x₁ ∈ limitLine x₁ y₁ ∧
    ¬ (smileMinus (boxminus (x₁ 1) (y₁ 1) * x₁ 0) (boxminus (y₁ 0) (x₁ 0) * x₁ 1) ≤
        boxDet (Matrix.of ![x₁, y₁]) ∧
      boxDet (Matrix.of ![x₁, y₁]) ≤
        smilePlus (boxminus (x₁ 1) (y₁ 1) * x₁ 0) (boxminus (y₁ 0) (x₁ 0) * x₁ 1)) ∧
    x₂ ∈ limitLine x₂ y₂ ∧
    ¬ (smileMinus (2 * x₂ 0) ((-3) * x₂ 1) ≤ -6 ∧ -6 ≤ smilePlus (2 * x₂ 0) ((-3) * x₂ 1)) := by
  intro x₁ y₁ x₂ y₂
  have hne : x₁ ≠ y₁ := fun h ↦ by have := congrFun h 0; norm_num [x₁, y₁] at this
  refine ⟨hne, left_mem_limitLine x₁ y₁, ?_, left_mem_limitLine x₂ y₂, ?_⟩
  · rintro ⟨_, h2⟩
    rw [boxDet_fin_two, smilePlus_def] at h2
    simp [x₁, y₁, boxminus_def, smileMinus_def] at h2
    norm_num at h2
  · rintro ⟨h1, _⟩
    simp [x₂, smileMinus_def] at h1; norm_num at h1

/-! ### Item 7: Extraneous trailing `≤ c` in parallel 2D lemma (`lines 2662–2665`) -/

/-- For the parallel lines `𝒟^∞((1, 0), (0, 1))` and `ℰ^∞((2, 0), (0, 2))`, no `a ∈ ℝ²` and
`c, d ∈ ℝ` satisfy the literal `lines 2663–2665` formulas carrying the extraneous trailing `≤ c`
(`lines 2662–2665` of `arXiv:2401.07317`). -/
theorem erratum_7_parallel_lemma_trailing_le_c :
    let x : Fin 2 → ℝ := ![1, 0]; let y : Fin 2 → ℝ := ![0, 1]
    let u : Fin 2 → ℝ := ![2, 0]; let v : Fin 2 → ℝ := ![0, 2]
    x ≠ y ∧ u ≠ v ∧ AreFParallel x y u v ∧
    ¬ ∃ (a : Fin 2 → ℝ) (c d : ℝ),
      limitLine x y =
        {z | smileMinusForm a z ≤ c ∧ c ≤ smilePlusForm a z ∧ smilePlusForm a z ≤ c} ∧
      limitLine u v =
        {z | smileMinusForm a z ≤ d ∧ d ≤ smilePlusForm a z ∧ smilePlusForm a z ≤ c} := by
  intro x y u v
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; norm_num [x, y] at this
  have huv : u ≠ v := fun h ↦ by have := congrFun h 0; norm_num [u, v] at this
  have hpar : AreFParallel x y u v := ⟨(1 / 2 : ℝ), by norm_num, by
    ext i; fin_cases i <;> simp [x, y, u, v, vecBoxminus_apply, boxminus_def]⟩
  refine ⟨hxy, huv, hpar, ?_⟩
  rintro ⟨a, c, d, hD, _⟩
  have hpair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  have hplus (z : Fin 2 → ℝ) : smilePlusForm a z = smilePlus (a 0 * z 0) (a 1 * z 1) := by
    rw [smilePlusForm_def, hpair, smilePlusFinset_insert (by decide), smilePlusFinset_singleton]
  have hminus (z : Fin 2 → ℝ) : smileMinusForm a z = smileMinus (a 0 * z 0) (a 1 * z 1) := by
    rw [smileMinusForm_def, hpair, smileMinusFinset_pair (by decide)]
  have hx_mem : x ∈ limitLine x y := left_mem_limitLine x y
  have hy_mem : y ∈ limitLine x y := right_mem_limitLine x y
  have hz1 : (![2, -2] : Fin 2 → ℝ) ∈ limitLine x y := by
    have hmem : (![2, -2] : Fin 2 → ℝ) ∈ upperHalfLine x y := ⟨2, by norm_num, by
      have hag : agreeSupport x y = ∅ := by ext i; fin_cases i <;> simp [x, y]
      rw [hag, projCoords_empty, zero_add]
      ext i; fin_cases i <;> simp [x, y, vecBoxminus_apply, boxminus_def]⟩
    exact upperHalfLine_subset_limitLine x y hmem
  rw [hD] at hx_mem hy_mem hz1
  have hc_x : a 0 = c := by
    have h1 := hx_mem.2.1; have h2 := hx_mem.2.2
    rw [hplus] at h1 h2; simp [x] at h1 h2; linarith
  have hc_y : a 1 = c := by
    have h1 := hy_mem.2.1; have h2 := hy_mem.2.2
    rw [hplus] at h1 h2; simp [y] at h1 h2; linarith
  have hc1 : smilePlus (c * 2) (c * (-2)) = c := by
    have h1 := hz1.2.1; have h2 := hz1.2.2
    rw [hplus] at h1 h2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc_x, hc_y] at h1 h2
    linarith
  have hc0 : c = 0 := by
    rw [smilePlus_def, show -(c * 2) = -(2 * c) by ring, show -(c * -2) = 2 * c by ring,
      smileMinus_of_abs_eq (by rw [abs_neg])] at hc1
    rcases le_total (-(2 * c)) (2 * c) with hle | hle
    · rw [min_eq_left hle] at hc1; linarith
    · rw [min_eq_right hle] at hc1; linarith
  have hzero_in : (0 : Fin 2 → ℝ) ∈ limitLine x y := by
    rw [hD, mem_ofPred_eq, hminus, hplus, hc0]; simp
  rw [limitLine_eq_boxLine2D hxy, mem_boxLine2D_iff] at hzero_in
  have hdet : boxDet (Matrix.of ![x, y]) = 1 := by
    rw [boxDet_fin_two]; simp [x, y, boxminus_def]
  have hsp0 : smilePlusForm ![boxminus (y 1) (x 1), boxminus (x 0) (y 0)] 0 = 0 := by
    rw [smilePlusForm_def, hpair, smilePlusFinset_insert (by decide), smilePlusFinset_singleton]
    simp
  linarith [hzero_in.2]

/-! ### Item 8: Non-strict `L_p(λ)` integral bound (`line 892`) -/

/-- On `I = [0, 2]` at `p = 2 ∈ (1, ∞)`, the nonzero disjoint-support indicators `f = 1_{[0, 1]}`
and `g = 1_{(1, 2]}` in `L_2(λ|_I)` attain equality in `∫_I |f ⊞ g|^p dλ ≤ ∫_I |f|^p dλ +
∫_I |g|^p dλ`, refuting strict `<` in the `line 892` display of `arXiv:2401.07317v1`. -/
theorem erratum_8_lp_integral_not_strict_lt :
    let I : Set ℝ := Icc 0 2
    let p : ℝ≥0∞ := 2
    1 < p ∧ p < ⊤ ∧
    ∃ f g : MeasureTheory.Lp ℝ p (volume.restrict I), f ≠ 0 ∧ g ≠ 0 ∧
      ¬ (∫ x in I, |lpBoxplus f g x| ^ p.toReal <
        (∫ x in I, |f x| ^ p.toReal) + ∫ x in I, |g x| ^ p.toReal) := by
  intro I p
  refine ⟨by norm_num [p], ENNReal.coe_lt_top, ?_⟩
  let μ : Measure ℝ := volume.restrict I
  have hμ1 : μ (Icc 0 1) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)), Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hμ2 : μ (Ioc 1 2) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)),
      Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let f : MeasureTheory.Lp ℝ p μ := indicatorConstLp p measurableSet_Icc hμ1 (1 : ℝ)
  let g : MeasureTheory.Lp ℝ p μ := indicatorConstLp p measurableSet_Ioc hμ2 (1 : ℝ)
  have hp0 : p ≠ 0 := by norm_num [p]
  have hpt : p ≠ ⊤ := ENNReal.coe_ne_top
  have hf_ne : f ≠ 0 := by
    intro h0
    have hn := norm_indicatorConstLp (p := p) (hs := measurableSet_Icc) (hμs := hμ1)
      (c := (1 : ℝ)) hp0 hpt
    change ‖f‖ = _ at hn
    rw [h0, norm_zero, norm_one, one_mul, Measure.real_def,
      Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)), Real.volume_Icc] at hn
    norm_num [p] at hn
  have hg_ne : g ≠ 0 := by
    intro h0
    have hn := norm_indicatorConstLp (p := p) (hs := measurableSet_Ioc) (hμs := hμ2)
      (c := (1 : ℝ)) hp0 hpt
    change ‖g‖ = _ at hn
    rw [h0, norm_zero, norm_one, one_mul, Measure.real_def,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)),
      Real.volume_Ioc] at hn
    norm_num [p] at hn
  have hint (h : MeasureTheory.Lp ℝ p μ) : Integrable (fun x ↦ |h x| ^ p.toReal) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp h).integrable_norm_rpow hp0 hpt
  have hae : (fun x ↦ |lpBoxplus f g x| ^ p.toReal) =ᵐ[μ]
      fun x ↦ |f x| ^ p.toReal + |g x| ^ p.toReal := by
    filter_upwards [lpBoxplus_coeFn f g,
      indicatorConstLp_coeFn (p := p) (hs := measurableSet_Icc) (hμs := hμ1) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := p) (hs := measurableSet_Ioc) (hμs := hμ2) (c := (1 : ℝ)),
      ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with x hfg hf hg hxI
    change f x = _ at hf; change g x = _ at hg
    rw [hfg, hf, hg]
    by_cases hx1 : x ≤ 1
    · have h1 : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hx1⟩
      have h2 : x ∉ Ioc (1 : ℝ) 2 := fun h ↦ h.1.not_ge hx1
      simp [indicator_of_mem h1, indicator_of_notMem h2, p]
    · have h1 : x ∉ Icc (0 : ℝ) 1 := fun h ↦ hx1 h.2
      have h2 : x ∈ Ioc (1 : ℝ) 2 := ⟨lt_of_not_ge hx1, hxI.2⟩
      simp [indicator_of_notMem h1, indicator_of_mem h2, p]
  have heq : ∫ x in I, |lpBoxplus f g x| ^ p.toReal =
      (∫ x in I, |f x| ^ p.toReal) + ∫ x in I, |g x| ^ p.toReal :=
    (integral_congr_ae hae).trans (integral_add (hint f) (hint g))
  exact ⟨f, g, hf_ne, hg_ne, by rw [heq]; exact lt_irrefl _⟩

/-! ### Item 9: Parallel half-lines require matching `agreeSupport` offsets (`line 2454`) -/

/-- For the distinct horizontal `ϝ`-parallel lines `𝒟^∞((2, 0), (0, 0))` and `ℰ^∞((2, 1), (0, 1))`
in `ℝ²`, `x ⊟ y = (2, 0) = u ⊟ v`, yet `𝒟_+(x, y)` and `ℰ_+(u', v')` have second coordinates `0`
and `1` respectively and are non-empty and disjoint (`line 2454` of `arXiv:2401.07317v1`). -/
theorem erratum_9_parallel_halfLine_requires_agreeSupport_eq :
    let x : Fin 2 → ℝ := ![2, 0]; let y : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 1]; let v : Fin 2 → ℝ := ![0, 1]
    x ≠ y ∧ u ≠ v ∧ AreFParallel x y u v ∧
    ¬ ∃ u' v' : Fin 2 → ℝ, ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
      ((upperHalfLine x y ⊆ upperHalfLine u' v' ∧ lowerHalfLine x y ⊆ lowerHalfLine u' v') ∨
        (upperHalfLine u' v' ⊆ upperHalfLine x y ∧ lowerHalfLine u' v' ⊆ lowerHalfLine x y)) := by
  intro x y u v
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; norm_num [x, y] at this
  have huv : u ≠ v := fun h ↦ by have := congrFun h 0; norm_num [u, v] at this
  have hpar : AreFParallel x y u v := ⟨1, one_ne_zero, by
    ext i; fin_cases i <;> simp [x, y, u, v, vecBoxminus_apply, boxminus_def]⟩
  refine ⟨hxy, huv, hpar, ?_⟩
  have hmem_xy : projCoords (agreeSupport x y) x + (1 : ℝ) • vecBoxminus x y ∈
      upperHalfLine x y := ⟨1, le_rfl, rfl⟩
  have hcoord0 {z : Fin 2 → ℝ} (hz : z ∈ upperHalfLine x y) : z 1 = 0 := by
    rcases hz with ⟨t, _, rfl⟩
    simp [x, y, projCoords_apply, vecBoxminus_apply]
  have hcoord1 {u' v' z : Fin 2 → ℝ}
      (hor : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) (hz : z ∈ upperHalfLine u' v') : z 1 = 1 := by
    rcases hz with ⟨t, _, rfl⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [u, v, projCoords_apply, vecBoxminus_apply]
  rintro ⟨u', v', hor, ⟨hsub, _⟩ | ⟨hsub, _⟩⟩
  · have h0 := hcoord0 hmem_xy
    have h1 := hcoord1 hor (hsub hmem_xy)
    linarith
  · have hmem_uv : projCoords (agreeSupport u' v') u' + (1 : ℝ) • vecBoxminus u' v' ∈
        upperHalfLine u' v' := ⟨1, le_rfl, rfl⟩
    have h1 := hcoord1 hor hmem_uv
    have h0 := hcoord0 (hsub hmem_uv)
    linarith

/-! ### Item 10: Endpoint conflict at `a` and `[0, 8)` codomain of `α` (`lines 1626–1634`) -/

/-- At `sqPtA = (1, 0) ∈ [a, b] ∩ [h, a]`, the `[a, b]` and `[h, a]` branches of Eq. (1629–1630)
give `0` and `8` (`0 ≠ 8`), resolving `α(a) = 0` (`line 1632`) makes `8 ∉ α(C_∞(0, 1])` (while
`α⁻¹(0) = α⁻¹(8) = a`), and every single-valued `f` agreeing with the five segment formulas with
`f a = 0` maps `C_∞(0, 1]` onto `[0, 8)` rather than `[0, 8]` (`lines 1626–1634` of
`arXiv:2401.07317v1`). -/
theorem erratum_10_alphaMap_codomain_Ico :
    sqPtA ∈ segment ℝ sqPtA sqPtB ∩ segment ℝ sqPtH sqPtA ∧
    sqPtA 1 = 0 ∧ 8 + sqPtA 1 = 8 ∧ sqPtA 1 ≠ 8 + sqPtA 1 ∧
    ¬ (∃ f : (Fin 2 → ℝ) → ℝ,
      (∀ x ∈ segment ℝ sqPtA sqPtB, f x = x 1) ∧
      (∀ x ∈ segment ℝ sqPtH sqPtA, f x = 8 + x 1)) ∧
    (8 : ℝ) ∉ alphaMap '' unitSquare ∧
    ¬ Set.BijOn alphaMap unitSquare (Icc (0 : ℝ) 8) ∧
    alphaInv 0 = sqPtA ∧ alphaInv 8 = sqPtA ∧
    (∀ f : (Fin 2 → ℝ) → ℝ,
      (∀ x ∈ segment ℝ sqPtA sqPtB, f x = x 1) →
      (∀ x ∈ segment ℝ sqPtB sqPtD, f x = 2 - x 0) →
      (∀ x ∈ segment ℝ sqPtD sqPtF, f x = 4 - x 1) →
      (∀ x ∈ segment ℝ sqPtF sqPtH, f x = 6 + x 0) →
      (∀ x ∈ segment ℝ sqPtH sqPtA \ {sqPtA}, f x = 8 + x 1) →
      f '' unitSquare = Ico (0 : ℝ) 8 ∧ (8 : ℝ) ∉ f '' unitSquare) := by
  have ha_ab : sqPtA ∈ segment ℝ sqPtA sqPtB := left_mem_segment ℝ sqPtA sqPtB
  have ha_ha : sqPtA ∈ segment ℝ sqPtH sqPtA := right_mem_segment ℝ sqPtH sqPtA
  have ha1 : sqPtA 1 = 0 := rfl
  have h8_not : (8 : ℝ) ∉ alphaMap '' unitSquare := by
    rintro ⟨x, hx, hx8⟩; exact (alphaMap_mem_Ico hx).2.ne hx8
  have hnot_bij : ¬ Set.BijOn alphaMap unitSquare (Icc (0 : ℝ) 8) := fun hb ↦
    h8_not (hb.image_eq ▸ ⟨by norm_num, le_rfl⟩)
  have hinv0 : alphaInv 0 = sqPtA := by
    rw [alphaInv_def, ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h]; rfl
  have hinv8 : alphaInv 8 = sqPtA := by rw [alphaInv_def]; norm_num; rfl
  refine ⟨⟨ha_ab, ha_ha⟩, ha1, by rw [ha1, add_zero], by rw [ha1]; norm_num, ?_,
    h8_not, hnot_bij, hinv0, hinv8, fun f h1 h2 h3 h4 h5 ↦ ?_⟩
  · rintro ⟨f, h1, h2⟩
    have e1 := h1 sqPtA ha_ab; have e2 := h2 sqPtA ha_ha; linarith
  · have hseg := alphaMap_on_segments
    have heq : Set.EqOn f alphaMap unitSquare := by
      intro x hx; rw [unitSquare_eq_union_segments] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact (h1 x hx).trans (hseg.1 x hx).symm
      · exact (h2 x hx).trans (hseg.2.1 x hx).symm
      · exact (h3 x hx).trans (hseg.2.2.1 x hx).symm
      · exact (h4 x hx).trans (hseg.2.2.2.1 x hx).symm
      · by_cases hxa : x = sqPtA
        · subst hxa; exact (h1 sqPtA ha_ab).trans (hseg.1 sqPtA ha_ab).symm
        · exact (h5 x ⟨hx, hxa⟩).trans (hseg.2.2.2.2 x ⟨hx, hxa⟩).symm
    have himg : f '' unitSquare = Ico (0 : ℝ) 8 := heq.image_eq.trans bijOn_alphaMap.image_eq
    exact ⟨himg, himg ▸ fun h ↦ lt_irrefl (8 : ℝ) h.2⟩

/-! ### Item 11: Real/imaginary indices in `z ·_p w` and `z ⊠ w` (`lines 1727–1732`) -/

/-- At `z = 1` and `w = 1` (`a = 1, b = 0, c = 1, d = 0`) and `p = 1`, `z ·_1 w = 1` and
`z ⊠ w = 1`, whereas literal Eq. (1727) evaluates to `i ≠ 1`, literal Eq. (1729) evaluates to
`0 ≠ 1`, and literal Eq. (1731–1732) evaluates to `0 ≠ 1` and is not the `p → ∞` limit of
`z ·_p w` (`lines 1727–1732` of `arXiv:2401.07317v1`). -/
theorem erratum_11_cPhiMul_cBoxMul_real_part :
    let z : ℂ := 1
    let w : ℂ := 1
    cPhiMul 1 z w = 1 ∧ cBoxMul z w = 1 ∧
    Tendsto (fun p ↦ cPhiMul p z w) atTop (𝓝 (1 : ℂ)) ∧
    (⟨realOddRoot 1 (realOddPow 1 z.re * realOddPow 1 z.im -
        realOddPow 1 z.im * realOddPow 1 w.im),
      realOddRoot 1 (realOddPow 1 z.re * realOddPow 1 w.re +
        realOddPow 1 z.im * realOddPow 1 w.re)⟩ : ℂ) = Complex.I ∧
    (⟨realOddRoot 1 (realOddPow 1 z.re * realOddPow 1 z.im -
        realOddPow 1 z.im * realOddPow 1 w.im),
      realOddRoot 1 (realOddPow 1 z.re * realOddPow 1 w.re +
        realOddPow 1 z.im * realOddPow 1 w.re)⟩ : ℂ) ≠ cPhiMul 1 z w ∧
    (⟨phiSub 1 (z.re * z.im) (z.im * w.im),
      phiAdd 1 (z.re * w.im) (z.im * w.re)⟩ : ℂ) = 0 ∧
    (⟨phiSub 1 (z.re * z.im) (z.im * w.im),
      phiAdd 1 (z.re * w.im) (z.im * w.re)⟩ : ℂ) ≠ cPhiMul 1 z w ∧
    (⟨boxminus (z.re * z.im) (z.im * w.im),
      boxplus (z.re * w.im) (z.im * w.re)⟩ : ℂ) = 0 ∧
    (⟨boxminus (z.re * z.im) (z.im * w.im),
      boxplus (z.re * w.im) (z.im * w.re)⟩ : ℂ) ≠ cBoxMul z w ∧
    ¬ Tendsto (fun p ↦ cPhiMul p z w) atTop
      (𝓝 (⟨boxminus (z.re * z.im) (z.im * w.im),
        boxplus (z.re * w.im) (z.im * w.re)⟩ : ℂ)) := by
  intro z w
  have hphi1 : ∀ p, cPhiMul p z w = 1 := fun p ↦ by
    rw [cPhiMul_eq]; apply Complex.ext <;> simp [z, w]
  have hbox1 : cBoxMul z w = 1 := one_cBoxMul 1
  have htend1 : Tendsto (fun p ↦ cPhiMul p z w) atTop (𝓝 (1 : ℂ)) :=
    hbox1 ▸ tendsto_cPhiMul_cBoxMul z w
  have heq1727 :
      (⟨realOddRoot 1 (realOddPow 1 z.re * realOddPow 1 z.im -
          realOddPow 1 z.im * realOddPow 1 w.im),
        realOddRoot 1 (realOddPow 1 z.re * realOddPow 1 w.re +
          realOddPow 1 z.im * realOddPow 1 w.re)⟩ : ℂ) = Complex.I := by
    apply Complex.ext <;> simp [z, w]
  have heq1729 :
      (⟨phiSub 1 (z.re * z.im) (z.im * w.im),
        phiAdd 1 (z.re * w.im) (z.im * w.re)⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp [z, w]
  have heq1732 :
      (⟨boxminus (z.re * z.im) (z.im * w.im),
        boxplus (z.re * w.im) (z.im * w.re)⟩ : ℂ) = 0 := by
    apply Complex.ext <;> simp [z, w]
  have hI_ne_one : (Complex.I : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  refine ⟨hphi1 1, hbox1, htend1, heq1727, by rw [heq1727, hphi1 1]; exact hI_ne_one,
    heq1729, by rw [heq1729, hphi1 1]; exact zero_ne_one,
    heq1732, by rw [heq1732, hbox1]; exact zero_ne_one, fun ht0 ↦ ?_⟩
  rw [heq1732] at ht0
  exact one_ne_zero (tendsto_nhds_unique htend1 ht0)

end Papers.arxiv_2401_07317
