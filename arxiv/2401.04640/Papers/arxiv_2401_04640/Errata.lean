module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import Papers.arxiv_2401_04640.Prob
public import Papers.arxiv_2401_04640.SmoothingExamples
public import Papers.arxiv_2401_04640.NesterovSmoothing
public import Papers.arxiv_2401_04640.CoordDescent
public import Papers.arxiv_2401_04640.AccelCoordDescent
public import Papers.arxiv_2401_04640.RelativeSmooth
public import Papers.arxiv_2401_04640.RelativeSmoothExamples
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Formalization Notes Counterexamples

Compiling counterexamples on genuine Euclidean carriers `Euc n` for the six compiled-source
errata in Chorobura and Necoara (`arXiv:2401.04640`, `Revision1-COAP.tex`):

- `erratum1_lemma1_counterexample`: Lemma 1 (`lem:1`, lines 288–307).
- `erratum2_alg2_sampling_counterexample`: Algorithm 2 Step 1 (line 1077) & Theorems 5–6
  (`theo:3`, `theo:4`, lines 1091–1118).
- `erratum3a_eucl_proj_counterexample`: Theorems 7–8 (`theo:qdif2`, `theo:qdif2F`, lines 1153–1309)
  with Euclidean projection onto a non-singleton `X^*` and unequal `L_i`.
- `erratum3b_missing_half_counterexample`: Theorem 8 (`theo:qdif2F`, `eq:36`, line 1304) with
  singleton `X^* = {0}` and equal `L_i` (omitted `1/2` factor).
- `erratum4_restart_index_counterexample`: Theorem 9 (`theo:rest`, `eq:28`, lines 1483–1497) at
  the stated iterate `x̃_{2^J - 1}` versus the repaired iterate `x̃_{2^J}`.
- `erratum5_nesterov_lip_counterexample`: Nesterov smoothing Lipschitz constant (`eq:49`,
  Section 2.4 A.3, lines 515 and 534–540), missing `σ` in the denominator and using `A e_i`
  rather than the block submatrix `A U_i`.
- `erratum6_quartic_composite_const_counterexample`: Subsection 5.3 quartic composite relative
  smoothness constants (lines 1820, 1824, and 1840–1841), factor `3` vs `6` and `‖E‖` vs `‖E‖^2`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace BigOperators

/-! ### Private Euclidean calculus and block-partition helpers -/

private lemma hasGradientAt_half_inner_sq {n : ℕ} (v x : Euc n) :
    HasGradientAt (fun z : Euc n ↦ (1 / 2 : ℝ) * ⟪v, z⟫ ^ 2) (⟪v, x⟫ • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z : Euc n ↦ ⟪v, z⟫) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
  convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  ring

private lemma hasGradientAt_half_norm_sq {n : ℕ} (x : Euc n) :
    HasGradientAt (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h : (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      quadFun (ContinuousLinearMap.id ℝ (Euc n)) 0 := by
    ext z
    change (1 / 2 : ℝ) * ‖z‖ ^ 2 = (1 / 2 : ℝ) * ⟪z, z⟫ + ⟪(0 : Euc n), z⟫
    rw [real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
  rw [h]
  simpa using hasGradientAt_quadFun (A := ContinuousLinearMap.id ℝ (Euc n))
    (fun _ _ ↦ rfl) (0 : Euc n) x

private lemma hasGradientAt_const_mul_euc {n : ℕ} {f : Euc n → ℝ} {g x : Euc n} (c : ℝ)
    (hf : HasGradientAt f g x) : HasGradientAt (fun z ↦ c * f z) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert hf.const_mul c using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

private lemma hasGradientAt_add_euc {n : ℕ} {f₁ f₂ : Euc n → ℝ} {g₁ g₂ x : Euc n}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun z ↦ f₁ z + f₂ z) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h₁ h₂ ⊢
  convert h₁.add h₂ using 1; rw [map_add]

private lemma convexOn_half_inner_sq {n : ℕ} (v : Euc n) :
    ConvexOn ℝ Set.univ (fun z : Euc n ↦ (1 / 2 : ℝ) * ⟪v, z⟫ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  have ha' : a = 1 - b := by linarith
  subst ha'; nlinarith [mul_nonneg ha hb, sq_nonneg (⟪v, x⟫ - ⟪v, y⟫)]

private lemma convexOn_half_norm_sq {n : ℕ} :
    ConvexOn ℝ Set.univ (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri := (norm_add_le (a • x) (b • y)).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have ha' : a = 1 - b := by linarith
  subst ha'; nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, mul_nonneg ha hb,
    sq_nonneg (‖x‖ - ‖y‖)]

private lemma isSmoothApprox_of_nonneg_convex {n N : ℕ} {P : BlockPartition n N}
    {Fγ : Euc n → ℝ} {L : Fin N → ℝ} (hnn : ∀ x, 0 ≤ Fγ x)
    (hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L) (hconv : ConvexOn ℝ Set.univ Fγ) :
    IsSmoothApprox P (fun x ↦ (Fγ x : EReal)) 0 Fγ 0 1 id id 0 L :=
  ⟨zero_lt_one, fun _ ↦ EReal.coe_ne_bot _, fun x ↦ EReal.coe_le_coe_iff.mpr (hnn x), hnn, le_rfl,
    le_rfl, fun _ ↦ by simp, fun _ ↦ by simp, hLip, hconv⟩

private lemma erealMinimizers_eq_singleton_zero {n : ℕ} {f : Euc n → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x, f x ≤ 0 → x = 0) :
    erealMinimizers (fun x ↦ (f x : EReal)) = {0} := by
  ext y; refine ⟨fun hy ↦ ?_, fun hy z ↦ ?_⟩
  · have h0 := hy 0; dsimp only at h0; rw [hf0] at h0
    exact Set.mem_singleton_iff.mpr (hf_zero y (EReal.coe_le_coe_iff.mp h0))
  · rw [Set.mem_singleton_iff.mp hy]; dsimp only; rw [hf0]; exact EReal.coe_le_coe_iff.mpr (hf_nn z)

private lemma isProj_singleton_zero {n N : ℕ} (P : BlockPartition n N) (L : Fin N → ℝ)
    {F : Euc n → EReal} (hmin : erealMinimizers F = {0}) (z : Euc n) :
    IsEuclProj (erealMinimizers F) z 0 ∧ IsWeightedProj P L (erealMinimizers F) z 0 := by
  rw [hmin]
  exact ⟨⟨rfl, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩,
    ⟨rfl, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩⟩

private lemma qgrowthRate_two_le_one {N : ℕ} (hN : 0 < N) {κBar : ℝ} (hκ : 0 < κBar) (Δ₀ : ℝ) :
    qgrowthRate N κBar 2 Δ₀ ≤ 1 := by
  rw [qgrowthRate_two]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith [div_pos hκ (mul_pos hNpos (by linarith : (0 : ℝ) < 1 + κBar))]

private def singleToEuc {n : ℕ} (d : Euc ((BlockPartition.single n).blockDim 0)) : Euc n := d

private lemma single_embed_eq {n : ℕ} (d : Euc ((BlockPartition.single n).blockDim 0)) :
    (BlockPartition.single n).embed 0 d = singleToEuc d := by
  ext k; exact (BlockPartition.single n).embed_apply_equiv 0 d k

private lemma single_proj_inner {n : ℕ} (g : Euc n)
    (d : Euc ((BlockPartition.single n).blockDim 0)) :
    ⟪(BlockPartition.single n).proj 0 g, d⟫ = ⟪g, singleToEuc d⟫ := rfl

private lemma single_proj_norm {n : ℕ} (g : Euc n) :
    ‖(BlockPartition.single n).proj 0 g‖ = ‖g‖ := rfl

private lemma singleToEuc_norm {n : ℕ} (d : Euc ((BlockPartition.single n).blockDim 0)) :
    ‖singleToEuc d‖ = ‖d‖ := rfl

private def scalarCoord {n : ℕ} {i : Fin n}
    (d : Euc ((BlockPartition.scalar n).blockDim i)) : ℝ := d ⟨0, Nat.zero_lt_one⟩

private lemma scalar_embed_apply {n : ℕ} (i : Fin n)
    (d : Euc ((BlockPartition.scalar n).blockDim i)) (k : Fin n) :
    (BlockPartition.scalar n).embed i d k = if k = i then scalarCoord d else 0 := by
  by_cases h : k = i
  · subst h; simp only [↓reduceIte]
    exact (BlockPartition.scalar n).embed_apply_equiv k d ⟨0, Nat.zero_lt_one⟩
  · simp only [h, ↓reduceIte]
    exact (BlockPartition.scalar n).embed_apply_equiv_ne (i := i) (i' := k) h d ⟨0, Nat.zero_lt_one⟩

private lemma scalar_proj_apply {n : ℕ} (i : Fin n) (x : Euc n) :
    (BlockPartition.scalar n).proj i x ⟨0, Nat.zero_lt_one⟩ = x i := rfl

private lemma scalar_proj_eq_zero {n : ℕ} {i : Fin n} {x : Euc n} (h : x i = 0) :
    (BlockPartition.scalar n).proj i x = 0 := by
  ext j
  have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
  rw [hj, scalar_proj_apply, h]; rfl

private lemma scalar_proj_norm_sq {n : ℕ} (i : Fin n) (x : Euc n) :
    ‖(BlockPartition.scalar n).proj i x‖ ^ 2 = (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  change ∑ j : Fin 1, ⟪(BlockPartition.scalar n).proj i x j,
    (BlockPartition.scalar n).proj i x j⟫ = (x i) ^ 2
  rw [Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial, sq]; rfl

private lemma scalar_proj_norm {n : ℕ} (i : Fin n) (x : Euc n) :
    ‖(BlockPartition.scalar n).proj i x‖ = |x i| := by
  have hsq : ‖(BlockPartition.scalar n).proj i x‖ ^ 2 = |x i| ^ 2 := by
    rw [scalar_proj_norm_sq, sq_abs]
  nlinarith [norm_nonneg ((BlockPartition.scalar n).proj i x), abs_nonneg (x i)]

private lemma scalar_block_norm {n : ℕ} {i : Fin n}
    (h : Euc ((BlockPartition.scalar n).blockDim i)) : ‖h‖ = |scalarCoord h| := by
  have hsq : ‖h‖ ^ 2 = |scalarCoord h| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sq_abs]
    change ∑ j : Fin 1, ⟪h j, h j⟫ = (scalarCoord h) ^ 2
    rw [Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
  nlinarith [norm_nonneg h, abs_nonneg (scalarCoord h)]

private lemma scalar_weightedNormSq {n : ℕ} (L : Fin n → ℝ) (α : ℝ) (x : Euc n) :
    (BlockPartition.scalar n).weightedNormSq L α x = ∑ i : Fin n, (L i) ^ α * (x i) ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [scalar_proj_norm_sq]

private lemma scalar_alg1Step_apply {n : ℕ} (Fγ : Euc n → ℝ) (L : Fin n → ℝ)
    (x : Euc n) (i k : Fin n) :
    alg1Step (BlockPartition.scalar n) Fγ L x i k =
      if k = i then x i - (L i)⁻¹ * gradient Fγ x i else x k := by
  change (x - (L i)⁻¹ • (BlockPartition.scalar n).embed i
    ((BlockPartition.scalar n).proj i (gradient Fγ x))) k = _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [scalar_embed_apply]
  split_ifs with h
  · subst h; exact congrArg (fun t ↦ x k - (L k)⁻¹ * t) (scalar_proj_apply k (gradient Fγ x))
  · simp

private lemma norm_sq_euc1 (x : Euc 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]

private lemma norm_sq_euc2 (x : Euc 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma norm_sq_euc3 (x : Euc 3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; simp [sq]

private lemma norm_euc2_e0 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by rw [norm_sq_euc2]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]

private lemma inner_euc2 (x y : Euc 2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma inner_euc3 (x y : Euc 3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-! ### Part A: Counterexamples for the Four Compiled-Source Discrepancies -/

/-- Counterexample to Lemma 1 (`lem:1`, `Revision1-COAP.tex` L288–307): on the closed convex
segment `X = [0, 1] × {0} ⊆ ℝ^2` with `N = 1` (`BlockPartition.single 2`, block dimension `2`),
the convex quadratic `f(u, v) = (1/2)(u + 10 v)^2` satisfies the block quadratic upper bound
(`lip:3`) on `X` with `L_0 = 1`, yet both conclusions of Lemma 1 (block cocoercivity and block
Lipschitz gradient on `X`) fail at `x = (0, 0)` and `h = (1, 0)`. -/
theorem erratum1_lemma1_counterexample :
    ∃ (X : Set (Euc 2)) (f : Euc 2 → ℝ) (L : Fin 1 → ℝ),
      IsClosed X ∧ Convex ℝ X ∧
      (BlockPartition.single 2).IsConvexAlongCoord f ∧
      (BlockPartition.single 2).HasBlockQuadUpperOn X f L ∧
      (¬ ∀ (i : Fin 1) (x : Euc 2) (h : Euc ((BlockPartition.single 2).blockDim i)),
          x ∈ X → x + (BlockPartition.single 2).embed i h ∈ X →
            f (x + (BlockPartition.single 2).embed i h) -
              ⟪(BlockPartition.single 2).proj i
                (gradient f (x + (BlockPartition.single 2).embed i h)), h⟫ +
              (1 / (2 * L i)) *
                ‖(BlockPartition.single 2).proj i
                  (gradient f (x + (BlockPartition.single 2).embed i h) - gradient f x)‖ ^ 2 ≤
              f x) ∧
      ¬ (BlockPartition.single 2).HasBlockLipschitzGradOn X f L := by
  let X : Set (Euc 2) := {x : Euc 2 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0}
  let v : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 10]
  let f : Euc 2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪v, x⟫ ^ 2
  let L : Fin 1 → ℝ := fun _ ↦ 1
  have hX_closed : IsClosed X := by
    rw [show X = ((fun x : Euc 2 ↦ x 0) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
        ((fun x : Euc 2 ↦ x 1) ⁻¹' {(0 : ℝ)}) by ext x; simp [X]]
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hX_conv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦
    ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab, by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero]⟩
  have hf_grad : ∀ x : Euc 2, HasGradientAt f (⟪v, x⟫ • v) x := hasGradientAt_half_inner_sq v
  have hgrad_eq : ∀ x : Euc 2, gradient f x = ⟪v, x⟫ • v := fun x ↦ (hf_grad x).gradient
  have hquad : (BlockPartition.single 2).HasBlockQuadUpperOn X f L := by
    refine ⟨fun _ ↦ zero_lt_one, fun x ↦ (hf_grad x).differentiableAt, fun i x h hx hxh ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [single_embed_eq] at hxh ⊢
    rw [single_proj_inner, ← singleToEuc_norm, hgrad_eq x]
    have hh1 : singleToEuc h 1 = 0 := by
      have h1 : (x + singleToEuc h) 1 = 0 := hxh.2
      simp only [PiLp.add_apply, hx.2, zero_add] at h1; exact h1
    have hvh : ⟪v, singleToEuc h⟫ = singleToEuc h 0 := by rw [inner_euc2]; simp [v, hh1]
    have hnorm : ‖singleToEuc h‖ ^ 2 = (singleToEuc h 0) ^ 2 := by rw [norm_sq_euc2, hh1]; ring
    simp only [f, L, inner_add_right, inner_smul_left, RCLike.conj_to_real, hvh, hnorm]
    ring_nf; exact le_rfl
  let x₀ : Euc 2 := 0
  let h₀ : Euc ((BlockPartition.single 2).blockDim 0) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hx₀ : x₀ ∈ X := by simp [X, x₀]
  have hxh₀ : x₀ + (BlockPartition.single 2).embed 0 h₀ ∈ X := by
    rw [single_embed_eq, zero_add]; exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
  have hvh₀ : ⟪v, singleToEuc h₀⟫ = 1 := by rw [inner_euc2]; simp [v, singleToEuc, h₀]
  have hv_sq : ‖v‖ ^ 2 = 101 := by rw [norm_sq_euc2]; simp [v]; norm_num
  have hh₀_sq : ‖singleToEuc h₀‖ ^ 2 = 1 := by rw [norm_sq_euc2]; simp [singleToEuc, h₀]
  refine ⟨X, f, L, hX_closed, hX_conv,
    (BlockPartition.single 2).isConvexAlongCoord_of_convexOn (convexOn_half_inner_sq v),
    hquad, fun hclaim ↦ ?_, fun hlip ↦ ?_⟩
  · have hbad := hclaim 0 x₀ h₀ hx₀ hxh₀
    rw [single_embed_eq, single_proj_inner, single_proj_norm, zero_add, hgrad_eq, hgrad_eq] at hbad
    simp only [f, L, x₀, inner_zero_right, zero_smul, sub_zero, hvh₀, one_smul, hv_sq] at hbad
    norm_num at hbad
  · have hbad := hlip.2.2 0 x₀ h₀ hx₀ hxh₀
    rw [single_embed_eq, single_proj_norm, ← singleToEuc_norm, zero_add, hgrad_eq, hgrad_eq] at hbad
    simp only [L, x₀, inner_zero_right, zero_smul, sub_zero, hvh₀, one_smul, one_mul] at hbad
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbad 2
    rw [hv_sq, hh₀_sq] at hsq; norm_num at hsq

/-- Counterexample to Algorithm 2 Step 1 (L1077) and Theorems 5–6 (`theo:3`, `theo:4`,
`Revision1-COAP.tex` L1091–1118): on `Euc 2` with `BlockPartition.scalar 2`,
`F(x) = F_γ(x) = (1/2) x_0^2 + 5 x_1^2` (`L = (1, 10)`), `α = 2` (`β = 1`), `σ = 0`,
`x_0 = (1, 0)`, `x_* = (0, 0)`, and `k = 30`, sampling `i_k ~ R_α` (`coordProb L 2`) while
Step 5 divides by `π_β[i_k]` (`coordProb L 1`) violates both Theorem 5 and Theorem 6. -/
theorem erratum2_alg2_sampling_counterexample :
    ∃ (F : Euc 2 → EReal) (Fγ : Euc 2 → ℝ) (L : Fin 2 → ℝ) (x₀ xStar : Euc 2)
      (μ : Measure (ℕ → Fin 2)),
      IsSmoothApprox (BlockPartition.scalar 2) F 0 Fγ 0 1 id id 0 L ∧
      IsWeightedStrongConvex (BlockPartition.scalar 2) L 2 0 Fγ ∧
      xStar ∈ minimizers Fγ ∧ Fγ xStar = 0 ∧
      IsCoordSampler μ (fun k ω ↦ ω k) (coordProb L 2) ∧
      (2 * (weightSum L (2 / 2 : ℝ)) ^ 2 *
          (BlockPartition.scalar 2).weightedNormSq L (1 - 2) (x₀ - xStar) / (30 : ℝ) ^ 2 <
        ∫ ω, Fγ (alg2Iter (BlockPartition.scalar 2) Fγ L 2 0 x₀ (fun k ω ↦ ω k) 30 ω).x ∂μ - 0) ∧
      (2 * (weightSum L (2 / 2 : ℝ)) ^ 2 *
          (BlockPartition.scalar 2).weightedNormSq L (1 - 2) (x₀ - xStar) / (30 : ℝ) ^ 2 +
          (1 : ℝ) * 0 <
        ∫ ω, (F (id (alg2Iter (BlockPartition.scalar 2) Fγ L 2 0 x₀
          (fun k ω ↦ ω k) 30 ω).x)).toReal ∂μ - 0) := by
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let Fγ : Euc 2 → ℝ := fun x ↦
    (1 / 2 : ℝ) * ⟪e₀, x⟫ ^ 2 + 10 * ((1 / 2 : ℝ) * ⟪e₁, x⟫ ^ 2)
  let L : Fin 2 → ℝ := ![1, 10]
  have hL_pos : ∀ i : Fin 2, 0 < L i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hFγ_nn : ∀ x : Euc 2, 0 ≤ Fγ x := fun x ↦ by dsimp only [Fγ]; positivity
  have hFγ_zero : Fγ 0 = 0 := by simp [Fγ]
  have hgrad : ∀ x : Euc 2, HasGradientAt Fγ (⟪e₀, x⟫ • e₀ + (10 : ℝ) • (⟪e₁, x⟫ • e₁)) x :=
    fun x ↦ hasGradientAt_add_euc (hasGradientAt_half_inner_sq e₀ x)
      (hasGradientAt_const_mul_euc 10 (hasGradientAt_half_inner_sq e₁ x))
  have hgrad_apply : ∀ x : Euc 2, gradient Fγ x 0 = x 0 ∧ gradient Fγ x 1 = 10 * x 1 := by
    intro x; rw [(hgrad x).gradient]
    rw [show ⟪e₀, x⟫ = x 0 by rw [inner_euc2]; simp [e₀],
      show ⟪e₁, x⟫ = x 1 by rw [inner_euc2]; simp [e₁]]
    constructor <;> simp [e₀, e₁]
  have hLip : (BlockPartition.scalar 2).HasBlockLipschitzGradOn Set.univ Fγ L := by
    refine ⟨hL_pos, fun x ↦ (hgrad x).differentiableAt, fun i x h _ _ ↦ ?_⟩
    rw [scalar_proj_norm, PiLp.sub_apply, scalar_block_norm]
    fin_cases i
    · change |gradient Fγ (x + (BlockPartition.scalar 2).embed 0 h) 0 - gradient Fγ x 0| ≤
        L 0 * |scalarCoord h|
      rw [(hgrad_apply _).1, (hgrad_apply x).1]; simp [L, scalar_embed_apply]
    · change |gradient Fγ (x + (BlockPartition.scalar 2).embed 1 h) 1 - gradient Fγ x 1| ≤
        L 1 * |scalarCoord h|
      rw [(hgrad_apply _).2, (hgrad_apply x).2]
      simp only [L, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
        scalar_embed_apply, ↓reduceIte]
      rw [show 10 * (x 1 + scalarCoord h) - 10 * x 1 = 10 * scalarCoord h by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hconv : ConvexOn ℝ Set.univ Fγ :=
    (convexOn_half_inner_sq e₀).add ((convexOn_half_inner_sq e₁).smul (by norm_num : (0 : ℝ) ≤ 10))
  have happrox := isSmoothApprox_of_nonneg_convex hFγ_nn hLip hconv
  have hsc := isWeightedStrongConvex_zero_of_convexOn (BlockPartition.scalar 2) L 2 hconv hLip.2.1
  have hxStar_min : (0 : Euc 2) ∈ minimizers Fγ := fun z _ ↦ by rw [hFγ_zero]; exact hFγ_nn z
  obtain ⟨μ, hs⟩ := exists_coordSampler (coordProb_nonneg hL_pos 2) (sum_coordProb hL_pos 2)
  have hS1 : weightSum L (2 / 2 : ℝ) = 11 := by
    change ∑ i : Fin 2, (L i) ^ (2 / 2 : ℝ) = 11
    rw [show (2 / 2 : ℝ) = 1 by norm_num, Fin.sum_univ_two]; simp [L]; norm_num
  have hS2 : weightSum L 2 = 101 := by
    change ∑ i : Fin 2, (L i) ^ (2 : ℝ) = 101; rw [Fin.sum_univ_two]; simp [L]; norm_num
  have hp1 : coordProb L 2 1 = 100 / 101 := by
    change (L 1) ^ (2 : ℝ) / weightSum L 2 = 100 / 101; rw [hS2]; simp [L]; norm_num
  have hwn : (BlockPartition.scalar 2).weightedNormSq L (1 - 2) (e₀ - 0) = 1 := by
    rw [sub_zero, scalar_weightedNormSq, Fin.sum_univ_two]; simp [L, e₀]
  have hstep1 : ∀ s : Alg2State 2, s.x = e₀ → s.ν = e₀ →
      (alg2Step (BlockPartition.scalar 2) Fγ L 2 0 s 1).x = e₀ ∧
      (alg2Step (BlockPartition.scalar 2) Fγ L 2 0 s 1).ν = e₀ := fun s hx hν ↦ by
    let Sβ := weightSum L (2 / 2)
    have hβ : alg2Beta Sβ 0 s.step = 0 := by
      change (0 : ℝ) * alg2a Sβ 0 s.step / alg2B Sβ 0 (s.step + 1) = 0; simp
    have hy : (1 - alg2Alpha Sβ 0 s.step * alg2Beta Sβ 0 s.step)⁻¹ •
        ((1 - alg2Alpha Sβ 0 s.step) • s.x +
          (alg2Alpha Sβ 0 s.step * (1 - alg2Beta Sβ 0 s.step)) • s.ν) = e₀ := by
      rw [hβ, hx, hν]; simp only [mul_zero, sub_zero, inv_one, one_smul, mul_one, ← add_smul]
      norm_num
    have hproj1 : (BlockPartition.scalar 2).proj 1 (gradient Fγ e₀) = 0 :=
      scalar_proj_eq_zero (by rw [(hgrad_apply e₀).2]; simp [e₀])
    refine ⟨?_, ?_⟩
    · change _ + (L 1)⁻¹ • (BlockPartition.scalar 2).embed 1
        (-((BlockPartition.scalar 2).proj 1 (gradient Fγ _))) = e₀
      rw [hy, hproj1, neg_zero, map_zero, smul_zero, add_zero]
    · change (1 - alg2Beta Sβ 0 s.step) • s.ν + alg2Beta Sβ 0 s.step • _ +
        _ • (BlockPartition.scalar 2).embed 1
          (-((BlockPartition.scalar 2).proj 1 (gradient Fγ _))) = e₀
      rw [hy, hproj1, neg_zero, map_zero, smul_zero, add_zero, hβ, hν]; simp
  have hdet : ∀ j : ℕ,
      (detIterate (alg2Step (BlockPartition.scalar 2) Fγ L 2 0) ⟨e₀, e₀, 0⟩ j (fun _ ↦ 1)).x = e₀ ∧
      (detIterate (alg2Step (BlockPartition.scalar 2) Fγ L 2 0) ⟨e₀, e₀, 0⟩ j (fun _ ↦ 1)).ν = e₀ :=
    fun j ↦ Nat.rec ⟨rfl, rfl⟩ (fun _ ih ↦ hstep1 _ ih.1 ih.2) j
  have hFe₀ : Fγ e₀ = 1 / 2 := by dsimp only [Fγ]; rw [inner_euc2, inner_euc2]; simp [e₀, e₁]
  have hE_lb : (71 / 202 : ℝ) ≤
      ∫ ω, Fγ (alg2Iter (BlockPartition.scalar 2) Fγ L 2 0 e₀ (fun k ω ↦ ω k) 30 ω).x ∂μ := by
    change (71 / 202 : ℝ) ≤ ∫ ω, Fγ (randIterate (alg2Step (BlockPartition.scalar 2) Fγ L 2 0)
      ⟨e₀, e₀, 0⟩ (fun k ω ↦ ω k) 30 ω).x ∂μ
    rw [integral_comp_randIterate hs (alg2Step (BlockPartition.scalar 2) Fγ L 2 0) ⟨e₀, e₀, 0⟩
      (fun s ↦ Fγ s.x) 30]
    have hsingle := Finset.single_le_sum
      (f := fun t : Fin 30 → Fin 2 ↦ (∏ m : Fin 30, coordProb L 2 (t m)) *
        Fγ (detIterate (alg2Step (BlockPartition.scalar 2) Fγ L 2 0) ⟨e₀, e₀, 0⟩ 30 t).x)
      (fun t _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦ coordProb_nonneg hL_pos 2 (t m))
        (hFγ_nn _)) (Finset.mem_univ (fun _ : Fin 30 ↦ (1 : Fin 2)))
    have hprod : ∏ _m : Fin 30, coordProb L 2 1 = (100 / 101 : ℝ) ^ 30 := by simp [hp1, div_pow]
    have hbern : (71 / 101 : ℝ) ≤ (100 / 101 : ℝ) ^ 30 := by
      have hb := one_add_mul_le_pow (a := -(1 / 101 : ℝ)) (by norm_num) 30
      linarith [show (1 : ℝ) + -(1 / 101 : ℝ) = 100 / 101 by norm_num,
        show (1 : ℝ) + (30 : ℕ) * -(1 / 101 : ℝ) = 71 / 101 by norm_num,
        (show (1 : ℝ) + -(1 / 101 : ℝ) = 100 / 101 by norm_num) ▸ hb]
    rw [hprod, (hdet 30).1, hFe₀] at hsingle; linarith
  have hmain : 2 * (weightSum L (2 / 2 : ℝ)) ^ 2 *
        (BlockPartition.scalar 2).weightedNormSq L (1 - 2) (e₀ - 0) / (30 : ℝ) ^ 2 <
      ∫ ω, Fγ (alg2Iter (BlockPartition.scalar 2) Fγ L 2 0 e₀ (fun k ω ↦ ω k) 30 ω).x ∂μ - 0 := by
    rw [hS1, hwn]; linarith
  have hF_eq : (∫ ω, (((Fγ (id (alg2Iter (BlockPartition.scalar 2) Fγ L 2 0 e₀
        (fun k ω ↦ ω k) 30 ω).x) : ℝ) : EReal)).toReal ∂μ) =
      ∫ ω, Fγ (alg2Iter (BlockPartition.scalar 2) Fγ L 2 0 e₀ (fun k ω ↦ ω k) 30 ω).x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ EReal.toReal_coe _)
  refine ⟨fun x ↦ (Fγ x : EReal), Fγ, L, e₀, 0, μ, happrox, hsc, hxStar_min, hFγ_zero, hs,
    hmain, ?_⟩
  rw [mul_zero, add_zero, hF_eq]; exact hmain

/-- Counterexample (3a) to Theorems 7–8 (`theo:qdif2`, `theo:qdif2F`, `Revision1-COAP.tex`
L1153–1309): on `Euc 3` with `BlockPartition.scalar 3` and
`F(x) = F_γ(x) = (1/2) (100 (10 x_0 - 9 x_1 - x_2)^2 + (x_0 + x_1 - 2 x_2)^2)`
(`L = (10001, 8101, 104)`), the minimizer set `X^* = {(t, t, t)}` is a line, Assumptions 1 and 3
(`HasSmoothQGrowthOn` with `qBar = 2, κBar = 1 / 18206`) hold on all of `ℝ^3`, yet using the
Euclidean projection `xBar_k` onto `X^*` violates both `theo:qdif2` and `theo:qdif2F` (`eq:36`)
at `k = 1` from `x_0 = (1, 0, 0)`. -/
theorem erratum3a_eucl_proj_counterexample :
    ∃ (F : Euc 3 → EReal) (Fγ : Euc 3 → ℝ) (L : Fin 3 → ℝ) (x₀ : Euc 3)
      (euclProj : Euc 3 → Euc 3) (κBar : ℝ) (μ : Measure (ℕ → Fin 3)),
      let P := BlockPartition.scalar 3
      let idx : ℕ → (ℕ → Fin 3) → Fin 3 := fun k ω ↦ ω k
      IsSmoothApprox P F 0 Fγ 0 1 id id 0 L ∧
      HasSmoothQGrowthOn P L F 0 Fγ Set.univ κBar 2 ∧
      (∀ z : Euc 3, IsEuclProj (erealMinimizers F) z (euclProj z)) ∧
      IsCoordSampler μ idx (coordProb L 0) ∧
      (∀ Δ₀ : ℝ,
        qgrowthRate 3 κBar 2 Δ₀ ^ 1 *
            ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - euclProj x₀) + (Fγ x₀ - 0)) <
          (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1
              (alg1Iter P Fγ L x₀ idx 1 ω - euclProj (alg1Iter P Fγ L x₀ idx 1 ω)) ∂μ +
            ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx 1 ω) - 0) ∂μ) ∧
      (∀ Δ₀ : ℝ,
        qgrowthRate 3 κBar 2 Δ₀ ^ 1 *
            (P.weightedNormSq L 1 (x₀ - euclProj x₀) + (Fγ x₀ - 0)) + (1 : ℝ) * 0 <
          ∫ ω, P.weightedNormSq L 1
              (alg1Iter P Fγ L x₀ idx 1 ω - euclProj (alg1Iter P Fγ L x₀ idx 1 ω)) ∂μ +
            ∫ ω, ((F (id (alg1Iter P Fγ L x₀ idx 1 ω))).toReal - 0) ∂μ) := by
  let v₁ : Euc 3 := WithLp.toLp 2 ![(10 : ℝ), -9, -1]
  let v₂ : Euc 3 := WithLp.toLp 2 ![(1 : ℝ), 1, -2]
  let Fγ : Euc 3 → ℝ := fun x ↦
    100 * ((1 / 2 : ℝ) * ⟪v₁, x⟫ ^ 2) + (1 / 2 : ℝ) * ⟪v₂, x⟫ ^ 2
  let F : Euc 3 → EReal := fun x ↦ (Fγ x : EReal)
  let L : Fin 3 → ℝ := ![10001, 8101, 104]
  let x₀ : Euc 3 := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  let euclProj : Euc 3 → Euc 3 := fun x ↦ WithLp.toLp 2 fun _ ↦ (x 0 + x 1 + x 2) / 3
  let κBar : ℝ := 1 / 18206
  have hL0 : L 0 = 10001 := rfl
  have hL1 : L 1 = 8101 := rfl
  have hL2 : L 2 = 104 := rfl
  have hL_pos : ∀ i : Fin 3, 0 < L i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hFγ_nn : ∀ x : Euc 3, 0 ≤ Fγ x := fun x ↦ by dsimp only [Fγ]; positivity
  have hv₁ : ∀ x : Euc 3, ⟪v₁, x⟫ = 10 * x 0 - 9 * x 1 - x 2 := fun x ↦ by
    rw [inner_euc3]; simp [v₁]; ring
  have hv₂ : ∀ x : Euc 3, ⟪v₂, x⟫ = x 0 + x 1 - 2 * x 2 := fun x ↦ by
    rw [inner_euc3]; simp [v₂]; ring
  have hgrad : ∀ x : Euc 3, HasGradientAt Fγ ((100 : ℝ) • (⟪v₁, x⟫ • v₁) + ⟪v₂, x⟫ • v₂) x :=
    fun x ↦ hasGradientAt_add_euc
      (hasGradientAt_const_mul_euc 100 (hasGradientAt_half_inner_sq v₁ x))
      (hasGradientAt_half_inner_sq v₂ x)
  have hgrad_apply : ∀ x : Euc 3,
      gradient Fγ x 0 = 10001 * x 0 - 8999 * x 1 - 1002 * x 2 ∧
      gradient Fγ x 1 = -8999 * x 0 + 8101 * x 1 + 898 * x 2 ∧
      gradient Fγ x 2 = -1002 * x 0 + 898 * x 1 + 104 * x 2 := fun x ↦ by
    rw [(hgrad x).gradient, hv₁, hv₂]; refine ⟨?_, ?_, ?_⟩ <;> (simp [v₁, v₂]; ring)
  let P := BlockPartition.scalar 3
  have hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L := by
    refine ⟨hL_pos, fun x ↦ (hgrad x).differentiableAt, fun i x h _ _ ↦ ?_⟩
    rw [scalar_proj_norm, PiLp.sub_apply, scalar_block_norm]
    fin_cases i
    · change |gradient Fγ (x + P.embed 0 h) 0 - gradient Fγ x 0| ≤ L 0 * |scalarCoord h|
      rw [(hgrad_apply _).1, (hgrad_apply x).1, hL0]
      simp only [P, PiLp.add_apply, scalar_embed_apply, Fin.reduceEq, ↓reduceIte]
      rw [show 10001 * (x 0 + scalarCoord h) - 8999 * (x 1 + 0) - 1002 * (x 2 + 0) -
          (10001 * x 0 - 8999 * x 1 - 1002 * x 2) = 10001 * scalarCoord h by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 10001)]
    · change |gradient Fγ (x + P.embed 1 h) 1 - gradient Fγ x 1| ≤ L 1 * |scalarCoord h|
      rw [(hgrad_apply _).2.1, (hgrad_apply x).2.1, hL1]
      simp only [P, PiLp.add_apply, scalar_embed_apply, Fin.reduceEq, ↓reduceIte]
      rw [show -8999 * (x 0 + 0) + 8101 * (x 1 + scalarCoord h) + 898 * (x 2 + 0) -
          (-8999 * x 0 + 8101 * x 1 + 898 * x 2) = 8101 * scalarCoord h by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 8101)]
    · change |gradient Fγ (x + P.embed 2 h) 2 - gradient Fγ x 2| ≤ L 2 * |scalarCoord h|
      rw [(hgrad_apply _).2.2, (hgrad_apply x).2.2, hL2]
      simp only [P, PiLp.add_apply, scalar_embed_apply, Fin.reduceEq, ↓reduceIte]
      rw [show -1002 * (x 0 + 0) + 898 * (x 1 + 0) + 104 * (x 2 + scalarCoord h) -
          (-1002 * x 0 + 898 * x 1 + 104 * x 2) = 104 * scalarCoord h by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 104)]
  have hconv : ConvexOn ℝ Set.univ Fγ :=
    ((convexOn_half_inner_sq v₁).smul (by norm_num : (0 : ℝ) ≤ 100)).add
      (convexOn_half_inner_sq v₂)
  have happrox := isSmoothApprox_of_nonneg_convex hFγ_nn hLip hconv
  have hmin_iff : ∀ y : Euc 3, y ∈ erealMinimizers F ↔ y 0 = y 1 ∧ y 1 = y 2 := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun ⟨h01, h12⟩ z ↦ ?_⟩
    · have hle : Fγ y ≤ 0 := by
        have h0 := hy 0; rw [show F 0 = (0 : EReal) by simp [F, Fγ]] at h0
        exact EReal.coe_le_coe_iff.mp h0
      have ha : ⟪v₁, y⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by dsimp only [Fγ] at hle; nlinarith [sq_nonneg ⟪v₂, y⟫]) (sq_nonneg _))
      have hb : ⟪v₂, y⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by dsimp only [Fγ] at hle; nlinarith [sq_nonneg ⟪v₁, y⟫]) (sq_nonneg _))
      rw [hv₁] at ha; rw [hv₂] at hb; constructor <;> linarith
    · have h0 : Fγ y = 0 := by dsimp only [Fγ]; rw [hv₁, hv₂, h01, h12]; ring
      exact EReal.coe_le_coe_iff.mpr (h0 ▸ hFγ_nn z)
  have hpyth : ∀ z y : Euc 3, y 0 = y 1 → y 1 = y 2 →
      ‖z - y‖ ^ 2 = ‖z - euclProj z‖ ^ 2 + 3 * ((z 0 + z 1 + z 2) / 3 - y 0) ^ 2 := by
    intro z y h01 h12; rw [norm_sq_euc3, norm_sq_euc3]
    simp only [PiLp.sub_apply, euclProj, ← h12, ← h01]; ring
  have heucl : ∀ z : Euc 3, IsEuclProj (erealMinimizers F) z (euclProj z) := fun z ↦
    ⟨(hmin_iff _).mpr ⟨rfl, rfl⟩, fun y hy ↦ by
      rcases (hmin_iff y).mp hy with ⟨h01, h12⟩
      have hsq : ‖z - euclProj z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
        rw [hpyth z y h01 h12]; nlinarith [sq_nonneg ((z 0 + z 1 + z 2) / 3 - y 0)]
      nlinarith [norm_nonneg (z - euclProj z), norm_nonneg (z - y)]⟩
  have heucl_uniq : ∀ z y : Euc 3, IsEuclProj (erealMinimizers F) z y → y = euclProj z := by
    intro z y hy; rcases (hmin_iff y).mp hy.1 with ⟨h01, h12⟩
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hy.2 (euclProj z) (heucl z).1) 2
    rw [hpyth z y h01 h12] at hle
    have hm : y 0 = (z 0 + z 1 + z 2) / 3 := by nlinarith [sq_nonneg ((z 0 + z 1 + z 2) / 3 - y 0)]
    ext k; fin_cases k <;> simp [euclProj, ← h12, ← h01, hm]
  have hq : HasSmoothQGrowthOn P L F 0 Fγ Set.univ κBar 2 := by
    refine ⟨by norm_num [κBar], ⟨by norm_num, le_rfl⟩, fun x _ xBar hxBar ↦ ?_⟩
    rw [heucl_uniq x xBar hxBar, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      P.weightedNorm_sq hL_pos 1, scalar_weightedNormSq, Fin.sum_univ_three, sub_zero]
    set a := 10 * x 0 - 9 * x 1 - x 2
    set b := x 0 + x 1 - 2 * x 2
    set m := (x 0 + x 1 + x 2) / 3
    have hb0 : (x 0 - m) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rw [show x 0 - m = (3 * a + 8 * b) / 57 by dsimp only [a, b, m]; ring]
      nlinarith [sq_nonneg (8 * a - 3 * b)]
    have hb1 : (x 1 - m) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rw [show x 1 - m = (-3 * a + 11 * b) / 57 by dsimp only [a, b, m]; ring]
      nlinarith [sq_nonneg (11 * a + 3 * b)]
    have hb2 : (x 2 - m) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      rw [show x 2 - m = -b / 3 by dsimp only [b, m]; ring]; nlinarith [sq_nonneg a, sq_nonneg b]
    rw [show Fγ x = 50 * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 by
      dsimp only [Fγ]; rw [hv₁, hv₂]; dsimp only [a, b]; ring]
    simp only [hL0, hL1, hL2, euclProj, PiLp.sub_apply, Real.rpow_one, κBar]
    change (1 / 18206 / 2) * (10001 * (x 0 - m) ^ 2 + 8101 * (x 1 - m) ^ 2 + 104 * (x 2 - m) ^ 2) ≤
      50 * a ^ 2 + 1 / 2 * b ^ 2
    nlinarith [sq_nonneg a]
  obtain ⟨μ, hs⟩ := exists_coordSampler (coordProb_nonneg hL_pos 0) (sum_coordProb hL_pos 0)
  have hwn0 : P.weightedNormSq L 1 (x₀ - euclProj x₀) = 48209 / 9 := by
    rw [scalar_weightedNormSq, Fin.sum_univ_three]; simp [hL0, hL1, hL2, x₀, euclProj]; norm_num
  have hF0 : Fγ x₀ = 10001 / 2 := by dsimp only [Fγ]; rw [hv₁, hv₂]; simp [x₀]; norm_num
  let x₁₂ := alg1Step P Fγ L x₀ 2
  have hx12_0 : x₁₂ 0 = 1 := by dsimp only [x₁₂, P]; rw [scalar_alg1Step_apply]; simp [x₀]
  have hx12_1 : x₁₂ 1 = 0 := by dsimp only [x₁₂, P]; rw [scalar_alg1Step_apply]; simp [x₀]
  have hx12_2 : x₁₂ 2 = 501 / 52 := by
    dsimp only [x₁₂, P]; rw [scalar_alg1Step_apply]
    simp only [↓reduceIte, (hgrad_apply x₀).2.2, hL2]; simp [x₀]; norm_num
  have hwn12_lb : (101796 : ℝ) ≤ P.weightedNormSq L 1 (x₁₂ - euclProj x₁₂) := by
    rw [scalar_weightedNormSq, Fin.sum_univ_three]
    simp only [hL0, hL1, hL2, euclProj, PiLp.sub_apply, Real.rpow_one, hx12_0, hx12_1, hx12_2]
    norm_num
  let idx : ℕ → (ℕ → Fin 3) → Fin 3 := fun k ω ↦ ω k
  have hE_wn : (1 / 3 : ℝ) * P.weightedNormSq L 1 (x₁₂ - euclProj x₁₂) ≤
      ∫ ω, P.weightedNormSq L 1 (alg1Iter P Fγ L x₀ idx 1 ω -
        euclProj (alg1Iter P Fγ L x₀ idx 1 ω)) ∂μ := by
    have := hs.isProb
    change _ ≤ ∫ ω, P.weightedNormSq L 1 (randIterate (alg1Step P Fγ L) x₀ idx (0 + 1) ω -
      euclProj (randIterate (alg1Step P Fγ L) x₀ idx (0 + 1) ω)) ∂μ
    rw [integral_comp_randIterate_succ hs (alg1Step P Fγ L) x₀
      (fun z ↦ P.weightedNormSq L 1 (z - euclProj z)) 0]
    simp only [randIterate_zero, coordProb_zero, Nat.cast_ofNat, integral_const, probReal_univ,
      one_smul]
    exact Finset.single_le_sum
      (f := fun i : Fin 3 ↦ (1 / 3 : ℝ) * P.weightedNormSq L 1
        (alg1Step P Fγ L x₀ i - euclProj (alg1Step P Fγ L x₀ i)))
      (fun i _ ↦ mul_nonneg (by norm_num) (P.weightedNormSq_nonneg hL_pos 1 _))
      (Finset.mem_univ (2 : Fin 3))
  have hE_Fγ : 0 ≤ ∫ ω, (Fγ (alg1Iter P Fγ L x₀ idx 1 ω) - 0) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hFγ_nn _)
  have hE_F : 0 ≤ ∫ ω, ((F (id (alg1Iter P Fγ L x₀ idx 1 ω))).toReal - 0) ∂μ :=
    integral_nonneg fun ω ↦ by
      dsimp only [F, id_eq]; rw [EReal.toReal_coe, sub_zero]; exact hFγ_nn _
  refine ⟨F, Fγ, L, x₀, euclProj, κBar, μ, happrox, hq, heucl, hs, fun Δ₀ ↦ ?_, fun Δ₀ ↦ ?_⟩
  · have := qgrowthRate_two_le_one (by norm_num : 0 < 3) (by norm_num [κBar] : 0 < κBar) Δ₀
    rw [pow_one, hwn0, hF0]; nlinarith
  · have := qgrowthRate_two_le_one (by norm_num : 0 < 3) (by norm_num [κBar] : 0 < κBar) Δ₀
    rw [pow_one, hwn0, hF0]; nlinarith

/-- Counterexample (3b) to the omitted `1/2` factor in Theorem 8 (`theo:qdif2F`, `eq:36`,
`Revision1-COAP.tex` L1304): on `Euc 5` with `BlockPartition.scalar 5`, equal block Lipschitz
constants `L_i = 101 / 100`, singleton minimizer `X^* = {0}` (where Euclidean and `‖·‖_1`-weighted
projections coincide), and `F(x) = F_γ(x) = (1/2) (∑ x_i)^2 + (1/200) ‖x‖^2`, the literal
inequality `eq:36` without the `1/2` factor fails at `k = 1` from `x_0 = e_4`. -/
theorem erratum3b_missing_half_counterexample :
    ∃ (F : Euc 5 → EReal) (Fγ : Euc 5 → ℝ) (L : Fin 5 → ℝ) (x₀ : Euc 5)
      (κBar : ℝ) (μ : Measure (ℕ → Fin 5)),
      let P := BlockPartition.scalar 5
      let idx : ℕ → (ℕ → Fin 5) → Fin 5 := fun k ω ↦ ω k
      IsSmoothApprox P F 0 Fγ 0 1 id id 0 L ∧
      HasSmoothQGrowthOn P L F 0 Fγ Set.univ κBar 2 ∧
      HasWeightedSmoothQGrowthOn P L F 0 Fγ Set.univ κBar 2 ∧
      (∀ z : Euc 5, IsEuclProj (erealMinimizers F) z 0 ∧
        IsWeightedProj P L (erealMinimizers F) z 0) ∧
      IsCoordSampler μ idx (coordProb L 0) ∧
      (∀ Δ₀ : ℝ,
        qgrowthRate 5 κBar 2 Δ₀ ^ 1 *
            (P.weightedNormSq L 1 (x₀ - 0) + (Fγ x₀ - 0)) + (1 : ℝ) * 0 <
          ∫ ω, P.weightedNormSq L 1 (alg1Iter P Fγ L x₀ idx 1 ω - 0) ∂μ +
            ∫ ω, ((F (id (alg1Iter P Fγ L x₀ idx 1 ω))).toReal - 0) ∂μ) := by
  let ones : Euc 5 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let Fγ : Euc 5 → ℝ := fun x ↦
    (1 / 2 : ℝ) * ⟪ones, x⟫ ^ 2 + (1 / 100 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  let F : Euc 5 → EReal := fun x ↦ (Fγ x : EReal)
  let L : Fin 5 → ℝ := fun _ ↦ 101 / 100
  let x₀ : Euc 5 := WithLp.toLp 2 fun k : Fin 5 ↦ if k = 4 then (1 : ℝ) else 0
  let κBar : ℝ := 1 / 101
  have hL_pos : ∀ i : Fin 5, 0 < L i := fun _ ↦ by norm_num [L]
  have hFγ_nn : ∀ x : Euc 5, 0 ≤ Fγ x := fun x ↦ by dsimp only [Fγ]; positivity
  have hones_inner : ∀ x : Euc 5, ⟪ones, x⟫ = ∑ j : Fin 5, x j := fun x ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [ones]
  have hgrad : ∀ x : Euc 5, HasGradientAt Fγ (⟪ones, x⟫ • ones + (1 / 100 : ℝ) • x) x := fun x ↦
    hasGradientAt_add_euc (hasGradientAt_half_inner_sq ones x)
      (hasGradientAt_const_mul_euc (1 / 100 : ℝ) (hasGradientAt_half_norm_sq x))
  have hgrad_eq : ∀ x : Euc 5, gradient Fγ x = ⟪ones, x⟫ • ones + (1 / 100 : ℝ) • x :=
    fun x ↦ (hgrad x).gradient
  let P := BlockPartition.scalar 5
  let idx : ℕ → (ℕ → Fin 5) → Fin 5 := fun k ω ↦ ω k
  have hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L := by
    refine ⟨hL_pos, fun x ↦ (hgrad x).differentiableAt, fun i x h _ _ ↦ ?_⟩
    rw [scalar_proj_norm, PiLp.sub_apply, hgrad_eq _, hgrad_eq x, scalar_block_norm]
    have hinner_emb : ⟪ones, P.embed i h⟫ = scalarCoord h := by
      rw [hones_inner]; simp [P, scalar_embed_apply]
    have hdiff : (⟪ones, x + P.embed i h⟫ • ones + (1 / 100 : ℝ) • (x + P.embed i h)) i -
        (⟪ones, x⟫ • ones + (1 / 100 : ℝ) • x) i = (101 / 100 : ℝ) * scalarCoord h := by
      simp only [P, inner_add_right, hinner_emb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        scalar_embed_apply, ↓reduceIte, ones]; ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  have hconv : ConvexOn ℝ Set.univ Fγ :=
    (convexOn_half_inner_sq ones).add (convexOn_half_norm_sq.smul (by norm_num : (0 : ℝ) ≤ 1 / 100))
  have happrox := isSmoothApprox_of_nonneg_convex hFγ_nn hLip hconv
  have hmin_eq : erealMinimizers F = {0} :=
    erealMinimizers_eq_singleton_zero (by simp [Fγ]) hFγ_nn fun y hle ↦
      norm_eq_zero.mp (by dsimp only [Fγ] at hle; nlinarith [norm_nonneg y, sq_nonneg ⟪ones, y⟫])
  have hproj0 := isProj_singleton_zero P L hmin_eq
  have hwn_eq : ∀ x : Euc 5, P.weightedNormSq L 1 x = (101 / 100 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    rw [scalar_weightedNormSq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [L, sq]
  have hq : HasSmoothQGrowthOn P L F 0 Fγ Set.univ κBar 2 := by
    refine ⟨by norm_num [κBar], ⟨by norm_num, le_rfl⟩, fun x _ xBar hxBar ↦ ?_⟩
    have hxBar0 : xBar = 0 := Set.mem_singleton_iff.mp (hmin_eq ▸ hxBar.1)
    rw [hxBar0, sub_zero, sub_zero, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two, P.weightedNorm_sq hL_pos 1, hwn_eq]
    dsimp only [Fγ, κBar]; nlinarith [sq_nonneg ⟪ones, x⟫]
  have hqw := hq.toWeighted fun z _ ↦ ⟨0, (hproj0 z).1⟩
  obtain ⟨μ, hs⟩ := exists_coordSampler (coordProb_nonneg hL_pos 0) (sum_coordProb hL_pos 0)
  have hx0_norm : ‖x₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [x₀]
  have hx0_ones : ⟪ones, x₀⟫ = 1 := by rw [hones_inner]; simp [x₀]
  have hV0 : P.weightedNormSq L 1 (x₀ - 0) + (Fγ x₀ - 0) = 303 / 200 := by
    rw [sub_zero, sub_zero, hwn_eq, hx0_norm]; dsimp only [Fγ]; rw [hx0_ones, hx0_norm]; norm_num
  have hstep_lb : ∀ i : Fin 5, i ≠ 4 → (20201 / 10100 : ℝ) ≤
      P.weightedNormSq L 1 (alg1Step P Fγ L x₀ i - 0) := fun i hi ↦ by
    rw [sub_zero, scalar_weightedNormSq]
    have hgrad_i : gradient Fγ x₀ i = 1 := by rw [hgrad_eq x₀, hx0_ones]; simp [ones, x₀, hi]
    have hci : alg1Step P Fγ L x₀ i i = -(100 / 101 : ℝ) := by
      dsimp only [P]; rw [scalar_alg1Step_apply]; simp [hgrad_i, L, x₀, hi]
    have hc4 : alg1Step P Fγ L x₀ i 4 = 1 := by
      dsimp only [P]; rw [scalar_alg1Step_apply]; simp [Ne.symm hi, x₀]
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : Fin 5 ↦ (L k) ^ (1 : ℝ) * (alg1Step P Fγ L x₀ i k) ^ 2)
      (Finset.subset_univ ({i, (4 : Fin 5)} : Finset (Fin 5)))
      (fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (hL_pos k).le 1) (sq_nonneg _))
    rw [Finset.sum_pair hi, hci, hc4] at hpair; simp only [L, Real.rpow_one] at hpair; linarith
  have hE_wn : (80804 / 50500 : ℝ) ≤
      ∫ ω, P.weightedNormSq L 1 (alg1Iter P Fγ L x₀ idx 1 ω - 0) ∂μ := by
    have := hs.isProb
    change _ ≤ ∫ ω, P.weightedNormSq L 1 (randIterate (alg1Step P Fγ L) x₀ idx (0 + 1) ω - 0) ∂μ
    rw [integral_comp_randIterate_succ hs (alg1Step P Fγ L) x₀
      (fun z ↦ P.weightedNormSq L 1 (z - 0)) 0]
    simp only [randIterate_zero, coordProb_zero, Nat.cast_ofNat, integral_const, probReal_univ,
      one_smul]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin 5 ↦ (1 / 5 : ℝ) * P.weightedNormSq L 1 (alg1Step P Fγ L x₀ i - 0))
      (Finset.erase_subset (4 : Fin 5) Finset.univ)
      (fun i _ _ ↦ mul_nonneg (by norm_num) (P.weightedNormSq_nonneg hL_pos 1 _))
    have h4 : ∑ _i ∈ Finset.univ.erase (4 : Fin 5), (1 / 5 : ℝ) * (20201 / 10100 : ℝ) ≤
        ∑ i ∈ Finset.univ.erase (4 : Fin 5),
          (1 / 5 : ℝ) * P.weightedNormSq L 1 (alg1Step P Fγ L x₀ i - 0) :=
      Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hstep_lb i (Finset.ne_of_mem_erase hi)) (by norm_num)
    rw [Finset.sum_const, show (Finset.univ.erase (4 : Fin 5)).card = 4 by decide,
      nsmul_eq_mul] at h4
    linarith
  have hE_F : 0 ≤ ∫ ω, ((F (id (alg1Iter P Fγ L x₀ idx 1 ω))).toReal - 0) ∂μ :=
    integral_nonneg fun ω ↦ by
      dsimp only [F, id_eq]; rw [EReal.toReal_coe, sub_zero]; exact hFγ_nn _
  refine ⟨F, Fγ, L, x₀, κBar, μ, happrox, hq, hqw, hproj0, hs, fun Δ₀ ↦ ?_⟩
  have := qgrowthRate_two_le_one (by norm_num : 0 < 5) (by norm_num [κBar] : 0 < κBar) Δ₀
  rw [pow_one, hV0]; nlinarith

/-- Counterexample to the off-by-one iterate index `x̃_{2^J - 1}` in Theorem 9 (`theo:rest`,
`eq:28`, `Revision1-COAP.tex` L1483–1497): on `Euc 2` with `BlockPartition.scalar 2`,
`F(x) = F_γ(x) = (1/2) ‖x‖^2`, `L = (1, 1)`, `κBar = 1`, `qBar = 2`, `x_0 = (1, 0)`,
`K_0 = K^*`, and `εBar = (1/2) e^{-2}`, all hypotheses of Assumptions 1, 3, and 4 hold,
`J = 0`, `2^J - 1 = 0`, and `x̃_{2^J - 1} = x_0 = (1, 0)` violates both inequalities of `eq:28`,
whereas the repaired bound (`theorem_restarted_doubling`) holds at `x̃_{2^J} = x̃_1`. -/
theorem erratum4_restart_index_counterexample :
    ∃ (F : Euc 2 → EReal) (Fγ : Euc 2 → ℝ) (L : Fin 2 → ℝ) (x₀ : Euc 2)
      (K : ℕ → ℕ) (K₀ : ℕ) (εBar : ℝ) (μ : Measure (ℕ × ℕ → Fin 2)),
      let P := BlockPartition.scalar 2
      let idx : ℕ → ℕ → (ℕ × ℕ → Fin 2) → Fin 2 := fun r k ω ↦ ω (r, k)
      let δ₀ := Fγ x₀ - 0
      let KStar := restartPeriod 2 F x₀ 0 1 2 (Real.exp (-2))
      let J := Nat.ceil (max (Real.logb 2 ((KStar : ℝ) / (K₀ : ℝ))) 0) +
        Nat.ceil (Real.logb 2 (Real.log (δ₀ / εBar) / 2))
      IsSmoothApprox P F 0 Fγ 0 1 id id 0 L ∧
      HasSmoothQGrowthOn P L F 0 Fγ Set.univ 1 2 ∧
      IsDoublingSchedule K K₀ ∧
      IsEpochCoordSampler μ idx (coordProb L 0) ∧
      0 < εBar ∧ 1 < Real.log (δ₀ / εBar) ∧
      J = 0 ∧
      εBar < ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx (2 ^ J - 1) ω) - 0) ∂μ ∧
      εBar + (1 : ℝ) * 0 <
        ∫ ω, ((F (id (alg3Iter P Fγ L K x₀ idx (2 ^ J - 1) ω))).toReal - 0) ∂μ ∧
      ∫ ω, (Fγ (alg3Iter P Fγ L K x₀ idx (2 ^ J) ω) - 0) ∂μ ≤ εBar := by
  let Fγ : Euc 2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let F : Euc 2 → EReal := fun x ↦ (Fγ x : EReal)
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let x₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hL_eq : ∀ i : Fin 2, L i = 1 := fun _ ↦ rfl
  let εBar : ℝ := (1 / 2 : ℝ) * Real.exp (-2)
  have hL_pos : ∀ i : Fin 2, 0 < L i := fun _ ↦ zero_lt_one
  have hFγ_nn : ∀ x : Euc 2, 0 ≤ Fγ x := fun x ↦ by dsimp only [Fγ]; positivity
  have hFγ_zero : Fγ 0 = 0 := by simp [Fγ]
  let P := BlockPartition.scalar 2
  have hLip : P.HasBlockLipschitzGradOn Set.univ Fγ L := by
    refine ⟨hL_pos, fun x ↦ (hasGradientAt_half_norm_sq x).differentiableAt, fun i x h _ _ ↦ ?_⟩
    rw [(hasGradientAt_half_norm_sq _).gradient, (hasGradientAt_half_norm_sq x).gradient,
      add_sub_cancel_left, P.proj_embed_self]; simp [L]
  have happrox := isSmoothApprox_of_nonneg_convex hFγ_nn hLip convexOn_half_norm_sq
  have hmin_eq : erealMinimizers F = {0} :=
    erealMinimizers_eq_singleton_zero hFγ_zero hFγ_nn fun y hle ↦
      norm_eq_zero.mp (by dsimp only [Fγ] at hle; nlinarith [norm_nonneg y])
  have hproj0 : ∀ z : Euc 2, IsEuclProj (erealMinimizers F) z 0 :=
    fun z ↦ (isProj_singleton_zero P L hmin_eq z).1
  have hwn_eq : ∀ x : Euc 2, P.weightedNormSq L 1 x = ‖x‖ ^ 2 := fun x ↦ by
    rw [scalar_weightedNormSq, norm_sq_euc2, Fin.sum_univ_two]; simp [hL_eq]
  have hq : HasSmoothQGrowthOn P L F 0 Fγ Set.univ 1 2 := by
    refine ⟨zero_lt_one, ⟨by norm_num, le_rfl⟩, fun x _ xBar hxBar ↦ ?_⟩
    have hxBar0 : xBar = 0 := Set.mem_singleton_iff.mp (hmin_eq ▸ hxBar.1)
    rw [hxBar0, sub_zero, sub_zero, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two, P.weightedNorm_sq hL_pos 1, hwn_eq]
  let KStar := restartPeriod 2 F x₀ 0 1 2 (Real.exp (-2))
  have hKStar_pos : 0 < KStar := by
    change 0 < Nat.ceil (Real.sqrt (4 * ((2 : ℕ) : ℝ) ^ 2 *
      ((F x₀).toReal - 0) ^ ((2 - (2 : ℝ)) / 2) / ((1 : ℝ) ^ (2 / (2 : ℝ)) * Real.exp (-2))))
    refine Nat.ceil_pos.mpr (Real.sqrt_pos.mpr ?_)
    simp only [Nat.cast_ofNat, sub_self, zero_div, Real.rpow_zero]; positivity
  obtain ⟨K, hK⟩ := exists_isDoublingSchedule KStar hKStar_pos
  obtain ⟨μ, hs⟩ := exists_epochCoordSampler (coordProb_nonneg hL_pos 0) (sum_coordProb hL_pos 0)
  have hFx0 : Fγ x₀ = 1 / 2 := by
    dsimp only [Fγ]; rw [show ‖x₀‖ = 1 from norm_euc2_e0]; norm_num
  have hε_pos : 0 < εBar := by dsimp only [εBar]; positivity
  have hlog_eq : Real.log ((Fγ x₀ - 0) / εBar) = 2 := by
    rw [show (Fγ x₀ - 0) / εBar = Real.exp 2 by
      rw [hFx0, sub_zero]; dsimp only [εBar]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 2).ne'],
      Real.log_exp]
  have hlog_gt : 1 < Real.log ((Fγ x₀ - 0) / εBar) := by rw [hlog_eq]; norm_num
  have hJ0 : Nat.ceil (max (Real.logb 2 ((KStar : ℝ) / (KStar : ℝ))) 0) +
      Nat.ceil (Real.logb 2 (Real.log ((Fγ x₀ - 0) / εBar) / 2)) = 0 := by
    rw [div_self (Nat.cast_pos.mpr hKStar_pos).ne', Real.logb_one, max_self, Nat.ceil_zero,
      hlog_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.logb_one, Nat.ceil_zero]
  have halg3_zero : ∀ ω : ℕ × ℕ → Fin 2,
      alg3Iter P Fγ L K x₀ (fun r k ω ↦ ω (r, k)) 0 ω = x₀ := fun _ ↦ rfl
  refine ⟨F, Fγ, L, x₀, K, KStar, εBar, μ, happrox, hq, hK, hs, hε_pos, hlog_gt, hJ0, ?_, ?_, ?_⟩
  · have := hs.isProb; rw [hJ0]
    simp only [pow_zero, Nat.sub_self, sub_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by rw [halg3_zero ω, hFx0]),
      integral_const, probReal_univ, one_smul]
    dsimp only [εBar]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  · have := hs.isProb; rw [hJ0]
    simp only [pow_zero, Nat.sub_self, id_eq, sub_zero, mul_zero, add_zero, F]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [halg3_zero ω, EReal.toReal_coe, hFx0]),
      integral_const, probReal_univ, one_smul]
    dsimp only [εBar]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  · exact (theorem_restarted_doubling happrox hs hq (Set.subset_univ _)
      (fun z _ ↦ ⟨0, hproj0 z, by simp [hFγ_zero]⟩) (EReal.coe_ne_top _) hK hε_pos hlog_gt).1

private lemma sSup_inner_unitBall_eq_norm {m : ℕ} (v : Euc m) :
    sSup ((fun u : Euc m ↦ ⟪v, u⟫) '' {u : Euc m | ‖u‖ ≤ 1}) = ‖v‖ := by
  have hbdd : BddAbove ((fun u : Euc m ↦ ⟪v, u⟫) '' {u : Euc m | ‖u‖ ≤ 1}) :=
    ⟨‖v‖, by
      rintro _ ⟨u, hu, rfl⟩
      calc ⟪v, u⟫ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
        _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg v)
        _ = ‖v‖ := mul_one ‖v‖⟩
  refine le_antisymm (csSup_le ⟨0, ⟨0, by simp, inner_zero_right v⟩⟩ ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    calc ⟪v, u⟫ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
      _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg v)
      _ = ‖v‖ := mul_one ‖v‖
  · by_cases hv : v = 0
    · subst hv; simpa using le_csSup hbdd ⟨0, by simp, by simp⟩
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have heq : ⟪v, ‖v‖⁻¹ • v⟫ = ‖v‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hvpos.ne', one_mul]
      exact heq ▸ le_csSup hbdd ⟨‖v‖⁻¹ • v, hu, rfl⟩

/-- Counterexample to Nesterov smoothing Lipschitz constant eq. (`eq:49`, `Revision1-COAP.tex`
Section 2.4 A.3, L515 and L534–540): under all standing assumptions of Section 2.4 with
Euclidean norms on `Q` (so `‖A e_i‖^* = ‖A e_i‖`), eq. (`eq:49`) fails both (1) for scalar
blocks (`BlockPartition.scalar 2`) when `σ = 1/2 ≠ 1` (omitted `σ` in the denominator), and
(2) even when `σ = 1` for a multi-column block (`BlockPartition.single 2`, `N = 1`, `n = 2`) when
`A e_0 = 0` while `A U_0 ≠ 0` (`A e_i` vs block submatrix `A U_i`). The repaired bound
`hasBlockLipschitzGradOn_nesterovSmooth` holds in both instances. -/
theorem erratum5_nesterov_lip_counterexample :
    (∃ (f : Euc 2 → ℝ) (Lf : Fin 2 → ℝ) (A : Euc 2 →L[ℝ] Euc 2)
      (φ d : Euc 2 → ℝ) (Q : Set (Euc 2)) (σ γ : ℝ),
      let P := BlockPartition.scalar 2
      Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      ContinuousOn φ Q ∧ ConvexOn ℝ Q φ ∧
      ContinuousOn d Q ∧ StrongConvexOn Q σ d ∧ (∀ u ∈ Q, 0 ≤ d u) ∧
      0 < σ ∧ 0 < γ ∧
      ConvexOn ℝ Set.univ f ∧ P.HasBlockLipschitzGradOn Set.univ f Lf ∧
      (∀ i : Fin 2, sSup ((fun u ↦ ⟪A (EuclideanSpace.single i 1), u⟫) '' {u | ‖u‖ ≤ 1}) =
        ‖A (EuclideanSpace.single i 1)‖) ∧
      ¬ P.HasBlockLipschitzGradOn Set.univ (nesterovSmooth f A φ d Q γ)
        (fun i ↦ Lf i + ‖A (EuclideanSpace.single i 1)‖ ^ 2 / γ) ∧
      P.HasBlockLipschitzGradOn Set.univ (nesterovSmooth f A φ d Q γ)
        (fun i ↦ Lf i + ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 / (γ * σ))) ∧
    (∃ (f : Euc 2 → ℝ) (Lf : Fin 1 → ℝ) (A : Euc 2 →L[ℝ] Euc 2)
      (φ d : Euc 2 → ℝ) (Q : Set (Euc 2)) (σ γ : ℝ),
      let P := BlockPartition.single 2
      Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      ContinuousOn φ Q ∧ ConvexOn ℝ Q φ ∧
      ContinuousOn d Q ∧ StrongConvexOn Q σ d ∧ (∀ u ∈ Q, 0 ≤ d u) ∧
      0 < σ ∧ 0 < γ ∧ σ = 1 ∧
      ConvexOn ℝ Set.univ f ∧ P.HasBlockLipschitzGradOn Set.univ f Lf ∧
      (∀ i : Fin 1, sSup ((fun u ↦ ⟪A (EuclideanSpace.single ⟨i.1, Nat.lt_trans i.2 one_lt_two⟩ 1),
          u⟫) '' {u | ‖u‖ ≤ 1}) =
        ‖A (EuclideanSpace.single ⟨i.1, Nat.lt_trans i.2 one_lt_two⟩ 1)‖) ∧
      ¬ P.HasBlockLipschitzGradOn Set.univ (nesterovSmooth f A φ d Q γ)
        (fun i ↦ Lf i +
          ‖A (EuclideanSpace.single ⟨i.1, Nat.lt_trans i.2 one_lt_two⟩ 1)‖ ^ 2 / γ) ∧
      P.HasBlockLipschitzGradOn Set.univ (nesterovSmooth f A φ d Q γ)
        (fun i ↦ Lf i + ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 / (γ * σ))) := by
  have hQ_ne : (Metric.closedBall (0 : Euc 2) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hQ_comp : IsCompact (Metric.closedBall (0 : Euc 2) 1) := isCompact_closedBall 0 1
  have hQ_conv : Convex ℝ (Metric.closedBall (0 : Euc 2) 1) := convex_closedBall 0 1
  have hφ_conv : ConvexOn ℝ (Metric.closedBall (0 : Euc 2) 1) (fun _ : Euc 2 ↦ (0 : ℝ)) :=
    convexOn_const 0 hQ_conv
  let f : Euc 2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hf_grad : ∀ x : Euc 2, gradient f x = x := fun x ↦ (hasGradientAt_half_norm_sq x).gradient
  have he0_single : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext k; fin_cases k <;> simp
  constructor
  · let P := BlockPartition.scalar 2
    let Lf : Fin 2 → ℝ := fun _ ↦ 1
    let A : Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.id ℝ (Euc 2)
    let φ : Euc 2 → ℝ := fun _ ↦ 0
    let d : Euc 2 → ℝ := fun u ↦ (1 / 4 : ℝ) * ‖u‖ ^ 2
    let Q : Set (Euc 2) := Metric.closedBall 0 1
    have hd_cont : ContinuousOn d Q := continuousOn_const.mul (continuous_norm.pow 2).continuousOn
    have hd_sc : StrongConvexOn Q (1 / 2) d := by
      rw [strongConvexOn_iff_convex, show (fun u : Euc 2 ↦ d u - ((1 / 2 : ℝ) / 2) * ‖u‖ ^ 2) =
        fun _ ↦ 0 by ext u; dsimp only [d]; ring]
      exact convexOn_const 0 hQ_conv
    have hf_lip : P.HasBlockLipschitzGradOn Set.univ f Lf := by
      refine ⟨fun _ ↦ zero_lt_one, fun x ↦ (hasGradientAt_half_norm_sq x).differentiableAt,
        fun i x h _ _ ↦ ?_⟩
      rw [hf_grad, hf_grad, add_sub_cancel_left, P.proj_embed_self]; simp [Lf]
    have hrep := hasBlockLipschitzGradOn_nesterovSmooth P A hQ_ne hQ_comp continuousOn_const
      hφ_conv hd_cont hd_sc (by norm_num : (0 : ℝ) < 1 / 2) one_pos hf_lip
    refine ⟨f, Lf, A, φ, d, Q, 1 / 2, 1, hQ_ne, hQ_comp, hQ_conv, continuousOn_const, hφ_conv,
      hd_cont, hd_sc, fun u _ ↦ by dsimp only [d]; positivity, by norm_num, one_pos,
      convexOn_half_norm_sq, hf_lip, fun i ↦ sSup_inner_unitBall_eq_norm _, ?_, hrep⟩
    intro hbad
    have hmax : ∀ z u : Euc 2, ⟪A z, u⟫ - φ u - (1 : ℝ) * d u =
        ‖z‖ ^ 2 - (1 / 4 : ℝ) * ‖u - (2 : ℝ) • z‖ ^ 2 := fun z u ↦ by
      simp only [A, ContinuousLinearMap.id_apply, φ, d, sub_zero, one_mul]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two,
        real_inner_comm z u]
      ring
    have hismax : ∀ z : Euc 2,
        IsMaxOn (fun u ↦ ⟪A z, u⟫ - φ u - (1 : ℝ) * d u) Q ((2 : ℝ) • z) := fun z u _ ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [hmax z u, hmax z ((2 : ℝ) • z), sub_self, norm_zero]
      have hnn : 0 ≤ (1 / 4 : ℝ) * ‖u - (2 : ℝ) • z‖ ^ 2 := by positivity
      linarith
    have hadj : ∀ w : Euc 2, ContinuousLinearMap.adjoint A w = w := fun w ↦ by
      have h0 : ‖ContinuousLinearMap.adjoint A w - w‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
        simp [A]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    let x₁ : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ), 0]
    have hx1_norm : ‖x₁‖ = 1 / 4 := by
      have hsq : ‖x₁‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by rw [norm_sq_euc2]; simp [x₁]
      nlinarith [norm_nonneg x₁]
    have hx1_mem : (2 : ℝ) • x₁ ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two,
        hx1_norm]
      norm_num
    have hg0 : gradient (nesterovSmooth f A φ d Q 1) 0 = 0 := by
      have hg := hasGradientAt_nesterovSmooth hQ_ne hQ_comp continuousOn_const hφ_conv hd_cont
        hd_sc (by norm_num) one_pos (hasGradientAt_half_norm_sq 0).differentiableAt
        (by simp [Q] : (2 : ℝ) • (0 : Euc 2) ∈ Q) (hismax 0)
      rw [hg.gradient, hf_grad, smul_zero, hadj, add_zero]
    have hg1 : gradient (nesterovSmooth f A φ d Q 1) x₁ = (3 : ℝ) • x₁ := by
      have hg := hasGradientAt_nesterovSmooth hQ_ne hQ_comp continuousOn_const hφ_conv hd_cont
        hd_sc (by norm_num) one_pos (hasGradientAt_half_norm_sq x₁).differentiableAt
        hx1_mem (hismax x₁)
      rw [hg.gradient, hf_grad, hadj]; ext k; simp [PiLp.add_apply, PiLp.smul_apply]; ring
    let h : Euc (P.blockDim 0) := P.proj 0 x₁
    have hemb : P.embed 0 h = x₁ := by
      ext k; fin_cases k <;> simp [P, h, scalar_embed_apply, scalarCoord, x₁]; rfl
    have hnorm_h : ‖h‖ = 1 / 4 := by rw [← P.norm_embed 0 h, hemb, hx1_norm]
    have hineq := hbad.2.2 0 0 h (Set.mem_univ _) (Set.mem_univ _)
    dsimp only at hineq
    rw [zero_add, hemb, hg1, hg0, sub_zero, map_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), show P.proj 0 x₁ = h from rfl, hnorm_h,
      ContinuousLinearMap.id_apply, he0_single, norm_euc2_e0] at hineq
    simp only [Lf] at hineq
    norm_num at hineq
  · let P := BlockPartition.single 2
    let Lf : Fin 1 → ℝ := fun _ ↦ 1
    let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₁ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
    let A : Euc 2 →L[ℝ] Euc 2 := (innerSL ℝ e₁).smulRight e₀
    let φ : Euc 2 → ℝ := fun _ ↦ 0
    let d : Euc 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let Q : Set (Euc 2) := Metric.closedBall 0 1
    have hd_cont : ContinuousOn d Q := continuousOn_const.mul (continuous_norm.pow 2).continuousOn
    have hd_sc : StrongConvexOn Q 1 d := by
      rw [strongConvexOn_iff_convex, show (fun u : Euc 2 ↦ d u - ((1 : ℝ) / 2) * ‖u‖ ^ 2) =
        fun _ ↦ 0 by ext u; dsimp only [d]; ring]
      exact convexOn_const 0 hQ_conv
    have hf_lip : P.HasBlockLipschitzGradOn Set.univ f Lf := by
      refine ⟨fun _ ↦ zero_lt_one, fun x ↦ (hasGradientAt_half_norm_sq x).differentiableAt,
        fun i x h _ _ ↦ ?_⟩
      rw [hf_grad, hf_grad, add_sub_cancel_left, P.proj_embed_self]; simp [Lf]
    have hrep := hasBlockLipschitzGradOn_nesterovSmooth P A hQ_ne hQ_comp continuousOn_const
      hφ_conv hd_cont hd_sc one_pos one_pos hf_lip
    refine ⟨f, Lf, A, φ, d, Q, 1, 1, hQ_ne, hQ_comp, hQ_conv, continuousOn_const, hφ_conv,
      hd_cont, hd_sc, fun u _ ↦ by dsimp only [d]; positivity, one_pos, one_pos, rfl,
      convexOn_half_norm_sq, hf_lip, fun i ↦ sSup_inner_unitBall_eq_norm _, ?_, hrep⟩
    intro hbad
    have hmax : ∀ z u : Euc 2, ⟪A z, u⟫ - φ u - (1 : ℝ) * d u =
        (1 / 2 : ℝ) * ‖A z‖ ^ 2 - (1 / 2 : ℝ) * ‖u - A z‖ ^ 2 := fun z u ↦ by
      simp only [φ, d, sub_zero, one_mul]
      rw [norm_sub_sq_real, real_inner_comm (A z) u]; ring
    have hismax : ∀ z : Euc 2, IsMaxOn (fun u ↦ ⟪A z, u⟫ - φ u - (1 : ℝ) * d u) Q (A z) :=
      fun z u _ ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [hmax z u, hmax z (A z), sub_self, norm_zero]
        have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u - A z‖ ^ 2 := by positivity
        linarith
    have he1_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by rw [norm_sq_euc2]; simp [e₁]
      nlinarith [norm_nonneg e₁]
    have hAe1 : A e₁ = e₀ := by
      change ⟪e₁, e₁⟫ • e₀ = e₀
      rw [real_inner_self_eq_norm_sq, he1_norm]; simp
    have hAe0 : A e₀ = 0 := by
      change ⟪e₁, e₀⟫ • e₀ = 0
      rw [inner_euc2]; simp [e₀, e₁]
    have hadj_e0 : ContinuousLinearMap.adjoint A e₀ = e₁ := by
      have h0 : ‖ContinuousLinearMap.adjoint A e₀ - e₁‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
        have heq : ∀ x : Euc 2, ⟪e₀, A x⟫ = ⟪e₁, x⟫ := fun x ↦ by
          change ⟪e₀, ⟪e₁, x⟫ • e₀⟫ = ⟪e₁, x⟫
          rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_euc2_e0]; simp
        rw [heq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hg0 : gradient (nesterovSmooth f A φ d Q 1) 0 = 0 := by
      have hg := hasGradientAt_nesterovSmooth hQ_ne hQ_comp continuousOn_const hφ_conv hd_cont
        hd_sc one_pos one_pos (hasGradientAt_half_norm_sq 0).differentiableAt
        (by simp [Q, A] : A 0 ∈ Q) (hismax 0)
      rw [hg.gradient, hf_grad, map_zero, map_zero, add_zero]
    have hg1 : gradient (nesterovSmooth f A φ d Q 1) e₁ = (2 : ℝ) • e₁ := by
      have hg := hasGradientAt_nesterovSmooth hQ_ne hQ_comp continuousOn_const hφ_conv hd_cont
        hd_sc one_pos one_pos (hasGradientAt_half_norm_sq e₁).differentiableAt
        (by rw [hAe1]; simpa [Q, Metric.mem_closedBall, dist_zero_right] using norm_euc2_e0.le)
        (hismax e₁)
      rw [hg.gradient, hf_grad, hAe1, hadj_e0, two_smul]
    let h : Euc (P.blockDim 0) := P.proj 0 e₁
    have hemb : P.embed 0 h = e₁ := single_embed_eq h
    have hnorm_h : ‖h‖ = 1 := by rw [single_proj_norm, he1_norm]
    have hsingle0 : (EuclideanSpace.single ⟨(0 : Fin 1).1, Nat.lt_trans (0 : Fin 1).2 one_lt_two⟩
        (1 : ℝ)) = e₀ := he0_single
    have hineq := hbad.2.2 0 0 h (Set.mem_univ _) (Set.mem_univ _)
    dsimp only at hineq
    rw [zero_add, hemb, hg1, hg0, sub_zero, map_smul, norm_smul,
      Real.norm_of_nonneg zero_le_two, show P.proj 0 e₁ = h from rfl, hnorm_h,
      hsingle0, hAe0, norm_zero] at hineq
    simp only [Lf] at hineq
    norm_num at hineq

/-- Counterexample to the quartic composite relative smoothness constants in Subsection 5.3
(`Revision1-COAP.tex` L1820, L1824, L1840–1841): for
`F(x) = f(x) + (1/4) ‖E x‖^4 + (1/2) ‖A x - b‖_{ℓ_4}^4` with `f(z) = (1/2) ‖z‖^2` (`L_i(f) = 1`)
on `Euc 2` with `BlockPartition.scalar 2`, line 1841 fails both (1) with `E = 0, A = I_2`, and
`b = (10, 0)` due to factor `3` vs `6` on `‖A U_i‖^2 (‖b‖ + ‖A‖)^2`, and (2) with
`E = 10 I_2, A = 0, b = 0` due to the dropped exponent `2` on `‖E‖` in `3 ‖E U_i‖^2 ‖E‖`,
whereas `quarticComposite_isBlockRelSmooth_half` holds in both cases. -/
theorem erratum6_quartic_composite_const_counterexample :
    (∃ (f : Euc 2 → ℝ) (Lf : Fin 2 → ℝ) (E A : Euc 2 →L[ℝ] Euc 2) (b : Euc 2),
      let P := BlockPartition.scalar 2
      ConvexOn ℝ Set.univ f ∧ P.HasBlockLipschitzGradOn Set.univ f Lf ∧ E = 0 ∧
      ¬ P.IsBlockRelSmooth (quarticComposite f E A b (1 / 2)) Optimization.quarticKernel
        (fun i ↦ Lf i +
          3 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
          3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖) ∧
      P.IsBlockRelSmooth (quarticComposite f E A b (1 / 2)) Optimization.quarticKernel
        (fun i ↦ Lf i +
          6 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
          3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2)) ∧
    (∃ (f : Euc 2 → ℝ) (Lf : Fin 2 → ℝ) (E A : Euc 2 →L[ℝ] Euc 2) (b : Euc 2),
      let P := BlockPartition.scalar 2
      ConvexOn ℝ Set.univ f ∧ P.HasBlockLipschitzGradOn Set.univ f Lf ∧ A = 0 ∧ b = 0 ∧
      ¬ P.IsBlockRelSmooth (quarticComposite f E A b (1 / 2)) Optimization.quarticKernel
        (fun i ↦ Lf i +
          3 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
          3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖) ∧
      P.IsBlockRelSmooth (quarticComposite f E A b (1 / 2)) Optimization.quarticKernel
        (fun i ↦ Lf i +
          6 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
          3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2)) := by
  let P := BlockPartition.scalar 2
  let f : Euc 2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let Lf : Fin 2 → ℝ := fun _ ↦ 1
  have hf_lip : P.HasBlockLipschitzGradOn Set.univ f Lf := by
    refine ⟨fun _ ↦ zero_lt_one, fun z ↦ (hasGradientAt_half_norm_sq z).differentiableAt,
      fun i z h _ _ ↦ ?_⟩
    rw [(hasGradientAt_half_norm_sq _).gradient, (hasGradientAt_half_norm_sq z).gradient,
      add_sub_cancel_left, P.proj_embed_self]; simp [Lf]
  have hnsq_fd0 : HasFDerivAt (fun z : Euc 2 ↦ ‖z‖ ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hg : HasGradientAt (fun z : Euc 2 ↦ ‖z‖ ^ 2) 0 0 := by
      convert hasGradientAt_const_mul_euc 2 (hasGradientAt_half_norm_sq (0 : Euc 2)) using 1
      · ext z; ring
      · simp
    simpa [hasGradientAt_iff_hasFDerivAt] using hg
  have hφ_grad0 : gradient (Optimization.quarticKernel : Euc 2 → ℝ) 0 = 0 := by
    have hq_fn : (Optimization.quarticKernel : Euc 2 → ℝ) =
        fun z ↦ (1 / 4 : ℝ) * (‖z‖ ^ 2) ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z; rw [Optimization.quarticKernel_def]; ring
    have hfd : HasFDerivAt (Optimization.quarticKernel : Euc 2 → ℝ) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      rw [hq_fn]
      convert ((hnsq_fd0.pow 2).const_mul (1 / 4 : ℝ)).fun_add
        (hnsq_fd0.const_mul (1 / 2 : ℝ)) using 1
      simp
    exact (by simpa [hasGradientAt_iff_hasFDerivAt] using hfd :
      HasGradientAt (Optimization.quarticKernel : Euc 2 → ℝ) 0 0).gradient
  have hφ0 : Optimization.quarticKernel (0 : Euc 2) = 0 := by
    rw [Optimization.quarticKernel_def]; simp
  constructor
  · let A : Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.id ℝ (Euc 2)
    let b : Euc 2 := WithLp.toLp 2 ![(10 : ℝ), 0]
    let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₁ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hrep := quarticComposite_isBlockRelSmooth_half P hf_lip (0 : Euc 2 →L[ℝ] Euc 2) A b
    refine ⟨f, Lf, 0, A, b, convexOn_half_norm_sq, hf_lip, rfl, ?_, hrep⟩
    intro hrel
    let F := quarticComposite f (0 : Euc 2 →L[ℝ] Euc 2) A b (1 / 2)
    have hF_eq : ∀ z : Euc 2, F z = (1 / 2 : ℝ) * ‖z‖ ^ 2 +
        (1 / 2 : ℝ) * ((⟪e₀, z⟫ - 10) ^ 4 + ⟪e₁, z⟫ ^ 4) := fun z ↦ by
      dsimp only [F, f]; rw [quarticComposite_def]
      simp only [zero_apply, norm_zero, zero_pow (by decide : 4 ≠ 0),
        mul_zero, add_zero, A, ContinuousLinearMap.id_apply, Fin.sum_univ_two, PiLp.sub_apply]
      rw [inner_euc2, inner_euc2]; simp [e₀, e₁, b]
    have hF_grad0 : gradient F 0 = (-2000 : ℝ) • e₀ := by
      have h0 : HasFDerivAt (fun z : Euc 2 ↦ (⟪e₀, z⟫ - 10) ^ 4)
          (((-4000 : ℝ)) • innerSL ℝ e₀) 0 := by
        have hbase := (((innerSL ℝ e₀).hasFDerivAt (x := (0 : Euc 2))).sub_const (10 : ℝ)).pow 4
        convert hbase using 1
        · simp only [innerSL_apply_apply]
        · norm_num
      have h1 : HasFDerivAt (fun z : Euc 2 ↦ ⟪e₁, z⟫ ^ 4) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
        convert ((innerSL ℝ e₁).hasFDerivAt.pow 4) using 1
        · simp only [innerSL_apply_apply]
        · norm_num
      have hsum : HasGradientAt (fun z : Euc 2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 +
          (1 / 2 : ℝ) * ((⟪e₀, z⟫ - 10) ^ 4 + ⟪e₁, z⟫ ^ 4)) ((-2000 : ℝ) • e₀) 0 := by
        have hg := (hasGradientAt_half_norm_sq 0).hasFDerivAt.fun_add
          ((h0.fun_add h1).const_mul (1 / 2 : ℝ))
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hg using 1; ext v
        simp only [add_apply, zero_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
          innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, inner_zero_left,
          zero_add]
        ring
      exact (show F = _ from funext hF_eq) ▸ hsum.gradient
    let d : Euc (P.blockDim 0) := WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ))
    have hemb : P.embed 0 d = WithLp.toLp 2 ![(1 / 10 : ℝ), 0] := by
      ext k; fin_cases k <;> simp [P, scalar_embed_apply, scalarCoord, d]
    have hd_sq : ‖WithLp.toLp 2 ![(1 / 10 : ℝ), 0]‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [norm_sq_euc2]; simp
    have hd_e0 : ⟪e₀, WithLp.toLp 2 ![(1 / 10 : ℝ), 0]⟫ = 1 / 10 := by
      rw [inner_euc2]; simp [e₀]
    have hd_e1 : ⟪e₁, WithLp.toLp 2 ![(1 / 10 : ℝ), 0]⟫ = 0 := by
      rw [inner_euc2]; simp [e₁]
    have hF0 : F 0 = 5000 := by
      rw [hF_eq]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, inner_zero_right, zero_sub, zero_add]; norm_num
    have hFd : F (0 + P.embed 0 d) = 480298505 / 100000 := by
      rw [zero_add, hemb, hF_eq, hd_sq, hd_e0, hd_e1]; norm_num
    have hG : ⟪P.proj 0 (gradient F 0), d⟫ = -200 := by
      rw [← P.inner_embed_right, hF_grad0, hemb, inner_smul_left, RCLike.conj_to_real, hd_e0]
      norm_num
    have hbreg : P.coordBregman Optimization.quarticKernel 0 0 d = 201 / 40000 := by
      rw [P.coordBregman_def, zero_add, hemb, hφ0, hφ_grad0, map_zero, inner_zero_left, sub_zero,
        sub_zero, Optimization.quarticKernel_def,
        show ‖WithLp.toLp 2 ![(1 / 10 : ℝ), 0]‖ ^ 4 =
          (‖WithLp.toLp 2 ![(1 / 10 : ℝ), 0]‖ ^ 2) ^ 2 by ring, hd_sq]
      norm_num
    have hb_norm : ‖b‖ = 10 := by
      have hsq : ‖b‖ ^ 2 = 10 ^ 2 := by rw [norm_sq_euc2]; simp [b]
      nlinarith [norm_nonneg b]
    have hA_norm : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [A]
    have hAi_norm : ‖A.comp (P.embed 0).toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [A, P.norm_embed]
    have hL_le : Lf 0 + 3 * ‖A.comp (P.embed 0).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
        3 * ‖(0 : Euc 2 →L[ℝ] Euc 2).comp (P.embed 0).toContinuousLinearMap‖ ^ 2 *
          ‖(0 : Euc 2 →L[ℝ] Euc 2)‖ ≤ 364 := by
      have h1 : ‖A.comp (P.embed 0).toContinuousLinearMap‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hAi_norm 2
      have h2 : (‖b‖ + ‖A‖) ^ 2 ≤ (10 + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hprod := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      simp only [Lf, norm_zero, mul_zero, add_zero]
      linarith
    have hineq := hrel.2.2.2 0 0 d
    dsimp only at hineq
    change F (0 + P.embed 0 d) ≤ F 0 + ⟪P.proj 0 (gradient F 0), d⟫ +
      (Lf 0 + 3 * ‖A.comp (P.embed 0).toContinuousLinearMap‖ ^ 2 * (‖b‖ + ‖A‖) ^ 2 +
        3 * ‖(0 : Euc 2 →L[ℝ] Euc 2).comp (P.embed 0).toContinuousLinearMap‖ ^ 2 *
          ‖(0 : Euc 2 →L[ℝ] Euc 2)‖) * P.coordBregman Optimization.quarticKernel 0 0 d at hineq
    rw [hFd, hF0, hG, hbreg] at hineq
    nlinarith
  · let E : Euc 2 →L[ℝ] Euc 2 := (10 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)
    have hrep := quarticComposite_isBlockRelSmooth_half P hf_lip E (0 : Euc 2 →L[ℝ] Euc 2) 0
    refine ⟨f, Lf, E, 0, 0, convexOn_half_norm_sq, hf_lip, rfl, rfl, ?_, hrep⟩
    intro hrel
    let F := quarticComposite f E (0 : Euc 2 →L[ℝ] Euc 2) 0 (1 / 2)
    have hF_eq : ∀ z : Euc 2, F z = (1 / 2 : ℝ) * ‖z‖ ^ 2 + 2500 * (‖z‖ ^ 2) ^ 2 := fun z ↦ by
      dsimp only [F, f]; rw [quarticComposite_def]
      simp only [E, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), zero_apply,
        sub_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, add_zero]
      ring
    have hF_grad0 : gradient F 0 = 0 := by
      have hfd : HasFDerivAt F (0 : Euc 2 →L[ℝ] ℝ) 0 := by
        rw [show F = _ from funext hF_eq]
        convert (hnsq_fd0.const_mul (1 / 2 : ℝ)).fun_add
          ((hnsq_fd0.pow 2).const_mul 2500) using 1
        simp
      exact (by simpa [hasGradientAt_iff_hasFDerivAt] using hfd : HasGradientAt F 0 0).gradient
    let d : Euc (P.blockDim 0) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
    have hemb : P.embed 0 d = WithLp.toLp 2 ![(10 : ℝ), 0] := by
      ext k; fin_cases k <;> simp [P, scalar_embed_apply, scalarCoord, d]
    have hd_sq : ‖WithLp.toLp 2 ![(10 : ℝ), 0]‖ ^ 2 = 100 := by
      rw [norm_sq_euc2]; simp; norm_num
    have hF0 : F 0 = 0 := by rw [hF_eq]; simp
    have hFd : F (0 + P.embed 0 d) = 25000050 := by
      rw [zero_add, hemb, hF_eq, hd_sq]; norm_num
    have hG : ⟪P.proj 0 (gradient F 0), d⟫ = 0 := by
      rw [hF_grad0, map_zero, inner_zero_left]
    have hbreg : P.coordBregman Optimization.quarticKernel 0 0 d = 2550 := by
      rw [P.coordBregman_def, zero_add, hemb, hφ0, hφ_grad0, map_zero, inner_zero_left, sub_zero,
        sub_zero, Optimization.quarticKernel_def,
        show ‖WithLp.toLp 2 ![(10 : ℝ), 0]‖ ^ 4 =
          (‖WithLp.toLp 2 ![(10 : ℝ), 0]‖ ^ 2) ^ 2 by ring, hd_sq]
      norm_num
    have hE_norm : ‖E‖ ≤ 10 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      simp [E, norm_smul]
    have hEi_norm : ‖E.comp (P.embed 0).toContinuousLinearMap‖ ≤ 10 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
        simp [E, norm_smul, P.norm_embed]
    have hL_le : Lf 0 + 3 * ‖(0 : Euc 2 →L[ℝ] Euc 2).comp
          (P.embed 0).toContinuousLinearMap‖ ^ 2 * (‖(0 : Euc 2)‖ + ‖(0 : Euc 2 →L[ℝ] Euc 2)‖) ^ 2 +
        3 * ‖E.comp (P.embed 0).toContinuousLinearMap‖ ^ 2 * ‖E‖ ≤ 3001 := by
      have h1 : ‖E.comp (P.embed 0).toContinuousLinearMap‖ ^ 2 ≤ 10 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hEi_norm 2
      have hprod := mul_le_mul h1 hE_norm (norm_nonneg _) (by positivity)
      simp only [Lf, norm_zero, add_zero]
      linarith
    have hineq := hrel.2.2.2 0 0 d
    dsimp only at hineq
    change F (0 + P.embed 0 d) ≤ F 0 + ⟪P.proj 0 (gradient F 0), d⟫ +
      (Lf 0 + 3 * ‖(0 : Euc 2 →L[ℝ] Euc 2).comp (P.embed 0).toContinuousLinearMap‖ ^ 2 *
          (‖(0 : Euc 2)‖ + ‖(0 : Euc 2 →L[ℝ] Euc 2)‖) ^ 2 +
        3 * ‖E.comp (P.embed 0).toContinuousLinearMap‖ ^ 2 * ‖E‖) *
        P.coordBregman Optimization.quarticKernel 0 0 d at hineq
    rw [hFd, hF0, hG, hbreg] at hineq
    nlinarith

end Papers.arxiv_2401_04640
