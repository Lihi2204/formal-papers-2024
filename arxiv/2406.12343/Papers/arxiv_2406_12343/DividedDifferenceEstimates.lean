module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.DividedDifferenceBounds

/-!
# Superconvergence Preliminary Estimates and Operator-Norm Decay on `[0, 1]`

Building on `Papers.arxiv_2406_12343.DividedDifferenceBounds`, this module establishes the
double-remainder superconvergence estimates and operator-norm decay bounds for piecewise polynomial
collocation and modified collocation methods with Green's function type kernels on `[0, 1]`:

1. **First-derivative superconvergence (`r = 0`) and $(I - P_n) K (I - P_n) x$ bounds**:
   $\lVert (K (I - P_{n,0}) x)' \rVert_\infty \le 2 C_1 \lVert x \rVert_{2, \infty} h^2$ for
   $x \in C^2([0, 1])$, implying $\lVert (I - P_{n,0}) K (I - P_{n,0}) x \rVert_\infty = O(h^3)$
   at $r = 0$ alongside $\lVert (I - P_n) K (I - P_n) x \rVert_\infty = O(h^{2r+2})$ for $r \ge 1$.
2. **Iterated modified-collocation smoothing (`1 ≤ r`)**: uniform $O(h^{2r+3})$ decay of
   $\lVert K (I - P_n) K (I - P_n) x \rVert_\infty$ for $x \in C^{2r+1}([0, 1])$ and $r \ge 1$.
3. **Operator-norm $O(h)$ decay**: explicit $O(h)$ operator-norm bounds and convergence to zero for
   $(I - P_n) K$ and $K (I - P_n) K (I - P_n)$ across `L^∞([0, 1])` and `C([0, 1], ℝ)` forms.

## Main declarations

All declarations below belong to `namespace Papers.arxiv_2406_12343`:

* `confluentDivDiff_zero_bounds`, `cell_centered_nodalPoly_zero_integral_le`,
  `derivSupNormIcc_one_greenFredholmFromLpCLM_sub_piecewiseInterpProj_zero_le`,
  `norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_le`,
  `norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero_le`,
  `isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow`,
  `isBigO_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow`,
  `isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero`,
  `isBigO_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero`,
  `isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub`,
  `isBigO_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub`.
* `norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_le`,
  `exists_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_le`,
  `isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj`,
  `isBigO_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj`.
* `norm_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM_le`,
  `tendsto_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM`,
  `norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj_le`,
  `norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj_le`,
  `isBigO_norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj`,
  `isBigO_norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj`,
  `isBigO_norm_greenFredholmCLM_iterated_sub_piecewiseInterpProj`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`), Section 3:
  - `\label{p2}` (lines 661–693): double-remainder bounds for $(I - P_n) K (I - P_n) x$ ($r \ge 1$
    and $r = 0$, including the first-derivative $O(h^2)$ estimate for $(K (I - P_{n,0}) x)'$).
  - `\label{p3}` (lines 695–752): iterated smoothing bound $K (I - P_n) K (I - P_n) x = O(h^{2r+3})$
    for $r \ge 1$ and $x \in C^{2r+1}([0, 1])$.
  - `\label{Eq: 24}` (lines 807–821): operator-norm $O(h)$ decay of $(I - P_n) K$ and
    $K (I - P_n) K (I - P_n)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal Polynomial

namespace Papers.arxiv_2406_12343


private abbrev LpIcc01 : Type := Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))

private lemma sSup_abs_derivWithin_eq_derivSupNormIcc_one' (F : ℝ → ℝ) :
    sSup ((fun t ↦ |derivWithin F (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) =
      derivSupNormIcc 1 F := by
  rw [derivSupNormIcc_def]
  simp only [iteratedDerivWithin_one]

/-! ### 1. First-derivative superconvergence (`r = 0`) and bounds on $(I - P_n) K (I - P_n) x$ -/

private def greenFirstDerivGlue (κ₁ κ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ p.1 then partialDeriv2D 1 0 κ₁ lowerTriangle p
  else partialDeriv2D 1 0 κ₂ upperTriangle p

private lemma integrableOn_greenFirstDerivGlue_mul_lp {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (u : LpIcc01) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ greenFirstDerivGlue κ₁ κ₂ (s, t) * u t) (Set.Icc (0 : ℝ) 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * u t) +
        (∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * u t) =
      ∫ t in Set.Icc (0 : ℝ) 1, greenFirstDerivGlue κ₁ κ₂ (s, t) * u t := by
  have h1_int := integrableOn_partialDeriv2D_lower_mul hκ hα u hs
  have h2_int := integrableOn_partialDeriv2D_upper_mul hκ hα u hs
  have h1_eq : Set.EqOn (fun t ↦ greenFirstDerivGlue κ₁ κ₂ (s, t) * u t)
      (fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * u t) (Set.Icc (0 : ℝ) s) :=
    fun t ht ↦ by simp [greenFirstDerivGlue, ht.2]
  have h2_ae : (fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * u t)
      =ᵐ[volume.restrict (Set.Icc s 1)]
      fun t ↦ greenFirstDerivGlue κ₁ κ₂ (s, t) * u t := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hsing : ({s} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; simp
    filter_upwards [hsing] with t hne ht
    have hlt : s < t := lt_of_le_of_ne ht.1 (Ne.symm (by simpa using hne))
    simp [greenFirstDerivGlue, not_le.mpr hlt]
  have hg1 := h1_int.congr_fun h1_eq.symm measurableSet_Icc
  have hg2 := h2_int.congr_fun_ae h2_ae
  have hg_all : IntegrableOn (fun t ↦ greenFirstDerivGlue κ₁ κ₂ (s, t) * u t)
      (Set.Icc (0 : ℝ) 1) volume := by
    have hu_int := hg1.union hg2; rwa [Set.Icc_union_Icc_eq_Icc hs.1 hs.2] at hu_int
  refine ⟨hg_all, ?_⟩
  rw [split_setIntegral_Icc_left hs.1 hs.2 hg_all]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Icc h1_eq).symm
    (integral_congr_ae h2_ae)

/-- Bounds on single- and double-coalescence midpoint confluent divided differences of a
`C^2([0, 1])` function `x` by `cNormIcc 2 (Set.IccExtend zero_le_one x)`. -/
theorem confluentDivDiff_zero_bounds {n : ℕ} (j : Fin n) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one x)
        (List.ofFn (collocationNode n 0 j) ++ [w])| ≤
      cNormIcc 2 (Set.IccExtend zero_le_one x) ∧
    |confluentDivDiff (Set.Icc (0 : ℝ) 1) (Set.IccExtend zero_le_one x)
        (List.ofFn (collocationNode n 0 j) ++ [w, w])| ≤
      (1 / 2 : ℝ) * cNormIcc 2 (Set.IccExtend zero_le_one x) := by
  let xExt := Set.IccExtend zero_le_one x
  refine ⟨?_, ?_⟩
  · have hb := abs_confluentDivDiff_ofFn_append_singleton_le_of_contDiffOn zero_lt_one
      (collocationNode_mem_Icc n 0 j) (hx.of_le (by norm_num)) hw
    rw [← derivSupNormIcc_def 1 xExt] at hb
    calc |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
            (List.ofFn (collocationNode n 0 j) ++ [w])|
        ≤ ((2 * 0 + 1).factorial : ℝ)⁻¹ * derivSupNormIcc 1 xExt := hb
      _ = derivSupNormIcc 1 xExt := by norm_num [Nat.factorial]
      _ ≤ cNormIcc 2 xExt := derivSupNormIcc_le_cNormIcc (m := 2) (by omega) xExt
  · have hb := abs_confluentDivDiff_ofFn_append_pair_self_le_of_contDiffOn zero_lt_one
      (collocationNode_mem_Icc n 0 j) hx hw
    rw [← derivSupNormIcc_def 2 xExt] at hb
    calc |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
            (List.ofFn (collocationNode n 0 j) ++ [w, w])|
        ≤ ((2 * 0 + 2).factorial : ℝ)⁻¹ * derivSupNormIcc 2 xExt := hb
      _ = (1 / 2 : ℝ) * derivSupNormIcc 2 xExt := by norm_num [Nat.factorial]
      _ ≤ (1 / 2 : ℝ) * cNormIcc 2 xExt :=
          mul_le_mul_of_nonneg_left (derivSupNormIcc_le_cNormIcc (m := 2) le_rfl xExt)
            (by norm_num)

/-- Cell-centered nodal-orthogonality estimate: if `g` is continuous on `[t_j, t_{j+1}]` and
satisfies `|g t - g m_j| ≤ (3 / 2) * K * |t - m_j|`, then `‖∫_{t_j}^{t_{j+1}} g(t) Ψ_{j,0}(t) dt‖
≤ K * h^3`. -/
theorem cell_centered_nodalPoly_zero_integral_le {n : ℕ} (hn : 0 < n) (j : Fin n)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (uniformGridNode n j.val)
      (uniformGridNode n (j.val + 1))))
    {K : ℝ} (hK : 0 ≤ K)
    (hg_lip : ∀ t ∈ Set.Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)),
      |g t - g (uniformMidpoint n j)| ≤ (3 / 2 : ℝ) * K * |t - uniformMidpoint n j|) :
    ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
        g t * nodalPoly n 0 j t‖ ≤ K * (meshStep n) ^ 3 := by
  let a := uniformGridNode n j.val
  let b := uniformGridNode n (j.val + 1)
  let m := uniformMidpoint n j
  have hab : a ≤ b := (uniformGridNode_lt_succ hn j.val).le
  have hba : b - a = meshStep n := uniformGridNode_succ_sub hn j.val
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have hzero : ∫ t in a..b, g m * nodalPoly n 0 j t = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_nodalPoly_eq_zero, mul_zero]
  have hint1 : IntervalIntegrable (fun t ↦ g t * nodalPoly n 0 j t) volume a b :=
    (hg_cont.mul (continuous_nodalPoly n 0 j).continuousOn).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t ↦ g m * nodalPoly n 0 j t) volume a b :=
    (continuous_const.mul (continuous_nodalPoly n 0 j)).intervalIntegrable a b
  have hsub_int : (∫ t in a..b, g t * nodalPoly n 0 j t) =
      ∫ t in a..b, (g t - g m) * nodalPoly n 0 j t := by
    calc (∫ t in a..b, g t * nodalPoly n 0 j t)
        = (∫ t in a..b, g t * nodalPoly n 0 j t) - ∫ t in a..b, g m * nodalPoly n 0 j t := by
          rw [hzero, sub_zero]
      _ = ∫ t in a..b, (g t - g m) * nodalPoly n 0 j t := by
          rw [← intervalIntegral.integral_sub hint1 hint2]
          exact intervalIntegral.integral_congr fun t _ ↦ (sub_mul _ _ _).symm
  rw [hsub_int]
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖(g t - g m) * nodalPoly n 0 j t‖ ≤ K * (meshStep n) ^ 2 := fun t ht ↦ by
    rw [Set.uIoc_of_le hab] at ht
    have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    have htm_le : |t - m| ≤ meshStep n / 2 := by
      have hm_eq := uniformMidpoint_eq_add_half_meshStep n j
      exact abs_le.mpr ⟨by linarith [ht_ab.1], by linarith [ht_ab.2, hba]⟩
    have hgm_mesh : |g t - g m| ≤ K * meshStep n := by
      have h1 : |g t - g m| ≤ (3 / 2 : ℝ) * K * (meshStep n / 2) :=
        (hg_lip t ht_ab).trans (mul_le_mul_of_nonneg_left htm_le (by positivity))
      nlinarith [mul_nonneg hK hh]
    have hnod : |nodalPoly n 0 j t| ≤ meshStep n := by
      simpa using abs_nodalPoly_le n 0 j (mem_uniformSubinterval_iff.mpr ht_ab)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g t - g m| * |nodalPoly n 0 j t|
        ≤ (K * meshStep n) * meshStep n :=
          mul_le_mul hgm_mesh hnod (abs_nonneg _) (mul_nonneg hK hh)
      _ = K * (meshStep n) ^ 2 := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab), hba] at hint_le
  exact hint_le.trans_eq (by ring)

private lemma cell_deriv_integral_le_of_le_s {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hn : 0 < n) (j : Fin n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hbs : uniformGridNode n (j.val + 1) ≤ s) :
    ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
        greenFirstDerivGlue κ₁ κ₂ (s, t) *
          (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t‖ ≤
      greenConstC1 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) * (meshStep n) ^ 3 := by
  let a := uniformGridNode n j.val; let b := uniformGridNode n (j.val + 1)
  let m := uniformMidpoint n j; let xExt := Set.IccExtend zero_le_one x; let C := cNormIcc 2 xExt
  have hab : a ≤ b := (uniformGridNode_lt_succ hn j.val).le
  have hm_ab : m ∈ Set.Icc a b :=
    mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n j)
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n j
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  have hC : 0 ≤ C := cNormIcc_nonneg 2 xExt
  let D : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 j) ++ [t])
  let D' : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 j) ++ [t, t])
  let g : ℝ → ℝ := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * D t
  have hae_eq : (∫ t in a..b, greenFirstDerivGlue κ₁ κ₂ (s, t) *
        (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t) =
      ∫ t in a..b, g t * nodalPoly n 0 j t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
    refine integral_congr_ae ?_
    have hmem_ae : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
        t ∈ uniformSubinterval n j :=
      ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
    filter_upwards [ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := 0) j x, hmem_ae]
      with t ht hmem
    have hts : t ≤ s := (mem_uniformSubinterval_iff.mp hmem).2.trans hbs
    simp only [greenFirstDerivGlue, hts, ↓reduceIte, ht, g, D, xExt]; ring
  rw [hae_eq]
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 1 + 0 ≤ α)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun t (ht : t ∈ Set.Icc a b) ↦ ⟨(hsub_ab ht).1, ht.2.trans hbs, hs.2⟩).mul
    ((continuousOn_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 j) (collocationNode_mem_Icc n 0 j)
      (hx.of_le (by norm_num))).mono hsub_ab)
  refine cell_centered_nodalPoly_zero_integral_le hn j hg_cont (mul_nonneg hC1 hC) fun t ht_ab ↦ ?_
  refine (abs_sub_of_hasDerivWithinAt_Icc_le
    (g' := fun w ↦ partialDeriv2D 1 1 κ₁ lowerTriangle (s, w) * D w +
      partialDeriv2D 1 0 κ₁ lowerTriangle (s, w) * D' w)
    (M := (3 / 2 : ℝ) * (greenConstC1 κ₁ κ₂ * C))
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)).trans_eq (by ring)
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hm_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hm_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_0s : w ∈ Set.Icc (0 : ℝ) s := ⟨hw_Icc.1, hw_ab.2.trans hbs⟩
    have hsub_0s : Set.Icc (min t m) (max t m) ⊆ Set.Icc (0 : ℝ) s := fun z hz ↦
      ⟨(uniformGridNode_nonneg n j.val).trans ((le_min ht_ab.1 hm_ab.1).trans hz.1),
        (hz.2.trans (max_le ht_ab.2 hm_ab.2)).trans hbs⟩
    have hk := (hasDerivWithinAt_partialDeriv2D_lowerTriangle_snd hκ.1 (j := 1) (k := 0)
      (by omega : 1 + 0 + 1 ≤ α) hs hw_0s).mono hsub_0s
    have hd := (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 j) (collocationNode_mem_Icc n 0 j) hx hw_Icc).mono
        (hsub_0s.trans (Set.Icc_subset_Icc_right hs.2))
    exact hk.mul hd
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hm_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hm_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_lt : (s, w) ∈ lowerTriangle := ⟨hw_Icc.1, hw_ab.2.trans hbs, hs.2⟩
    obtain ⟨hd0, hd1⟩ := confluentDivDiff_zero_bounds j hx hw_Icc
    have hk11 := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
      (j := 1) (k := 1) (p := (s, w)) (by norm_num) (by norm_num) hα hw_lt
    have hk10 := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
      (j := 1) (k := 0) (p := (s, w)) (by norm_num) (by norm_num) (by omega) hw_lt
    calc |partialDeriv2D 1 1 κ₁ lowerTriangle (s, w) * D w +
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, w) * D' w|
        ≤ |partialDeriv2D 1 1 κ₁ lowerTriangle (s, w) * D w| +
            |partialDeriv2D 1 0 κ₁ lowerTriangle (s, w) * D' w| := abs_add_le _ _
      _ = |partialDeriv2D 1 1 κ₁ lowerTriangle (s, w)| * |D w| +
            |partialDeriv2D 1 0 κ₁ lowerTriangle (s, w)| * |D' w| := by rw [abs_mul, abs_mul]
      _ ≤ greenConstC1 κ₁ κ₂ * C + greenConstC1 κ₁ κ₂ * ((1 / 2 : ℝ) * C) :=
          add_le_add (mul_le_mul hk11 hd0 (abs_nonneg _) hC1)
            (mul_le_mul hk10 hd1 (abs_nonneg _) hC1)
      _ = (3 / 2 : ℝ) * (greenConstC1 κ₁ κ₂ * C) := by ring

private lemma cell_deriv_integral_le_of_s_le {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hn : 0 < n) (j : Fin n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hsa : s ≤ uniformGridNode n j.val) :
    ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
        greenFirstDerivGlue κ₁ κ₂ (s, t) *
          (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t‖ ≤
      greenConstC1 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) * (meshStep n) ^ 3 := by
  let a := uniformGridNode n j.val; let b := uniformGridNode n (j.val + 1)
  let m := uniformMidpoint n j; let xExt := Set.IccExtend zero_le_one x; let C := cNormIcc 2 xExt
  have hab : a ≤ b := (uniformGridNode_lt_succ hn j.val).le
  have hm_ab : m ∈ Set.Icc a b :=
    mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n j)
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n j
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  have hC : 0 ≤ C := cNormIcc_nonneg 2 xExt
  let D : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 j) ++ [t])
  let D' : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 j) ++ [t, t])
  let g : ℝ → ℝ := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * D t
  have hae_eq : (∫ t in a..b, greenFirstDerivGlue κ₁ κ₂ (s, t) *
        (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t) =
      ∫ t in a..b, g t * nodalPoly n 0 j t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
    refine integral_congr_ae ?_
    have hmem_ae : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
        t ∈ uniformSubinterval n j :=
      ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
    have hsing : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), t ≠ a :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := 0) j x, hmem_ae, hsing]
      with t ht hmem hne
    have hlt : s < t := hsa.trans_lt
      (lt_of_le_of_ne (mem_uniformSubinterval_iff.mp hmem).1 hne.symm)
    simp only [greenFirstDerivGlue, not_le.mpr hlt, ↓reduceIte, ht, g, D, xExt]; ring
  rw [hae_eq]
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 1 + 0 ≤ α)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun t (ht : t ∈ Set.Icc a b) ↦ ⟨hs.1, hsa.trans ht.1, (hsub_ab ht).2⟩).mul
    ((continuousOn_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 j) (collocationNode_mem_Icc n 0 j)
      (hx.of_le (by norm_num))).mono hsub_ab)
  refine cell_centered_nodalPoly_zero_integral_le hn j hg_cont (mul_nonneg hC1 hC) fun t ht_ab ↦ ?_
  refine (abs_sub_of_hasDerivWithinAt_Icc_le
    (g' := fun w ↦ partialDeriv2D 1 1 κ₂ upperTriangle (s, w) * D w +
      partialDeriv2D 1 0 κ₂ upperTriangle (s, w) * D' w)
    (M := (3 / 2 : ℝ) * (greenConstC1 κ₁ κ₂ * C))
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)).trans_eq (by ring)
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hm_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hm_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_s1 : w ∈ Set.Icc s 1 := ⟨hsa.trans hw_ab.1, hw_Icc.2⟩
    have hsub_s1 : Set.Icc (min t m) (max t m) ⊆ Set.Icc s 1 := fun z hz ↦
      ⟨hsa.trans ((le_min ht_ab.1 hm_ab.1).trans hz.1),
        (hsub_ab ⟨(le_min ht_ab.1 hm_ab.1).trans hz.1,
          hz.2.trans (max_le ht_ab.2 hm_ab.2)⟩).2⟩
    have hk := (hasDerivWithinAt_partialDeriv2D_upperTriangle_snd hκ.2.1 (j := 1) (k := 0)
      (by omega : 1 + 0 + 1 ≤ α) hs hw_s1).mono hsub_s1
    have hd := (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 j) (collocationNode_mem_Icc n 0 j) hx hw_Icc).mono
        (hsub_s1.trans (Set.Icc_subset_Icc_left hs.1))
    exact hk.mul hd
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hm_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hm_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_ut : (s, w) ∈ upperTriangle := ⟨hs.1, hsa.trans hw_ab.1, hw_Icc.2⟩
    obtain ⟨hd0, hd1⟩ := confluentDivDiff_zero_bounds j hx hw_Icc
    have hk11 := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
      (j := 1) (k := 1) (p := (s, w)) (by norm_num) (by norm_num) hα hw_ut
    have hk10 := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
      (j := 1) (k := 0) (p := (s, w)) (by norm_num) (by norm_num) (by omega) hw_ut
    calc |partialDeriv2D 1 1 κ₂ upperTriangle (s, w) * D w +
          partialDeriv2D 1 0 κ₂ upperTriangle (s, w) * D' w|
        ≤ |partialDeriv2D 1 1 κ₂ upperTriangle (s, w) * D w| +
            |partialDeriv2D 1 0 κ₂ upperTriangle (s, w) * D' w| := abs_add_le _ _
      _ = |partialDeriv2D 1 1 κ₂ upperTriangle (s, w)| * |D w| +
            |partialDeriv2D 1 0 κ₂ upperTriangle (s, w)| * |D' w| := by rw [abs_mul, abs_mul]
      _ ≤ greenConstC1 κ₁ κ₂ * C + greenConstC1 κ₁ κ₂ * ((1 / 2 : ℝ) * C) :=
          add_le_add (mul_le_mul hk11 hd0 (abs_nonneg _) hC1)
            (mul_le_mul hk10 hd1 (abs_nonneg _) hC1)
      _ = (3 / 2 : ℝ) * (greenConstC1 κ₁ κ₂ * C) := by ring

/-- **First-derivative superconvergence for midpoint piecewise-constant interpolation (`r = 0`):**
for any `C^α` Green kernel with `2 ≤ α`, any `0 < n`, and any `x ∈ C([0, 1], ℝ)` whose extension to
`ℝ` via `Set.IccExtend` belongs to $C^2([0, 1])$,
`‖(K (I - P_{n, 0}) x)'‖_∞ ≤ 2 * C₁ * ‖x‖_{2, ∞} * h^2`. -/
theorem derivSupNormIcc_one_greenFredholmFromLpCLM_sub_piecewiseInterpProj_zero_le {α n : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    derivSupNormIcc 1
        (Set.IccExtend zero_le_one
          (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
            (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)))) ≤
      2 * greenConstC1 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) * (meshStep n) ^ 2 := by
  let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
  let xExt := Set.IccExtend zero_le_one x
  let C := cNormIcc 2 xExt
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  have hC : 0 ≤ C := cNormIcc_nonneg 2 xExt
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  refine derivSupNormIcc_le_of_forall fun s hs ↦ ?_
  rw [iteratedDerivWithin_one, derivWithin_greenFredholmFromLpCLM hκ (by omega) u hs,
    ← Real.norm_eq_abs]
  obtain ⟨hint_glue, hglue_eq⟩ := integrableOn_greenFirstDerivGlue_mul_lp hκ (by omega) u hs
  rw [hglue_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_eq_sum_uniformGridNode hn
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint_glue)]
  let S_in := Finset.univ.filter fun j : Fin n ↦
    uniformGridNode n j.val < s ∧ s < uniformGridNode n (j.val + 1)
  let S_out := Finset.univ.filter fun j : Fin n ↦
    ¬ (uniformGridNode n j.val < s ∧ s < uniformGridNode n (j.val + 1))
  have hsplit : (∑ j : Fin n,
        ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenFirstDerivGlue κ₁ κ₂ (s, t) * u t) =
      (∑ j ∈ S_in, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenFirstDerivGlue κ₁ κ₂ (s, t) * u t) +
      (∑ j ∈ S_out, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenFirstDerivGlue κ₁ κ₂ (s, t) * u t) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hcard_in : S_in.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    have h₁ := (Finset.mem_filter.mp hj₁).2
    have h₂ := (Finset.mem_filter.mp hj₂).2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [monotone_uniformGridNode n (Nat.succ_le_of_lt hlt), h₁.2, h₂.1]
    · linarith [monotone_uniformGridNode n (Nat.succ_le_of_lt hgt), h₂.2, h₁.1]
  have hin_cell : ∀ j ∈ S_in,
      ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ ≤
        greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := fun j _ ↦ by
    let a := uniformGridNode n j.val
    let b := uniformGridNode n (j.val + 1)
    have hab : a ≤ b := (uniformGridNode_lt_succ hn j.val).le
    have hba : b - a = meshStep n := uniformGridNode_succ_sub hn j.val
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    have hvol : volume.real (Set.Icc a b) = meshStep n := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hba]
    have hae_bd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        ‖greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ ≤ greenConstC1 κ₁ κ₂ * C * meshStep n := by
      have hae_u := ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := 0) j x
      rw [uniformSubinterval_def] at hae_u
      filter_upwards [hae_u, ae_restrict_mem measurableSet_Icc] with t htu ht
      have ht_cell := mem_uniformSubinterval_iff.mpr ht
      have ht_Icc := uniformSubinterval_subset_Icc n j ht_cell
      have hk_bd : |greenFirstDerivGlue κ₁ κ₂ (s, t)| ≤ greenConstC1 κ₁ κ₂ := by
        dsimp [greenFirstDerivGlue]
        split_ifs with hts
        · exact abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
            (j := 1) (k := 0) (p := (s, t)) (by norm_num) (by norm_num) (by omega)
            ⟨ht_Icc.1, hts, hs.2⟩
        · exact abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
            (j := 1) (k := 0) (p := (s, t)) (by norm_num) (by norm_num) (by omega)
            ⟨hs.1, le_of_not_ge hts, ht_Icc.2⟩
      have hd_bd : |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
          (List.ofFn (collocationNode n 0 j) ++ [t])| ≤ C :=
        (confluentDivDiff_zero_bounds j hx ht_Icc).1
      have hnod : |nodalPoly n 0 j t| ≤ meshStep n := by simpa using abs_nodalPoly_le n 0 j ht_cell
      rw [htu, Real.norm_eq_abs, abs_mul, abs_mul]
      calc |greenFirstDerivGlue κ₁ κ₂ (s, t)| *
            (|nodalPoly n 0 j t| *
              |confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
                (List.ofFn (collocationNode n 0 j) ++ [t])|)
          ≤ greenConstC1 κ₁ κ₂ * (meshStep n * C) :=
            mul_le_mul hk_bd (mul_le_mul hnod hd_bd (abs_nonneg _) hh)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC1
        _ = greenConstC1 κ₁ κ₂ * C * meshStep n := by ring
    have hle := norm_setIntegral_le_of_norm_le_const_ae
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hae_bd
    rw [hvol] at hle
    exact hle.trans_eq (by ring)
  have hout_cell : ∀ j ∈ S_out,
      ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
          greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ ≤
        greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 3 := fun j hj ↦ by
    have hnot := (Finset.mem_filter.mp hj).2
    by_cases hsa : s ≤ uniformGridNode n j.val
    · exact cell_deriv_integral_le_of_s_le hκ hα hn j hx hs hsa
    · have hbs : uniformGridNode n (j.val + 1) ≤ s := by
        by_contra hlt
        exact hnot ⟨lt_of_not_ge hsa, lt_of_not_ge hlt⟩
      exact cell_deriv_integral_le_of_le_s hκ hα hn j hx hs hbs
  have hsum_in : ‖∑ j ∈ S_in, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
        greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ ≤
      greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := by
    calc ‖∑ j ∈ S_in, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
            greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖
        ≤ ∑ j ∈ S_in, ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
            greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S_in, greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 :=
          Finset.sum_le_sum hin_cell
      _ = (S_in.card : ℝ) * (greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_in)
            (mul_nonneg (mul_nonneg hC1 hC) (pow_nonneg hh 2))
      _ = greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := one_mul _
  have hsum_out : ‖∑ j ∈ S_out, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
        greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ ≤
      greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := by
    have hcard_out : S_out.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    calc ‖∑ j ∈ S_out, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
            greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖
        ≤ ∑ j ∈ S_out, ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
            greenFirstDerivGlue κ₁ κ₂ (s, t) * u t‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S_out, greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 3 :=
          Finset.sum_le_sum hout_cell
      _ = (S_out.card : ℝ) * (greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_out)
            (mul_nonneg (mul_nonneg hC1 hC) (pow_nonneg hh 3))
      _ = greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := by
          rw [pow_succ, meshStep_def]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]
  rw [hsplit]
  calc ‖(∑ j ∈ S_in, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
            greenFirstDerivGlue κ₁ κ₂ (s, t) * u t) +
          (∑ j ∈ S_out, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
            greenFirstDerivGlue κ₁ κ₂ (s, t) * u t)‖
      ≤ _ := norm_add_le _ _
    _ ≤ greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 +
          greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := add_le_add hsum_in hsum_out
    _ = 2 * greenConstC1 κ₁ κ₂ * C * (meshStep n) ^ 2 := by ring

/-- Explicit $O(h^{2r+2})$ bound on `‖(I - P_n) K_Lp (I - P_n) x‖_∞` for any `r : ℕ`, `1 ≤ α`,
`0 < n`, and `x ∈ C^{2r+2}([0, 1])`. -/
theorem norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_le {α n r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (continuousToLpInftyIcc x)))‖ ≤
      (1 + refLebesgueConst r) * (2 * greenConstC1 κ₁ κ₂) *
        cNormIcc (2 * r + 2) (Set.IccExtend zero_le_one x) * (meshStep n) ^ (2 * r + 2) := by
  let u := continuousToLpInftyIcc x - piecewiseInterpProj n r (continuousToLpInftyIcc x)
  let v := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u
  change ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge u -
      piecewiseInterpProj n r (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge u)‖ ≤ _
  rw [greenFredholmLpEndCLM_apply]
  have h1 : ‖continuousToLpInftyIcc v - piecewiseInterpProj n r (continuousToLpInftyIcc v)‖ ≤
      (1 + refLebesgueConst r) * ‖v‖ := by
    calc ‖continuousToLpInftyIcc v - piecewiseInterpProj n r (continuousToLpInftyIcc v)‖
        ≤ ‖continuousToLpInftyIcc v‖ + ‖piecewiseInterpProj n r (continuousToLpInftyIcc v)‖ :=
          norm_sub_le _ _
      _ ≤ ‖v‖ + refLebesgueConst r * ‖v‖ := by
          have hp := norm_piecewiseInterpProj_apply_le n r (continuousToLpInftyIcc v)
          rw [norm_continuousToLpInftyIcc] at hp ⊢
          exact add_le_add le_rfl hp
      _ = (1 + refLebesgueConst r) * ‖v‖ := by ring
  have hv_le := norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj_le hκ hα hn hx
  have h1r : 0 ≤ 1 + refLebesgueConst r := by linarith [refLebesgueConst_nonneg r]
  exact (h1.trans (mul_le_mul_of_nonneg_left hv_le h1r)).trans_eq (by ring)

/-- Explicit superconvergent $O(h^3)$ bound on `‖(I - P_{n, 0}) K_Lp (I - P_{n, 0}) x‖_∞` at
`r = 0` for `2 ≤ α`, `0 < n`, and `x ∈ C^2([0, 1])`. -/
theorem norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero_le {α n : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n 0)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n 0)
            (continuousToLpInftyIcc x)))‖ ≤
      2 * greenConstC1 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) * (meshStep n) ^ 3 := by
  let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
  let v := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge u
  change ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge u -
      piecewiseInterpProj n 0 (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge u)‖ ≤ _
  rw [greenFredholmLpEndCLM_apply]
  have hv_c1 : ContDiffOn ℝ 1 (Set.IccExtend zero_le_one v) (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_one_greenFredholmFromLpCLM hκ (by omega) u
  have hproj := norm_sub_piecewiseInterpProj_le_of_contDiffOn_one (r := 0) hn hv_c1
    (coeFn_continuousToLpInftyIcc v)
  rw [refLebesgueConst_zero, one_mul, sSup_abs_derivWithin_eq_derivSupNormIcc_one'] at hproj
  have hd := derivSupNormIcc_one_greenFredholmFromLpCLM_sub_piecewiseInterpProj_zero_le hκ hα hn hx
  exact (hproj.trans (mul_le_mul_of_nonneg_right hd (meshStep_nonneg n))).trans_eq (by ring)

/-- Asymptotic $O(h^{2r+2})$ norm bound on `(I - P_n) K_Lp (I - P_n) x` for `1 ≤ α` and
`x ∈ C^{2r+2}([0, 1])`. -/
theorem isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (continuousToLpInftyIcc x)))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) := by
  refine IsBigO.of_bound
    ((1 + refLebesgueConst r) * (2 * greenConstC1 κ₁ κ₂) *
      cNormIcc (2 * r + 2) (Set.IccExtend zero_le_one x)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) _)]
  exact norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_le hκ hα hn hx

/-- Banach-space $O(h^{2r+2})$ bound on `(I - P_n) K_Lp (I - P_n) x` in `L^∞([0, 1])`. -/
theorem isBigO_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (continuousToLpInftyIcc x)))) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) :=
  isBigO_norm_left.mp (isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow hκ hα hx)

/-- Asymptotic $O(h^3)$ norm bound on `(I - P_{n, 0}) K_Lp (I - P_{n, 0}) x` at `r = 0` for
`2 ≤ α` and `x ∈ C^2([0, 1])`. -/
theorem isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n 0)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n 0)
            (continuousToLpInftyIcc x)))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 3 := by
  refine IsBigO.of_bound
    (2 * greenConstC1 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) _)]
  exact norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero_le hκ hα hn hx

/-- Banach-space $O(h^3)$ bound on `(I - P_{n, 0}) K_Lp (I - P_{n, 0}) x` in `L^∞([0, 1])`. -/
theorem isBigO_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero {α : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n 0)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n 0)
            (continuousToLpInftyIcc x)))) =O[atTop]
      fun n ↦ (meshStep n) ^ 3 :=
  isBigO_norm_left.mp (isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero hκ hα hx)

/-- Unified asymptotic rate `O(h^{2r+2})` for `1 ≤ r` and `O(h^3)` for `r = 0` of
`‖(I - P_n) K_Lp (I - P_n) x‖_∞` when `2 ≤ α` and `x ∈ C^{2r+2}([0, 1])`. -/
theorem isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (continuousToLpInftyIcc x)))‖) =O[atTop]
      fun n ↦ if r = 0 then (meshStep n) ^ 3 else (meshStep n) ^ (2 * r + 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero hκ hα
      (by simpa using hx)
  · simpa [hr.ne'] using
      isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow hκ (by omega) hx

/-- Banach-space unified asymptotic rate `O(h^{2r+2})` (`1 ≤ r`) and `O(h^3)` (`r = 0`) of
`(I - P_n) K_Lp (I - P_n) x` in `L^∞([0, 1])`. -/
theorem isBigO_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (continuousToLpInftyIcc x)))) =O[atTop]
      fun n ↦ if r = 0 then (meshStep n) ^ 3 else (meshStep n) ^ (2 * r + 2) :=
  isBigO_norm_left.mp (isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub hκ hα hx)

/-! ### 2. Iterated modified-collocation smoothing (`1 ≤ r`) and operator-norm $O(h)$ decay -/

/-- Explicit $O(h^{2r+3})$ bound on `‖K (I - P_n) K (I - P_n) x‖_∞` for `2 ≤ α`, `1 ≤ r`,
`0 < n`, and `x ∈ C^{2r+1}([0, 1])`. -/
theorem norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_le {α n r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hn : 0 < n) (hr : 1 ≤ r)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n r)
              (continuousToLpInftyIcc x))))‖ ≤
      greenConstC1 κ₁ κ₂ * (greenDivDiffConstOne κ₁ κ₂ r + greenDivDiffConstTwo κ₁ κ₂ r) *
        ((2 * r + 1).factorial : ℝ)⁻¹ *
        derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ (2 * r + 3) := by
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) := x - piecewiseInterpContinuous n r hn hr x
  have he_lp :
      (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r) (continuousToLpInftyIcc x) =
        continuousToLpInftyIcc e := by
    change continuousToLpInftyIcc x - piecewiseInterpProj n r (continuousToLpInftyIcc x) = _
    rw [piecewiseInterpProj_continuousToLpInftyIcc hn hr x, ← map_sub]
  have he_norm : ‖e‖ ≤ ((2 * r + 1).factorial : ℝ)⁻¹ *
      derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ (2 * r + 1) := by
    rw [← norm_continuousToLpInftyIcc e, ← he_lp]
    have hb := norm_sub_piecewiseInterpProj_le_of_contDiffOn (r := r) hn hx
      (coeFn_continuousToLpInftyIcc x)
    rwa [← derivSupNormIcc_def (2 * r + 1) (Set.IccExtend zero_le_one x)] at hb
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := greenFredholmCLM κ₁ κ₂ hκ.of_ge e
  have hw_lp : greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge (continuousToLpInftyIcc e) =
      continuousToLpInftyIcc w := by
    rw [greenFredholmLpEndCLM_apply]
    change continuousToLpInftyIcc (greenFredholmCLM κ₁ κ₂ hκ.of_ge e) = continuousToLpInftyIcc w
    rfl
  rw [he_lp, hw_lp]
  change ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
      (continuousToLpInftyIcc w - piecewiseInterpProj n r (continuousToLpInftyIcc w))‖ ≤ _
  have hw_c2 : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one w) (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_two_greenFredholmCLM hκ hα e
  have hh_pos : 0 < meshStep n := meshStep_pos hn
  have hB₀ : 0 ≤ greenDivDiffConstOne κ₁ κ₂ r * ‖e‖ * ((meshStep n) ^ (2 * r))⁻¹ :=
    mul_nonneg (mul_nonneg (greenDivDiffConstOne_nonneg κ₁ κ₂ r) (norm_nonneg e)) (by positivity)
  have hB₁ : 0 ≤ greenDivDiffConstTwo κ₁ κ₂ r * ‖e‖ * ((meshStep n) ^ (2 * r))⁻¹ :=
    mul_nonneg (mul_nonneg (greenDivDiffConstTwo_nonneg κ₁ κ₂ r) (norm_nonneg e)) (by positivity)
  have hmvt := norm_greenFredholmFromLpCLM_sub_le_of_confluentDivDiff
    hκ (by omega) hn hw_c2 hB₀ hB₁
    (fun j t ht ↦ abs_confluentDivDiff_greenFredholmCLM_singleton_le hκ (by omega) n r j e
      (uniformSubinterval_subset_Icc n j ht))
    (fun j t ht ↦ abs_confluentDivDiff_greenFredholmCLM_pair_self_le hκ hα n r j e
      (uniformSubinterval_subset_Icc n j ht))
  have hpow_ne : (meshStep n) ^ (2 * r) ≠ 0 := (pow_pos hh_pos _).ne'
  have hsimp : greenConstC1 κ₁ κ₂ *
        (greenDivDiffConstOne κ₁ κ₂ r * ‖e‖ * ((meshStep n) ^ (2 * r))⁻¹ +
          greenDivDiffConstTwo κ₁ κ₂ r * ‖e‖ * ((meshStep n) ^ (2 * r))⁻¹) *
        (meshStep n) ^ (2 * r + 2) =
      greenConstC1 κ₁ κ₂ * (greenDivDiffConstOne κ₁ κ₂ r + greenDivDiffConstTwo κ₁ κ₂ r) *
        ‖e‖ * (meshStep n) ^ 2 := by
    rw [pow_add (meshStep n) (2 * r) 2]
    field_simp [hpow_ne]
  rw [hsimp] at hmvt
  have hK_nn : 0 ≤ greenConstC1 κ₁ κ₂ *
      (greenDivDiffConstOne κ₁ κ₂ r + greenDivDiffConstTwo κ₁ κ₂ r) :=
    mul_nonneg (greenConstC1_nonneg κ₁ κ₂)
      (add_nonneg (greenDivDiffConstOne_nonneg κ₁ κ₂ r) (greenDivDiffConstTwo_nonneg κ₁ κ₂ r))
  calc ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
          (continuousToLpInftyIcc w - piecewiseInterpProj n r (continuousToLpInftyIcc w))‖
      ≤ greenConstC1 κ₁ κ₂ * (greenDivDiffConstOne κ₁ κ₂ r + greenDivDiffConstTwo κ₁ κ₂ r) *
          (((2 * r + 1).factorial : ℝ)⁻¹ *
            derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one x) *
            (meshStep n) ^ (2 * r + 1)) * (meshStep n) ^ 2 :=
        hmvt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_norm hK_nn)
          (sq_nonneg _))
    _ = greenConstC1 κ₁ κ₂ * (greenDivDiffConstOne κ₁ κ₂ r + greenDivDiffConstTwo κ₁ κ₂ r) *
          ((2 * r + 1).factorial : ℝ)⁻¹ *
          derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one x) *
          (meshStep n) ^ (2 * r + 3) := by
        rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, pow_add]
        ring

/-- Existential $O(h^{2r+3})$ superconvergence estimate for `‖K (I - P_n) K (I - P_n) x‖_∞` when
`2 ≤ α`, `1 ≤ r`, and `x ∈ C^{2r+1}([0, 1])`. -/
theorem exists_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_le {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hr : 1 ≤ r)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n →
      ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                  piecewiseInterpProj n r)
                (continuousToLpInftyIcc x))))‖ ≤
        C * derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one x) *
          (meshStep n) ^ (2 * r + 3) := by
  refine ⟨greenConstC1 κ₁ κ₂ * (greenDivDiffConstOne κ₁ κ₂ r + greenDivDiffConstTwo κ₁ κ₂ r) *
      ((2 * r + 1).factorial : ℝ)⁻¹,
    mul_nonneg
      (mul_nonneg (greenConstC1_nonneg κ₁ κ₂)
        (add_nonneg (greenDivDiffConstOne_nonneg κ₁ κ₂ r) (greenDivDiffConstTwo_nonneg κ₁ κ₂ r)))
      (by positivity), fun n hn ↦ ?_⟩
  exact norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_le hκ hα hn hr hx

/-- Asymptotic $O(h^{2r+3})$ bound on `‖K (I - P_n) K (I - P_n) x‖_∞` as `n → ∞` for `2 ≤ α`,
`1 ≤ r`, and `x ∈ C^{2r+1}([0, 1])`. -/
theorem isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hr : 1 ≤ r)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n r)
              (continuousToLpInftyIcc x))))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 3) := by
  obtain ⟨C, _, hC⟩ :=
    exists_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_le hκ hα hr hx
  refine IsBigO.of_bound (C * derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one x)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) _)]
  exact hC n hn

/-- Banach-space $O(h^{2r+3})$ bound on `K (I - P_n) K (I - P_n) x` in `C([0, 1], ℝ)` for `2 ≤ α`,
`1 ≤ r`, and `x ∈ C^{2r+1}([0, 1])`. -/
theorem isBigO_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hr : 1 ≤ r)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n r)
              (continuousToLpInftyIcc x))))) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 3) :=
  isBigO_norm_left.mp
    (isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj hκ hα hr hx)

private lemma norm_greenFredholmFromLpCLM_le_greenConstC1 {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) :
    ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge‖ ≤ greenConstC1 κ₁ κ₂ := by
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  refine ContinuousLinearMap.opNorm_le_bound _ hC1 fun y ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hC1 (norm_nonneg y))).mpr fun s ↦ ?_
  rw [greenFredholmFromLpCLM_apply_eq_split hκ.of_ge y s.2]
  have h1 := norm_setIntegral_Icc_le_of_ae_lp_le s.2.1 le_rfl s.2.2 y
    (f := fun t ↦ κ₁ (s.1, t)) (fun t ht ↦ by
      have hk := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
        (j := 0) (k := 0) (p := (s.1, t)) (by norm_num) (by norm_num) (Nat.zero_le α)
        ⟨ht.1, ht.2, s.2.2⟩
      rwa [partialDeriv2D_zero_zero] at hk) hC1
  have h2 := norm_setIntegral_Icc_le_of_ae_lp_le s.2.2 s.2.1 le_rfl y
    (f := fun t ↦ κ₂ (s.1, t)) (fun t ht ↦ by
      have hk := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
        (j := 0) (k := 0) (p := (s.1, t)) (by norm_num) (by norm_num) (Nat.zero_le α)
        ⟨s.2.1, ht.1, ht.2⟩
      rwa [partialDeriv2D_zero_zero] at hk) hC1
  rw [sub_zero] at h1
  calc ‖(∫ t in Set.Icc (0 : ℝ) s.1, κ₁ (s.1, t) * y t) +
          ∫ t in Set.Icc s.1 1, κ₂ (s.1, t) * y t‖
      ≤ _ := norm_add_le _ _
    _ ≤ (greenConstC1 κ₁ κ₂ * ‖y‖) * s.1 + (greenConstC1 κ₁ κ₂ * ‖y‖) * (1 - s.1) :=
        add_le_add h1 h2
    _ = greenConstC1 κ₁ κ₂ * ‖y‖ := by ring

/-- Explicit operator-norm bound `‖(I - P_n) K_Lp‖ ≤ Λ_r * C₁ * h` for `1 ≤ α`, any `r : ℕ`, and
`1 ≤ n`. -/
theorem norm_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM_le {α n r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (hn : 1 ≤ n) :
    ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r).comp
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge)‖ ≤
      refLebesgueConst r * greenConstC1 κ₁ κ₂ * meshStep n := by
  have hbnd_nn : 0 ≤ refLebesgueConst r * greenConstC1 κ₁ κ₂ * meshStep n :=
    mul_nonneg (mul_nonneg (refLebesgueConst_nonneg r) (greenConstC1_nonneg κ₁ κ₂))
      (meshStep_nonneg n)
  refine ContinuousLinearMap.opNorm_le_bound _ hbnd_nn fun y ↦ ?_
  let g := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y
  change ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge y -
      piecewiseInterpProj n r (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge y)‖ ≤ _
  rw [greenFredholmLpEndCLM_apply]
  have hg_c1 : ContDiffOn ℝ 1 (Set.IccExtend zero_le_one g) (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_one_greenFredholmFromLpCLM hκ hα y
  have hproj := norm_sub_piecewiseInterpProj_le_of_contDiffOn_one (r := r) hn hg_c1
    (coeFn_continuousToLpInftyIcc g)
  rw [sSup_abs_derivWithin_eq_derivSupNormIcc_one'] at hproj
  have hd := derivSupNormIcc_one_greenFredholmFromLpCLM_le hκ hα y
  calc ‖continuousToLpInftyIcc g - piecewiseInterpProj n r (continuousToLpInftyIcc g)‖
      ≤ refLebesgueConst r * (greenConstC1 κ₁ κ₂ * ‖y‖) * meshStep n :=
        hproj.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (refLebesgueConst_nonneg r)) (meshStep_nonneg n))
    _ = refLebesgueConst r * greenConstC1 κ₁ κ₂ * meshStep n * ‖y‖ := by ring

/-- Operator-norm convergence `(I - P_n) ∘ K_Lp → 0` as `n → ∞` for any `C^α` Green kernel with
`1 ≤ α` and any `r : ℕ`. -/
theorem tendsto_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) :
    Tendsto (fun n ↦
      (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r).comp
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun n ↦ refLebesgueConst r * greenConstC1 κ₁ κ₂ * meshStep n)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact norm_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM_le hκ hα hn
  · simpa using tendsto_meshStep_atTop.const_mul (refLebesgueConst r * greenConstC1 κ₁ κ₂)

/-- Explicit operator-norm $O(h)$ bound on `K (I - P_n) K_Lp (I - P_n)` (`L^∞ → C([0, 1], ℝ)`)
for `1 ≤ α`, any `r : ℕ`, and `1 ≤ n`. -/
theorem norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj_le {α n r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (hn : 1 ≤ n) :
    ‖(greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)))‖ ≤
      (greenConstC1 κ₁ κ₂) ^ 2 * refLebesgueConst r * (1 + refLebesgueConst r) * meshStep n := by
  let A := greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
  let B := (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
    (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge)
  let D := ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r
  have hassoc : A.comp ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
      ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp D)) = A.comp (B.comp D) := rfl
  rw [hassoc]
  have hA : ‖A‖ ≤ greenConstC1 κ₁ κ₂ := norm_greenFredholmFromLpCLM_le_greenConstC1 hκ
  have hB : ‖B‖ ≤ refLebesgueConst r * greenConstC1 κ₁ κ₂ * meshStep n :=
    norm_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM_le hκ hα hn
  have hD : ‖D‖ ≤ 1 + refLebesgueConst r := by
    calc ‖D‖ ≤ ‖ContinuousLinearMap.id ℝ LpIcc01‖ + ‖piecewiseInterpProj n r‖ := norm_sub_le _ _
      _ ≤ 1 + refLebesgueConst r :=
          add_le_add ContinuousLinearMap.norm_id_le (norm_piecewiseInterpProj_le n r)
  have hBD : ‖B.comp D‖ ≤
      refLebesgueConst r * greenConstC1 κ₁ κ₂ * meshStep n * (1 + refLebesgueConst r) :=
    (B.opNorm_comp_le D).trans
      (mul_le_mul hB hD (norm_nonneg D)
        (mul_nonneg (mul_nonneg (refLebesgueConst_nonneg r) (greenConstC1_nonneg κ₁ κ₂))
          (meshStep_nonneg n)))
  exact (A.opNorm_comp_le (B.comp D)).trans
    ((mul_le_mul hA hBD (norm_nonneg _) (greenConstC1_nonneg κ₁ κ₂)).trans_eq (by ring))

/-- Asymptotic $O(h)$ operator-norm decay of `K (I - P_n) K_Lp (I - P_n)` with codomain
`C([0, 1], ℝ)` for `1 ≤ α` and any `r : ℕ`. -/
theorem isBigO_norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) :
    (fun n ↦ ‖(greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)))‖) =O[atTop]
      meshStep := by
  refine IsBigO.of_bound
    ((greenConstC1 κ₁ κ₂) ^ 2 * refLebesgueConst r * (1 + refLebesgueConst r)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (meshStep_nonneg n)]
  exact norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj_le hκ hα hn

/-- Explicit operator-norm $O(h)$ bound on the $L^\infty([0, 1])$-endomorphism
`K_Lp (I - P_n) K_Lp (I - P_n)` for `1 ≤ α`, any `r : ℕ`, and `1 ≤ n`. -/
theorem norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj_le {α n r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (hn : 1 ≤ n) :
    ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)))‖ ≤
      (greenConstC1 κ₁ κ₂) ^ 2 * refLebesgueConst r * (1 + refLebesgueConst r) * meshStep n := by
  let L := (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge).comp
    ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
      ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)))
  have hle : ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
      ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
        ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
          (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)))‖ ≤ ‖L‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, greenFredholmLpEndCLM_apply, norm_continuousToLpInftyIcc]
    exact L.le_opNorm y
  exact hle.trans (norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj_le hκ hα hn)

/-- Asymptotic $O(h)$ operator-norm decay of the $L^\infty([0, 1])$-endomorphism
`K_Lp (I - P_n) K_Lp (I - P_n)` for `1 ≤ α` and any `r : ℕ`. -/
theorem isBigO_norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) :
    (fun n ↦ ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)))‖) =O[atTop]
      meshStep := by
  refine IsBigO.of_bound
    ((greenConstC1 κ₁ κ₂) ^ 2 * refLebesgueConst r * (1 + refLebesgueConst r)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (meshStep_nonneg n)]
  exact norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj_le hκ hα hn

/-- Asymptotic $O(h)$ operator-norm decay of the `C([0, 1], ℝ)`-endomorphism form of
`K (I - P_n) K (I - P_n)` for `1 ≤ α` and any `r : ℕ`. -/
theorem isBigO_norm_greenFredholmCLM_iterated_sub_piecewiseInterpProj {α r : ℕ}
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) :
    (fun n ↦ ‖((greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
            piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)))).comp
        continuousToLpInftyIcc.toContinuousLinearMap‖) =O[atTop]
      meshStep := by
  refine IsBigO.of_bound
    ((greenConstC1 κ₁ κ₂) ^ 2 * refLebesgueConst r * (1 + refLebesgueConst r)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (meshStep_nonneg n)]
  let L := (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge).comp
    ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
      ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)))
  have hle : ‖L.comp continuousToLpInftyIcc.toContinuousLinearMap‖ ≤ ‖L‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
    simpa [norm_continuousToLpInftyIcc] using L.le_opNorm (continuousToLpInftyIcc x)
  exact hle.trans (norm_greenFredholmFromLpCLM_comp_iterated_sub_piecewiseInterpProj_le hκ hα hn)

end Papers.arxiv_2406_12343
