module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ConvexAlgebraic
public import Papers.arxiv_2408_14446.MaximizerSmallR
public import TauCeti.Data.Matrix.Scaling.Components

/-!
# Section 4.3–4.4: `r = 0` Sinkhorn Maximizer, IPF Convergence, and `r → 0` Algebraic Limit

This module formalizes in Lean with standard axioms Sections 4.3 and 4.4 (`6v_perm4.tex:920-1039`)
of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Theorem 4.10 (`theorem_r_0`, `eq_g_constant`, `eq_stochasticity_condition_1`,
   `eq_stochasticity_condition_2`, `6v_perm4.tex:923-939`)**: for any non-degenerate datum
   `(x, y, I)` (not necessarily convex), there exist positive vectors `λ, μ` solving the marginal
   scaling system, the piecewise-constant block height function with cell masses `I_{uv} λ_u μ_v` is
   the strict unique maximizer of `permutonEnergy 0` on `restrictedHeightSet x y I`, the cell-mass
   matrix is unique, and `(λ, μ)` is unique up to component-wise positive scalars on `supportGraph`
   (a single scalar `(c λ, c⁻¹ μ)` when `I` is connected).
2. **Sinkhorn–Knopp / iterative proportional fitting convergence (`sinkhornLam`, `sinkhornMu`,
   `tendsto_sinkhornLam_sinkhornMu`, `6v_perm4.tex:943-955`)**: starting from `μ^{[0]} = (1, …, 1)`,
   the alternating row/column scaling iterates are strictly positive for all `n ≥ 1` and converge as
   `n → ∞` to positive vectors `(λ^∞, μ^∞)` solving `eq_stochasticity_condition_1` and
   `eq_stochasticity_condition_2` (`[Idel 2016, Theorem 4.1]`).
3. **Lemma 4.11 (`lemma_r_to_0`, `6v_perm4.tex:969-983`) & Remark 4.12 (`remark_trigonometric_poly`,
   `eq_poly_1_tr`, `eq_poly_2_tr`, `6v_perm4.tex:1028-1038`)**: rescaled `φ(x_u) = 1 / (r χ(x_u))`
   limit sending `eq_poly_1`, `eq_poly_2` to `eq_stochasticity_condition_1`,
   `eq_stochasticity_condition_2` as `r → 0`, plus the unit-circle cosine cross-ratio
   reparametrization and its `r → 0⁺` Taylor limit.

## Main declarations

* `Papers.arxiv_2408_14446.IsSinkhornScalingSolution`,
  `Papers.arxiv_2408_14446.theorem_r_0`,
  `Papers.arxiv_2408_14446.sinkhorn_matrix_unique`,
  `Papers.arxiv_2408_14446.sinkhorn_factors_unique_connected`: Theorem 4.10 and uniqueness.
* `Papers.arxiv_2408_14446.sinkhornLamStep`, `Papers.arxiv_2408_14446.sinkhornMuStep`,
  `Papers.arxiv_2408_14446.sinkhornLam`, `Papers.arxiv_2408_14446.sinkhornMu`,
  `Papers.arxiv_2408_14446.tendsto_sinkhornLam_sinkhornMu`: Sinkhorn–Knopp / IPF algorithm and
  convergence.
* `Papers.arxiv_2408_14446.chiToPhi`, `Papers.arxiv_2408_14446.lemma_r_to_0_crossRatio`,
  `Papers.arxiv_2408_14446.lemma_r_to_0`: Lemma 4.11.
* `Papers.arxiv_2408_14446.trigCrossRatio`,
  `Papers.arxiv_2408_14446.remark_trigonometric_poly`,
  `Papers.arxiv_2408_14446.tendsto_trigCrossRatio_log`: Remark 4.12.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `\label{Theorem_r_0}`,
  `\label{eq_stochasticity_condition_2}` (`6v_perm4.tex:923-955`): `theorem_r_0`,
  `tendsto_sinkhornLam_sinkhornMu`.
* `\label{Lemma_r_to_0}` (`6v_perm4.tex:969-983`): `lemma_r_to_0_crossRatio`, `lemma_r_to_0`.
* `\label{eq_poly_1_tr}`, `\label{eq_poly_2_tr}` (`6v_perm4.tex:1028-1038`):
  `remark_trigonometric_poly`, `tendsto_trigCrossRatio_log`.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal OnePoint

namespace Papers.arxiv_2408_14446

private lemma indicatorMatrix_of_eq_false {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    {u : Fin k} {v : Fin l} (h : I u v = false) : indicatorMatrix I u v = 0 := by
  rw [indicatorMatrix_apply, h]; simp

private lemma indicatorMatrix_of_eq_true {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    {u : Fin k} {v : Fin l} (h : I u v = true) : indicatorMatrix I u v = 1 := by
  rw [indicatorMatrix_apply, h]; simp

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert k s hk ih =>
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Tendsto (fun x ↦ f k x + ∑ i ∈ s, f i x) l (𝓝 (a k + ∑ i ∈ s, a i)) :=
      h1.add h2
    simpa only [Finset.sum_insert hk] using hadd

private lemma eventually_finset_all {α ι : Type*} {l : Filter α} (s : Finset ι)
    {p : ι → α → Prop} (hp : ∀ i ∈ s, ∀ᶠ x in l, p i x) :
    ∀ᶠ x in l, ∀ i ∈ s, p i x := by
  classical
  induction s using Finset.induction with
  | empty => exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | insert k s hk ih =>
    filter_upwards [hp k (Finset.mem_insert_self k s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with x hkx hsx i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hkx
    · exact hsx i his

/-! ### 1. Theorem 4.10 (`r = 0` Variational Maximizer and Uniqueness) -/

/-- Predicate that `(lam, mu)` is a positive solution to the `r = 0` marginal scaling equations
`eq_stochasticity_condition_1` and `eq_stochasticity_condition_2` (`6v_perm4.tex:929-934`). -/
def IsSinkhornScalingSolution {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (lam : Fin k → ℝ) (mu : Fin l → ℝ) : Prop :=
  (∀ u, 0 < lam u) ∧ (∀ v, 0 < mu v) ∧
  (∀ u, ∑ v, indicatorMatrix I u v * lam u * mu v = x.step u) ∧
  (∀ v, ∑ u, indicatorMatrix I u v * lam u * mu v = y.step v)

/-- Existence of positive Sinkhorn scaling factors is equivalent to `IsNonDegenerate x y I`
(`6v_perm4.tex:422-426, 929-934`). -/
theorem exists_isSinkhornScalingSolution_iff {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) :
    (∃ lam mu, IsSinkhornScalingSolution x y I lam mu) ↔ IsNonDegenerate x y I := by
  rw [isNonDegenerate_iff_exists_sinkhorn_scaling]
  refine ⟨fun ⟨lam, mu, h1, h2, h3, h4⟩ ↦ ⟨lam, mu, h1, h2,
      fun u ↦ by simpa only [mul_comm (lam u) (indicatorMatrix I u _)] using h3 u,
      fun v ↦ by simpa only [mul_comm (lam _) (indicatorMatrix I _ v)] using h4 v⟩,
    fun ⟨lam, mu, h1, h2, h3, h4⟩ ↦ ⟨lam, mu, h1, h2,
      fun u ↦ by simpa only [mul_comm (indicatorMatrix I u _) (lam u)] using h3 u,
      fun v ↦ by simpa only [mul_comm (indicatorMatrix I _ v) (lam _)] using h4 v⟩⟩

/-- Cell-mass matrix `g^{uv} = I_{uv} λ_u μ_v` associated to `(lam, mu)` (`6v_perm4.tex:929`). -/
def sinkhornCellMass {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool)
    (lam : Fin k → ℝ) (mu : Fin l → ℝ) : Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun u v ↦ indicatorMatrix I u v * lam u * mu v

theorem sinkhornCellMass_nonneg {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    {lam : Fin k → ℝ} {mu : Fin l → ℝ} (hlam : ∀ u, 0 < lam u) (hmu : ∀ v, 0 < mu v)
    (u : Fin k) (v : Fin l) :
    0 ≤ sinkhornCellMass I lam mu u v :=
  mul_nonneg (mul_nonneg (indicatorMatrix_nonneg I u v) (hlam u).le) (hmu v).le

/-- **Theorem 4.10 (`Theorem_r_0`, `eq_g_constant`, `eq_stochasticity_condition_1`,
`eq_stochasticity_condition_2`, `6v_perm4.tex:923-939`)**: for any non-degenerate datum `(x, y, I)`
(convex or non-convex), there exist positive sequences `lam : Fin k → ℝ` and `mu : Fin l → ℝ`
satisfying `IsSinkhornScalingSolution x.toRealGrid y.toRealGrid I`, and for ANY such `(lam, mu)`,
the piecewise-constant block height function `h₀` with cell density
`g(x, y) = (I_{uv} λ_u μ_v) / ((x_u - x_{u-1}) (y_v - y_{v-1}))` (`eq_g_constant`) is the strict
unique maximizer of `permutonEnergy 0` over `restrictedHeightSet x y I`. -/
theorem theorem_r_0 {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool)
    (hnd : IsNonDegenerate x.toRealGrid y.toRealGrid I) :
    (∃ lam mu, IsSinkhornScalingSolution x.toRealGrid y.toRealGrid I lam mu) ∧
    ∀ (lam : Fin k → ℝ) (mu : Fin l → ℝ)
      (hsol : IsSinkhornScalingSolution x.toRealGrid y.toRealGrid I lam mu),
      let B := sinkhornCellMass I lam mu
      let h₀ := blockHeightFun x y B
        (sinkhornCellMass_nonneg hsol.1 hsol.2.1) hsol.2.2.1 hsol.2.2.2
      let g : ℝ × ℝ → ℝ := fun p ↦ ∑ u : Fin k, ∑ v : Fin l,
        (cellIoo x y u v).indicator (fun _ ↦ B u v / (x.step u * y.step v)) p
      h₀ ∈ restrictedHeightSet x y I ∧
      h₀.toPermuton.toMeasure =
        Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)) ∧
      (∀ u v, ∀ p ∈ cellIoo x y u v,
        g p = (indicatorMatrix I u v * lam u * mu v) / (x.step u * y.step v)) ∧
      (∀ h ∈ restrictedHeightSet x y I, h ≠ h₀ →
        permutonEnergy 0 h < permutonEnergy 0 h₀) := by
  refine ⟨(exists_isSinkhornScalingSolution_iff x.toRealGrid y.toRealGrid I).mpr hnd, ?_⟩
  intro lam mu hsol B h₀ g
  obtain ⟨hlam, hmu, hrow, hcol⟩ := hsol
  have hk_pos : 0 < k := x.pos_len
  have hl_pos : 0 < l := y.pos_len
  let u₀ : Fin k := ⟨0, hk_pos⟩
  let v₀ : Fin l := ⟨0, hl_pos⟩
  have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  have hne_l : (Finset.univ : Finset (Fin l)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  let c_x := Finset.univ.inf' hne_k fun u ↦ lam u / x.step u
  let c_y := Finset.univ.inf' hne_l fun v ↦ mu v / y.step v
  let C_x := Finset.univ.sup' hne_k fun u ↦ lam u / x.step u
  let C_y := Finset.univ.sup' hne_l fun v ↦ mu v / y.step v
  have hcx_pos : 0 < c_x :=
    (Finset.lt_inf'_iff hne_k).mpr fun u _ ↦ div_pos (hlam u) (x.step_pos u)
  have hcy_pos : 0 < c_y :=
    (Finset.lt_inf'_iff hne_l).mpr fun v _ ↦ div_pos (hmu v) (y.step_pos v)
  have hCx_pos : 0 < C_x := hcx_pos.trans_le
    ((Finset.inf'_le _ (Finset.mem_univ u₀)).trans
      (Finset.le_sup' (f := fun u ↦ lam u / x.step u) (Finset.mem_univ u₀)))
  have hCy_pos : 0 < C_y := hcy_pos.trans_le
    ((Finset.inf'_le _ (Finset.mem_univ v₀)).trans
      (Finset.le_sup' (f := fun v ↦ mu v / y.step v) (Finset.mem_univ v₀)))
  let c := (c_x * c_y) / 2
  let C := C_x * C_y + 1
  have hc_pos : 0 < c := half_pos (mul_pos hcx_pos hcy_pos)
  have hcC : c < C := by
    have hle_x : c_x ≤ C_x :=
      (Finset.inf'_le _ (Finset.mem_univ u₀)).trans
        (Finset.le_sup' (f := fun u ↦ lam u / x.step u) (Finset.mem_univ u₀))
    have hle_y : c_y ≤ C_y :=
      (Finset.inf'_le _ (Finset.mem_univ v₀)).trans
        (Finset.le_sup' (f := fun v ↦ mu v / y.step v) (Finset.mem_univ v₀))
    have hprod : c_x * c_y ≤ C_x * C_y := mul_le_mul hle_x hle_y hcy_pos.le hCx_pos.le
    dsimp only [c, C]; linarith [mul_pos hcx_pos hcy_pos]
  have hsupp : ∀ u v, I u v = false → B u v = 0 := fun u v hIf ↦ by
    dsimp only [B, sinkhornCellMass, Matrix.of_apply]
    rw [indicatorMatrix_of_eq_false hIf, zero_mul, zero_mul]
  have hbnd : ∀ u v, I u v = true →
      c ≤ B u v / (x.step u * y.step v) ∧ B u v / (x.step u * y.step v) ≤ C := by
    intro u v hIt
    have hd_eq : B u v / (x.step u * y.step v) = (lam u / x.step u) * (mu v / y.step v) := by
      dsimp only [B, sinkhornCellMass, Matrix.of_apply]
      rw [indicatorMatrix_of_eq_true hIt, one_mul, div_mul_div_comm]
    rw [hd_eq]
    have hl1 : c_x ≤ lam u / x.step u := Finset.inf'_le _ (Finset.mem_univ u)
    have hl2 : c_y ≤ mu v / y.step v := Finset.inf'_le _ (Finset.mem_univ v)
    have hu1 : lam u / x.step u ≤ C_x :=
      Finset.le_sup' (f := fun u ↦ lam u / x.step u) (Finset.mem_univ u)
    have hu2 : mu v / y.step v ≤ C_y :=
      Finset.le_sup' (f := fun v ↦ mu v / y.step v) (Finset.mem_univ v)
    have hlo : c_x * c_y ≤ (lam u / x.step u) * (mu v / y.step v) :=
      mul_le_mul hl1 hl2 hcy_pos.le (div_pos (hlam u) (x.step_pos u)).le
    have hhi : (lam u / x.step u) * (mu v / y.step v) ≤ C_x * C_y :=
      mul_le_mul hu1 hu2 (div_pos (hmu v) (y.step_pos v)).le hCx_pos.le
    dsimp only [c, C]
    exact ⟨by linarith [mul_pos hcx_pos hcy_pos], by linarith⟩
  have hB0 : ∀ u v, 0 ≤ B u v := sinkhornCellMass_nonneg hlam hmu
  have hh₀_mem : h₀ ∈ restrictedHeightSet x y I :=
    blockHeightFun_mem_restrictedHeightSet x y I B hB0 hrow hcol hsupp
  have hĝ := isCellContinuousDensity_blockHeightFun x y I (c := c) (C := C) B
    hB0 hrow hcol hsupp hbnd
  -- Additive EL potential at `r = 0`: `log g(s, t) = log(λ_u / Δx_u) + log(μ_v / Δy_v)`.
  have hpot : HasAdditiveELPotential x y I 0 g := by
    rw [hasAdditiveELPotential_def]
    let f₁ : ℝ → ℝ := fun s ↦ ∑ u : Fin k,
      (Set.Ioo (x u.castSucc) (x u.succ)).indicator (fun _ ↦ Real.log (lam u / x.step u)) s
    let f₂ : ℝ → ℝ := fun t ↦ ∑ v : Fin l,
      (Set.Ioo (y v.castSucc) (y v.succ)).indicator (fun _ ↦ Real.log (mu v / y.step v)) t
    have hf₁_int : IntegrableOn f₁ (Set.Icc 0 1) :=
      Integrable.integrableOn (integrable_finsetSum _ fun u _ ↦ by
        rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
        exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)
          (C := Real.log (lam u / x.step u))).congr_fun
          (fun s hs ↦ by simp [hs]) measurableSet_Ioo)
    have hf₂_int : IntegrableOn f₂ (Set.Icc 0 1) :=
      Integrable.integrableOn (integrable_finsetSum _ fun v _ ↦ by
        rw [← integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset]
        exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)
          (C := Real.log (mu v / y.step v))).congr_fun
          (fun t ht ↦ by simp [ht]) measurableSet_Ioo)
    refine ⟨f₁, f₂, fun s t hst ↦ ?_, hf₁_int, hf₂_int⟩
    rw [mem_openCellDomain] at hst
    obtain ⟨u, v, hIuv, hs_u, ht_v⟩ := hst
    have hg_val : g (s, t) = (lam u / x.step u) * (mu v / y.step v) := by
      have h1 := hĝ.2.2.2.2.1 u v (s, t) ⟨hs_u, ht_v⟩
      dsimp only [g, B, sinkhornCellMass, Matrix.of_apply] at h1 ⊢
      rw [h1, indicatorMatrix_of_eq_true hIuv, one_mul, div_mul_div_comm]
    have hf₁_s : f₁ s = Real.log (lam u / x.step u) := by
      dsimp only [f₁]
      rw [Finset.sum_eq_single u]
      · simp [hs_u]
      · intro u' _ hne
        have hn : s ∉ Set.Ioo (x u'.castSucc) (x u'.succ) := fun hm ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [hm.2, hs_u.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [hs_u.2, hm.1, x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        simp [hn]
      · intro hno; exact absurd (Finset.mem_univ u) hno
    have hf₂_t : f₂ t = Real.log (mu v / y.step v) := by
      dsimp only [f₂]
      rw [Finset.sum_eq_single v]
      · simp [ht_v]
      · intro v' _ hne
        have hn : t ∉ Set.Ioo (y v'.castSucc) (y v'.succ) := fun hm ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [hm.2, ht_v.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [ht_v.2, hm.1, y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
        simp [hn]
      · intro hno; exact absurd (Finset.mem_univ v) hno
    rw [hg_val, Real.log_mul (div_pos (hlam u) (x.step_pos u)).ne'
      (div_pos (hmu v) (y.step_pos v)).ne', hf₁_s, hf₂_t]
    ring
  have hr_lt : |(0 : ℝ)| < smallRThreshold c C := by
    rw [abs_zero]; exact smallRThreshold_pos hc_pos (hc_pos.trans hcC)
  refine ⟨hh₀_mem, hĝ.toMeasure_eq_withDensity,
    fun u v p hp ↦ hĝ.2.2.2.2.1 u v p hp,
    fun h hh hne ↦ theorem_maximizer_small_r_of_hasAdditiveELPotential x y I
      hc_pos hcC hr_lt hh₀_mem hĝ hpot hh hne⟩

/-- Uniqueness of the scaled matrix `B_{uv} = I_{uv} λ_u μ_v` for arbitrary non-degenerate real
grids `(x, y, I)`: any two `IsSinkhornScalingSolution` pairs produce identical cell masses. -/
theorem sinkhorn_matrix_unique {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) {lam₁ lam₂ : Fin k → ℝ} {mu₁ mu₂ : Fin l → ℝ}
    (h₁ : IsSinkhornScalingSolution x y I lam₁ mu₁)
    (h₂ : IsSinkhornScalingSolution x y I lam₂ mu₂) :
    sinkhornCellMass I lam₁ mu₁ = sinkhornCellMass I lam₂ mu₂ := by
  -- Use KL divergence (`Matrix.relEntropy`) orthogonality between the two scalings.
  ext u v
  let B₁ := sinkhornCellMass I lam₁ mu₁
  let B₂ := sinkhornCellMass I lam₂ mu₂
  -- Direct Gibbs inequality: `∑_{u,v} B₁ (log B₁ - log B₂) = ∑_{u,v} B₁ log((λ₁/λ₂)(μ₁/μ₂))`
  -- `= ∑_u Δx_u log(λ₁/λ₂) + ∑_v Δy_v log(μ₁/μ₂) = - ∑_{u,v} B₂ log((λ₂/λ₁)(μ₂/μ₁)) ≤ 0`.
  have hsum_id : ∀ (la lb : Fin k → ℝ) (ma mb : Fin l → ℝ),
      IsSinkhornScalingSolution x y I la ma →
      (∀ u, 0 < lb u) → (∀ v, 0 < mb v) →
      (∑ u', ∑ v', sinkhornCellMass I la ma u' v' *
          Real.log ((la u' * ma v') / (lb u' * mb v'))) =
        (∑ u', x.step u' * Real.log (la u' / lb u')) +
          ∑ v', y.step v' * Real.log (ma v' / mb v') := by
    intro la lb ma mb ha hlb hmb
    have hsplit : ∀ u' v',
        sinkhornCellMass I la ma u' v' * Real.log ((la u' * ma v') / (lb u' * mb v')) =
          sinkhornCellMass I la ma u' v' * Real.log (la u' / lb u') +
          sinkhornCellMass I la ma u' v' * Real.log (ma v' / mb v') := fun u' v' ↦ by
      rw [mul_div_mul_comm, Real.log_mul (div_pos (ha.1 u') (hlb u')).ne'
        (div_pos (ha.2.1 v') (hmb v')).ne', mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u' _ ↦ ?_
      dsimp only [sinkhornCellMass, Matrix.of_apply]
      rw [← Finset.sum_mul, ha.2.2.1 u']
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      dsimp only [sinkhornCellMass, Matrix.of_apply]
      rw [← Finset.sum_mul, ha.2.2.2 v']
  have hid1 := hsum_id lam₁ lam₂ mu₁ mu₂ h₁ h₂.1 h₂.2.1
  have hid2 := hsum_id lam₂ lam₁ mu₂ mu₁ h₂ h₁.1 h₁.2.1
  have hanti : ((∑ u', x.step u' * Real.log (lam₁ u' / lam₂ u')) +
        ∑ v', y.step v' * Real.log (mu₁ v' / mu₂ v')) +
      ((∑ u', x.step u' * Real.log (lam₂ u' / lam₁ u')) +
        ∑ v', y.step v' * Real.log (mu₂ v' / mu₁ v')) = 0 := by
    have hx0 : ∀ u', x.step u' * Real.log (lam₁ u' / lam₂ u') +
        x.step u' * Real.log (lam₂ u' / lam₁ u') = 0 := fun u' ↦ by
      rw [← mul_add, ← Real.log_mul (div_pos (h₁.1 u') (h₂.1 u')).ne'
        (div_pos (h₂.1 u') (h₁.1 u')).ne', div_mul_div_cancel₀ (h₂.1 u').ne',
        div_self (h₁.1 u').ne', Real.log_one, mul_zero]
    have hy0 : ∀ v', y.step v' * Real.log (mu₁ v' / mu₂ v') +
        y.step v' * Real.log (mu₂ v' / mu₁ v') = 0 := fun v' ↦ by
      rw [← mul_add, ← Real.log_mul (div_pos (h₁.2.1 v') (h₂.2.1 v')).ne'
        (div_pos (h₂.2.1 v') (h₁.2.1 v')).ne', div_mul_div_cancel₀ (h₂.2.1 v').ne',
        div_self (h₁.2.1 v').ne', Real.log_one, mul_zero]
    have hsx : (∑ u', x.step u' * Real.log (lam₁ u' / lam₂ u')) +
        (∑ u', x.step u' * Real.log (lam₂ u' / lam₁ u')) = 0 := by
      rw [← Finset.sum_add_distrib]; simp [hx0]
    have hsy : (∑ v', y.step v' * Real.log (mu₁ v' / mu₂ v')) +
        (∑ v', y.step v' * Real.log (mu₂ v' / mu₁ v')) = 0 := by
      rw [← Finset.sum_add_distrib]; simp [hy0]
    linarith
  -- Meanwhile, each term `B₁ log(B₁/B₂) + B₂ - B₁ ≥ 0` (`klFun`), and `∑ B₁ = ∑ B₂ = ∑ Δx_u`!
  have hterm_nn : ∀ u' v',
      0 ≤ B₁ u' v' * Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) +
        B₂ u' v' - B₁ u' v' := by
    intro u' v'
    dsimp only [B₁, B₂, sinkhornCellMass, Matrix.of_apply]
    cases hI : I u' v'
    · rw [indicatorMatrix_of_eq_false hI]; simp
    · rw [indicatorMatrix_of_eq_true hI]; simp only [one_mul]
      have hp2 : 0 < lam₂ u' * mu₂ v' := mul_pos (h₂.1 u') (h₂.2.1 v')
      have hp1 : 0 < lam₁ u' * mu₁ v' := mul_pos (h₁.1 u') (h₁.2.1 v')
      have hlg := Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
      have hlog_inv : Real.log ((lam₂ u' * mu₂ v') / (lam₁ u' * mu₁ v')) =
          -Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv] at hlg
      have hm := mul_le_mul_of_nonneg_left hlg hp1.le
      rw [mul_sub, mul_div_cancel₀ _ hp1.ne', mul_one, mul_neg] at hm
      linarith
  have hsum_zero : (∑ u', ∑ v',
      (B₁ u' v' * Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) +
        B₂ u' v' - B₁ u' v')) = 0 := by
    have h1 : ∑ u', ∑ v', B₁ u' v' = ∑ u', x.step u' := Finset.sum_congr rfl fun u' _ ↦ h₁.2.2.1 u'
    have h2 : ∑ u', ∑ v', B₂ u' v' = ∑ u', x.step u' := Finset.sum_congr rfl fun u' _ ↦ h₂.2.2.1 u'
    have h2_nn : (∑ u', ∑ v',
        B₂ u' v' * Real.log ((lam₂ u' * mu₂ v') / (lam₁ u' * mu₁ v'))) ≥ 0 := by
      have hterm2 : ∀ u' v',
          0 ≤ B₂ u' v' * Real.log ((lam₂ u' * mu₂ v') / (lam₁ u' * mu₁ v')) +
            B₁ u' v' - B₂ u' v' := by
        intro u' v'
        dsimp only [B₁, B₂, sinkhornCellMass, Matrix.of_apply]
        cases hI : I u' v'
        · rw [indicatorMatrix_of_eq_false hI]; simp
        · rw [indicatorMatrix_of_eq_true hI]; simp only [one_mul]
          have hp1 : 0 < lam₁ u' * mu₁ v' := mul_pos (h₁.1 u') (h₁.2.1 v')
          have hp2 : 0 < lam₂ u' * mu₂ v' := mul_pos (h₂.1 u') (h₂.2.1 v')
          have hlg := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
          have hlog_inv : Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) =
              -Real.log ((lam₂ u' * mu₂ v') / (lam₁ u' * mu₁ v')) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog_inv] at hlg
          have hm := mul_le_mul_of_nonneg_left hlg hp2.le
          rw [mul_sub, mul_div_cancel₀ _ hp2.ne', mul_one, mul_neg] at hm
          linarith
      have hsum2 : 0 ≤ ∑ u', ∑ v',
          (B₂ u' v' * Real.log ((lam₂ u' * mu₂ v') / (lam₁ u' * mu₁ v')) +
            B₁ u' v' - B₂ u' v') :=
        Finset.sum_nonneg fun u' _ ↦ Finset.sum_nonneg fun v' _ ↦ hterm2 u' v'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2] at hsum2
      linarith
    have hsum1 : 0 ≤ ∑ u', ∑ v',
        (B₁ u' v' * Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) +
          B₂ u' v' - B₁ u' v') :=
      Finset.sum_nonneg fun u' _ ↦ Finset.sum_nonneg fun v' _ ↦ hterm_nn u' v'
    have hsum1_eq : (∑ u', ∑ v',
        (B₁ u' v' * Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) +
          B₂ u' v' - B₁ u' v')) =
        ∑ u', ∑ v', B₁ u' v' * Real.log ((lam₁ u' * mu₁ v') / (lam₂ u' * mu₂ v')) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]; ring
    rw [hsum1_eq] at hsum1 ⊢
    dsimp only [B₁, B₂] at hsum1 h2_nn ⊢
    linarith [hid1, hid2, hanti]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
    Finset.sum_nonneg fun v' _ ↦ hterm_nn u' v').mp hsum_zero u (Finset.mem_univ u)
  have huv0 := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hterm_nn u v').mp hall0 v
    (Finset.mem_univ v)
  dsimp only [B₁, B₂, sinkhornCellMass, Matrix.of_apply] at huv0 ⊢
  cases hI : I u v
  · rw [indicatorMatrix_of_eq_false hI]; simp
  · rw [indicatorMatrix_of_eq_true hI] at huv0 ⊢
    simp only [one_mul] at huv0 ⊢
    have hp1 : 0 < lam₁ u * mu₁ v := mul_pos (h₁.1 u) (h₁.2.1 v)
    have hp2 : 0 < lam₂ u * mu₂ v := mul_pos (h₂.1 u) (h₂.2.1 v)
    set z := (lam₂ u * mu₂ v) / (lam₁ u * mu₁ v)
    have hz_pos : 0 < z := div_pos hp2 hp1
    have hlog_z : Real.log z = z - 1 := by
      have hlog_inv : Real.log ((lam₁ u * mu₁ v) / (lam₂ u * mu₂ v)) = -Real.log z := by
        dsimp only [z]; rw [← Real.log_inv, inv_div]
      rw [hlog_inv] at huv0
      have hz_mul : z * (lam₁ u * mu₁ v) = lam₂ u * mu₂ v := div_mul_cancel₀ _ hp1.ne'
      rw [← hz_mul] at huv0
      have h1 : (lam₁ u * mu₁ v) * (z - 1 - Real.log z) = 0 := by
        calc (lam₁ u * mu₁ v) * (z - 1 - Real.log z)
            = lam₁ u * mu₁ v * -Real.log z + z * (lam₁ u * mu₁ v) - lam₁ u * mu₁ v := by ring
          _ = 0 := huv0
      linarith [(mul_eq_zero.mp h1).resolve_left hp1.ne']
    have hz1 : z = 1 := by
      by_contra hne1
      exact (Real.log_lt_sub_one_of_pos hz_pos hne1).ne hlog_z
    exact ((div_eq_one_iff_eq hp1.ne').mp hz1).symm

/-- On a connected convex array (`IsConvexArray I` and `HasAdjacentRowOverlap I`), the positive
factors `(lam, mu)` solving `IsSinkhornScalingSolution x y I` are unique up to `(c * lam, c⁻¹ * mu)`
for a single scalar `c > 0` (`6v_perm4.tex:1004-1005`). -/
theorem sinkhorn_factors_unique_connected {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (hconn : HasAdjacentRowOverlap I)
    {lam₁ lam₂ : Fin k → ℝ} {mu₁ mu₂ : Fin l → ℝ}
    (h₁ : IsSinkhornScalingSolution x y I lam₁ mu₁)
    (h₂ : IsSinkhornScalingSolution x y I lam₂ mu₂) :
    ∃ c : ℝ, 0 < c ∧ (∀ u, lam₁ u = c * lam₂ u) ∧ (∀ v, mu₁ v = c⁻¹ * mu₂ v) := by
  have hmat := sinkhorn_matrix_unique x y I h₁ h₂
  have hprod : ∀ u v, I u v = true → lam₁ u * mu₁ v = lam₂ u * mu₂ v := fun u v hIt ↦ by
    have h := congrFun (congrFun hmat u) v
    dsimp only [sinkhornCellMass, Matrix.of_apply] at h
    rwa [indicatorMatrix_of_eq_true hIt, one_mul, one_mul] at h
  by_cases hkl : k = 0 ∨ l = 0
  · rcases hkl with rfl | rfl
    · exact ⟨1, zero_lt_one, fun u ↦ Fin.elim0 u, fun v ↦ by
        obtain ⟨u, _⟩ := hI.exists_row v; exact Fin.elim0 u⟩
    · exact ⟨1, zero_lt_one, fun u ↦ by
        obtain ⟨v, _⟩ := hI.exists_col u; exact Fin.elim0 v, fun v ↦ Fin.elim0 v⟩
  · push Not at hkl
    let v₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hkl.2⟩
    let c := mu₂ v₀ / mu₁ v₀
    have hc_pos : 0 < c := div_pos (h₂.2.1 v₀) (h₁.2.1 v₀)
    -- Ratio `mu₂ v / mu₁ v` is constant across adjacent rows by `hconn`, hence equal to `c`!
    have hmu_step : ∀ ⦃va vb : Fin l⦄, va.val + 1 = vb.val →
        mu₂ va / mu₁ va = mu₂ vb / mu₁ vb := by
      intro va vb hvab
      obtain ⟨u, hua, hub⟩ := hconn hvab
      have ha := hprod u va hua
      have hb := hprod u vb hub
      rw [div_eq_div_iff (h₁.2.1 va).ne' (h₁.2.1 vb).ne']
      have hcross : lam₁ u * (mu₂ va * mu₁ vb - mu₂ vb * mu₁ va) = 0 := by
        linear_combination mu₂ va * hb - mu₂ vb * ha
      linarith [(mul_eq_zero.mp hcross).resolve_left (h₁.1 u).ne']
    have hmu_all : ∀ (d : ℕ) (v : Fin l), v.val = d → mu₂ v / mu₁ v = c := by
      intro d
      induction d with
      | zero =>
        intro v hv
        have heq : v = v₀ := Fin.ext hv
        rw [heq]
      | succ d ih =>
        intro v hv
        let vp : Fin l := ⟨d, by omega⟩
        exact (hmu_step (va := vp) (vb := v) (by dsimp [vp]; omega)).symm.trans (ih vp rfl)
    have hmu_eq : ∀ v : Fin l, mu₁ v = c⁻¹ * mu₂ v := fun v ↦ by
      have hr := hmu_all v.val v rfl
      have h1 := (div_eq_iff (h₁.2.1 v).ne').mp hr
      rw [eq_comm, inv_mul_eq_div, div_eq_iff hc_pos.ne']
      linarith
    have hlam_eq : ∀ u : Fin k, lam₁ u = c * lam₂ u := fun u ↦ by
      obtain ⟨v, huv⟩ := hI.exists_col u
      have hp := hprod u v huv
      rw [hmu_eq v] at hp
      have h1 : (lam₁ u - c * lam₂ u) * (c⁻¹ * mu₂ v) = 0 := by
        have hcinv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
        linear_combination hp - lam₂ u * mu₂ v * hcinv
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
        (mul_pos (inv_pos.mpr hc_pos) (h₂.2.1 v)).ne')
    exact ⟨c, hc_pos, hlam_eq, hmu_eq⟩

/-! ### 2. Sinkhorn–Knopp / Iterative Proportional Fitting Convergence (`6v_perm4.tex:943-955`) -/

/-- Half-step row scaling update `λ_u = (x_u - x_{u-1}) / ∑_v I_{uv} μ_v` (`6v_perm4.tex:947`). -/
def sinkhornLamStep {k l : ℕ} (x : RealGrid k) (I : Matrix (Fin k) (Fin l) Bool)
    (mu : Fin l → ℝ) (u : Fin k) : ℝ :=
  x.step u / ∑ v : Fin l, indicatorMatrix I u v * mu v

/-- Half-step column scaling update `μ_v = (y_v - y_{v-1}) / ∑_u I_{uv} λ_u`
(`6v_perm4.tex:951`). -/
def sinkhornMuStep {k l : ℕ} (y : RealGrid l) (I : Matrix (Fin k) (Fin l) Bool)
    (lam : Fin k → ℝ) (v : Fin l) : ℝ :=
  y.step v / ∑ u : Fin k, indicatorMatrix I u v * lam u

/-- Column scaling sequence `μ^{[n]}` initialized at `μ^{[0]} = (1, …, 1)`
(`6v_perm4.tex:943-953`). -/
def sinkhornMu {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : ℕ → Fin l → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => sinkhornMuStep y I (sinkhornLamStep x I (sinkhornMu x y I n))

/-- Row scaling sequence `λ^{[n]}` (`n ≥ 1` given by `sinkhornLamStep x I (sinkhornMu x y I (n-1))`,
`6v_perm4.tex:945-948`). -/
def sinkhornLam {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : ℕ → Fin k → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => sinkhornLamStep x I (sinkhornMu x y I n)

@[simp]
theorem sinkhornMu_zero {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (v : Fin l) :
    sinkhornMu x y I 0 v = 1 := rfl

@[simp]
theorem sinkhornLam_succ {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (n : ℕ) (u : Fin k) :
    sinkhornLam x y I (n + 1) u =
      x.step u / ∑ v : Fin l, indicatorMatrix I u v * sinkhornMu x y I n v := rfl

@[simp]
theorem sinkhornMu_succ {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (n : ℕ) (v : Fin l) :
    sinkhornMu x y I (n + 1) v =
      y.step v / ∑ u : Fin k, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u := rfl

/-- Column-equivalence relation on `Fin l` generated by sharing an active row `u` of `I`. -/
private def ColReach {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Fin l → Fin l → Prop :=
  Relation.ReflTransGen fun v₁ v₂ ↦ ∃ u : Fin k, I u v₁ = true ∧ I u v₂ = true

private lemma colReach_symm {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool} {v₁ v₂ : Fin l}
    (h : ColReach I v₁ v₂) : ColReach I v₂ v₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hedge ih =>
    obtain ⟨u, h1, h2⟩ := hedge
    exact Relation.ReflTransGen.head ⟨u, h2, h1⟩ ih

/-- **Sinkhorn–Knopp / IPF convergence (`[Idel 2016, Theorem 4.1]`, `6v_perm4.tex:954-955`)**:
for any non-degenerate datum `(x, y, I)`, `sinkhornLam x y I (n + 1)` and `sinkhornMu x y I n` are
strictly positive for every `n : ℕ` and converge as `n → ∞` to positive vectors `(lamInf, muInf)`
solving `IsSinkhornScalingSolution x y I lamInf muInf`. -/
theorem tendsto_sinkhornLam_sinkhornMu {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (hnd : IsNonDegenerate x y I) :
    (∀ n u, 0 < sinkhornLam x y I n u) ∧
    (∀ n v, 0 < sinkhornMu x y I n v) ∧
    (∀ n u, ∑ v, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u *
      sinkhornMu x y I n v = x.step u) ∧
    (∀ n v, ∑ u, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u *
      sinkhornMu x y I (n + 1) v = y.step v) ∧
    ∃ (lamInf : Fin k → ℝ) (muInf : Fin l → ℝ),
      IsSinkhornScalingSolution x y I lamInf muInf ∧
      Tendsto (sinkhornLam x y I) atTop (𝓝 lamInf) ∧
      Tendsto (sinkhornMu x y I) atTop (𝓝 muInf) := by
  classical
  obtain ⟨lamS, muS, hS⟩ := (exists_isSinkhornScalingSolution_iff x y I).mpr hnd
  have hden_lam_pos : ∀ {mu : Fin l → ℝ}, (∀ v, 0 < mu v) →
      ∀ u : Fin k, 0 < ∑ v : Fin l, indicatorMatrix I u v * mu v := by
    intro mu hmu u
    obtain ⟨v₀, hv₀⟩ := hnd.exists_col_true u
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun v _ ↦ mul_nonneg (indicatorMatrix_nonneg I u v) (hmu v).le) (Finset.mem_univ v₀))
    rw [indicatorMatrix_of_eq_true hv₀, one_mul]; exact hmu v₀
  have hden_mu_pos : ∀ {lam : Fin k → ℝ}, (∀ u, 0 < lam u) →
      ∀ v : Fin l, 0 < ∑ u : Fin k, indicatorMatrix I u v * lam u := by
    intro lam hlam v
    obtain ⟨u₀, hu₀⟩ := hnd.exists_row_true v
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun u _ ↦ mul_nonneg (indicatorMatrix_nonneg I u v) (hlam u).le) (Finset.mem_univ u₀))
    rw [indicatorMatrix_of_eq_true hu₀, one_mul]; exact hlam u₀
  have hlamStep_pos : ∀ {mu : Fin l → ℝ}, (∀ v, 0 < mu v) →
      ∀ u, 0 < sinkhornLamStep x I mu u :=
    fun hmu u ↦ div_pos (x.step_pos u) (hden_lam_pos hmu u)
  have hmuStep_pos : ∀ {lam : Fin k → ℝ}, (∀ u, 0 < lam u) →
      ∀ v, 0 < sinkhornMuStep y I lam v :=
    fun hlam v ↦ div_pos (y.step_pos v) (hden_mu_pos hlam v)
  have hmu_pos : ∀ n v, 0 < sinkhornMu x y I n v := by
    intro n
    induction n with
    | zero => intro _; exact zero_lt_one
    | succ n ih => exact hmuStep_pos (hlamStep_pos ih)
  have hlam_pos : ∀ n u, 0 < sinkhornLam x y I n u := by
    rintro (_ | n) u
    · exact zero_lt_one
    · exact hlamStep_pos (hmu_pos n) u
  have hrow_norm : ∀ n u,
      ∑ v, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u *
        sinkhornMu x y I n v = x.step u := by
    intro n u
    have heq : (∑ v, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u * sinkhornMu x y I n v) =
        sinkhornLam x y I (n + 1) u * ∑ v, indicatorMatrix I u v * sinkhornMu x y I n v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [heq, sinkhornLam_succ, div_mul_cancel₀ _ (hden_lam_pos (hmu_pos n) u).ne']
  have hcol_norm : ∀ n v,
      ∑ u, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u *
        sinkhornMu x y I (n + 1) v = y.step v := by
    intro n v
    have heq : (∑ u, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u *
          sinkhornMu x y I (n + 1) v) =
        sinkhornMu x y I (n + 1) v * ∑ u, indicatorMatrix I u v * sinkhornLam x y I (n + 1) u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [heq, sinkhornMu_succ, div_mul_cancel₀ _ (hden_mu_pos (hlam_pos (n + 1)) v).ne']
  -- Step 1: Component-wise ratio bounds!
  let nextMu : (Fin l → ℝ) → (Fin l → ℝ) := fun mu ↦
    sinkhornMuStep y I (sinkhornLamStep x I mu)
  let compSet : Fin l → Finset (Fin l) := fun v₀ ↦
    Finset.univ.filter fun v ↦ ColReach I v₀ v
  have hcomp_mem : ∀ v₀ : Fin l, v₀ ∈ compSet v₀ :=
    fun v₀ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Relation.ReflTransGen.refl⟩
  have hcomp_ne : ∀ v₀ : Fin l, (compSet v₀).Nonempty := fun v₀ ↦ ⟨v₀, hcomp_mem v₀⟩
  let mComp : Fin l → ℕ → ℝ := fun v₀ n ↦
    (compSet v₀).inf' (hcomp_ne v₀) fun v ↦ sinkhornMu x y I n v / muS v
  let MComp : Fin l → ℕ → ℝ := fun v₀ n ↦
    (compSet v₀).sup' (hcomp_ne v₀) fun v ↦ sinkhornMu x y I n v / muS v
  -- Convex-combination preservation of `[m, M]` on `compSet v₀` across one full IPF step!
  have hstep_bounds : ∀ (v₀ : Fin l) {mu : Fin l → ℝ} (hmu : ∀ v, 0 < mu v) {a b : ℝ}
      (ha : 0 < a) (hb : 0 < b),
      (∀ v ∈ compSet v₀, a ≤ mu v / muS v ∧ mu v / muS v ≤ b) →
      (∀ v ∈ compSet v₀, a ≤ nextMu mu v / muS v ∧ nextMu mu v / muS v ≤ b) := by
    intro v₀ mu hmu a b ha hb hbd
    -- First bound `lamS u / sinkhornLamStep x I mu u ∈ [a, b]` for every `u` meeting `compSet v₀`.
    have hlam_bd : ∀ u : Fin k, (∃ w ∈ compSet v₀, I u w = true) →
        a ≤ lamS u / sinkhornLamStep x I mu u ∧ lamS u / sinkhornLamStep x I mu u ≤ b := by
      rintro u ⟨w₀, hw₀, huw₀⟩
      have hratio_u : lamS u / sinkhornLamStep x I mu u =
          (∑ v, indicatorMatrix I u v * lamS u * muS v * (mu v / muS v)) / x.step u := by
        dsimp only [sinkhornLamStep]
        rw [div_div_eq_mul_div, mul_comm (lamS u)]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hms := (hS.2.1 v).ne'
        field_simp [hms]
      rw [hratio_u]
      have hterm_comp : ∀ v : Fin l, I u v = true → v ∈ compSet v₀ := fun v huv ↦ by
        have hw_reach := (Finset.mem_filter.mp hw₀).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          Relation.ReflTransGen.tail hw_reach ⟨u, huw₀, huv⟩⟩
      have hlo_sum : a * x.step u ≤
          ∑ v, indicatorMatrix I u v * lamS u * muS v * (mu v / muS v) := by
        rw [← hS.2.2.1 u, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        cases hIuv : I u v
        · rw [indicatorMatrix_of_eq_false hIuv]; simp
        · rw [indicatorMatrix_of_eq_true hIuv]
          have hpos_f : 0 ≤ 1 * lamS u * muS v := by linarith [mul_pos (hS.1 u) (hS.2.1 v)]
          have hb_v := (hbd v (hterm_comp v hIuv)).1
          nlinarith
      have hhi_sum : (∑ v, indicatorMatrix I u v * lamS u * muS v * (mu v / muS v)) ≤
          b * x.step u := by
        rw [← hS.2.2.1 u, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        cases hIuv : I u v
        · rw [indicatorMatrix_of_eq_false hIuv]; simp
        · rw [indicatorMatrix_of_eq_true hIuv]
          have hpos_f : 0 ≤ 1 * lamS u * muS v := by linarith [mul_pos (hS.1 u) (hS.2.1 v)]
          have hb_v := (hbd v (hterm_comp v hIuv)).2
          nlinarith
      exact ⟨(le_div_iff₀ (x.step_pos u)).mpr hlo_sum, (div_le_iff₀ (x.step_pos u)).mpr hhi_sum⟩
    -- Now bound `nextMu mu v / muS v = y.step v / ∑_u B_{uv} * (sinkhornLamStep u / lamS u)`!
    intro v hv
    let lam := sinkhornLamStep x I mu
    have hlam_p : ∀ u, 0 < lam u := hlamStep_pos hmu
    have hinv_ratio : muS v / nextMu mu v =
        (∑ u, indicatorMatrix I u v * lamS u * muS v * (lam u / lamS u)) / y.step v := by
      dsimp only [nextMu, sinkhornMuStep]
      rw [div_div_eq_mul_div, mul_comm (muS v)]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [lam]
      have hls := (hS.1 u).ne'
      field_simp [hls]
    have hlo_inv : b⁻¹ * y.step v ≤
        ∑ u, indicatorMatrix I u v * lamS u * muS v * (lam u / lamS u) := by
      rw [← hS.2.2.2 v, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      cases hIuv : I u v
      · rw [indicatorMatrix_of_eq_false hIuv]; simp
      · rw [indicatorMatrix_of_eq_true hIuv]
        have hub := (hlam_bd u ⟨v, hv, hIuv⟩).2
        have hinv_le : b⁻¹ ≤ lam u / lamS u := by
          rw [inv_eq_one_div, div_le_div_iff₀ hb (hS.1 u)]
          have h1 := (div_le_iff₀ (hlam_p u)).mp hub
          linarith
        have hpos_f : 0 ≤ 1 * lamS u * muS v := by linarith [mul_pos (hS.1 u) (hS.2.1 v)]
        nlinarith
    have hhi_inv : (∑ u, indicatorMatrix I u v * lamS u * muS v * (lam u / lamS u)) ≤
        a⁻¹ * y.step v := by
      rw [← hS.2.2.2 v, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      cases hIuv : I u v
      · rw [indicatorMatrix_of_eq_false hIuv]; simp
      · rw [indicatorMatrix_of_eq_true hIuv]
        have hlb := (hlam_bd u ⟨v, hv, hIuv⟩).1
        have hle_inv : lam u / lamS u ≤ a⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff₀ (hS.1 u) ha]
          have h1 := (le_div_iff₀ (hlam_p u)).mp hlb
          linarith
        have hpos_f : 0 ≤ 1 * lamS u * muS v := by linarith [mul_pos (hS.1 u) (hS.2.1 v)]
        nlinarith
    have hinv_lo : b⁻¹ ≤ muS v / nextMu mu v := by
      rw [hinv_ratio]; exact (le_div_iff₀ (y.step_pos v)).mpr hlo_inv
    have hinv_hi : muS v / nextMu mu v ≤ a⁻¹ := by
      rw [hinv_ratio]; exact (div_le_iff₀ (y.step_pos v)).mpr hhi_inv
    have hnm_pos : 0 < nextMu mu v := hmuStep_pos hlam_p v
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (hS.2.1 v)]
      rw [inv_eq_one_div, div_le_div_iff₀ hnm_pos ha] at hinv_hi
      linarith
    · rw [div_le_iff₀ (hS.2.1 v)]
      rw [inv_eq_one_div, div_le_div_iff₀ hb hnm_pos] at hinv_lo
      linarith
  have hm_pos : ∀ v₀ n, 0 < mComp v₀ n := fun v₀ n ↦
    (Finset.lt_inf'_iff (hcomp_ne v₀)).mpr fun v _ ↦ div_pos (hmu_pos n v) (hS.2.1 v)
  have hM_pos : ∀ v₀ n, 0 < MComp v₀ n := fun v₀ n ↦
    (hm_pos v₀ n).trans_le ((Finset.inf'_le _ (hcomp_mem v₀)).trans
      (Finset.le_sup' (f := fun v ↦ sinkhornMu x y I n v / muS v) (hcomp_mem v₀)))
  have hm_mono : ∀ v₀, Monotone (mComp v₀) := fun v₀ ↦
    monotone_nat_of_le_succ fun n ↦ by
      refine (Finset.le_inf'_iff (hcomp_ne v₀) _).mpr fun v hv ↦ ?_
      exact (hstep_bounds v₀ (hmu_pos n) (hm_pos v₀ n) (hM_pos v₀ n)
        (fun w hw ↦ ⟨Finset.inf'_le _ hw,
          Finset.le_sup' (f := fun v' ↦ sinkhornMu x y I n v' / muS v') hw⟩) v hv).1
  have hM_anti : ∀ v₀, Antitone (MComp v₀) := fun v₀ ↦
    antitone_nat_of_succ_le fun n ↦ by
      refine (Finset.sup'_le_iff (hcomp_ne v₀) _).mpr fun v hv ↦ ?_
      exact (hstep_bounds v₀ (hmu_pos n) (hm_pos v₀ n) (hM_pos v₀ n)
        (fun w hw ↦ ⟨Finset.inf'_le _ hw,
          Finset.le_sup' (f := fun v' ↦ sinkhornMu x y I n v' / muS v') hw⟩) v hv).2
  -- Step 2: Compact invariant box `K` for `sinkhornMu x y I` and concave dual Lyapunov `F`.
  let lo : Fin l → ℝ := fun v ↦ mComp v 0 * muS v
  let hi : Fin l → ℝ := fun v ↦ MComp v 0 * muS v
  have hlo_pos : ∀ v, 0 < lo v := fun v ↦ mul_pos (hm_pos v 0) (hS.2.1 v)
  let K_box : Set (Fin l → ℝ) := Set.Icc lo hi
  have hK_compact : IsCompact K_box := isCompact_Icc
  have hmu_in_K : ∀ n, sinkhornMu x y I n ∈ K_box := fun n ↦
    ⟨fun v ↦ (mul_le_mul_of_nonneg_right (hm_mono v (Nat.zero_le n)) (hS.2.1 v).le).trans
        ((le_div_iff₀ (hS.2.1 v)).mp (Finset.inf'_le _ (hcomp_mem v))),
     fun v ↦ ((div_le_iff₀ (hS.2.1 v)).mp
        (Finset.le_sup' (f := fun v' ↦ sinkhornMu x y I n v' / muS v') (hcomp_mem v))).trans
        (mul_le_mul_of_nonneg_right (hM_anti v (Nat.zero_le n)) (hS.2.1 v).le)⟩
  have hlam_cont : ∀ u : Fin k, ContinuousOn (fun mu ↦ sinkhornLamStep x I mu u) K_box :=
    fun u ↦ continuousOn_const.div
      (continuousOn_finset_sum _ fun w _ ↦
        continuousOn_const.mul (continuous_apply w).continuousOn)
      fun mu hmu ↦ (hden_lam_pos (fun w ↦ (hlo_pos w).trans_le ((Set.mem_Icc.mp hmu).1 w)) u).ne'
  have hnextMu_contOn : ContinuousOn nextMu K_box := by
    rw [continuousOn_pi]
    intro v
    exact continuousOn_const.div
      (continuousOn_finset_sum _ fun u _ ↦ continuousOn_const.mul (hlam_cont u))
      fun mu hmu ↦ (hden_mu_pos
        (hlamStep_pos fun w ↦ (hlo_pos w).trans_le ((Set.mem_Icc.mp hmu).1 w)) v).ne'
  -- Dual objective `F(mu) = ∑_u Δx_u log(sinkhornLamStep mu u) + ∑_v Δy_v log(mu v)`!
  let F_obj : (Fin l → ℝ) → ℝ := fun mu ↦
    (∑ u : Fin k, x.step u * Real.log (sinkhornLamStep x I mu u)) +
      ∑ v : Fin l, y.step v * Real.log (mu v)
  have hF_contOn : ContinuousOn F_obj K_box := by
    refine (continuousOn_finset_sum _ fun u _ ↦ continuousOn_const.mul ?_).add
      (continuousOn_finset_sum _ fun v _ ↦ continuousOn_const.mul ?_)
    · exact (hlam_cont u).log fun mu hmu ↦
        (hlamStep_pos (fun w ↦ (hlo_pos w).trans_le ((Set.mem_Icc.mp hmu).1 w)) u).ne'
    · exact (continuous_apply v).continuousOn.log
        fun mu hmu ↦ ((hlo_pos v).trans_le ((Set.mem_Icc.mp hmu).1 v)).ne'
  -- Monotone ascent of `F_obj` across `nextMu` with strict ascent unless `nextMu mu = mu`!
  have hF_step : ∀ {mu : Fin l → ℝ}, (∀ v, 0 < mu v) →
      (∑ v : Fin l, y.step v *
          (mu v / nextMu mu v - 1 - Real.log (mu v / nextMu mu v))) ≤
        F_obj (nextMu mu) - F_obj mu ∧
      (∀ v : Fin l, 0 ≤ y.step v *
        (mu v / nextMu mu v - 1 - Real.log (mu v / nextMu mu v))) := by
    intro mu hmu
    let lam := sinkhornLamStep x I mu
    let mu' := nextMu mu
    let lam' := sinkhornLamStep x I mu'
    have hlam_p : ∀ u, 0 < lam u := hlamStep_pos hmu
    have hmu'_p : ∀ v, 0 < mu' v := hmuStep_pos hlam_p
    have hlam'_p : ∀ u, 0 < lam' u := hlamStep_pos hmu'_p
    -- Row/col identities: `∑_u Δx_u = ∑_{u,v} I_{uv} lam u mu v` and
    -- `∑_v Δy_v = ∑_{u,v} I_{uv} lam u mu' v`.
    have hsum_x : ∑ u, x.step u = ∑ u, ∑ v, indicatorMatrix I u v * lam u * mu v := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have heq : (∑ v, indicatorMatrix I u v * lam u * mu v) =
          lam u * ∑ v, indicatorMatrix I u v * mu v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [heq]; dsimp only [lam, sinkhornLamStep]
      rw [div_mul_cancel₀ _ (hden_lam_pos hmu u).ne']
    have hsum_y : ∑ v, y.step v = ∑ v, ∑ u, indicatorMatrix I u v * lam u * mu' v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq : (∑ u, indicatorMatrix I u v * lam u * mu' v) =
          mu' v * ∑ u, indicatorMatrix I u v * lam u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [heq]; dsimp only [mu', nextMu, sinkhornMuStep]
      rw [div_mul_cancel₀ _ (hden_mu_pos hlam_p v).ne']
    -- Half-step 1 (`mu → mu'` at fixed `lam`):
    have hmu_term_nn : ∀ v : Fin l,
        0 ≤ y.step v * (mu v / mu' v - 1 - Real.log (mu v / mu' v)) := fun v ↦
      mul_nonneg (y.step_pos v).le
        (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hmu v) (hmu'_p v))))
    have hhalf1 : (∑ v, y.step v * Real.log (mu' v)) - (∑ v, y.step v * Real.log (mu v)) =
        ∑ v, y.step v * (mu v / mu' v - 1 - Real.log (mu v / mu' v)) := by
      have hsum_ratio : (∑ v, y.step v * (mu v / mu' v)) = ∑ v, y.step v := by
        have hterm : ∀ v, y.step v * (mu v / mu' v) =
            ∑ u, indicatorMatrix I u v * lam u * mu v := fun v ↦ by
          dsimp only [mu', nextMu, sinkhornMuStep]
          have hden_ne := (hden_mu_pos hlam_p v).ne'
          have hys_ne := (y.step_pos v).ne'
          have h1 : y.step v * (mu v / (y.step v / ∑ u, indicatorMatrix I u v * lam u)) =
              mu v * ∑ u, indicatorMatrix I u v * lam u := by
            field_simp [hden_ne, hys_ne]
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
        simp_rw [hterm]
        rw [Finset.sum_comm, ← hsum_x, x.sum_step, y.sum_step, hnd.total_length_eq]
      have hexp_rhs : (∑ v, y.step v * (mu v / mu' v - 1 - Real.log (mu v / mu' v))) =
          (∑ v, y.step v * (mu v / mu' v)) - (∑ v, y.step v) -
            ∑ v, y.step v * Real.log (mu v / mu' v) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hexp_rhs, hsum_ratio, sub_self, zero_sub]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Real.log_div (hmu v).ne' (hmu'_p v).ne']
      ring
    -- Half-step 2 (`lam → lam'` at fixed `mu'`): `∑_u Δx_u (log lam' - log lam) ≥ 0`!
    have hhalf2 : 0 ≤ (∑ u, x.step u * Real.log (lam' u)) -
        (∑ u, x.step u * Real.log (lam u)) := by
      have hsum_ratio_u : (∑ u, x.step u * (lam u / lam' u)) = ∑ u, x.step u := by
        have hterm : ∀ u, x.step u * (lam u / lam' u) =
            ∑ v, indicatorMatrix I u v * lam u * mu' v := fun u ↦ by
          dsimp only [lam', sinkhornLamStep]
          have hden_ne := (hden_lam_pos hmu'_p u).ne'
          have hxs_ne := (x.step_pos u).ne'
          have h1 : x.step u * (lam u / (x.step u / ∑ v, indicatorMatrix I u v * mu' v)) =
              lam u * ∑ v, indicatorMatrix I u v * mu' v := by
            field_simp [hden_ne, hxs_ne]
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
        simp_rw [hterm]
        rw [Finset.sum_comm, ← hsum_y, x.sum_step, y.sum_step, hnd.total_length_eq]
      have hnn_u : 0 ≤ ∑ u, x.step u * (lam u / lam' u - 1 - Real.log (lam u / lam' u)) :=
        Finset.sum_nonneg fun u _ ↦ mul_nonneg (x.step_pos u).le
          (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hlam_p u) (hlam'_p u))))
      have hexp_u : (∑ u, x.step u * (lam u / lam' u - 1 - Real.log (lam u / lam' u))) =
          (∑ u, x.step u * (lam u / lam' u)) - (∑ u, x.step u) +
            ((∑ u, x.step u * Real.log (lam' u)) - (∑ u, x.step u * Real.log (lam u))) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Real.log_div (hlam_p u).ne' (hlam'_p u).ne']
        ring
      rw [hexp_u, hsum_ratio_u, sub_self, zero_add] at hnn_u
      exact hnn_u
    refine ⟨?_, hmu_term_nn⟩
    dsimp only [F_obj, lam, lam', mu'] at hhalf1 hhalf2 ⊢
    linarith
  -- Step 3: Extract a convergent subsequence `muInf ∈ K_box` and show `nextMu muInf = muInf`!
  obtain ⟨muInf, hmuInf_K, φ_sub, hφ_mono, hφ_tend⟩ :=
    hK_compact.tendsto_subseq hmu_in_K
  have hmuInf_pos : ∀ v, 0 < muInf v := fun v ↦ (hlo_pos v).trans_le (hmuInf_K.1 v)
  have hF_mono : Monotone fun n ↦ F_obj (sinkhornMu x y I n) :=
    monotone_nat_of_le_succ fun n ↦ by
      have hst := hF_step (hmu_pos n)
      have hnn : 0 ≤ ∑ v, y.step v *
          (sinkhornMu x y I n v / nextMu (sinkhornMu x y I n) v - 1 -
            Real.log (sinkhornMu x y I n v / nextMu (sinkhornMu x y I n) v)) :=
        Finset.sum_nonneg fun v _ ↦ hst.2 v
      change F_obj (sinkhornMu x y I n) ≤ F_obj (nextMu (sinkhornMu x y I n))
      linarith [hst.1]
  have hF_bdd : BddAbove (Set.range fun n ↦ F_obj (sinkhornMu x y I n)) := by
    refine (hK_compact.bddAbove_image hF_contOn).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨sinkhornMu x y I n, hmu_in_K n, rfl⟩
  have hF_tend : Tendsto (fun n ↦ F_obj (sinkhornMu x y I n)) atTop
      (𝓝 (⨆ n, F_obj (sinkhornMu x y I n))) :=
    tendsto_atTop_ciSup hF_mono hF_bdd
  -- Along `φ_sub`, `F_obj (sinkhornMu (φ_sub k)) → F_obj muInf` and
  -- `F_obj (nextMu (sinkhornMu (φ_sub k))) → F_obj (nextMu muInf)`!
  have hsub_K : Tendsto (fun n ↦ sinkhornMu x y I (φ_sub n)) atTop (𝓝[K_box] muInf) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
      (Eventually.of_forall fun n ↦ hmu_in_K (φ_sub n))
  have hnext_tend : Tendsto (fun n ↦ nextMu (sinkhornMu x y I (φ_sub n))) atTop
      (𝓝 (nextMu muInf)) :=
    (hnextMu_contOn muInf hmuInf_K).tendsto.comp hsub_K
  have hnext_mem_K : nextMu muInf ∈ K_box :=
    isClosed_Icc.mem_of_tendsto hnext_tend (Eventually.of_forall fun n ↦ hmu_in_K (φ_sub n + 1))
  have hnext_sub_K : Tendsto (fun n ↦ nextMu (sinkhornMu x y I (φ_sub n))) atTop
      (𝓝[K_box] (nextMu muInf)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnext_tend
      (Eventually.of_forall fun n ↦ hmu_in_K (φ_sub n + 1))
  have hF_lim1 : F_obj muInf = ⨆ n, F_obj (sinkhornMu x y I n) :=
    tendsto_nhds_unique ((hF_contOn muInf hmuInf_K).tendsto.comp hsub_K)
      (hF_tend.comp hφ_mono.tendsto_atTop)
  have hF_lim2 : F_obj (nextMu muInf) = ⨆ n, F_obj (sinkhornMu x y I n) :=
    tendsto_nhds_unique
      ((hF_contOn (nextMu muInf) hnext_mem_K).tendsto.comp hnext_sub_K)
      (((tendsto_add_atTop_iff_nat 1).mpr hF_tend).comp hφ_mono.tendsto_atTop)
  have hF_eq_inf : F_obj (nextMu muInf) = F_obj muInf := hF_lim2.trans hF_lim1.symm
  have hfixed : nextMu muInf = muInf := by
    ext v
    obtain ⟨hle_sum, hnn_v⟩ := hF_step hmuInf_pos
    rw [hF_eq_inf, sub_self] at hle_sum
    have hsum0 := le_antisymm hle_sum (Finset.sum_nonneg fun w _ ↦ hnn_v w)
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnn_v w).mp hsum0 v (Finset.mem_univ v)
    have hfac0 := (mul_eq_zero.mp hv0).resolve_left (y.step_pos v).ne'
    set z := muInf v / nextMu muInf v
    have hz_pos : 0 < z := div_pos (hmuInf_pos v)
      (hmuStep_pos (hlamStep_pos hmuInf_pos) v)
    have hz1 : z = 1 := by
      by_contra hne1
      have hlt := Real.log_lt_sub_one_of_pos hz_pos hne1
      linarith
    exact ((div_eq_one_iff_eq (hmuStep_pos (hlamStep_pos hmuInf_pos) v).ne').mp hz1).symm
  -- Step 4: `(lamInf, muInf)` solves `IsSinkhornScalingSolution`, so `muInf / muS` is constant on
  -- every `ColReach` component `compSet v₀`, squeezing `mComp v₀ n` and `MComp v₀ n` to the same
  -- limit!
  let lamInf := sinkhornLamStep x I muInf
  have hsol_inf : IsSinkhornScalingSolution x y I lamInf muInf := by
    refine ⟨hlamStep_pos hmuInf_pos, hmuInf_pos, fun u ↦ ?_, fun v ↦ ?_⟩
    · have heq : (∑ v, indicatorMatrix I u v * lamInf u * muInf v) =
          lamInf u * ∑ v, indicatorMatrix I u v * muInf v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [heq]; dsimp only [lamInf, sinkhornLamStep]
      exact div_mul_cancel₀ _ (hden_lam_pos hmuInf_pos u).ne'
    · have heq : (∑ u, indicatorMatrix I u v * lamInf u * muInf v) =
          muInf v * ∑ u, indicatorMatrix I u v * lamInf u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [heq, ← congrFun hfixed v]; dsimp only [nextMu, sinkhornMuStep, lamInf]
      exact div_mul_cancel₀ _ (hden_mu_pos (hlamStep_pos hmuInf_pos) v).ne'
  have hmat_eq := sinkhorn_matrix_unique x y I hsol_inf hS
  have hratio_const : ∀ {v₁ v₂ : Fin l}, ColReach I v₁ v₂ →
      muInf v₁ / muS v₁ = muInf v₂ / muS v₂ := by
    intro v₁ v₂ hr
    induction hr with
    | refl => rfl
    | tail _ hedge ih =>
      rename_i va vb _
      obtain ⟨u, hua, hub⟩ := hedge
      have ha := congrFun (congrFun hmat_eq u) va
      have hb := congrFun (congrFun hmat_eq u) vb
      dsimp only [sinkhornCellMass, Matrix.of_apply] at ha hb
      rw [indicatorMatrix_of_eq_true hua, one_mul, one_mul] at ha
      rw [indicatorMatrix_of_eq_true hub, one_mul, one_mul] at hb
      refine ih.trans ?_
      rw [div_eq_div_iff (hS.2.1 va).ne' (hS.2.1 vb).ne']
      have hcross : lamInf u * (muInf va * muS vb - muInf vb * muS va) = 0 := by
        linear_combination muS vb * ha - muS va * hb
      linarith [(mul_eq_zero.mp hcross).resolve_left (hsol_inf.1 u).ne']
  -- Full-sequence convergence `sinkhornMu x y I → muInf` via squeeze on `mComp ≤ · ≤ MComp`.
  have hmu_tend : Tendsto (sinkhornMu x y I) atTop (𝓝 muInf) := by
    rw [tendsto_pi_nhds]
    intro v₀
    have hm_bdd : BddAbove (Set.range (mComp v₀)) :=
      ⟨MComp v₀ 0, by
        rintro _ ⟨n, rfl⟩
        exact ((Finset.inf'_le _ (hcomp_mem v₀)).trans
          (Finset.le_sup' (f := fun v ↦ sinkhornMu x y I n v / muS v) (hcomp_mem v₀))).trans
          (hM_anti v₀ (Nat.zero_le n))⟩
    have hM_bdd : BddBelow (Set.range (MComp v₀)) :=
      ⟨mComp v₀ 0, by
        rintro _ ⟨n, rfl⟩
        exact (hm_mono v₀ (Nat.zero_le n)).trans ((Finset.inf'_le _ (hcomp_mem v₀)).trans
          (Finset.le_sup' (f := fun v ↦ sinkhornMu x y I n v / muS v) (hcomp_mem v₀)))⟩
    have hm_tend : Tendsto (mComp v₀) atTop (𝓝 (⨆ n, mComp v₀ n)) :=
      tendsto_atTop_ciSup (hm_mono v₀) hm_bdd
    have hM_tend : Tendsto (MComp v₀) atTop (𝓝 (⨅ n, MComp v₀ n)) :=
      tendsto_atTop_ciInf (hM_anti v₀) hM_bdd
    -- Along `φ_sub`, both `mComp v₀` and `MComp v₀` converge to `muInf v₀ / muS v₀`!
    have hsub_ratio : ∀ v ∈ compSet v₀,
        Tendsto (fun n ↦ sinkhornMu x y I (φ_sub n) v / muS v) atTop
          (𝓝 (muInf v₀ / muS v₀)) := by
      intro v hv
      rw [hratio_const (Finset.mem_filter.mp hv).2]
      exact ((tendsto_pi_nhds.mp hφ_tend v).div_const (muS v))
    have hm_sub_tend : Tendsto (fun n ↦ mComp v₀ (φ_sub n)) atTop (𝓝 (muInf v₀ / muS v₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hall_ev : ∀ v ∈ compSet v₀, ∀ᶠ n in atTop,
          |sinkhornMu x y I (φ_sub n) v / muS v - muInf v₀ / muS v₀| < ε := fun v hv ↦ by
        simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp (hsub_ratio v hv)) ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_finset_all _ hall_ev)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · obtain ⟨v_min, hv_min, heq_min⟩ := Finset.exists_mem_eq_inf' (hcomp_ne v₀)
          (fun v ↦ sinkhornMu x y I (φ_sub n) v / muS v)
        change -ε < mComp v₀ (φ_sub n) - muInf v₀ / muS v₀
        dsimp only [mComp]; rw [heq_min]
        linarith [(abs_lt.mp (hN n hn v_min hv_min)).1]
      · have hle_v₀ : mComp v₀ (φ_sub n) ≤ sinkhornMu x y I (φ_sub n) v₀ / muS v₀ :=
          Finset.inf'_le _ (hcomp_mem v₀)
        linarith [(abs_lt.mp (hN n hn v₀ (hcomp_mem v₀))).2]
    have hM_sub_tend : Tendsto (fun n ↦ MComp v₀ (φ_sub n)) atTop (𝓝 (muInf v₀ / muS v₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hall_ev : ∀ v ∈ compSet v₀, ∀ᶠ n in atTop,
          |sinkhornMu x y I (φ_sub n) v / muS v - muInf v₀ / muS v₀| < ε := fun v hv ↦ by
        simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp (hsub_ratio v hv)) ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_finset_all _ hall_ev)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · have hge_v₀ : sinkhornMu x y I (φ_sub n) v₀ / muS v₀ ≤ MComp v₀ (φ_sub n) :=
          Finset.le_sup' (f := fun v ↦ sinkhornMu x y I (φ_sub n) v / muS v) (hcomp_mem v₀)
        linarith [(abs_lt.mp (hN n hn v₀ (hcomp_mem v₀))).1]
      · obtain ⟨v_max, hv_max, heq_max⟩ := Finset.exists_mem_eq_sup' (hcomp_ne v₀)
          (fun v ↦ sinkhornMu x y I (φ_sub n) v / muS v)
        change MComp v₀ (φ_sub n) - muInf v₀ / muS v₀ < ε
        dsimp only [MComp]; rw [heq_max]
        linarith [(abs_lt.mp (hN n hn v_max hv_max)).2]
    have hm_lim : (⨆ n, mComp v₀ n) = muInf v₀ / muS v₀ :=
      tendsto_nhds_unique (hm_tend.comp hφ_mono.tendsto_atTop) hm_sub_tend
    have hM_lim : (⨅ n, MComp v₀ n) = muInf v₀ / muS v₀ :=
      tendsto_nhds_unique (hM_tend.comp hφ_mono.tendsto_atTop) hM_sub_tend
    rw [hm_lim] at hm_tend
    rw [hM_lim] at hM_tend
    have hrat_tend : Tendsto (fun n ↦ sinkhornMu x y I n v₀ / muS v₀) atTop
        (𝓝 (muInf v₀ / muS v₀)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hm_tend hM_tend
        (fun n ↦ Finset.inf'_le _ (hcomp_mem v₀))
        (fun n ↦ Finset.le_sup' (f := fun v ↦ sinkhornMu x y I n v / muS v) (hcomp_mem v₀))
    simpa only [div_mul_cancel₀ _ (hS.2.1 v₀).ne'] using hrat_tend.mul_const (muS v₀)
  have hlam_succ_tend : Tendsto (fun n ↦ sinkhornLam x y I (n + 1)) atTop (𝓝 lamInf) := by
    rw [tendsto_pi_nhds]
    intro u
    change Tendsto (fun n ↦ x.step u / ∑ v, indicatorMatrix I u v * sinkhornMu x y I n v)
      atTop (𝓝 (x.step u / ∑ v, indicatorMatrix I u v * muInf v))
    exact tendsto_const_nhds.div
      (tendsto_finset_sum' _ fun v _ ↦ tendsto_const_nhds.mul (tendsto_pi_nhds.mp hmu_tend v))
      (hden_lam_pos hmuInf_pos u).ne'
  exact ⟨hlam_pos, hmu_pos, hrow_norm, hcol_norm, lamInf, muInf, hsol_inf,
    (tendsto_add_atTop_iff_nat 1).mp hlam_succ_tend, hmu_tend⟩

/-! ### 3. Lemma 4.11 (`r → 0` Limit of Algebraic Equations) & Remark 4.12 (Trigonometric Form) -/

/-- Projective rescaling `φ = 1 / (r * χ) ∈ OnePoint ℝ` (`∞` when `r * χ = 0`,
`6v_perm4.tex:970, 990`). -/
def chiToPhi (r c : ℝ) : OnePoint ℝ :=
  if r * c = 0 then ∞ else ((1 / (r * c) : ℝ) : OnePoint ℝ)

/-- Exact identity (`6v_perm4.tex:977-978`): for any `r ≠ 0` and any `χ₀, χ₁, ψ₀, ψ₁ : ℝ` (including
`χ₀ = 0` or `χ₁ = 0`), `projCrossRatio (chiToPhi r χ₀) (chiToPhi r χ₁) ψ₀ ψ₁` equals
`((1 - r * χ₀ * ψ₁) * (1 - r * χ₁ * ψ₀)) / ((1 - r * χ₀ * ψ₀) * (1 - r * χ₁ * ψ₁))`. -/
theorem projCrossRatio_chiToPhi {r : ℝ} (hr : r ≠ 0) (χ₀ χ₁ ψ₀ ψ₁ : ℝ) :
    projCrossRatio (chiToPhi r χ₀) (chiToPhi r χ₁) ψ₀ ψ₁ =
      ((1 - r * χ₀ * ψ₁) * (1 - r * χ₁ * ψ₀)) /
        ((1 - r * χ₀ * ψ₀) * (1 - r * χ₁ * ψ₁)) := by
  let sc : ℝ → ℝ := fun c ↦ if c = 0 then 1 else 1 / (r * c)
  have hsc_ne : ∀ c : ℝ, sc c ≠ 0 := fun c ↦ by
    dsimp only [sc]; split_ifs with hc
    · exact one_ne_zero
    · exact one_div_ne_zero (mul_ne_zero hr hc)
  have hdet : ∀ (c y : ℝ), projDet (y : OnePoint ℝ) (chiToPhi r c) =
      -(1 - r * c * y) * sc c := fun c y ↦ by
    dsimp only [chiToPhi, sc]
    by_cases hc : c = 0
    · simp [hc]
    · have hrc : r * c ≠ 0 := mul_ne_zero hr hc
      simp only [hrc, hc, ↓reduceIte, projDet_coe_coe]
      field_simp [hrc]; ring
  rw [projCrossRatio_def, hdet χ₀ ψ₁, hdet χ₁ ψ₀, hdet χ₀ ψ₀, hdet χ₁ ψ₁]
  have hs0 := hsc_ne χ₀
  have hs1 := hsc_ne χ₁
  have hnum : (-(1 - r * χ₀ * ψ₁) * sc χ₀) * (-(1 - r * χ₁ * ψ₀) * sc χ₁) =
      (sc χ₀ * sc χ₁) * ((1 - r * χ₀ * ψ₁) * (1 - r * χ₁ * ψ₀)) := by ring
  have hden : (-(1 - r * χ₀ * ψ₀) * sc χ₀) * (-(1 - r * χ₁ * ψ₁) * sc χ₁) =
      (sc χ₀ * sc χ₁) * ((1 - r * χ₀ * ψ₀) * (1 - r * χ₁ * ψ₁)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hs0 hs1)]

/-- Quadratic Taylor bound `|Real.log (1 - z) + z| ≤ 2 * z ^ 2` for `|z| ≤ 1 / 2`. -/
private lemma abs_log_one_sub_add_le_two_sq {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 - z) + z| ≤ 2 * z ^ 2 := by
  have hz_lu := abs_le.mp hz
  have h1mz : 1 / 2 ≤ 1 - z := by linarith [hz_lu.2]
  have hpos : 0 < 1 - z := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have h1 : -z ^ 2 / (1 - z) ≤ Real.log (1 - z) + z := by
      have hdiff : z - ((1 - z)⁻¹ - 1) = -z ^ 2 / (1 - z) := by
        rw [inv_eq_one_div]; field_simp [hpos.ne']; ring
      linarith
    have h2 : z ^ 2 / (1 - z) ≤ 2 * z ^ 2 := by
      rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg z]
    rw [neg_div] at h1
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg z]

/-- **Lemma 4.11 (`Lemma_r_to_0` single cross-ratio limit, `6v_perm4.tex:976-981`)**: for any
families `χ₀, χ₁, ψ₀, ψ₁ : ℝ → ℝ` converging to `c₀, c₁, p₀, p₁` as `r → 0`,
`(1 / r) * log(projCrossRatio (chiToPhi r (χ₀ r)) (chiToPhi r (χ₁ r)) (ψ₀ r) (ψ₁ r))` converges to
`(c₁ - c₀) * (p₁ - p₀)` along `𝓝[≠] 0`. -/
theorem lemma_r_to_0_crossRatio {χ₀ χ₁ ψ₀ ψ₁ : ℝ → ℝ} {c₀ c₁ p₀ p₁ : ℝ}
    (hχ₀ : Tendsto χ₀ (𝓝[≠] 0) (𝓝 c₀)) (hχ₁ : Tendsto χ₁ (𝓝[≠] 0) (𝓝 c₁))
    (hψ₀ : Tendsto ψ₀ (𝓝[≠] 0) (𝓝 p₀)) (hψ₁ : Tendsto ψ₁ (𝓝[≠] 0) (𝓝 p₁)) :
    Tendsto (fun r ↦ (1 / r) * Real.log
        (projCrossRatio (chiToPhi r (χ₀ r)) (chiToPhi r (χ₁ r)) (ψ₀ r) (ψ₁ r)))
      (𝓝[≠] 0) (𝓝 ((c₁ - c₀) * (p₁ - p₀))) := by
  have hr_id : Tendsto (fun r : ℝ ↦ r) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds fun ⦃_⦄ a ↦ a
  have hlog_lin : ∀ {g : ℝ → ℝ} {L : ℝ}, Tendsto g (𝓝[≠] 0) (𝓝 L) →
      Tendsto (fun r ↦ (1 / r) * Real.log (1 - r * g r)) (𝓝[≠] 0) (𝓝 (-L)) ∧
      (∀ᶠ r in 𝓝[≠] 0, 0 < 1 - r * g r) := by
    intro g L hg
    have hrg0 : Tendsto (fun r ↦ r * g r) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hr_id.mul hg
    have hev_half : ∀ᶠ r in 𝓝[≠] 0, |r * g r| ≤ 1 / 2 := by
      have hlt : ∀ᶠ r in 𝓝[≠] 0, |r * g r - 0| < 1 / 2 := by
        simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hrg0 (1 / 2) (by norm_num)
      exact hlt.mono fun r hr ↦ (by simpa only [sub_zero] using hr.le)
    have hev_pos : ∀ᶠ r in 𝓝[≠] 0, 0 < 1 - r * g r :=
      hev_half.mono fun r hr ↦ by linarith [(abs_le.mp hr).2]
    refine ⟨?_, hev_pos⟩
    have herr_zero : Tendsto (fun r ↦ (1 / r) * (Real.log (1 - r * g r) + r * g r))
        (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r ↦ 2 * |r| * (g r) ^ 2) ?_ ?_
      · filter_upwards [hev_half, self_mem_nhdsWithin] with r hr hne
        have hne' : r ≠ 0 := hne
        rw [Real.norm_eq_abs, abs_mul, abs_one_div, one_div]
        have hq := abs_log_one_sub_add_le_two_sq hr
        have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr (abs_nonneg r))
        have hrhs : |r|⁻¹ * (2 * (r * g r) ^ 2) = 2 * |r| * (g r) ^ 2 := by
          have hr2 : (r * g r) ^ 2 = |r| ^ 2 * (g r) ^ 2 := by rw [mul_pow, sq_abs]
          rw [hr2]
          field_simp [abs_ne_zero.mpr hne']
        exact hrhs ▸ hmul
      · have habs0 : Tendsto (fun r : ℝ ↦ |r|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        rw [show (𝓝 (0 : ℝ)) = 𝓝 ((2 * 0) * L ^ 2) by ring_nf]
        exact (habs0.const_mul 2).mul (hg.pow 2)
    have hmain : Tendsto (fun r ↦ (1 / r) * (Real.log (1 - r * g r) + r * g r) - g r)
        (𝓝[≠] 0) (𝓝 (-L)) := by
      simpa only [zero_sub] using herr_zero.sub hg
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hne
    have hne' : r ≠ 0 := hne
    field_simp [hne']; ring
  obtain ⟨t01, p01⟩ := hlog_lin (hχ₀.mul hψ₁)
  obtain ⟨t10, p10⟩ := hlog_lin (hχ₁.mul hψ₀)
  obtain ⟨t00, p00⟩ := hlog_lin (hχ₀.mul hψ₀)
  obtain ⟨t11, p11⟩ := hlog_lin (hχ₁.mul hψ₁)
  have hcomb := ((t01.add t10).sub t00).sub t11
  have hlim_eq : (-(c₀ * p₁) + -(c₁ * p₀) - -(c₀ * p₀) - -(c₁ * p₁)) =
      (c₁ - c₀) * (p₁ - p₀) := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, p01, p10, p00, p11] with r hr h1 h2 h3 h4
  have hr' : r ≠ 0 := hr
  rw [projCrossRatio_chiToPhi hr']
  simp only [mul_assoc]
  rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
  ring

/-- **Lemma 4.11 (`Lemma_r_to_0`, `6v_perm4.tex:969-983`)**: if for all nonzero `r` near `0`,
`(χ_r, ψ_r)` solves `eq_poly_1` and `eq_poly_2` under `φ(x_u) = chiToPhi r (χ_r u)` and
`(χ_r, ψ_r) → (χ₀, ψ₀)` as `r → 0`, then `lam u := χ₀ u.succ - χ₀ u.castSucc` and
`mu v := ψ₀ v.succ - ψ₀ v.castSucc` satisfy `eq_stochasticity_condition_1` and
`eq_stochasticity_condition_2`. -/
theorem lemma_r_to_0 {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (I : Matrix (Fin k) (Fin l) Bool)
    {χ : ℝ → Fin (k + 1) → ℝ} {ψ : ℝ → Fin (l + 1) → ℝ}
    {χ₀ : Fin (k + 1) → ℝ} {ψ₀ : Fin (l + 1) → ℝ}
    (hχ : ∀ i, Tendsto (fun r ↦ χ r i) (𝓝[≠] 0) (𝓝 (χ₀ i)))
    (hψ : ∀ j, Tendsto (fun r ↦ ψ r j) (𝓝[≠] 0) (𝓝 (ψ₀ j)))
    (hpoly1 : ∀ᶠ r in 𝓝[≠] 0, ∀ u : Fin k,
      Real.exp (r * x.step u) =
        ∏ v : Fin l, if I u v = true then
          projCrossRatio (chiToPhi r (χ r u.castSucc)) (chiToPhi r (χ r u.succ))
            (ψ r v.castSucc) (ψ r v.succ)
        else 1)
    (hpoly2 : ∀ᶠ r in 𝓝[≠] 0, ∀ v : Fin l,
      Real.exp (r * y.step v) =
        ∏ u : Fin k, if I u v = true then
          projCrossRatio (chiToPhi r (χ r u.castSucc)) (chiToPhi r (χ r u.succ))
            (ψ r v.castSucc) (ψ r v.succ)
        else 1) :
    let lam : Fin k → ℝ := fun u ↦ χ₀ u.succ - χ₀ u.castSucc
    let mu : Fin l → ℝ := fun v ↦ ψ₀ v.succ - ψ₀ v.castSucc
    (∀ u : Fin k, x.step u = ∑ v : Fin l, indicatorMatrix I u v * lam u * mu v) ∧
    (∀ v : Fin l, y.step v = ∑ u : Fin k, indicatorMatrix I u v * lam u * mu v) := by
  intro lam mu
  have hr_id : Tendsto (fun r : ℝ ↦ r) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds fun ⦃_⦄ a ↦ a
  -- Near `r = 0`, every `projCrossRatio (chiToPhi r (χ r u.castSucc)) ...` is `> 0`!
  have hcr_pos_ev : ∀ (u : Fin k) (v : Fin l), ∀ᶠ r in 𝓝[≠] 0,
      0 < projCrossRatio (chiToPhi r (χ r u.castSucc)) (chiToPhi r (χ r u.succ))
        (ψ r v.castSucc) (ψ r v.succ) := fun u v ↦ by
    have hcr_tend : Tendsto (fun r ↦
        ((1 - r * χ r u.castSucc * ψ r v.succ) * (1 - r * χ r u.succ * ψ r v.castSucc)) /
          ((1 - r * χ r u.castSucc * ψ r v.castSucc) * (1 - r * χ r u.succ * ψ r v.succ)))
        (𝓝[≠] 0) (𝓝 1) := by
      have hf : ∀ (a : ℝ → ℝ) (b : ℝ → ℝ) (la lb : ℝ),
          Tendsto a (𝓝[≠] 0) (𝓝 la) → Tendsto b (𝓝[≠] 0) (𝓝 lb) →
          Tendsto (fun r ↦ 1 - r * a r * b r) (𝓝[≠] 0) (𝓝 1) := fun a b la lb ha hb ↦ by
        rw [show (𝓝 (1 : ℝ)) = 𝓝 (1 - 0 * la * lb) by ring_nf]
        exact tendsto_const_nhds.sub ((hr_id.mul ha).mul hb)
      rw [show (𝓝 (1 : ℝ)) = 𝓝 ((1 * 1) / (1 * 1)) by norm_num]
      exact ((hf _ _ _ _ (hχ u.castSucc) (hψ v.succ)).mul
        (hf _ _ _ _ (hχ u.succ) (hψ v.castSucc))).div
        ((hf _ _ _ _ (hχ u.castSucc) (hψ v.castSucc)).mul
          (hf _ _ _ _ (hχ u.succ) (hψ v.succ))) (by norm_num)
    filter_upwards [(tendsto_order.mp hcr_tend).1 (1 / 2) (by norm_num),
      self_mem_nhdsWithin] with r hr_gt hne
    have hne' : r ≠ 0 := hne
    rw [projCrossRatio_chiToPhi hne']
    linarith
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hrhs_tend : Tendsto (fun r ↦ ∑ v : Fin l,
        if I u v = true then
          (1 / r) * Real.log (projCrossRatio (chiToPhi r (χ r u.castSucc))
            (chiToPhi r (χ r u.succ)) (ψ r v.castSucc) (ψ r v.succ))
        else 0) (𝓝[≠] 0) (𝓝 (∑ v : Fin l, indicatorMatrix I u v * lam u * mu v)) := by
      refine tendsto_finset_sum' _ fun v _ ↦ ?_
      cases hIuv : I u v
      · rw [indicatorMatrix_of_eq_false hIuv]; simp
      · rw [indicatorMatrix_of_eq_true hIuv, one_mul]; simp only [↓reduceIte]
        exact lemma_r_to_0_crossRatio (hχ u.castSucc) (hχ u.succ) (hψ v.castSucc) (hψ v.succ)
    have hlhs_ev : (fun r ↦ ∑ v : Fin l,
        if I u v = true then
          (1 / r) * Real.log (projCrossRatio (chiToPhi r (χ r u.castSucc))
            (chiToPhi r (χ r u.succ)) (ψ r v.castSucc) (ψ r v.succ))
        else 0) =ᶠ[𝓝[≠] 0] fun _ ↦ x.step u := by
      filter_upwards [hpoly1, self_mem_nhdsWithin,
        eventually_finset_all Finset.univ fun v _ ↦ hcr_pos_ev u v] with r hp1 hr hpos_all
      have hr' : r ≠ 0 := hr
      have hlog_eq := congrArg (fun z ↦ (1 / r) * Real.log z) (hp1 u)
      rw [Real.log_exp, ← mul_assoc, one_div_mul_cancel hr', one_mul] at hlog_eq
      rw [hlog_eq, Real.log_prod fun v _ ↦ by
        split_ifs
        · exact (hpos_all v (Finset.mem_univ v)).ne'
        · exact one_ne_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hlhs_ev.symm) hrhs_tend
  · have hrhs_tend : Tendsto (fun r ↦ ∑ u : Fin k,
        if I u v = true then
          (1 / r) * Real.log (projCrossRatio (chiToPhi r (χ r u.castSucc))
            (chiToPhi r (χ r u.succ)) (ψ r v.castSucc) (ψ r v.succ))
        else 0) (𝓝[≠] 0) (𝓝 (∑ u : Fin k, indicatorMatrix I u v * lam u * mu v)) := by
      refine tendsto_finset_sum' _ fun u _ ↦ ?_
      cases hIuv : I u v
      · rw [indicatorMatrix_of_eq_false hIuv]; simp
      · rw [indicatorMatrix_of_eq_true hIuv, one_mul]; simp only [↓reduceIte]
        exact lemma_r_to_0_crossRatio (hχ u.castSucc) (hχ u.succ) (hψ v.castSucc) (hψ v.succ)
    have hlhs_ev : (fun r ↦ ∑ u : Fin k,
        if I u v = true then
          (1 / r) * Real.log (projCrossRatio (chiToPhi r (χ r u.castSucc))
            (chiToPhi r (χ r u.succ)) (ψ r v.castSucc) (ψ r v.succ))
        else 0) =ᶠ[𝓝[≠] 0] fun _ ↦ y.step v := by
      filter_upwards [hpoly2, self_mem_nhdsWithin,
        eventually_finset_all Finset.univ fun u _ ↦ hcr_pos_ev u v] with r hp2 hr hpos_all
      have hr' : r ≠ 0 := hr
      have hlog_eq := congrArg (fun z ↦ (1 / r) * Real.log z) (hp2 v)
      rw [Real.log_exp, ← mul_assoc, one_div_mul_cancel hr', one_mul] at hlog_eq
      rw [hlog_eq, Real.log_prod fun u _ ↦ by
        split_ifs
        · exact (hpos_all u (Finset.mem_univ u)).ne'
        · exact one_ne_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hlhs_ev.symm) hrhs_tend

/-- Cosine cross-ratio factor in Remark 4.12 (`eq_poly_1_tr`, `eq_poly_2_tr`,
`6v_perm4.tex:1033-1035`). -/
def trigCrossRatio (r ρ₀ ρ₁ θ₀ θ₁ : ℝ) : ℝ :=
  (Real.cos (Real.sqrt r * (θ₁ + ρ₀)) * Real.cos (Real.sqrt r * (θ₀ + ρ₁))) /
    (Real.cos (Real.sqrt r * (θ₁ + ρ₁)) * Real.cos (Real.sqrt r * (θ₀ + ρ₀)))

/-- **Remark 4.12 (`eq_poly_1_tr`, `eq_poly_2_tr`, `6v_perm4.tex:1028-1036`)**: under the circle
stereographic parameterization `φ_u = chiToPhi 1 (tan(√r ρ_u))` and `ψ_v = tan(√r θ_v)`, whenever
`cos(√r ρ_{u-1}), cos(√r ρ_u), cos(√r θ_{v-1}), cos(√r θ_v) ≠ 0`, `projCrossRatio` equals
`trigCrossRatio r ρ_{u-1} ρ_u θ_{v-1} θ_v`. -/
theorem remark_trigonometric_poly {r ρ₀ ρ₁ θ₀ θ₁ : ℝ}
    (hcρ₀ : Real.cos (Real.sqrt r * ρ₀) ≠ 0) (hcρ₁ : Real.cos (Real.sqrt r * ρ₁) ≠ 0)
    (hcθ₀ : Real.cos (Real.sqrt r * θ₀) ≠ 0) (hcθ₁ : Real.cos (Real.sqrt r * θ₁) ≠ 0) :
    projCrossRatio (chiToPhi 1 (Real.tan (Real.sqrt r * ρ₀)))
      (chiToPhi 1 (Real.tan (Real.sqrt r * ρ₁)))
      (Real.tan (Real.sqrt r * θ₀)) (Real.tan (Real.sqrt r * θ₁)) =
      trigCrossRatio r ρ₀ ρ₁ θ₀ θ₁ := by
  rw [projCrossRatio_chiToPhi one_ne_zero]
  dsimp only [trigCrossRatio]
  have hcos_add : ∀ a b : ℝ, Real.cos (Real.sqrt r * a) ≠ 0 → Real.cos (Real.sqrt r * b) ≠ 0 →
      Real.cos (Real.sqrt r * (b + a)) =
        Real.cos (Real.sqrt r * b) * Real.cos (Real.sqrt r * a) *
          (1 - 1 * Real.tan (Real.sqrt r * a) * Real.tan (Real.sqrt r * b)) := by
    intro a b hca hcb
    rw [mul_add, Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hca, hcb]
  rw [hcos_add ρ₀ θ₁ hcρ₀ hcθ₁, hcos_add ρ₁ θ₀ hcρ₁ hcθ₀,
    hcos_add ρ₁ θ₁ hcρ₁ hcθ₁, hcos_add ρ₀ θ₀ hcρ₀ hcθ₀]
  have hnum : (Real.cos (Real.sqrt r * θ₁) * Real.cos (Real.sqrt r * ρ₀) *
        (1 - 1 * Real.tan (Real.sqrt r * ρ₀) * Real.tan (Real.sqrt r * θ₁))) *
      (Real.cos (Real.sqrt r * θ₀) * Real.cos (Real.sqrt r * ρ₁) *
        (1 - 1 * Real.tan (Real.sqrt r * ρ₁) * Real.tan (Real.sqrt r * θ₀))) =
      (Real.cos (Real.sqrt r * ρ₀) * Real.cos (Real.sqrt r * ρ₁) *
        Real.cos (Real.sqrt r * θ₀) * Real.cos (Real.sqrt r * θ₁)) *
      ((1 - 1 * Real.tan (Real.sqrt r * ρ₀) * Real.tan (Real.sqrt r * θ₁)) *
        (1 - 1 * Real.tan (Real.sqrt r * ρ₁) * Real.tan (Real.sqrt r * θ₀))) := by ring
  have hden : (Real.cos (Real.sqrt r * θ₁) * Real.cos (Real.sqrt r * ρ₁) *
        (1 - 1 * Real.tan (Real.sqrt r * ρ₁) * Real.tan (Real.sqrt r * θ₁))) *
      (Real.cos (Real.sqrt r * θ₀) * Real.cos (Real.sqrt r * ρ₀) *
        (1 - 1 * Real.tan (Real.sqrt r * ρ₀) * Real.tan (Real.sqrt r * θ₀))) =
      (Real.cos (Real.sqrt r * ρ₀) * Real.cos (Real.sqrt r * ρ₁) *
        Real.cos (Real.sqrt r * θ₀) * Real.cos (Real.sqrt r * θ₁)) *
      ((1 - 1 * Real.tan (Real.sqrt r * ρ₀) * Real.tan (Real.sqrt r * θ₀)) *
        (1 - 1 * Real.tan (Real.sqrt r * ρ₁) * Real.tan (Real.sqrt r * θ₁))) := by ring
  rw [hnum, hden, mul_div_mul_left _ _
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hcρ₀ hcρ₁) hcθ₀) hcθ₁)]

/-- Quartic Taylor bound `|Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4` for all `x ∈ ℝ`. -/
private lemma abs_cos_sub_quad_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 := by
  have hlo : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hsin_lb : ∀ t ≥ (0 : ℝ), t - t ^ 3 / 2 ≤ Real.sin t := fun t ht ↦ by
    exact image_le_of_deriv_right_le_deriv_boundary
      (f := fun s : ℝ ↦ s - s ^ 3 / 2) (f' := fun s : ℝ ↦ 1 - 3 * s ^ 2 / 2)
      (B := Real.sin) (B' := Real.cos)
      (continuous_id.sub ((continuous_pow 3).div_const 2)).continuousOn
      (fun s _ ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 2) (1 - 3 * s ^ 2 / 2) s := by
          convert (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 2) using 1
        exact hd.hasDerivWithinAt)
      (by simp)
      Real.continuous_sin.continuousOn
      (fun s _ ↦ (Real.hasDerivAt_sin s).hasDerivWithinAt)
      (fun s _ ↦ (by linarith [sq_nonneg s] : 1 - 3 * s ^ 2 / 2 ≤ 1 - s ^ 2 / 2).trans
        Real.one_sub_sq_div_two_le_cos)
      (a := 0) (b := t) ⟨ht, le_rfl⟩
  have hhi_nonneg : ∀ t ≥ (0 : ℝ), Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 := fun t ht ↦ by
    exact image_le_of_deriv_right_le_deriv_boundary
      (f := Real.cos) (f' := fun s ↦ -Real.sin s)
      (B := fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4) (B' := fun s : ℝ ↦ -s + 4 * s ^ 3)
      Real.continuous_cos.continuousOn
      (fun s _ ↦ (Real.hasDerivAt_cos s).hasDerivWithinAt)
      (by norm_num)
      ((continuous_const.sub ((continuous_pow 2).div_const 2)).add (continuous_pow 4)).continuousOn
      (fun s _ ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4) (-s + 4 * s ^ 3) s := by
          convert ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            (hasDerivAt_pow 4 s) using 1; ring
        exact hd.hasDerivWithinAt)
      (fun s hs ↦ by linarith [hsin_lb s hs.1, pow_nonneg hs.1 3])
      (a := 0) (b := t) ⟨ht, le_rfl⟩
  have hhi : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 := by
    have h := hhi_nonneg |x| (abs_nonneg x)
    have habs4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    rwa [Real.cos_abs, sq_abs, habs4] at h
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Remark 4.12 (`6v_perm4.tex:1037` `r → 0⁺` limit)**: using `cos(x) = 1 - x² / 2 + O(x⁴)`,
`(1 / r) * Real.log (trigCrossRatio r ρ₀ ρ₁ θ₀ θ₁)` converges to `(ρ₁ - ρ₀) * (θ₁ - θ₀)` as
`r → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_trigCrossRatio_log (ρ₀ ρ₁ θ₀ θ₁ : ℝ) :
    Tendsto (fun r ↦ (1 / r) * Real.log (trigCrossRatio r ρ₀ ρ₁ θ₀ θ₁))
      (𝓝[>] 0) (𝓝 ((ρ₁ - ρ₀) * (θ₁ - θ₀))) := by
  have hlog_cos : ∀ c : ℝ,
      Tendsto (fun r ↦ (1 / r) * Real.log (Real.cos (Real.sqrt r * c)))
        (𝓝[>] 0) (𝓝 (-(c ^ 2 / 2))) ∧
      (∀ᶠ r in 𝓝[>] 0, 0 < Real.cos (Real.sqrt r * c)) := by
    intro c
    have hsqrt0 : Tendsto (fun r : ℝ ↦ Real.sqrt r * c) (𝓝[>] 0) (𝓝 0) := by
      rw [show (𝓝 (0 : ℝ)) = 𝓝 (Real.sqrt 0 * c) by simp]
      exact (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds
    have hev_small : ∀ᶠ r in 𝓝[>] 0, |Real.sqrt r * c| ≤ 1 / 2 := by
      have hlt : ∀ᶠ r in 𝓝[>] 0, |Real.sqrt r * c - 0| < 1 / 2 := by
        simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hsqrt0 (1 / 2) (by norm_num)
      exact hlt.mono fun r hr ↦ (by simpa only [sub_zero] using hr.le)
    have hev_pos : ∀ᶠ r in 𝓝[>] 0, 0 < Real.cos (Real.sqrt r * c) :=
      hev_small.mono fun r hr ↦ by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt r * c)
        have hsq : (Real.sqrt r * c) ^ 2 ≤ 1 / 4 := by
          have habs := sq_le_sq.mpr (by simpa using hr : |Real.sqrt r * c| ≤ |1 / 2|)
          linarith
        linarith
    refine ⟨?_, hev_pos⟩
    have herr_cos : ∀ {x : ℝ}, |x| ≤ 1 / 2 →
        |Real.log (Real.cos x) + x ^ 2 / 2| ≤ 3 * x ^ 4 := by
      intro x hx
      let z := 1 - Real.cos x
      have hx_sq : x ^ 2 ≤ 1 / 4 := by
        have h1 : |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
        rw [sq_abs] at h1; linarith
      have hz_diff : |z - x ^ 2 / 2| ≤ x ^ 4 := by
        have heq : z - x ^ 2 / 2 = -(Real.cos x - (1 - x ^ 2 / 2)) := by dsimp [z]; ring
        rw [heq, abs_neg]; exact abs_cos_sub_quad_le x
      have hz_abs : |z| ≤ 1 / 2 := by
        have hx4 : x ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg x]
        have htri := abs_add_le (z - x ^ 2 / 2) (x ^ 2 / 2)
        rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at htri
        linarith
      have hlog_bd := abs_log_one_sub_add_le_two_sq hz_abs
      have h1mz : 1 - z = Real.cos x := by dsimp [z]; ring
      rw [h1mz] at hlog_bd
      have htri2 := abs_add_le (Real.log (Real.cos x) + z) (x ^ 2 / 2 - z)
      have hsum_eq : (Real.log (Real.cos x) + z) + (x ^ 2 / 2 - z) =
          Real.log (Real.cos x) + x ^ 2 / 2 := by ring
      rw [hsum_eq, abs_sub_comm] at htri2
      have hz_nonneg : 0 ≤ z := by dsimp [z]; linarith [Real.cos_le_one x]
      have hz_le_sq : z ≤ x ^ 2 / 2 := by
        dsimp [z]; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
      have hz2 : z ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
      linarith
    have herr_tend : Tendsto (fun r ↦
        (1 / r) * (Real.log (Real.cos (Real.sqrt r * c)) + (Real.sqrt r * c) ^ 2 / 2))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r ↦ 3 * c ^ 4 * r) ?_ ?_
      · filter_upwards [hev_small, self_mem_nhdsWithin] with r hr hr_pos
        have hr_p : 0 < r := hr_pos
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hr_p)]
        have hbd := mul_le_mul_of_nonneg_left (herr_cos hr) (one_div_pos.mpr hr_p).le
        have hrhs : (1 / r) * (3 * (Real.sqrt r * c) ^ 4) = 3 * c ^ 4 * r := by
          have h4 : (Real.sqrt r * c) ^ 4 = (Real.sqrt r ^ 2) ^ 2 * c ^ 4 := by ring
          rw [h4, Real.sq_sqrt hr_p.le]
          field_simp [hr_p.ne']
        exact hrhs ▸ hbd
      · rw [show (𝓝 (0 : ℝ)) = 𝓝 (3 * c ^ 4 * 0) by ring_nf]
        exact (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (3 * c ^ 4)
    have hmain : Tendsto (fun r ↦
        (1 / r) * (Real.log (Real.cos (Real.sqrt r * c)) + (Real.sqrt r * c) ^ 2 / 2) - c ^ 2 / 2)
        (𝓝[>] 0) (𝓝 (-(c ^ 2 / 2))) := by
      simpa only [zero_sub] using herr_tend.sub tendsto_const_nhds
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr_pos
    have hr_p : 0 < r := hr_pos
    rw [mul_pow, Real.sq_sqrt hr_p.le]
    field_simp [hr_p.ne']; ring
  obtain ⟨t1, p1⟩ := hlog_cos (θ₁ + ρ₀)
  obtain ⟨t2, p2⟩ := hlog_cos (θ₀ + ρ₁)
  obtain ⟨t3, p3⟩ := hlog_cos (θ₁ + ρ₁)
  obtain ⟨t4, p4⟩ := hlog_cos (θ₀ + ρ₀)
  have hcomb := ((t1.add t2).sub t3).sub t4
  have hlim_eq : (-((θ₁ + ρ₀) ^ 2 / 2) + -((θ₀ + ρ₁) ^ 2 / 2) -
      -((θ₁ + ρ₁) ^ 2 / 2) - -((θ₀ + ρ₀) ^ 2 / 2)) = (ρ₁ - ρ₀) * (θ₁ - θ₀) := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [p1, p2, p3, p4] with r h1 h2 h3 h4
  dsimp only [trigCrossRatio]
  rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
  ring

end Papers.arxiv_2408_14446
end
