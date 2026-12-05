module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03537.Divergence
public import Papers.arxiv_2403_03537.MethodOfTypes

/-!
# Ellipsoid Sublevel Sandwiches, KKT Minimization, and Empirical-Type Rounding

Divergence sublevel balls and coordinate ellipsoids, uniform asymptotic ball sandwiches
(`Lemma \ref{lemmaball}` and `Lemma \ref{lemmaballw}`), exact ellipsoid linear minimization
(`Lemma \ref{lemmaoptm}`), and empirical-type lattice approximation inside shrinking ellipsoids
(`Lemma \ref{type}`) for `arXiv:2403.03537`.

## Main declarations

* `Papers.«arxiv-2403.03537».divBall`, `quadBall`, `closedQuadBall`,
  `quadBall_subset_closedQuadBall`, `closedQuadBall_mono`.
* `Papers.«arxiv-2403.03537».divBall_subset_closedQuadBall_eventually`,
  `closedQuadBall_subset_divBall_eventually`.
* `Papers.«arxiv-2403.03537».ellipsoidOptStep`, `ellipsoidOptMargin`, `ellipsoidOptMargin_pos`,
  `posPMFCoord_add_ellipsoidOptStep_mem`, `ellipsoidOptPMF`, `ellipsoidOptPMF_mem_closedQuadBall`,
  `klLinearApprox_ellipsoidOptPMF`, `le_klLinearApprox_of_mem_closedQuadBall`.
* `Papers.«arxiv-2403.03537».exists_empiricalType_approx_ellipsoidOpt`.

## Source correspondence

* `part1proof.tex`: `\eqref{eq:klball}`, `\label{lemmaball}`,
  `\eqref{eq:index3a}`--`\eqref{eq:index4a}`, `\label{lemmaoptm}`,
  `\eqref{eq:min1}`--`\eqref{eq:minprobb}`.
* `part2proof.tex`: `\label{lemmaballw}`, `\label{type}`, `\eqref{eq:hfunbound}`.
* `apdxD_optim.tex`: `\eqref{eq:mp2}`--`\eqref{eq:minprob5}`;
  `apdxE_type.tex`: `\eqref{eq:z9}`--`\eqref{eq:zz}`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

variable {k : ℕ}

/-! ### 1. Divergence balls and coordinate ellipsoids -/

/-- Divergence sublevel ball $\mathcal{B}_{D, P}(r) = \{ T \in \mathcal{P} : D(T \Vert P) < r \}$
(`\eqref{eq:klball}`). -/
def divBall {k : ℕ} (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k) (r : ℝ) : Set (PosPMF k) :=
  { T | D T P < r }

/-- Definitional expansion of `Papers.«arxiv-2403.03537».divBall`. -/
theorem divBall_def {k : ℕ} (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k) (r : ℝ) :
    divBall D P r = { T | D T P < r } := by rw [divBall]

@[simp, grind =]
theorem mem_divBall_iff {k : ℕ} {D : PosPMF k → PosPMF k → ℝ} {P T : PosPMF k} {r : ℝ} :
    T ∈ divBall D P r ↔ D T P < r := by rw [divBall]; rfl

/-- Open coordinate ellipsoid $\mathcal{B}_{\bm{A}}(r) =
\{ T \in \mathcal{P} :
  (\mathbf{T} - \mathbf{P})^{\mathsf{T}} \bm{A} (\mathbf{T} - \mathbf{P}) < r \}$
(`part1proof.tex:62`). -/
def quadBall {k : ℕ} (_hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (P : PosPMF k)
    (r : ℝ) : Set (PosPMF k) :=
  { T | ⟪posPMFCoord T - posPMFCoord P, A.toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ < r }

/-- Definitional expansion of `Papers.«arxiv-2403.03537».quadBall`. -/
theorem quadBall_def {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (P : PosPMF k) (r : ℝ) :
    quadBall hk A P r = { T |
      ⟪posPMFCoord T - posPMFCoord P,
        A.toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ < r } := by
  rw [quadBall]

@[simp, grind =]
theorem mem_quadBall_iff {k : ℕ} {hk : 2 ≤ k} {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    {P T : PosPMF k} {r : ℝ} :
    T ∈ quadBall hk A P r ↔
      ⟪posPMFCoord T - posPMFCoord P, A.toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ < r := by
  rw [quadBall]; rfl

/-- Closed coordinate ellipsoid $\bar{\mathcal{B}}_{\bm{A}}(r) =
\{ T \in \mathcal{P} :
  (\mathbf{T} - \mathbf{P})^{\mathsf{T}} \bm{A} (\mathbf{T} - \mathbf{P}) \le r \}$
(`part1proof.tex:63`). -/
def closedQuadBall {k : ℕ} (_hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (P : PosPMF k) (r : ℝ) : Set (PosPMF k) :=
  { T | ⟪posPMFCoord T - posPMFCoord P, A.toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ ≤ r }

/-- Definitional expansion of `Papers.«arxiv-2403.03537».closedQuadBall`. -/
theorem closedQuadBall_def {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (P : PosPMF k) (r : ℝ) :
    closedQuadBall hk A P r = { T |
      ⟪posPMFCoord T - posPMFCoord P,
        A.toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ ≤ r } := by
  rw [closedQuadBall]

@[simp, grind =]
theorem mem_closedQuadBall_iff {k : ℕ} {hk : 2 ≤ k} {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    {P T : PosPMF k} {r : ℝ} :
    T ∈ closedQuadBall hk A P r ↔
      ⟪posPMFCoord T - posPMFCoord P, A.toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ ≤ r := by
  rw [closedQuadBall]; rfl

/-- Every open coordinate ellipsoid is contained in the corresponding closed ellipsoid. -/
theorem quadBall_subset_closedQuadBall {k : ℕ} (hk : 2 ≤ k)
    (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (P : PosPMF k) (r : ℝ) :
    quadBall hk A P r ⊆ closedQuadBall hk A P r :=
  fun _ hT ↦ mem_closedQuadBall_iff.mpr (le_of_lt (mem_quadBall_iff.mp hT))

/-- Monotonicity of `closedQuadBall` with respect to the radius `r`. -/
theorem closedQuadBall_mono {k : ℕ} (hk : 2 ≤ k)
    (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (P : PosPMF k) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedQuadBall hk A P r₁ ⊆ closedQuadBall hk A P r₂ :=
  fun _ hT ↦ mem_closedQuadBall_iff.mpr (le_trans (mem_closedQuadBall_iff.mp hT) hr)

/-! ### 2. Rayleigh–Ritz bounds and uniform quadratic ball sandwiches -/

private lemma exists_rayleigh_bounds {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∃ lam_min lam_max : ℝ, 0 < lam_min ∧ lam_min ≤ lam_max ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        lam_min * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ ∧
          ⟪v, A.toEuclideanLin v⟫ ≤ lam_max * ‖v‖ ^ 2 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
      (show Continuous q from Continuous.inner continuous_id
        A.toEuclideanLin.continuous_of_finiteDimensional).continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp hv₀_mem; simp [WithLp.ofLp_injective 2 h] at hnorm
  have hmin_pos : 0 < q v₀ := by
    simpa [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm] using hA.dotProduct_mulVec_pos hv₀_ne
  let A_clm := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
  refine ⟨q v₀, max ‖A_clm‖ (q v₀), hmin_pos, le_max_right _ _, fun v ↦ ⟨?_, ?_⟩⟩
  · by_cases hv : v = 0; · subst hv; simp [q]
    · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_ge : q v₀ ≤ q ((‖v‖⁻¹) • v) := hv₀_min (by simp [norm_smul, hnv_pos.ne'])
      rw [show q ((‖v‖⁻¹) • v) = (‖v‖ ^ 2)⁻¹ * q v by
        simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hnv_pos.ne']] at hu_ge
      exact (mul_le_mul_of_nonneg_right hu_ge (sq_nonneg _)).trans_eq
        (by dsimp [q]; field_simp [hnv_pos.ne'])
  · have h_op : ⟪v, A.toEuclideanLin v⟫ ≤ ‖A_clm‖ * ‖v‖ ^ 2 :=
      (le_abs_self _).trans <| (abs_real_inner_le_norm v (A_clm v)).trans <|
        (mul_le_mul_of_nonneg_left (A_clm.le_opNorm v) (norm_nonneg v)).trans_eq (by ring)
    exact h_op.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

private lemma tendsto_const_div_nat_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    (tendsto_const_nhds (x := C)).mul tendsto_one_div_atTop_nhds_zero_nat

private lemma tendsto_const_div_sqrt_nat_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / √(n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ (le_max_left b 0).trans
        (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn)))⟩
  simpa using tendsto_const_nhds.div_atTop hsqrt

private lemma eventually_le_const_div_nat_of_isBigO {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ))) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, f n ≤ B / (n : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := hf.bound; refine ⟨max B₀ 1, by positivity, ?_⟩
  filter_upwards [hB₀] with n hn
  have hnonneg : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnonneg] at hn
  exact (le_abs_self _).trans <| hn.trans <|
    (mul_le_mul_of_nonneg_right (le_max_left B₀ 1) hnonneg).trans_eq (mul_one_div _ _)

private lemma sqrt_div_nat_cube_eq (B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    (√(B / (n : ℝ))) ^ 3 = (B * √B) / ((n : ℝ) * √(n : ℝ)) := by
  rw [Real.sqrt_div hB, div_pow, show (√B) ^ 3 = B * √B by
    rw [pow_succ, Real.sq_sqrt hB], show (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) by
    rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]]

/-- **Lemma `lemmaball`** (`part1proof.tex:66-84`, `\eqref{eq:klchi}`): for positive
`r n = O(1/n)`, $\mathcal{B}_{D, P}(r_n)$ is eventually contained in
$\bar{\mathcal{B}}_{\bm{A}_{D, P}}(r_n + M n^{-3/2})$. -/
theorem divBall_subset_closedQuadBall_eventually {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    (r : ℕ → ℝ) (hr_pos : ∀ n, 0 < r n) (hr_bigO : r =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ))) :
    ∃ M > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      divBall D P (r n) ⊆
        closedQuadBall hk (divergenceMatrix hk D P) P (r n + M / ((n : ℝ) * √(n : ℝ))) := by
  obtain ⟨C, hC_pos, r₀, hr₀_pos, h_diam⟩ := exists_norm_sub_posPMFCoord_le_mul_sqrt hD P
  obtain ⟨δ, hδ_pos, M₀, hM₀_pos, h_tay⟩ := exists_div_sub_quadForm_le_cube hD P
  obtain ⟨B, hB_pos, h_r_le⟩ := eventually_le_const_div_nat_of_isBigO hr_bigO
  let M := M₀ * C ^ 3 * (B * √B)
  have hM_pos : 0 < M := mul_pos (mul_pos hM₀_pos (pow_pos hC_pos 3))
    (mul_pos hB_pos (Real.sqrt_pos.mpr hB_pos))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (h_r_le.and
    (((tendsto_const_div_nat_zero B).eventually (gt_mem_nhds hr₀_pos)).and
      ((tendsto_const_div_sqrt_nat_zero (C * √B)).eventually (gt_mem_nhds hδ_pos)))))
  refine ⟨M, hM_pos, N₁, fun n hn T hT ↦ ?_⟩
  obtain ⟨hn1, hr_n_le, hB_r₀, hδ_n⟩ := hN₁ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_le : ‖posPMFCoord T - posPMFCoord P‖ ≤ (C * √B) / √(n : ℝ) :=
    ((h_diam (r n) ⟨hr_pos n, lt_of_le_of_lt hr_n_le hB_r₀⟩ T (mem_divBall_iff.mp hT)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr_n_le) hC_pos.le)).trans_eq
      (by rw [Real.sqrt_div hB_pos.le, mul_div_assoc])
  have h_rem := (abs_sub_le_iff.mp (h_tay T (lt_of_le_of_lt hnorm_le hδ_n))).2
  have h_cube : M₀ * ‖posPMFCoord T - posPMFCoord P‖ ^ 3 ≤ M / ((n : ℝ) * √(n : ℝ)) := by
    calc M₀ * ‖posPMFCoord T - posPMFCoord P‖ ^ 3
        ≤ M₀ * ((C * √B) / √(n : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3) hM₀_pos.le
      _ = M₀ * C ^ 3 * (√(B / (n : ℝ))) ^ 3 := by rw [Real.sqrt_div hB_pos.le]; ring
      _ = M / ((n : ℝ) * √(n : ℝ)) := by
          rw [sqrt_div_nat_cube_eq B hB_pos.le n]; dsimp [M]; ring
  rw [mem_closedQuadBall_iff]; linarith [mem_divBall_iff.mp hT]

/-- **Lemma `lemmaballw`** (`part2proof.tex:98-117`, `\eqref{eq:klchiw}`): for `r_eps n = O(1/n)`,
the shrunk coordinate ellipsoid $\bar{\mathcal{B}}_{\bm{A}_{D, P}}(r^\epsilon_n - M'_1 n^{-3/2})$
is eventually contained in the divergence sublevel ball $\mathcal{B}_{D, P}(r^\epsilon_n)$. -/
theorem closedQuadBall_subset_divBall_eventually {k : ℕ} (hk : 2 ≤ k)
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (P : PosPMF k)
    (r_eps : ℕ → ℝ) (hr_bigO : r_eps =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ))) :
    ∃ M₁' > 0, ∃ N₁' : ℕ, ∀ n ≥ N₁',
      closedQuadBall hk (divergenceMatrix hk D P) P
          (r_eps n - M₁' / ((n : ℝ) * √(n : ℝ))) ⊆
        divBall D P (r_eps n) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  obtain ⟨lam_min, _, hlam_pos, _, h_rr⟩ := exists_rayleigh_bounds (posDef_divergenceMatrix hD P)
  obtain ⟨δ, hδ_pos, M₀, hM₀_pos, h_tay⟩ := exists_div_sub_quadForm_le_cube hD P
  obtain ⟨B, hB_pos, h_r_le⟩ := eventually_le_const_div_nat_of_isBigO hr_bigO
  let K := √(B / lam_min); let M₁' := M₀ * K ^ 3 + 1
  obtain ⟨N₁', hN₁'⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (h_r_le.and
    ((tendsto_const_div_sqrt_nat_zero K).eventually (gt_mem_nhds hδ_pos))))
  refine ⟨M₁', by positivity, N₁', fun n hn T hT ↦ ?_⟩
  obtain ⟨hn1, hr_n_le, hδ_n⟩ := hN₁' n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_quad_le : ⟪posPMFCoord T - posPMFCoord P,
      (divergenceMatrix hk D P).toEuclideanLin (posPMFCoord T - posPMFCoord P)⟫ ≤
      r_eps n - M₁' / ((n : ℝ) * √(n : ℝ)) := mem_closedQuadBall_iff.mp hT
  have hnorm_le : ‖posPMFCoord T - posPMFCoord P‖ ≤ K / √(n : ℝ) := by
    have hsq_le : ‖posPMFCoord T - posPMFCoord P‖ ^ 2 ≤ (B / lam_min) / (n : ℝ) := by
      have h1 : lam_min * ‖posPMFCoord T - posPMFCoord P‖ ^ 2 ≤ B / (n : ℝ) := by
        linarith [(h_rr (posPMFCoord T - posPMFCoord P)).1,
          show (0 : ℝ) < M₁' / ((n : ℝ) * √(n : ℝ)) by positivity]
      rw [div_div, mul_comm lam_min]
      refine (le_div_iff₀ (mul_pos hn_pos hlam_pos)).mpr ?_
      have h2 := (le_div_iff₀ hn_pos).mp h1
      linarith [show (n : ℝ) * ‖posPMFCoord T - posPMFCoord P‖ ^ 2 * lam_min =
        lam_min * ‖posPMFCoord T - posPMFCoord P‖ ^ 2 * (n : ℝ) by ring]
    exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)).trans_eq
      (Real.sqrt_div (by positivity) _)
  have h_rem := (abs_sub_le_iff.mp (h_tay T (lt_of_le_of_lt hnorm_le hδ_n))).1
  have h_cube : M₀ * ‖posPMFCoord T - posPMFCoord P‖ ^ 3 < M₁' / ((n : ℝ) * √(n : ℝ)) := by
    have h1 : M₀ * ‖posPMFCoord T - posPMFCoord P‖ ^ 3 ≤ (M₀ * K ^ 3) / ((n : ℝ) * √(n : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3)
        hM₀_pos.le).trans_eq ?_
      rw [div_pow, show (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) by
        rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]]; ring
    exact lt_of_le_of_lt h1 (div_lt_div_of_pos_right (by dsimp [M₁']; linarith) (by positivity))
  rw [mem_divBall_iff]; linarith

/-! ### 3. Ellipsoid linear minimization (`Lemma \ref{lemmaoptm}`) -/

/-- Optimal coordinate displacement $\mathbf{x}^* =
-\frac{\sqrt{\tilde{r}}}{\sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}^{-1} \mathbf{c}}}
\bm{A}^{-1} \mathbf{c}$ (`\eqref{eq:kkts8}`). -/
def ellipsoidOptStep {k : ℕ} (_hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (c : EuclideanSpace ℝ (Fin (k - 1))) (r_tilde : ℝ) : EuclideanSpace ℝ (Fin (k - 1)) :=
  (-(√r_tilde / √⟪c, A⁻¹.toEuclideanLin c⟫)) • A⁻¹.toEuclideanLin c

/-- Definitional expansion of `Papers.«arxiv-2403.03537».ellipsoidOptStep`. -/
theorem ellipsoidOptStep_def {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (c : EuclideanSpace ℝ (Fin (k - 1))) (r_tilde : ℝ) :
    ellipsoidOptStep hk A c r_tilde =
      (-(√r_tilde / √⟪c, A⁻¹.toEuclideanLin c⟫)) • A⁻¹.toEuclideanLin c := by
  rw [ellipsoidOptStep]

/-- Boundary margin constant $\tau = \max\{\tau_1, \tau_2\}$
(`\eqref{eq:index3a}`--`\eqref{eq:index4a}`). -/
def ellipsoidOptMargin {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (c : EuclideanSpace ℝ (Fin (k - 1))) : ℝ :=
  let b := A⁻¹.toEuclideanLin c
  max (max 0 (-∑ i : Fin (k - 1), b i))
    (max 0 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ b))

/-- Definitional expansion of `Papers.«arxiv-2403.03537».ellipsoidOptMargin`. -/
theorem ellipsoidOptMargin_def {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (c : EuclideanSpace ℝ (Fin (k - 1))) :
    ellipsoidOptMargin hk A c =
      let b := A⁻¹.toEuclideanLin c
      max (max 0 (-∑ i : Fin (k - 1), b i))
        (max 0 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ b)) := by
  rw [ellipsoidOptMargin]

private lemma toEuclideanLin_inv_apply_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin c) = c := by
  simpa only [Matrix.toEuclideanCLM_apply] using
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA.det_pos.ne' c

private lemma inv_toEuclideanLin_ne_zero_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) :
    A⁻¹.toEuclideanLin c ≠ 0 := by
  intro hb0; apply hc; rw [← toEuclideanLin_inv_apply_posDef hA c, hb0, map_zero]

private lemma inner_inv_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) :
    0 < ⟪c, A⁻¹.toEuclideanLin c⟫ := by
  have hofLp : c.ofLp ≠ 0 := fun h ↦ hc (WithLp.ofLp_injective 2 h)
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, star_trivial, mul_comm] using hA.inv.dotProduct_mulVec_pos hofLp

/-- Strict positivity $\tau > 0$ (`part1proof.tex:150-152`) whenever `A.PosDef` and `c ≠ 0`. -/
theorem ellipsoidOptMargin_pos {k : ℕ} (hk : 2 ≤ k) {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hA : A.PosDef) {c : EuclideanSpace ℝ (Fin (k - 1))} (hc : c ≠ 0) :
    0 < ellipsoidOptMargin hk A c := by
  rw [ellipsoidOptMargin_def]; dsimp only
  let b := A⁻¹.toEuclideanLin c
  have hb_ne : b ≠ 0 := inv_toEuclideanLin_ne_zero_of_posDef hA hc
  by_cases hpos : ∃ j : Fin (k - 1), 0 < b j
  · obtain ⟨j, hj⟩ := hpos
    exact lt_of_lt_of_le (lt_of_lt_of_le hj (Finset.le_sup' b (Finset.mem_univ j)))
      ((le_max_right _ _).trans (le_max_right _ _))
  · push Not at hpos
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin (k - 1), b j₀ ≠ 0 := by
      by_contra! hall; exact hb_ne (by ext i; exact hall i)
    have hsum_lt : ∑ i : Fin (k - 1), b i < 0 := by
      rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ j₀)]
      linarith [lt_of_le_of_ne (hpos j₀) hj₀_ne,
        Finset.sum_nonpos (s := Finset.univ.erase j₀) fun i _ ↦ hpos i]
    exact lt_of_lt_of_le (neg_pos.mpr hsum_lt) ((le_max_right _ _).trans (le_max_left _ _))

/-- Interior simplex membership $\mathbf{P} + \mathbf{x}^* \in \Xi$ (`apdxD_optim.tex:53-80`)
under $\sqrt{\tilde{r}} < (\psi / \tau) \sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}^{-1} \mathbf{c}}$. -/
theorem posPMFCoord_add_ellipsoidOptStep_mem {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hA : A.PosDef) (P Q : PosPMF k) (hPQ : P ≠ Q)
    {r_tilde : ℝ} (_hr_pos : 0 < r_tilde)
    (hr_lt : √r_tilde <
      (P.minProb (by omega) / ellipsoidOptMargin hk A (logRatioCoord hk P Q)) *
        √⟪logRatioCoord hk P Q, A⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫) :
    posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde ∈
      simplexChartDomain k := by
  let c := logRatioCoord hk P Q
  have hc_ne : c ≠ 0 := fun h ↦ hPQ ((logRatioCoord_eq_zero_iff hk P Q).mp h)
  let b := A⁻¹.toEuclideanLin c
  let q := ⟪c, b⟫; have hq_pos : 0 < q := inner_inv_pos_of_posDef hA hc_ne
  let τ := ellipsoidOptMargin hk A c; have hτ_pos : 0 < τ := ellipsoidOptMargin_pos hk hA hc_ne
  let ψ := P.minProb (by omega); have hψ_pos : 0 < ψ := P.minProb_pos (by omega)
  have hratio_lt : √r_tilde / √q < ψ / τ :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr hq_pos)).mpr hr_lt
  rw [mem_simplexChartDomain]; refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, ellipsoidOptStep_def, PiLp.smul_apply, smul_eq_mul,
      posPMFCoord_apply]
    by_cases hbi : b i ≤ 0
    · have hnonneg : 0 ≤ -(√r_tilde / √q) * b i := by
        rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hbi)
      linarith [P.real_pos ⟨i.val, by omega⟩]
    · push Not at hbi
      have hbi_le_τ : b i ≤ τ :=
        (Finset.le_sup' b (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hmul : (√r_tilde / √q) * b i < (ψ / τ) * b i := mul_lt_mul_of_pos_right hratio_lt hbi
      have hτ_le : (ψ / τ) * b i ≤ ψ := (div_mul_eq_mul_div _ _ _).trans_le
        ((div_le_iff₀ hτ_pos).mpr (mul_le_mul_of_nonneg_left hbi_le_τ hψ_pos.le))
      linarith [P.minProb_le_real (by omega) ⟨i.val, by omega⟩]
  · simp only [PiLp.add_apply, ellipsoidOptStep_def, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_P : ∑ i : Fin (k - 1), posPMFCoord P i = 1 - P.real ⟨k - 1, by omega⟩ := by
      linarith [sum_posPMFCoord_add_last (Nat.le_of_succ_le hk) P]
    rw [hsum_P]
    by_cases hsum_b : 0 ≤ ∑ i : Fin (k - 1), b i
    · have hnonpos : -(√r_tilde / √q) * ∑ i : Fin (k - 1), b i ≤ 0 := by
        rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum_b)
      linarith [P.real_pos ⟨k - 1, by omega⟩]
    · push Not at hsum_b
      have hneg_le_τ : -∑ i : Fin (k - 1), b i ≤ τ := (le_max_right _ _).trans (le_max_left _ _)
      have hmul :
          (√r_tilde / √q) * (-∑ i : Fin (k - 1), b i) < (ψ / τ) * (-∑ i : Fin (k - 1), b i) :=
        mul_lt_mul_of_pos_right hratio_lt (neg_pos.mpr hsum_b)
      have hτ_le : (ψ / τ) * (-∑ i : Fin (k - 1), b i) ≤ ψ := (div_mul_eq_mul_div _ _ _).trans_le
        ((div_le_iff₀ hτ_pos).mpr (mul_le_mul_of_nonneg_left hneg_le_τ hψ_pos.le))
      linarith [P.minProb_le_real (by omega) ⟨k - 1, by omega⟩]

/-- Minimizing distribution $\Gamma^* \in \mathcal{P}$ (`\eqref{eq:minproba}`) with coordinates
$\mathbf{\Gamma}^* = \mathbf{P} + \mathbf{x}^*$. -/
def ellipsoidOptPMF {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (P Q : PosPMF k) (r_tilde : ℝ)
    (hmem : posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde ∈
      simplexChartDomain k) : PosPMF k :=
  posPMFOfCoord (by omega)
    (posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde) hmem

/-- Definitional expansion of `Papers.«arxiv-2403.03537».ellipsoidOptPMF`. -/
theorem ellipsoidOptPMF_def {k : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)
    (P Q : PosPMF k) (r_tilde : ℝ)
    (hmem : posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde ∈
      simplexChartDomain k) :
    ellipsoidOptPMF hk A P Q r_tilde hmem =
      posPMFOfCoord (by omega)
        (posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde) hmem := by
  rw [ellipsoidOptPMF]

@[simp, grind =]
theorem posPMFCoord_ellipsoidOptPMF {k : ℕ} (hk : 2 ≤ k)
    (A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (P Q : PosPMF k) (r_tilde : ℝ)
    (hmem : posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde ∈
      simplexChartDomain k) :
    posPMFCoord (ellipsoidOptPMF hk A P Q r_tilde hmem) =
      posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde := by
  rw [ellipsoidOptPMF_def, posPMFCoord_posPMFOfCoord]

private theorem quadForm_ellipsoidOptStep {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ (Fin (k - 1))} (hc : c ≠ 0) {r_tilde : ℝ} (hr : 0 ≤ r_tilde) :
    ⟪ellipsoidOptStep hk A c r_tilde,
      A.toEuclideanLin (ellipsoidOptStep hk A c r_tilde)⟫ = r_tilde := by
  let q := ⟪c, A⁻¹.toEuclideanLin c⟫; have hq_pos : 0 < q := inner_inv_pos_of_posDef hA hc
  rw [ellipsoidOptStep_def]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
    toEuclideanLin_inv_apply_posDef hA c]
  have hq' : ⟪A⁻¹.toEuclideanLin c, c⟫ = q := real_inner_comm _ _
  rw [hq']
  calc (-(√r_tilde / √q)) * ((-(√r_tilde / √q)) * q)
      = ((√r_tilde) ^ 2 / (√q) ^ 2) * q := by ring
    _ = r_tilde := by rw [Real.sq_sqrt hr, Real.sq_sqrt hq_pos.le, div_mul_cancel₀ _ hq_pos.ne']

/-- **Lemma `lemmaoptm` (feasibility)**: the KKT optimizer `ellipsoidOptPMF` lies in
`closedQuadBall hk A P r_tilde` (in fact on its boundary). -/
theorem ellipsoidOptPMF_mem_closedQuadBall {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hA : A.PosDef) (P Q : PosPMF k) (hPQ : P ≠ Q)
    {r_tilde : ℝ} (hr : 0 ≤ r_tilde)
    (hmem : posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde ∈
      simplexChartDomain k) :
    ellipsoidOptPMF hk A P Q r_tilde hmem ∈ closedQuadBall hk A P r_tilde := by
  have hc_ne : logRatioCoord hk P Q ≠ 0 := fun h ↦ hPQ ((logRatioCoord_eq_zero_iff hk P Q).mp h)
  rw [mem_closedQuadBall_iff, posPMFCoord_ellipsoidOptPMF, add_sub_cancel_left]
  exact (quadForm_ellipsoidOptStep hk hA hc_ne hr).le

/-- **Lemma `lemmaoptm` (optimal value, `\eqref{eq:min1}`)**:
$\ell(\Gamma^*) = -\sqrt{\tilde{r}} \sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}^{-1} \mathbf{c}}$. -/
theorem klLinearApprox_ellipsoidOptPMF {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hA : A.PosDef) (P Q : PosPMF k) (hPQ : P ≠ Q)
    {r_tilde : ℝ} (_hr : 0 ≤ r_tilde)
    (hmem : posPMFCoord P + ellipsoidOptStep hk A (logRatioCoord hk P Q) r_tilde ∈
      simplexChartDomain k) :
    klLinearApprox P Q (ellipsoidOptPMF hk A P Q r_tilde hmem) =
      -√r_tilde * √⟪logRatioCoord hk P Q, A⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ := by
  let c := logRatioCoord hk P Q
  have hc_ne : c ≠ 0 := fun h ↦ hPQ ((logRatioCoord_eq_zero_iff hk P Q).mp h)
  let q := ⟪c, A⁻¹.toEuclideanLin c⟫; have hq_pos : 0 < q := inner_inv_pos_of_posDef hA hc_ne
  rw [klLinearApprox_eq_inner hk, posPMFCoord_ellipsoidOptPMF, add_sub_cancel_left,
    ellipsoidOptStep_def, real_inner_smul_right]
  calc -(√r_tilde / √q) * q = -(√r_tilde / √q) * (√q * √q) := by rw [Real.mul_self_sqrt hq_pos.le]
    _ = -√r_tilde * √q := by field_simp [(Real.sqrt_pos.mpr hq_pos).ne']

private lemma inner_toEuclideanLin_symm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A j i = A i j := by simpa using congrFun (congrFun hA.isHermitian i) j
  rw [hij]; ring

/-- **Lemma `lemmaoptm` (global lower bound over $\bar{\mathcal{B}}_{\bm{A}}(\tilde{r})$)**:
for every $\Gamma \in \bar{\mathcal{B}}_{\bm{A}}(\tilde{r})$,
$-\sqrt{\tilde{r}} \sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}^{-1} \mathbf{c}} \le \ell(\Gamma)$. -/
theorem le_klLinearApprox_of_mem_closedQuadBall {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hA : A.PosDef) (P Q : PosPMF k)
    {r_tilde : ℝ} (hr : 0 ≤ r_tilde) {Γ : PosPMF k}
    (hΓ : Γ ∈ closedQuadBall hk A P r_tilde) :
    -√r_tilde * √⟪logRatioCoord hk P Q, A⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫ ≤
      klLinearApprox P Q Γ := by
  let c := logRatioCoord hk P Q
  rw [klLinearApprox_eq_inner hk]
  by_cases hc : c = 0
  · simp [c, hc]
  · have hq_pos : 0 < ⟪c, A⁻¹.toEuclideanLin c⟫ := inner_inv_pos_of_posDef hA hc
    let x := posPMFCoord Γ - posPMFCoord P; let y := A⁻¹.toEuclideanLin c
    let a := ⟪x, A.toEuclideanLin x⟫; let b := ⟪c, x⟫; let d := ⟪c, y⟫
    have hpoly : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * d := fun t ↦ by
      have h_nonneg : 0 ≤ ⟪x + t • y, A.toEuclideanLin (x + t • y)⟫ := by
        by_cases hxy0 : (x + t • y).ofLp = 0
        · simp [WithLp.ofLp_injective 2 hxy0]
        · simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            dotProduct, star_trivial, mul_comm] using (hA.dotProduct_mulVec_pos hxy0).le
      have hyA_y : ⟪y, A.toEuclideanLin y⟫ = d := by
        rw [toEuclideanLin_inv_apply_posDef hA, real_inner_comm]
      have hxy : ⟪x, A.toEuclideanLin y⟫ = b := by
        rw [toEuclideanLin_inv_apply_posDef hA, real_inner_comm]
      have hyA_x : ⟪y, A.toEuclideanLin x⟫ = b :=
        (inner_toEuclideanLin_symm_of_posDef hA y x).trans hxy
      have hexp : ⟪x + t • y, A.toEuclideanLin (x + t • y)⟫ = a + 2 * t * b + t ^ 2 * d := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, hyA_x, hyA_y, hxy]
        dsimp [a, b, d]; ring
      linarith
    have hdisc : b ^ 2 ≤ a * d := by
      have h1 := hpoly (-b / d)
      have h2 : a + 2 * (-b / d) * b + (-b / d) ^ 2 * d = a - b ^ 2 / d := by
        field_simp [hq_pos.ne']; ring
      rw [h2, sub_nonneg, div_le_iff₀ hq_pos] at h1; linarith
    have hsq_le : (-b) ^ 2 ≤ (√r_tilde * √d) ^ 2 := by
      rw [neg_sq, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hq_pos.le]
      exact hdisc.trans (mul_le_mul_of_nonneg_right (mem_closedQuadBall_iff.mp hΓ) hq_pos.le)
    have h_abs : -b ≤ √r_tilde * √d := (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    change -√r_tilde * √d ≤ b; linarith

/-! ### 4. Empirical-type lattice approximation inside the ellipsoid (`Lemma \ref{type}`) -/

private lemma exists_pmf_of_pos_counts {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (c_nat : Fin k → ℕ) (hc_pos : ∀ i : Fin k, 1 ≤ c_nat i) (hc_sum : ∑ i : Fin k, c_nat i = n) :
    ∃ (P_star : PMF (Fin k)) (P_star_pos : PosPMF k),
      P_star_pos.toPMF = P_star ∧ P_star ∈ empiricalTypeSet (by omega) n ∧
      ∀ i : Fin k, P_star_pos.real i = (c_nat i : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_star_pos := PosPMF.mkOfReal (fun i ↦ (c_nat i : ℝ) / (n : ℝ))
    (fun i ↦ div_pos (Nat.cast_pos.mpr (by have := hc_pos i; omega)) hn_pos)
    (by rw [← Finset.sum_div, ← Nat.cast_sum, hc_sum, div_self hn_pos.ne'])
  exact ⟨P_star_pos.toPMF, P_star_pos, rfl,
    (mem_empiricalTypeSet_iff_exists_count (by omega) hn).mpr
      ⟨c_nat, hc_sum, fun i ↦ PosPMF.real_mkOfReal _ _ _ i⟩,
    fun i ↦ PosPMF.real_mkOfReal _ _ _ i⟩

/-- **Lemma `type`** (`part2proof.tex:143-159`, `apdxE_type.tex:1-227`): for any `A.PosDef`,
distinct `P ≠ Q`, and radius sequence `r_bar n = Θ(1/n)`, there exist `N_tilde : ℕ` and `κ > 0`
such that for all `n ≥ N_tilde` there is an empirical type `P_star ∈ \mathcal{P}_n` supported on
all `k` symbols (`P_star_pos : PosPMF k`) lying in $\bar{\mathcal{B}}_{\bm{A}}(\bar{r}_n)$ whose
linearized objective approximates the continuous ellipsoid minimum within `κ / n`. -/
theorem exists_empiricalType_approx_ellipsoidOpt {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hA : A.PosDef) (P Q : PosPMF k) (hPQ : P ≠ Q)
    (r_bar : ℕ → ℝ)
    (hr_bar : ∃ c₁ c₂, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ≤ r_bar n ∧ r_bar n ≤ c₂ / (n : ℝ)) :
    ∃ N_tilde : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ n ≥ N_tilde,
      ∃ P_star : PMF (Fin k), ∃ P_star_pos : PosPMF k,
        P_star_pos.toPMF = P_star ∧
        P_star ∈ empiricalTypeSet (by omega) n ∧
        P_star_pos ∈ closedQuadBall hk A P (r_bar n) ∧
        |(n : ℝ) *
          (-√(r_bar n) * √⟪logRatioCoord hk P Q, A⁻¹.toEuclideanLin (logRatioCoord hk P Q)⟫) -
          (n : ℝ) * klLinearApprox P Q P_star_pos| ≤ κ := by
  have : NeZero (k - 1) := ⟨by omega⟩
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hr_ev⟩ := hr_bar
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁₂
  obtain ⟨_, lam_max, hlam_min_pos, hlam_le, h_rr⟩ := exists_rayleigh_bounds hA
  have hlam_max_pos : 0 < lam_max := lt_of_lt_of_le hlam_min_pos hlam_le
  let c := logRatioCoord hk P Q
  have hc_ne : c ≠ 0 := fun h ↦ hPQ ((logRatioCoord_eq_zero_iff hk P Q).mp h)
  let b := A⁻¹.toEuclideanLin c; let q := ⟪c, b⟫
  have hq_pos : 0 < q := inner_inv_pos_of_posDef hA hc_ne
  let d_dim : ℝ := ((k - 1 : ℕ) : ℝ); have hd_pos : 0 < d_dim := Nat.cast_pos.mpr (by omega)
  let α_bar : ℕ → ℝ := fun n ↦ 2 * lam_max * d_dim / (c₁ * (n : ℝ))
  let x_star : ℕ → EuclideanSpace ℝ (Fin (k - 1)) := fun n ↦ ellipsoidOptStep hk A c (r_bar n)
  let B_coord : Fin (k - 1) → ℝ := fun i ↦ (√c₂ / √q) * |b i|
  let B_sum : ℝ := ∑ i : Fin (k - 1), B_coord i
  let ψ := P.minProb (by omega); have hψ_pos : 0 < ψ := P.minProb_pos (by omega)
  have h_α_small : ∀ᶠ n : ℕ in atTop, α_bar n < 1 := by
    have hfn : α_bar = fun n : ℕ ↦ (2 * lam_max * d_dim / c₁) / (n : ℝ) := by
      ext n; dsimp [α_bar]; ring
    rw [hfn]; exact (tendsto_const_div_nat_zero _).eventually (gt_mem_nhds one_pos)
  have h_coord_small : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (k - 1), B_coord i / √(n : ℝ) ≤ ψ / 2 :=
    Filter.eventually_all.mpr fun i ↦
      ((tendsto_const_div_sqrt_nat_zero (B_coord i)).eventually
        (gt_mem_nhds (half_pos hψ_pos))).mono fun _ hn ↦ hn.le
  have h_inv_small : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ ψ / 2 :=
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hψ_pos))).mono
      fun _ hn ↦ hn.le
  have h_tail_small : ∀ᶠ n : ℕ in atTop, B_sum / √(n : ℝ) + d_dim / (n : ℝ) < ψ := by
    have hlim : Tendsto (fun n : ℕ ↦ B_sum / √(n : ℝ) + d_dim / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_sqrt_nat_zero B_sum).add (tendsto_const_div_nat_zero d_dim)
    exact hlim.eventually (gt_mem_nhds hψ_pos)
  obtain ⟨N_tilde, hN_tilde⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hr_ev.and (h_α_small.and
      (h_coord_small.and (h_inv_small.and h_tail_small)))))
  let κ : ℝ := 1 + ∑ i : Fin (k - 1), |c i| * ((2 * lam_max * d_dim / c₁) * B_coord i + 1)
  refine ⟨N_tilde, κ, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨hn1, ⟨hr_lb, hr_ub⟩, hα_lt1, hcoord_n, hinv_n, htail_n⟩ := hN_tilde n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r_bar n := lt_of_lt_of_le (div_pos hc₁_pos hn_pos) hr_lb
  have hα_pos : 0 < α_bar n := by dsimp [α_bar]; positivity
  have hx_bound : ∀ i : Fin (k - 1), |x_star n i| ≤ B_coord i / √(n : ℝ) := fun i ↦ by
    simp only [x_star, ellipsoidOptStep_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_div, abs_of_nonneg (Real.sqrt_nonneg _), B_coord]
    have hsqrt_le : √(r_bar n) ≤ √c₂ / √(n : ℝ) :=
      (Real.sqrt_le_sqrt hr_ub).trans_eq (Real.sqrt_div hc₂_pos.le _)
    calc √(r_bar n) / √q * |b i| ≤ (√c₂ / √(n : ℝ)) / √q * |b i| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
            (abs_nonneg _)
      _ = (√c₂ / √q * |b i|) / √(n : ℝ) := by ring
  let Γ_bar : EuclideanSpace ℝ (Fin (k - 1)) := posPMFCoord P + (1 - α_bar n) • x_star n
  let dir : EuclideanSpace ℝ (Fin (k - 1)) := A.toEuclideanLin (x_star n)
  let cnt : Fin (k - 1) → ℤ := fun i ↦
    if 0 < dir i then ⌊(n : ℝ) * Γ_bar i⌋ else ⌈(n : ℝ) * Γ_bar i⌉
  let δ_vec : EuclideanSpace ℝ (Fin (k - 1)) :=
    (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦ (cnt i : ℝ) - (n : ℝ) * Γ_bar i
  have hδ_props : ∀ i : Fin (k - 1), |δ_vec i| < 1 ∧ δ_vec i * dir i ≤ 0 := fun i ↦ by
    change |(cnt i : ℝ) - (n : ℝ) * Γ_bar i| < 1 ∧ ((cnt i : ℝ) - (n : ℝ) * Γ_bar i) * dir i ≤ 0
    dsimp [cnt]; split_ifs with hdir
    · have hle := Int.floor_le ((n : ℝ) * Γ_bar i)
      have hlt := Int.lt_floor_add_one ((n : ℝ) * Γ_bar i)
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hdir.le⟩
    · push Not at hdir
      have hge := Int.le_ceil ((n : ℝ) * Γ_bar i)
      have hlt := Int.ceil_lt_add_one ((n : ℝ) * Γ_bar i)
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hdir⟩
  have hΓ_bar_lb : ∀ i : Fin (k - 1), 1 / (n : ℝ) ≤ Γ_bar i := fun i ↦ by
    have hPi : ψ ≤ posPMFCoord P i := P.minProb_le_real (by omega) ⟨i.val, by omega⟩
    have hterm : |(1 - α_bar n) * x_star n i| ≤ ψ / 2 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hx_bound i)).trans
        (hcoord_n i)
    change 1 / (n : ℝ) ≤ posPMFCoord P i + (1 - α_bar n) * x_star n i
    linarith [(abs_le.mp hterm).1, hinv_n]
  have hcnt_pos : ∀ i : Fin (k - 1), 1 ≤ cnt i := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * Γ_bar i := by
      have hmul := mul_le_mul_of_nonneg_left (hΓ_bar_lb i) hn_pos.le
      rwa [mul_one_div_cancel hn_pos.ne'] at hmul
    dsimp [cnt]; split_ifs
    · exact Int.le_floor.mpr (by exact_mod_cast h1)
    · exact Int.ceil_pos.mpr (by linarith)
  have hcnt_sum_lt : ∑ i : Fin (k - 1), (cnt i).toNat < n := by
    suffices hreal : ∑ i : Fin (k - 1), (cnt i : ℝ) < (n : ℝ) by
      have hcast : ((∑ i : Fin (k - 1), (cnt i).toNat : ℕ) : ℝ) < (n : ℝ) := by
        rw [Nat.cast_sum]; convert hreal using 2 with i
        exact_mod_cast Int.toNat_of_nonneg (by linarith [hcnt_pos i])
      exact_mod_cast hcast
    have hδ_sum : ∑ i : Fin (k - 1), δ_vec i ≤ d_dim :=
      (Finset.sum_le_sum fun i _ ↦ (abs_lt.mp (hδ_props i).1).2.le).trans_eq (by simp [d_dim])
    have hx_sum : (n : ℝ) * ((1 - α_bar n) * ∑ i : Fin (k - 1), x_star n i) ≤
        (n : ℝ) * (B_sum / √(n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      calc (1 - α_bar n) * ∑ i : Fin (k - 1), x_star n i
          ≤ 1 * ∑ i : Fin (k - 1), |x_star n i| := by
            by_cases hs : 0 ≤ ∑ i : Fin (k - 1), x_star n i
            · exact mul_le_mul (by linarith)
                (Finset.sum_le_sum fun i _ ↦ le_abs_self _) hs zero_le_one
            · push Not at hs
              have hnonpos : (1 - α_bar n) * ∑ i : Fin (k - 1), x_star n i ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) hs.le
              linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
                abs_nonneg (x_star n i)]
        _ ≤ B_sum / √(n : ℝ) := by
            dsimp [B_sum]; rw [one_mul, Finset.sum_div]
            exact Finset.sum_le_sum fun i _ ↦ hx_bound i
    have hsum_P : (n : ℝ) * ∑ i : Fin (k - 1), posPMFCoord P i =
        (n : ℝ) - (n : ℝ) * P.real ⟨k - 1, by omega⟩ := by
      rw [show ∑ i : Fin (k - 1), posPMFCoord P i = 1 - P.real ⟨k - 1, by omega⟩ by
        linarith [sum_posPMFCoord_add_last (Nat.le_of_succ_le hk) P]]; ring
    have h_expand : ∑ i : Fin (k - 1), (cnt i : ℝ) =
        (n : ℝ) * (∑ i : Fin (k - 1), posPMFCoord P i) +
          (n : ℝ) * ((1 - α_bar n) * ∑ i : Fin (k - 1), x_star n i) +
          ∑ i : Fin (k - 1), δ_vec i := by
      simp_rw [show ∀ i : Fin (k - 1), (cnt i : ℝ) = (n : ℝ) * Γ_bar i + δ_vec i from
        fun i ↦ by change (cnt i : ℝ) = (n : ℝ) * Γ_bar i + ((cnt i : ℝ) - (n : ℝ) * Γ_bar i); ring]
      simp only [Γ_bar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
    have h_div_lt : (B_sum / √(n : ℝ) + d_dim / (n : ℝ)) * (n : ℝ) <
        P.real ⟨k - 1, by omega⟩ * (n : ℝ) :=
      mul_lt_mul_of_pos_right (lt_of_lt_of_le htail_n (P.minProb_le_real (by omega) _)) hn_pos
    have h_cancel : (B_sum / √(n : ℝ) + d_dim / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * (B_sum / √(n : ℝ)) + d_dim := by
      rw [add_mul, div_mul_cancel₀ _ hn_pos.ne', mul_comm]
    linarith
  let c_nat : Fin k → ℕ := fun i ↦
    if h : i.val < k - 1 then (cnt ⟨i.val, h⟩).toNat else n - ∑ j : Fin (k - 1), (cnt j).toNat
  have hc_nat_pos : ∀ i : Fin k, 1 ≤ c_nat i := fun i ↦ by
    dsimp [c_nat]; split_ifs with h
    · have := hcnt_pos ⟨i.val, h⟩; omega
    · omega
  have hc_nat_sum : ∑ i : Fin k, c_nat i = n := by
    rw [← Equiv.sum_comp (finCongr (show (k - 1) + 1 = k by omega)) c_nat, Fin.sum_univ_castSucc]
    have h1 : ∑ j : Fin (k - 1), c_nat (finCongr (by omega) (Fin.castSucc j)) =
        ∑ j : Fin (k - 1), (cnt j).toNat :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [c_nat]; simp [j.isLt]
    have h2 : c_nat (finCongr (by omega) (Fin.last (k - 1))) =
        n - ∑ j : Fin (k - 1), (cnt j).toNat := by dsimp [c_nat]; simp
    rw [h1, h2]; omega
  obtain ⟨P_star, P_star_pos, h_toPMF, h_in_type, h_real⟩ :=
    exists_pmf_of_pos_counts hk hn1 c_nat hc_nat_pos hc_nat_sum
  let x_bar : EuclideanSpace ℝ (Fin (k - 1)) :=
    (1 - α_bar n) • x_star n + ((1 / (n : ℝ)) • δ_vec)
  have hdiff : posPMFCoord P_star_pos - posPMFCoord P = x_bar := by
    ext i; simp only [PiLp.sub_apply, posPMFCoord_apply, h_real, x_bar, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hci : (c_nat ⟨i.val, by omega⟩ : ℝ) = (cnt i : ℝ) := by
      dsimp [c_nat]; simp only [i.isLt]
      exact_mod_cast Int.toNat_of_nonneg (by linarith [hcnt_pos i])
    rw [hci]; change ((cnt i : ℝ) / (n : ℝ)) - posPMFCoord P i =
      (1 - α_bar n) * x_star n i + (1 / (n : ℝ)) * ((cnt i : ℝ) - (n : ℝ) * Γ_bar i)
    field_simp [hn_pos.ne']
    dsimp only [Γ_bar]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨P_star, P_star_pos, h_toPMF, h_in_type, ?_, ?_⟩
  · rw [mem_closedQuadBall_iff, hdiff]
    let y_bar := (1 - α_bar n) • x_star n; let δ_bar := (1 / (n : ℝ)) • δ_vec
    have hy_quad : ⟪y_bar, A.toEuclideanLin y_bar⟫ = (1 - α_bar n) ^ 2 * r_bar n := by
      simp only [y_bar, map_smul, real_inner_smul_left, real_inner_smul_right]
      rw [quadForm_ellipsoidOptStep hk hA hc_ne hr_pos.le]; ring
    have hcross_le : ⟪y_bar, A.toEuclideanLin δ_bar⟫ + ⟪δ_bar, A.toEuclideanLin y_bar⟫ ≤ 0 := by
      rw [inner_toEuclideanLin_symm_of_posDef hA y_bar δ_bar, ← two_mul]
      have hinner : ⟪δ_bar, A.toEuclideanLin y_bar⟫ =
          ((1 - α_bar n) / (n : ℝ)) * ∑ i : Fin (k - 1), δ_vec i * dir i := by
        simp only [δ_bar, y_bar, dir, map_smul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hinner, ← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (div_nonneg (by linarith) hn_pos.le))
        (Finset.sum_nonpos fun i _ ↦ (hδ_props i).2)
    have hδ_quad : ⟪δ_bar, A.toEuclideanLin δ_bar⟫ ≤ lam_max * d_dim / (n : ℝ) ^ 2 := by
      have hnorm_δ : ‖δ_bar‖ ^ 2 ≤ d_dim / (n : ℝ) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow,
          EuclideanSpace.norm_sq_eq]
        calc (1 / (n : ℝ) ^ 2) * ∑ i : Fin (k - 1), ‖δ_vec i‖ ^ 2
            ≤ (1 / (n : ℝ) ^ 2) * ∑ _i : Fin (k - 1), (1 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (δ_vec i), (hδ_props i).1])
                (by positivity)
          _ = d_dim / (n : ℝ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one, d_dim]
              ring
      exact (h_rr δ_bar).2.trans <|
        (mul_le_mul_of_nonneg_left hnorm_δ hlam_max_pos.le).trans_eq (by ring)
    have h_quad_exp : ⟪x_bar, A.toEuclideanLin x_bar⟫ =
        ⟪y_bar, A.toEuclideanLin y_bar⟫ +
          (⟪y_bar, A.toEuclideanLin δ_bar⟫ + ⟪δ_bar, A.toEuclideanLin y_bar⟫) +
          ⟪δ_bar, A.toEuclideanLin δ_bar⟫ := by
      dsimp [x_bar, y_bar, δ_bar]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have h_α_sq : (α_bar n) ^ 2 * r_bar n - α_bar n * r_bar n ≤ 0 :=
      sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by nlinarith) hr_pos.le)
    have h_α_r : lam_max * d_dim / (n : ℝ) ^ 2 - α_bar n * r_bar n ≤ 0 := by
      have h1 : α_bar n * (c₁ / (n : ℝ)) ≤ α_bar n * r_bar n :=
        mul_le_mul_of_nonneg_left hr_lb hα_pos.le
      have h2 : α_bar n * (c₁ / (n : ℝ)) = 2 * (lam_max * d_dim / (n : ℝ) ^ 2) := by
        dsimp [α_bar]; field_simp [hc₁_pos.ne', hn_pos.ne']
      have h3 : (0 : ℝ) ≤ lam_max * d_dim / (n : ℝ) ^ 2 := by positivity
      linarith
    have h_alg : (1 - α_bar n) ^ 2 * r_bar n + lam_max * d_dim / (n : ℝ) ^ 2 =
        r_bar n + ((α_bar n) ^ 2 * r_bar n - α_bar n * r_bar n) +
          (lam_max * d_dim / (n : ℝ) ^ 2 - α_bar n * r_bar n) := by ring
    linarith
  · have h_opt_val : -√(r_bar n) * √q = ⟪c, x_star n⟫ := by
      simp only [x_star, ellipsoidOptStep_def, real_inner_smul_right]
      have hsq_ne : √q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      calc -√(r_bar n) * √q = -(√(r_bar n) / √q) * (√q * √q) := by field_simp [hsq_ne]
        _ = -(√(r_bar n) / √q) * q := by rw [Real.mul_self_sqrt hq_pos.le]
    rw [klLinearApprox_eq_inner hk, hdiff]
    change |(n : ℝ) * (-√(r_bar n) * √q) - (n : ℝ) * ⟪c, x_bar⟫| ≤ κ
    rw [h_opt_val, ← mul_sub, ← inner_sub_right, ← real_inner_smul_right]
    have h_vec : (n : ℝ) • (x_star n - x_bar) = (n : ℝ) • (α_bar n • x_star n) - δ_vec := by
      ext i; simp only [x_bar, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hn_pos.ne']; ring
    rw [h_vec]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_step : ∑ i : Fin (k - 1),
        |((n : ℝ) * (α_bar n * x_star n i) - δ_vec i) * c i| ≤
        ∑ i : Fin (k - 1), |c i| * ((2 * lam_max * d_dim / c₁) * B_coord i + 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hnα : (n : ℝ) * α_bar n = 2 * lam_max * d_dim / c₁ := by
        dsimp [α_bar]; field_simp [hc₁_pos.ne', hn_pos.ne']
      have hx_le_B : |x_star n i| ≤ B_coord i := (hx_bound i).trans <|
        div_le_self (by dsimp [B_coord]; positivity)
          ((Real.sqrt_one).symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn1))
      calc |(n : ℝ) * (α_bar n * x_star n i) - δ_vec i|
          ≤ |(n : ℝ) * (α_bar n * x_star n i)| + |δ_vec i| := abs_sub _ _
        _ = (2 * lam_max * d_dim / c₁) * |x_star n i| + |δ_vec i| := by
            rw [← mul_assoc, hnα, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 * lam_max * d_dim / c₁) * B_coord i + 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx_le_B (by positivity)) (hδ_props i).1.le
    dsimp [κ]; linarith

end Papers.arxiv_2403_03537
end
