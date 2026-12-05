module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02927.Algorithms

/-!
# Arbitrary-Order Stage Output Accuracy and 2D Convergence for IMEX Boundary Algorithms

Extends the Section 4 (`\label{sec:numericalAlgs}`) analysis in
`Papers.«arxiv-2410.02927».Algorithms` with:

1. **1D stage output bounds**: exact IMEX stage flux `exactIMEXStageXi` and stage value
   `exactIMEXStageU`, together with $\mathcal{O}(\tau^{k+1})$ error estimates for `alg1StageU`
   and `alg2StageU` (including an end-to-end PDE + finite-difference bridge on
   `convHeat1DSol` with `fdForward2` at $k = 2$).
2. **2D Algorithm 3 convergence**: exact 2D differentiated IMEX stage derivatives
   (`exactIMEXStageUx2D`, `exactIMEXStageUy2D`), explicit flux `exactIMEXStageXi2D`, and stage
   value `exactIMEXStageU2D`, together with arbitrary-order $\mathcal{O}(\tau^k)$ bounds for
   `alg3StageUx` and `alg3StageUy`, $\mathcal{O}(\tau^{k+1})$ bounds for `alg3StageU`, and a 2D
   PDE + finite-difference bridge on `convHeat2DSol` using
   `fdCentered2`, `fdForward2`, and
   `fdMixedSouthInterior`.

## Main declarations

- `exactIMEXStageXi`, `exactIMEXStageU`, `exactIMEXStageU_exact_boundary_stage_relation`,
  `alg1_xi_taylor_isBigO`, `alg1_u_taylor_isBigO`, `alg2_xi_taylor_isBigO_of_filter`,
  `alg2_xi_taylor_isBigO`, `alg2_u_taylor_isBigO_of_filter`, `alg2_u_taylor_isBigO`,
  `alg2_u_convHeat1DSol_fdForward2_isBigO`.
- `exactIMEXStageUx2D`, `exactIMEXStageUy2D`, `exactIMEXStageXi2D`, `exactIMEXStageU2D`,
  `exactIMEXStageU2D_exact_boundary_stage_relation`, `alg3_ux_taylor_isBigO_of_filter`,
  `alg3_ux_taylor_isBigO`, `alg3_uy_taylor_isBigO_of_filter`, `alg3_uy_taylor_isBigO`,
  `alg3_xi_taylor_isBigO_of_filter`, `alg3_xi_taylor_isBigO`,
  `alg3_u_taylor_isBigO_of_filter`, `alg3_u_taylor_isBigO`, `alg3_u_convHeat2DSol_fd_isBigO`.

## Source correspondence

- `main.tex` (`arXiv:2410.02927`):
  - Section 4 (`\label{sec:numericalAlgs}`, lines 509–572): stage accuracy analysis for
    Algorithms 1–3 (`\label{alg:algShu}`, `\label{alg:generic1d}`, `\label{alg:generic2d}`).

-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927

/-! ### Private Asymptotic, Taylor, and Summation Helpers -/

private lemma sum_fin_lt_eq_sum_filter' {s : ℕ} (i : Fin (s + 1)) (f : Fin (s + 1) → ℝ) :
    (∑ j : Fin i.1, f ⟨j.1, lt_trans j.2 i.2⟩) = ∑ j ∈ Finset.univ.filter (· < i), f j :=
  Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.2 i.2⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (s + 1) → ℕ) h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun _ _ ↦ rfl

private lemma sum_filter_le_eq_filter_lt_add' {s : ℕ} (i : Fin (s + 1)) (f : Fin (s + 1) → ℝ) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), f j) = (∑ j ∈ Finset.univ.filter (· < i), f j) + f i := by
  have hp : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [hp, Finset.sum_insert (by simp), add_comm]

private lemma exact_imex_stage_sum_eq' {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (u0 τ : ℝ) (ξStage ψStage : Fin (s + 1) → ℝ) (i : Fin (s + 1)) :
    u0 + τ * (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξStage j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψStage j) =
      u0 + τ * (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
        ∑ j : Fin (s + 1), T.implicit.matrix i j * ψStage j) := by
  have hDE := IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK
  rw [Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj ↦ by
      rw [ButcherTableau.isExplicit_iff.mp hDE.2 i j
        (le_of_not_gt fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_mul]),
    Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj ↦ by
      rw [ButcherTableau.isDiagonallyImplicit_iff.mp hDE.1 i j
        (lt_of_not_ge fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_mul])]

private lemma isBigO_finset_sum' {ι : Type*} {l : Filter ℝ} {g : ℝ → ℝ} (S : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ j ∈ S, f j =O[l] g) : (fun τ ↦ ∑ j ∈ S, f j τ) =O[l] g := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Asymptotics.isBigO_zero g l
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_add_mul_zero' (t₀ c : ℝ) :
    Tendsto (fun τ : ℝ ↦ t₀ + c * τ) (𝓝 0) (𝓝 t₀) := by
  simpa using (tendsto_const_nhds (x := t₀)).add
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)

private lemma continuous_comp_isBigO_one' {f : ℝ → ℝ} (hf : Continuous f) (t₀ c : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) : (fun τ ↦ f (t₀ + c * τ)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  (((hf.tendsto t₀).comp (tendsto_add_mul_zero' t₀ c)).mono_left hl).isBigO_one ℝ

private lemma tendsto_of_isBigO_pow {l : Filter ℝ} (hl : l ≤ 𝓝 0) {f g : ℝ → ℝ} {m : ℕ} {L' : ℝ}
    (hm : 1 ≤ m) (hO : (fun τ ↦ f τ - g τ) =O[l] (· ^ m)) (hg : Tendsto g (𝓝 0) (𝓝 L')) :
    Tendsto f l (𝓝 L') := by
  have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
  simpa using (hO.trans_tendsto
    (by simpa [h0] using ((continuous_pow m).tendsto 0).mono_left hl)).add (hg.mono_left hl)

private lemma isBigO_pow_le {l : Filter ℝ} (hl : l ≤ 𝓝 0) {m n : ℕ} (hmn : m ≤ n) :
    (fun τ : ℝ ↦ τ ^ n) =O[l] (fun τ ↦ τ ^ m) :=
  (Asymptotics.isBigO_iff.mpr ⟨1, by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      show n = m + (n - m) from (Nat.add_sub_cancel' hmn).symm, pow_add, abs_mul, abs_pow,
      abs_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg τ) hτ.le)⟩).mono hl

private lemma lipschitz2_sub_isBigO {l : Filter ℝ} (hl : l ≤ 𝓝 0) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (a₀ b₀ : ℝ) {F : ℕ → ℝ → ℝ → ℝ} {j s : ℕ} (hj : j ≤ s)
    (hF : ∃ R > 0, ∃ L : ℝ, ∀ j' ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - a₀| < R → |a₂ - a₀| < R →
      |b₁ - b₀| < R → |b₂ - b₀| < R →
      |F j' a₁ b₁ - F j' a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    {aAlg aEx bAlg bEx : ℝ → ℝ} (haEx : Tendsto aEx (𝓝 0) (𝓝 a₀))
    (hbEx : Tendsto bEx (𝓝 0) (𝓝 b₀)) (haO : (fun τ ↦ aAlg τ - aEx τ) =O[l] (fun τ ↦ τ ^ k))
    (hbO : (fun τ ↦ bAlg τ - bEx τ) =O[l] (fun τ ↦ τ ^ m)) :
    (fun τ ↦ F j (aAlg τ) (bAlg τ) - F j (aEx τ) (bEx τ)) =O[l] (fun τ ↦ τ ^ k) := by
  obtain ⟨R, hR, L, hL⟩ := hF
  have hbPow := isBigO_pow_le hl hkm
  obtain ⟨C, hC⟩ := ((haO.norm_left.add (hbO.trans hbPow).norm_left).const_mul_left |L|).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, tendsto_of_isBigO_pow hl hk haO haEx (Metric.ball_mem_nhds _ hR),
    (haEx.mono_left hl) (Metric.ball_mem_nhds _ hR),
    tendsto_of_isBigO_pow hl (hk.trans hkm) hbO hbEx (Metric.ball_mem_nhds _ hR),
    (hbEx.mono_left hl) (Metric.ball_mem_nhds _ hR)] with τ hCτ h1 h2 h3 h4
  have hlip := (hL j hj _ _ _ _ h1 h2 h3 h4).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hCτ
  simp only [Real.norm_eq_abs] at hCτ ⊢
  exact hlip.trans hCτ

private lemma lipschitz3_sub_isBigO {l : Filter ℝ} (hl : l ≤ 𝓝 0) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (a₀ b₀ c₀ : ℝ) {F : ℕ → ℝ → ℝ → ℝ → ℝ} {j s : ℕ} (hj : j ≤ s)
    (hF : ∃ R > 0, ∃ L : ℝ, ∀ j' ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - a₀| < R → |a₂ - a₀| < R → |b₁ - b₀| < R → |b₂ - b₀| < R →
      |c₁ - c₀| < R → |c₂ - c₀| < R →
      |F j' a₁ b₁ c₁ - F j' a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    {aAlg aEx bAlg bEx cAlg cEx : ℝ → ℝ} (haEx : Tendsto aEx (𝓝 0) (𝓝 a₀))
    (hbEx : Tendsto bEx (𝓝 0) (𝓝 b₀)) (hcEx : Tendsto cEx (𝓝 0) (𝓝 c₀))
    (haO : (fun τ ↦ aAlg τ - aEx τ) =O[l] (fun τ ↦ τ ^ k))
    (hbO : (fun τ ↦ bAlg τ - bEx τ) =O[l] (fun τ ↦ τ ^ k))
    (hcO : (fun τ ↦ cAlg τ - cEx τ) =O[l] (fun τ ↦ τ ^ m)) :
    (fun τ ↦ F j (aAlg τ) (bAlg τ) (cAlg τ) - F j (aEx τ) (bEx τ) (cEx τ)) =O[l]
      (fun τ ↦ τ ^ k) := by
  obtain ⟨R, hR, L, hL⟩ := hF
  have hcPow := isBigO_pow_le hl hkm
  obtain ⟨C, hC⟩ := (((haO.norm_left.add hbO.norm_left).add
    (hcO.trans hcPow).norm_left).const_mul_left |L|).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, tendsto_of_isBigO_pow hl hk haO haEx (Metric.ball_mem_nhds _ hR),
    (haEx.mono_left hl) (Metric.ball_mem_nhds _ hR),
    tendsto_of_isBigO_pow hl hk hbO hbEx (Metric.ball_mem_nhds _ hR),
    (hbEx.mono_left hl) (Metric.ball_mem_nhds _ hR),
    tendsto_of_isBigO_pow hl (hk.trans hkm) hcO hcEx (Metric.ball_mem_nhds _ hR),
    (hcEx.mono_left hl) (Metric.ball_mem_nhds _ hR)] with τ hCτ h1 h2 h3 h4 h5 h6
  have hlip := (hL j hj _ _ _ _ _ _ h1 h2 h3 h4 h5 h6).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hCτ
  simp only [Real.norm_eq_abs] at hCτ ⊢
  exact hlip.trans hCτ

private lemma stage_u_diff_isBigO_succ {s k : ℕ} (T : IMEXButcherTableau (s + 1)) {l : Filter ℝ}
    (u0 : ℝ) (utStage xiAlg xiEx : ℝ → Fin (s + 1) → ℝ)
    (hxi : ∀ j : Fin (s + 1), (fun τ ↦ xiAlg τ j - xiEx τ j) =O[l] (fun τ ↦ τ ^ k))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ (u0 + τ * (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * xiAlg τ j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage τ j - xiAlg τ j))) -
      (u0 + τ * (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * xiEx τ j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (utStage τ j - xiEx τ j))))
      =O[l] (fun τ ↦ τ ^ (k + 1)) := by
  have hsum : (fun τ ↦ (∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * (xiAlg τ j - xiEx τ j)) -
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (xiAlg τ j - xiEx τ j))
      =O[l] (fun τ ↦ τ ^ k) :=
    (isBigO_finset_sum' _ _ fun j _ ↦ (hxi j).const_mul_left _).sub
      (isBigO_finset_sum' _ _ fun j _ ↦ (hxi j).const_mul_left _)
  refine ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) l).mul hsum).congr ?_ ?_
  · intro τ
    simp only [Finset.sum_sub_distrib, mul_sub]
    ring
  · intro τ
    rw [pow_succ']

/-! ### 1. Exact 1D Stage Output and $\mathcal{O}(\tau^{k+1})$ Convergence for Algorithms 1–2 -/

section StageOutput1D

/-- Exact IMEX boundary explicit flux $\xi^{\mathrm{ex},i}(\tau)$ evaluated at
`exactIMEXStageUx` and the exact PDE boundary state $u(t_0 + \hat{c}_i \tau)$. -/
noncomputable def exactIMEXStageXi {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  ξOp i.1 (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) (u (t₀ + T.explicit.nodes i * τ))

lemma exactIMEXStageXi_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ = fun i ↦
      ξOp i.1 (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) (u (t₀ + T.explicit.nodes i * τ)) := rfl

@[simp, grind =] lemma exactIMEXStageXi_apply {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) :
    exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ i =
      ξOp i.1 (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) (u (t₀ + T.explicit.nodes i * τ)) := rfl

/-- Exact IMEX boundary stage output $u^{\mathrm{ex},i}(\tau)$ using `exactIMEXStageXi` and
exact boundary time derivatives $\partial_t u(t_0 + c_j \tau)$. -/
noncomputable def exactIMEXStageU {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then u t₀
  else u t₀ + τ * (∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
      (deriv u (t₀ + T.implicit.nodes j * τ) - exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j))

lemma exactIMEXStageU_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ = fun i ↦
      if i.1 = 0 then u t₀
      else u t₀ + τ * (∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j * exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
          (deriv u (t₀ + T.implicit.nodes j * τ) -
            exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j)) := rfl

@[simp, grind =] lemma exactIMEXStageU_zero {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ 0 = u t₀ := by
  simp [exactIMEXStageU]

@[simp, grind =] lemma exactIMEXStageU_apply_pos {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) {i : Fin (s + 1)}
    (hi : i.1 ≠ 0) :
    exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ i = u t₀ + τ *
      (∑ j ∈ Finset.univ.filter (· < i),
        T.explicit.matrix i j * exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
        (deriv u (t₀ + T.implicit.nodes j * τ) -
          exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j)) := by
  simp [exactIMEXStageU, hi]

/-- Every positive stage `i ≠ 0` of `exactIMEXStageU` satisfies the exact full-sum IMEX boundary
stage equation when `T.IsDIRKExplicit`. -/
theorem exactIMEXStageU_exact_boundary_stage_relation {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (ux0 : ℝ) (u uxx ψx : ℝ → ℝ) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (t₀ τ : ℝ) {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    let ξStage := exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ
    exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ i = u t₀ + τ *
      (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
        ∑ j : Fin (s + 1),
          T.implicit.matrix i j * (deriv u (t₀ + T.implicit.nodes j * τ) - ξStage j)) := by
  rw [exactIMEXStageU_apply_pos (hi := hi)]
  exact exact_imex_stage_sum_eq' hDIRK _ _ _ _ i

private lemma tendsto_exactIMEXStageUx_zero' {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    {uxx ψx : ℝ → ℝ} (huxx : Continuous uxx) (hψx : Continuous ψx) (ξxOp : ℕ → ℝ → ℝ → ℝ)
    (t₀ : ℝ) (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|)) (i : Fin (s + 1)) :
    Tendsto (fun τ ↦ exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ i) (𝓝 0) (𝓝 ux0) := by
  obtain ⟨R, hR, L, hL⟩ := hξx
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · change Tendsto (fun τ ↦ exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ 0) (𝓝 0) (𝓝 ux0)
      simp
    · let idx : Fin (s + 1) := ⟨m, hm⟩
      have hterm_xi : ∀ j ∈ Finset.univ.filter (· < idx), (fun τ ↦ T.explicit.matrix idx j *
          ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
            (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := fun j hj ↦ by
        refine (Asymptotics.isBigO_iff.mpr
          ⟨‖ξxOp j.1 (uxx t₀) ux0‖ + |L| * (R + R), ?_⟩).const_mul_left _
        filter_upwards [((huxx.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes j)))
            (Metric.ball_mem_nhds _ hR),
          (ih j.1 (Finset.mem_filter.mp hj).2 j.2) (Metric.ball_mem_nhds _ hR)] with τ h1 h2
        have hlip := (hL j.1 (Nat.lt_succ_iff.mp j.2) _ (uxx t₀) _ ux0 h1 (by simpa using hR) h2
          (by simpa using hR)).trans ((mul_le_mul_of_nonneg_right (le_abs_self L)
            (by positivity)).trans (mul_le_mul_of_nonneg_left (add_le_add h1.le h2.le)
            (abs_nonneg L)))
        simpa using (by simpa using abs_add_le (ξxOp j.1 (uxx t₀) ux0) (ξxOp j.1
          (uxx (t₀ + T.explicit.nodes j * τ)) (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) -
            ξxOp j.1 (uxx t₀) ux0) : |ξxOp j.1 _ _| ≤ _).trans (add_le_add le_rfl hlip)
      have hmul_O : (fun τ : ℝ ↦ τ * (∑ j ∈ Finset.univ.filter (· < idx), T.explicit.matrix idx j *
            ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
              (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) +
          ∑ j ∈ Finset.univ.filter (· ≤ idx), T.implicit.matrix idx j *
            ψx (t₀ + T.implicit.nodes j * τ))) =O[𝓝 0] (fun τ : ℝ ↦ τ) := by
        simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝 0)).mul
          ((isBigO_finset_sum' _ _ hterm_xi).add (isBigO_finset_sum' _ _ fun j _ ↦
            (continuous_comp_isBigO_one' hψx t₀ (T.implicit.nodes j) le_rfl).const_mul_left _))
      refine Tendsto.congr (fun τ ↦ (exactIMEXStageUx_apply_pos T ux0 uxx ψx ξxOp t₀ τ hm0).symm)
        ?_
      simpa using (tendsto_const_nhds (x := ux0)).add
        (hmul_O.trans_tendsto (tendsto_id : Tendsto (fun τ : ℝ ↦ τ) (𝓝 0) (𝓝 0)))

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ accuracy of `alg1StageXi` relative to
`exactIMEXStageXi`. -/
theorem alg1_xi_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) {T : IMEXButcherTableau (s + 1)}
    (hc0I : T.implicit.nodes 0 = 0) (hc0E : T.explicit.nodes 0 = 0) (t₀ ux0 : ℝ)
    {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx)
    (hψx : ContDiff ℝ (k - 1) ψx) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg1StageXi k T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun r ↦ iteratedDeriv r uxx t₀) (fun r ↦ iteratedDeriv r ψx t₀) ξOp ξxOp τ i -
      exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ k) :=
  lipschitz2_sub_isBigO le_rfl (by omega) le_rfl ux0 (u t₀) (Nat.lt_succ_iff.mp i.2) hξOp
    (tendsto_exactIMEXStageUx_zero' T ux0 huxx.continuous hψx.continuous ξxOp t₀ hξx i)
    ((hu.continuous.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes i)))
    (alg1_ux_taylor_isBigO hk hc0I t₀ ux0 huxx hψx ξxOp hξx i)
    (alg1_uh_taylor_isBigO (by omega) hc0E t₀ hu i)

/-- Arbitrary-order $\mathcal{O}(\tau^{k+1})$ stage output accuracy of `alg1StageU` relative to
`exactIMEXStageU`. -/
theorem alg1_u_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) {T : IMEXButcherTableau (s + 1)}
    (hc0I : T.implicit.nodes 0 = 0) (hc0E : T.explicit.nodes 0 = 0) (t₀ ux0 : ℝ)
    {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx)
    (hψx : ContDiff ℝ (k - 1) ψx) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg1StageU k T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ deriv u (t₀ + T.implicit.nodes j * τ)) (fun r ↦ iteratedDeriv r uxx t₀)
        (fun r ↦ iteratedDeriv r ψx t₀) ξOp ξxOp τ i -
      exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ (k + 1)) := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    simp [iteratedDeriv_zero, Asymptotics.isBigO_zero]
  · refine (stage_u_diff_isBigO_succ T (u t₀)
      (fun τ j ↦ deriv u (t₀ + T.implicit.nodes j * τ))
      (fun τ j ↦ alg1StageXi k T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun r ↦ iteratedDeriv r uxx t₀) (fun r ↦ iteratedDeriv r ψx t₀) ξOp ξxOp τ j)
      (fun τ j ↦ exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j)
      (fun j ↦ alg1_xi_taylor_isBigO hk hc0I hc0E t₀ ux0 hu huxx hψx ξOp ξxOp hξOp hξx j)
      i).congr_left fun τ ↦ ?_
    rw [alg1StageU_apply_pos (hi := hi0), exactIMEXStageU_apply_pos (hi := hi0), iteratedDeriv_zero]

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ accuracy of `alg2StageXi` along any filter `l ≤ 𝓝 0`. -/
theorem alg2_xi_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 : ℝ)
    {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx)
    (hψx : ContDiff ℝ (k - 1) ψx) (uxxHat ψxHat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg2StageXi k T ux0 (fun r ↦ iteratedDeriv r u t₀) (uxxHat τ) (ψxHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp τ i -
      exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[l] (fun τ ↦ τ ^ k) :=
  lipschitz2_sub_isBigO hl (by omega) le_rfl ux0 (u t₀) (Nat.lt_succ_iff.mp i.2) hξOp
    (tendsto_exactIMEXStageUx_zero' T ux0 huxx.continuous hψx.continuous ξxOp t₀ hξx i)
    ((hu.continuous.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes i)))
    (alg2_ux_taylor_isBigO_of_filter hk T hl t₀ ux0 huxx hψx uxxHat ψxHat huxxHat hψxHat ξxOp hξx
      i)
    ((alg1_uh_taylor_isBigO (by omega) hc0E t₀ hu i).mono hl)

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ accuracy of `alg2StageXi` on exact stagewise interior
profiles. -/
theorem alg2_xi_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (t₀ ux0 : ℝ) {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ k u)
    (huxx : ContDiff ℝ (k - 1) uxx) (hψx : ContDiff ℝ (k - 1) ψx) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg2StageXi k T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp τ i -
      exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ k) :=
  alg2_xi_taylor_isBigO_of_filter hk T hc0E le_rfl t₀ ux0 hu huxx hψx _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξOp ξxOp hξOp hξx i

/-- Arbitrary-order $\mathcal{O}(\tau^{k+1})$ stage output accuracy of `alg2StageU` along any
filter `l ≤ 𝓝 0`. -/
theorem alg2_u_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 : ℝ)
    {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx)
    (hψx : ContDiff ℝ (k - 1) ψx) (uxxHat ψxHat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg2StageU k T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ deriv u (t₀ + T.implicit.nodes j * τ)) (uxxHat τ) (ψxHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp τ i -
      exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[l] (fun τ ↦ τ ^ (k + 1)) := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    simp [iteratedDeriv_zero, Asymptotics.isBigO_zero]
  · refine (stage_u_diff_isBigO_succ T (u t₀)
      (fun τ j ↦ deriv u (t₀ + T.implicit.nodes j * τ))
      (fun τ j ↦ alg2StageXi k T ux0 (fun r ↦ iteratedDeriv r u t₀) (uxxHat τ) (ψxHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp τ j)
      (fun τ j ↦ exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j)
      (fun j ↦ alg2_xi_taylor_isBigO_of_filter hk T hc0E hl t₀ ux0 hu huxx hψx uxxHat ψxHat
        huxxHat hψxHat ξOp ξxOp hξOp hξx j) i).congr_left fun τ ↦ ?_
    rw [alg2StageU_apply_pos (hi := hi0), exactIMEXStageU_apply_pos (hi := hi0), iteratedDeriv_zero]

/-- Arbitrary-order $\mathcal{O}(\tau^{k+1})$ stage output accuracy of `alg2StageU` on exact
stagewise interior profiles. -/
theorem alg2_u_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (t₀ ux0 : ℝ) {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ k u)
    (huxx : ContDiff ℝ (k - 1) uxx) (hψx : ContDiff ℝ (k - 1) ψx) (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
      |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg2StageU k T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ deriv u (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp τ i -
      exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ (k + 1)) :=
  alg2_u_taylor_isBigO_of_filter hk T hc0E le_rfl t₀ ux0 hu huxx hψx _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξOp ξxOp hξOp hξx i

/-- End-to-end $\mathcal{O}(\tau^3)$ stage output bridge on `convHeat1DSol C` at
$k = 2$ using `fdForward2` for $u_{xxx}$. -/
theorem alg2_u_convHeat1DSol_fdForward2_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (C D x t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : Fin (s + 1)) :
    let u := convHeat1DSol C
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t ↦ D * iteratedDeriv 3 (fun x' ↦ u x' t) x
    let ξOp : ℕ → ℝ → ℝ → ℝ := fun _ uxVal uVal ↦ C * uxVal + (D - 1) * uVal
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxxVal uxVal ↦ C * uxxVal + (D - 1) * uxVal
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦ D * fdForward2 (lam * τ)
      (fun x' ↦ deriv (fun y ↦ u y (t₀ + T.implicit.nodes j * τ)) x') x
    (fun τ : ℝ ↦ alg2StageU 2 T ux0 (fun r ↦ iteratedDeriv r (u x) t₀)
        (fun j ↦ deriv (u x) (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (ψxFD τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp τ i -
      exactIMEXStageU T ux0 (u x) uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3) := by
  intro u ux0 uxx ψx ξOp ξxOp ψxFD
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    simp [iteratedDeriv_zero, Asymptotics.isBigO_zero]
  · have hu : ContDiff ℝ 2 (u x) := by
      have h : u x = fun t' ↦ Real.exp (-t') * Real.sin (x + C * t') := rfl
      rw [h]
      fun_prop
    have hxi : ∀ j : Fin (s + 1), (fun τ : ℝ ↦
        alg2StageXi 2 T ux0 (fun r ↦ iteratedDeriv r (u x) t₀)
          (fun r' ↦ uxx (t₀ + T.explicit.nodes r' * τ)) (ψxFD τ)
          (fun j' r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j' * τ)) ξOp ξxOp τ j -
        exactIMEXStageXi T ux0 (u x) uxx ψx ξOp ξxOp t₀ τ j) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2) :=
      fun j ↦ by
      have hux := alg2_ux_convHeat1DSol_fdForward2_isBigO T C D x t₀ hlam j
      have huh : (fun τ : ℝ ↦ alg1StageUh 2 T (fun r ↦ iteratedDeriv r (u x) t₀) τ j -
          u x (t₀ + T.explicit.nodes j * τ)) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2) :=
        (alg1_uh_taylor_isBigO (k := 2) (by decide) hc0E t₀ hu j).mono nhdsWithin_le_nhds
      have huxxCont : ContDiff ℝ 1 uxx := by
        have h : uxx = fun t ↦ -(Real.exp (-t) * Real.sin (x + C * t)) := by
          ext t
          simpa [uxx, u] using iteratedDeriv_two_x_convHeat1DSol C x t
        rw [h]
        fun_prop
      have hψxCont : ContDiff ℝ 1 ψx := by
        have h : ψx = fun t ↦ D * (-(Real.exp (-t) * Real.cos (x + C * t))) := by
          ext t
          simpa [ψx, u] using congrArg (D * ·)
            (iteratedDeriv_odd_x_convHeat1DSol C 1 x t)
        rw [h]
        fun_prop
      have hξxLip : ∃ R > 0, ∃ L : ℝ, ∀ j' ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R →
          |a₂ - uxx t₀| < R → |b₁ - ux0| < R → |b₂ - ux0| < R →
          |ξxOp j' a₁ b₁ - ξxOp j' a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|) :=
        ⟨1, zero_lt_one, max |C| |D - 1|, fun _ _ a₁ a₂ b₁ b₂ _ _ _ _ ↦ by
          dsimp only [ξxOp]
          rw [show C * a₁ + (D - 1) * b₁ - (C * a₂ + (D - 1) * b₂) =
            C * (a₁ - a₂) + (D - 1) * (b₁ - b₂) by ring]
          calc |C * (a₁ - a₂) + (D - 1) * (b₁ - b₂)| ≤ |C| * |a₁ - a₂| + |D - 1| * |b₁ - b₂| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ max |C| |D - 1| * (|a₁ - a₂| + |b₁ - b₂|) := by
                rw [mul_add]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
      have hξLip : ∃ R > 0, ∃ L : ℝ, ∀ j' ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R →
          |a₂ - ux0| < R → |b₁ - u x t₀| < R → |b₂ - u x t₀| < R →
          |ξOp j' a₁ b₁ - ξOp j' a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|) :=
        ⟨1, zero_lt_one, max |C| |D - 1|, fun _ _ a₁ a₂ b₁ b₂ _ _ _ _ ↦ by
          dsimp only [ξOp]
          rw [show C * a₁ + (D - 1) * b₁ - (C * a₂ + (D - 1) * b₂) =
            C * (a₁ - a₂) + (D - 1) * (b₁ - b₂) by ring]
          calc |C * (a₁ - a₂) + (D - 1) * (b₁ - b₂)| ≤ |C| * |a₁ - a₂| + |D - 1| * |b₁ - b₂| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ max |C| |D - 1| * (|a₁ - a₂| + |b₁ - b₂|) := by
                rw [mul_add]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]⟩
      exact lipschitz2_sub_isBigO nhdsWithin_le_nhds (by omega) le_rfl ux0 (u x t₀)
        (Nat.lt_succ_iff.mp j.2) hξLip
        (tendsto_exactIMEXStageUx_zero' T ux0 huxxCont.continuous hψxCont.continuous ξxOp t₀
          hξxLip j)
        ((hu.continuous.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes j)))
        hux huh
    refine (stage_u_diff_isBigO_succ T (u x t₀)
      (fun τ j ↦ deriv (u x) (t₀ + T.implicit.nodes j * τ))
      (fun τ j ↦ alg2StageXi 2 T ux0 (fun r ↦ iteratedDeriv r (u x) t₀)
        (fun r' ↦ uxx (t₀ + T.explicit.nodes r' * τ)) (ψxFD τ)
        (fun j' r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j' * τ)) ξOp ξxOp τ j)
      (fun τ j ↦ exactIMEXStageXi T ux0 (u x) uxx ψx ξOp ξxOp t₀ τ j)
      hxi i).congr_left fun τ ↦ ?_
    rw [alg2StageU_apply_pos (hi := hi0), exactIMEXStageU_apply_pos (hi := hi0), iteratedDeriv_zero]

end StageOutput1D

/-! ### 2. 2D Algorithm 3 Convergence (`alg3StageUx`, `alg3StageUy`, `alg3StageU`) -/

section StageConvergence2D

/-- Exact differentiated IMEX stage horizontal spatial derivative $u_x^{\mathrm{ex},i}(\tau)$
for 2D problems. -/
noncomputable def exactIMEXStageUx2D {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (uxx uyx ψx : ℝ → ℝ) (ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then ux0
  else ux0 + τ * (∑ j : Fin i.1, T.explicit.matrix i ⟨j.1, lt_trans j.2 i.2⟩ *
      ξxOp (⟨j.1, lt_trans j.2 i.2⟩ : Fin (s + 1)).1
        (uxx (t₀ + T.explicit.nodes ⟨j.1, lt_trans j.2 i.2⟩ * τ))
        (uyx (t₀ + T.explicit.nodes ⟨j.1, lt_trans j.2 i.2⟩ * τ))
        (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ ⟨j.1, lt_trans j.2 i.2⟩) +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψx (t₀ + T.implicit.nodes j * τ))
termination_by i.1

@[simp, grind =] lemma exactIMEXStageUx2D_zero {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (uxx uyx ψx : ℝ → ℝ) (ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ 0 = ux0 := by
  rw [exactIMEXStageUx2D]; simp

theorem exactIMEXStageUx2D_apply_pos {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    (uxx uyx ψx : ℝ → ℝ) (ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) {i : Fin (s + 1)}
    (hi : i.1 ≠ 0) :
    exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i = ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ))
        (uyx (t₀ + T.explicit.nodes j * τ)) (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ j) +
      ∑ j ∈ Finset.univ.filter (· ≤ i),
        T.implicit.matrix i j * ψx (t₀ + T.implicit.nodes j * τ)) := by
  conv_lhs => rw [exactIMEXStageUx2D]
  rw [ite_eq_right hi, sum_fin_lt_eq_sum_filter' i (fun j ↦ T.explicit.matrix i j *
    ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ)) (uyx (t₀ + T.explicit.nodes j * τ))
      (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ j))]

/-- Exact differentiated IMEX stage vertical spatial derivative $u_y^{\mathrm{ex},i}(\tau)$ for
2D problems. -/
noncomputable def exactIMEXStageUy2D {s : ℕ} (T : IMEXButcherTableau (s + 1)) (uy0 : ℝ)
    (uxy uyy ψy : ℝ → ℝ) (ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  exactIMEXStageUx2D T uy0 uxy uyy ψy ξyOp t₀ τ i

lemma exactIMEXStageUy2D_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) (uy0 : ℝ)
    (uxy uyy ψy : ℝ → ℝ) (ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ =
      exactIMEXStageUx2D T uy0 uxy uyy ψy ξyOp t₀ τ := rfl

@[simp, grind =] lemma exactIMEXStageUy2D_apply {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (uy0 : ℝ) (uxy uyy ψy : ℝ → ℝ) (ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) (i : Fin (s + 1)) :
    exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ i =
      exactIMEXStageUx2D T uy0 uxy uyy ψy ξyOp t₀ τ i := rfl

/-- Exact 2D IMEX boundary explicit flux $\xi^{\mathrm{ex},i}(\tau)$. -/
noncomputable def exactIMEXStageXi2D {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 uy0 : ℝ)
    (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ)
    (i : Fin (s + 1)) : ℝ :=
  ξOp i.1 (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i)
    (exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ i) (u (t₀ + T.explicit.nodes i * τ))

lemma exactIMEXStageXi2D_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 uy0 : ℝ)
    (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ = fun i ↦
      ξOp i.1 (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i)
        (exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ i) (u (t₀ + T.explicit.nodes i * τ)) := rfl

@[simp, grind =] lemma exactIMEXStageXi2D_apply {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 uy0 : ℝ) (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (t₀ τ : ℝ) (i : Fin (s + 1)) :
    exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i =
      ξOp i.1 (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i)
        (exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ i) (u (t₀ + T.explicit.nodes i * τ)) := rfl

/-- Exact 2D IMEX boundary stage output $u^{\mathrm{ex},i}(\tau)$. -/
noncomputable def exactIMEXStageU2D {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 uy0 : ℝ)
    (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ)
    (i : Fin (s + 1)) : ℝ :=
  if i.1 = 0 then u t₀
  else u t₀ + τ * (∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp
        t₀ τ j +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
      (deriv u (t₀ + T.implicit.nodes j * τ) -
        exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ j))

lemma exactIMEXStageU2D_def {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 uy0 : ℝ)
    (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) :
    exactIMEXStageU2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ = fun i ↦
      if i.1 = 0 then u t₀
      else u t₀ + τ * (∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j * exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp
            ξyOp t₀ τ j +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
          (deriv u (t₀ + T.implicit.nodes j * τ) -
            exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ j)) := rfl

@[simp, grind =] lemma exactIMEXStageU2D_zero {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 uy0 : ℝ) (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (t₀ τ : ℝ) :
    exactIMEXStageU2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ 0 = u t₀ := by
  simp [exactIMEXStageU2D]

@[simp, grind =] lemma exactIMEXStageU2D_apply_pos {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 uy0 : ℝ) (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ) (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (t₀ τ : ℝ) {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    exactIMEXStageU2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i = u t₀ + τ *
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
        exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
        (deriv u (t₀ + T.implicit.nodes j * τ) -
          exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ j)) := by
  simp [exactIMEXStageU2D, hi]

/-- Every positive stage `i ≠ 0` of `exactIMEXStageU2D` satisfies the exact full-sum IMEX boundary
stage equation when `T.IsDIRKExplicit`. -/
theorem exactIMEXStageU2D_exact_boundary_stage_relation {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hDIRK : T.IsDIRKExplicit) (ux0 uy0 : ℝ) (u uxx uyx uxy uyy ψx ψy : ℝ → ℝ)
    (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ τ : ℝ) {i : Fin (s + 1)} (hi : i.1 ≠ 0) :
    let ξStage := exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ
    exactIMEXStageU2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i = u t₀ + τ *
      (∑ j : Fin (s + 1), T.explicit.matrix i j * ξStage j +
        ∑ j : Fin (s + 1),
          T.implicit.matrix i j * (deriv u (t₀ + T.implicit.nodes j * τ) - ξStage j)) := by
  rw [exactIMEXStageU2D_apply_pos (hi := hi)]
  exact exact_imex_stage_sum_eq' hDIRK _ _ _ _ i

private lemma tendsto_exactIMEXStageUx2D_zero {s : ℕ} (T : IMEXButcherTableau (s + 1)) (ux0 : ℝ)
    {uxx uyx ψx : ℝ → ℝ} (huxx : Continuous uxx) (huyx : Continuous uyx) (hψx : Continuous ψx)
    (ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ) (t₀ : ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    Tendsto (fun τ ↦ exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i) (𝓝 0) (𝓝 ux0) := by
  obtain ⟨R, hR, L, hL⟩ := hξx
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · change Tendsto (fun τ ↦ exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ 0) (𝓝 0) (𝓝 ux0)
      simp
    · let idx : Fin (s + 1) := ⟨m, hm⟩
      have hterm_xi : ∀ j ∈ Finset.univ.filter (· < idx), (fun τ ↦ T.explicit.matrix idx j *
          ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ)) (uyx (t₀ + T.explicit.nodes j * τ))
            (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ j)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
        fun j hj ↦ by
        refine (Asymptotics.isBigO_iff.mpr
          ⟨‖ξxOp j.1 (uxx t₀) (uyx t₀) ux0‖ + |L| * (R + R + R), ?_⟩).const_mul_left _
        filter_upwards [((huxx.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes j)))
            (Metric.ball_mem_nhds _ hR),
          ((huyx.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes j)))
            (Metric.ball_mem_nhds _ hR),
          (ih j.1 (Finset.mem_filter.mp hj).2 j.2) (Metric.ball_mem_nhds _ hR)] with τ h1 h2 h3
        have hlip := (hL j.1 (Nat.lt_succ_iff.mp j.2) _ (uxx t₀) _ (uyx t₀) _ ux0 h1
          (by simpa using hR) h2 (by simpa using hR) h3 (by simpa using hR)).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1.le h2.le) h3.le)
              (abs_nonneg L)))
        simpa using (by simpa using abs_add_le (ξxOp j.1 (uxx t₀) (uyx t₀) ux0) (ξxOp j.1
          (uxx (t₀ + T.explicit.nodes j * τ)) (uyx (t₀ + T.explicit.nodes j * τ))
          (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ j) -
            ξxOp j.1 (uxx t₀) (uyx t₀) ux0) : |ξxOp j.1 _ _ _| ≤ _).trans
          (add_le_add le_rfl hlip)
      have hmul_O : (fun τ : ℝ ↦ τ * (∑ j ∈ Finset.univ.filter (· < idx), T.explicit.matrix idx j *
            ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ)) (uyx (t₀ + T.explicit.nodes j * τ))
              (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ j) +
          ∑ j ∈ Finset.univ.filter (· ≤ idx), T.implicit.matrix idx j *
            ψx (t₀ + T.implicit.nodes j * τ))) =O[𝓝 0] (fun τ : ℝ ↦ τ) := by
        simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝 0)).mul
          ((isBigO_finset_sum' _ _ hterm_xi).add (isBigO_finset_sum' _ _ fun j _ ↦
            (continuous_comp_isBigO_one' hψx t₀ (T.implicit.nodes j) le_rfl).const_mul_left _))
      refine Tendsto.congr
        (fun τ ↦ (exactIMEXStageUx2D_apply_pos T ux0 uxx uyx ψx ξxOp t₀ τ hm0).symm) ?_
      simpa using (tendsto_const_nhds (x := ux0)).add
        (hmul_O.trans_tendsto (tendsto_id : Tendsto (fun τ : ℝ ↦ τ) (𝓝 0) (𝓝 0)))

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUx2D` by Repaired
Algorithm 3 along any filter `l ≤ 𝓝 0`. -/
theorem alg3_ux_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 : ℝ) {uxx uyx ψx : ℝ → ℝ}
    (huxx : ContDiff ℝ (k - 1) uxx) (huyx : ContDiff ℝ (k - 1) uyx)
    (hψx : ContDiff ℝ (k - 1) ψx) (uxxHat uyxHat ψxHat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huyxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uyxHat τ j - uyx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageUx k T ux0 (uxxHat τ) (uyxHat τ) (ψxHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξxOp τ i -
      exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i) =O[l] (fun τ ↦ τ ^ k) := by
  have hkm1 : 1 ≤ k - 1 := by omega
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · change (fun τ ↦ alg3StageUx _ _ _ _ _ _ _ _ τ 0 - exactIMEXStageUx2D _ _ _ _ _ _ _ τ 0) =O[l]
        _
      simp [Asymptotics.isBigO_zero]
    · let idx : Fin (s + 1) := ⟨m, hm⟩
      let prev : Fin (s + 1) := ⟨idx.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.2⟩
      have hpsi : (fun τ ↦ ∑ j ∈ Finset.univ.filter (· < idx), T.implicit.matrix idx j *
            (ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) +
          T.implicit.matrix idx idx * (alg2StagePsix k T (ψxHat τ)
            (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) τ idx -
            ψx (t₀ + T.implicit.nodes idx * τ))) =O[l] (fun τ ↦ τ ^ (k - 1)) :=
        (isBigO_finset_sum' _ _ fun j _ ↦ (hψxHat j).const_mul_left _).add (by
          simpa [alg2StagePsix_apply_pos (i := idx) (hi := hm0)] using
            ((algTaylor_moving_iteratedDeriv_sub_isBigO hkm1 hψx t₀
              (T.implicit.nodes prev) (T.implicit.nodes idx)).mono hl).const_mul_left _)
      have hxiSum : (fun τ ↦ ∑ j ∈ Finset.univ.filter (· < idx), T.explicit.matrix idx j *
          (ξxOp j.1 (uxxHat τ j) (uyxHat τ j) (alg3StageUx k T ux0 (uxxHat τ) (uyxHat τ)
              (ψxHat τ) (fun j' r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j' * τ)) ξxOp τ j) -
            ξxOp j.1 (uxx (t₀ + T.explicit.nodes j * τ)) (uyx (t₀ + T.explicit.nodes j * τ))
              (exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ j))) =O[l] (fun τ ↦ τ ^ (k - 1)) :=
        isBigO_finset_sum' _ _ fun j hj ↦ (lipschitz3_sub_isBigO hl hkm1 (Nat.sub_le k 1)
          (uxx t₀) (uyx t₀) ux0 (Nat.lt_succ_iff.mp j.2) hξx
          ((huxx.continuous.tendsto t₀).comp (tendsto_add_mul_zero' t₀ _))
          ((huyx.continuous.tendsto t₀).comp (tendsto_add_mul_zero' t₀ _))
          (tendsto_exactIMEXStageUx2D_zero T ux0 huxx.continuous huyx.continuous hψx.continuous
            ξxOp t₀ hξx j)
          (huxxHat j) (huyxHat j) (ih j.1 (Finset.mem_filter.mp hj).2 j.2)).const_mul_left _
      refine (((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) l).mul (hxiSum.add hpsi)).congr
        (fun τ ↦ ?_) (fun τ ↦ ?_))
      · rw [alg3StageUx_apply_pos (hi := hm0), exactIMEXStageUx2D_apply_pos (hi := hm0),
          sum_filter_le_eq_filter_lt_add' idx]
        simp only [Finset.sum_sub_distrib, mul_sub]
        ring
      · rw [← pow_succ', Nat.sub_add_cancel (by omega)]

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUx2D` by Repaired
Algorithm 3 on exact stagewise interior profiles. -/
theorem alg3_ux_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (t₀ ux0 : ℝ) {uxx uyx ψx : ℝ → ℝ} (huxx : ContDiff ℝ (k - 1) uxx)
    (huyx : ContDiff ℝ (k - 1) uyx) (hψx : ContDiff ℝ (k - 1) ψx) (ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageUx k T ux0 (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ uyx (t₀ + T.explicit.nodes j * τ)) (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) ξxOp τ i -
      exactIMEXStageUx2D T ux0 uxx uyx ψx ξxOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ k) :=
  alg3_ux_taylor_isBigO_of_filter hk T le_rfl t₀ ux0 huxx huyx hψx _ _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξxOp hξx i

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUy2D` by Repaired
Algorithm 3 along any filter `l ≤ 𝓝 0`. -/
theorem alg3_uy_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ uy0 : ℝ) {uxy uyy ψy : ℝ → ℝ}
    (huxy : ContDiff ℝ (k - 1) uxy) (huyy : ContDiff ℝ (k - 1) uyy)
    (hψy : ContDiff ℝ (k - 1) ψy) (uxyHat uyyHat ψyHat : ℝ → Fin (s + 1) → ℝ)
    (huxyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxyHat τ j - uxy (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huyyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uyyHat τ j - uyy (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψyHat τ j - ψy (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξy : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxy t₀| < R → |a₂ - uxy t₀| < R → |b₁ - uyy t₀| < R → |b₂ - uyy t₀| < R →
      |c₁ - uy0| < R → |c₂ - uy0| < R →
      |ξyOp j a₁ b₁ c₁ - ξyOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageUy k T uy0 (uxyHat τ) (uyyHat τ) (ψyHat τ)
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξyOp τ i -
      exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ i) =O[l] (fun τ ↦ τ ^ k) := by
  simpa only [alg3StageUy_def, exactIMEXStageUy2D_def] using
    alg3_ux_taylor_isBigO_of_filter hk T hl t₀ uy0 huxy huyy hψy uxyHat uyyHat ψyHat huxyHat
      huyyHat hψyHat ξyOp hξy i

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ approximation of `exactIMEXStageUy2D` by Repaired
Algorithm 3 on exact stagewise interior profiles. -/
theorem alg3_uy_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (t₀ uy0 : ℝ) {uxy uyy ψy : ℝ → ℝ} (huxy : ContDiff ℝ (k - 1) uxy)
    (huyy : ContDiff ℝ (k - 1) uyy) (hψy : ContDiff ℝ (k - 1) ψy) (ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξy : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxy t₀| < R → |a₂ - uxy t₀| < R → |b₁ - uyy t₀| < R → |b₂ - uyy t₀| < R →
      |c₁ - uy0| < R → |c₂ - uy0| < R →
      |ξyOp j a₁ b₁ c₁ - ξyOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageUy k T uy0 (fun j ↦ uxy (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ uyy (t₀ + T.explicit.nodes j * τ)) (fun j ↦ ψy (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξyOp τ i -
      exactIMEXStageUy2D T uy0 uxy uyy ψy ξyOp t₀ τ i) =O[𝓝 0] (fun τ ↦ τ ^ k) :=
  alg3_uy_taylor_isBigO_of_filter hk T le_rfl t₀ uy0 huxy huyy hψy _ _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξyOp hξy i

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ accuracy of `alg3StageXi` along any filter `l ≤ 𝓝 0`. -/
theorem alg3_xi_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 uy0 : ℝ)
    {u uxx uyx uxy uyy ψx ψy : ℝ → ℝ} (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx)
    (huyx : ContDiff ℝ (k - 1) uyx) (huxy : ContDiff ℝ (k - 1) uxy)
    (huyy : ContDiff ℝ (k - 1) uyy) (hψx : ContDiff ℝ (k - 1) ψx)
    (hψy : ContDiff ℝ (k - 1) ψy)
    (uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huyxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uyxHat τ j - uyx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huxyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxyHat τ j - uxy (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huyyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uyyHat τ j - uyy (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψyHat τ j - ψy (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - ux0| < R → |a₂ - ux0| < R → |b₁ - uy0| < R → |b₂ - uy0| < R →
      |c₁ - u t₀| < R → |c₂ - u t₀| < R →
      |ξOp j a₁ b₁ c₁ - ξOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξy : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxy t₀| < R → |a₂ - uxy t₀| < R → |b₁ - uyy t₀| < R → |b₂ - uyy t₀| < R →
      |c₁ - uy0| < R → |c₂ - uy0| < R →
      |ξyOp j a₁ b₁ c₁ - ξyOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageXi k T ux0 uy0 (fun r ↦ iteratedDeriv r u t₀) (uxxHat τ) (uyxHat τ)
        (uxyHat τ) (uyyHat τ) (ψxHat τ) (ψyHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp ξyOp τ i -
      exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i) =O[l]
      (fun τ ↦ τ ^ k) :=
  lipschitz3_sub_isBigO hl (by omega) le_rfl ux0 uy0 (u t₀) (Nat.lt_succ_iff.mp i.2) hξOp
    (tendsto_exactIMEXStageUx2D_zero T ux0 huxx.continuous huyx.continuous hψx.continuous ξxOp t₀
      hξx i)
    (tendsto_exactIMEXStageUx2D_zero T uy0 huxy.continuous huyy.continuous hψy.continuous ξyOp t₀
      hξy i)
    ((hu.continuous.tendsto t₀).comp (tendsto_add_mul_zero' t₀ (T.explicit.nodes i)))
    (alg3_ux_taylor_isBigO_of_filter hk T hl t₀ ux0 huxx huyx hψx uxxHat uyxHat ψxHat huxxHat
      huyxHat hψxHat ξxOp hξx i)
    (alg3_uy_taylor_isBigO_of_filter hk T hl t₀ uy0 huxy huyy hψy uxyHat uyyHat ψyHat huxyHat
      huyyHat hψyHat ξyOp hξy i)
    (by simpa only [alg3StageUh_def] using (alg1_uh_taylor_isBigO (by omega) hc0E t₀ hu i).mono hl)

/-- Arbitrary-order $\mathcal{O}(\tau^k)$ accuracy of `alg3StageXi` on exact stagewise interior
profiles. -/
theorem alg3_xi_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (t₀ ux0 uy0 : ℝ) {u uxx uyx uxy uyy ψx ψy : ℝ → ℝ}
    (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx) (huyx : ContDiff ℝ (k - 1) uyx)
    (huxy : ContDiff ℝ (k - 1) uxy) (huyy : ContDiff ℝ (k - 1) uyy)
    (hψx : ContDiff ℝ (k - 1) ψx) (hψy : ContDiff ℝ (k - 1) ψy)
    (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - ux0| < R → |a₂ - ux0| < R → |b₁ - uy0| < R → |b₂ - uy0| < R →
      |c₁ - u t₀| < R → |c₂ - u t₀| < R →
      |ξOp j a₁ b₁ c₁ - ξOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξy : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxy t₀| < R → |a₂ - uxy t₀| < R → |b₁ - uyy t₀| < R → |b₂ - uyy t₀| < R →
      |c₁ - uy0| < R → |c₂ - uy0| < R →
      |ξyOp j a₁ b₁ c₁ - ξyOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageXi k T ux0 uy0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (fun j ↦ uyx (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ uxy (t₀ + T.explicit.nodes j * τ)) (fun j ↦ uyy (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ)) (fun j ↦ ψy (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp ξyOp τ i -
      exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i) =O[𝓝 0]
      (fun τ ↦ τ ^ k) :=
  alg3_xi_taylor_isBigO_of_filter hk T hc0E le_rfl t₀ ux0 uy0 hu huxx huyx huxy huyy hψx hψy
    _ _ _ _ _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξOp ξxOp ξyOp hξOp hξx hξy i

/-- Arbitrary-order $\mathcal{O}(\tau^{k+1})$ stage output accuracy of `alg3StageU` along any
filter `l ≤ 𝓝 0`. -/
theorem alg3_u_taylor_isBigO_of_filter {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 uy0 : ℝ)
    {u uxx uyx uxy uyy ψx ψy : ℝ → ℝ} (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx)
    (huyx : ContDiff ℝ (k - 1) uyx) (huxy : ContDiff ℝ (k - 1) uxy)
    (huyy : ContDiff ℝ (k - 1) uyy) (hψx : ContDiff ℝ (k - 1) ψx)
    (hψy : ContDiff ℝ (k - 1) ψy)
    (uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huyxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uyxHat τ j - uyx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huxyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxyHat τ j - uxy (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (huyyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uyyHat τ j - uyy (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (hψyHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψyHat τ j - ψy (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ (k - 1)))
    (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - ux0| < R → |a₂ - ux0| < R → |b₁ - uy0| < R → |b₂ - uy0| < R →
      |c₁ - u t₀| < R → |c₂ - u t₀| < R →
      |ξOp j a₁ b₁ c₁ - ξOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξy : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxy t₀| < R → |a₂ - uxy t₀| < R → |b₁ - uyy t₀| < R → |b₂ - uyy t₀| < R →
      |c₁ - uy0| < R → |c₂ - uy0| < R →
      |ξyOp j a₁ b₁ c₁ - ξyOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageU k T ux0 uy0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ deriv u (t₀ + T.implicit.nodes j * τ)) (uxxHat τ) (uyxHat τ) (uxyHat τ)
        (uyyHat τ) (ψxHat τ) (ψyHat τ)
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp ξyOp τ i -
      exactIMEXStageU2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i) =O[l]
      (fun τ ↦ τ ^ (k + 1)) := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    simp [iteratedDeriv_zero, Asymptotics.isBigO_zero]
  · refine (stage_u_diff_isBigO_succ T (u t₀)
      (fun τ j ↦ deriv u (t₀ + T.implicit.nodes j * τ))
      (fun τ j ↦ alg3StageXi k T ux0 uy0 (fun r ↦ iteratedDeriv r u t₀) (uxxHat τ) (uyxHat τ)
        (uxyHat τ) (uyyHat τ) (ψxHat τ) (ψyHat τ)
        (fun j' r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j' * τ))
        (fun j' r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j' * τ)) ξOp ξxOp ξyOp τ j)
      (fun τ j ↦ exactIMEXStageXi2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ j)
      (fun j ↦ alg3_xi_taylor_isBigO_of_filter hk T hc0E hl t₀ ux0 uy0 hu huxx huyx huxy huyy
        hψx hψy uxxHat uyxHat uxyHat uyyHat ψxHat ψyHat huxxHat huyxHat huxyHat huyyHat hψxHat
        hψyHat ξOp ξxOp ξyOp hξOp hξx hξy j) i).congr_left fun τ ↦ ?_
    rw [alg3StageU_apply_pos (hi := hi0), exactIMEXStageU2D_apply_pos (hi := hi0),
      iteratedDeriv_zero]

/-- Arbitrary-order $\mathcal{O}(\tau^{k+1})$ stage output accuracy of `alg3StageU` on exact
stagewise interior profiles. -/
theorem alg3_u_taylor_isBigO {s k : ℕ} (hk : 2 ≤ k) (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (t₀ ux0 uy0 : ℝ) {u uxx uyx uxy uyy ψx ψy : ℝ → ℝ}
    (hu : ContDiff ℝ k u) (huxx : ContDiff ℝ (k - 1) uxx) (huyx : ContDiff ℝ (k - 1) uyx)
    (huxy : ContDiff ℝ (k - 1) uxy) (huyy : ContDiff ℝ (k - 1) uyy)
    (hψx : ContDiff ℝ (k - 1) ψx) (hψy : ContDiff ℝ (k - 1) ψy)
    (ξOp ξxOp ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - ux0| < R → |a₂ - ux0| < R → |b₁ - uy0| < R → |b₂ - uy0| < R →
      |c₁ - u t₀| < R → |c₂ - u t₀| < R →
      |ξOp j a₁ b₁ c₁ - ξOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R → |b₁ - uyx t₀| < R → |b₂ - uyx t₀| < R →
      |c₁ - ux0| < R → |c₂ - ux0| < R →
      |ξxOp j a₁ b₁ c₁ - ξxOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (hξy : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - uxy t₀| < R → |a₂ - uxy t₀| < R → |b₁ - uyy t₀| < R → |b₂ - uyy t₀| < R →
      |c₁ - uy0| < R → |c₂ - uy0| < R →
      |ξyOp j a₁ b₁ c₁ - ξyOp j a₂ b₂ c₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|))
    (i : Fin (s + 1)) :
    (fun τ : ℝ ↦ alg3StageU k T ux0 uy0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ deriv u (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (fun j ↦ uyx (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ uxy (t₀ + T.explicit.nodes j * τ)) (fun j ↦ uyy (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ)) (fun j ↦ ψy (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp ξyOp τ i -
      exactIMEXStageU2D T ux0 uy0 u uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i) =O[𝓝 0]
      (fun τ ↦ τ ^ (k + 1)) :=
  alg3_u_taylor_isBigO_of_filter hk T hc0E le_rfl t₀ ux0 uy0 hu huxx huyx huxy huyy hψx hψy
    _ _ _ _ _ _
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) ξOp ξxOp ξyOp hξOp hξx hξy i

private lemma fdCentered2_sin_cos_isBigO {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (x lam : ℝ)
    (hlam : lam ≠ 0) (d2 : ℝ) (hd2 : iteratedDeriv 2 g x = d2) :
    (fun τ : ℝ ↦ fdCentered2 (lam * τ) g x - d2) =O[𝓝[≠] 0]
      (fun τ ↦ τ ^ 2) := by
  have ht : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_zero' 0 lam).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hlam h⟩
  have hO := (fdCentered2_sub_iteratedDeriv_two_isBigO hg x).comp_tendsto ht
  rw [hd2] at hO
  exact hO.trans (((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).const_mul_left
    (lam ^ 2)).congr_left fun τ ↦ by dsimp only [Function.comp_def]; ring)

private lemma fdForward2_cos_sin_isBigO {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (y lam : ℝ)
    (hlam : lam ≠ 0) (d2 : ℝ) (hd2 : iteratedDeriv 2 g y = d2) :
    (fun τ : ℝ ↦ fdForward2 (lam * τ) g y - d2) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
  have ht : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_zero' 0 lam).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hlam h⟩
  have hO := (fdForward2_sub_iteratedDeriv_two_isBigO hg y).comp_tendsto ht
  rw [hd2] at hO
  exact hO.trans ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) _).const_mul_left lam)

private lemma fdCentered2_convHeat2D_uxxx_isBigO (A C D x y t₀ c lam : ℝ) (hlam : lam ≠ 0) :
    (fun τ ↦ D * fdCentered2 (lam * τ)
        (fun x' ↦ curriedPartialX
          (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x' y) x -
      D * (-A * Real.exp (-(t₀ + c * τ)) * Real.cos (x + C * (t₀ + c * τ)) *
        Real.cos (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ)) * Real.cos (y + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun _ ↦ (1 : ℝ)) := by
    have h1 : (fun τ ↦ Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
      continuous_comp_isBigO_one' (Real.continuous_exp.comp continuous_neg) t₀ c
        nhdsWithin_le_nhds
    have h2 := continuous_comp_isBigO_one' (l := 𝓝[≠] 0) Real.continuous_cos (y + C * t₀)
      (C * c) nhdsWithin_le_nhds
    refine ((h1.const_mul_left A).mul h2).congr (fun τ ↦ by ring_nf) (fun _ ↦ by ring)
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  have h2to1 : (fun τ : ℝ ↦ τ ^ 2) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
    simpa using isBigO_pow_le nhdsWithin_le_nhds (m := 1) (n := 2) (by omega)
  have hfd1 := (fdCentered2_sin_cos_isBigO
    (by fun_prop : ContDiff ℝ 4 (fun x' ↦ Real.cos (x' + C * t₀))) x lam hlam
    (-Real.cos (x + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t₀)) x,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos]; simp)).trans h2to1
  have hfd2 := (fdCentered2_sin_cos_isBigO
    (by fun_prop : ContDiff ℝ 4 (fun x' ↦ Real.sin (x' + C * t₀))) x lam hlam
    (-Real.sin (x + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.sin (C * t₀)) x,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]; simp)).trans h2to1
  refine ((hbd.mul ((hcos.mul hfd1).sub (hsin.mul hfd2))).const_mul_left D).congr
    (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hx : ∀ x' : ℝ, curriedPartialX
      (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x' y =
      A * Real.exp (-(t₀ + c * τ)) * Real.cos (y + C * (t₀ + c * τ)) *
        Real.cos (x' + C * (t₀ + c * τ)) := fun x' ↦ by
    rw [curriedPartialX_convHeat2DSol]; ring
  have hsp : ∀ x' : ℝ, Real.cos (x' + C * (t₀ + c * τ)) = Real.cos (C * c * τ) *
      Real.cos (x' + C * t₀) - Real.sin (C * c * τ) * Real.sin (x' + C * t₀) := fun x' ↦ by
    rw [show x' + C * (t₀ + c * τ) = (x' + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
  simp_rw [fdCentered2_apply, hx, hsp]; ring

private lemma fdForward2_convHeat2D_uyyy_isBigO (A C D x y t₀ c lam : ℝ) (hlam : lam ≠ 0) :
    (fun τ ↦ D * fdForward2 (lam * τ)
        (fun y' ↦ curriedPartialY
          (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x y') y -
      D * (A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ)) *
        Real.sin (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun _ ↦ (1 : ℝ)) := by
    have h1 : (fun τ ↦ Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
      continuous_comp_isBigO_one' (Real.continuous_exp.comp continuous_neg) t₀ c
        nhdsWithin_le_nhds
    have h2 := continuous_comp_isBigO_one' (l := 𝓝[≠] 0) Real.continuous_sin (x + C * t₀)
      (C * c) nhdsWithin_le_nhds
    refine ((h1.const_mul_left A).mul h2).congr (fun τ ↦ by ring_nf) (fun _ ↦ by ring)
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  have hfd1 := fdForward2_cos_sin_isBigO
    (by fun_prop : ContDiff ℝ 3 (fun y' ↦ Real.sin (y' + C * t₀))) y lam hlam
    (-Real.sin (y + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.sin (C * t₀)) y,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]; simp)
  have hfd2 := fdForward2_cos_sin_isBigO
    (by fun_prop : ContDiff ℝ 3 (fun y' ↦ Real.cos (y' + C * t₀))) y lam hlam
    (-Real.cos (y + C * t₀))
    (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t₀)) y,
      show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos]; simp)
  refine ((hbd.mul ((hcos.mul hfd1).add (hsin.mul hfd2))).const_mul_left (-D)).congr
    (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hy : ∀ y' : ℝ, curriedPartialY
      (fun a b ↦ convHeat2DSol A C a b (t₀ + c * τ)) x y' =
      -(A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ))) *
        Real.sin (y' + C * (t₀ + c * τ)) := fun y' ↦ by
    rw [curriedPartialY_convHeat2DSol]; ring
  have hsp : ∀ y' : ℝ, Real.sin (y' + C * (t₀ + c * τ)) = Real.cos (C * c * τ) *
      Real.sin (y' + C * t₀) + Real.sin (C * c * τ) * Real.cos (y' + C * t₀) := fun y' ↦ by
    rw [show y' + C * (t₀ + c * τ) = (y' + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
  simp_rw [fdForward2_apply, hy, hsp]; ring

private lemma fdMixedSouth_sep_isBigO {fx hy : ℝ → ℝ}
    (hfx : ContDiff ℝ 4 fx) (hgy : ContDiff ℝ 4 hy) {lam : ℝ} (hlam : lam ≠ 0) (x y : ℝ) :
    (fun τ : ℝ ↦ fdMixedSouthInterior (lam * τ) (lam * τ)
        (fun a b ↦ fx a * hy b) x y - deriv fx x * deriv hy y) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hF : ContDiff ℝ 4 (Function.uncurry fun a b ↦ fx a * hy b) :=
    (hfx.comp contDiff_fst).mul (hgy.comp contDiff_snd)
  have hO := (fdMixedSouthInterior_sub_mixedDeriv_isBigO hF hlam hlam x y)
    |>.trans (isBigO_pow_le nhdsWithin_le_nhds (m := 1) (n := 2) (by omega))
  have hd : deriv (fun x' ↦ deriv (fun b ↦ fx x' * hy b) y) x = deriv fx x * deriv hy y := by
    have h1 : ∀ x', deriv (fun b ↦ fx x' * hy b) y = fx x' * deriv hy y := fun x' ↦
      (((hgy.differentiable (by decide) y).hasDerivAt).const_mul (fx x')).deriv
    simp_rw [h1]
    exact (((hfx.differentiable (by decide) x).hasDerivAt).mul_const (deriv hy y)).deriv
  rw [← hd]
  exact hO.congr_right fun _ ↦ pow_one _

private lemma fdMixedSouth_convHeat2D_uxyy_isBigO (A C D x y t₀ c lam : ℝ) (hlam : lam ≠ 0) :
    (fun τ ↦ D * fdMixedSouthInterior (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialY
          (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b) x y -
      D * (-A * Real.exp (-(t₀ + c * τ)) * Real.cos (x + C * (t₀ + c * τ)) *
        Real.cos (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    (continuous_comp_isBigO_one' (Real.continuous_exp.comp continuous_neg) t₀ c
      nhdsWithin_le_nhds).const_mul_left A
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  let sX := fun a ↦ Real.sin (a + C * t₀)
  let cX := fun a ↦ Real.cos (a + C * t₀)
  let sY := fun b ↦ Real.sin (b + C * t₀)
  let cY := fun b ↦ Real.cos (b + C * t₀)
  have hss := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 sX)
    (by fun_prop : ContDiff ℝ 4 sY) hlam x y
  have hsc := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 sX)
    (by fun_prop : ContDiff ℝ 4 cY) hlam x y
  have hcs := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 cX)
    (by fun_prop : ContDiff ℝ 4 sY) hlam x y
  have hcc := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 cX)
    (by fun_prop : ContDiff ℝ 4 cY) hlam x y
  have hdsX : deriv sX x = Real.cos (x + C * t₀) :=
    (((hasDerivAt_id' x).add_const (C * t₀)).sin).deriv.trans (mul_one _)
  have hdcX : deriv cX x = -Real.sin (x + C * t₀) :=
    (((hasDerivAt_id' x).add_const (C * t₀)).cos).deriv.trans (mul_one _)
  have hdsY : deriv sY y = Real.cos (y + C * t₀) :=
    (((hasDerivAt_id' y).add_const (C * t₀)).sin).deriv.trans (mul_one _)
  have hdcY : deriv cY y = -Real.sin (y + C * t₀) :=
    (((hasDerivAt_id' y).add_const (C * t₀)).cos).deriv.trans (mul_one _)
  have hcomb : (fun τ ↦ fdMixedSouthInterior (lam * τ) (lam * τ)
      (fun a b ↦ Real.sin (a + C * (t₀ + c * τ)) * Real.sin (b + C * (t₀ + c * τ))) x y -
      Real.cos (x + C * (t₀ + c * τ)) * Real.cos (y + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
    have hO := (((hcos.mul hcos).mul hss).add ((hcos.mul hsin).mul hsc)).add
      (((hsin.mul hcos).mul hcs).add ((hsin.mul hsin).mul hcc))
    refine hO.congr (fun τ ↦ ?_) (fun _ ↦ by ring)
    have hspX : ∀ a, Real.sin (a + C * (t₀ + c * τ)) =
        Real.cos (C * c * τ) * sX a + Real.sin (C * c * τ) * cX a := fun a ↦ by
      rw [show a + C * (t₀ + c * τ) = (a + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
    have hcpX : Real.cos (x + C * (t₀ + c * τ)) = Real.cos (C * c * τ) * Real.cos (x + C * t₀) -
        Real.sin (C * c * τ) * Real.sin (x + C * t₀) := by
      rw [show x + C * (t₀ + c * τ) = (x + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
    have hcpY : Real.cos (y + C * (t₀ + c * τ)) = Real.cos (C * c * τ) * Real.cos (y + C * t₀) -
        Real.sin (C * c * τ) * Real.sin (y + C * t₀) := by
      rw [show y + C * (t₀ + c * τ) = (y + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
    simp only [fdMixedSouthInterior_apply, hspX, hcpX, hcpY, hdsX, hdcX,
      hdsY, hdcY]
    dsimp only [sX, cX, sY, cY]
    ring
  refine ((hbd.mul hcomb).const_mul_left (-D)).congr (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hy : ∀ a b : ℝ, curriedPartialY
      (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b =
      -(A * Real.exp (-(t₀ + c * τ))) *
        (Real.sin (a + C * (t₀ + c * τ)) * Real.sin (b + C * (t₀ + c * τ))) := fun a b ↦ by
    rw [curriedPartialY_convHeat2DSol]; ring
  simp only [fdMixedSouthInterior_apply, hy]
  ring

private lemma fdMixedSouth_convHeat2D_uxxy_isBigO (A C D x y t₀ c lam : ℝ) (hlam : lam ≠ 0) :
    (fun τ ↦ D * fdMixedSouthInterior (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialX
          (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b) x y -
      D * (A * Real.exp (-(t₀ + c * τ)) * Real.sin (x + C * (t₀ + c * τ)) *
        Real.sin (y + C * (t₀ + c * τ)))) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have hbd : (fun τ ↦ A * Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    (continuous_comp_isBigO_one' (Real.continuous_exp.comp continuous_neg) t₀ c
      nhdsWithin_le_nhds).const_mul_left A
  have hcos : (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin : (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
    simpa using continuous_comp_isBigO_one' Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  let sX := fun a ↦ Real.sin (a + C * t₀)
  let cX := fun a ↦ Real.cos (a + C * t₀)
  let sY := fun b ↦ Real.sin (b + C * t₀)
  let cY := fun b ↦ Real.cos (b + C * t₀)
  have hcc := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 cX)
    (by fun_prop : ContDiff ℝ 4 cY) hlam x y
  have hcs := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 cX)
    (by fun_prop : ContDiff ℝ 4 sY) hlam x y
  have hsc := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 sX)
    (by fun_prop : ContDiff ℝ 4 cY) hlam x y
  have hss := fdMixedSouth_sep_isBigO (by fun_prop : ContDiff ℝ 4 sX)
    (by fun_prop : ContDiff ℝ 4 sY) hlam x y
  have hdsX : deriv sX x = Real.cos (x + C * t₀) :=
    (((hasDerivAt_id' x).add_const (C * t₀)).sin).deriv.trans (mul_one _)
  have hdcX : deriv cX x = -Real.sin (x + C * t₀) :=
    (((hasDerivAt_id' x).add_const (C * t₀)).cos).deriv.trans (mul_one _)
  have hdsY : deriv sY y = Real.cos (y + C * t₀) :=
    (((hasDerivAt_id' y).add_const (C * t₀)).sin).deriv.trans (mul_one _)
  have hdcY : deriv cY y = -Real.sin (y + C * t₀) :=
    (((hasDerivAt_id' y).add_const (C * t₀)).cos).deriv.trans (mul_one _)
  have hcomb : (fun τ ↦ fdMixedSouthInterior (lam * τ) (lam * τ)
      (fun a b ↦ Real.cos (a + C * (t₀ + c * τ)) * Real.cos (b + C * (t₀ + c * τ))) x y -
      Real.sin (x + C * (t₀ + c * τ)) * Real.sin (y + C * (t₀ + c * τ))) =O[𝓝[≠] 0]
      (fun τ ↦ τ) := by
    have hO := (((hcos.mul hcos).mul hcc).sub ((hcos.mul hsin).mul hcs)).sub
      (((hsin.mul hcos).mul hsc).sub ((hsin.mul hsin).mul hss))
    refine hO.congr (fun τ ↦ ?_) (fun _ ↦ by ring)
    have hcpA : ∀ a, Real.cos (a + C * (t₀ + c * τ)) =
        Real.cos (C * c * τ) * cX a - Real.sin (C * c * τ) * sX a := fun a ↦ by
      rw [show a + C * (t₀ + c * τ) = (a + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
    have hspX : Real.sin (x + C * (t₀ + c * τ)) = Real.cos (C * c * τ) * Real.sin (x + C * t₀) +
        Real.sin (C * c * τ) * Real.cos (x + C * t₀) := by
      rw [show x + C * (t₀ + c * τ) = (x + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
    have hspY : Real.sin (y + C * (t₀ + c * τ)) = Real.cos (C * c * τ) * Real.sin (y + C * t₀) +
        Real.sin (C * c * τ) * Real.cos (y + C * t₀) := by
      rw [show y + C * (t₀ + c * τ) = (y + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
    simp only [fdMixedSouthInterior_apply, hcpA, hspX, hspY, hdsX, hdcX,
      hdsY, hdcY]
    dsimp only [sX, cX, sY, cY]
    ring
  refine ((hbd.mul hcomb).const_mul_left D).congr (fun τ ↦ ?_) (fun _ ↦ by simp)
  have hx : ∀ a b : ℝ, curriedPartialX
      (fun p q ↦ convHeat2DSol A C p q (t₀ + c * τ)) a b =
      A * Real.exp (-(t₀ + c * τ)) *
        (Real.cos (a + C * (t₀ + c * τ)) * Real.cos (b + C * (t₀ + c * τ))) := fun a b ↦ by
    rw [curriedPartialX_convHeat2DSol]; ring
  simp only [fdMixedSouthInterior_apply, hx]
  ring

/-- End-to-end 2D $\mathcal{O}(\tau^3)$ stage output bridge on `convHeat2DSol A C`
at $k = 2$ using `fdCentered2` ($u_{xxx}$), `fdForward2`
($u_{yyy}$), and `fdMixedSouthInterior` ($u_{xxy}, u_{yyx}$). -/
theorem alg3_u_convHeat2DSol_fd_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (A C D x y t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : Fin (s + 1)) :
    let u := convHeat2DSol A C
    let ux0 := curriedPartialX (fun a b ↦ u a b t₀) x y
    let uy0 := curriedPartialY (fun a b ↦ u a b t₀) x y
    let uxx : ℝ → ℝ := fun t ↦ -u x y t
    let uyx : ℝ → ℝ := fun t ↦ -(A * Real.exp (-t) * Real.cos (x + C * t) * Real.sin (y + C * t))
    let uxy : ℝ → ℝ := uyx
    let uyy : ℝ → ℝ := uxx
    let ψx : ℝ → ℝ := fun t ↦
      D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) +
      D * (-A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t))
    let ψy : ℝ → ℝ := fun t ↦
      D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) +
      D * (A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t))
    let ξOp : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ uxVal uyVal uVal ↦
      C * uxVal + C * uyVal + (2 * D - 1) * uVal
    let ξxOp : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ uxxVal uyxVal uxVal ↦
      C * uxxVal + C * uyxVal + (2 * D - 1) * uxVal
    let ξyOp : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ uxyVal uyyVal uyVal ↦
      C * uxyVal + C * uyyVal + (2 * D - 1) * uyVal
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      D * fdCentered2 (lam * τ)
        (fun x' ↦ curriedPartialX (fun a b ↦ u a b (t₀ + T.implicit.nodes j * τ)) x' y) x +
      D * fdMixedSouthInterior (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialY (fun p q ↦ u p q (t₀ + T.implicit.nodes j * τ)) a b) x y
    let ψyFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      D * fdMixedSouthInterior (lam * τ) (lam * τ)
        (fun a b ↦ curriedPartialX (fun p q ↦ u p q (t₀ + T.implicit.nodes j * τ)) a b) x y +
      D * fdForward2 (lam * τ)
        (fun y' ↦ curriedPartialY (fun a b ↦ u a b (t₀ + T.implicit.nodes j * τ)) x y') y
    (fun τ : ℝ ↦ alg3StageU 2 T ux0 uy0 (fun r ↦ iteratedDeriv r (u x y) t₀)
        (fun j ↦ deriv (u x y) (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (fun j ↦ uyx (t₀ + T.explicit.nodes j * τ))
        (fun j ↦ uxy (t₀ + T.explicit.nodes j * τ)) (fun j ↦ uyy (t₀ + T.explicit.nodes j * τ))
        (ψxFD τ) (ψyFD τ) (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψy (t₀ + T.implicit.nodes j * τ)) ξOp ξxOp ξyOp τ i -
      exactIMEXStageU2D T ux0 uy0 (u x y) uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp t₀ τ i) =O[𝓝[≠] 0]
      (fun τ ↦ τ ^ 3) := by
  intro u ux0 uy0 uxx uyx uxy uyy ψx ψy ξOp ξxOp ξyOp ψxFD ψyFD
  have huCont : ContDiff ℝ 2 (u x y) := by
    have h : u x y = fun t' ↦ A * Real.exp (-t') * Real.sin (x + C * t') * Real.cos (y + C * t') :=
      rfl
    rw [h]; fun_prop
  have huxxCont : ContDiff ℝ 1 uxx := by
    have h : uxx = fun t' ↦ -(A * Real.exp (-t') * Real.sin (x + C * t') * Real.cos (y + C * t')) :=
      rfl
    rw [h]; fun_prop
  have huyxCont : ContDiff ℝ 1 uyx := by dsimp [uyx]; fun_prop
  have hψxCont : ContDiff ℝ 1 ψx := by dsimp [ψx]; fun_prop
  have hψyCont : ContDiff ℝ 1 ψy := by dsimp [ψy]; fun_prop
  have hψxFD : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxFD τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 1) :=
    fun j ↦
      ((fdCentered2_convHeat2D_uxxx_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam).add
        (fdMixedSouth_convHeat2D_uxyy_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam)).congr
        (fun τ ↦ by dsimp only [ψxFD, ψx]; ring) (fun τ ↦ by simp)
  have hψyFD : ∀ j : Fin (s + 1),
      (fun τ ↦ ψyFD τ j - ψy (t₀ + T.implicit.nodes j * τ)) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 1) :=
    fun j ↦
      ((fdMixedSouth_convHeat2D_uxxy_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam).add
        (fdForward2_convHeat2D_uyyy_isBigO A C D x y t₀ (T.implicit.nodes j) lam hlam)).congr
        (fun τ ↦ by dsimp only [ψyFD, ψy]; ring) (fun τ ↦ by simp)
  have hlin3 : ∀ α₀ β₀ γ₀, ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      |a₁ - α₀| < R → |a₂ - α₀| < R → |b₁ - β₀| < R → |b₂ - β₀| < R →
      |c₁ - γ₀| < R → |c₂ - γ₀| < R →
      |(C * a₁ + C * b₁ + (2 * D - 1) * c₁) - (C * a₂ + C * b₂ + (2 * D - 1) * c₂)| ≤
        L * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|) := fun _ _ _ ↦
    ⟨1, zero_lt_one, max |C| |2 * D - 1|, fun _ _ a₁ a₂ b₁ b₂ c₁ c₂ _ _ _ _ _ _ ↦ by
      rw [show (C * a₁ + C * b₁ + (2 * D - 1) * c₁) - (C * a₂ + C * b₂ + (2 * D - 1) * c₂) =
        C * (a₁ - a₂) + C * (b₁ - b₂) + (2 * D - 1) * (c₁ - c₂) by ring]
      calc |C * (a₁ - a₂) + C * (b₁ - b₂) + (2 * D - 1) * (c₁ - c₂)|
            ≤ |C| * |a₁ - a₂| + |C| * |b₁ - b₂| + |2 * D - 1| * |c₁ - c₂| :=
              ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
                (by rw [abs_mul, abs_mul, abs_mul])
        _ ≤ max |C| |2 * D - 1| * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂|) := by
            rw [mul_add, mul_add]
            gcongr <;> [exact le_max_left _ _; exact le_max_left _ _; exact le_max_right _ _]⟩
  exact alg3_u_taylor_isBigO_of_filter (k := 2) (by norm_num) T hc0E nhdsWithin_le_nhds t₀ ux0 uy0
    huCont huxxCont huyxCont huyxCont huxxCont hψxCont hψyCont _ _ _ _ ψxFD ψyFD
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by dsimp only [uxy]; simpa using Asymptotics.isBigO_zero _ _)
    (fun _ ↦ by dsimp only [uyy]; simpa using Asymptotics.isBigO_zero _ _)
    hψxFD hψyFD ξOp ξxOp ξyOp (hlin3 ux0 uy0 (u x y t₀)) (hlin3 (uxx t₀) (uyx t₀) ux0)
    (hlin3 (uxy t₀) (uyy t₀) uy0) i

end StageConvergence2D

end Papers.arxiv_2410_02927
