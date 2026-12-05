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

public import Papers.arxiv_2410_02927.AlgorithmConvergence
import Papers.arxiv_2410_02927.BoundaryTreatment

/-!
# Fourth-Order IMEX Boundary Treatment Extension (`k = 3`, Section 5.4)

Formalizes the fourth-order extension and test problem from Section 5.4 (`\label{sec:expO4}` and
Footnote 1, lines 583 and 774–835) of González-Tabernero, López-Salas, Castro-Díaz, and
García-Rodríguez (`arXiv:2410.02927`):

1. **General Schwarz commutation & Lax–Wendroff conversion**: `deriv_t_iteratedDeriv_x_eq` for
   $C^{n+1}$ bivariate functions, `laxWendroff_unitDiff_uxx` ($\partial_t u_{xx} = C u^{(3)} +
   u^{(4)}$), `laxWendroff_unitDiff_uxxx` ($\partial_t u_{xxx} = C u^{(4)} + u^{(5)}$), and
   their instantiation `laxWendroff_convHeat1DSol` on `convHeat1DSol C` ($D = 1$).
2. **Fourth-order ($k = 3$) stage output convergence**: `alg2_u_order4_hat_isBigO_of_filter` for
   Repaired Algorithm 2 with $\mathcal{O}(\tau^2)$ spatial approximations `uxxHat`, `ψxHat` and
   $\mathcal{O}(\tau)$ time-derivative profiles `ψxDeriv1Hat`, plus the end-to-end PDE +
   finite-difference bridge `alg2_u_convHeat1DSol_order4_fd_isBigO` combining
   `fdOneSidedForwardX` ($\mathcal{O}(\tau^2)$ on $u_{xx}$ for $u_{xxx}$) with `fdForward1` and
   `fdForward2` ($\mathcal{O}(\tau)$ on $u_{xxx}$ for $\partial_t u_{xxx}$).
3. **Order-4 quadrature readout**: `butcher_quadrature_orderFour_isBigO`,
   `boundary_treatment_readout_order4_isBigO`, and `convHeat1DSol_order4_readout_isBigO`
   establishing $\mathcal{O}(\tau^5)$ local step accuracy on `convHeat1DSol C` ($D = 1$) for any
   shared-node, shared-weight IMEX tableau satisfying the 4th-order quadrature conditions.

## Main declarations

- `deriv_t_iteratedDeriv_x_eq`, `laxWendroff_unitDiff_uxx`, `laxWendroff_unitDiff_uxxx`,
  `laxWendroff_convHeat1DSol`.
- `alg2_u_order4_hat_isBigO_of_filter`, `alg2_u_convHeat1DSol_order4_fd_isBigO`.
- `butcher_quadrature_orderFour_isBigO`, `boundary_treatment_readout_order4_isBigO`,
  `convHeat1DSol_order4_readout_isBigO`, `simpsonRK4Tableau`, `simpsonRK4Tableau_properties`,
  `convHeat1DSol_simpsonRK4_order4_witness`.

## Source correspondence

- `main.tex` (`arXiv:2410.02927`):
  - Section 5 (`\label{sec:numericalExperiments}`, line 583): 4th-order IMEX tableaus.
  - Section 5.4 (`\label{sec:expO4}`, Footnote 1, Table `\label{tb-1d-linear-O4}`, lines
    774–835): Lax–Wendroff conversion of mixed derivatives and finite-difference hierarchy for
    $u_t = C u_x + u_{xx}$ ($D = 1$, $k = 3$).

-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927


/-! ### Private Asymptotic Helpers -/

private lemma tendsto_add_mul_nhdsO4 (t₀ c : ℝ) :
    Tendsto (fun τ : ℝ ↦ t₀ + c * τ) (𝓝 0) (𝓝 t₀) := by
  simpa using (tendsto_const_nhds (x := t₀)).add
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)

private lemma continuous_comp_isBigO_oneO4 {f : ℝ → ℝ} (hf : Continuous f) (t₀ c : ℝ)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) : (fun τ ↦ f (t₀ + c * τ)) =O[l] (fun _ ↦ (1 : ℝ)) :=
  (((hf.tendsto t₀).comp (tendsto_add_mul_nhdsO4 t₀ c)).mono_left hl).isBigO_one ℝ

private lemma isBigO_pow_leO4 {l : Filter ℝ} (hl : l ≤ 𝓝 0) {m n : ℕ} (hmn : m ≤ n) :
    (fun τ : ℝ ↦ τ ^ n) =O[l] (fun τ ↦ τ ^ m) :=
  (Asymptotics.isBigO_iff.mpr ⟨1, by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      show n = m + (n - m) from (Nat.add_sub_cancel' hmn).symm, pow_add, abs_mul, abs_pow,
      abs_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg τ) hτ.le)⟩).mono hl

private lemma isBigO_finset_sumO4 {ι : Type*} {l : Filter ℝ} {g : ℝ → ℝ} (S : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ j ∈ S, f j =O[l] g) : (fun τ ↦ ∑ j ∈ S, f j τ) =O[l] g := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Asymptotics.isBigO_zero g l
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_of_isBigO_powO4 {l : Filter ℝ} (hl : l ≤ 𝓝 0) {f g : ℝ → ℝ} {m : ℕ} {L' : ℝ}
    (hm : 1 ≤ m) (hO : (fun τ ↦ f τ - g τ) =O[l] (· ^ m)) (hg : Tendsto g (𝓝 0) (𝓝 L')) :
    Tendsto f l (𝓝 L') := by
  have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
  simpa using (hO.trans_tendsto
    (by simpa [h0] using ((continuous_pow m).tendsto 0).mono_left hl)).add (hg.mono_left hl)

private lemma lipschitz2_sub_isBigO_O4 {l : Filter ℝ} (hl : l ≤ 𝓝 0) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (a₀ b₀ : ℝ) {F : ℕ → ℝ → ℝ → ℝ} {j s : ℕ} (hj : j ≤ s)
    (hF : ∃ R > 0, ∃ L : ℝ, ∀ j' ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - a₀| < R → |a₂ - a₀| < R →
      |b₁ - b₀| < R → |b₂ - b₀| < R →
      |F j' a₁ b₁ - F j' a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    {aAlg aEx bAlg bEx : ℝ → ℝ} (haEx : Tendsto aEx (𝓝 0) (𝓝 a₀))
    (hbEx : Tendsto bEx (𝓝 0) (𝓝 b₀)) (haO : (fun τ ↦ aAlg τ - aEx τ) =O[l] (fun τ ↦ τ ^ k))
    (hbO : (fun τ ↦ bAlg τ - bEx τ) =O[l] (fun τ ↦ τ ^ m)) :
    (fun τ ↦ F j (aAlg τ) (bAlg τ) - F j (aEx τ) (bEx τ)) =O[l] (fun τ ↦ τ ^ k) := by
  obtain ⟨R, hR, L, hL⟩ := hF
  have hbPow := isBigO_pow_leO4 hl hkm
  obtain ⟨C, hC⟩ := ((haO.norm_left.add (hbO.trans hbPow).norm_left).const_mul_left |L|).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, tendsto_of_isBigO_powO4 hl hk haO haEx (Metric.ball_mem_nhds _ hR),
    (haEx.mono_left hl) (Metric.ball_mem_nhds _ hR),
    tendsto_of_isBigO_powO4 hl (hk.trans hkm) hbO hbEx (Metric.ball_mem_nhds _ hR),
    (hbEx.mono_left hl) (Metric.ball_mem_nhds _ hR)] with τ hCτ h1 h2 h3 h4
  have hlip := (hL j hj _ _ _ _ h1 h2 h3 h4).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hCτ
  simp only [Real.norm_eq_abs] at hCτ ⊢
  exact hlip.trans hCτ

/-! ### 1. Schwarz Commutation and Lax–Wendroff Conversion (`\label{sec:expO4}`) -/

section LaxWendroff

private lemma contDiff_deriv_fst_2d {k : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (k + 1) (Function.uncurry u)) :
    ContDiff ℝ k (Function.uncurry fun x t ↦ deriv (fun x' ↦ u x' t) x) := by
  have heq : (Function.uncurry fun x t ↦ deriv (fun x' ↦ u x' t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
    ext ⟨x, t⟩
    have hd : DifferentiableAt ℝ (Function.uncurry u) (x, t) :=
      (hu.of_le (by exact_mod_cast Nat.le_add_left 1 k)).differentiable one_ne_zero (x, t)
    have hc : HasDerivAt (fun x' : ℝ ↦ (x', t)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    exact (hd.hasFDerivAt.comp_hasDerivAt x hc).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hu.fderiv_right (by simp))

/-- General Schwarz commutation between `∂_t` and `∂_x^n` for jointly $C^{n+1}$ bivariate
functions. -/
theorem deriv_t_iteratedDeriv_x_eq : ∀ (n : ℕ) {u : ℝ → ℝ → ℝ},
    ContDiff ℝ (n + 1) (Function.uncurry u) → ∀ x t : ℝ,
      deriv (fun t' ↦ iteratedDeriv n (fun x' ↦ u x' t') x) t =
        iteratedDeriv n (fun x' ↦ deriv (fun t' ↦ u x' t') t) x
  | 0, _, _ => fun _ _ ↦ rfl
  | n + 1, u, hu => fun x t ↦ by
    let v : ℝ → ℝ → ℝ := fun x' t' ↦ deriv (fun s ↦ u s t') x'
    have hv : ContDiff ℝ (n + 1) (Function.uncurry v) := contDiff_deriv_fst_2d (k := n + 1) hu
    have hcomm := deriv_t_iteratedDeriv_x_eq n hv x t
    have hsw : (fun x' ↦ deriv (fun t' ↦ v x' t') t) =
        deriv (fun x'' ↦ deriv (fun t' ↦ u x'' t') t) := by
      ext x'
      exact CentralDifference.deriv_snd_deriv_fst_eq
        (hu.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))) x' t
    simpa only [v, ← iteratedDeriv_succ', hsw] using hcomm

/-- Lax–Wendroff identity (Section 5.4): for any $C^4$ solution of $u_t = C u_x + u_{xx}$,
$\partial_t u_{xx} = C u^{(3)} + u^{(4)}$. -/
theorem laxWendroff_unitDiff_uxx {C : ℝ} {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 4 (Function.uncurry u))
    (hpde : ∀ x t, deriv (fun t' ↦ u x t') t =
      C * deriv (fun x' ↦ u x' t) x + iteratedDeriv 2 (fun x' ↦ u x' t) x) (x t : ℝ) :
    deriv (fun t' ↦ iteratedDeriv 2 (fun x' ↦ u x' t') x) t =
      C * iteratedDeriv 3 (fun x' ↦ u x' t) x + iteratedDeriv 4 (fun x' ↦ u x' t) x := by
  have hcomm := deriv_t_iteratedDeriv_x_eq 2 (hu.of_le (by norm_num)) x t
  have hfun : (fun x' ↦ deriv (fun t' ↦ u x' t') t) =
      (fun x' ↦ C • deriv (fun s ↦ u s t) x') + fun x' ↦ iteratedDeriv 2 (fun s ↦ u s t) x' := by
    ext x'; simp only [Pi.add_apply, smul_eq_mul, hpde]
  have hux : ContDiff ℝ 2 (fun x' ↦ deriv (fun s ↦ u s t) x') := by
    have hv := contDiff_deriv_fst_2d (k := 3) hu
    exact (hv.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have huxx : ContDiff ℝ 2 (fun x' ↦ iteratedDeriv 2 (fun s ↦ u s t) x') := by
    have hu_x : ContDiff ℝ 4 (fun x' ↦ u x' t) := hu.comp (contDiff_id.prodMk contDiff_const)
    rw [iteratedDeriv_eq_iterate]; exact hu_x.iterate_deriv' 2 2
  rw [hcomm, hfun, iteratedDeriv_add (hux.const_smul C).contDiffAt huxx.contDiffAt,
    show (fun y ↦ C • deriv (fun s ↦ u s t) y) = C • fun y ↦ deriv (fun s ↦ u s t) y from rfl,
    iteratedDeriv_const_smul hux.contDiffAt, smul_eq_mul]
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]; norm_num

/-- Lax–Wendroff identity (Section 5.4): for any $C^5$ solution of $u_t = C u_x + u_{xx}$,
$\partial_t u_{xxx} = C u^{(4)} + u^{(5)}$. -/
theorem laxWendroff_unitDiff_uxxx {C : ℝ} {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 5 (Function.uncurry u))
    (hpde : ∀ x t, deriv (fun t' ↦ u x t') t =
      C * deriv (fun x' ↦ u x' t) x + iteratedDeriv 2 (fun x' ↦ u x' t) x) (x t : ℝ) :
    deriv (fun t' ↦ iteratedDeriv 3 (fun x' ↦ u x' t') x) t =
      C * iteratedDeriv 4 (fun x' ↦ u x' t) x + iteratedDeriv 5 (fun x' ↦ u x' t) x := by
  have hcomm := deriv_t_iteratedDeriv_x_eq 3 (hu.of_le (by norm_num)) x t
  have hfun : (fun x' ↦ deriv (fun t' ↦ u x' t') t) =
      (fun x' ↦ C • deriv (fun s ↦ u s t) x') + fun x' ↦ iteratedDeriv 2 (fun s ↦ u s t) x' := by
    ext x'; simp only [Pi.add_apply, smul_eq_mul, hpde]
  have hux : ContDiff ℝ 3 (fun x' ↦ deriv (fun s ↦ u s t) x') := by
    have hv := contDiff_deriv_fst_2d (k := 4) hu
    exact (hv.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have huxx : ContDiff ℝ 3 (fun x' ↦ iteratedDeriv 2 (fun s ↦ u s t) x') := by
    have hu_x : ContDiff ℝ 5 (fun x' ↦ u x' t) := hu.comp (contDiff_id.prodMk contDiff_const)
    rw [iteratedDeriv_eq_iterate]; exact hu_x.iterate_deriv' 3 2
  rw [hcomm, hfun, iteratedDeriv_add (hux.const_smul C).contDiffAt huxx.contDiffAt,
    show (fun y ↦ C • deriv (fun s ↦ u s t) y) = C • fun y ↦ deriv (fun s ↦ u s t) y from rfl,
    iteratedDeriv_const_smul hux.contDiffAt, smul_eq_mul]
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]; norm_num

/-- Instantiation of both Section 5.4 Lax–Wendroff identities on `convHeat1DSol C` ($D = 1$). -/
theorem laxWendroff_convHeat1DSol (C x t : ℝ) :
    deriv (fun t' ↦ iteratedDeriv 2 (fun x' ↦ convHeat1DSol C x' t') x) t =
      C * iteratedDeriv 3 (fun x' ↦ convHeat1DSol C x' t) x +
        iteratedDeriv 4 (fun x' ↦ convHeat1DSol C x' t) x ∧
    deriv (fun t' ↦ iteratedDeriv 3 (fun x' ↦ convHeat1DSol C x' t') x) t =
      C * iteratedDeriv 4 (fun x' ↦ convHeat1DSol C x' t) x +
        iteratedDeriv 5 (fun x' ↦ convHeat1DSol C x' t) x := by
  have hpde : ∀ x' t', deriv (fun t'' ↦ convHeat1DSol C x' t'') t' =
      C * deriv (fun s ↦ convHeat1DSol C s t') x' +
        iteratedDeriv 2 (fun s ↦ convHeat1DSol C s t') x' := fun x' t' ↦ by
    have h := (convHeat1DSol_solves_pde C 1 x' t').deriv
    rw [((hasDerivAt_x_convHeat1DSol C x' t').const_mul (-C)).deriv,
      ((hasDerivAt_deriv_x_convHeat1DSol C x' t').const_mul 1).deriv] at h
    rw [deriv_x_convHeat1DSol, iteratedDeriv_two_x_convHeat1DSol]
    linarith
  exact ⟨laxWendroff_unitDiff_uxx ((contDiff_convHeat1DSol C).of_le (by simp)) hpde x t,
    laxWendroff_unitDiff_uxxx ((contDiff_convHeat1DSol C).of_le (by simp)) hpde x t⟩

end LaxWendroff

/-! ### 2. Fourth-Order Stage Accuracy (`k = 3`) and FD Bridge -/

section FourthOrderStageAccuracy

private lemma alg2StagePsix_order4_hat_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ : ℝ) {ψx : ℝ → ℝ} (hψx : ContDiff ℝ 2 ψx)
    (ψxHat ψxDeriv1Hat : ℝ → Fin (s + 1) → ℝ)
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ 2))
    (hψxDeriv1 : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxDeriv1Hat τ j - deriv ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ))
    (i : Fin (s + 1)) :
    let ψxDerivPrevHat : ℝ → Fin (s + 1) → ℕ → ℝ := fun τ j r ↦
      if r = 0 then ψxHat τ j else ψxDeriv1Hat τ j
    (fun τ : ℝ ↦ alg2StagePsix 3 T (ψxHat τ) (ψxDerivPrevHat τ) τ i -
      ψx (t₀ + T.implicit.nodes i * τ)) =O[l] (fun τ ↦ τ ^ 2) := by
  intro ψxDerivPrevHat
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0; simpa using hψxHat 0
  · let prev : Fin (s + 1) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    have hbase : (fun τ ↦ alg2StagePsix 3 T (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ))
        (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) τ i -
        ψx (t₀ + T.implicit.nodes i * τ)) =O[l] (fun τ ↦ τ ^ 2) := by
      simpa [alg2StagePsix_apply_pos (hi := hi0)] using
        (algTaylor_moving_iteratedDeriv_sub_isBigO (m := 2) (by decide) hψx t₀
          (T.implicit.nodes prev) (T.implicit.nodes i)).mono hl
    have hpert : (fun τ ↦ alg2StagePsix 3 T (ψxHat τ) (ψxDerivPrevHat τ) τ i -
        alg2StagePsix 3 T (fun j ↦ ψx (t₀ + T.implicit.nodes j * τ))
          (fun j r ↦ iteratedDeriv r ψx (t₀ + T.implicit.nodes j * τ)) τ i) =O[l]
        (fun τ ↦ τ ^ 2) := by
      have ht1 : (fun τ : ℝ ↦ (ψxDeriv1Hat τ prev -
          deriv ψx (t₀ + T.implicit.nodes prev * τ)) *
          ((T.implicit.nodes i - T.implicit.nodes prev) * τ)) =O[l] (fun τ ↦ τ ^ 2) :=
        ((hψxDeriv1 prev).mul ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) l).const_mul_left
          (T.implicit.nodes i - T.implicit.nodes prev))).congr_right fun τ ↦ by ring
      refine ((hψxHat prev).add ht1).congr_left fun τ ↦ ?_
      rw [alg2StagePsix_apply_pos (hi := hi0), alg2StagePsix_apply_pos (hi := hi0),
        show (3 - 1 : ℕ) = 2 by rfl, algTaylor_two, algTaylor_two, iteratedDeriv_zero,
        iteratedDeriv_one]
      dsimp only [ψxDerivPrevHat]; simp; ring
    simpa using hpert.add hbase

/-- Fourth-order ($k = 3$) stage output accuracy for Repaired Algorithm 2 with numerically
approximated time-derivative profiles `ψxDeriv1Hat` ($\mathcal{O}(\tau)$ error) and second-order
`uxxHat`, `ψxHat` ($\mathcal{O}(\tau^2)$ error) along any filter `l ≤ 𝓝 0`. -/
theorem alg2_u_order4_hat_isBigO_of_filter {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 0) (t₀ ux0 : ℝ)
    {u uxx ψx : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (huxx : ContDiff ℝ 2 uxx) (hψx : ContDiff ℝ 2 ψx)
    (uxxHat ψxHat ψxDeriv1Hat : ℝ → Fin (s + 1) → ℝ)
    (huxxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ uxxHat τ j - uxx (t₀ + T.explicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ 2))
    (hψxHat : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxHat τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ ^ 2))
    (hψxDeriv1 : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxDeriv1Hat τ j - deriv ψx (t₀ + T.implicit.nodes j * τ)) =O[l] (fun τ ↦ τ))
    (ξOp ξxOp : ℕ → ℝ → ℝ → ℝ)
    (hξOp : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - ux0| < R → |a₂ - ux0| < R →
      |b₁ - u t₀| < R → |b₂ - u t₀| < R →
      |ξOp j a₁ b₁ - ξOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (hξx : ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - uxx t₀| < R → |a₂ - uxx t₀| < R →
      |b₁ - ux0| < R → |b₂ - ux0| < R →
      |ξxOp j a₁ b₁ - ξxOp j a₂ b₂| ≤ L * (|a₁ - a₂| + |b₁ - b₂|))
    (i : Fin (s + 1)) :
    let ψxDerivPrevHat : ℝ → Fin (s + 1) → ℕ → ℝ := fun τ j r ↦
      if r = 0 then ψxHat τ j else ψxDeriv1Hat τ j
    (fun τ : ℝ ↦ alg2StageU 3 T ux0 (fun r ↦ iteratedDeriv r u t₀)
        (fun j ↦ deriv u (t₀ + T.implicit.nodes j * τ)) (uxxHat τ) (ψxHat τ)
        (ψxDerivPrevHat τ) ξOp ξxOp τ i -
      exactIMEXStageU T ux0 u uxx ψx ξOp ξxOp t₀ τ i) =O[l] (fun τ ↦ τ ^ 4) := by
  intro ψxDerivPrevHat
  have hux_exact_tendsto : ∀ j : Fin (s + 1),
      Tendsto (fun τ ↦ exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) (𝓝 0) (𝓝 ux0) := fun j ↦ by
    obtain ⟨m, hm⟩ := j
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · change Tendsto (fun τ ↦ exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ 0) (𝓝 0) (𝓝 ux0); simp
      · obtain ⟨R, hR, L, hL⟩ := hξx
        let idx : Fin (s + 1) := ⟨m, hm⟩
        have hterm : ∀ j' ∈ Finset.univ.filter (· < idx), (fun τ ↦ T.explicit.matrix idx j' *
            ξxOp j'.1 (uxx (t₀ + T.explicit.nodes j' * τ))
              (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j')) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
          fun j' hj' ↦ by
          refine (Asymptotics.isBigO_iff.mpr
            ⟨‖ξxOp j'.1 (uxx t₀) ux0‖ + |L| * (R + R), ?_⟩).const_mul_left _
          filter_upwards [((huxx.continuous.tendsto t₀).comp
              (tendsto_add_mul_nhdsO4 t₀ (T.explicit.nodes j'))) (Metric.ball_mem_nhds _ hR),
            (ih j'.1 (Finset.mem_filter.mp hj').2 j'.2) (Metric.ball_mem_nhds _ hR)] with τ h1 h2
          have hlip := (hL j'.1 (Nat.lt_succ_iff.mp j'.2) _ (uxx t₀) _ ux0 h1
            (by simpa using hR) h2 (by simpa using hR)).trans
            ((mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)).trans
              (mul_le_mul_of_nonneg_left (add_le_add h1.le h2.le) (abs_nonneg L)))
          simpa using (by simpa using abs_add_le (ξxOp j'.1 (uxx t₀) ux0) (ξxOp j'.1
            (uxx (t₀ + T.explicit.nodes j' * τ)) (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j') -
              ξxOp j'.1 (uxx t₀) ux0) : |ξxOp j'.1 _ _| ≤ _).trans (add_le_add le_rfl hlip)
        have hmul_O : (fun τ : ℝ ↦ τ * (∑ j' ∈ Finset.univ.filter (· < idx),
              T.explicit.matrix idx j' * ξxOp j'.1 (uxx (t₀ + T.explicit.nodes j' * τ))
                (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j') +
            ∑ j' ∈ Finset.univ.filter (· ≤ idx),
              T.implicit.matrix idx j' * ψx (t₀ + T.implicit.nodes j' * τ))) =O[𝓝 0]
            (fun τ : ℝ ↦ τ) := by
          simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝 0)).mul
            ((isBigO_finset_sumO4 _ _ hterm).add (isBigO_finset_sumO4 _ _ fun j' _ ↦
              (continuous_comp_isBigO_oneO4 hψx.continuous t₀
                (T.implicit.nodes j') le_rfl).const_mul_left _))
        refine Tendsto.congr
          (fun τ ↦ (exactIMEXStageUx_apply_pos T ux0 uxx ψx ξxOp t₀ τ hm0).symm) ?_
        simpa using (tendsto_const_nhds (x := ux0)).add
          (hmul_O.trans_tendsto (tendsto_id : Tendsto (fun τ : ℝ ↦ τ) (𝓝 0) (𝓝 0)))
  have hux_hat : ∀ j : Fin (s + 1), (fun τ ↦ alg2StageUx 3 T ux0 (uxxHat τ) (ψxHat τ)
      (ψxDerivPrevHat τ) ξxOp τ j - exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j) =O[l]
      (fun τ ↦ τ ^ 3) := fun j ↦ by
    obtain ⟨m, hm⟩ := j
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · change (fun τ ↦ alg2StageUx _ _ _ _ _ _ _ τ 0 - exactIMEXStageUx _ _ _ _ _ _ τ 0) =O[l] _
        simp [Asymptotics.isBigO_zero]
      · let idx : Fin (s + 1) := ⟨m, hm⟩
        have hpsi : (fun τ ↦ ∑ j' ∈ Finset.univ.filter (· < idx), T.implicit.matrix idx j' *
              (ψxHat τ j' - ψx (t₀ + T.implicit.nodes j' * τ)) +
            T.implicit.matrix idx idx * (alg2StagePsix 3 T (ψxHat τ) (ψxDerivPrevHat τ) τ idx -
              ψx (t₀ + T.implicit.nodes idx * τ))) =O[l] (fun τ ↦ τ ^ 2) :=
          (isBigO_finset_sumO4 _ _ fun j' _ ↦ (hψxHat j').const_mul_left _).add
            ((alg2StagePsix_order4_hat_isBigO T hl t₀ hψx ψxHat ψxDeriv1Hat hψxHat
              hψxDeriv1 idx).const_mul_left _)
        have hxi_term : ∀ j' ∈ Finset.univ.filter (· < idx), (fun τ ↦ T.explicit.matrix idx j' *
            (ξxOp j'.1 (uxxHat τ j') (alg2StageUx 3 T ux0 (uxxHat τ) (ψxHat τ)
                (ψxDerivPrevHat τ) ξxOp τ j') -
              ξxOp j'.1 (uxx (t₀ + T.explicit.nodes j' * τ))
                (exactIMEXStageUx T ux0 uxx ψx ξxOp t₀ τ j'))) =O[l] (fun τ ↦ τ ^ 2) :=
          fun j' hj' ↦ (lipschitz2_sub_isBigO_O4 hl (by omega) (by omega) (uxx t₀) ux0
            (Nat.lt_succ_iff.mp j'.2) hξx ((huxx.continuous.tendsto t₀).comp
              (tendsto_add_mul_nhdsO4 t₀ _)) (hux_exact_tendsto j') (huxxHat j')
            (ih j'.1 (Finset.mem_filter.mp hj').2 j'.2)).const_mul_left _
        refine ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) l).mul
            ((isBigO_finset_sumO4 _ _ hxi_term).add hpsi)).congr (fun τ ↦ ?_) (fun τ ↦ by ring)
        have hp : Finset.univ.filter (· ≤ idx) = insert idx (Finset.univ.filter (· < idx)) := by
          ext a; simp [le_iff_eq_or_lt]
        rw [alg2StageUx_apply_pos (hi := hm0), exactIMEXStageUx_apply_pos (hi := hm0), hp,
          Finset.sum_insert (by simp), add_comm (T.implicit.matrix idx idx * _)]
        simp only [Finset.sum_sub_distrib, mul_sub]; ring
  have hxi_hat : ∀ j : Fin (s + 1), (fun τ ↦ alg2StageXi 3 T ux0 (fun r ↦ iteratedDeriv r u t₀)
      (uxxHat τ) (ψxHat τ) (ψxDerivPrevHat τ) ξOp ξxOp τ j -
      exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j) =O[l] (fun τ ↦ τ ^ 3) := fun j ↦
    lipschitz2_sub_isBigO_O4 hl (by omega) le_rfl ux0 (u t₀) (Nat.lt_succ_iff.mp j.2) hξOp
      (hux_exact_tendsto j) ((hu.continuous.tendsto t₀).comp (tendsto_add_mul_nhdsO4 t₀ _))
      (hux_hat j) ((alg1_uh_taylor_isBigO (k := 3) (by decide) hc0E t₀ hu j).mono hl)
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0; simp [iteratedDeriv_zero, Asymptotics.isBigO_zero]
  · have hsum := (isBigO_finset_sumO4 (Finset.univ.filter (· < i))
        (fun j τ ↦ T.explicit.matrix i j * (alg2StageXi 3 T ux0 (fun r ↦ iteratedDeriv r u t₀)
          (uxxHat τ) (ψxHat τ) (ψxDerivPrevHat τ) ξOp ξxOp τ j -
          exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j))
        fun j _ ↦ (hxi_hat j).const_mul_left _).sub
      (isBigO_finset_sumO4 (Finset.univ.filter (· ≤ i))
        (fun j τ ↦ T.implicit.matrix i j * (alg2StageXi 3 T ux0 (fun r ↦ iteratedDeriv r u t₀)
          (uxxHat τ) (ψxHat τ) (ψxDerivPrevHat τ) ξOp ξxOp τ j -
          exactIMEXStageXi T ux0 u uxx ψx ξOp ξxOp t₀ τ j))
        fun j _ ↦ (hxi_hat j).const_mul_left _)
    refine ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) l).mul hsum).congr ?_ (fun _ ↦ by ring)
    intro τ
    rw [alg2StageU_apply_pos (hi := hi0), exactIMEXStageU_apply_pos (hi := hi0), iteratedDeriv_zero]
    simp only [Finset.sum_sub_distrib, mul_sub]; ring

private lemma fdOneSidedForwardX_trig_isBigO (x lam : ℝ) (hlam : lam ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (d1 : ℝ) (hd1 : deriv g x = d1) :
    (fun τ : ℝ ↦ fdOneSidedForwardX (lam * τ) (fun x' _ ↦ g x') x 0 - d1) =O[𝓝[≠] 0]
      (fun τ ↦ τ ^ 2) := by
  have ht : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_nhdsO4 0 lam).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hlam h⟩
  have hO := (fdOneSidedForwardX_sub_deriv_isBigO (g := fun x' _ ↦ g x') (y := 0) hg x).comp_tendsto
    ht
  rw [hd1] at hO
  exact hO.trans (((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 2) (𝓝[≠] 0)).const_mul_left
    (lam ^ 2)).congr_left fun τ ↦ by dsimp only [Function.comp_def]; ring)

private lemma fdForward1_trig_isBigO (x lam : ℝ) (hlam : lam ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (d1 : ℝ) (hd1 : deriv g x = d1) :
    (fun τ : ℝ ↦ fdForward1 (lam * τ) g x - d1) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have ht : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_nhdsO4 0 lam).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hlam h⟩
  have hO := (fdForward1_sub_deriv_isBigO hg x).comp_tendsto ht
  rw [hd1] at hO
  exact hO.trans ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) _).const_mul_left lam)

private lemma fdForward2_trig_isBigO_O4 (x lam : ℝ) (hlam : lam ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (d2 : ℝ) (hd2 : iteratedDeriv 2 g x = d2) :
    (fun τ : ℝ ↦ fdForward2 (lam * τ) g x - d2) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
  have ht : Tendsto (fun τ : ℝ ↦ lam * τ) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((tendsto_add_mul_nhdsO4 0 lam).mono_left nhdsWithin_le_nhds).congr (fun _ ↦ zero_add _),
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ mul_ne_zero hlam h⟩
  have hO := (fdForward2_sub_iteratedDeriv_two_isBigO hg x).comp_tendsto ht
  rw [hd2] at hO
  exact hO.trans ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) _).const_mul_left lam)

/-- End-to-end fourth-order ($\mathcal{O}(\tau^4)$) Section 5.4 stage convergence on
`convHeat1DSol C` ($D = 1$, $k = 3$) using `fdOneSidedForwardX` ($\mathcal{O}(\tau^2)$)
on $u_{xx}$ for $u_{xxx}$, and `fdForward1` + `fdForward2` ($\mathcal{O}(\tau)$) on $u_{xxx}$ for
the Lax–Wendroff time derivative $\partial_t u_{xxx} = C u^{(4)} + u^{(5)}$. -/
theorem alg2_u_convHeat1DSol_order4_fd_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (C x t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : Fin (s + 1)) :
    let u := convHeat1DSol C
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t ↦ iteratedDeriv 3 (fun x' ↦ u x' t) x
    let ξOp : ℕ → ℝ → ℝ → ℝ := fun _ uxVal _ ↦ C * uxVal
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxxVal _ ↦ C * uxxVal
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦ fdOneSidedForwardX (lam * τ)
      (fun x' _ ↦ iteratedDeriv 2 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x') x 0
    let ψxDeriv1FD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      C * fdForward1 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x') x +
      fdForward2 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x') x
    let ψxDerivPrevFD : ℝ → Fin (s + 1) → ℕ → ℝ := fun τ j r ↦
      if r = 0 then ψxFD τ j else ψxDeriv1FD τ j
    (fun τ : ℝ ↦ alg2StageU 3 T ux0 (fun r ↦ iteratedDeriv r (u x) t₀)
        (fun j ↦ deriv (u x) (t₀ + T.implicit.nodes j * τ))
        (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (ψxFD τ) (ψxDerivPrevFD τ) ξOp ξxOp τ i -
      exactIMEXStageU T ux0 (u x) uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 4) := by
  intro u ux0 uxx ψx ξOp ξxOp ψxFD ψxDeriv1FD ψxDerivPrevFD
  have hcos_bd : ∀ c : ℝ, (fun τ ↦ Real.cos (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := fun c ↦ by
    simpa using continuous_comp_isBigO_oneO4 Real.continuous_cos 0 (C * c) nhdsWithin_le_nhds
  have hsin_bd : ∀ c : ℝ, (fun τ ↦ Real.sin (C * c * τ)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := fun c ↦ by
    simpa using continuous_comp_isBigO_oneO4 Real.continuous_sin 0 (C * c) nhdsWithin_le_nhds
  have hexp_bd : ∀ c : ℝ, (fun τ ↦ Real.exp (-(t₀ + c * τ))) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) :=
    fun c ↦ continuous_comp_isBigO_oneO4 (Real.continuous_exp.comp continuous_neg) t₀ c
      nhdsWithin_le_nhds
  have hsin_add : ∀ x' c τ : ℝ, Real.sin (x' + C * (t₀ + c * τ)) =
      Real.cos (C * c * τ) * Real.sin (x' + C * t₀) +
      Real.sin (C * c * τ) * Real.cos (x' + C * t₀) := fun x' c τ ↦ by
    rw [show x' + C * (t₀ + c * τ) = (x' + C * t₀) + C * c * τ by ring, Real.sin_add]; ring
  have hcos_add : ∀ x' c τ : ℝ, Real.cos (x' + C * (t₀ + c * τ)) =
      Real.cos (C * c * τ) * Real.cos (x' + C * t₀) -
      Real.sin (C * c * τ) * Real.sin (x' + C * t₀) := fun x' c τ ↦ by
    rw [show x' + C * (t₀ + c * τ) = (x' + C * t₀) + C * c * τ by ring, Real.cos_add]; ring
  have hψxFD : ∀ j : Fin (s + 1), (fun τ ↦ ψxFD τ j - ψx (t₀ + T.implicit.nodes j * τ)) =O[𝓝[≠] 0]
      (fun τ ↦ τ ^ 2) := fun j ↦ by
    have hfd1 := fdOneSidedForwardX_trig_isBigO x lam hlam
      (by fun_prop : ContDiff ℝ 3 fun x' ↦ Real.sin (x' + C * t₀)) (Real.cos (x + C * t₀))
      ((((hasDerivAt_id' x).add_const (C * t₀)).sin).deriv.trans (mul_one _))
    have hfd2 := fdOneSidedForwardX_trig_isBigO x lam hlam
      (by fun_prop : ContDiff ℝ 3 fun x' ↦ Real.cos (x' + C * t₀)) (-Real.sin (x + C * t₀))
      ((((hasDerivAt_id' x).add_const (C * t₀)).cos).deriv.trans (mul_one _))
    refine ((hexp_bd (T.implicit.nodes j)).mul
      (((hcos_bd (T.implicit.nodes j)).mul hfd1).add
        ((hsin_bd (T.implicit.nodes j)).mul hfd2))).neg_left.congr (fun τ ↦ ?_) (fun _ ↦ by simp)
    have hu2 : ∀ x', iteratedDeriv 2 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x' =
        -(Real.exp (-(t₀ + T.implicit.nodes j * τ)) *
          Real.sin (x' + C * (t₀ + T.implicit.nodes j * τ))) := fun x' ↦ by
      dsimp only [u]; rw [iteratedDeriv_two_x_convHeat1DSol, convHeat1DSol_apply]
    have h3 : ψx (t₀ + T.implicit.nodes j * τ) =
        -(Real.exp (-(t₀ + T.implicit.nodes j * τ)) *
          Real.cos (x + C * (t₀ + T.implicit.nodes j * τ))) := by
      simpa [ψx, u] using iteratedDeriv_odd_x_convHeat1DSol C 1 x (t₀ + T.implicit.nodes j * τ)
    simp_rw [ψxFD, fdOneSidedForwardX_apply, hu2, h3, hsin_add, hcos_add]; ring
  have hψxDeriv1FD : ∀ j : Fin (s + 1),
      (fun τ ↦ ψxDeriv1FD τ j - deriv ψx (t₀ + T.implicit.nodes j * τ)) =O[𝓝[≠] 0] (fun τ ↦ τ) :=
    fun j ↦ by
    let cj := T.implicit.nodes j
    have hu3 : ∀ τ x', iteratedDeriv 3 (fun s' ↦ u s' (t₀ + cj * τ)) x' =
        -(Real.exp (-(t₀ + cj * τ)) * Real.cos (x' + C * (t₀ + cj * τ))) := fun τ x' ↦ by
      simpa [u] using iteratedDeriv_odd_x_convHeat1DSol C 1 x' (t₀ + cj * τ)
    have h4O : (fun τ ↦ fdForward1 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + cj * τ)) x') x -
        iteratedDeriv 4 (fun x' ↦ u x' (t₀ + cj * τ)) x) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
      have hfd1 := fdForward1_trig_isBigO x lam hlam
        (by fun_prop : ContDiff ℝ 2 fun x' ↦ Real.cos (x' + C * t₀)) (-Real.sin (x + C * t₀))
        ((((hasDerivAt_id' x).add_const (C * t₀)).cos).deriv.trans (mul_one _))
      have hfd2 := fdForward1_trig_isBigO x lam hlam
        (by fun_prop : ContDiff ℝ 2 fun x' ↦ Real.sin (x' + C * t₀)) (Real.cos (x + C * t₀))
        ((((hasDerivAt_id' x).add_const (C * t₀)).sin).deriv.trans (mul_one _))
      refine ((hexp_bd cj).mul (((hcos_bd cj).mul hfd1).sub ((hsin_bd cj).mul hfd2))).neg_left.congr
        (fun τ ↦ ?_) (fun _ ↦ by simp)
      have hu4 : iteratedDeriv 4 (fun x' ↦ u x' (t₀ + cj * τ)) x =
          Real.exp (-(t₀ + cj * τ)) * Real.sin (x + C * (t₀ + cj * τ)) := by
        simpa [u, convHeat1DSol_apply] using iteratedDeriv_even_x_convHeat1DSol C 2 x (t₀ + cj * τ)
      simp_rw [fdForward1_apply, hu3, hu4, hcos_add, hsin_add]; ring
    have h5O : (fun τ ↦ fdForward2 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + cj * τ)) x') x -
        iteratedDeriv 5 (fun x' ↦ u x' (t₀ + cj * τ)) x) =O[𝓝[≠] 0] (fun τ ↦ τ) := by
      have hfd1 := fdForward2_trig_isBigO_O4 x lam hlam
        (by fun_prop : ContDiff ℝ 3 fun x' ↦ Real.cos (x' + C * t₀)) (-Real.cos (x + C * t₀))
        (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t₀)) x,
          show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_cos]; simp)
      have hfd2 := fdForward2_trig_isBigO_O4 x lam hlam
        (by fun_prop : ContDiff ℝ 3 fun x' ↦ Real.sin (x' + C * t₀)) (-Real.sin (x + C * t₀))
        (by rw [congrFun (iteratedDeriv_comp_add_const 2 Real.sin (C * t₀)) x,
          show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin]; simp)
      refine ((hexp_bd cj).mul (((hcos_bd cj).mul hfd1).sub ((hsin_bd cj).mul hfd2))).neg_left.congr
        (fun τ ↦ ?_) (fun _ ↦ by simp)
      have hu5 : iteratedDeriv 5 (fun x' ↦ u x' (t₀ + cj * τ)) x =
          Real.exp (-(t₀ + cj * τ)) * Real.cos (x + C * (t₀ + cj * τ)) := by
        simpa [u, convHeat1DSol_apply] using iteratedDeriv_odd_x_convHeat1DSol C 2 x (t₀ + cj * τ)
      simp_rw [fdForward2_apply, hu3, hu5, hcos_add]; ring
    refine ((h4O.const_mul_left C).add h5O).congr_left fun τ ↦ ?_
    have hlw := (laxWendroff_convHeat1DSol C x (t₀ + cj * τ)).2
    dsimp only [ψxDeriv1FD, cj, ψx, u]
    rw [hlw]; ring
  have hu : ContDiff ℝ 3 (u x) := by
    have h : u x = fun t' ↦ Real.exp (-t') * Real.sin (x + C * t') := rfl
    rw [h]; fun_prop
  have huxx : ContDiff ℝ 2 uxx := by
    have h : uxx = fun t' ↦ -(Real.exp (-t') * Real.sin (x + C * t')) := by
      ext t'; dsimp only [uxx, u]; rw [iteratedDeriv_two_x_convHeat1DSol, convHeat1DSol_apply]
    rw [h]; fun_prop
  have hψx : ContDiff ℝ 2 ψx := by
    have h : ψx = fun t' ↦ -(Real.exp (-t') * Real.cos (x + C * t')) := by
      ext t'; simpa [ψx, u] using iteratedDeriv_odd_x_convHeat1DSol C 1 x t'
    rw [h]; fun_prop
  have hlip : ∀ α₀ β₀, ∃ R > 0, ∃ L : ℝ, ∀ j ≤ s, ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - α₀| < R →
      |a₂ - α₀| < R → |b₁ - β₀| < R → |b₂ - β₀| < R →
      |(C * a₁) - (C * a₂)| ≤ L * (|a₁ - a₂| + |b₁ - b₂|) := fun _ _ ↦
    ⟨1, zero_lt_one, |C|, fun _ _ a₁ a₂ b₁ b₂ _ _ _ _ ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg C)⟩
  exact alg2_u_order4_hat_isBigO_of_filter T hc0E nhdsWithin_le_nhds t₀ ux0 hu huxx hψx
    (fun τ j ↦ uxx (t₀ + T.explicit.nodes j * τ)) ψxFD ψxDeriv1FD
    (fun _ ↦ by simpa using Asymptotics.isBigO_zero _ _) hψxFD hψxDeriv1FD ξOp ξxOp
    (hlip ux0 (u x t₀)) (hlip (uxx t₀) ux0) i

end FourthOrderStageAccuracy

/-! ### 3. Order-4 Quadrature Readout (`\label{sec:expO4}`) -/

section OrderFourReadout

/-- If an `(s + 1)`-stage Butcher tableau satisfies the order-1 through order-4 quadrature
conditions `∑ b_i c_i^r = 1 / (r + 1)` (`r = 0, 1, 2, 3`), then its boundary quadrature readout
approximates `ω (t + τ)` to order $\mathcal{O}(\tau^5)$ for every $C^5$ boundary trace `ω`. -/
theorem butcher_quadrature_orderFour_isBigO {s : ℕ} {T : ButcherTableau (s + 1)}
    (hord3 : T.IsOrderThree) (hord4 : (∑ i : Fin (s + 1), T.weights i * T.nodes i ^ 3) = 1 / 4)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ 5 ω) (t : ℝ) :
    (fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.weights i * deriv ω (t + T.nodes i * τ) - ω (t + τ))
      =O[𝓝 0] (fun τ ↦ τ ^ 5) := by
  have hω_exp : (fun τ ↦ ω (t + τ) - timeParamTaylor 5 ω t τ) =O[𝓝 0] (fun τ ↦ τ ^ 5) :=
    timeParamTaylor_sub_isBigO (m := 5) (by decide) t hω.contDiffAt
  have hderiv : ContDiff ℝ 4 (deriv ω) := (hω.of_le (by norm_num)).deriv' (n := 4)
  have htay_d : (fun δ ↦ deriv ω (t + δ) - timeParamTaylor 4 (deriv ω) t δ) =O[𝓝 0]
      (fun δ ↦ δ ^ 4) :=
    timeParamTaylor_sub_isBigO (m := 4) (by decide) t hderiv.contDiffAt
  have hstage : ∀ i : Fin (s + 1), (fun τ ↦ τ * (T.weights i * deriv ω (t + T.nodes i * τ)) -
      (T.weights i * deriv ω t * τ +
        T.weights i * T.nodes i * iteratedDeriv 2 ω t * τ ^ 2 +
        (1 / 2 : ℝ) * T.weights i * T.nodes i ^ 2 * iteratedDeriv 3 ω t * τ ^ 3 +
        (1 / 6 : ℝ) * T.weights i * T.nodes i ^ 3 * iteratedDeriv 4 ω t * τ ^ 4)) =O[𝓝 0]
      (fun τ ↦ τ ^ 5) := fun i ↦ by
    have hcomp : (fun τ : ℝ ↦ deriv ω (t + T.nodes i * τ) -
        timeParamTaylor 4 (deriv ω) t (T.nodes i * τ)) =O[𝓝 0] (fun τ ↦ τ ^ 4) := by
      have hsc : Tendsto (fun τ : ℝ ↦ T.nodes i * τ) (𝓝 0) (𝓝 0) := by
        simpa [mul_zero] using (by fun_prop : Continuous fun τ : ℝ ↦ T.nodes i * τ).tendsto 0
      have hpow : (fun τ : ℝ ↦ (T.nodes i * τ) ^ 4) =O[𝓝 0] (fun τ ↦ τ ^ 4) := by
        simpa [mul_pow] using
          (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 4) (𝓝 0)).const_mul_left (T.nodes i ^ 4)
      exact (htay_d.comp_tendsto hsc).trans hpow
    have hmul :=
      ((Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝 0)).const_mul_left (T.weights i)).mul hcomp
    refine hmul.congr ?_ ?_
    · intro τ
      simp only [id_eq, timeParamTaylor_apply, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        mul_one, Nat.factorial_one, one_mul, iteratedDeriv_one,
        show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat,
        ← iteratedDeriv_succ']
      norm_num; ring
    · intro τ; simp only [id_eq]; ring
  have hsum := Asymptotics.IsBigO.sum fun i (_ : i ∈ Finset.univ) ↦ hstage i
  have hcomb := hsum.sub hω_exp
  have hord1 : (∑ i : Fin (s + 1), T.weights i) = 1 := hord3.1.1
  have hord2 : (∑ i : Fin (s + 1), T.weights i * T.nodes i) = 1 / 2 := hord3.1.2
  have hord3' : (∑ i : Fin (s + 1), T.weights i * T.nodes i ^ 2) = 1 / 3 := hord3.2.1
  refine hcomb.congr_left fun τ ↦ ?_
  have htay5 : timeParamTaylor 5 ω t τ =
      ω t + deriv ω t * τ + (1 / 2 : ℝ) * iteratedDeriv 2 ω t * τ ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 ω t * τ ^ 3 +
        (1 / 24 : ℝ) * iteratedDeriv 4 ω t * τ ^ 4 := by
    simp only [timeParamTaylor_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      Nat.factorial_one, one_mul, iteratedDeriv_one]
    norm_num [Nat.factorial]
  have hs0 : (∑ i : Fin (s + 1), τ * (T.weights i * deriv ω (t + T.nodes i * τ))) =
      τ * ∑ i : Fin (s + 1), T.weights i * deriv ω (t + T.nodes i * τ) := by
    rw [Finset.mul_sum]
  have hs1 : (∑ i : Fin (s + 1), T.weights i * deriv ω t * τ) = deriv ω t * τ := by
    simp_rw [← Finset.sum_mul, hord1, one_mul]
  have hs2 : (∑ i : Fin (s + 1), T.weights i * T.nodes i * iteratedDeriv 2 ω t * τ ^ 2) =
      (1 / 2 : ℝ) * iteratedDeriv 2 ω t * τ ^ 2 := by
    simp_rw [← Finset.sum_mul, hord2]
  have hs3 : (∑ i : Fin (s + 1),
      (1 / 2 : ℝ) * T.weights i * T.nodes i ^ 2 * iteratedDeriv 3 ω t * τ ^ 3) =
      (1 / 6 : ℝ) * iteratedDeriv 3 ω t * τ ^ 3 := by
    have hmul3 : (∑ i : Fin (s + 1), (1 / 2 : ℝ) * T.weights i * T.nodes i ^ 2) = 1 / 6 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hord3']; norm_num
    simp_rw [← Finset.sum_mul, hmul3]
  have hs4 : (∑ i : Fin (s + 1),
      (1 / 6 : ℝ) * T.weights i * T.nodes i ^ 3 * iteratedDeriv 4 ω t * τ ^ 4) =
      (1 / 24 : ℝ) * iteratedDeriv 4 ω t * τ ^ 4 := by
    have hmul4 : (∑ i : Fin (s + 1), (1 / 6 : ℝ) * T.weights i * T.nodes i ^ 3) = 1 / 24 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hord4]; norm_num
    simp_rw [← Finset.sum_mul, hmul4]
  rw [htay5, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hs0, hs1, hs2, hs3, hs4]
  ring

/-- Local $\mathcal{O}(\tau^5)$ boundary readout accuracy for 4th-order IMEX Runge–Kutta schemes
with shared weights (`T.explicit.weights = T.implicit.weights`) whose implicit tableau satisfies
`IsOrderThree` and the 4th-order quadrature identity `∑ b_i c_i^3 = 1 / 4`. -/
theorem boundary_treatment_readout_order4_isBigO {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hord3 : T.implicit.IsOrderThree)
    (hord4 : (∑ i : Fin (s + 1), T.implicit.weights i * T.implicit.nodes i ^ 3) = 1 / 4)
    (hb : T.explicit.weights = T.implicit.weights) {ω : ℝ → ℝ} (hω : ContDiff ℝ 5 ω) (t : ℝ)
    {ξ ψ : ℝ → Fin (s + 1) → ℝ}
    (hstage : ∀ τ (i : Fin (s + 1)),
      T.implicit.weights i = 0 ∨ ψ τ i = deriv ω (t + T.implicit.nodes i * τ) - ξ τ i) :
    (fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i +
      τ * ∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i - ω (t + τ))
      =O[𝓝 0] (fun τ ↦ τ ^ 5) := by
  have heq : (fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i +
      τ * ∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i - ω (t + τ)) =
      fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.implicit.weights i *
        deriv ω (t + T.implicit.nodes i * τ) - ω (t + τ) := by
    ext τ
    have hsum : (∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i) +
        (∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i) =
        ∑ i : Fin (s + 1), T.implicit.weights i * deriv ω (t + T.implicit.nodes i * τ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb]
      rcases hstage τ i with h0 | hψ
      · simp [h0]
      · rw [hψ]; ring
    rw [show ω t + τ * ∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i +
        τ * ∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i - ω (t + τ) =
        ω t + τ * ((∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i) +
          (∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i)) - ω (t + τ) from by ring, hsum]
  rw [heq]
  exact butcher_quadrature_orderFour_isBigO hord3 hord4 hω t

/-- Combined Section 5.4 verification on `convHeat1DSol C` ($D = 1$, $k = 3$): for
any shared-node, shared-weight IMEX tableau `(s + 1)` with `T.explicit.nodes 0 = 0`,
`T.implicit.IsOrderThree`, and `∑ b_i c_i^3 = 1 / 4`, the unit-diffusive convective heat solution
satisfies `IsParabolicIBVP1D` and `IsFirstOrderPDESystem1D` on `(-1, 1) × (0, 5]`, both
Lax–Wendroff identities hold, Repaired Algorithm 2 achieves $\mathcal{O}(\tau^4)$ stage error with
the Footnote 1 FD hierarchy, and the IMEX readout achieves $\mathcal{O}(\tau^5)$ local accuracy. -/
theorem convHeat1DSol_order4_readout_isBigO {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (hc0E : T.explicit.nodes 0 = 0) (hc : T.HasSharedNodes)
    (hb : T.explicit.weights = T.implicit.weights) (hord3 : T.implicit.IsOrderThree)
    (hord4 : (∑ i : Fin (s + 1), T.implicit.weights i * T.implicit.nodes i ^ 3) = 1 / 4)
    (C x t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let u := convHeat1DSol C
    let ω : ℝ → ℝ := fun t ↦ u x t
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t ↦ iteratedDeriv 3 (fun x' ↦ u x' t) x
    let ξOp : ℕ → ℝ → ℝ → ℝ := fun _ uxVal _ ↦ C * uxVal
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxxVal _ ↦ C * uxxVal
    let ψxFD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦ fdOneSidedForwardX (lam * τ)
      (fun x' _ ↦ iteratedDeriv 2 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x') x 0
    let ψxDeriv1FD : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
      C * fdForward1 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x') x +
      fdForward2 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + T.implicit.nodes j * τ)) x') x
    let ψxDerivPrevFD : ℝ → Fin (s + 1) → ℕ → ℝ := fun τ j r ↦
      if r = 0 then ψxFD τ j else ψxDeriv1FD τ j
    IsParabolicIBVP1D (fun z ↦ -C * z) (fun q ↦ q) (fun _ _ _ ↦ 0)
      (fun x' ↦ u x' 0) u (-1) 1 5 u ∧
    IsFirstOrderPDESystem1D (fun z ↦ -C * z) (fun q ↦ 1 * q) (fun z _ _ ↦ (1 - 1) * z)
      (fun x' ↦ u x' 0) u (-1) 1 5 u (fun x' t ↦ Real.exp (-t) * Real.cos (x' + C * t)) ∧
    (∀ i : Fin (s + 1),
      (fun τ : ℝ ↦ alg2StageU 3 T ux0 (fun r ↦ iteratedDeriv r ω t₀)
          (fun j ↦ deriv ω (t₀ + T.implicit.nodes j * τ))
          (fun j ↦ uxx (t₀ + T.explicit.nodes j * τ)) (ψxFD τ) (ψxDerivPrevFD τ) ξOp ξxOp τ i -
        exactIMEXStageU T ux0 ω uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 4)) ∧
    ((fun τ ↦ ω t₀ + τ * ∑ i : Fin (s + 1), T.explicit.weights i *
          (C * deriv (fun x' ↦ u x' (t₀ + T.explicit.nodes i * τ)) x) +
        τ * ∑ i : Fin (s + 1), T.implicit.weights i *
          iteratedDeriv 2 (fun x' ↦ u x' (t₀ + T.implicit.nodes i * τ)) x -
        ω (t₀ + τ)) =O[𝓝 0] (fun τ ↦ τ ^ 5)) := by
  intro u ω ux0 uxx ψx ξOp ξxOp ψxFD ψxDeriv1FD ψxDerivPrevFD
  have hω : ContDiff ℝ 5 ω := by
    have h : ω = (fun p : ℝ × ℝ ↦ convHeat1DSol C p.1 p.2) ∘ (fun t ↦ (x, t)) := rfl
    rw [h]
    exact ((contDiff_convHeat1DSol C).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨convHeat1DSol_isParabolicIBVP1D_unitDiff C, convHeat1DSol_isFirstOrderPDESystem1D C 1,
    fun i ↦ alg2_u_convHeat1DSol_order4_fd_isBigO T hc0E C x t₀ hlam i, ?_⟩
  refine boundary_treatment_readout_order4_isBigO hord3 hord4 hb hω t₀ fun τ i ↦ Or.inr ?_
  have hpde := (convHeat1DSol_solves_pde C 1 x (t₀ + T.implicit.nodes i * τ)).deriv
  rw [((hasDerivAt_x_convHeat1DSol C x _).const_mul (-C)).deriv,
    ((hasDerivAt_deriv_x_convHeat1DSol C x _).const_mul 1).deriv] at hpde
  have hnode : T.explicit.nodes i = T.implicit.nodes i := (hc.apply i).symm
  rw [iteratedDeriv_two_x_convHeat1DSol]
  dsimp only [ω, u]
  rw [hnode, deriv_x_convHeat1DSol]
  linarith

/-- Concrete 4-stage shared-node, shared-weight, node-consistent DIRK–explicit IMEX Butcher
tableau with Simpson quadrature weights `(1/6, 1/3, 1/3, 1/6)` and nodes `(0, 1/2, 1/2, 1)`,
witnessing joint satisfiability of all fourth-order readout and stage-consistency hypotheses. -/
noncomputable def simpsonRK4Tableau : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 2 | 2, 1 => 1 / 4 | 2, 2 => 1 / 4
        | 3, 0 => 1 / 6 | 3, 1 => 1 / 3 | 3, 2 => 1 / 3 | 3, 3 => 1 / 6 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 }

/-- `simpsonRK4Tableau` is node-consistent, DIRK–explicit, satisfies `IsOrderThree`, and satisfies
the fourth-order quadrature identity `∑ b_i c_i^3 = 1 / 4`. -/
theorem simpsonRK4Tableau_properties :
    simpsonRK4Tableau.explicit.nodes 0 = 0 ∧
    simpsonRK4Tableau.HasSharedNodes ∧
    simpsonRK4Tableau.explicit.weights = simpsonRK4Tableau.implicit.weights ∧
    simpsonRK4Tableau.IsNodeConsistent ∧
    simpsonRK4Tableau.IsDIRKExplicit ∧
    simpsonRK4Tableau.implicit.IsOrderThree ∧
    (∑ i : Fin 4, simpsonRK4Tableau.implicit.weights i *
      simpsonRK4Tableau.implicit.nodes i ^ 3) = 1 / 4 := by
  refine ⟨rfl, rfl, rfl, ⟨fun i ↦ ?_, fun i ↦ ?_, rfl⟩,
    ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [simpsonRK4Tableau, Fin.sum_univ_four]
  · fin_cases i <;> norm_num [simpsonRK4Tableau, Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> simp_all [simpsonRK4Tableau]
  · fin_cases i <;> fin_cases j <;> simp_all [simpsonRK4Tableau]
  · norm_num [simpsonRK4Tableau, Fin.sum_univ_four]
  · norm_num [simpsonRK4Tableau, Fin.sum_univ_four]
  · norm_num [simpsonRK4Tableau, Fin.sum_univ_four]
  · norm_num [simpsonRK4Tableau, Fin.sum_univ_four]
  · norm_num [simpsonRK4Tableau, Fin.sum_univ_four]

/-- Concrete non-vacuity witness instantiating `convHeat1DSol_order4_readout_isBigO` on
`simpsonRK4Tableau` and `convHeat1DSol 0.1` ($C = 0.1, D = 1$). -/
theorem convHeat1DSol_simpsonRK4_order4_witness (x t₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    let u := convHeat1DSol 0.1
    let ω : ℝ → ℝ := fun t ↦ u x t
    let ux0 := deriv (fun x' ↦ u x' t₀) x
    let uxx : ℝ → ℝ := fun t ↦ iteratedDeriv 2 (fun x' ↦ u x' t) x
    let ψx : ℝ → ℝ := fun t ↦ iteratedDeriv 3 (fun x' ↦ u x' t) x
    let ξOp : ℕ → ℝ → ℝ → ℝ := fun _ uxVal _ ↦ 0.1 * uxVal
    let ξxOp : ℕ → ℝ → ℝ → ℝ := fun _ uxxVal _ ↦ 0.1 * uxxVal
    let ψxFD : ℝ → Fin 4 → ℝ := fun τ j ↦ fdOneSidedForwardX (lam * τ)
      (fun x' _ ↦ iteratedDeriv 2 (fun s' ↦ u s' (t₀ + simpsonRK4Tableau.implicit.nodes j * τ)) x')
      x 0
    let ψxDeriv1FD : ℝ → Fin 4 → ℝ := fun τ j ↦
      0.1 * fdForward1 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + simpsonRK4Tableau.implicit.nodes j * τ)) x')
        x +
      fdForward2 (lam * τ)
        (fun x' ↦ iteratedDeriv 3 (fun s' ↦ u s' (t₀ + simpsonRK4Tableau.implicit.nodes j * τ)) x')
        x
    let ψxDerivPrevFD : ℝ → Fin 4 → ℕ → ℝ := fun τ j r ↦
      if r = 0 then ψxFD τ j else ψxDeriv1FD τ j
    (∀ i : Fin 4,
      (fun τ : ℝ ↦ alg2StageU 3 simpsonRK4Tableau ux0 (fun r ↦ iteratedDeriv r ω t₀)
          (fun j ↦ deriv ω (t₀ + simpsonRK4Tableau.implicit.nodes j * τ))
          (fun j ↦ uxx (t₀ + simpsonRK4Tableau.explicit.nodes j * τ))
          (ψxFD τ) (ψxDerivPrevFD τ) ξOp ξxOp τ i -
        exactIMEXStageU simpsonRK4Tableau ux0 ω uxx ψx ξOp ξxOp t₀ τ i) =O[𝓝[≠] 0]
        (fun τ ↦ τ ^ 4)) ∧
    ((fun τ ↦ ω t₀ + τ * ∑ i : Fin 4, simpsonRK4Tableau.explicit.weights i *
          (0.1 * deriv (fun x' ↦ u x' (t₀ + simpsonRK4Tableau.explicit.nodes i * τ)) x) +
        τ * ∑ i : Fin 4, simpsonRK4Tableau.implicit.weights i *
          iteratedDeriv 2 (fun x' ↦ u x' (t₀ + simpsonRK4Tableau.implicit.nodes i * τ)) x -
        ω (t₀ + τ)) =O[𝓝 0] (fun τ ↦ τ ^ 5)) := by
  obtain ⟨hc0E, hc, hb, _, _, hord3, hord4⟩ := simpsonRK4Tableau_properties
  have h := convHeat1DSol_order4_readout_isBigO simpsonRK4Tableau hc0E hc hb hord3 hord4
    0.1 x t₀ hlam
  exact ⟨h.2.2.1, h.2.2.2⟩

end OrderFourReadout

end Papers.arxiv_2410_02927
