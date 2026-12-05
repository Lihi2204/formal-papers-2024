module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12460.Defs
public import Papers.arxiv_2403_12460.Filtration

/-!
# Iterative Regularization Methods and SVRG Primal, Dual, and Discrepancy Dynamics

Iterative regularization algorithms and pathwise primal, dual, and discrepancy-principle recursions
for Qinian Jin and Liuhong Chen, *"Stochastic variance reduced gradient method for linear ill-posed
inverse problems"* (`main.tex`, `arXiv:2403.12460v1`), formalized
under standard Lean axioms on general real Hilbert spaces.

## Main declarations

- **Reference iterative methods**: `landweberIter`, `landweberIter_zero`, `landweberIter_succ`,
  `sgdIter`, `sgdIter_zero`, `sgdIter_succ`, `svrg0Outer`, `svrg0Inner`, `svrg0Outer_zero`,
  `svrg0Inner_zero`, `svrg0Inner_succ`, `svrg0Outer_succ`.
- **Two-step-size primal SVRG dynamics**: `svrgFullGrad`, `svrgFullGrad_def`, `svrgFullGrad_sub`,
  `svrgStochGrad`, `svrgStochGrad_def`, `svrgStochGrad_sub`, `svrgOuter`, `svrgInner`,
  `svrgOuter_zero`, `svrgInner_zero`, `svrgInner_succ`, `svrgOuter_succ`,
  `svrgOuter_sub_svrgOuter`, `svrgInner_sub_svrgInner`, `dependsOnFinset_svrgOuter`,
  `dependsOnFinset_svrgInner`, `sum_svrgStochGrad`, `inv_smul_sum_svrgStochGrad`,
  `avg_norm_sq_svrgStochGrad_le`.
- **Dual-variable SVRG dynamics and primal-dual equivalence**: `svrgDualStochStep`,
  `svrgDualStochStep_def`, `adjoint_svrgDualStochStep`, `sum_svrgDualStochStep`,
  `avg_norm_sq_svrgDualStochStep_le`, `svrgDualOuter`, `svrgDualInner`, `svrgDualOuter_zero`,
  `svrgDualInner_zero`, `svrgDualInner_succ`, `svrgDualOuter_succ`,
  `svrgOuter_eq_add_adjoint_svrgDualOuter`, `svrgInner_eq_add_adjoint_svrgDualInner`,
  `dependsOnFinset_svrgDualOuter`, `dependsOnFinset_svrgDualInner`.
- **Discrepancy-principle SVRG dynamics**: `svrgDPFlag`, `svrgDPFlag_def`,
  `svrgDPFlag_eq_one_of_lt`, `svrgDPFlag_eq_zero_of_le`, `svrgDPFlag_nonneg`, `svrgDPFlag_sq`,
  `svrgDPFlag_eq_zero_or_one`, `svrgDPFlag_mul_le`, `svrgDPOuter`, `svrgDPInner`,
  `svrgDPOuter_zero`, `svrgDPInner_zero`, `svrgDPInner_succ`, `svrgDPOuter_succ`,
  `svrgDPInner_eq_outer_of_le`, `svrgDPOuter_succ_of_le`, `dependsOnFinset_svrgDPOuter`,
  `dependsOnFinset_svrgDPFlag_outer`, `dependsOnFinset_svrgDPInner`.

## Source correspondence

- Section 1: Landweber
  iteration, stochastic gradient descent, baseline single-step-size SVRG (Algorithm 1), and
  two-step-size SVRG (Algorithm 2).
- Section 3 (`\label{alg:SVRG2}`, lines 523–560): dual-variable SVRG formulation (Algorithm 3) and
  exact pathwise equivalence $x_n = x_0 + A^* \lambda_n$, $x_{n, k} = x_0 + A^* \lambda_{n, k}$.
- Section 5 (`\label{alg:SVRG-DP}`, lines 924–965): discrepancy-principle SVRG (Algorithm 4) with
  activity indicator $\mu_n \in \{0, 1\}$.

## Formalization Notes

- **Component norm parameter (`\label{L}`, equation `(1.6)`, line 279)**:
  `avg_norm_sq_svrgStochGrad_le` uses `maxSqOpNorm A` ($\max_i \|A_i\|^2$); see
  `README.md#formalization-notes` and
  `Counterexamples.lean`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

private lemma sum_norm_sub_centered_sq_le {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NeZero N] (u v : Fin N → H) :
    ∑ i : Fin N, ‖u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j)‖ ^ 2 ≤
      2 * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * ∑ i : Fin N, ‖v i‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let vbar : H := (N : ℝ)⁻¹ • ∑ j : Fin N, v j
  have hsum_v : ∑ i : Fin N, v i = (N : ℝ) • vbar := by
    simp [vbar, smul_smul, mul_inv_cancel₀ hN]
  have htwo (x w : H) : ‖x - w‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have hnn : 0 ≤ ‖x + w‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real]; rw [norm_add_sq_real] at hnn; linarith
  have hvar : ∑ i : Fin N, ‖v i - vbar‖ ^ 2 ≤ ∑ i : Fin N, ‖v i‖ ^ 2 := by
    have hexp (i : Fin N) : ‖v i - vbar‖ ^ 2 = ‖v i‖ ^ 2 - 2 * ⟪v i, vbar⟫_ℝ + ‖vbar‖ ^ 2 :=
      norm_sub_sq_real (v i) vbar
    simp_rw [hexp, sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hinner : ∑ i : Fin N, -(2 * ⟪v i, vbar⟫_ℝ) = -(2 * ((N : ℝ) * ‖vbar‖ ^ 2)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← sum_inner, hsum_v, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [hinner]
    have hNvbar : 0 ≤ (N : ℝ) * ‖vbar‖ ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
    linarith
  calc
    ∑ i : Fin N, ‖u i - (v i - vbar)‖ ^ 2
      ≤ ∑ i : Fin N, (2 * ‖u i‖ ^ 2 + 2 * ‖v i - vbar‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ htwo (u i) (v i - vbar)
    _ = 2 * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * ∑ i : Fin N, ‖v i - vbar‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * ∑ i : Fin N, ‖v i‖ ^ 2 := by gcongr

section DualStep

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

/-- Dual stochastic residual step
$\mu_{n, k} = e_i (A_i (x_{\mathrm{cur}} - x_{\mathrm{snap}})) + N^{-1} (A x_{\mathrm{snap}} - y)$
in `PiLp 2 Y` for dual-variable SVRG. -/
noncomputable def svrgDualStochStep (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) (i : Fin N) : PiLp 2 Y :=
  PiLp.single 2 i (A i (xCur - xSnap)) + (N : ℝ)⁻¹ • (piLp2 A xSnap - y)

theorem svrgDualStochStep_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) (i : Fin N) :
    svrgDualStochStep A y xSnap xCur i =
      PiLp.single 2 i (A i (xCur - xSnap)) + (N : ℝ)⁻¹ • (piLp2 A xSnap - y) := by rfl

omit [∀ i, InnerProductSpace ℝ (Y i)] in
private lemma sum_piLp_single_self (z : PiLp 2 Y) :
    ∑ i : Fin N, PiLp.single 2 i (z i) = z := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; exact Pi.single_eq_of_ne hij.symm _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Uniformly averaging `svrgDualStochStep A y xSnap xCur i` over `i ∈ Fin N` yields
`(N : ℝ)⁻¹ • (piLp2 A xCur - y)`. -/
theorem sum_svrgDualStochStep [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) :
    (N : ℝ)⁻¹ • ∑ i : Fin N, svrgDualStochStep A y xSnap xCur i =
      (N : ℝ)⁻¹ • (piLp2 A xCur - y) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  congr 1
  simp only [svrgDualStochStep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ hN, one_smul]
  have hsingle := sum_piLp_single_self (piLp2 A (xCur - xSnap))
  simp only [piLp2_apply] at hsingle
  rw [hsingle, map_sub]; abel

/-- Second-moment variance bound for `svrgDualStochStep`. -/
theorem avg_norm_sq_svrgDualStochStep_le [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖svrgDualStochStep A y xSnap xCur i‖ ^ 2 ≤
      2 / (N : ℝ) * ‖piLp2 A xSnap - y‖ ^ 2 + 2 / (N : ℝ) * ‖piLp2 A xCur - y‖ ^ 2 := by
  let rCur := piLp2 A xCur - y
  let rSnap := piLp2 A xSnap - y
  let u : Fin N → PiLp 2 Y := fun i ↦ PiLp.single 2 i (rCur i)
  let v : Fin N → PiLp 2 Y := fun i ↦ PiLp.single 2 i (rSnap i)
  have hrew (i : Fin N) :
      svrgDualStochStep A y xSnap xCur i = u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j) := by
    have hsub : u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j) =
        (u i - v i) + (N : ℝ)⁻¹ • ∑ j : Fin N, v j := by abel
    rw [hsub]
    simp only [svrgDualStochStep, u, v, sum_piLp_single_self, rCur, rSnap, ← PiLp.single_sub]
    congr 2
    rw [PiLp.sub_apply, PiLp.sub_apply, piLp2_apply, piLp2_apply, map_sub]; abel
  simp_rw [hrew]
  have h1 := sum_norm_sub_centered_sq_le u v
  have hsum_single (z : PiLp 2 Y) : ∑ i : Fin N, ‖PiLp.single 2 i (z i)‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_single rCur, hsum_single rSnap] at h1
  calc
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j)‖ ^ 2
      ≤ (N : ℝ)⁻¹ * (2 * ‖rCur‖ ^ 2 + 2 * ‖rSnap‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 / (N : ℝ) * ‖rSnap‖ ^ 2 + 2 / (N : ℝ) * ‖rCur‖ ^ 2 := by ring

end DualStep

section DPFlag

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Discrepancy-principle activity indicator $\mu(x) \in \{0, 1\}$, equal to `1` when
$\|A x - y^\delta\| > \tau \delta$ and `0` otherwise. -/
noncomputable def svrgDPFlag (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (τ δ : ℝ)
    (x : X) : ℝ :=
  if τ * δ < ‖piLp2 A x - yδ‖ then 1 else 0

theorem svrgDPFlag_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (τ δ : ℝ) (x : X) :
    svrgDPFlag A yδ τ δ x = if τ * δ < ‖piLp2 A x - yδ‖ then 1 else 0 := by rfl

/-- `svrgDPFlag` evaluates to `1` when `τ * δ < ‖piLp2 A x - yδ‖`. -/
theorem svrgDPFlag_eq_one_of_lt {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y} {τ δ : ℝ} {x : X}
    (h : τ * δ < ‖piLp2 A x - yδ‖) :
    svrgDPFlag A yδ τ δ x = 1 := by simp [svrgDPFlag, h]

/-- `svrgDPFlag` evaluates to `0` when `‖piLp2 A x - yδ‖ ≤ τ * δ`. -/
theorem svrgDPFlag_eq_zero_of_le {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y} {τ δ : ℝ} {x : X}
    (h : ‖piLp2 A x - yδ‖ ≤ τ * δ) :
    svrgDPFlag A yδ τ δ x = 0 := by simp [svrgDPFlag, not_lt.mpr h]

/-- `svrgDPFlag` is always nonnegative. -/
theorem svrgDPFlag_nonneg (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (τ δ : ℝ) (x : X) :
    0 ≤ svrgDPFlag A yδ τ δ x := by rw [svrgDPFlag_def]; split_ifs <;> norm_num

@[simp, grind =]
theorem svrgDPFlag_sq (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (τ δ : ℝ) (x : X) :
    svrgDPFlag A yδ τ δ x ^ 2 = svrgDPFlag A yδ τ δ x := by
  rw [svrgDPFlag_def]; split_ifs <;> norm_num

/-- `svrgDPFlag` takes values in `{0, 1}`. -/
theorem svrgDPFlag_eq_zero_or_one (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (τ δ : ℝ)
    (x : X) : svrgDPFlag A yδ τ δ x = 0 ∨ svrgDPFlag A yδ τ δ x = 1 := by
  rw [svrgDPFlag_def]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]

/-- Key discrepancy-principle bound $\mu(x) (\tau \delta) \le \mu(x) \|A x - y^\delta\|$. -/
theorem svrgDPFlag_mul_le (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (τ δ : ℝ) (x : X) :
    svrgDPFlag A yδ τ δ x * (τ * δ) ≤ svrgDPFlag A yδ τ δ x * ‖piLp2 A x - yδ‖ := by
  rcases lt_or_ge (τ * δ) ‖piLp2 A x - yδ‖ with h | h
  · rw [svrgDPFlag_eq_one_of_lt h, one_mul, one_mul]; exact h.le
  · rw [svrgDPFlag_eq_zero_of_le h, zero_mul, zero_mul]

end DPFlag

section Algorithms

variable {N : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Y : Fin N → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Landweber iterative regularization $x_{n+1} = x_n - \gamma A^*(A x_n - y)$ starting at
$x_0$. -/
noncomputable def landweberIter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (γ : ℝ)
    (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let xn := landweberIter A y γ x₀ n
    xn - γ • (piLp2 A).adjoint (piLp2 A xn - y)

@[simp, grind =]
theorem landweberIter_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (γ : ℝ) (x₀ : X) :
    landweberIter A y γ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem landweberIter_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (γ : ℝ) (x₀ : X)
    (n : ℕ) :
    landweberIter A y γ x₀ (n + 1) =
      landweberIter A y γ x₀ n -
        γ • (piLp2 A).adjoint (piLp2 A (landweberIter A y γ x₀ n) - y) := by rfl

/-- Stochastic gradient descent iteration
$x_{n+1}(\omega) = x_n(\omega) - \gamma_n A_{\omega(n)}^*(A_{\omega(n)} x_n(\omega) -
y_{\omega(n)})$ along $\omega : \mathbb{N} \to \mathrm{Fin}\,N$. -/
noncomputable def sgdIter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (γ : ℕ → ℝ) (x₀ : X) :
    ℕ → (ℕ → Fin N) → X
  | 0, _ => x₀
  | n + 1, ω =>
    let xn := sgdIter A y γ x₀ n ω
    xn - γ n • (A (ω n)).adjoint (A (ω n) xn - y (ω n))

@[simp, grind =]
theorem sgdIter_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (γ : ℕ → ℝ) (x₀ : X)
    (ω : ℕ → Fin N) : sgdIter A y γ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem sgdIter_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (γ : ℕ → ℝ) (x₀ : X)
    (n : ℕ) (ω : ℕ → Fin N) :
    sgdIter A y γ x₀ (n + 1) ω =
      sgdIter A y γ x₀ n ω -
        γ n • (A (ω n)).adjoint (A (ω n) (sgdIter A y γ x₀ n ω) - y (ω n)) := by rfl

/-- Full residual gradient $A^*(A x - y)$ for the linear system $A x = y$. -/
noncomputable def svrgFullGrad (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (x : X) : X :=
  (piLp2 A).adjoint (piLp2 A x - y)

theorem svrgFullGrad_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (x : X) :
    svrgFullGrad A y x = (piLp2 A).adjoint (piLp2 A x - y) := by rfl

/-- Variance-reduced stochastic gradient
$A_i^* A_i (x_{\mathrm{cur}} - x_{\mathrm{snap}}) + N^{-1} A^*(A x_{\mathrm{snap}} - y)$. -/
noncomputable def svrgStochGrad (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) (i : Fin N) : X :=
  (A i).adjoint (A i (xCur - xSnap)) + (N : ℝ)⁻¹ • svrgFullGrad A y xSnap

theorem svrgStochGrad_def (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) (i : Fin N) :
    svrgStochGrad A y xSnap xCur i =
      (A i).adjoint (A i (xCur - xSnap)) + (N : ℝ)⁻¹ • svrgFullGrad A y xSnap := by rfl

/-- Applying `(piLp2 A).adjoint` to `svrgDualStochStep` yields `svrgStochGrad`. -/
theorem adjoint_svrgDualStochStep (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) (i : Fin N) :
    (piLp2 A).adjoint (svrgDualStochStep A y xSnap xCur i) =
      svrgStochGrad A y xSnap xCur i := by
  simp [svrgDualStochStep, svrgStochGrad, svrgFullGrad]

/-- Outer snapshot sequence $x_n^\delta$ of baseline single-step-size SVRG. -/
noncomputable def svrg0Outer (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ : ℝ)
    (x₀ : X) : ℕ → SamplePath N → X
  | 0, _ => x₀
  | n + 1, ω =>
    let xSnap := svrg0Outer A y m γ x₀ n ω
    Nat.rec xSnap (fun k xk ↦ xk - γ • svrgStochGrad A y xSnap xk (ω (n, k))) m

/-- Inner iterate sequence $x_{n, k}^\delta$ of baseline single-step-size SVRG. -/
noncomputable def svrg0Inner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ : ℝ)
    (x₀ : X) (n k : ℕ) (ω : SamplePath N) : X :=
  let xSnap := svrg0Outer A y m γ x₀ n ω
  Nat.rec xSnap (fun j xj ↦ xj - γ • svrgStochGrad A y xSnap xj (ω (n, j))) k

@[simp, grind =]
theorem svrg0Outer_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ : ℝ) (x₀ : X)
    (ω : SamplePath N) : svrg0Outer A y m γ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem svrg0Inner_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ : ℝ) (x₀ : X)
    (n : ℕ) (ω : SamplePath N) :
    svrg0Inner A y m γ x₀ n 0 ω = svrg0Outer A y m γ x₀ n ω := by rfl

@[simp, grind =]
theorem svrg0Inner_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ : ℝ) (x₀ : X)
    (n k : ℕ) (ω : SamplePath N) :
    svrg0Inner A y m γ x₀ n (k + 1) ω =
      svrg0Inner A y m γ x₀ n k ω -
        γ • svrgStochGrad A y (svrg0Outer A y m γ x₀ n ω) (svrg0Inner A y m γ x₀ n k ω)
          (ω (n, k)) := by rfl

@[simp, grind =]
theorem svrg0Outer_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ : ℝ) (x₀ : X)
    (n : ℕ) (ω : SamplePath N) :
    svrg0Outer A y m γ x₀ (n + 1) ω = svrg0Inner A y m γ x₀ n m ω := by rfl

/-- Outer snapshot sequence $x_n^\delta$ of two-step-size SVRG. -/
noncomputable def svrgOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) : ℕ → SamplePath N → X
  | 0, _ => x₀
  | n + 1, ω =>
    let xSnap := svrgOuter A y m γ₀ γ₁ x₀ n ω
    Nat.rec (xSnap - γ₀ • svrgFullGrad A y xSnap)
      (fun k xk ↦ xk - γ₁ • svrgStochGrad A y xSnap xk (ω (n, k))) m

/-- Inner iterate sequence $x_{n, k}^\delta$ of two-step-size SVRG. -/
noncomputable def svrgInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n k : ℕ) (ω : SamplePath N) : X :=
  let xSnap := svrgOuter A y m γ₀ γ₁ x₀ n ω
  Nat.rec (xSnap - γ₀ • svrgFullGrad A y xSnap)
    (fun j xj ↦ xj - γ₁ • svrgStochGrad A y xSnap xj (ω (n, j))) k

@[simp, grind =]
theorem svrgOuter_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (ω : SamplePath N) : svrgOuter A y m γ₀ γ₁ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem svrgInner_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgInner A y m γ₀ γ₁ x₀ n 0 ω =
      svrgOuter A y m γ₀ γ₁ x₀ n ω - γ₀ • svrgFullGrad A y (svrgOuter A y m γ₀ γ₁ x₀ n ω) := by rfl

@[simp, grind =]
theorem svrgInner_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n k : ℕ) (ω : SamplePath N) :
    svrgInner A y m γ₀ γ₁ x₀ n (k + 1) ω =
      svrgInner A y m γ₀ γ₁ x₀ n k ω -
        γ₁ • svrgStochGrad A y (svrgOuter A y m γ₀ γ₁ x₀ n ω)
          (svrgInner A y m γ₀ γ₁ x₀ n k ω) (ω (n, k)) := by rfl

@[simp, grind =]
theorem svrgOuter_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgOuter A y m γ₀ γ₁ x₀ (n + 1) ω = svrgInner A y m γ₀ γ₁ x₀ n m ω := by rfl

/-- Difference linearity of `svrgFullGrad` in both data `y` and state `x`. -/
theorem svrgFullGrad_sub (A : ∀ i : Fin N, X →L[ℝ] Y i) (y₁ y₂ : PiLp 2 Y) (x₁ x₂ : X) :
    svrgFullGrad A y₁ x₁ - svrgFullGrad A y₂ x₂ = svrgFullGrad A (y₁ - y₂) (x₁ - x₂) := by
  simp only [svrgFullGrad, map_sub]; abel

/-- Difference linearity of `svrgStochGrad` jointly in `(y, xSnap, xCur)`. -/
theorem svrgStochGrad_sub (A : ∀ i : Fin N, X →L[ℝ] Y i) (y₁ y₂ : PiLp 2 Y)
    (xSnap₁ xSnap₂ xCur₁ xCur₂ : X) (i : Fin N) :
    svrgStochGrad A y₁ xSnap₁ xCur₁ i - svrgStochGrad A y₂ xSnap₂ xCur₂ i =
      svrgStochGrad A (y₁ - y₂) (xSnap₁ - xSnap₂) (xCur₁ - xCur₂) i := by
  rw [svrgStochGrad, svrgStochGrad, svrgStochGrad, ← svrgFullGrad_sub, smul_sub]
  simp only [map_sub]; abel

private lemma svrgInner_sub_of_outer_sub (A : ∀ i : Fin N, X →L[ℝ] Y i) (y₁ y₂ : PiLp 2 Y)
    (m : ℕ) (γ₀ γ₁ : ℝ) (x₁ x₂ : X) {n : ℕ} {ω : SamplePath N}
    (hn : svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - svrgOuter A y₂ m γ₀ γ₁ x₂ n ω =
      svrgOuter A (y₁ - y₂) m γ₀ γ₁ (x₁ - x₂) n ω) (k : ℕ) :
    svrgInner A y₁ m γ₀ γ₁ x₁ n k ω - svrgInner A y₂ m γ₀ γ₁ x₂ n k ω =
      svrgInner A (y₁ - y₂) m γ₀ γ₁ (x₁ - x₂) n k ω := by
  induction k with
  | zero => simp only [svrgInner_zero, ← hn, ← svrgFullGrad_sub, smul_sub]; abel
  | succ k ih => simp only [svrgInner_succ, ← hn, ← ih, ← svrgStochGrad_sub, smul_sub]; abel

/-- Pathwise affine-linearity difference identity for outer SVRG iterates. -/
theorem svrgOuter_sub_svrgOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y₁ y₂ : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₁ x₂ : X) (n : ℕ) (ω : SamplePath N) :
    svrgOuter A y₁ m γ₀ γ₁ x₁ n ω - svrgOuter A y₂ m γ₀ γ₁ x₂ n ω =
      svrgOuter A (y₁ - y₂) m γ₀ γ₁ (x₁ - x₂) n ω := by
  induction n with
  | zero => rfl
  | succ n ih => exact svrgInner_sub_of_outer_sub A y₁ y₂ m γ₀ γ₁ x₁ x₂ ih m

/-- Pathwise affine-linearity difference identity for inner SVRG iterates. -/
theorem svrgInner_sub_svrgInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y₁ y₂ : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₁ x₂ : X) (n k : ℕ) (ω : SamplePath N) :
    svrgInner A y₁ m γ₀ γ₁ x₁ n k ω - svrgInner A y₂ m γ₀ γ₁ x₂ n k ω =
      svrgInner A (y₁ - y₂) m γ₀ γ₁ (x₁ - x₂) n k ω :=
  svrgInner_sub_of_outer_sub A y₁ y₂ m γ₀ γ₁ x₁ x₂
    (svrgOuter_sub_svrgOuter A y₁ y₂ m γ₀ γ₁ x₁ x₂ n ω) k

private lemma dependsOnFinset_natRec_svrg (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    {m n : ℕ} {γ₀ γ₁ : SamplePath N → ℝ} {xSnap : SamplePath N → X}
    (hγ₀ : DependsOnFinset (pastPairs m n 0) γ₀)
    (hγ₁ : DependsOnFinset (pastPairs m n 0) γ₁)
    (hxSnap : DependsOnFinset (pastPairs m n 0) xSnap) (k : ℕ) :
    DependsOnFinset (pastPairs m n k) (fun ω ↦
      Nat.rec (motive := fun _ ↦ X) (xSnap ω - γ₀ ω • svrgFullGrad A y (xSnap ω))
        (fun j xj ↦ xj - γ₁ ω • svrgStochGrad A y (xSnap ω) xj (ω (n, j))) k) := by
  induction k with
  | zero => exact hγ₀.comp₂ hxSnap (fun g₀ xs ↦ xs - g₀ • svrgFullGrad A y xs)
  | succ k ih =>
    have hprev : DependsOnFinset (pastPairs m n k) (fun ω ↦ (γ₁ ω, xSnap ω)) :=
      (hγ₁.prodMk hxSnap).mono (fun p hp ↦ by simp only [mem_pastPairs] at hp ⊢; omega)
    exact (hprev.prodMk ih).step_coord
      (fun ⟨⟨g₁, xs⟩, xk⟩ i ↦ xk - g₁ • svrgStochGrad A y xs xk i)

/-- `svrgOuter A y m γ₀ γ₁ x₀ n` depends only on `pastPairs m n 0`. -/
theorem dependsOnFinset_svrgOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    DependsOnFinset (pastPairs m n 0) (svrgOuter A y m γ₀ γ₁ x₀ n) := by
  induction n with
  | zero => exact DependsOnFinset.const _ x₀
  | succ n ih =>
    rw [← pastPairs_at_freq m n]
    exact dependsOnFinset_natRec_svrg A y (DependsOnFinset.const _ γ₀) (DependsOnFinset.const _ γ₁)
      ih m

/-- `svrgInner A y m γ₀ γ₁ x₀ n k` depends only on `pastPairs m n k`. -/
theorem dependsOnFinset_svrgInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) :
    DependsOnFinset (pastPairs m n k) (svrgInner A y m γ₀ γ₁ x₀ n k) :=
  dependsOnFinset_natRec_svrg A y (DependsOnFinset.const _ γ₀) (DependsOnFinset.const _ γ₁)
    (dependsOnFinset_svrgOuter A y m γ₀ γ₁ x₀ n) k

/-- Summing `svrgStochGrad A y xSnap xCur i` over `i ∈ Fin N` recovers `svrgFullGrad A y xCur`. -/
theorem sum_svrgStochGrad [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) :
    ∑ i : Fin N, svrgStochGrad A y xSnap xCur i = svrgFullGrad A y xCur := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [svrgStochGrad, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ hN, one_smul]
  have hadj : ∑ i : Fin N, (A i).adjoint (A i (xCur - xSnap)) =
      (piLp2 A).adjoint (piLp2 A (xCur - xSnap)) := by
    simp [piLp2_adjoint_apply]
  rw [hadj, svrgFullGrad, svrgFullGrad, ← map_add]; congr 1; rw [map_sub]; abel

/-- Uniformly averaging `svrgStochGrad A y xSnap xCur i` over `i ∈ Fin N` yields
`(N : ℝ)⁻¹ • svrgFullGrad A y xCur`. -/
theorem inv_smul_sum_svrgStochGrad [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) :
    (N : ℝ)⁻¹ • ∑ i : Fin N, svrgStochGrad A y xSnap xCur i =
      (N : ℝ)⁻¹ • svrgFullGrad A y xCur := by rw [sum_svrgStochGrad]

/-- Second-moment variance bound for `svrgStochGrad`. -/
theorem avg_norm_sq_svrgStochGrad_le [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (xSnap xCur : X) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖svrgStochGrad A y xSnap xCur i‖ ^ 2 ≤
      2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xCur - y‖ ^ 2 +
        2 * maxSqOpNorm A / (N : ℝ) * ‖piLp2 A xSnap - y‖ ^ 2 := by
  let rCur := piLp2 A xCur - y
  let rSnap := piLp2 A xSnap - y
  let u : Fin N → X := fun i ↦ (A i).adjoint (rCur i)
  let v : Fin N → X := fun i ↦ (A i).adjoint (rSnap i)
  have hrew (i : Fin N) :
      svrgStochGrad A y xSnap xCur i = u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j) := by
    have hsub : u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j) =
        (u i - v i) + (N : ℝ)⁻¹ • ∑ j : Fin N, v j := by abel
    rw [hsub]
    simp only [svrgStochGrad, svrgFullGrad, piLp2_adjoint_apply, u, v, rCur, rSnap,
      ← (A i).adjoint.map_sub]
    congr 2
    rw [PiLp.sub_apply, PiLp.sub_apply, piLp2_apply, piLp2_apply, map_sub]; abel
  simp_rw [hrew]
  have h1 := sum_norm_sub_centered_sq_le u v
  have hu := sum_norm_adjoint_apply_sq_le A rCur
  have hv := sum_norm_adjoint_apply_sq_le A rSnap
  have hsum : ∑ i : Fin N, ‖u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j)‖ ^ 2 ≤
      2 * (maxSqOpNorm A * ‖rCur‖ ^ 2) + 2 * (maxSqOpNorm A * ‖rSnap‖ ^ 2) :=
    h1.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left hv (by positivity)))
  calc
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i - (v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j)‖ ^ 2
      ≤ (N : ℝ)⁻¹ * (2 * (maxSqOpNorm A * ‖rCur‖ ^ 2) + 2 * (maxSqOpNorm A * ‖rSnap‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * maxSqOpNorm A / (N : ℝ) * ‖rCur‖ ^ 2 +
          2 * maxSqOpNorm A / (N : ℝ) * ‖rSnap‖ ^ 2 := by ring

/-- Outer dual sequence $\lambda_n(\omega) \in Y$ of dual-variable SVRG starting at
$\lambda_0 = 0$. -/
noncomputable def svrgDualOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₀ : X) : ℕ → SamplePath N → PiLp 2 Y
  | 0, _ => 0
  | n + 1, ω =>
    let lamSnap := svrgDualOuter A y m γ₀ γ₁ x₀ n ω
    let xSnap := x₀ + (piLp2 A).adjoint lamSnap
    Nat.rec (lamSnap - γ₀ • (piLp2 A xSnap - y))
      (fun k lamk ↦
        lamk - γ₁ • svrgDualStochStep A y xSnap
          (x₀ + (piLp2 A).adjoint lamk) (ω (n, k))) m

/-- Inner dual sequence $\lambda_{n, k}(\omega) \in Y$ of dual-variable SVRG. -/
noncomputable def svrgDualInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) (ω : SamplePath N) : PiLp 2 Y :=
  let lamSnap := svrgDualOuter A y m γ₀ γ₁ x₀ n ω
  let xSnap := x₀ + (piLp2 A).adjoint lamSnap
  Nat.rec (lamSnap - γ₀ • (piLp2 A xSnap - y))
    (fun j lamj ↦
      lamj - γ₁ • svrgDualStochStep A y xSnap
        (x₀ + (piLp2 A).adjoint lamj) (ω (n, j))) k

private lemma svrgInner_eq_add_adjoint_of_outer (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) {n : ℕ} {ω : SamplePath N}
    (hn : svrgOuter A y m γ₀ γ₁ x₀ n ω =
      x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω)) (k : ℕ) :
    svrgInner A y m γ₀ γ₁ x₀ n k ω =
      x₀ + (piLp2 A).adjoint (svrgDualInner A y m γ₀ γ₁ x₀ n k ω) := by
  induction k with
  | zero =>
    rw [svrgInner_zero, hn, svrgFullGrad_def]
    change x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω) -
        γ₀ • (piLp2 A).adjoint
          (piLp2 A (x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω)) - y) =
      x₀ + (piLp2 A).adjoint
        (svrgDualOuter A y m γ₀ γ₁ x₀ n ω - γ₀ •
          (piLp2 A (x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω)) - y))
    simp only [map_sub, map_smul]; abel
  | succ k ih =>
    rw [svrgInner_succ]
    change svrgInner A y m γ₀ γ₁ x₀ n k ω -
        γ₁ • svrgStochGrad A y (svrgOuter A y m γ₀ γ₁ x₀ n ω)
          (svrgInner A y m γ₀ γ₁ x₀ n k ω) (ω (n, k)) =
      x₀ + (piLp2 A).adjoint
        (svrgDualInner A y m γ₀ γ₁ x₀ n k ω - γ₁ • svrgDualStochStep A y
          (x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω))
          (x₀ + (piLp2 A).adjoint (svrgDualInner A y m γ₀ γ₁ x₀ n k ω))
          (ω (n, k)))
    rw [← hn, ← ih, map_sub, map_smul, adjoint_svrgDualStochStep, ih]; abel

/-- Pathwise primal-dual equivalence (outer iterates): `svrgOuter` equals
`x₀ + A^* (svrgDualOuter)`. -/
theorem svrgOuter_eq_add_adjoint_svrgDualOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgOuter A y m γ₀ γ₁ x₀ n ω =
      x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω) := by
  induction n with
  | zero => simp [svrgOuter, svrgDualOuter]
  | succ n ih => exact svrgInner_eq_add_adjoint_of_outer A y m γ₀ γ₁ x₀ ih m

/-- Pathwise primal-dual equivalence (inner iterates): `svrgInner` equals
`x₀ + A^* (svrgDualInner)`. -/
theorem svrgInner_eq_add_adjoint_svrgDualInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (m : ℕ) (γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) (ω : SamplePath N) :
    svrgInner A y m γ₀ γ₁ x₀ n k ω =
      x₀ + (piLp2 A).adjoint (svrgDualInner A y m γ₀ γ₁ x₀ n k ω) :=
  svrgInner_eq_add_adjoint_of_outer A y m γ₀ γ₁ x₀
    (svrgOuter_eq_add_adjoint_svrgDualOuter A y m γ₀ γ₁ x₀ n ω) k

@[simp, grind =]
theorem svrgDualOuter_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (ω : SamplePath N) : svrgDualOuter A y m γ₀ γ₁ x₀ 0 ω = 0 := by rfl

@[simp, grind =]
theorem svrgDualInner_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgDualInner A y m γ₀ γ₁ x₀ n 0 ω =
      svrgDualOuter A y m γ₀ γ₁ x₀ n ω -
        γ₀ • (piLp2 A (svrgOuter A y m γ₀ γ₁ x₀ n ω) - y) := by
  change svrgDualOuter A y m γ₀ γ₁ x₀ n ω - γ₀ •
    (piLp2 A (x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω)) - y) = _
  rw [← svrgOuter_eq_add_adjoint_svrgDualOuter]

@[simp, grind =]
theorem svrgDualInner_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n k : ℕ) (ω : SamplePath N) :
    svrgDualInner A y m γ₀ γ₁ x₀ n (k + 1) ω =
      svrgDualInner A y m γ₀ γ₁ x₀ n k ω -
        γ₁ • svrgDualStochStep A y (svrgOuter A y m γ₀ γ₁ x₀ n ω)
          (svrgInner A y m γ₀ γ₁ x₀ n k ω) (ω (n, k)) := by
  change svrgDualInner A y m γ₀ γ₁ x₀ n k ω - γ₁ • svrgDualStochStep A y
    (x₀ + (piLp2 A).adjoint (svrgDualOuter A y m γ₀ γ₁ x₀ n ω))
    (x₀ + (piLp2 A).adjoint (svrgDualInner A y m γ₀ γ₁ x₀ n k ω))
    (ω (n, k)) = _
  rw [← svrgOuter_eq_add_adjoint_svrgDualOuter, ← svrgInner_eq_add_adjoint_svrgDualInner]

@[simp, grind =]
theorem svrgDualOuter_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ) (γ₀ γ₁ : ℝ)
    (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgDualOuter A y m γ₀ γ₁ x₀ (n + 1) ω = svrgDualInner A y m γ₀ γ₁ x₀ n m ω := by rfl

private lemma dependsOnFinset_natRec_svrgDual (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y)
    (γ₀ γ₁ : ℝ) (x₀ : X) {m n : ℕ} {lamSnap : SamplePath N → PiLp 2 Y}
    (hlam : DependsOnFinset (pastPairs m n 0) lamSnap) (k : ℕ) :
    DependsOnFinset (pastPairs m n k) (fun ω ↦
      let xSnap := x₀ + (piLp2 A).adjoint (lamSnap ω)
      Nat.rec (motive := fun _ ↦ PiLp 2 Y)
        (lamSnap ω - γ₀ • (piLp2 A xSnap - y))
        (fun j lamj ↦ lamj - γ₁ • svrgDualStochStep A y xSnap
          (x₀ + (piLp2 A).adjoint lamj) (ω (n, j))) k) := by
  induction k with
  | zero =>
    exact hlam.comp fun l ↦ l - γ₀ • (piLp2 A (x₀ + (piLp2 A).adjoint l) - y)
  | succ k ih =>
    have hsnap : DependsOnFinset (pastPairs m n k) lamSnap :=
      hlam.mono (fun p hp ↦ by simp only [mem_pastPairs] at hp ⊢; omega)
    exact (hsnap.prodMk ih).step_coord fun ⟨ls, lk⟩ i ↦
      lk - γ₁ • svrgDualStochStep A y
        (x₀ + (piLp2 A).adjoint ls)
        (x₀ + (piLp2 A).adjoint lk) i

/-- `svrgDualOuter` depends only on `pastPairs m n 0`. -/
theorem dependsOnFinset_svrgDualOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    DependsOnFinset (pastPairs m n 0) (svrgDualOuter A y m γ₀ γ₁ x₀ n) := by
  induction n with
  | zero => exact DependsOnFinset.const _ 0
  | succ n ih =>
    rw [← pastPairs_at_freq m n]
    exact dependsOnFinset_natRec_svrgDual A y γ₀ γ₁ x₀ ih m

/-- `svrgDualInner` depends only on `pastPairs m n k`. -/
theorem dependsOnFinset_svrgDualInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (y : PiLp 2 Y) (m : ℕ)
    (γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) :
    DependsOnFinset (pastPairs m n k) (svrgDualInner A y m γ₀ γ₁ x₀ n k) :=
  dependsOnFinset_natRec_svrgDual A y γ₀ γ₁ x₀ (dependsOnFinset_svrgDualOuter A y m γ₀ γ₁ x₀ n) k

/-- Outer snapshot sequence $x_n^\delta$ of discrepancy-principle SVRG. -/
noncomputable def svrgDPOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) : ℕ → SamplePath N → X
  | 0, _ => x₀
  | n + 1, ω =>
    let xn := svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω
    let μn := svrgDPFlag A yδ τ δ xn
    Nat.rec (xn - (γ₀ * μn) • svrgFullGrad A yδ xn)
      (fun k xk ↦ xk - (γ₁ * μn) • svrgStochGrad A yδ xn xk (ω (n, k))) m

/-- Inner iterate sequence $x_{n, k}^\delta$ of discrepancy-principle SVRG. -/
noncomputable def svrgDPInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) (ω : SamplePath N) : X :=
  let xn := svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω
  let μn := svrgDPFlag A yδ τ δ xn
  Nat.rec (xn - (γ₀ * μn) • svrgFullGrad A yδ xn)
    (fun j xj ↦ xj - (γ₁ * μn) • svrgStochGrad A yδ xn xj (ω (n, j))) k

@[simp, grind =]
theorem svrgDPOuter_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (ω : SamplePath N) :
    svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem svrgDPInner_zero (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n 0 ω =
      svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω -
        (γ₀ * svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω)) •
          svrgFullGrad A yδ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) := by rfl

@[simp, grind =]
theorem svrgDPInner_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) (ω : SamplePath N) :
    svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n (k + 1) ω =
      svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω -
        (γ₁ * svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω)) •
          svrgStochGrad A yδ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω)
            (svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω) (ω (n, k)) := by rfl

@[simp, grind =]
theorem svrgDPOuter_succ (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) (ω : SamplePath N) :
    svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω = svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n m ω := by rfl

/-- Once `‖piLp2 A (svrgDPOuter ... n ω) - yδ‖ ≤ τ * δ`, all inner iterates in epoch `n` remain
frozen at `svrgDPOuter ... n ω`. -/
theorem svrgDPInner_eq_outer_of_le {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y} {m : ℕ}
    {τ δ γ₀ γ₁ : ℝ} {x₀ : X} {n : ℕ} {ω : SamplePath N}
    (h : ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ) (k : ℕ) :
    svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k ω = svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω := by
  have hflag := svrgDPFlag_eq_zero_of_le h
  induction k with
  | zero => simp [hflag]
  | succ k ih => simp [hflag, ih]

/-- Once `‖piLp2 A (svrgDPOuter ... n ω) - yδ‖ ≤ τ * δ`, the next outer snapshot equals
`svrgDPOuter ... n ω`. -/
theorem svrgDPOuter_succ_of_le {A : ∀ i : Fin N, X →L[ℝ] Y i} {yδ : PiLp 2 Y} {m : ℕ}
    {τ δ γ₀ γ₁ : ℝ} {x₀ : X} {n : ℕ} {ω : SamplePath N}
    (h : ‖piLp2 A (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω) - yδ‖ ≤ τ * δ) :
    svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ (n + 1) ω = svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω := by
  rw [svrgDPOuter_succ, svrgDPInner_eq_outer_of_le h m]

/-- `svrgDPOuter` depends only on `pastPairs m n 0`. -/
theorem dependsOnFinset_svrgDPOuter (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    DependsOnFinset (pastPairs m n 0) (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n) := by
  induction n with
  | zero => exact DependsOnFinset.const _ x₀
  | succ n ih =>
    rw [← pastPairs_at_freq m n]
    have hμ := ih.comp (svrgDPFlag A yδ τ δ)
    exact dependsOnFinset_natRec_svrg A yδ (hμ.comp (γ₀ * ·)) (hμ.comp (γ₁ * ·)) ih m

/-- `svrgDPFlag` evaluated along `svrgDPOuter ... n` depends only on `pastPairs m n 0`. -/
theorem dependsOnFinset_svrgDPFlag_outer (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n : ℕ) :
    DependsOnFinset (pastPairs m n 0)
      (fun ω ↦ svrgDPFlag A yδ τ δ (svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n ω)) :=
  (dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n).comp (svrgDPFlag A yδ τ δ)

/-- `svrgDPInner` depends only on `pastPairs m n k`. -/
theorem dependsOnFinset_svrgDPInner (A : ∀ i : Fin N, X →L[ℝ] Y i) (yδ : PiLp 2 Y) (m : ℕ)
    (τ δ γ₀ γ₁ : ℝ) (x₀ : X) (n k : ℕ) :
    DependsOnFinset (pastPairs m n k) (svrgDPInner A yδ m τ δ γ₀ γ₁ x₀ n k) := by
  have hμ := dependsOnFinset_svrgDPFlag_outer A yδ m τ δ γ₀ γ₁ x₀ n
  exact dependsOnFinset_natRec_svrg A yδ (hμ.comp (γ₀ * ·)) (hμ.comp (γ₁ * ·))
    (dependsOnFinset_svrgDPOuter A yδ m τ δ γ₀ γ₁ x₀ n) k

end Algorithms

end Papers.arxiv_2403_12460
