module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng
   Wu, "Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via
   Small-gain Theorem", arXiv:2412.00659 (v1), https://arxiv.org/abs/2412.00659. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discrete-Time Signal Spaces, Causal Operator Gain, and Diagonal LTI Systems

This module formalizes under standard Lean axioms the one-sided $\ell_{2e}$ and $\ell_2$
signal spaces, causal operators and induced $\ell_2$ operator gain, discrete-time linear
time-invariant (LTI) state-space realizations, frequency-domain transfer matrices, and exact
operator-gain / $\mathcal{H}_\infty$-norm identities for first-order diagonal LTI blocks used
in `arXiv:2412.00659v1`.

## Main declarations

* `Papers.arxiv_2412_00659.truncL2Norm`, `Papers.arxiv_2412_00659.IsL2Seq`,
  `Papers.arxiv_2412_00659.l2Norm`, `Papers.arxiv_2412_00659.IsCausal`,
  `Papers.arxiv_2412_00659.IsBoundedCausal`, `Papers.arxiv_2412_00659.operatorGain`,
  `Papers.arxiv_2412_00659.memorylessOp`, `Papers.arxiv_2412_00659.expModifiedMemoryless`.
* `Papers.arxiv_2412_00659.DiscreteLTI`, `Papers.arxiv_2412_00659.DiscreteLTI.stateTraj`,
  `Papers.arxiv_2412_00659.DiscreteLTI.outTraj`, `Papers.arxiv_2412_00659.DiscreteLTI.ioMap`,
  `Papers.arxiv_2412_00659.DiscreteLTI.IsMinimal`,
  `Papers.arxiv_2412_00659.DiscreteLTI.expScale`,
  `Papers.arxiv_2412_00659.DiscreteLTI.transferMatrix`,
  `Papers.arxiv_2412_00659.DiscreteLTI.transferCLM`,
  `Papers.arxiv_2412_00659.DiscreteLTI.hInftyNorm`,
  `Papers.arxiv_2412_00659.rhoPlus`, `Papers.arxiv_2412_00659.rhoMinus`,
  `Papers.arxiv_2412_00659.oneBlockDiagLTI`, `Papers.arxiv_2412_00659.twoBlockDiagLTI`.

## Source correspondence

* `main.tex`, Section 1 (`lines 151–155`): signal spaces
  $\ell_{2e}$ and $\ell_2$, induced causal gain $\|K\|$, LTI transfer matrix $\hat K(z)$,
  and $\|\hat K(z)\|_\infty = \|K\|$ on diagonal LTI systems.
* `main.tex`, Section 3.1 (`\eqref{eqn:system_P}`,
  `lines 331–333`): discrete-time LTI state-space model and time-varying multipliers $\rho_+$
  and $\rho_-$ with frequency scaling $\hat P(\rho z)$.
* `main.tex`, Section 3.3 (`lines 538–555`): LTI
  $\mathcal{H}_\infty$ norms of `oneBlockDiagLTI`, `twoBlockDiagLTI`, and exponentially scaled
  first-order diagonal blocks.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00659

open scoped Matrix

/-! ### One-sided signal spaces $\ell_{2e}$ and $\ell_2$, causality, and induced operator gain -/

section SignalSpaces
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Finite-horizon $N$-step $\ell_2$ norm $\bigl(\sum_{k=0}^{N-1} \|x_k\|^2\bigr)^{1/2}$. -/
noncomputable def truncL2Norm (N : ℕ) (x : ℕ → E) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range N, ‖x k‖ ^ 2)

/-- Defining formula for `truncL2Norm`. -/
theorem truncL2Norm_def (N : ℕ) (x : ℕ → E) :
    truncL2Norm N x = Real.sqrt (∑ k ∈ Finset.range N, ‖x k‖ ^ 2) := rfl

/-- The $N$-step truncated $\ell_2$ norm of the zero sequence vanishes. -/
@[simp]
lemma truncL2Norm_zero (N : ℕ) : truncL2Norm N (0 : ℕ → E) = 0 := by simp [truncL2Norm]

/-- Nonnegativity of `truncL2Norm`. -/
theorem truncL2Norm_nonneg (N : ℕ) (x : ℕ → E) : 0 ≤ truncL2Norm N x := Real.sqrt_nonneg _

/-- Squared $N$-step truncated $\ell_2$ norm identity. -/
theorem truncL2Norm_sq (N : ℕ) (x : ℕ → E) :
    truncL2Norm N x ^ 2 = ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Locality of `truncL2Norm`: `truncL2Norm N x` depends only on $x_k$ for $k < N$. -/
theorem truncL2Norm_congr {N : ℕ} {x y : ℕ → E} (h : ∀ k < N, x k = y k) :
    truncL2Norm N x = truncL2Norm N y :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)])

/-- Monotonicity of `truncL2Norm N x` in the horizon $N$. -/
theorem truncL2Norm_mono {M N : ℕ} (hMN : M ≤ N) (x : ℕ → E) :
    truncL2Norm M x ≤ truncL2Norm N x :=
  Real.sqrt_le_sqrt
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ sq_nonneg _)

/-- Triangle inequality for the $N$-step truncated $\ell_2$ norm. -/
theorem truncL2Norm_add_le (N : ℕ) (x y : ℕ → E) :
    truncL2Norm N (x + y) ≤ truncL2Norm N x + truncL2Norm N y := by
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k : Fin N ↦ ‖x k‖
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k : Fin N ↦ ‖y k‖
  have hu : ‖u‖ = truncL2Norm N x := by
    rw [EuclideanSpace.norm_eq, truncL2Norm_def, ← Fin.sum_univ_eq_sum_range]; simp [u]
  have hv : ‖v‖ = truncL2Norm N y := by
    rw [EuclideanSpace.norm_eq, truncL2Norm_def, ← Fin.sum_univ_eq_sum_range]; simp [v]
  have huv : truncL2Norm N (x + y) ≤ ‖u + v‖ := by
    rw [EuclideanSpace.norm_eq, truncL2Norm_def, ← Fin.sum_univ_eq_sum_range]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    have hnn : 0 ≤ ‖x k‖ + ‖y k‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa [u, v, Real.norm_of_nonneg hnn] using
      (sq_le_sq₀ (norm_nonneg _) hnn).mpr (norm_add_le (x k) (y k))
  exact huv.trans ((norm_add_le u v).trans_eq (by rw [hu, hv]))

/-- Subtraction triangle inequality for the $N$-step truncated $\ell_2$ norm. -/
theorem truncL2Norm_sub_le (N : ℕ) (x y : ℕ → E) :
    truncL2Norm N (x - y) ≤ truncL2Norm N x + truncL2Norm N y := by
  have hneg : truncL2Norm N (-y) = truncL2Norm N y := by simp [truncL2Norm]
  simpa [sub_eq_add_neg, hneg] using truncL2Norm_add_le N x (-y)

/-- Square-summability predicate $x \in \ell_2(\mathbb{N}, E)$. -/
def IsL2Seq (x : ℕ → E) : Prop := Summable fun k : ℕ ↦ ‖x k‖ ^ 2

/-- Defining proposition for `IsL2Seq`. -/
theorem isL2Seq_def (x : ℕ → E) : IsL2Seq x = Summable fun k : ℕ ↦ ‖x k‖ ^ 2 := rfl

/-- Unfolding equivalence for `IsL2Seq`. -/
@[simp, grind =]
lemma isL2Seq_iff {x : ℕ → E} : IsL2Seq x ↔ Summable fun k : ℕ ↦ ‖x k‖ ^ 2 := Iff.rfl

/-- The zero sequence belongs to $\ell_2$. -/
theorem isL2Seq_zero : IsL2Seq (0 : ℕ → E) := by simp

/-- Closure of `IsL2Seq` under negation. -/
theorem IsL2Seq.neg {x : ℕ → E} (hx : IsL2Seq x) : IsL2Seq (-x) := by simpa [IsL2Seq] using hx

/-- Closure of `IsL2Seq` under addition. -/
theorem IsL2Seq.add {x y : ℕ → E} (hx : IsL2Seq x) (hy : IsL2Seq y) : IsL2Seq (x + y) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((hx.mul_left 2).add (hy.mul_left 2))
  dsimp only [Pi.add_apply]
  have h1 : ‖x k + y k‖ ^ 2 ≤ (‖x k‖ + ‖y k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x k) (y k)) 2
  have h2 : (‖x k‖ + ‖y k‖) ^ 2 + (‖x k‖ - ‖y k‖) ^ 2 = 2 * ‖x k‖ ^ 2 + 2 * ‖y k‖ ^ 2 := by ring
  linarith [sq_nonneg (‖x k‖ - ‖y k‖)]

/-- Closure of `IsL2Seq` under subtraction. -/
theorem IsL2Seq.sub {x y : ℕ → E} (hx : IsL2Seq x) (hy : IsL2Seq y) : IsL2Seq (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

/-- Closure of `IsL2Seq` under bounded scalar multiplication. -/
theorem IsL2Seq.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {x : ℕ → E} (hx : IsL2Seq x) (c : 𝕜) : IsL2Seq (c • x) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le c (x k)) 2).trans_eq (mul_pow _ _ 2))
    (hx.mul_left (‖c‖ ^ 2))

/-- Every finitely supported sequence belongs to $\ell_2$. -/
theorem isL2Seq_of_finite_support {x : ℕ → E} (h : {k : ℕ | x k ≠ 0}.Finite) : IsL2Seq x :=
  summable_of_ne_finset_zero (s := h.toFinset) fun k hk ↦ by
    have hxk : x k = 0 := by by_contra hne; exact hk (h.mem_toFinset.mpr hne)
    simp [hxk]

/-- Any sequence vanishing for $k \ge N$ belongs to $\ell_2$. -/
theorem isL2Seq_of_forall_ge_eq_zero {x : ℕ → E} {N : ℕ} (h : ∀ k ≥ N, x k = 0) : IsL2Seq x :=
  isL2Seq_of_finite_support ((Finset.range N).finite_toSet.subset fun k hk ↦ by
    simp only [Finset.coe_range, Set.mem_Iio]; by_contra hkN; exact hk (h k (le_of_not_gt hkN)))

/-- Full $\ell_2$ norm $\bigl(\sum_{k=0}^\infty \|x_k\|^2\bigr)^{1/2}$ of $x : \mathbb{N} \to E$. -/
noncomputable def l2Norm (x : ℕ → E) : ℝ := Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2)

/-- Defining formula for `l2Norm`. -/
theorem l2Norm_def (x : ℕ → E) : l2Norm x = Real.sqrt (∑' k : ℕ, ‖x k‖ ^ 2) := rfl

/-- The $\ell_2$ norm of the zero sequence vanishes. -/
@[simp]
lemma l2Norm_zero : l2Norm (0 : ℕ → E) = 0 := by simp [l2Norm]

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg (x : ℕ → E) : 0 ≤ l2Norm x := Real.sqrt_nonneg _

/-- Every finite-horizon truncation norm is at most `l2Norm x` when `IsL2Seq x`. -/
theorem truncL2Norm_le_l2Norm {x : ℕ → E} (hx : IsL2Seq x) (N : ℕ) :
    truncL2Norm N x ≤ l2Norm x :=
  Real.sqrt_le_sqrt (hx.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _)

/-- Pointwise bound `‖x k‖ ≤ l2Norm x` for $x \in \ell_2$. -/
theorem norm_apply_le_l2Norm {x : ℕ → E} (hx : IsL2Seq x) (k : ℕ) : ‖x k‖ ≤ l2Norm x := by
  refine le_trans ?_ (truncL2Norm_le_l2Norm hx (k + 1))
  rw [← Real.sqrt_sq (norm_nonneg (x k)), truncL2Norm_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- Uniform boundedness of all `truncL2Norm N x` implies `IsL2Seq x`. -/
theorem isL2Seq_of_forall_truncL2Norm_le {x : ℕ → E} {B : ℝ} (h : ∀ N : ℕ, truncL2Norm N x ≤ B) :
    IsL2Seq x :=
  summable_of_sum_range_le (c := B ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦
    (truncL2Norm_sq N x).symm.le.trans (pow_le_pow_left₀ (truncL2Norm_nonneg N x) (h N) 2)

/-- Uniform bound `truncL2Norm N x ≤ B` for all $N$ implies `l2Norm x ≤ B`. -/
theorem l2Norm_le_of_forall_truncL2Norm_le {x : ℕ → E} {B : ℝ}
    (h : ∀ N : ℕ, truncL2Norm N x ≤ B) : l2Norm x ≤ B := by
  have hB : 0 ≤ B := (truncL2Norm_nonneg 0 x).trans (h 0)
  have htsum : ∑' k : ℕ, ‖x k‖ ^ 2 ≤ B ^ 2 :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) fun N ↦
      (truncL2Norm_sq N x).symm.le.trans (pow_le_pow_left₀ (truncL2Norm_nonneg N x) (h N) 2)
  exact (Real.sqrt_le_sqrt htsum).trans_eq (Real.sqrt_sq hB)

/-- Triangle inequality for `l2Norm` on $\ell_2$ sequences. -/
theorem l2Norm_add_le {x y : ℕ → E} (hx : IsL2Seq x) (hy : IsL2Seq y) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y :=
  l2Norm_le_of_forall_truncL2Norm_le fun N ↦
    (truncL2Norm_add_le N x y).trans
      (add_le_add (truncL2Norm_le_l2Norm hx N) (truncL2Norm_le_l2Norm hy N))

/-- A sequence vanishing for $k \ge N$ satisfies `l2Norm x = truncL2Norm N x`. -/
theorem l2Norm_eq_truncL2Norm_of_forall_ge_eq_zero {x : ℕ → E} {N : ℕ} (h : ∀ k ≥ N, x k = 0) :
    l2Norm x = truncL2Norm N x :=
  congrArg Real.sqrt (tsum_eq_sum fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; simp [h k hk])

end SignalSpaces

section NormedSignalBridges
variable {E : Type*} [NormedAddCommGroup E]

/-- Bridge between `IsL2Seq x` and `Memℓp x 2`. -/
theorem isL2Seq_iff_memℓp {x : ℕ → E} : IsL2Seq x ↔ Memℓp x 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat,
    isL2Seq_iff]
  simp_rw [Real.rpow_two]

/-- Bridge between `l2Norm x` and the norm on `lp (fun _ : ℕ ↦ E) 2`. -/
theorem l2Norm_eq_lp_norm {x : ℕ → E} (hx : Memℓp x 2) :
    l2Norm x = ‖(⟨x, hx⟩ : lp (fun _ : ℕ ↦ E) 2)‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat,
    l2Norm_def, Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]

/-- For $x \in \ell_2$, `l2Norm x = 0` holds if and only if `x = 0`. -/
theorem l2Norm_eq_zero_iff {x : ℕ → E} (hx : IsL2Seq x) : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm_eq_lp_norm (isL2Seq_iff_memℓp.mp hx), lp.norm_eq_zero_iff]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

end NormedSignalBridges

section CausalOperators

/-- Causality of a sequence operator $K : (\mathbb{N} \to U) \to (\mathbb{N} \to Y)$. -/
def IsCausal {U Y : Type*} (K : (ℕ → U) → (ℕ → Y)) : Prop :=
  ∀ (N : ℕ) (x x' : ℕ → U), (∀ k < N, x k = x' k) → ∀ k < N, K x k = K x' k

/-- Memoryless operator $(K_\varphi x)_k = \varphi(x_k)$. -/
def memorylessOp {U Y : Type*} (φ : U → Y) (x : ℕ → U) (k : ℕ) : Y := φ (x k)

/-- Pointwise evaluation of `memorylessOp`. -/
@[simp, grind =]
lemma memorylessOp_apply {U Y : Type*} (φ : U → Y) (x : ℕ → U) (k : ℕ) :
    memorylessOp φ x k = φ (x k) := rfl

/-- Every memoryless operator is causal. -/
theorem isCausal_memorylessOp {U Y : Type*} (φ : U → Y) : IsCausal (memorylessOp φ) :=
  fun _ _ _ h k hk ↦ congrArg φ (h k hk)

/-- Exponentially modified memoryless operator $((\rho^{-1})^k \varphi(\rho^k x_k))_{k \ge 0}$. -/
noncomputable def expModifiedMemoryless {U Y : Type*} [SMul ℝ U] [SMul ℝ Y] (φ : U → Y) (ρ : ℝ)
    (x : ℕ → U) (k : ℕ) : Y := ((ρ⁻¹) ^ k) • φ ((ρ ^ k) • x k)

/-- Pointwise evaluation of `expModifiedMemoryless`. -/
@[simp, grind =]
lemma expModifiedMemoryless_apply {U Y : Type*} [SMul ℝ U] [SMul ℝ Y] (φ : U → Y) (ρ : ℝ)
    (x : ℕ → U) (k : ℕ) :
    expModifiedMemoryless φ ρ x k = ((ρ⁻¹) ^ k) • φ ((ρ ^ k) • x k) := rfl

/-- Every `expModifiedMemoryless φ ρ` operator is causal. -/
theorem isCausal_expModifiedMemoryless {U Y : Type*} [SMul ℝ U] [SMul ℝ Y] (φ : U → Y) (ρ : ℝ) :
    IsCausal (expModifiedMemoryless φ ρ) :=
  fun _ _ _ h k hk ↦ by simp [expModifiedMemoryless, h k hk]

section BoundedGain
variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y]

/-- Bounded causal operator on $\ell_{2e}$ with finite $\ell_2$ gain. -/
def IsBoundedCausal (K : (ℕ → U) → (ℕ → Y)) : Prop :=
  IsCausal K ∧ (∀ x, IsL2Seq x → IsL2Seq (K x)) ∧
    ∃ γ ≥ 0, ∀ x, IsL2Seq x → l2Norm (K x) ≤ γ * l2Norm x

/-- Induced $\ell_2$ operator gain $\|K\| = \sup_{x \in \ell_2,\, \|x\| \neq 0} \|K x\| / \|x\|$. -/
noncomputable def operatorGain (K : (ℕ → U) → (ℕ → Y)) : ℝ :=
  sSup { r : ℝ | ∃ x : ℕ → U, IsL2Seq x ∧ l2Norm x ≠ 0 ∧ r = l2Norm (K x) / l2Norm x }

/-- Nonnegativity of `operatorGain K`. -/
theorem operatorGain_nonneg (K : (ℕ → U) → (ℕ → Y)) : 0 ≤ operatorGain K := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨x, _, _, rfl⟩
  exact div_nonneg (l2Norm_nonneg (K x)) (l2Norm_nonneg x)

private lemma bddAbove_operatorGain_set {K : (ℕ → U) → (ℕ → Y)} (hK : IsBoundedCausal K) :
    BddAbove { r : ℝ | ∃ x : ℕ → U, IsL2Seq x ∧ l2Norm x ≠ 0 ∧ r = l2Norm (K x) / l2Norm x } := by
  obtain ⟨γ, _, hγ⟩ := hK.2.2; refine ⟨γ, ?_⟩; rintro _ ⟨x, hx, hne, rfl⟩
  exact (div_le_iff₀ (lt_of_le_of_ne (l2Norm_nonneg x) hne.symm)).mpr (hγ x hx)

/-- Induced gain bound `l2Norm (K x) ≤ operatorGain K * l2Norm x` for $x \in \ell_2$. -/
theorem l2Norm_apply_le_operatorGain {K : (ℕ → U) → (ℕ → Y)} (hK : IsBoundedCausal K)
    {x : ℕ → U} (hx : IsL2Seq x) : l2Norm (K x) ≤ operatorGain K * l2Norm x := by
  by_cases h0 : l2Norm x = 0
  · obtain ⟨γ, _, hγ⟩ := hK.2.2
    have hKx : l2Norm (K x) = 0 := le_antisymm (by simpa [h0] using hγ x hx) (l2Norm_nonneg _)
    simp [h0, hKx]
  · rw [← div_le_iff₀ (lt_of_le_of_ne (l2Norm_nonneg x) (Ne.symm h0))]
    exact le_csSup (bddAbove_operatorGain_set hK) ⟨x, hx, h0, rfl⟩

/-- Upper-bound characterization of `operatorGain K` for $\gamma \ge 0$. -/
theorem operatorGain_le_iff {K : (ℕ → U) → (ℕ → Y)} (hK : IsBoundedCausal K) {γ : ℝ}
    (hγ : 0 ≤ γ) : operatorGain K ≤ γ ↔ ∀ x, IsL2Seq x → l2Norm (K x) ≤ γ * l2Norm x := by
  refine ⟨fun hle x hx ↦ (l2Norm_apply_le_operatorGain hK hx).trans
    (mul_le_mul_of_nonneg_right hle (l2Norm_nonneg x)), fun h ↦ Real.sSup_le ?_ hγ⟩
  rintro _ ⟨x, hx, hne, rfl⟩
  exact (div_le_iff₀ (lt_of_le_of_ne (l2Norm_nonneg x) hne.symm)).mpr (h x hx)

/-- Causal truncation bound `truncL2Norm N (K x) ≤ operatorGain K * truncL2Norm N x`. -/
theorem truncL2Norm_apply_le_operatorGain {K : (ℕ → U) → (ℕ → Y)} (hK : IsBoundedCausal K)
    (N : ℕ) (x : ℕ → U) : truncL2Norm N (K x) ≤ operatorGain K * truncL2Norm N x := by
  let xN : ℕ → U := fun k ↦ if k < N then x k else 0
  have hxN_ge : ∀ k ≥ N, xN k = 0 := fun k hk ↦ by simp [xN, not_lt_of_ge hk]
  have hxN_lt : ∀ k < N, x k = xN k := fun k hk ↦ by simp [xN, hk]
  have hxN : IsL2Seq xN := isL2Seq_of_forall_ge_eq_zero hxN_ge
  have hxN_norm : l2Norm xN = truncL2Norm N x :=
    (l2Norm_eq_truncL2Norm_of_forall_ge_eq_zero hxN_ge).trans
      (truncL2Norm_congr fun k hk ↦ (hxN_lt k hk).symm)
  calc
    truncL2Norm N (K x) = truncL2Norm N (K xN) := truncL2Norm_congr (hK.1 N x xN hxN_lt)
    _ ≤ l2Norm (K xN) := truncL2Norm_le_l2Norm (hK.2.1 xN hxN) N
    _ ≤ operatorGain K * l2Norm xN := l2Norm_apply_le_operatorGain hK hxN
    _ = operatorGain K * truncL2Norm N x := by rw [hxN_norm]

private lemma isBoundedCausal_of_truncL2Norm_le {K : (ℕ → U) → (ℕ → Y)} {γ : ℝ}
    (hCausal : IsCausal K) (hγ : 0 ≤ γ)
    (hTrunc : ∀ (N : ℕ) (x : ℕ → U), truncL2Norm N (K x) ≤ γ * truncL2Norm N x) :
    IsBoundedCausal K ∧ operatorGain K ≤ γ := by
  have hB : ∀ x, IsL2Seq x → ∀ N, truncL2Norm N (K x) ≤ γ * l2Norm x := fun x hx N ↦
    (hTrunc N x).trans (mul_le_mul_of_nonneg_left (truncL2Norm_le_l2Norm hx N) hγ)
  have hBC : IsBoundedCausal K :=
    ⟨hCausal, fun x hx ↦ isL2Seq_of_forall_truncL2Norm_le (hB x hx),
      ⟨γ, hγ, fun x hx ↦ l2Norm_le_of_forall_truncL2Norm_le (hB x hx)⟩⟩
  exact ⟨hBC, (operatorGain_le_iff hBC hγ).mpr fun x hx ↦
    l2Norm_le_of_forall_truncL2Norm_le (hB x hx)⟩

private lemma isBoundedCausal_of_pointwise_norm_le {K : (ℕ → U) → (ℕ → Y)} {γ : ℝ}
    (hCausal : IsCausal K) (hγ : 0 ≤ γ) (hpt : ∀ (x : ℕ → U) (k : ℕ), ‖K x k‖ ≤ γ * ‖x k‖) :
    IsBoundedCausal K ∧ operatorGain K ≤ γ := by
  refine isBoundedCausal_of_truncL2Norm_le hCausal hγ fun N x ↦ ?_
  rw [truncL2Norm_def, truncL2Norm_def, ← Real.sqrt_sq hγ, ← Real.sqrt_mul (sq_nonneg γ),
    Finset.mul_sum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hpt x k) 2).trans_eq (mul_pow _ _ 2))

/-- Bounded causality of `memorylessOp φ` under $\|\varphi(u)\| \le \gamma \|u\|$. -/
theorem isBoundedCausal_memorylessOp {φ : U → Y} {γ : ℝ} (hγ : 0 ≤ γ)
    (hφ : ∀ u, ‖φ u‖ ≤ γ * ‖u‖) : IsBoundedCausal (memorylessOp φ) :=
  (isBoundedCausal_of_pointwise_norm_le (isCausal_memorylessOp φ) hγ fun x k ↦ hφ (x k)).1

/-- Gain bound `operatorGain (memorylessOp φ) ≤ γ` under $\|\varphi(u)\| \le \gamma \|u\|$. -/
theorem operatorGain_memorylessOp_le {φ : U → Y} {γ : ℝ} (hγ : 0 ≤ γ)
    (hφ : ∀ u, ‖φ u‖ ≤ γ * ‖u‖) : operatorGain (memorylessOp φ) ≤ γ :=
  (isBoundedCausal_of_pointwise_norm_le (isCausal_memorylessOp φ) hγ fun x k ↦ hφ (x k)).2

private lemma norm_expModifiedMemoryless_le [NormedSpace ℝ U] [NormedSpace ℝ Y]
    {φ : U → Y} {ρ γ : ℝ} (hρ : 0 < ρ) (hφ : ∀ u, ‖φ u‖ ≤ γ * ‖u‖) (x : ℕ → U) (k : ℕ) :
    ‖expModifiedMemoryless φ ρ x k‖ ≤ γ * ‖x k‖ := by
  have hinv : 0 ≤ (ρ⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hρ.le) k
  rw [expModifiedMemoryless_apply, norm_smul, Real.norm_of_nonneg hinv]
  calc
    (ρ⁻¹) ^ k * ‖φ ((ρ ^ k) • x k)‖ ≤ (ρ⁻¹) ^ k * (γ * ‖(ρ ^ k) • x k‖) :=
      mul_le_mul_of_nonneg_left (hφ _) hinv
    _ = γ * (((ρ⁻¹ * ρ) ^ k) * ‖x k‖) := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hρ.le k), mul_pow]; ring
    _ = γ * ‖x k‖ := by simp [inv_mul_cancel₀ hρ.ne']

/-- Bounded causality of `expModifiedMemoryless φ ρ` for $\rho > 0$ and sector gain $\gamma$. -/
theorem isBoundedCausal_expModifiedMemoryless [NormedSpace ℝ U] [NormedSpace ℝ Y]
    {φ : U → Y} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hφ : ∀ u, ‖φ u‖ ≤ γ * ‖u‖) :
    IsBoundedCausal (expModifiedMemoryless φ ρ) :=
  (isBoundedCausal_of_pointwise_norm_le (isCausal_expModifiedMemoryless φ ρ) hγ
    (norm_expModifiedMemoryless_le hρ hφ)).1

/-- Gain bound `operatorGain (expModifiedMemoryless φ ρ) ≤ γ` for $\rho > 0$. -/
theorem operatorGain_expModifiedMemoryless_le [NormedSpace ℝ U] [NormedSpace ℝ Y]
    {φ : U → Y} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hφ : ∀ u, ‖φ u‖ ≤ γ * ‖u‖) :
    operatorGain (expModifiedMemoryless φ ρ) ≤ γ :=
  (isBoundedCausal_of_pointwise_norm_le (isCausal_expModifiedMemoryless φ ρ) hγ
    (norm_expModifiedMemoryless_le hρ hφ)).2

end BoundedGain
end CausalOperators

/-! ### Discrete-time LTI state-space systems, transfer function, and $\mathcal{H}_\infty$ norm -/

section DiscreteLTISystems

/-- Discrete-time LTI state-space realization $(A, B, C, D)$ on $\mathbb{R}^d, \mathbb{R}^p,
\mathbb{R}^q$. -/
@[ext]
structure DiscreteLTI (d p q : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{d \times d}$. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Input matrix $B \in \mathbb{R}^{d \times p}$. -/
  B : Matrix (Fin d) (Fin p) ℝ
  /-- Output matrix $C \in \mathbb{R}^{q \times d}$. -/
  C : Matrix (Fin q) (Fin d) ℝ
  /-- Direct feedthrough matrix $D \in \mathbb{R}^{q \times p}$. -/
  D : Matrix (Fin q) (Fin p) ℝ

/-- Exponentially growing multiplier $(\rho_+ v)_k = \rho^k v_k$. -/
def rhoPlus {E : Type*} [SMul ℝ E] (ρ : ℝ) (v : ℕ → E) (k : ℕ) : E := (ρ ^ k) • v k

/-- Pointwise evaluation of `rhoPlus`. -/
@[simp, grind =]
lemma rhoPlus_apply {E : Type*} [SMul ℝ E] (ρ : ℝ) (v : ℕ → E) (k : ℕ) :
    rhoPlus ρ v k = (ρ ^ k) • v k := rfl

/-- Exponentially inverse-weighted multiplier $(\rho_- v)_k = (\rho^{-1})^k v_k$. -/
noncomputable def rhoMinus {E : Type*} [SMul ℝ E] (ρ : ℝ) (v : ℕ → E) (k : ℕ) : E :=
  ((ρ⁻¹) ^ k) • v k

/-- Pointwise evaluation of `rhoMinus`. -/
@[simp, grind =]
lemma rhoMinus_apply {E : Type*} [SMul ℝ E] (ρ : ℝ) (v : ℕ → E) (k : ℕ) :
    rhoMinus ρ v k = ((ρ⁻¹) ^ k) • v k := rfl

/-- Left-inverse identity `rhoMinus ρ (rhoPlus ρ v) = v` for $\rho \neq 0$. -/
theorem rhoMinus_rhoPlus {E : Type*} [AddCommMonoid E] [Module ℝ E] {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : ℕ → E) : rhoMinus ρ (rhoPlus ρ v) = v := by
  funext k; rw [rhoMinus_apply, rhoPlus_apply, smul_smul, ← mul_pow, inv_mul_cancel₀ hρ, one_pow,
    one_smul]

/-- Right-inverse identity `rhoPlus ρ (rhoMinus ρ v) = v` for $\rho \neq 0$. -/
theorem rhoPlus_rhoMinus {E : Type*} [AddCommMonoid E] [Module ℝ E] {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : ℕ → E) : rhoPlus ρ (rhoMinus ρ v) = v := by
  funext k; rw [rhoPlus_apply, rhoMinus_apply, smul_smul, ← mul_pow, mul_inv_cancel₀ hρ, one_pow,
    one_smul]

namespace DiscreteLTI
variable {d p q : ℕ} (P : DiscreteLTI d p q)

/-- State trajectory $x_{k+1} = A x_k + B v_k$ starting at $x_0$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stateTraj (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (Matrix.controlTrajectory P.A P.B (EuclideanSpace.equiv (Fin d) ℝ x₀)
      (fun j ↦ EuclideanSpace.equiv (Fin p) ℝ (v j)) k)

/-- Coordinate representation of `P.stateTraj` as `Matrix.controlTrajectory`. -/
@[simp]
lemma equiv_stateTraj (x₀ : EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    EuclideanSpace.equiv (Fin d) ℝ (P.stateTraj x₀ v k) =
      Matrix.controlTrajectory P.A P.B (EuclideanSpace.equiv (Fin d) ℝ x₀)
        (fun j ↦ EuclideanSpace.equiv (Fin p) ℝ (v j)) k := rfl

/-- Initial state `P.stateTraj x₀ v 0 = x₀`. -/
@[simp, grind =]
lemma stateTraj_zero (x₀ : EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin p)) :
    P.stateTraj x₀ v 0 = x₀ := rfl

/-- One-step state transition `P.stateTraj x₀ v (k + 1) = A x_k + B v_k`. -/
@[simp, grind =]
lemma stateTraj_succ (x₀ : EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    P.stateTraj x₀ v (k + 1) =
      Matrix.toEuclideanLin P.A (P.stateTraj x₀ v k) + Matrix.toEuclideanLin P.B (v k) := rfl

/-- Output trajectory $y_k = C x_k + D v_k$ on `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def outTraj (x₀ : EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin p))
    (k : ℕ) : EuclideanSpace ℝ (Fin q) :=
  Matrix.toEuclideanLin P.C (P.stateTraj x₀ v k) + Matrix.toEuclideanLin P.D (v k)

/-- Defining formula for `P.outTraj`. -/
theorem outTraj_def (x₀ : EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin p))
    (k : ℕ) :
    P.outTraj x₀ v k =
      Matrix.toEuclideanLin P.C (P.stateTraj x₀ v k) + Matrix.toEuclideanLin P.D (v k) := rfl

/-- Coordinate evaluation of `P.outTraj`. -/
@[simp]
lemma equiv_outTraj (x₀ : EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    EuclideanSpace.equiv (Fin q) ℝ (P.outTraj x₀ v k) =
      P.C *ᵥ EuclideanSpace.equiv (Fin d) ℝ (P.stateTraj x₀ v k) +
        P.D *ᵥ EuclideanSpace.equiv (Fin p) ℝ (v k) := rfl

/-- Zero-initial-state input-output operator `P.ioMap := P.outTraj 0`. -/
noncomputable def ioMap :
    (ℕ → EuclideanSpace ℝ (Fin p)) → (ℕ → EuclideanSpace ℝ (Fin q)) := P.outTraj 0

/-- Pointwise evaluation of `P.ioMap`. -/
@[simp, grind =]
lemma ioMap_apply (v : ℕ → EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    P.ioMap v k = P.outTraj 0 v k := rfl

/-- Locality of `P.stateTraj` with respect to past inputs $j < k$. -/
theorem stateTraj_congr (x₀ : EuclideanSpace ℝ (Fin d))
    {v v' : ℕ → EuclideanSpace ℝ (Fin p)} {k : ℕ} (h : ∀ j < k, v j = v' j) :
    P.stateTraj x₀ v k = P.stateTraj x₀ v' k :=
  congrArg _ (Matrix.controlTrajectory_congr fun j hj ↦ congrArg _ (h j hj))

/-- Causality of `P.ioMap`. -/
theorem isCausal_ioMap : IsCausal P.ioMap := fun _ v v' h k hk ↦ by
  simp only [ioMap_apply, outTraj]
  rw [P.stateTraj_congr 0 (fun j hj ↦ h j (lt_trans hj hk)), h k hk]

/-- Kalman minimality: $(A, B)$ is controllable and $(A, C)$ is observable. -/
def IsMinimal : Prop := Matrix.IsControllable P.A P.B ∧ Matrix.IsObservable P.A P.C

/-- Defining proposition for `DiscreteLTI.IsMinimal`. -/
theorem isMinimal_def : P.IsMinimal =
    (Matrix.IsControllable P.A P.B ∧ Matrix.IsObservable P.A P.C) := rfl

/-- Unfolding equivalence for `DiscreteLTI.IsMinimal`. -/
@[simp, grind =]
lemma isMinimal_iff {P : DiscreteLTI d p q} :
    P.IsMinimal ↔ Matrix.IsControllable P.A P.B ∧ Matrix.IsObservable P.A P.C := Iff.rfl

/-- Exponentially scaled LTI realization $P_\rho = (\rho^{-1} A, \rho^{-1} B, C, D)$. -/
noncomputable def expScale (ρ : ℝ) : DiscreteLTI d p q := ⟨ρ⁻¹ • P.A, ρ⁻¹ • P.B, P.C, P.D⟩

@[simp] lemma expScale_A (ρ : ℝ) : (P.expScale ρ).A = ρ⁻¹ • P.A := rfl
@[simp] lemma expScale_B (ρ : ℝ) : (P.expScale ρ).B = ρ⁻¹ • P.B := rfl
@[simp] lemma expScale_C (ρ : ℝ) : (P.expScale ρ).C = P.C := rfl
@[simp] lemma expScale_D (ρ : ℝ) : (P.expScale ρ).D = P.D := rfl

/-- State trajectory scaling identity under `P.expScale ρ` and `rhoMinus ρ`. -/
theorem stateTraj_expScale_rhoMinus (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ℕ → EuclideanSpace ℝ (Fin p)) :
    (P.expScale ρ).stateTraj x₀ (rhoMinus ρ v) = rhoMinus ρ (P.stateTraj x₀ v) := by
  funext k; induction k with
  | zero => simp [rhoMinus]
  | succ k ih =>
    rw [stateTraj_succ, ih]
    simp only [expScale_A, expScale_B, rhoMinus_apply, stateTraj_succ, map_smul,
      LinearMap.smul_apply, smul_smul, pow_succ, smul_add]

/-- Output trajectory scaling identity under `P.expScale ρ` and `rhoMinus ρ`. -/
theorem outTraj_expScale_rhoMinus (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (v : ℕ → EuclideanSpace ℝ (Fin p)) :
    (P.expScale ρ).outTraj x₀ (rhoMinus ρ v) = rhoMinus ρ (P.outTraj x₀ v) := by
  funext k; simp only [outTraj, expScale_C, expScale_D, stateTraj_expScale_rhoMinus,
    rhoMinus_apply, map_smul, smul_add]

/-- Complex transfer matrix $\hat P(z) = D + C (z I - A)^{-1} B$. -/
noncomputable def transferMatrix (z : ℂ) : Matrix (Fin q) (Fin p) ℂ :=
  P.D.map Complex.ofReal +
    P.C.map Complex.ofReal * (z • 1 - P.A.map Complex.ofReal)⁻¹ * P.B.map Complex.ofReal

private lemma matrix_inv_smul_complex {n : ℕ} {c : ℂ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℂ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    simp only [Matrix.inv_def, Matrix.det_smul, Fintype.card_fin, Matrix.adjugate_smul,
      Ring.inverse_eq_inv']
    by_cases hdet : M.det = 0
    · simp [hdet]
    · simp only [smul_smul]; congr 1
      rw [Nat.add_sub_cancel, pow_succ']; field_simp [hc, hdet]

/-- Frequency-scaling identity `(P.expScale ρ).transferMatrix z = P.transferMatrix (ρ * z)` for
$\rho \neq 0$. -/
theorem transferMatrix_expScale {ρ : ℝ} (hρ : ρ ≠ 0) (z : ℂ) :
    (P.expScale ρ).transferMatrix z = P.transferMatrix ((ρ : ℂ) * z) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hmapA : (ρ⁻¹ • P.A).map Complex.ofReal = (ρ : ℂ)⁻¹ • P.A.map Complex.ofReal := by
    ext i j; simp
  have hmapB : (ρ⁻¹ • P.B).map Complex.ofReal = (ρ : ℂ)⁻¹ • P.B.map Complex.ofReal := by
    ext i j; simp
  have hsub : z • (1 : Matrix (Fin d) (Fin d) ℂ) - (ρ : ℂ)⁻¹ • P.A.map Complex.ofReal =
      (ρ : ℂ)⁻¹ • (((ρ : ℂ) * z) • (1 : Matrix (Fin d) (Fin d) ℂ) - P.A.map Complex.ofReal) := by
    rw [smul_sub, smul_smul, inv_mul_cancel_left₀ hρc]
  simp only [transferMatrix, expScale_A, expScale_B, expScale_C, expScale_D, hmapA, hmapB, hsub,
    matrix_inv_smul_complex (inv_ne_zero hρc), inv_inv, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ hρc, one_smul]

/-- Continuous $\mathbb{C}$-linear operator induced by `P.transferMatrix z` on `EuclideanSpace`. -/
noncomputable def transferCLM (z : ℂ) : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
  (Matrix.toEuclideanLin (P.transferMatrix z)).toContinuousLinearMap

/-- Discrete-time $\mathcal{H}_\infty$ norm
$\sup_{\omega \in [-\pi, \pi]} \|\hat P(\mathrm{e}^{\mathrm{i}\omega})\|$. -/
noncomputable def hInftyNorm : ℝ :=
  sSup ((fun ω : ℝ ↦ ‖P.transferCLM (Complex.exp (Complex.I * ω))‖) '' Set.Icc (-Real.pi) Real.pi)

/-- Nonnegativity of `P.hInftyNorm`. -/
theorem hInftyNorm_nonneg : 0 ≤ P.hInftyNorm := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _

end DiscreteLTI

/-- Operator conjugation identity `rhoMinus ρ (P.ioMap (rhoPlus ρ v)) = (P.expScale ρ).ioMap v`
for $\rho \neq 0$. -/
theorem rhoMinus_ioMap_rhoPlus {d p q : ℕ} (P : DiscreteLTI d p q) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : ℕ → EuclideanSpace ℝ (Fin p)) :
    rhoMinus ρ (P.ioMap (rhoPlus ρ v)) = (P.expScale ρ).ioMap v := by
  change rhoMinus ρ (P.outTraj 0 (rhoPlus ρ v)) = (P.expScale ρ).outTraj 0 v
  rw [← P.outTraj_expScale_rhoMinus ρ 0 (rhoPlus ρ v), rhoMinus_rhoPlus hρ]

end DiscreteLTISystems

/-! ### First-order diagonal and two-block diagonal LTI systems -/

section DiagonalLTI

private def diagLTI (d : ℕ) (α β : Fin d → ℝ) : DiscreteLTI d d d :=
  ⟨Matrix.diagonal α, Matrix.diagonal β, 1, 0⟩

private lemma isMinimal_diagLTI {d : ℕ} {α β : Fin d → ℝ} (hβ : ∀ i, β i ≠ 0) :
    (diagLTI d α β).IsMinimal := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isControllable_iff, eq_top_iff]; intro y _
    have h0 := Matrix.pow_mul_mulVec_mem_reachableSubmodule (Matrix.diagonal α)
      (Matrix.diagonal β) 0 (fun i ↦ (β i)⁻¹ * y i)
    have hmul : (Matrix.diagonal α ^ 0 * Matrix.diagonal β) *ᵥ (fun i ↦ (β i)⁻¹ * y i) = y := by
      ext i; simp [Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hβ i)]
    rwa [hmul] at h0
  · rw [Matrix.isObservable_iff, eq_bot_iff]; intro x hx
    simpa [diagLTI] using (Matrix.mem_unobservableSubmodule_iff.mp hx) 0

private lemma ioMap_diagLTI_coord {d : ℕ} (α β : Fin d → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    (diagLTI d α β).ioMap v k i =
      ∑ j ∈ Finset.range k, α i ^ (k - 1 - j) * β i * v j i := by
  have h := congrFun ((diagLTI d α β).equiv_outTraj 0 v k) i
  simp only [diagLTI, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
    DiscreteLTI.equiv_stateTraj, Matrix.controlTrajectory_eq_pow_add_sum,
    map_zero, Matrix.mulVec_zero, zero_add] at h
  refine h.trans ((Finset.sum_apply i _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_))
  simp [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, mul_assoc]

private lemma sum_geom_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ l ∈ Finset.range k, r ^ l ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ k), ← neg_sub 1 r, neg_div_neg_eq, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 k))
    (inv_nonneg.mpr (sub_pos.mpr hr1).le)).trans_eq (one_mul _)

private lemma sum_conv_swap_eq (r : ℝ) (w : ℕ → ℝ) :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * w j ^ 2) =
      ∑ j ∈ Finset.range N, w j ^ 2 * ∑ l ∈ Finset.range (N - 1 - j), r ^ l
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_conv_swap_eq r w N, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [show N - j = (N - 1 - j) + 1 by omega, Finset.sum_range_succ, mul_add,
      mul_comm (r ^ (N - 1 - j))]

private lemma scalar_conv_l2_bound {a b : ℝ} (ha : |a| < 1) (hb : 0 ≤ b) (N : ℕ) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * b * w j) ^ 2 ≤
      (b / (1 - |a|)) ^ 2 * ∑ j ∈ Finset.range N, w j ^ 2 := by
  set r := |a|; have hr0 : 0 ≤ r := abs_nonneg a; have h1r : 0 < 1 - r := sub_pos.mpr ha
  have hstep : ∀ k : ℕ, (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * b * w j) ^ 2 ≤
      b ^ 2 * (1 - r)⁻¹ * ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * w j ^ 2 := fun k ↦ by
    have habs : |∑ j ∈ Finset.range k, a ^ (k - 1 - j) * b * w j| ≤
        b * ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * |w j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hb]; ring
    have hnn : 0 ≤ b * ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * |w j| :=
      mul_nonneg hb (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _))
    have hsq1 : (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * b * w j) ^ 2 ≤
        b ^ 2 * (∑ j ∈ Finset.range k, r ^ (k - 1 - j) * |w j|) ^ 2 := by
      simpa [mul_pow] using sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg hnn).symm)
    have hcs : (∑ j ∈ Finset.range k, r ^ (k - 1 - j) * |w j|) ^ 2 ≤
        (1 - r)⁻¹ * ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * w j ^ 2 := by
      have hrew : (∑ j ∈ Finset.range k, r ^ (k - 1 - j) * |w j|) =
          ∑ j ∈ Finset.range k, Real.sqrt (r ^ (k - 1 - j)) *
            (Real.sqrt (r ^ (k - 1 - j)) * |w j|) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _)]
      rw [hrew]; refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      have hA : (∑ j ∈ Finset.range k, Real.sqrt (r ^ (k - 1 - j)) ^ 2) ≤ (1 - r)⁻¹ :=
        ((Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (pow_nonneg hr0 _)).trans
          (Finset.sum_range_reflect (fun l ↦ r ^ l) k)).le.trans (sum_geom_lt_one hr0 ha k)
      have hB : (∑ j ∈ Finset.range k, (Real.sqrt (r ^ (k - 1 - j)) * |w j|) ^ 2) =
          ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * w j ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _), sq_abs]
      rw [hB]; exact mul_le_mul_of_nonneg_right hA
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _))
    exact (hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg b))).trans_eq
      (mul_assoc _ _ _).symm
  have hswap : (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * w j ^ 2) ≤
      (1 - r)⁻¹ * ∑ j ∈ Finset.range N, w j ^ 2 := by
    rw [sum_conv_swap_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (sum_geom_lt_one hr0 ha _) (sq_nonneg _)
  calc
    ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range k, a ^ (k - 1 - j) * b * w j) ^ 2
      ≤ b ^ 2 * (1 - r)⁻¹ *
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * w j ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ b ^ 2 * (1 - r)⁻¹ * ((1 - r)⁻¹ * ∑ j ∈ Finset.range N, w j ^ 2) :=
        mul_le_mul_of_nonneg_left hswap (mul_nonneg (sq_nonneg b) (inv_nonneg.mpr h1r.le))
    _ = (b / (1 - r)) ^ 2 * ∑ j ∈ Finset.range N, w j ^ 2 := by rw [div_eq_mul_inv]; ring

private lemma isBoundedCausal_ioMap_diagLTI {d : ℕ} {α β : Fin d → ℝ} {γ : ℝ}
    (hα : ∀ i, |α i| < 1) (hβ : ∀ i, 0 ≤ β i) (hγ : 0 ≤ γ)
    (hbound : ∀ i, β i / (1 - |α i|) ≤ γ) :
    IsBoundedCausal (diagLTI d α β).ioMap ∧ operatorGain (diagLTI d α β).ioMap ≤ γ := by
  refine isBoundedCausal_of_truncL2Norm_le (diagLTI d α β).isCausal_ioMap hγ fun N v ↦ ?_
  rw [truncL2Norm_def, truncL2Norm_def, ← Real.sqrt_sq hγ, ← Real.sqrt_mul (sq_nonneg γ)]
  apply Real.sqrt_le_sqrt
  have hns : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  calc
    ∑ k ∈ Finset.range N, ‖(diagLTI d α β).ioMap v k‖ ^ 2
      = ∑ i : Fin d, ∑ k ∈ Finset.range N, ((diagLTI d α β).ioMap v k i) ^ 2 := by
        simp_rw [hns]; exact Finset.sum_comm
    _ ≤ ∑ i : Fin d, γ ^ 2 * ∑ j ∈ Finset.range N, (v j i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simp_rw [ioMap_diagLTI_coord]
        exact (scalar_conv_l2_bound (hα i) (hβ i) N (fun j ↦ v j i)).trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg (hβ i) (sub_pos.mpr (hα i)).le) (hbound i) 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = γ ^ 2 * ∑ j ∈ Finset.range N, ‖v j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hns]

private lemma le_operatorGain_ioMap_diagLTI_coord {d : ℕ} {α β : Fin d → ℝ}
    (hBC : IsBoundedCausal (diagLTI d α β).ioMap) (i₀ : Fin d)
    (hα : |α i₀| < 1) (hβ : 0 ≤ β i₀) :
    β i₀ / (1 - |α i₀|) ≤ operatorGain (diagLTI d α β).ioMap := by
  set a := α i₀; set b := β i₀; set G := operatorGain (diagLTI d α β).ioMap
  have h1a : 0 < 1 - |a| := sub_pos.mpr hα
  by_cases hb0 : b = 0
  · simpa [hb0] using operatorGain_nonneg (diagLTI d α β).ioMap
  have hb_pos : 0 < b := lt_of_le_of_ne hβ (Ne.symm hb0)
  set s : ℝ := if 0 ≤ a then 1 else -1
  have hs_sq : s ^ 2 = 1 := by by_cases ha0 : 0 ≤ a <;> simp [s, ha0]
  have hsa : s * a = |a| := by
    by_cases ha0 : 0 ≤ a
    · simp [s, ha0, abs_of_nonneg ha0]
    · push Not at ha0; simp [s, not_le_of_gt ha0, abs_of_neg ha0]
  have hsplit : ∀ K : ℕ, (∑ t ∈ Finset.range K, (1 - 2 * |a| ^ (t + 1))) =
      (K : ℝ) - 2 * (|a| * ∑ t ∈ Finset.range K, |a| ^ t) := fun K ↦ by
    induction K with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ihn, pow_succ']; push_cast; ring
  have hM_bound : ∀ M : ℕ, 0 < M →
      (b / (1 - |a|)) ^ 2 * ((M : ℝ) - 2 * (1 - |a|)⁻¹) ≤ G ^ 2 * (M : ℝ) := fun M _ ↦ by
    let v : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
      if k < M then EuclideanSpace.single i₀ (s ^ k) else 0
    have hv_ge : ∀ k ≥ M, v k = 0 := fun k hk ↦ by simp [v, not_lt_of_ge hk]
    have hv_l2 : IsL2Seq v := isL2Seq_of_forall_ge_eq_zero hv_ge
    have hv_norm_sq : l2Norm v ^ 2 = (M : ℝ) := by
      rw [l2Norm_eq_truncL2Norm_of_forall_ge_eq_zero hv_ge, truncL2Norm_sq]
      have hterm : ∀ k ∈ Finset.range M, ‖v k‖ ^ 2 = (1 : ℝ) := fun k hk ↦ by
        rw [show v k = EuclideanSpace.single i₀ (s ^ k) by simp [v, Finset.mem_range.mp hk],
          PiLp.norm_single, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm, pow_mul, hs_sq, one_pow]
      rw [Finset.sum_congr rfl hterm]; simp
    have hupper : truncL2Norm (M + 1) ((diagLTI d α β).ioMap v) ^ 2 ≤ G ^ 2 * (M : ℝ) := by
      have hle := (truncL2Norm_le_l2Norm (hBC.2.1 v hv_l2) (M + 1)).trans
        (l2Norm_apply_le_operatorGain hBC hv_l2)
      have hsq := pow_le_pow_left₀ (truncL2Norm_nonneg _ _) hle 2
      rwa [mul_pow, hv_norm_sq] at hsq
    have hval : ∀ t ∈ Finset.range M,
        ((diagLTI d α β).ioMap v (t + 1) i₀) ^ 2 =
          (b / (1 - |a|)) ^ 2 * (1 - |a| ^ (t + 1)) ^ 2 := fun t ht ↦ by
      have htM : t < M := Finset.mem_range.mp ht
      rw [ioMap_diagLTI_coord]
      have hsum : (∑ j ∈ Finset.range (t + 1), a ^ (t + 1 - 1 - j) * b * v j i₀) =
          s ^ t * b * ∑ l ∈ Finset.range (t + 1), |a| ^ l := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun l ↦ s ^ t * b * |a| ^ l) (t + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j < t + 1 := Finset.mem_range.mp hj
        have hvj : v j i₀ = s ^ j := by simp [v, show j < M by omega]
        have hpow : a ^ (t - j) * s ^ j = s ^ t * |a| ^ (t - j) := by
          rw [← hsa, mul_pow, ← mul_assoc,
            show s ^ t * s ^ (t - j) = s ^ (j + 2 * (t - j)) by rw [← pow_add]; congr 1; omega,
            pow_add, pow_mul, hs_sq, one_pow, mul_one, mul_comm]
        rw [hvj, show t + 1 - 1 - j = t - j by omega]
        calc
          a ^ (t - j) * b * s ^ j = b * (a ^ (t - j) * s ^ j) := by ring
          _ = s ^ t * b * |a| ^ (t - j) := by rw [hpow]; ring
      rw [hsum, geom_sum_eq hα.ne, ← neg_sub 1 (|a| ^ (t + 1)), ← neg_sub 1 |a|, neg_div_neg_eq]
      have hst_sq : (s ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hs_sq, one_pow]
      calc
        (s ^ t * b * ((1 - |a| ^ (t + 1)) / (1 - |a|))) ^ 2
          = (s ^ t) ^ 2 * ((b / (1 - |a|)) ^ 2 * (1 - |a| ^ (t + 1)) ^ 2) := by ring
        _ = (b / (1 - |a|)) ^ 2 * (1 - |a| ^ (t + 1)) ^ 2 := by rw [hst_sq, one_mul]
    have hcoord_le : ∀ k : ℕ, ((diagLTI d α β).ioMap v k i₀) ^ 2 ≤
        ‖(diagLTI d α β).ioMap v k‖ ^ 2 := fun k ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact (Finset.single_le_sum (f := fun i ↦ ‖(diagLTI d α β).ioMap v k i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans_eq' (by simp)
    have h1 : ∑ t ∈ Finset.range M, (b / (1 - |a|)) ^ 2 * (1 - 2 * |a| ^ (t + 1)) ≤
        ∑ t ∈ Finset.range M, ‖(diagLTI d α β).ioMap v (t + 1)‖ ^ 2 :=
      Finset.sum_le_sum fun t ht ↦ (mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg (|a| ^ (t + 1))]) (sq_nonneg _)).trans
        ((hval t ht).symm.le.trans (hcoord_le (t + 1)))
    have ha_le : |a| * ∑ t ∈ Finset.range M, |a| ^ t ≤ (1 - |a|)⁻¹ :=
      (mul_le_mul hα.le (sum_geom_lt_one (abs_nonneg a) hα M)
        (Finset.sum_nonneg fun t _ ↦ pow_nonneg (abs_nonneg a) t) zero_le_one).trans_eq (one_mul _)
    have h2 : (b / (1 - |a|)) ^ 2 * ((M : ℝ) - 2 * (1 - |a|)⁻¹) ≤
        ∑ t ∈ Finset.range M, (b / (1 - |a|)) ^ 2 * (1 - 2 * |a| ^ (t + 1)) := by
      rw [← Finset.mul_sum, hsplit M]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    rw [truncL2Norm_sq, Finset.sum_range_succ'] at hupper
    linarith [sq_nonneg ‖(diagLTI d α β).ioMap v 0‖]
  by_contra hlt; push Not at hlt
  set target := b / (1 - |a|)
  have hdiff_pos : 0 < target ^ 2 - G ^ 2 := by
    nlinarith [div_pos hb_pos h1a, operatorGain_nonneg (diagLTI d α β).ioMap]
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((target ^ 2 * (2 * (1 - |a|)⁻¹)) / (target ^ 2 - G ^ 2))
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
    subst hM0
    have hnn : 0 ≤ (target ^ 2 * (2 * (1 - |a|)⁻¹)) / (target ^ 2 - G ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr h1a.le)))
        hdiff_pos.le
    linarith [show ((0 : ℕ) : ℝ) = 0 by simp]
  linarith [(div_lt_iff₀ hdiff_pos).mp hM_gt, hM_bound M hM_pos]

private lemma transferMatrix_diagLTI_unitCircle {d : ℕ} {α β : Fin d → ℝ} (hα : ∀ i, |α i| < 1)
    (ω : ℝ) :
    (diagLTI d α β).transferMatrix (Complex.exp (Complex.I * ω)) =
      Matrix.diagonal fun i ↦ (β i : ℂ) * (Complex.exp (Complex.I * ω) - (α i : ℂ))⁻¹ := by
  have hz_norm : ‖Complex.exp (Complex.I * ω)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ω
  have hne : ∀ i : Fin d, Complex.exp (Complex.I * ω) - (α i : ℂ) ≠ 0 := fun i h0 ↦ by
    have hn : ‖Complex.exp (Complex.I * ω)‖ = |α i| := by
      rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_eq_abs]
    linarith [hα i]
  have hdiag_sub : Complex.exp (Complex.I * ω) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (Matrix.diagonal α).map Complex.ofReal =
      Matrix.diagonal fun i ↦ Complex.exp (Complex.I * ω) - (α i : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  have hinv : (Matrix.diagonal fun i ↦ Complex.exp (Complex.I * ω) - (α i : ℂ))⁻¹ =
      Matrix.diagonal fun i ↦ (Complex.exp (Complex.I * ω) - (α i : ℂ))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, mul_inv_cancel₀ (hne i)]
    · simp [hij, Matrix.diagonal]
  have hdiagB : (Matrix.diagonal β).map Complex.ofReal = Matrix.diagonal fun i ↦ (β i : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  change (0 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal +
    (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal *
      (Complex.exp (Complex.I * ω) • 1 - (Matrix.diagonal α).map Complex.ofReal)⁻¹ *
      (Matrix.diagonal β).map Complex.ofReal = _
  rw [Matrix.map_zero _ Complex.ofReal_zero, zero_add,
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mul, hdiag_sub, hinv,
    hdiagB, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal, mul_comm]

private lemma opNorm_diagonal_le {d : ℕ} (μ : Fin d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ i, ‖μ i‖ ≤ M) :
    ‖(Matrix.toEuclideanLin (Matrix.diagonal μ)).toContinuousLinearMap‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hM (norm_nonneg v)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hc : ((Matrix.toEuclideanLin (Matrix.diagonal μ)).toContinuousLinearMap v) i =
      μ i * v i := by simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  rw [hc, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hμ i) 2) (sq_nonneg _)

private lemma le_opNorm_diagonal_coord {d : ℕ} (μ : Fin d → ℂ) (i₀ : Fin d) :
    ‖μ i₀‖ ≤ ‖(Matrix.toEuclideanLin (Matrix.diagonal μ)).toContinuousLinearMap‖ := by
  set T := (Matrix.toEuclideanLin (Matrix.diagonal μ)).toContinuousLinearMap
  let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i₀ 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hTe : T e = EuclideanSpace.single i₀ (μ i₀) := by
    ext j; by_cases hj : j = i₀ <;> simp [T, e, hj, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hle := T.le_opNorm e
  rwa [he_norm, mul_one, hTe, PiLp.norm_single] at hle

private lemma norm_transferCLM_diagLTI_le {d : ℕ} {α β : Fin d → ℝ} {γ : ℝ}
    (hα : ∀ i, |α i| < 1) (hβ : ∀ i, 0 ≤ β i) (hγ : 0 ≤ γ)
    (hbound : ∀ i, β i / (1 - |α i|) ≤ γ) (ω : ℝ) :
    ‖(diagLTI d α β).transferCLM (Complex.exp (Complex.I * ω))‖ ≤ γ := by
  change ‖(Matrix.toEuclideanLin
    ((diagLTI d α β).transferMatrix (Complex.exp (Complex.I * ω)))).toContinuousLinearMap‖ ≤ γ
  rw [transferMatrix_diagLTI_unitCircle hα ω]
  refine opNorm_diagonal_le _ hγ fun i ↦ ?_
  have hz : ‖Complex.exp (Complex.I * ω)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ω
  have htri : 1 - |α i| ≤ ‖Complex.exp (Complex.I * ω) - (α i : ℂ)‖ := by
    have h := norm_sub_norm_le (Complex.exp (Complex.I * ω)) (α i : ℂ)
    rwa [hz, Complex.norm_real, Real.norm_eq_abs] at h
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ i),
    ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (hβ i) (sub_pos.mpr (hα i)) htri).trans (hbound i)

private lemma hInftyNorm_diagLTI_le {d : ℕ} {α β : Fin d → ℝ} {γ : ℝ}
    (hα : ∀ i, |α i| < 1) (hβ : ∀ i, 0 ≤ β i) (hγ : 0 ≤ γ)
    (hbound : ∀ i, β i / (1 - |α i|) ≤ γ) : (diagLTI d α β).hInftyNorm ≤ γ := by
  refine Real.sSup_le ?_ hγ; rintro _ ⟨ω, _, rfl⟩
  exact norm_transferCLM_diagLTI_le hα hβ hγ hbound ω

private lemma le_hInftyNorm_diagLTI_coord {d : ℕ} {α β : Fin d → ℝ}
    (hα_all : ∀ i, |α i| < 1) (hβ_all : ∀ i, 0 ≤ β i) (i₀ : Fin d) :
    β i₀ / (1 - |α i₀|) ≤ (diagLTI d α β).hInftyNorm := by
  let M : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ β i / (1 - |α i|)
  have hM_ge : ∀ i, β i / (1 - |α i|) ≤ M := fun i ↦
    Finset.le_sup' (fun j ↦ β j / (1 - |α j|)) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := (div_nonneg (hβ_all i₀) (sub_pos.mpr (hα_all i₀)).le).trans (hM_ge i₀)
  have hbdd : BddAbove
      ((fun ω : ℝ ↦ ‖(diagLTI d α β).transferCLM (Complex.exp (Complex.I * ω))‖) ''
        Set.Icc (-Real.pi) Real.pi) := by
    refine ⟨M, ?_⟩; rintro _ ⟨ω, _, rfl⟩
    exact norm_transferCLM_diagLTI_le hα_all hβ_all hM0 hM_ge ω
  let ω₀ : ℝ := if 0 ≤ α i₀ then 0 else Real.pi
  have hω₀_mem : ω₀ ∈ Set.Icc (-Real.pi) Real.pi := by
    by_cases h0 : 0 ≤ α i₀ <;> simp [ω₀, h0, Real.pi_nonneg, neg_le_self Real.pi_nonneg]
  have hval : ‖(β i₀ : ℂ) * (Complex.exp (Complex.I * ω₀) - (α i₀ : ℂ))⁻¹‖ =
      β i₀ / (1 - |α i₀|) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ_all i₀),
      ← div_eq_mul_inv]; congr 1
    by_cases h0 : 0 ≤ α i₀
    · simp only [ω₀, h0, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show (1 : ℂ) - (α i₀ : ℂ) = ((1 - α i₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_pos (by linarith [hα_all i₀, abs_of_nonneg h0])]
    · push Not at h0
      have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      simp only [ω₀, not_le_of_gt h0, ↓reduceIte, hexp]
      have hpos : 0 < 1 + α i₀ := by have := hα_all i₀; rw [abs_of_neg h0] at this; linarith
      rw [show (-1 : ℂ) - (α i₀ : ℂ) = ((-(1 + α i₀) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_neg h0, abs_of_pos hpos]; ring
  have hpt : β i₀ / (1 - |α i₀|) ≤
      ‖(diagLTI d α β).transferCLM (Complex.exp (Complex.I * ω₀))‖ := by
    change _ ≤ ‖(Matrix.toEuclideanLin
      ((diagLTI d α β).transferMatrix (Complex.exp (Complex.I * ω₀)))).toContinuousLinearMap‖
    rw [transferMatrix_diagLTI_unitCircle hα_all ω₀, ← hval]
    exact le_opNorm_diagonal_coord
      (fun i ↦ (β i : ℂ) * (Complex.exp (Complex.I * ω₀) - (α i : ℂ))⁻¹) i₀
  exact hpt.trans (le_csSup hbdd ⟨ω₀, hω₀_mem, rfl⟩)

/-- Scalar-multiple isotropic first-order diagonal LTI system
$A = a I_d$, $B = b I_d$, $C = I_d$, $D = 0$. -/
def oneBlockDiagLTI (d : ℕ) (a b : ℝ) : DiscreteLTI d d d := ⟨a • 1, b • 1, 1, 0⟩

private lemma oneBlockDiagLTI_eq_diagLTI (d : ℕ) (a b : ℝ) :
    oneBlockDiagLTI d a b = diagLTI d (fun _ ↦ a) (fun _ ↦ b) := by
  ext i j <;> by_cases hij : i = j <;> simp [oneBlockDiagLTI, diagLTI, hij, Matrix.diagonal]

/-- Exponential scaling of `oneBlockDiagLTI`. -/
theorem expScale_oneBlockDiagLTI (d : ℕ) (a b ρ : ℝ) :
    (oneBlockDiagLTI d a b).expScale ρ = oneBlockDiagLTI d (ρ⁻¹ * a) (ρ⁻¹ * b) := by
  ext i j <;> simp [oneBlockDiagLTI, DiscreteLTI.expScale, smul_smul]

/-- Minimality of `oneBlockDiagLTI d a b` when $b \neq 0$. -/
theorem isMinimal_oneBlockDiagLTI {d : ℕ} (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (oneBlockDiagLTI d a b).IsMinimal := by
  rw [oneBlockDiagLTI_eq_diagLTI]; exact isMinimal_diagLTI fun _ ↦ hb

/-- Bounded causality of `(oneBlockDiagLTI d a b).ioMap` for $|a| < 1$ and $b \ge 0$. -/
theorem isBoundedCausal_ioMap_oneBlockDiagLTI (d : ℕ) {a b : ℝ} (ha : |a| < 1) (hb : 0 ≤ b) :
    IsBoundedCausal (oneBlockDiagLTI d a b).ioMap := by
  rw [oneBlockDiagLTI_eq_diagLTI]
  exact (isBoundedCausal_ioMap_diagLTI (fun _ ↦ ha) (fun _ ↦ hb)
    (div_nonneg hb (sub_pos.mpr ha).le) fun _ ↦ le_rfl).1

/-- Gain bound `operatorGain (oneBlockDiagLTI d a b).ioMap ≤ b / (1 - |a|)`. -/
theorem operatorGain_ioMap_oneBlockDiagLTI_le (d : ℕ) {a b : ℝ} (ha : |a| < 1) (hb : 0 ≤ b) :
    operatorGain (oneBlockDiagLTI d a b).ioMap ≤ b / (1 - |a|) := by
  rw [oneBlockDiagLTI_eq_diagLTI]
  exact (isBoundedCausal_ioMap_diagLTI (fun _ ↦ ha) (fun _ ↦ hb)
    (div_nonneg hb (sub_pos.mpr ha).le) fun _ ↦ le_rfl).2

/-- Exact operator gain `operatorGain (oneBlockDiagLTI d a b).ioMap = b / (1 - |a|)` for $d > 0$. -/
theorem operatorGain_ioMap_oneBlockDiagLTI (d : ℕ) [NeZero d] {a b : ℝ} (ha : |a| < 1)
    (hb : 0 ≤ b) : operatorGain (oneBlockDiagLTI d a b).ioMap = b / (1 - |a|) := by
  refine le_antisymm (operatorGain_ioMap_oneBlockDiagLTI_le d ha hb) ?_
  have hbc : IsBoundedCausal (diagLTI d (fun _ ↦ a) (fun _ ↦ b)).ioMap := by
    rw [← oneBlockDiagLTI_eq_diagLTI]; exact isBoundedCausal_ioMap_oneBlockDiagLTI d ha hb
  rw [oneBlockDiagLTI_eq_diagLTI]
  exact le_operatorGain_ioMap_diagLTI_coord hbc ⟨0, NeZero.pos d⟩ ha hb

/-- Exact $\mathcal{H}_\infty$ norm `(oneBlockDiagLTI d a b).hInftyNorm = b / (1 - |a|)` for
$d > 0$. -/
theorem hInftyNorm_oneBlockDiagLTI (d : ℕ) [NeZero d] {a b : ℝ} (ha : |a| < 1) (hb : 0 ≤ b) :
    (oneBlockDiagLTI d a b).hInftyNorm = b / (1 - |a|) := by
  rw [oneBlockDiagLTI_eq_diagLTI]
  exact le_antisymm
    (hInftyNorm_diagLTI_le (fun _ ↦ ha) (fun _ ↦ hb) (div_nonneg hb (sub_pos.mpr ha).le)
      fun _ ↦ le_rfl)
    (le_hInftyNorm_diagLTI_coord (fun _ ↦ ha) (fun _ ↦ hb) ⟨0, NeZero.pos d⟩)

/-- Equality `operatorGain = hInftyNorm` for `oneBlockDiagLTI d a b` when $d > 0$. -/
theorem operatorGain_ioMap_eq_hInftyNorm_oneBlockDiagLTI (d : ℕ) [NeZero d] {a b : ℝ}
    (ha : |a| < 1) (hb : 0 ≤ b) :
    operatorGain (oneBlockDiagLTI d a b).ioMap = (oneBlockDiagLTI d a b).hInftyNorm := by
  rw [operatorGain_ioMap_oneBlockDiagLTI d ha hb, hInftyNorm_oneBlockDiagLTI d ha hb]

private lemma expScale_oneBlock_ratio {ρ q r : ℝ} (hρ : 0 < ρ) :
    (ρ⁻¹ * (q * r)) / (1 - |ρ⁻¹ * (1 - q)|) = (q * r) / (ρ - |1 - q|) := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hρ), ← mul_div_mul_left _ _ hρ.ne']
  congr 1
  · rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  · rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]

/-- Exact $\mathcal{H}_\infty$ norm of `(oneBlockDiagLTI d (1 - q) (q * r)).expScale ρ` for
$0 < q \le 1$: `hInftyNorm = r / ((ρ - 1) / q + 1)`. -/
theorem hInftyNorm_expScale_oneBlockDiagLTI_of_le_one (d : ℕ) [NeZero d] {ρ q r : ℝ}
    (hρ : 0 < ρ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hstab : |1 - q| < ρ) :
    ((oneBlockDiagLTI d (1 - q) (q * r)).expScale ρ).hInftyNorm = r / ((ρ - 1) / q + 1) := by
  have ha : |ρ⁻¹ * (1 - q)| < 1 := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hρ), inv_mul_lt_iff₀ hρ, mul_one]
  have hb : 0 ≤ ρ⁻¹ * (q * r) := mul_nonneg (inv_nonneg.mpr hρ.le) (mul_nonneg hq0.le hr)
  rw [expScale_oneBlockDiagLTI, hInftyNorm_oneBlockDiagLTI d ha hb, expScale_oneBlock_ratio hρ,
    abs_of_nonneg (sub_nonneg.mpr hq1),
    show ρ - (1 - q) = q * ((ρ - 1) / q + 1) by have := hq0.ne'; field_simp; ring,
    mul_div_mul_left _ _ hq0.ne']

/-- Exact $\mathcal{H}_\infty$ norm of `(oneBlockDiagLTI d (1 - q) (q * r)).expScale ρ` for
$1 \le q$: `hInftyNorm = r / ((1 + ρ) / q - 1)`. -/
theorem hInftyNorm_expScale_oneBlockDiagLTI_of_one_le (d : ℕ) [NeZero d] {ρ q r : ℝ}
    (hρ : 0 < ρ) (hq1 : 1 ≤ q) (hr : 0 ≤ r) (hstab : |1 - q| < ρ) :
    ((oneBlockDiagLTI d (1 - q) (q * r)).expScale ρ).hInftyNorm = r / ((1 + ρ) / q - 1) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have ha : |ρ⁻¹ * (1 - q)| < 1 := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hρ), inv_mul_lt_iff₀ hρ, mul_one]
  have hb : 0 ≤ ρ⁻¹ * (q * r) := mul_nonneg (inv_nonneg.mpr hρ.le) (mul_nonneg hq0.le hr)
  rw [expScale_oneBlockDiagLTI, hInftyNorm_oneBlockDiagLTI d ha hb, expScale_oneBlock_ratio hρ,
    abs_of_nonpos (sub_nonpos.mpr hq1),
    show ρ - -(1 - q) = q * ((1 + ρ) / q - 1) by have := hq0.ne'; field_simp; ring,
    mul_div_mul_left _ _ hq0.ne']

/-- Two-block diagonal LTI system on $\mathbb{R}^{m + n}$ with transition matrix
$\mathrm{diag}(a_1 I_m, a_2 I_n)$, input matrix $\mathrm{diag}(b_1 I_m, b_2 I_n)$, $C = I_{m+n}$,
and $D = 0$. -/
def twoBlockDiagLTI (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) : DiscreteLTI (m + n) (m + n) (m + n) :=
  ⟨Matrix.diagonal fun i : Fin (m + n) ↦ if (i : ℕ) < m then a₁ else a₂,
   Matrix.diagonal fun i : Fin (m + n) ↦ if (i : ℕ) < m then b₁ else b₂, 1, 0⟩

private lemma twoBlockDiagLTI_eq_diagLTI (m n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    twoBlockDiagLTI m n a₁ a₂ b₁ b₂ =
      diagLTI (m + n) (fun i ↦ if (i : ℕ) < m then a₁ else a₂)
        (fun i ↦ if (i : ℕ) < m then b₁ else b₂) := rfl

/-- Minimality of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` for all $m, n \in \mathbb{N}$ when
$b_1 \neq 0$ and $b_2 \neq 0$. -/
theorem isMinimal_twoBlockDiagLTI (m n : ℕ) (a₁ a₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) : (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).IsMinimal :=
  isMinimal_diagLTI fun i ↦ by by_cases hi : (i : ℕ) < m <;> simp [hi, hb₁, hb₂]

private lemma twoBlockDiagLTI_ioMap_aux (m n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |a₁| < 1) (ha₂ : |a₂| < 1) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    IsBoundedCausal (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap ∧
      operatorGain (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap ≤
        max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|)) :=
  isBoundedCausal_ioMap_diagLTI (d := m + n)
    (α := fun i ↦ if (i : ℕ) < m then a₁ else a₂) (β := fun i ↦ if (i : ℕ) < m then b₁ else b₂)
    (γ := max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|)))
    (fun _ ↦ by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)
    ((div_nonneg hb₁ (sub_pos.mpr ha₁).le).trans (le_max_left _ _))
    (fun _ ↦ by split_ifs; exacts [le_max_left _ _, le_max_right _ _])

/-- Bounded causality of `(twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap` for all $m, n \in \mathbb{N}$. -/
theorem isBoundedCausal_ioMap_twoBlockDiagLTI (m n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |a₁| < 1) (ha₂ : |a₂| < 1) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    IsBoundedCausal (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap :=
  (twoBlockDiagLTI_ioMap_aux m n ha₁ ha₂ hb₁ hb₂).1

/-- Gain bound `operatorGain (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap ≤
max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|))` for all $m, n \in \mathbb{N}$. -/
theorem operatorGain_ioMap_twoBlockDiagLTI_le (m n : ℕ) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |a₁| < 1) (ha₂ : |a₂| < 1) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    operatorGain (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap ≤
      max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|)) :=
  (twoBlockDiagLTI_ioMap_aux m n ha₁ ha₂ hb₁ hb₂).2

/-- Exact operator gain of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` when $m > 0$ and $n > 0$. -/
theorem operatorGain_ioMap_twoBlockDiagLTI {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |a₁| < 1) (ha₂ : |a₂| < 1) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    operatorGain (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap =
      max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|)) := by
  refine le_antisymm (operatorGain_ioMap_twoBlockDiagLTI_le m n ha₁ ha₂ hb₁ hb₂) (max_le ?_ ?_)
  · have h := le_operatorGain_ioMap_diagLTI_coord
      (isBoundedCausal_ioMap_twoBlockDiagLTI m n ha₁ ha₂ hb₁ hb₂) ⟨0, Nat.lt_add_right n hm⟩
      (by simp [hm, ha₁]) (by simp [hm, hb₁])
    rw [← twoBlockDiagLTI_eq_diagLTI] at h
    exact (show b₁ / (1 - |a₁|) = _ by simp [hm]).trans_le h
  · have h := le_operatorGain_ioMap_diagLTI_coord
      (isBoundedCausal_ioMap_twoBlockDiagLTI m n ha₁ ha₂ hb₁ hb₂) ⟨m, Nat.lt_add_of_pos_right hn⟩
      (by simp [ha₂]) (by simp [hb₂])
    rw [← twoBlockDiagLTI_eq_diagLTI] at h
    exact (show b₂ / (1 - |a₂|) = _ by simp).trans_le h

/-- Exact $\mathcal{H}_\infty$ norm of `twoBlockDiagLTI m n a₁ a₂ b₁ b₂` when $m > 0$ and
$n > 0$. -/
theorem hInftyNorm_twoBlockDiagLTI {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |a₁| < 1) (ha₂ : |a₂| < 1) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).hInftyNorm =
      max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|)) := by
  refine le_antisymm
    (hInftyNorm_diagLTI_le (d := m + n)
      (α := fun i ↦ if (i : ℕ) < m then a₁ else a₂) (β := fun i ↦ if (i : ℕ) < m then b₁ else b₂)
      (γ := max (b₁ / (1 - |a₁|)) (b₂ / (1 - |a₂|)))
      (fun _ ↦ by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)
      ((div_nonneg hb₁ (sub_pos.mpr ha₁).le).trans (le_max_left _ _))
      (fun _ ↦ by split_ifs; exacts [le_max_left _ _, le_max_right _ _])) (max_le ?_ ?_)
  · have h := le_hInftyNorm_diagLTI_coord (d := m + n)
      (α := fun i ↦ if (i : ℕ) < m then a₁ else a₂) (β := fun i ↦ if (i : ℕ) < m then b₁ else b₂)
      (fun _ ↦ by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)
      ⟨0, Nat.lt_add_right n hm⟩
    rw [← twoBlockDiagLTI_eq_diagLTI] at h
    exact (show b₁ / (1 - |a₁|) = _ by simp [hm]).trans_le h
  · have h := le_hInftyNorm_diagLTI_coord (d := m + n)
      (α := fun i ↦ if (i : ℕ) < m then a₁ else a₂) (β := fun i ↦ if (i : ℕ) < m then b₁ else b₂)
      (fun _ ↦ by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)
      ⟨m, Nat.lt_add_of_pos_right hn⟩
    rw [← twoBlockDiagLTI_eq_diagLTI] at h
    exact (show b₂ / (1 - |a₂|) = _ by simp).trans_le h

/-- Equality `operatorGain = hInftyNorm` for `twoBlockDiagLTI` when $m > 0$ and $n > 0$. -/
theorem operatorGain_ioMap_eq_hInftyNorm_twoBlockDiagLTI {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : |a₁| < 1) (ha₂ : |a₂| < 1) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    operatorGain (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).ioMap =
      (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).hInftyNorm := by
  rw [operatorGain_ioMap_twoBlockDiagLTI hm hn ha₁ ha₂ hb₁ hb₂,
    hInftyNorm_twoBlockDiagLTI hm hn ha₁ ha₂ hb₁ hb₂]

end DiagonalLTI

end Papers.arxiv_2412_00659
