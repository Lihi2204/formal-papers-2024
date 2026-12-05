module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Underapproximating
   Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of
   Backward Reachable Sets", arXiv:2409.10657, https://arxiv.org/abs/2409.10657. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Safe Domains of Attraction, Backward Reachable Sets, and Implicit Representations

This module formalizes the foundational definitions, set-theoretic characterizations, iterative
safe backward reachable set constructions, and implicit sublevel-set representations from
Mohamed Serry and Jun Liu, *"Underapproximating Safe Domains of Attraction for Discrete-Time
Systems Using Implicit Representations of Backward Reachable Sets"* (`arXiv:2409.10657`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_10657.vecLe`, `Papers.arxiv_2409_10657.vecLt`,
  `Papers.arxiv_2409_10657.hyperRect`, `Papers.arxiv_2409_10657.linftyVecNorm`:
  componentwise vector orders, closed hyper-rectangles, and the $\ell_\infty$ vector norm on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2409_10657.sublevelSet`,
  `Papers.arxiv_2409_10657.preimage_sublevelSet_inter`: $c$-sublevel sets $\Psi(g, c)$ and the
  pointwise-maximum representation of $f^{-1}(\Psi(g, c)) \cap \Psi(h, c)$.
* `Papers.arxiv_2409_10657.trajectory`, `Papers.arxiv_2409_10657.safeDOA`,
  `Papers.arxiv_2409_10657.IsSafeROA`: discrete-time trajectories $\varphi_x$, the safe domain
  of attraction $\mathcal{D}_0^{\mathcal{X}}$, and safe regions of attraction within $\mathcal{X}$.
* `Papers.arxiv_2409_10657.safeBRS`, `Papers.arxiv_2409_10657.iterBRS`,
  `Papers.arxiv_2409_10657.safeBRS_eq_iUnion`: safe any-time backward reachable sets
  $\mathcal{R}_-^{\mathcal{Z}}(\mathcal{Y})$ and their iterative preimage union characterization.
* `Papers.arxiv_2409_10657.subset_and_isSafeROA_preimage_inter`,
  `Papers.arxiv_2409_10657.safeBRS_eq_safeDOA`,
  `Papers.arxiv_2409_10657.iterativeSafeROA`, `Papers.arxiv_2409_10657.iterativeSafeROA_spec`:
  preservation of safe regions of attraction under constrained preimages, equality
  $\mathcal{R}_-^{\mathcal{X}}(\mathcal{S}) = \mathcal{D}_0^{\mathcal{X}}$, and monotonic safe
  region-of-attraction exhaustion of $\mathcal{D}_0^{\mathcal{X}}$.
* `Papers.arxiv_2409_10657.implicitLevel`,
  `Papers.arxiv_2409_10657.iterativeSafeROA_eq_sublevelSet`,
  `Papers.arxiv_2409_10657.implicitLevel_succ_eq_max_sup`: recursive and closed-form level
  functions $v_k$ representing $\mathcal{V}_k = \{x \mid v_k(x) \le 1\}$.
* `Papers.arxiv_2409_10657.algoLoop`, `Papers.arxiv_2409_10657.algoBuffer`,
  `Papers.arxiv_2409_10657.evalVkAlgo`,
  `Papers.arxiv_2409_10657.evalVkAlgo_eq_implicitLevel`: forward rollout algorithm for
  evaluating $v_k(x)$ and proof of exact agreement with `implicitLevel`.
* `Papers.arxiv_2409_10657.sublevelSet_subset_iterativeSafeROA_of_le`,
  `Papers.arxiv_2409_10657.implicitLevel_le_iff`,
  `Papers.arxiv_2409_10657.tendsto_zero_of_tendsto_level_zero`: bounding-function sublevel
  underapproximations and compact safe-set convergence via level decay.

## Source correspondence

* Section II, Lemma 1:
  `vecLe`, `vecLt`, `hyperRect`, `linftyVecNorm`, `mem_interior_iff_exists_closedBall`,
  `sublevelSet`, `preimage_sublevelSet_inter`.
* Section III (`\label{eq:System}`, Assumptions 1–3, Definition 1, Problem 1):
  `trajectory`, `safeDOA`, `IsSafeROA`.
* Section IV (`\label{sec:BRS}`, Definition 2, Theorems 2–5, Remark 1):
  `safeBRS`, `iterBRS`, `safeBRS_eq_iUnion`, `subset_and_isSafeROA_preimage_inter`,
  `safeBRS_eq_safeDOA`, `iterativeSafeROA`, `iterativeSafeROA_spec`,
  `subset_safeDOA_of_subset_safeROA`.
* Section V (`\label{sec:ImplicitBRS}`, Theorem 6, Algorithm 1, Remark 2) and Section VII
  Footnote 4: `implicitLevel`, `iterativeSafeROA_eq_sublevelSet`, `implicitLevel_succ_eq_max_sup`,
  `algoLoop`, `algoBuffer`, `evalVkAlgo`, `evalVkAlgo_eq_implicitLevel`,
  `sublevelSet_subset_iterativeSafeROA_of_le`, `implicitLevel_le_iff`,
  `tendsto_zero_of_tendsto_level_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10657

/-! ### Preliminaries: Vector Orders, Hyper-Rectangles, Norms, Interior, and Sublevel Sets -/

/-- Componentwise non-strict inequality $a \le b$ on $\mathbb{R}^n$, defined by $a_i \le b_i$ for
all coordinates $i$. -/
def vecLe {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : Prop := ∀ i, a.ofLp i ≤ b.ofLp i

/-- Definitional expansion of `vecLe`. -/
theorem vecLe_def {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    vecLe a b = ∀ i, a.ofLp i ≤ b.ofLp i := by rfl

/-- Coordinatewise characterization of `vecLe`. -/
@[simp, grind =]
theorem vecLe_iff {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} :
    vecLe a b ↔ ∀ i, a.ofLp i ≤ b.ofLp i := Iff.rfl

/-- Reflexivity of componentwise non-strict inequality `vecLe`. -/
theorem vecLe_refl {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) : vecLe a a := fun _ ↦ le_rfl

/-- Transitivity of componentwise non-strict inequality `vecLe`. -/
theorem vecLe_trans {n : ℕ} {a b c : EuclideanSpace ℝ (Fin n)}
    (hab : vecLe a b) (hbc : vecLe b c) : vecLe a c := fun i ↦ (hab i).trans (hbc i)

/-- Dot-notation transitivity for `vecLe`. -/
theorem vecLe.trans {n : ℕ} {a b c : EuclideanSpace ℝ (Fin n)}
    (hab : vecLe a b) (hbc : vecLe b c) : vecLe a c := vecLe_trans hab hbc

/-- Antisymmetry of componentwise non-strict inequality `vecLe`. -/
theorem vecLe_antisymm {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (hab : vecLe a b) (hba : vecLe b a) : a = b := by
  ext i; exact le_antisymm (hab i) (hba i)

/-- Componentwise strict inequality $a < b$ on $\mathbb{R}^n$, defined by $a_i < b_i$ for all
coordinates $i$. -/
def vecLt {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : Prop := ∀ i, a.ofLp i < b.ofLp i

/-- Definitional expansion of `vecLt`. -/
theorem vecLt_def {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    vecLt a b = ∀ i, a.ofLp i < b.ofLp i := by rfl

/-- Coordinatewise characterization of `vecLt`. -/
@[simp, grind =]
theorem vecLt_iff {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} :
    vecLt a b ↔ ∀ i, a.ofLp i < b.ofLp i := Iff.rfl

/-- Componentwise strict inequality implies componentwise non-strict inequality. -/
theorem vecLt.vecLe {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} (h : vecLt a b) : vecLe a b :=
  fun i ↦ (h i).le

/-- Transitivity of componentwise strict inequality `vecLt`. -/
theorem vecLt_trans {n : ℕ} {a b c : EuclideanSpace ℝ (Fin n)}
    (hab : vecLt a b) (hbc : vecLt b c) : vecLt a c := fun i ↦ (hab i).trans (hbc i)

/-- The closed hyper-rectangle $[a, b] = \{x \in \mathbb{R}^n \mid a \le x \le b\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
def hyperRect {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | vecLe a x ∧ vecLe x b}

/-- Definitional expansion of `hyperRect`. -/
theorem hyperRect_def {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    hyperRect a b = {x | vecLe a x ∧ vecLe x b} := by rfl

/-- Membership characterization for the closed hyper-rectangle `hyperRect a b`. -/
@[simp, grind =]
theorem mem_hyperRect_iff {n : ℕ} {a b x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hyperRect a b ↔ vecLe a x ∧ vecLe x b := Iff.rfl

private theorem hyperRect_eq_preimage_Icc {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    hyperRect a b =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) ⁻¹' Set.Icc a.ofLp b.ofLp := by
  ext x; simp [Set.mem_Icc, Pi.le_def]

/-- Every closed hyper-rectangle in `EuclideanSpace ℝ (Fin n)` is closed. -/
theorem isClosed_hyperRect {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsClosed (hyperRect a b) := by
  rw [hyperRect_eq_preimage_Icc]
  exact isClosed_Icc.preimage (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous

/-- Every closed hyper-rectangle in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem isCompact_hyperRect {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsCompact (hyperRect a b) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  have hPre : hyperRect a b = e ⁻¹' Set.Icc a.ofLp b.ofLp := hyperRect_eq_preimage_Icc a b
  have hIcc : Set.Icc a.ofLp b.ofLp = Set.pi Set.univ (fun i ↦ Set.Icc (a.ofLp i) (b.ofLp i)) := by
    ext y; simp [Set.mem_Icc, Pi.le_def]
  rw [hPre, e.isCompact_preimage, hIcc]
  exact isCompact_univ_pi (fun _ ↦ isCompact_Icc)

/-- A symmetric closed hyper-rectangle $[-r, r]$ with strictly positive coordinate bounds $r_i > 0$
contains the origin in its topological interior. -/
theorem zero_mem_interior_hyperRect_symm {n : ℕ} {r : EuclideanSpace ℝ (Fin n)}
    (hr : ∀ i, 0 < r.ofLp i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (hyperRect (-r) r) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ i : Fin n, {x | -r.ofLp i < x.ofLp i ∧ x.ofLp i < r.ofLp i}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite (fun i ↦ ?_)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
      PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hU_sub : U ⊆ hyperRect (-r) r := by
    intro x hx
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hx
    exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2.le⟩
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, PiLp.zero_apply]
    exact fun i ↦ ⟨neg_lt_zero.mpr (hr i), hr i⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0U⟩

/-- The maximal ($\ell_\infty$) norm $\|x\|_\infty = \max_i |x_i|$ of a vector $x \in \mathbb{R}^n$
represented in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linftyVecNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x.ofLp‖

/-- Definitional expansion of `linftyVecNorm`. -/
theorem linftyVecNorm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linftyVecNorm x = ‖x.ofLp‖ := by rfl

/-- The $\ell_\infty$ norm of any vector in `EuclideanSpace ℝ (Fin n)` is non-negative. -/
theorem linftyVecNorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linftyVecNorm x :=
  norm_nonneg x.ofLp

/-- Every coordinate magnitude $|x_i|$ is bounded above by `linftyVecNorm x`. -/
theorem abs_coord_le_linftyVecNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ linftyVecNorm x := by
  simpa [linftyVecNorm, Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i

/-- For $c \ge 0$, `linftyVecNorm x ≤ c` holds if and only if $|x_i| \le c$ for every coordinate
$i$. -/
theorem linftyVecNorm_le_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c) :
    linftyVecNorm x ≤ c ↔ ∀ i, |x.ofLp i| ≤ c := by
  simpa [linftyVecNorm, Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hc (x := x.ofLp))

/-- The $\ell_\infty$ norm of the zero vector vanishes. -/
@[simp, grind =]
theorem linftyVecNorm_zero {n : ℕ} : linftyVecNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [linftyVecNorm]

/-- The $\ell_\infty$ norm vanishes if and only if the vector is zero. -/
@[simp, grind =]
theorem linftyVecNorm_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    linftyVecNorm x = 0 ↔ x = 0 := by
  rw [linftyVecNorm, norm_eq_zero]
  exact WithLp.ofLp_eq_zero 2

/-- A point $x \in \mathbb{R}^n$ belongs to the topological interior of $X$ if and only if $X$
contains a Euclidean closed ball $x + r \mathbb{B}_n$ of strictly positive radius $r > 0$. -/
theorem mem_interior_iff_exists_closedBall {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior X ↔ ∃ r > 0, Metric.closedBall x r ⊆ X := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  · rintro ⟨r, hr, hcball⟩
    exact ⟨r, hr, Metric.ball_subset_closedBall.trans hcball⟩

/-- The $c$-sublevel set $\Psi(g, c) = \{x \in \mathbb{R}^n \mid g(x) \le c\}$ of a real-valued
function $g$ on `EuclideanSpace ℝ (Fin n)`. -/
def sublevelSet {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | g x ≤ c}

/-- Definitional expansion of `sublevelSet`. -/
theorem sublevelSet_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    sublevelSet g c = {x | g x ≤ c} := by rfl

/-- Membership characterization for the $c$-sublevel set `sublevelSet g c`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ sublevelSet g c ↔ g x ≤ c := Iff.rfl

/-- Sublevel sets are monotone with respect to the threshold level $c$. -/
theorem sublevelSet_mono_level {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) : sublevelSet g c₁ ⊆ sublevelSet g c₂ := fun _ hx ↦ le_trans hx hc

/-- Monotonicity of `sublevelSet g` in the level parameter. -/
theorem monotone_sublevelSet {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Monotone (sublevelSet g) := fun _ _ hc ↦ sublevelSet_mono_level g hc

/-- Sublevel sets are antitone with respect to pointwise dominance of the defining function:
if $g_1(x) \le g_2(x)$ for all $x$, then $\Psi(g_2, c) \subseteq \Psi(g_1, c)$. -/
theorem sublevelSet_anti_fun {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    (hg : ∀ x, g₁ x ≤ g₂ x) : sublevelSet g₂ c ⊆ sublevelSet g₁ c := fun x hx ↦ le_trans (hg x) hx

/-- Antitonicity of `fun g ↦ sublevelSet g c` with respect to the pointwise order on functions. -/
theorem antitone_sublevelSet {n : ℕ} (c : ℝ) :
    Antitone (fun g : EuclideanSpace ℝ (Fin n) → ℝ ↦ sublevelSet g c) :=
  fun _ _ hg ↦ sublevelSet_anti_fun c hg

/-- Every sublevel set of a continuous real-valued function on `EuclideanSpace ℝ (Fin n)` is
closed. -/
theorem isClosed_sublevelSet {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (c : ℝ) : IsClosed (sublevelSet g c) :=
  isClosed_le hg continuous_const

/-- The intersection of the preimage $f^{-1}(\Psi(g, c))$ and the sublevel set $\Psi(h, c)$ equals
the $c$-sublevel set of $x \mapsto \max(h(x), g(f(x)))$. -/
theorem preimage_sublevelSet_inter {n : ℕ} (g h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    f ⁻¹' sublevelSet g c ∩ sublevelSet h c = sublevelSet (fun x ↦ max (h x) (g (f x))) c := by
  ext x; simp [and_comm]

/-! ### Discrete-Time Trajectories, Safe Domains of Attraction, and Safe Regions of Attraction -/

/-- The forward state trajectory $\varphi_x \colon \mathbb{N} \to \mathbb{R}^n$ of the autonomous
discrete-time system $x_{k+1} = f(x_k)$ starting from initial state $x_0 = x$. -/
def trajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x
  | k + 1 => f (trajectory f x k)

/-- Definitional recursion formula for `trajectory`. -/
theorem trajectory_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    trajectory f x k = match k with | 0 => x | k + 1 => f (trajectory f x k) := by
  cases k <;> rfl

/-- Initial condition $\varphi_x(0) = x$ of a discrete-time trajectory. -/
@[simp, grind =]
theorem trajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : trajectory f x 0 = x := by rfl

/-- One-step recursion $\varphi_x(k + 1) = f(\varphi_x(k))$ of a discrete-time trajectory. -/
@[simp, grind =]
theorem trajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    trajectory f x (k + 1) = f (trajectory f x k) := by rfl

/-- Agreement between `trajectory f x k` and the $k$-fold function iterate `f^[k] x`. -/
theorem trajectory_eq_iterate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : trajectory f x k = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trajectory_succ, ih, Function.iterate_succ_apply']

/-- Time-shift identity $\varphi_x(k + 1) = \varphi_{f(x)}(k)$ relating the shifted trajectory from
$x$ to the trajectory starting at $f(x)$. -/
theorem trajectory_succ_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : trajectory f x (k + 1) = trajectory f (f x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trajectory_succ, ih, trajectory_succ]

/-- Semigroup property $\varphi_x(k + m) = \varphi_{\varphi_x(k)}(m)$ of discrete-time
trajectories. -/
theorem trajectory_add {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k m : ℕ) :
    trajectory f x (k + m) = trajectory f (trajectory f x k) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, trajectory_succ, trajectory_succ, ih]

/-- If the origin is an equilibrium point ($f(0) = 0$), the trajectory starting at $0$ remains at
$0$ for all discrete times $k$. -/
theorem trajectory_of_fixed {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f 0 = 0) (k : ℕ) : trajectory f 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, hf0]

/-- The safe domain of attraction $\mathcal{D}_0^{\mathcal{X}}$ within a safe constraint set $X$:
the set of initial states whose trajectories remain in $X$ for all $k \in \mathbb{N}$ and converge
to the origin as $k \to \infty$. -/
def safeDOA {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ k, trajectory f x k ∈ X) ∧ Filter.Tendsto (trajectory f x) Filter.atTop (nhds 0)}

/-- Definitional expansion of `safeDOA`. -/
theorem safeDOA_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    safeDOA f X = {x | (∀ k, trajectory f x k ∈ X) ∧
      Filter.Tendsto (trajectory f x) Filter.atTop (nhds 0)} := by
  rfl

/-- Membership characterization for the safe domain of attraction `safeDOA f X`. -/
@[simp, grind =]
theorem mem_safeDOA_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ safeDOA f X ↔
      (∀ k, trajectory f x k ∈ X) ∧ Filter.Tendsto (trajectory f x) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Every state in the safe domain of attraction `safeDOA f X` lies in the safe set $X$. -/
theorem safeDOA_subset {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) : safeDOA f X ⊆ X := fun _ hx ↦ hx.1 0

/-- If $f(0) = 0$ and $0 \in X$, then the origin belongs to `safeDOA f X`. -/
theorem zero_mem_safeDOA {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hf0 : f 0 = 0)
    (hX : (0 : EuclideanSpace ℝ (Fin n)) ∈ X) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ safeDOA f X := by
  have htraj : trajectory f 0 = fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)) :=
    funext (trajectory_of_fixed hf0)
  rw [mem_safeDOA_iff, htraj]
  exact ⟨fun _ ↦ hX, tendsto_const_nhds⟩

/-- The safe domain of attraction `safeDOA f X` is positively invariant under $f$. -/
theorem mapsTo_safeDOA {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) : Set.MapsTo f (safeDOA f X) (safeDOA f X) := by
  intro x hx
  have hshift : trajectory f (f x) = fun k ↦ trajectory f x (k + 1) :=
    funext fun k ↦ (trajectory_succ_apply f x k).symm
  rw [mem_safeDOA_iff, hshift]
  exact ⟨fun k ↦ hx.1 (k + 1), (Filter.tendsto_add_atTop_iff_nat 1).mpr hx.2⟩

/-- A subset $S \subseteq \mathbb{R}^n$ is a safe region of attraction within $X$ for the system
$x_{k+1} = f(x_k)$ if $S \subseteq \mathcal{D}_0^{\mathcal{X}}$, the origin lies in the interior
of $S$, and $S$ is positively invariant under $f$ ($f(S) \subseteq S$). -/
def IsSafeROA {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  S ⊆ safeDOA f X ∧ 0 ∈ interior S ∧ f '' S ⊆ S

/-- Definitional expansion of `IsSafeROA`. -/
theorem isSafeROA_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X S : Set (EuclideanSpace ℝ (Fin n))) :
    IsSafeROA f X S = (S ⊆ safeDOA f X ∧ 0 ∈ interior S ∧ f '' S ⊆ S) := by rfl

/-- Logical characterization of `IsSafeROA`. -/
@[simp, grind =]
theorem isSafeROA_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} :
    IsSafeROA f X S ↔ S ⊆ safeDOA f X ∧ 0 ∈ interior S ∧ f '' S ⊆ S := Iff.rfl

/-- A safe region of attraction $S$ within $X$ is contained in `safeDOA f X`. -/
theorem IsSafeROA.subset_safeDOA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) : S ⊆ safeDOA f X := hS.1

/-- A safe region of attraction $S$ within $X$ is contained in the safe set $X$. -/
theorem IsSafeROA.subset_safe {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) : S ⊆ X :=
  hS.subset_safeDOA.trans (safeDOA_subset f X)

/-- A safe region of attraction $S$ contains the origin in its interior. -/
theorem IsSafeROA.zero_mem_interior {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior S := hS.2.1

/-- A safe region of attraction $S$ contains the origin. -/
theorem IsSafeROA.zero_mem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ S := interior_subset hS.zero_mem_interior

/-- Positive invariance $f(S) \subseteq S$ of a safe region of attraction. -/
theorem IsSafeROA.image_subset {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) : f '' S ⊆ S := hS.2.2

/-- `Set.MapsTo` formulation of positive invariance for a safe region of attraction. -/
theorem IsSafeROA.mapsTo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) : Set.MapsTo f S S :=
  Set.mapsTo_iff_image_subset.mpr hS.image_subset

/-- Every trajectory starting inside a safe region of attraction $S$ remains inside $S$ for all
discrete times $k$. -/
theorem IsSafeROA.trajectory_mem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (k : ℕ) : trajectory f x k ∈ S := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hS.mapsTo ih

/-- Existence of a safe region of attraction $S$ within $X$ implies that the origin lies in the
interior of `safeDOA f X`. -/
theorem IsSafeROA.zero_mem_interior_safeDOA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (safeDOA f X) :=
  interior_mono hS.subset_safeDOA hS.zero_mem_interior

/-- Existence of a safe region of attraction $S$ within $X$ implies that the origin lies in the
interior of the safe set $X$. -/
theorem IsSafeROA.zero_mem_interior_safe {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior X :=
  interior_mono hS.subset_safe hS.zero_mem_interior

/-- For any strict contraction factor $|c| < 1$ and radius $R > 0$, the closed Euclidean ball of
radius $R$ centered at the origin is a safe region of attraction within itself for the linear
discrete-time system $x_{k+1} = c x_k$. -/
theorem isSafeROA_closedBall_smul {n : ℕ} {c R : ℝ} (hc : |c| < 1) (hR : 0 < R) :
    IsSafeROA (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x)
      (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  have htraj : ∀ (x : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      trajectory (fun y ↦ c • y) x k = c ^ k • x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih => rw [trajectory_succ, ih, smul_smul, pow_succ']
  refine ⟨fun x hx ↦ ?_, mem_interior_iff_exists_closedBall.mpr ⟨R, hR, Set.Subset.rfl⟩, ?_⟩
  · rw [mem_safeDOA_iff]
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [htraj, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg c) hc.le) (norm_nonneg x)).trans
        (by linarith)
    · rw [funext (htraj x)]
      have h0 : Filter.Tendsto (fun k : ℕ ↦ c ^ k • x) Filter.atTop (nhds ((0 : ℝ) • x)) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).smul_const x
      simpa [zero_smul] using h0
  · rintro y ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hc.le (norm_nonneg x)).trans (by linarith)

/-! ### Safe Backward Reachable Sets and Iterative Exhaustion of the Safe DOA -/

/-- The safe any-time backward reachable set $\mathcal{R}_-^{\mathcal{Z}}(\mathcal{Y})$ of target
set $Y$ within constraint set $Z$: states $x$ whose trajectory stays in $Z$ up to some finite step
$N$ at which $\varphi_x(N) \in Y$. -/
def safeBRS {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ N : ℕ, (∀ k ≤ N, trajectory f x k ∈ Z) ∧ trajectory f x N ∈ Y}

/-- Definitional expansion of `safeBRS`. -/
theorem safeBRS_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) :
    safeBRS f Z Y = {x | ∃ N : ℕ, (∀ k ≤ N, trajectory f x k ∈ Z) ∧ trajectory f x N ∈ Y} := by rfl

/-- Membership characterization for `safeBRS f Z Y`. -/
@[simp, grind =]
theorem mem_safeBRS_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Z Y : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ safeBRS f Z Y ↔ ∃ N : ℕ, (∀ k ≤ N, trajectory f x k ∈ Z) ∧ trajectory f x N ∈ Y := Iff.rfl

/-- Iterative $k$-step constrained backward reachable sequence $\mathcal{Y}_k$, initialized at
$\mathcal{Y}_0 = Y \cap Z$ with recursion $\mathcal{Y}_{k+1} = f^{-1}(\mathcal{Y}_k) \cap Z$. -/
def iterBRS {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) : ℕ → Set (EuclideanSpace ℝ (Fin n))
  | 0 => Y ∩ Z
  | k + 1 => f ⁻¹' iterBRS f Z Y k ∩ Z

/-- Definitional recursion formula for `iterBRS`. -/
theorem iterBRS_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    iterBRS f Z Y k = match k with | 0 => Y ∩ Z | k + 1 => f ⁻¹' iterBRS f Z Y k ∩ Z := by
  cases k <;> rfl

/-- Initial set $\mathcal{Y}_0 = Y \cap Z$ of `iterBRS`. -/
@[simp, grind =]
theorem iterBRS_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) : iterBRS f Z Y 0 = Y ∩ Z := by rfl

/-- Recursive step $\mathcal{Y}_{k+1} = f^{-1}(\mathcal{Y}_k) \cap Z$ of `iterBRS`. -/
@[simp, grind =]
theorem iterBRS_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    iterBRS f Z Y (k + 1) = f ⁻¹' iterBRS f Z Y k ∩ Z := by rfl

private theorem mem_iterBRS_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Z Y : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ iterBRS f Z Y N ↔ (∀ k ≤ N, trajectory f x k ∈ Z) ∧ trajectory f x N ∈ Y := by
  induction N generalizing x with
  | zero => simp [and_comm]
  | succ N ih =>
    rw [iterBRS_succ, Set.mem_inter_iff, Set.mem_preimage, ih]
    constructor
    · rintro ⟨⟨hZ, hY⟩, hxZ⟩
      refine ⟨fun k hk ↦ ?_, by rwa [trajectory_succ_apply]⟩
      rcases k with _ | k
      · exact hxZ
      · rw [trajectory_succ_apply]; exact hZ k (Nat.le_of_succ_le_succ hk)
    · rintro ⟨hZ, hY⟩
      refine ⟨⟨fun k hk ↦ ?_, ?_⟩, hZ 0 (Nat.zero_le _)⟩
      · rw [← trajectory_succ_apply]; exact hZ (k + 1) (Nat.succ_le_succ hk)
      · rwa [← trajectory_succ_apply]

/-- The safe any-time backward reachable set $\mathcal{R}_-^{\mathcal{Z}}(\mathcal{Y})$ equals the
countable union $\bigcup_{k \in \mathbb{N}} \mathcal{Y}_k$ of the iterative constrained preimages
`iterBRS f Z Y k`. -/
theorem safeBRS_eq_iUnion {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y Z : Set (EuclideanSpace ℝ (Fin n))) : safeBRS f Z Y = ⋃ k : ℕ, iterBRS f Z Y k := by
  ext x; simp [mem_iterBRS_iff]

/-- If $S$ is a safe region of attraction within $X$, then $S \subseteq f^{-1}(S) \cap X$ and
$f^{-1}(S) \cap X$ is again a safe region of attraction within $X$. -/
theorem subset_and_isSafeROA_preimage_inter {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) :
    S ⊆ f ⁻¹' S ∩ X ∧ IsSafeROA f X (f ⁻¹' S ∩ X) := by
  have hSub : S ⊆ f ⁻¹' S ∩ X := fun x hx ↦ ⟨hS.mapsTo hx, hS.subset_safe hx⟩
  refine ⟨hSub, ?_, interior_mono hSub hS.zero_mem_interior, ?_⟩
  · intro x hx
    have hfx : f x ∈ safeDOA f X := hS.subset_safeDOA hx.1
    rw [mem_safeDOA_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rcases k with _ | k
      · exact hx.2
      · rw [trajectory_succ_apply]; exact hfx.1 k
    · have hshift : (fun k ↦ trajectory f x (k + 1)) = trajectory f (f x) :=
        funext fun k ↦ trajectory_succ_apply f x k
      exact (Filter.tendsto_add_atTop_iff_nat 1).mp (hshift ▸ hfx.2)
  · rintro y ⟨x, hx, rfl⟩
    exact hSub hx.1

/-- Every safe region of attraction $S$ within $X$ is contained in its constrained one-step
preimage $f^{-1}(S) \cap X$. -/
theorem IsSafeROA.subset_preimage_inter {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) : S ⊆ f ⁻¹' S ∩ X :=
  (subset_and_isSafeROA_preimage_inter hS).1

/-- The constrained one-step preimage $f^{-1}(S) \cap X$ of a safe region of attraction $S$ within
$X$ is again a safe region of attraction within $X$. -/
theorem IsSafeROA.preimage_inter {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) : IsSafeROA f X (f ⁻¹' S ∩ X) :=
  (subset_and_isSafeROA_preimage_inter hS).2

/-- For any safe region of attraction $S$ within $X$, the safe any-time backward reachable set
$\mathcal{R}_-^{\mathcal{X}}(S)$ coincides with the full safe domain of attraction
$\mathcal{D}_0^{\mathcal{X}}$. -/
theorem safeBRS_eq_safeDOA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) :
    safeBRS f X S = safeDOA f X := by
  ext x
  constructor
  · rintro ⟨N, hXZ, hSN⟩
    have hy : trajectory f x N ∈ safeDOA f X := hS.subset_safeDOA hSN
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hk : k ≤ N
      · exact hXZ k hk
      · rw [← Nat.add_sub_of_le (Nat.le_of_not_ge hk), trajectory_add]
        exact hy.1 (k - N)
    · have hshift : (fun k ↦ trajectory f x (k + N)) = trajectory f (trajectory f x N) := by
        funext k; rw [Nat.add_comm, trajectory_add]
      exact (Filter.tendsto_add_atTop_iff_nat N).mp (hshift ▸ hy.2)
  · rintro ⟨hX, hlim⟩
    have hS_nhds : S ∈ nhds (0 : EuclideanSpace ℝ (Fin n)) :=
      mem_interior_iff_mem_nhds.mp hS.zero_mem_interior
    rcases Filter.eventually_atTop.mp (hlim.eventually hS_nhds) with ⟨N, hN⟩
    exact ⟨N, fun k _ ↦ hX k, hN N le_rfl⟩

/-- Iterative sequence of safe regions of attraction $\mathcal{V}_k$, initialized at
$\mathcal{V}_0 = V$ with recursion $\mathcal{V}_{k+1} = f^{-1}(\mathcal{V}_k) \cap X$. -/
def iterativeSafeROA {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X V : Set (EuclideanSpace ℝ (Fin n))) : ℕ → Set (EuclideanSpace ℝ (Fin n))
  | 0 => V
  | k + 1 => f ⁻¹' iterativeSafeROA f X V k ∩ X

/-- Definitional recursion formula for `iterativeSafeROA`. -/
theorem iterativeSafeROA_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X V : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    iterativeSafeROA f X V k =
      match k with | 0 => V | k + 1 => f ⁻¹' iterativeSafeROA f X V k ∩ X := by
  cases k <;> rfl

/-- Initial set $\mathcal{V}_0 = V$ of `iterativeSafeROA`. -/
@[simp, grind =]
theorem iterativeSafeROA_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X V : Set (EuclideanSpace ℝ (Fin n))) : iterativeSafeROA f X V 0 = V := by rfl

/-- Recursive step $\mathcal{V}_{k+1} = f^{-1}(\mathcal{V}_k) \cap X$ of `iterativeSafeROA`. -/
@[simp, grind =]
theorem iterativeSafeROA_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X V : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    iterativeSafeROA f X V (k + 1) = f ⁻¹' iterativeSafeROA f X V k ∩ X := by rfl

/-- Whenever $V \subseteq X$, the sequence `iterativeSafeROA f X V` agrees termwise with
`iterBRS f X V`. -/
theorem iterativeSafeROA_eq_iterBRS {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} (hVX : V ⊆ X) (k : ℕ) :
    iterativeSafeROA f X V k = iterBRS f X V k := by
  induction k with
  | zero => exact (Set.inter_eq_left.mpr hVX).symm
  | succ k ih => simp [ih]

/-- Every iterate `iterativeSafeROA f X V k` generated from an initial safe region of attraction
$V$ within $X$ is itself a safe region of attraction within $X$. -/
theorem isSafeROA_iterativeSafeROA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsSafeROA f X V) (k : ℕ) :
    IsSafeROA f X (iterativeSafeROA f X V k) := by
  induction k with
  | zero => exact hV
  | succ k ih => exact ih.preimage_inter

/-- One-step monotonicity $\mathcal{V}_k \subseteq \mathcal{V}_{k+1}$ of `iterativeSafeROA`. -/
theorem iterativeSafeROA_subset_succ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsSafeROA f X V) (k : ℕ) :
    iterativeSafeROA f X V k ⊆ iterativeSafeROA f X V (k + 1) :=
  (isSafeROA_iterativeSafeROA hV k).subset_preimage_inter

/-- Monotonicity of the sequence `iterativeSafeROA f X V` with respect to set inclusion. -/
theorem monotone_iterativeSafeROA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsSafeROA f X V) :
    Monotone (iterativeSafeROA f X V) :=
  monotone_nat_of_le_succ (iterativeSafeROA_subset_succ hV)

/-- The union $\bigcup_{k \in \mathbb{N}} \mathcal{V}_k$ of `iterativeSafeROA f X V` equals the
safe domain of attraction `safeDOA f X`. -/
theorem iUnion_iterativeSafeROA_eq_safeDOA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsSafeROA f X V) :
    (⋃ k : ℕ, iterativeSafeROA f X V k) = safeDOA f X := by
  rw [Set.iUnion_congr (iterativeSafeROA_eq_iterBRS hV.subset_safe), ← safeBRS_eq_iUnion f V X,
    safeBRS_eq_safeDOA hV]

/-- Starting from any safe region of attraction $V$ within $X$, the sequence
$\mathcal{V}_k = \mathrm{iterativeSafeROA}\ f\ X\ V\ k$ consists of safe regions of attraction
within $X$, is non-decreasing under set inclusion, and exhausts $\mathcal{D}_0^{\mathcal{X}}$. -/
theorem iterativeSafeROA_spec {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsSafeROA f X V) :
    (∀ k, IsSafeROA f X (iterativeSafeROA f X V k)) ∧
      (∀ k, iterativeSafeROA f X V k ⊆ iterativeSafeROA f X V (k + 1)) ∧
      (⋃ k : ℕ, iterativeSafeROA f X V k) = safeDOA f X :=
  ⟨isSafeROA_iterativeSafeROA hV, iterativeSafeROA_subset_succ hV,
    iUnion_iterativeSafeROA_eq_safeDOA hV⟩

/-- Any subset $T \subseteq S$ of a safe region of attraction $S$ within $X$ certifies all-time
safety in $X$ and asymptotic convergence to the origin for every initial state $x \in T$, even if
$T$ itself is not positively invariant. -/
theorem subset_safeDOA_of_subset_safeROA {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X S T : Set (EuclideanSpace ℝ (Fin n))} (hS : IsSafeROA f X S) (hTS : T ⊆ S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ T) :
    (∀ k, trajectory f x k ∈ X) ∧ Filter.Tendsto (trajectory f x) Filter.atTop (nhds 0) :=
  hS.subset_safeDOA (hTS hx)

/-! ### Implicit Sublevel-Set Representations, Rollout Evaluation, and Level Convergence -/

/-- Recursive level functions $v_k \colon \mathbb{R}^n \to \mathbb{R}$ defining the implicit
representation $\mathcal{V}_k = \{x \mid v_k(x) \le 1\}$, with $v_0 = v$ and
$v_{k+1}(x) = \max(\theta(x), v_k(f(x)))$. -/
def implicitLevel {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => v
  | k + 1 => fun x ↦ max (θ x) (implicitLevel θ v f k (f x))

/-- Definitional recursion formula for `implicitLevel`. -/
theorem implicitLevel_def {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    implicitLevel θ v f k =
      match k with | 0 => v | k + 1 => fun x ↦ max (θ x) (implicitLevel θ v f k (f x)) := by
  cases k <;> rfl

/-- Initial function $v_0 = v$ of `implicitLevel`. -/
@[simp, grind =]
theorem implicitLevel_zero {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    implicitLevel θ v f 0 = v := by rfl

/-- Recursive step $v_{k+1}(x) = \max(\theta(x), v_k(f(x)))$ of `implicitLevel`. -/
@[simp, grind =]
theorem implicitLevel_succ {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    implicitLevel θ v f (k + 1) x = max (θ x) (implicitLevel θ v f k (f x)) := by rfl

/-- When $X = \Psi(\theta, 1)$ and $V = \Psi(v, 1)$, each iterate $\mathcal{V}_k$ of
`iterativeSafeROA f X V` equals the $1$-sublevel set of `implicitLevel θ v f k`. -/
theorem iterativeSafeROA_eq_sublevelSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} {θ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : X = sublevelSet θ 1) (hV : V = sublevelSet v 1) (k : ℕ) :
    iterativeSafeROA f X V k = sublevelSet (implicitLevel θ v f k) 1 := by
  induction k with
  | zero => simp [hV]
  | succ k ih => rw [iterativeSafeROA_succ, ih, hX, preimage_sublevelSet_inter]; rfl

/-- Closed-form trajectory-maximum formula
$v_{k+1}(x) = \max\bigl(\max_{0 \le i \le k} \theta(\varphi_x(i)),\, v(\varphi_x(k + 1))\bigr)$
for `implicitLevel`. -/
theorem implicitLevel_succ_eq_max_sup {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    implicitLevel θ v f (k + 1) x =
      max ((Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
        (fun i ↦ θ (trajectory f x i))) (v (trajectory f x (k + 1))) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [implicitLevel_succ, ih (f x), ← max_assoc, ← trajectory_succ_apply f x (k + 1)]
    congr 1
    refine le_antisymm ?_ ?_
    · refine max_le ?_ ?_
      · exact Finset.le_sup' (fun i ↦ θ (trajectory f x i))
          (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi' : i + 1 ∈ Finset.Icc 0 (k + 1) :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.succ_le_succ (Finset.mem_Icc.mp hi).2⟩
        rw [← trajectory_succ_apply]
        exact Finset.le_sup' (fun j ↦ θ (trajectory f x j)) hi'
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rcases j with _ | i
      · exact le_max_left _ _
      · have hi : i ∈ Finset.Icc 0 k :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_succ_le_succ (Finset.mem_Icc.mp hj).2⟩
        rw [trajectory_succ_apply]
        exact le_max_of_le_right (Finset.le_sup' (fun m ↦ θ (trajectory f (f x) m)) hi)

private theorem implicitLevel_le_const_iff {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    implicitLevel θ v f k x ≤ c ↔
      (∀ i < k, θ (trajectory f x i) ≤ c) ∧ v (trajectory f x k) ≤ c := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [implicitLevel_succ, max_le_iff, ih (f x)]
    constructor
    · rintro ⟨h0, hθ, hv⟩
      refine ⟨fun j hj ↦ ?_, by rwa [trajectory_succ_apply]⟩
      rcases j with _ | i
      · exact h0
      · rw [trajectory_succ_apply]; exact hθ i (Nat.lt_of_succ_lt_succ hj)
    · rintro ⟨hθ, hv⟩
      refine ⟨hθ 0 (Nat.succ_pos k), fun i hi ↦ ?_, by rwa [← trajectory_succ_apply]⟩
      rw [← trajectory_succ_apply]; exact hθ (i + 1) (Nat.succ_lt_succ hi)

/-- Along the first $k$ steps ($0 \le i < k$), $\theta(\varphi_x(i))$ is bounded above by
`implicitLevel θ v f k x`. -/
theorem theta_trajectory_le_implicitLevel {n : ℕ} {θ v : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {i k : ℕ} (hik : i < k) :
    θ (trajectory f x i) ≤ implicitLevel θ v f k x :=
  ((implicitLevel_le_const_iff θ v f k x _).mp le_rfl).1 i hik

/-- The terminal value $v(\varphi_x(k))$ is bounded above by `implicitLevel θ v f k x`. -/
theorem v_trajectory_le_implicitLevel {n : ℕ} {θ v : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (k : ℕ) :
    v (trajectory f x k) ≤ implicitLevel θ v f k x :=
  ((implicitLevel_le_const_iff θ v f k x _).mp le_rfl).2

/-- Forward while-loop of the pointwise evaluation algorithm: starting at index `i`, state `y`,
and buffer `Z : Fin (k + 1) → ℝ`, records `Z[i] ← θ(y)` and advances `y ← f(y)`, `i ← i + 1`
while `i < k`. -/
def algoLoop {n : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k i : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (Z : Fin (k + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) × (Fin (k + 1) → ℝ) :=
  if h : i < k then
    algoLoop θ f k (i + 1) (f y) (Function.update Z ⟨i, Nat.lt_succ_of_lt h⟩ (θ y))
  else
    (y, Z)
termination_by k - i

/-- One-step unfolding equation for `algoLoop`. -/
theorem algoLoop_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k i : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (Z : Fin (k + 1) → ℝ) :
    algoLoop θ f k i y Z =
      if h : i < k then
        algoLoop θ f k (i + 1) (f y) (Function.update Z ⟨i, Nat.lt_succ_of_lt h⟩ (θ y))
      else
        (y, Z) := by
  rw [algoLoop]

private theorem algoLoop_spec {n : ℕ} (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ (rem i : ℕ) (y : EuclideanSpace ℝ (Fin n)) (Z : Fin (k + 1) → ℝ),
      rem = k - i → i ≤ k → y = trajectory f x i →
      (∀ j : Fin (k + 1), j.val < i → Z j = θ (trajectory f x j.val)) →
      (algoLoop θ f k i y Z).1 = trajectory f x k ∧
        ∀ j : Fin (k + 1), j.val < k →
          (algoLoop θ f k i y Z).2 j = θ (trajectory f x j.val)
  | 0, i, y, Z, hrem, hik, hy, hZ => by
    have hik_eq : i = k := Nat.le_antisymm hik (Nat.le_of_sub_eq_zero hrem.symm)
    subst hik_eq
    rw [algoLoop_def]
    simp only [lt_irrefl, ↓reduceDIte]
    exact ⟨hy, hZ⟩
  | rem + 1, i, y, Z, hrem, _, hy, hZ => by
    have hik : i < k := Nat.lt_of_sub_pos (hrem ▸ Nat.succ_pos rem)
    rw [algoLoop_def, dite_eq_left_of_eq_true (eq_true hik)]
    refine algoLoop_spec θ f k x rem (i + 1) (f y)
      (Function.update Z ⟨i, Nat.lt_succ_of_lt hik⟩ (θ y)) (by omega) hik ?_ ?_
    · rw [hy, trajectory_succ]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · have hne : j ≠ ⟨i, Nat.lt_succ_of_lt hik⟩ :=
          fun h ↦ ne_of_lt hj_lt (congrArg Fin.val h)
        rw [Function.update_of_ne hne]; exact hZ j hj_lt
      · have heq : j = ⟨i, Nat.lt_succ_of_lt hik⟩ := Fin.ext hj_eq
        rw [heq, Function.update_self, hy]

/-- Evaluation buffer $Z \in \mathbb{R}^{k+1}$ produced by initializing $y \leftarrow x$ and
$Z \leftarrow 0$, executing `algoLoop`, and writing $Z_{k+1} \leftarrow v(y)$ into the final slot
`Fin.last k`. -/
def algoBuffer {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin (k + 1) → ℝ :=
  let post := algoLoop θ f k 0 x 0
  Function.update post.2 (Fin.last k) (v post.1)

/-- Definitional expansion of `algoBuffer`. -/
theorem algoBuffer_def {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    algoBuffer θ v f k x =
      Function.update (algoLoop θ f k 0 x 0).2 (Fin.last k) (v (algoLoop θ f k 0 x 0).1) := by rfl

/-- On each cast-successor index `i.castSucc` ($0 \le i < k$), `algoBuffer` stores
$\theta(\varphi_x(i))$. -/
@[simp, grind =]
theorem algoBuffer_castSucc {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    algoBuffer θ v f k x i.castSucc = θ (trajectory f x i.val) := by
  have hspec := algoLoop_spec θ f k x k 0 x 0 (Nat.sub_zero k).symm (Nat.zero_le k) rfl
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
  have hne : i.castSucc ≠ Fin.last k := by
    intro h
    have hval := congrArg Fin.val h
    rw [Fin.val_castSucc, Fin.val_last] at hval
    exact Nat.ne_of_lt i.isLt hval
  rw [algoBuffer_def, Function.update_of_ne hne]
  simpa [Fin.val_castSucc] using hspec.2 i.castSucc (by simp [Fin.val_castSucc])

/-- At the terminal index `Fin.last k`, `algoBuffer` stores $v(\varphi_x(k))$. -/
@[simp, grind =]
theorem algoBuffer_last {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    algoBuffer θ v f k x (Fin.last k) = v (trajectory f x k) := by
  have hspec := algoLoop_spec θ f k x k 0 x 0 (Nat.sub_zero k).symm (Nat.zero_le k) rfl
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
  rw [algoBuffer_def, Function.update_self, hspec.1]

/-- Pointwise evaluation procedure returning $\max_{j} Z_j$ over the rollout buffer
`algoBuffer θ v f k x`. -/
def evalVkAlgo {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (algoBuffer θ v f k x)

/-- Definitional expansion of `evalVkAlgo`. -/
theorem evalVkAlgo_def {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVkAlgo θ v f k x = Finset.univ.sup' Finset.univ_nonempty (algoBuffer θ v f k x) := by rfl

/-- Exact soundness of the forward rollout evaluation procedure: `evalVkAlgo θ v f k x` equals
`implicitLevel θ v f k x` for all $k \in \mathbb{N}$ and $x \in \mathbb{R}^n$. -/
theorem evalVkAlgo_eq_implicitLevel {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVkAlgo θ v f k x = implicitLevel θ v f k x := by
  refine le_antisymm ?_ ?_
  · rw [evalVkAlgo_def]
    refine Finset.sup'_le _ _ fun j _ ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [algoBuffer_last]; exact v_trajectory_le_implicitLevel k
    · rw [algoBuffer_castSucc]; exact theta_trajectory_le_implicitLevel i.isLt
  · rw [implicitLevel_le_const_iff]
    refine ⟨fun i hik ↦ ?_, ?_⟩
    · let idx : Fin k := ⟨i, hik⟩
      rw [← algoBuffer_castSucc θ v f k x idx, evalVkAlgo_def]
      exact Finset.le_sup' (algoBuffer θ v f k x) (Finset.mem_univ _)
    · rw [← algoBuffer_last θ v f k x, evalVkAlgo_def]
      exact Finset.le_sup' (algoBuffer θ v f k x) (Finset.mem_univ _)

/-- If $\tilde{v}$ pointwise upper-bounds `implicitLevel θ v f k`, then the $1$-sublevel set of
$\tilde{v}$ underapproximates the $k$-th safe region of attraction `iterativeSafeROA f X V k`. -/
theorem sublevelSet_subset_iterativeSafeROA_of_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))} {θ v vTilde : EuclideanSpace ℝ (Fin n) → ℝ} {k : ℕ}
    (hX : X = sublevelSet θ 1) (hV : V = sublevelSet v 1)
    (hle : ∀ x, implicitLevel θ v f k x ≤ vTilde x) :
    sublevelSet vTilde 1 ⊆ iterativeSafeROA f X V k := by
  rw [iterativeSafeROA_eq_sublevelSet hX hV k]
  exact sublevelSet_anti_fun 1 hle

/-- Pointwise dominance `implicitLevel θ v f k x ≤ vTilde x` holds if and only if
$\theta(\varphi_x(i)) \le \tilde{v}(x)$ for all $0 \le i < k$ and
$v(\varphi_x(k)) \le \tilde{v}(x)$. -/
theorem implicitLevel_le_iff {n : ℕ} (θ v : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {vTilde : EuclideanSpace ℝ (Fin n) → ℝ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    implicitLevel θ v f k x ≤ vTilde x ↔
      (∀ i < k, θ (trajectory f x i) ≤ vTilde x) ∧ v (trajectory f x k) ≤ vTilde x :=
  implicitLevel_le_const_iff θ v f k x (vTilde x)

/-- On a compact set $X \subseteq \mathbb{R}^n$, if $\theta$ is continuous and strictly positive
away from the origin, then any sequence $y_k \in X$ satisfying $\lim_{k \to \infty} \theta(y_k) = 0$
converges to the origin. -/
theorem tendsto_zero_of_tendsto_level_zero {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hX_comp : IsCompact X) (hθ_cont : Continuous θ)
    (hθ_pos : ∀ x ≠ 0, 0 < θ x) {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy : ∀ k, y k ∈ X)
    (hlim : Filter.Tendsto (fun k ↦ θ (y k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto y Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin n)) := X \ Metric.ball 0 ε
  have hK_comp : IsCompact K := hX_comp.diff Metric.isOpen_ball
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, fun k _ ↦ ?_⟩
    by_contra hdist
    have hkK : y k ∈ K := ⟨hy k, by simpa [Metric.mem_ball] using hdist⟩
    rw [hK_empty] at hkK; exact hkK
  · rcases hK_comp.exists_isMinOn hK_ne hθ_cont.continuousOn with ⟨x₀, hx₀K, hx₀_min⟩
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx₀K.2 (h0 ▸ Metric.mem_ball_self hε)
    rcases Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (hθ_pos x₀ hx₀_ne))) with
      ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    by_contra hdist
    have hkK : y k ∈ K := ⟨hy k, by simpa [Metric.mem_ball] using hdist⟩
    exact not_lt_of_ge (hx₀_min hkK) (hN k hk)

end Papers.arxiv_2409_10657
