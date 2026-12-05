/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2411_01933.Preliminaries

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Determinantal Operators, Reduced Matrices, and $\mathcal{N}_A$

First part of Section 3 of Bracci and Gallardo-Gutiérrez, *Invariant subspaces for finite index
shifts in Hardy spaces*, `arXiv:2411.01933`: matrices over $H^\infty(\mathbb{D})$, determinantal
operators $L_{B,j,J}$ (Definition 3.2, Lemma 3.3), determinantal bricks and spaces (Corollary 3.4),
inner greatest common divisor $\phi_A$ and reduced matrices $\hat A$ (Definitions 3.5–3.6), and the
associated closed $S$-invariant space $\mathcal{N}_A$ when $\det A \not\equiv 0$ (Definition 3.7).

## Main declarations

- `Papers.arxiv_2411_01933.MatrixHInfty`, `Papers.arxiv_2411_01933.StrictlyInc`,
  `Papers.arxiv_2411_01933.strictlyIncRefl`, `Papers.arxiv_2411_01933.matrixEval`.
- `Papers.arxiv_2411_01933.detOp`, `Papers.arxiv_2411_01933.detOpFull` (Definition 3.2),
  `Papers.arxiv_2411_01933.detOp_comp_shiftOp` (Lemma 3.3).
- `Papers.arxiv_2411_01933.IsDetBrick`, `Papers.arxiv_2411_01933.IsDetBrickZero`,
  `Papers.arxiv_2411_01933.IsDetSpace`, `Papers.arxiv_2411_01933.IsDetSpaceZero`,
  `Papers.arxiv_2411_01933.isShiftInvariant_of_isDetSpace` (Corollary 3.4).
- `Papers.arxiv_2411_01933.matrixInnerGcd`, `Papers.arxiv_2411_01933.reducedMatrix`
  (Definitions 3.5–3.6), `Papers.arxiv_2411_01933.detInnerPart`,
  `Papers.arxiv_2411_01933.subspaceNA` (Definition 3.7).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Filter Matrix Metric Set Submodule TauCeti Topology
open scoped InnerProductSpace

/-! ### 1. $H^\infty(\mathbb{D})$-valued matrices and pointwise evaluation -/

/-- The space $\mathcal{M}_\infty(m \times n)$ of $m \times n$ matrices with entries in
$H^\infty(\mathbb{D})$ (Definition 3.1). -/
abbrev MatrixHInfty (m n : ℕ) : Type := Matrix (Fin m) (Fin n) HInfty

/-- Strictly increasing multi-indices $1 \le j_1 < \dots < j_m \le d$. -/
abbrev StrictlyInc (m d : ℕ) : Type := Fin m ↪o Fin d

/-- The identity strictly increasing multi-index
$\{1, \dots, d\} \hookrightarrow_o \{1, \dots, d\}$. -/
abbrev strictlyIncRefl (d : ℕ) : StrictlyInc d d := RelEmbedding.refl (· ≤ ·)

/-- Pointwise evaluation $B(z) \in M_{m \times n}(\mathbb{C})$ of $B \in \mathcal{M}_\infty(m
\times n)$ at $z \in \mathbb{C}$. -/
def matrixEval {m n : ℕ} (B : MatrixHInfty m n) (z : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j ↦ Complex.evalHInftyDisc (B i j) z

/-- Explicit definition of `matrixEval`. -/
theorem matrixEval_def {m n : ℕ} (B : MatrixHInfty m n) (z : ℂ) :
    matrixEval B z = fun i j ↦ Complex.evalHInftyDisc (B i j) z := by rfl

@[simp] theorem matrixEval_apply {m n : ℕ} (B : MatrixHInfty m n) (z : ℂ) (i : Fin m) (j : Fin n) :
    matrixEval B z i j = Complex.evalHInftyDisc (B i j) z := by rfl

/-- Evaluation at $z \in \mathbb{D}$ is a ring homomorphism $H^\infty(\mathbb{D}) \to \mathbb{C}$.
-/
def evalHInftyRingHom (z : Metric.ball (0 : ℂ) 1) : HInfty →+* ℂ where
  toFun g := Complex.evalHInftyDisc g z.1
  map_one' := Complex.evalHInftyDisc_one_of_mem z.2
  map_mul' a b := Complex.evalHInftyDisc_mul_of_mem a b z.2
  map_zero' := Complex.evalHInftyDisc_zero z.1
  map_add' a b := Complex.evalHInftyDisc_add a b z.1

@[simp] theorem evalHInftyRingHom_apply (z : Metric.ball (0 : ℂ) 1) (g : HInfty) :
    evalHInftyRingHom z g = Complex.evalHInftyDisc g z.1 := by rfl

/-- Evaluation at $z \in \mathbb{D}$ commutes with matrix determinants. -/
theorem det_matrixEval {m : ℕ} (B : MatrixHInfty m m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (matrixEval B z).det = Complex.evalHInftyDisc B.det z := by
  have hmap : matrixEval B z = (evalHInftyRingHom ⟨z, hz⟩).mapMatrix B := by
    ext i j; rfl
  rw [hmap, ← RingHom.map_det (evalHInftyRingHom ⟨z, hz⟩) B]
  rfl

/-- Evaluation at $z \in \mathbb{D}$ commutes with `Matrix.adjugate`. -/
theorem adjugate_matrixEval {m : ℕ} (B : MatrixHInfty m m) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (matrixEval B z).adjugate = matrixEval B.adjugate z := by
  have hmap : matrixEval B z = (evalHInftyRingHom ⟨z, hz⟩).mapMatrix B := by ext i j; rfl
  rw [hmap, ← RingHom.map_adjugate (evalHInftyRingHom ⟨z, hz⟩) B]
  ext i j; rfl

/-- An element of $H^\infty(\mathbb{D})$ vanishes iff its evaluation vanishes everywhere on
$\mathbb{D}$. -/
theorem hInfty_eq_zero_iff_eval_zero {g : HInfty} :
    g = 0 ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc g z = 0 := by
  constructor
  · rintro rfl z _; exact Complex.evalHInftyDisc_zero z
  · intro h
    rw [← hInftyToHardy_eq_zero_iff, ← HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    rw [diskFunction_hInftyToHardy g (mem_ball_zero_iff.mp hz)]
    exact h z hz

/-- The zero set of a nonzero $g \in H^\infty(\mathbb{D})$ has empty interior; equivalently,
$\{z \in \mathbb{D} : g(z) \neq 0\}$ is open and dense in $\mathbb{D}$. -/
theorem exists_mem_ball_eval_ne_zero_and_ne_zero {g₁ g₂ : HInfty} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.evalHInftyDisc g₁ z ≠ 0 ∧ Complex.evalHInftyDisc g₂ z ≠ 0 := by
  have hprod : g₁ * g₂ ≠ 0 := by
    intro h0
    have h1 : AnalyticOnNhd ℂ (hInftyToHardy g₁).diskFunction (Metric.ball (0 : ℂ) 1) :=
      HardySpace.analyticOnNhd_diskFunction _
    have h2 : AnalyticOnNhd ℂ (hInftyToHardy g₂).diskFunction (Metric.ball (0 : ℂ) 1) :=
      HardySpace.analyticOnNhd_diskFunction _
    have hmul0 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (hInftyToHardy g₁).diskFunction z * (hInftyToHardy g₂).diskFunction z = 0 := by
      intro z hz
      have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [diskFunction_hInftyToHardy g₁ hw, diskFunction_hInftyToHardy g₂ hw,
        ← Complex.evalHInftyDisc_mul_of_mem g₁ g₂ hz, h0, Complex.evalHInftyDisc_zero]
    -- Use analyticity on connected ball: if g₁ ≢ 0 then ∃ z₀ where g₁(z₀) ≠ 0; on a nhd g₁ ≠ 0
    -- hence g₂ = 0 on that nhd, so by identity theorem g₂ ≡ 0.
    have hex1 : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (hInftyToHardy g₁).diskFunction z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg₁ (hInfty_eq_zero_iff_eval_zero.mpr fun z hz ↦ by
        rw [← diskFunction_hInftyToHardy g₁ (mem_ball_zero_iff.mp hz)]; exact hall z hz)
    rcases hex1 with ⟨z₀, hz₀, hg₁z₀⟩
    have hcont1 : ContinuousAt (hInftyToHardy g₁).diskFunction z₀ := (h1 z₀ hz₀).continuousAt
    have hev1 : ∀ᶠ z in 𝓝 z₀, (hInftyToHardy g₁).diskFunction z ≠ 0 :=
      hcont1.eventually_ne hg₁z₀
    have hev2 : ∀ᶠ z in 𝓝 z₀, (hInftyToHardy g₂).diskFunction z = 0 := by
      filter_upwards [hev1, isOpen_ball.mem_nhds hz₀] with z hz1 hzb
      exact (mul_eq_zero.mp (hmul0 z hzb)).resolve_left hz1
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, (hInftyToHardy g₂).diskFunction z = 0 :=
      (hev2.filter_mono nhdsWithin_le_nhds).frequently
    have hident := h2.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hfreq
    exact hg₂ (hInfty_eq_zero_iff_eval_zero.mpr fun z hz ↦ by
      rw [← diskFunction_hInftyToHardy g₂ (mem_ball_zero_iff.mp hz)]; exact hident hz)
  have hex : ∃ z ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc (g₁ * g₂) z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (hInfty_eq_zero_iff_eval_zero.mpr hall)
  rcases hex with ⟨z, hz, hne⟩
  rw [Complex.evalHInftyDisc_mul_of_mem g₁ g₂ hz] at hne
  exact ⟨z, hz, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- $H^\infty(\mathbb{D})$ is an integral domain (no zero divisors). -/
theorem mul_eq_zero_iff_hInfty {g₁ g₂ : HInfty} : g₁ * g₂ = 0 ↔ g₁ = 0 ∨ g₂ = 0 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    obtain ⟨z, hz, h1, h2⟩ := exists_mem_ball_eval_ne_zero_and_ne_zero hne.1 hne.2
    have hmul : Complex.evalHInftyDisc (g₁ * g₂) z = 0 := by rw [h0, Complex.evalHInftyDisc_zero]
    rw [Complex.evalHInftyDisc_mul_of_mem g₁ g₂ hz] at hmul
    exact mul_ne_zero h1 h2 hmul
  · rintro (rfl | rfl) <;> simp

/-- Product of a nonzero $H^\infty(\mathbb{D})$ function and a nonzero $H^2(\mathbb{D})$ function
is nonzero. -/
theorem analyticToeplitz_apply_ne_zero {g : HInfty} {f : TauCeti.HardySpace}
    (hg : g ≠ 0) (hf : f ≠ 0) : DeBrangesRovnyak.analyticToeplitz g f ≠ 0 := by
  intro h0
  have h1 : AnalyticOnNhd ℂ (hInftyToHardy g).diskFunction (Metric.ball (0 : ℂ) 1) :=
    HardySpace.analyticOnNhd_diskFunction _
  have h2 : AnalyticOnNhd ℂ f.diskFunction (Metric.ball (0 : ℂ) 1) :=
    HardySpace.analyticOnNhd_diskFunction _
  have hex1 : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, (hInftyToHardy g).diskFunction z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg (hInfty_eq_zero_iff_eval_zero.mpr fun z hz ↦ by
      rw [← diskFunction_hInftyToHardy g (mem_ball_zero_iff.mp hz)]; exact hall z hz)
  rcases hex1 with ⟨z₀, hz₀, hgz₀⟩
  have hev1 : ∀ᶠ z in 𝓝 z₀, (hInftyToHardy g).diskFunction z ≠ 0 :=
    (h1 z₀ hz₀).continuousAt.eventually_ne hgz₀
  have hev2 : ∀ᶠ z in 𝓝 z₀, f.diskFunction z = 0 := by
    filter_upwards [hev1, isOpen_ball.mem_nhds hz₀] with z hz1 hzb
    have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hzb
    have hmul : Complex.evalHInftyDisc g z * f.diskFunction z = 0 := by
      rw [← diskFunction_analyticToeplitz g f hw, h0, HardySpace.diskFunction_zero]
    rw [diskFunction_hInftyToHardy g hw] at hz1
    exact (mul_eq_zero.mp hmul).resolve_left hz1
  have hident := h2.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀ (hev2.filter_mono nhdsWithin_le_nhds).frequently
  exact hf (by rw [← HardySpace.eqOn_diskFunction_zero_iff]; exact hident)

/-! ### 2. Determinantal operators $L_{B,j,J}$ (Definition 3.2, Lemma 3.3, Corollary 3.4) -/

/-- Replacing row `j` of a square matrix `M` by `v` has determinant `∑ k, v k * M.adjugate k j`. -/
theorem det_updateRow_eq_sum_adjugate {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (j : Fin m) (v : Fin m → R) :
    (M.updateRow j v).det = ∑ k : Fin m, v k * M.adjugate k j := by
  classical
  have hadj : ∀ k : Fin m, (M.updateRow j v).adjugate k j = M.adjugate k j := by
    intro k
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    congr 1
    ext r c
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hr]
  have hmul := congrArg (fun N : Matrix (Fin m) (Fin m) R ↦ N j j)
    (Matrix.mul_adjugate (M.updateRow j v))
  simp only [Matrix.mul_apply, Matrix.updateRow_self, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hmul
  rw [← hmul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hadj k]

/-- The $(j, J)$-determinantal operator $L_{B,j,J} : \mathbb{H} \to H^2(\mathbb{D})$ associated
to $B \in \mathcal{M}_\infty(m \times m)$, $j \in \{1, \dots, m\}$, and strictly increasing
$J : \mathrm{Fin}\, m \hookrightarrow_o \mathrm{Fin}\, d$ (Definition 3.2). -/
def detOp {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d) :
    HardySum d →L[ℂ] TauCeti.HardySpace :=
  ∑ k : Fin m, (DeBrangesRovnyak.analyticToeplitz (B.adjugate k j)).comp
    (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) (J k))

/-- Explicit Laplace expansion formula for `detOp` (Eq. (3.1)). -/
theorem detOp_def {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d) :
    detOp B j J = ∑ k : Fin m, (DeBrangesRovnyak.analyticToeplitz (B.adjugate k j)).comp
      (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.HardySpace) (J k)) := by rfl

@[simp] theorem detOp_apply {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d)
    (F : HardySum d) :
    detOp B j J F =
      ∑ k : Fin m, DeBrangesRovnyak.analyticToeplitz (B.adjugate k j) (F.ofLp (J k)) := by
  rw [detOp_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

/-- The full $d \times d$ determinantal operator $L_{B, j} = L_{B, j, \{1, \dots, d\}}$. -/
def detOpFull {d : ℕ} (B : MatrixHInfty d d) (j : Fin d) :
    HardySum d →L[ℂ] TauCeti.HardySpace :=
  detOp B j (strictlyIncRefl d)

theorem detOpFull_def {d : ℕ} (B : MatrixHInfty d d) (j : Fin d) :
    detOpFull B j = detOp B j (strictlyIncRefl d) := by rfl

@[simp] theorem detOpFull_apply {d : ℕ} (B : MatrixHInfty d d) (j : Fin d) (F : HardySum d) :
    detOpFull B j F =
      ∑ k : Fin d, DeBrangesRovnyak.analyticToeplitz (B.adjugate k j) (F.ofLp k) := by
  simp [detOpFull_def]

/-- Pointwise evaluation on $\mathbb{D}$: $(L_{B,j,J} F)(z)$ is literally the determinant of
$B(z)$ with its $j$-th row replaced by $(f_{J(1)}(z), \dots, f_{J(m)}(z))$ (Definition 3.2). -/
theorem diskFunction_detOp {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d)
    (F : HardySum d) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (detOp B j J F).diskFunction z =
      ((matrixEval B z).updateRow j (fun k ↦ (F.ofLp (J k)).diskFunction z)).det := by
  have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [detOp_apply, det_updateRow_eq_sum_adjugate, adjugate_matrixEval B hz]
  have hsum : ∀ (s : Finset (Fin m)) (g : Fin m → TauCeti.HardySpace),
      (∑ k ∈ s, g k).diskFunction z = ∑ k ∈ s, (g k).diskFunction z := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [HardySpace.diskFunction_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hw, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diskFunction_analyticToeplitz _ _ hw, matrixEval_apply, mul_comm]

/-- Evaluating `detOp B j J` on an $H^\infty$-valued tuple yields the determinant in $H^\infty$. -/
theorem detOp_of_hInfty {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d)
    {F : HardySum d} {g : Fin m → HInfty} (hg : ∀ k, F.ofLp (J k) = hInftyToHardy (g k)) :
    detOp B j J F = hInftyToHardy (B.updateRow j g).det := by
  rw [detOp_apply, det_updateRow_eq_sum_adjugate]
  have hsum : ∀ (s : Finset (Fin m)) (u : Fin m → HInfty),
      hInftyToHardy (∑ k ∈ s, u k) = ∑ k ∈ s, hInftyToHardy (u k) := by
    intro s u
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hInftyToHardy_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hg k, ← hInftyToHardy_mul, mul_comm]

/-- **Lemma 3.3** (`Lem:continuous-S-L`, `arXiv:2411.01933`): $L_{B,j,J}$ is continuous linear
and intertwines the shifts: $L_{B,j,J} \circ S = S_1 \circ L_{B,j,J}$. -/
theorem detOp_comp_shiftOp {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d) :
    detOp B j J ∘L shiftOp d = TauCeti.hardyShift ∘L detOp B j J := by
  refine ContinuousLinearMap.ext fun F ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, detOp_apply, shiftOp_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (F.ofLp (J k)))
    (analyticToeplitz_comm_hardyShift (B.adjugate k j))

/-- `detOp B j J` commutes with scalar $H^\infty(\mathbb{D})$ multiplication `mulOp d g`. -/
theorem detOp_mulOp {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d)
    (g : HInfty) (F : HardySum d) :
    detOp B j J (mulOp d g F) = DeBrangesRovnyak.analyticToeplitz g (detOp B j J F) := by
  simp only [detOp_apply, mulOp_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm _ g,
    analyticToeplitz_mul, ContinuousLinearMap.comp_apply]

/-- Action of `detOp B j J` on a single coordinate vector $f \e_{J(k)}$. -/
theorem detOp_singleHardy_mem {d m : ℕ} (B : MatrixHInfty m m) (j k : Fin m)
    (J : StrictlyInc m d) (f : TauCeti.HardySpace) :
    detOp B j J (singleHardy d (J k) f) =
      DeBrangesRovnyak.analyticToeplitz (B.adjugate k j) f := by
  rw [detOp_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have hJi : J i ≠ J k := fun h ↦ hik (J.injective h)
    simp [hJi]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Action of `detOp B j J` on a coordinate outside the range of `J` vanishes. -/
theorem detOp_singleHardy_not_mem {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m)
    (J : StrictlyInc m d) {r : Fin d} (hr : ∀ k, J k ≠ r) (f : TauCeti.HardySpace) :
    detOp B j J (singleHardy d r f) = 0 := by
  rw [detOp_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [hr k]

/-- A *determinantal brick based on $\varphi$* (inner $\varphi \in H^\infty(\mathbb{D})$): a
subspace of the form $L_{B,j,J}^{-1}(\varphi H^2(\mathbb{D}))$ with $1 \le m \le d$. -/
def IsDetBrick {d : ℕ} (φ : HInfty) (Q : Submodule ℂ (HardySum d)) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ d) (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d),
    Q = (innerRange φ).comap (detOp B j J).toLinearMap

/-- A *determinantal brick based on $0$*: a subspace $L_{B,j,J}^{-1}(\{0\})$ with $1 \le m \le d$.
-/
def IsDetBrickZero {d : ℕ} (Q : Submodule ℂ (HardySum d)) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ d) (B : MatrixHInfty m m) (j : Fin m) (J : StrictlyInc m d),
    Q = (⊥ : Submodule ℂ TauCeti.HardySpace).comap (detOp B j J).toLinearMap

/-- A *determinantal space based on $\varphi$*: a finite nonempty intersection of determinantal
bricks based on $\varphi$. -/
def IsDetSpace {d : ℕ} (φ : HInfty) (Q : Submodule ℂ (HardySum d)) : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (Qs : Fin n → Submodule ℂ (HardySum d)),
    (∀ i, IsDetBrick φ (Qs i)) ∧ Q = ⨅ i : Fin n, Qs i

/-- A *determinantal space based on $0$*: a finite nonempty intersection of zero-based
determinantal bricks. -/
def IsDetSpaceZero {d : ℕ} (Q : Submodule ℂ (HardySum d)) : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (Qs : Fin n → Submodule ℂ (HardySum d)),
    (∀ i, IsDetBrickZero (Qs i)) ∧ Q = ⨅ i : Fin n, Qs i

theorem isDetBrick_def {d : ℕ} (φ : HInfty) (Q : Submodule ℂ (HardySum d)) :
    IsDetBrick φ Q = ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ d) (B : MatrixHInfty m m) (j : Fin m)
      (J : StrictlyInc m d), Q = (innerRange φ).comap (detOp B j J).toLinearMap := by rfl

theorem isDetBrickZero_def {d : ℕ} (Q : Submodule ℂ (HardySum d)) :
    IsDetBrickZero Q = ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ d) (B : MatrixHInfty m m) (j : Fin m)
      (J : StrictlyInc m d),
      Q = (⊥ : Submodule ℂ TauCeti.HardySpace).comap (detOp B j J).toLinearMap := by rfl

theorem isDetSpace_def {d : ℕ} (φ : HInfty) (Q : Submodule ℂ (HardySum d)) :
    IsDetSpace φ Q = ∃ (n : ℕ) (_ : 1 ≤ n) (Qs : Fin n → Submodule ℂ (HardySum d)),
      (∀ i, IsDetBrick φ (Qs i)) ∧ Q = ⨅ i : Fin n, Qs i := by rfl

theorem isDetSpaceZero_def {d : ℕ} (Q : Submodule ℂ (HardySum d)) :
    IsDetSpaceZero Q = ∃ (n : ℕ) (_ : 1 ≤ n) (Qs : Fin n → Submodule ℂ (HardySum d)),
      (∀ i, IsDetBrickZero (Qs i)) ∧ Q = ⨅ i : Fin n, Qs i := by rfl

/-- The preimage of any closed $S_1$-invariant subspace under $L_{B,j,J}$ is closed and
$S$-invariant. -/
theorem isShiftInvariant_comap_detOp {d m : ℕ} (B : MatrixHInfty m m) (j : Fin m)
    (J : StrictlyInc m d) {V : Submodule ℂ TauCeti.HardySpace}
    (hV_closed : IsClosed (V : Set TauCeti.HardySpace))
    (hV_inv : ∀ f ∈ V, TauCeti.hardyShift f ∈ V) :
    IsShiftInvariant (V.comap (detOp B j J).toLinearMap) := by
  rw [isShiftInvariant_iff]
  refine ⟨hV_closed.preimage (detOp B j J).continuous, fun F hF ↦ ?_⟩
  rw [Submodule.mem_comap] at hF ⊢
  change detOp B j J (shiftOp d F) ∈ V
  have hcomm := congrArg (fun T : HardySum d →L[ℂ] HardySpace ↦ T F) (detOp_comp_shiftOp B j J)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  rw [hcomm]
  exact hV_inv _ hF

/-- **Corollary 3.4** (`Cor:determinantal-space-S`, `arXiv:2411.01933`, inner case): every
determinantal subspace based on an inner function $\varphi$ is closed and $S$-invariant. -/
theorem isShiftInvariant_of_isDetSpace {d : ℕ} {φ : HInfty} (hφ : Complex.IsInnerElement φ)
    {Q : Submodule ℂ (HardySum d)} (hQ : IsDetSpace φ Q) :
    IsShiftInvariant Q := by
  rcases hQ with ⟨n, _, Qs, hQs, rfl⟩
  have hclosed : ∀ i, IsClosed (Qs i : Set (HardySum d)) := fun i ↦ by
    rcases hQs i with ⟨m, _, _, B, j, J, hEq⟩
    rw [hEq]
    exact (isShiftInvariant_iff.mp (isShiftInvariant_comap_detOp B j J (isClosed_innerRange hφ)
      (fun _ hf ↦ hardyShift_mem_innerRange φ hf))).1
  have hinv : ∀ i, ∀ F ∈ Qs i, shiftOp d F ∈ Qs i := fun i ↦ by
    rcases hQs i with ⟨m, _, _, B, j, J, hEq⟩
    rw [hEq]
    exact (isShiftInvariant_iff.mp (isShiftInvariant_comap_detOp B j J (isClosed_innerRange hφ)
      (fun _ hf ↦ hardyShift_mem_innerRange φ hf))).2
  rw [isShiftInvariant_iff]
  refine ⟨?_, fun F hF ↦ ?_⟩
  · have heq : ((⨅ i : Fin n, Qs i : Submodule ℂ (HardySum d)) : Set (HardySum d)) =
        ⋂ i : Fin n, (Qs i : Set (HardySum d)) := by
      ext F; simp
    rw [heq]
    exact isClosed_iInter hclosed
  · rw [Submodule.mem_iInf] at hF ⊢
    exact fun i ↦ hinv i F (hF i)

/-- **Corollary 3.4** (`Cor:determinantal-space-S`, zero case): every zero-based determinantal
subspace $\mathcal{Q}_0$ is closed and $S$-invariant. -/
theorem isShiftInvariant_of_isDetSpaceZero {d : ℕ} {Q : Submodule ℂ (HardySum d)}
    (hQ : IsDetSpaceZero Q) : IsShiftInvariant Q := by
  rcases hQ with ⟨n, _, Qs, hQs, rfl⟩
  have hbot_cl : IsClosed ((⊥ : Submodule ℂ TauCeti.HardySpace) : Set TauCeti.HardySpace) := by
    change IsClosed ({0} : Set TauCeti.HardySpace); exact isClosed_singleton
  have hbot_inv : ∀ f ∈ (⊥ : Submodule ℂ TauCeti.HardySpace),
      TauCeti.hardyShift f ∈ (⊥ : Submodule ℂ TauCeti.HardySpace) := by
    intro f hf; rw [Submodule.mem_bot] at hf ⊢; rw [hf, map_zero]
  have hclosed : ∀ i, IsClosed (Qs i : Set (HardySum d)) := fun i ↦ by
    rcases hQs i with ⟨m, _, _, B, j, J, hEq⟩
    rw [hEq]
    exact (isShiftInvariant_iff.mp (isShiftInvariant_comap_detOp B j J hbot_cl hbot_inv)).1
  have hinv : ∀ i, ∀ F ∈ Qs i, shiftOp d F ∈ Qs i := fun i ↦ by
    rcases hQs i with ⟨m, _, _, B, j, J, hEq⟩
    rw [hEq]
    exact (isShiftInvariant_iff.mp (isShiftInvariant_comap_detOp B j J hbot_cl hbot_inv)).2
  rw [isShiftInvariant_iff]
  refine ⟨?_, fun F hF ↦ ?_⟩
  · have heq : ((⨅ i : Fin n, Qs i : Submodule ℂ (HardySum d)) : Set (HardySum d)) =
        ⋂ i : Fin n, (Qs i : Set (HardySum d)) := by
      ext F; simp
    rw [heq]
    exact isClosed_iInter hclosed
  · rw [Submodule.mem_iInf] at hF ⊢
    exact fun i ↦ hinv i F (hF i)

/-- The whole space $\mathbb{H}$ is a determinantal space based on $1$ (when $d \ge 1$). -/
theorem isDetSpace_top_one {d : ℕ} (hd : 1 ≤ d) :
    IsDetSpace (1 : HInfty) (⊤ : Submodule ℂ (HardySum d)) := by
  let B : MatrixHInfty d d := 1
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨1, le_rfl, fun _ ↦ (innerRange (1 : HInfty)).comap (detOpFull B j₀).toLinearMap,
    fun _ ↦ ⟨d, hd, le_rfl, B, j₀, strictlyIncRefl d, rfl⟩, ?_⟩
  have htop : innerRange (1 : HInfty) = ⊤ :=
    (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
  ext F
  simp [htop]

/-! ### 3. Inner gcd $\phi_A$, reduced matrix $\hat A$, and $\mathcal{N}_A$ (Defs. 3.5–3.7) -/

/-- The inner greatest common divisor $\phi_A$ of the nonzero entries of $A \in \mathcal{M}_\infty
(d \times d)$, defaulting to `1` when $A = 0$ (Definition 3.5). -/
def matrixInnerGcd {d : ℕ} (A : MatrixHInfty d d) : HInfty :=
  by
    classical
    exact if A = 0 then 1 else
      innerGcd (fun p : {p : Fin d × Fin d // A p.1 p.2 ≠ 0} ↦
        innerPart (hInftyToHardy (A p.1.1 p.1.2)))

/-- For nonzero $A$, `matrixInnerGcd A` is the inner gcd of $\{I(a_{jk}) : a_{jk} \neq 0\}$. -/
theorem isInnerGcd_matrixInnerGcd {d : ℕ} {A : MatrixHInfty d d} (hA : A ≠ 0) :
    IsInnerGcd (fun p : {p : Fin d × Fin d // A p.1 p.2 ≠ 0} ↦
      innerPart (hInftyToHardy (A p.1.1 p.1.2))) (matrixInnerGcd A) := by
  have : Nonempty {p : Fin d × Fin d // A p.1 p.2 ≠ 0} := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hA
    exact Matrix.ext fun j k ↦ by
      by_contra hjk
      exact h.false ⟨(j, k), hjk⟩
  dsimp only [matrixInnerGcd]
  simp only [hA, ↓reduceIte]
  exact isInnerGcd_innerGcd fun p ↦ isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp p.2)

/-- `matrixInnerGcd A` is always an inner function. -/
theorem isInnerElement_matrixInnerGcd {d : ℕ} (A : MatrixHInfty d d) :
    Complex.IsInnerElement (matrixInnerGcd A) := by
  by_cases hA : A = 0
  · dsimp only [matrixInnerGcd]
    simp only [hA, ↓reduceIte]
    exact isInnerElement_one
  · exact (isInnerGcd_iff.mp (isInnerGcd_matrixInnerGcd hA)).1

private lemma exists_reduced_entry {d : ℕ} (A : MatrixHInfty d d) (j k : Fin d) :
    ∃ q : HInfty, A j k = matrixInnerGcd A * q := by
  by_cases hjk : A j k = 0
  · exact ⟨0, by rw [hjk, mul_zero]⟩
  · have hA : A ≠ 0 := fun h0 ↦ hjk (by rw [h0]; rfl)
    have hgcd := isInnerGcd_iff.mp (isInnerGcd_matrixInnerGcd hA)
    have hdvd : InnerDivides (matrixInnerGcd A) (innerPart (hInftyToHardy (A j k))) :=
      hgcd.2.1 ⟨(j, k), hjk⟩
    have hmem : hInftyToHardy (A j k) ∈ innerRange (matrixInnerGcd A) :=
      (innerDivides_innerPart_iff (mt hInftyToHardy_eq_zero_iff.mp hjk) hgcd.1).mp hdvd
    exact exists_hInfty_eq_mul_of_mem_innerRange hgcd.1 hmem

/-- The *reduced matrix* $\hat A = (\hat a_{jk}) \in \mathcal{M}_\infty(d \times d)$ with
$a_{jk} = \phi_A \hat a_{jk}$ (Definition 3.6). -/
def reducedMatrix {d : ℕ} (A : MatrixHInfty d d) : MatrixHInfty d d :=
  fun j k ↦ (exists_reduced_entry A j k).choose

/-- Entrywise factorization $a_{jk} = \phi_A \hat a_{jk}$. -/
theorem matrix_eq_matrixInnerGcd_mul_reducedMatrix {d : ℕ} (A : MatrixHInfty d d) (j k : Fin d) :
    A j k = matrixInnerGcd A * reducedMatrix A j k :=
  (exists_reduced_entry A j k).choose_spec

/-- Determinant scaling: $\det A = \phi_A^d \det \hat A$. -/
theorem det_eq_matrixInnerGcd_pow_mul_det_reducedMatrix {d : ℕ} (A : MatrixHInfty d d) :
    A.det = (matrixInnerGcd A) ^ d * (reducedMatrix A).det := by
  have hsmul : A = matrixInnerGcd A • reducedMatrix A :=
    Matrix.ext fun j k ↦ matrix_eq_matrixInnerGcd_mul_reducedMatrix A j k
  conv_lhs => rw [hsmul]
  rw [Matrix.det_smul, Fintype.card_fin]

/-- Every power of an inner function is nonzero in $H^\infty(\mathbb{D})$. -/
theorem inner_pow_ne_zero {φ : HInfty} (hφ : Complex.IsInnerElement φ) (n : ℕ) :
    φ ^ n ≠ 0 := by
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hnorm := norm_analyticToeplitz_apply_of_isInner hφ (TauCeti.hardyBasis 0)
    rw [h0, analyticToeplitz_zero, zero_apply, norm_zero,
      TauCeti.hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  induction n with
  | zero =>
    intro h0
    have := congrArg (fun g : HInfty ↦ Complex.evalHInftyDisc g 0) h0
    rw [pow_zero, Complex.evalHInftyDisc_one_of_mem (mem_ball_self zero_lt_one),
      Complex.evalHInftyDisc_zero] at this
    exact one_ne_zero this
  | succ m ih =>
    rw [pow_succ, ne_eq, mul_eq_zero_iff_hInfty]; push Not; exact ⟨ih, hφ_ne⟩

/-- $\det A \neq 0 \iff \det \hat A \neq 0$. -/
theorem det_reducedMatrix_ne_zero_iff {d : ℕ} {A : MatrixHInfty d d} :
    (reducedMatrix A).det ≠ 0 ↔ A.det ≠ 0 := by
  conv_rhs => rw [det_eq_matrixInnerGcd_pow_mul_det_reducedMatrix A]
  rw [ne_eq, ne_eq, mul_eq_zero_iff_hInfty]
  simp [inner_pow_ne_zero (isInnerElement_matrixInnerGcd A) d]

/-- The inner factor $\varphi_A := I(\det \hat A)$ when $\det A \not\equiv 0$ (Subsection 3.1). -/
def detInnerPart {d : ℕ} (A : MatrixHInfty d d) : HInfty :=
  innerPart (hInftyToHardy (reducedMatrix A).det)

theorem detInnerPart_def {d : ℕ} (A : MatrixHInfty d d) :
    detInnerPart A = innerPart (hInftyToHardy (reducedMatrix A).det) := by rfl

theorem isInnerElement_detInnerPart {d : ℕ} {A : MatrixHInfty d d} (hdet : A.det ≠ 0) :
    Complex.IsInnerElement (detInnerPart A) :=
  isInnerElement_innerPart
    (mt hInftyToHardy_eq_zero_iff.mp (det_reducedMatrix_ne_zero_iff.mpr hdet))

/-- The closed $S$-invariant space $\mathcal{N}_A = \phi_A \bigcap_{j=1}^d L_{\hat A, j}^{-1}
(\varphi_A H^2(\mathbb{D}))$ associated to $A$ when $\det A \not\equiv 0$ (Definition 3.7). -/
def subspaceNA {d : ℕ} (A : MatrixHInfty d d) : Submodule ℂ (HardySum d) :=
  (⨅ j : Fin d, (innerRange (detInnerPart A)).comap (detOpFull (reducedMatrix A) j).toLinearMap).map
    (mulOp d (matrixInnerGcd A)).toLinearMap

theorem subspaceNA_def {d : ℕ} (A : MatrixHInfty d d) :
    subspaceNA A = (⨅ j : Fin d,
      (innerRange (detInnerPart A)).comap (detOpFull (reducedMatrix A) j).toLinearMap).map
        (mulOp d (matrixInnerGcd A)).toLinearMap := by rfl

/-- The unscaled determinantal intersection $\mathcal{Q}_{\varphi_A}$ inside $\mathcal{N}_A$ is a
determinantal space based on $\varphi_A$ (for $d \ge 1$). -/
theorem isDetSpace_subspaceNA_unscaled {d : ℕ} (hd : 1 ≤ d) (A : MatrixHInfty d d) :
    IsDetSpace (detInnerPart A)
      (⨅ j : Fin d,
        (innerRange (detInnerPart A)).comap (detOpFull (reducedMatrix A) j).toLinearMap) :=
  ⟨d, hd, fun j ↦ (innerRange (detInnerPart A)).comap (detOpFull (reducedMatrix A) j).toLinearMap,
    fun j ↦ ⟨d, hd, le_rfl, reducedMatrix A, j, strictlyIncRefl d, rfl⟩, rfl⟩

/-- $\mathcal{N}_A$ is closed and $S$-invariant whenever $\det A \not\equiv 0$ ($d \ge 1$). -/
theorem isShiftInvariant_subspaceNA {d : ℕ} (hd : 1 ≤ d) {A : MatrixHInfty d d}
    (hdet : A.det ≠ 0) : IsShiftInvariant (subspaceNA A) := by
  rw [subspaceNA_def]
  exact (isShiftInvariant_of_isDetSpace (isInnerElement_detInnerPart hdet)
    (isDetSpace_subspaceNA_unscaled hd A)).map_mulOp_of_isInner (isInnerElement_matrixInnerGcd A)

end Papers.arxiv_2411_01933

end
end
