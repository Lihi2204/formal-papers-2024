module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.LimitedMemoryBFGS
public import Papers.arxiv_2409_16971.VarianceReduction

import PaperLib.Analysis.Matrix.Loewner.Kantorovich

/-!
# Single-Loop Stochastic Proximal Quasi-Newton Algorithms and Spectral Bounds (arXiv:2409.16971)

Section 3 (`\label{sec: design}`, Algorithms `\label{algo: spbfgs}` and `\label{algo: plsvrg}`)
and Section 4.1 Lemma `\label{lemma: bounded hessian}` from Song, Wang, Yuan, and Yue, *A
Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth Convex Optimization*
(`arXiv:2409.16971v3`, bundled source `arxiv.tex`).

## Main declarations

* `Papers.arxiv_2409_16971.lsvrgGrad`, `lsvrgBatchGrad`, `lsvrgBatchGrad_singleton`,
  `spbfgsLyapunov`, `spbfgsLyapunov_nonneg`.
* `Papers.arxiv_2409_16971.plsvrgStep`, `plsvrgIter`, `plsvrgIter_x_eq_proximalMap`,
  `SpbfgsState`, `spbfgsLbfgsState`, `spbfgsStep`, `spbfgsStep_B_pairs_of_dvd`, `spbfgsIter`,
  `spbfgsIter_B_eq_one_of_lt`, `spbfgsIter_B_const_of_not_dvd`, `spbfgsIter_blockSum_eq`,
  `spbfgsIter_xBarPrev_of_dvd`, `spbfgsIter_pairs_length_le`,
  `spbfgsIter_eq_plsvrgIter_of_B_eq_one`, `spbfgsIter_zero_mem_eq_plsvrgIter`.
* `Papers.arxiv_2409_16971.exists_loewner_bounds_lbfgsCompact`,
  `exists_loewner_bounds_lbfgsCompact_with_one`, `spbfgsIter_B_loewner_bounds`.

## Source correspondence (`arxiv.tex`)

* Section 3 (`\label{sec: design}`), `\eqref{eq: vr gradient}`, `\eqref{s5}`,
  `\eqref{eq:update_w}`, `\eqref{eq: lyapunov}`, Algorithm `\label{algo: spbfgs}`, Algorithm
  `\label{algo: plsvrg}`: `lsvrgGrad`, `lsvrgBatchGrad`, `spbfgsLyapunov`, `plsvrgStep`,
  `plsvrgIter`, `SpbfgsState`, `spbfgsLbfgsState`, `spbfgsStep`, `spbfgsIter`.
* Section 4.1 (`\label{se:con_alg1}`), Lemma `\label{lemma: bounded hessian}`:
  `exists_loewner_bounds_lbfgsCompact`, `exists_loewner_bounds_lbfgsCompact_with_one`,
  `spbfgsIter_B_loewner_bounds`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Finset InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### 1. L-SVRG Gradients, Lyapunov Functional, and Algorithms 1 & 2 -/

section Algorithms

variable {n : ℕ} {ι : Type*}

/-- Single-sample L-SVRG stochastic gradient estimator `g_i(x) - g_i(w) + ∇f(w)`. -/
def lsvrgGrad (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n)
    (x w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  g_comp i x - g_comp i w + avgGrad g_comp w

theorem lsvrgGrad_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n)
    (x w : EuclideanSpace ℝ ι) :
    lsvrgGrad g_comp i x w = g_comp i x - g_comp i w + avgGrad g_comp w := rfl

/-- Mini-batch L-SVRG stochastic gradient estimator `g_B(x) - g_B(w) + ∇f(w)`. -/
def lsvrgBatchGrad (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (B : Finset (Fin n)) (x w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  subsampleGrad g_comp B x - subsampleGrad g_comp B w + avgGrad g_comp w

theorem lsvrgBatchGrad_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (B : Finset (Fin n)) (x w : EuclideanSpace ℝ ι) :
    lsvrgBatchGrad g_comp B x w =
      subsampleGrad g_comp B x - subsampleGrad g_comp B w + avgGrad g_comp w := rfl

@[simp, grind =] theorem lsvrgBatchGrad_singleton
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n)
    (x w : EuclideanSpace ℝ ι) : lsvrgBatchGrad g_comp {i} x w = lsvrgGrad g_comp i x w := by
  simp [lsvrgBatchGrad_def, lsvrgGrad_def]

variable [Fintype ι] [DecidableEq ι]

/-- Lyapunov functional `φ(B, x, w) = ‖x - xStar‖_B² + A η² (F(w) - F*) + 2 η (F(x) - F*)`. -/
def spbfgsLyapunov (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (xStar : EuclideanSpace ℝ ι) (A η : ℝ) (B : Matrix ι ι ℝ)
    (x w : EuclideanSpace ℝ ι) : ℝ :=
  vrLyapunov (avgObj f_comp) h xStar A η B x
    ((compositeObj (avgObj f_comp) h w).toReal - (compositeObj (avgObj f_comp) h xStar).toReal)

theorem spbfgsLyapunov_def (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (h : EuclideanSpace ℝ ι → EReal) (xStar : EuclideanSpace ℝ ι) (A η : ℝ) (B : Matrix ι ι ℝ)
    (x w : EuclideanSpace ℝ ι) :
    spbfgsLyapunov f_comp h xStar A η B x w =
      vrLyapunov (avgObj f_comp) h xStar A η B x
        ((compositeObj (avgObj f_comp) h w).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal) := rfl

/-- Nonnegativity of `spbfgsLyapunov` on the effective domain of a proper `h` minimized at `xStar`
whenever `0 ≤ A` and `0 ≤ η`. -/
theorem spbfgsLyapunov_nonneg {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (B : Matrix ι ι ℝ)
    {x w : EuclideanSpace ℝ ι} (hx : h x ≠ ⊤) (hw : h w ≠ ⊤) :
    0 ≤ spbfgsLyapunov f_comp h xStar A η B x w :=
  vrLyapunov_nonneg hh_prop hmin hA hη B hx (compositeObj_toReal_sub_nonneg hh_prop hmin hw)

/-- One iteration of Proximal Loopless SVRG (identity metric). -/
def plsvrgStep (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (idx : Fin n) (refresh : Bool)
    (xw : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (scaledProx (1 : Matrix ι ι ℝ) η h (xw.1 - η • lsvrgGrad g_comp idx xw.1 xw.2),
    if refresh then xw.1 else xw.2)

theorem plsvrgStep_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (idx : Fin n) (refresh : Bool)
    (xw : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    plsvrgStep g_comp h η idx refresh xw =
      (scaledProx (1 : Matrix ι ι ℝ) η h (xw.1 - η • lsvrgGrad g_comp idx xw.1 xw.2),
        if refresh then xw.1 else xw.2) := rfl

/-- Constructive Proximal Loopless SVRG trajectory `(x_k, w_k)` initialized at `x_0 = w_0 = x₀`. -/
def plsvrgIter {Ω : Type*} (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) :
    ℕ → Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _ => (x₀, x₀)
  | k + 1, ω => plsvrgStep g_comp h η (idx k ω) (refresh k ω)
      (plsvrgIter g_comp h η x₀ idx refresh k ω)

@[simp, grind =] theorem plsvrgIter_zero {Ω : Type*}
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → EReal)
    (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (ω : Ω) :
    plsvrgIter g_comp h η x₀ idx refresh 0 ω = (x₀, x₀) := rfl

theorem plsvrgIter_succ {Ω : Type*} (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    plsvrgIter g_comp h η x₀ idx refresh (k + 1) ω =
      plsvrgStep g_comp h η (idx k ω) (refresh k ω)
        (plsvrgIter g_comp h η x₀ idx refresh k ω) := rfl

/-- The `x`-update of `plsvrgIter` coincides with `TauCeti.proximalMap h η.toNNReal`. -/
theorem plsvrgIter_x_eq_proximalMap {Ω : Type*}
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {η : ℝ} (hη : 0 < η) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    (plsvrgIter g_comp h η x₀ idx refresh (k + 1) ω).1 =
      TauCeti.proximalMap h η.toNNReal
        ((plsvrgIter g_comp h η x₀ idx refresh k ω).1 -
          η • lsvrgGrad g_comp (idx k ω)
            (plsvrgIter g_comp h η x₀ idx refresh k ω).1
            (plsvrgIter g_comp h η x₀ idx refresh k ω).2) := by
  rw [plsvrgIter_succ, plsvrgStep_def]; exact scaledProx_one_eq_proximalMap hh_prop hh_conv hη _

/-- State of the single-loop stochastic proximal L-BFGS recurrence. -/
@[ext]
structure SpbfgsState (ι : Type*) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ ι
  /-- Current L-SVRG reference point `w_k`. -/
  w : EuclideanSpace ℝ ι
  /-- Current quasi-Newton Hessian approximation `B_k`. -/
  B : Matrix ι ι ℝ
  /-- Previous `r`-block iterate average `x̄^{t-1}` (initialized to `0`). -/
  xBarPrev : EuclideanSpace ℝ ι
  /-- Partial sum of iterates in the current `r`-block. -/
  blockSum : EuclideanSpace ℝ ι
  /-- FIFO buffer of at most `l` recent L-BFGS correction pairs `(s_j, y_j)`. -/
  pairs : List ((ι → ℝ) × (ι → ℝ))

/-- L-BFGS curvature-buffer and compact Hessian update: appends `(sNew, yNew)` retaining at most `l`
latest pairs and forms `Optimization.lbfgsCompact σ₀ s y` whenever `sNew ≠ 0` and `0 < l`,
otherwise preserving `(B, pairs)`. -/
def spbfgsLbfgsState (l : ℕ) (B : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (sNew yNew : ι → ℝ) : Matrix ι ι ℝ × List ((ι → ℝ) × (ι → ℝ)) :=
  if h : sNew ≠ 0 ∧ 0 < l then
    let appended := pairs ++ [(sNew, yNew)]
    let nextPairs := appended.drop (appended.length - l)
    have hlen : 0 < nextPairs.length := by
      simp only [nextPairs, appended, List.length_drop, List.length_append, List.length_singleton]
      omega
    let s : Fin nextPairs.length → (ι → ℝ) := fun j ↦ (nextPairs[j.1]'j.2).1
    let y : Fin nextPairs.length → (ι → ℝ) := fun j ↦ (nextPairs[j.1]'j.2).2
    let last : Fin nextPairs.length := ⟨nextPairs.length - 1, Nat.sub_lt hlen zero_lt_one⟩
    (Optimization.lbfgsCompact (Optimization.lbfgsInitScale (s last) (y last)) s y, nextPairs)
  else (B, pairs)

theorem spbfgsLbfgsState_def (l : ℕ) (B : Matrix ι ι ℝ) (pairs : List ((ι → ℝ) × (ι → ℝ)))
    (sNew yNew : ι → ℝ) :
    spbfgsLbfgsState l B pairs sNew yNew =
      if h : sNew ≠ 0 ∧ 0 < l then
        let appended := pairs ++ [(sNew, yNew)]
        let nextPairs := appended.drop (appended.length - l)
        have hlen : 0 < nextPairs.length := by
          simp only [nextPairs, appended, List.length_drop, List.length_append,
            List.length_singleton]
          omega
        let s : Fin nextPairs.length → (ι → ℝ) := fun j ↦ (nextPairs[j.1]'j.2).1
        let y : Fin nextPairs.length → (ι → ℝ) := fun j ↦ (nextPairs[j.1]'j.2).2
        let last : Fin nextPairs.length := ⟨nextPairs.length - 1, Nat.sub_lt hlen zero_lt_one⟩
        (Optimization.lbfgsCompact (Optimization.lbfgsInitScale (s last) (y last)) s y, nextPairs)
      else (B, pairs) := rfl

/-- The correction-pair buffer returned by `spbfgsLbfgsState` has length at most `l`. -/
theorem spbfgsLbfgsState_pairs_length_le (l : ℕ) (B : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (sNew yNew : ι → ℝ) (hplen : pairs.length ≤ l) :
    (spbfgsLbfgsState l B pairs sNew yNew).2.length ≤ l := by
  dsimp only [spbfgsLbfgsState]; split_ifs with h
  · simp only [List.length_drop, List.length_append, List.length_singleton]; omega
  · exact hplen

@[simp, grind =] theorem spbfgsLbfgsState_zero_mem (B : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (sNew yNew : ι → ℝ) :
    spbfgsLbfgsState 0 B pairs sNew yNew = (B, pairs) := by simp [spbfgsLbfgsState]

@[simp, grind =] theorem spbfgsLbfgsState_zero_step (l : ℕ) (B : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (yNew : ι → ℝ) :
    spbfgsLbfgsState l B pairs 0 yNew = (B, pairs) := by simp [spbfgsLbfgsState]

/-- One iteration of the single-loop stochastic proximal L-BFGS method. -/
def spbfgsStep (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (r l k : ℕ) (idx : Fin n) (refresh : Bool)
    (S : Finset (Fin n)) (st : SpbfgsState ι) : SpbfgsState ι :=
  let xNext := scaledProx st.B η h
    (st.x - η • st.B⁻¹.toEuclideanLin (lsvrgGrad g_comp idx st.x st.w))
  let wNext := if refresh then st.x else st.w
  let sumNext := st.blockSum + xNext
  if 0 < r ∧ r ∣ k + 1 then
    let xBarNew : EuclideanSpace ℝ ι := (r : ℝ)⁻¹ • sumNext
    let sNew : ι → ℝ := (xBarNew - st.xBarPrev).ofLp
    let yNew : ι → ℝ := Optimization.hessianMatrix (subsampleObj f_comp S) xBarNew *ᵥ sNew
    let updated := spbfgsLbfgsState l st.B st.pairs sNew yNew
    { x := xNext, w := wNext, B := updated.1, xBarPrev := xBarNew, blockSum := 0,
      pairs := updated.2 }
  else
    { x := xNext, w := wNext, B := st.B, xBarPrev := st.xBarPrev, blockSum := sumNext,
      pairs := st.pairs }

/-- Defining formula for `spbfgsStep`. -/
theorem spbfgsStep_def (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (r l k : ℕ) (idx : Fin n) (refresh : Bool)
    (S : Finset (Fin n)) (st : SpbfgsState ι) :
    spbfgsStep f_comp g_comp h η r l k idx refresh S st =
      let xNext := scaledProx st.B η h
        (st.x - η • st.B⁻¹.toEuclideanLin (lsvrgGrad g_comp idx st.x st.w))
      let wNext := if refresh then st.x else st.w
      let sumNext := st.blockSum + xNext
      if 0 < r ∧ r ∣ k + 1 then
        let xBarNew : EuclideanSpace ℝ ι := (r : ℝ)⁻¹ • sumNext
        let sNew : ι → ℝ := (xBarNew - st.xBarPrev).ofLp
        let yNew : ι → ℝ := Optimization.hessianMatrix (subsampleObj f_comp S) xBarNew *ᵥ sNew
        let updated := spbfgsLbfgsState l st.B st.pairs sNew yNew
        { x := xNext, w := wNext, B := updated.1, xBarPrev := xBarNew, blockSum := 0,
          pairs := updated.2 }
      else
        { x := xNext, w := wNext, B := st.B, xBarPrev := st.xBarPrev, blockSum := sumNext,
          pairs := st.pairs } := rfl

/-- Characterization of the updated Hessian matrix and curvature-pair buffer of `spbfgsStep` on
Hessian-update steps (`0 < r` and `r ∣ k + 1`). -/
theorem spbfgsStep_B_pairs_of_dvd (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) {r l k : ℕ} (hupd : 0 < r ∧ r ∣ k + 1)
    (idx : Fin n) (refresh : Bool) (S : Finset (Fin n)) (st : SpbfgsState ι) :
    let xNext := scaledProx st.B η h
      (st.x - η • st.B⁻¹.toEuclideanLin (lsvrgGrad g_comp idx st.x st.w))
    let xBarNew : EuclideanSpace ℝ ι := (r : ℝ)⁻¹ • (st.blockSum + xNext)
    let sNew : ι → ℝ := (xBarNew - st.xBarPrev).ofLp
    let yNew : ι → ℝ := Optimization.hessianMatrix (subsampleObj f_comp S) xBarNew *ᵥ sNew
    let res := spbfgsStep f_comp g_comp h η r l k idx refresh S st
    res.B = (spbfgsLbfgsState l st.B st.pairs sNew yNew).1 ∧
      res.pairs = (spbfgsLbfgsState l st.B st.pairs sNew yNew).2 := by
  dsimp only [spbfgsStep]; simp only [hupd, ↓reduceIte, and_self]

/-- Constructive trajectory of the single-loop stochastic proximal L-BFGS method. -/
def spbfgsIter {Ω : Type*} (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (r l : ℕ) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (S : ℕ → Ω → Finset (Fin n)) :
    ℕ → Ω → SpbfgsState ι
  | 0, _ => { x := x₀, w := x₀, B := 1, xBarPrev := 0, blockSum := 0, pairs := [] }
  | k + 1, ω => spbfgsStep f_comp g_comp h η r l k (idx k ω) (refresh k ω)
      (S ((k + 1) / r) ω) (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω)

section SpbfgsIterProps

variable {Ω : Type*} (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
  (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → EReal)
  (η : ℝ) (r l : ℕ) (x₀ : EuclideanSpace ℝ ι)
  (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (S : ℕ → Ω → Finset (Fin n))

@[simp, grind =] theorem spbfgsIter_zero (ω : Ω) :
    spbfgsIter f_comp g_comp h η r l x₀ idx refresh S 0 ω =
      { x := x₀, w := x₀, B := 1, xBarPrev := 0, blockSum := 0, pairs := [] } := rfl

theorem spbfgsIter_succ (k : ℕ) (ω : Ω) :
    spbfgsIter f_comp g_comp h η r l x₀ idx refresh S (k + 1) ω =
      spbfgsStep f_comp g_comp h η r l k (idx k ω) (refresh k ω)
        (S ((k + 1) / r) ω) (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω) := rfl

/-- Primal iterate update equation of `spbfgsIter`. -/
theorem spbfgsIter_x_succ (k : ℕ) (ω : Ω) :
    let st := spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S (k + 1) ω).x =
      scaledProx st.B η h
        (st.x - η • st.B⁻¹.toEuclideanLin (lsvrgGrad g_comp (idx k ω) st.x st.w)) := by
  dsimp only [spbfgsIter_succ, spbfgsStep]; split_ifs <;> rfl

/-- Reference-point update equation of `spbfgsIter`. -/
theorem spbfgsIter_w_succ (k : ℕ) (ω : Ω) :
    let st := spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S (k + 1) ω).w =
      if refresh k ω then st.x else st.w := by
  dsimp only [spbfgsIter_succ, spbfgsStep]; split_ifs <;> rfl

/-- On every non-update step (`¬(r ∣ k + 1)`), `spbfgsIter` keeps the Hessian matrix `B` constant.
-/
theorem spbfgsIter_B_const_of_not_dvd {k : ℕ} (hk : ¬(r ∣ k + 1)) (ω : Ω) :
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S (k + 1) ω).B =
      (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).B := by
  rw [spbfgsIter_succ, spbfgsStep]; simp [hk]

/-- Throughout the initial stage (`k < r`), `spbfgsIter` uses the identity metric `B_k = 1`. -/
theorem spbfgsIter_B_eq_one_of_lt {k : ℕ} (hk : k < r) (ω : Ω) :
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).B = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spbfgsIter_B_const_of_not_dvd _ _ _ _ _ _ _ _ _ _
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk), ih (Nat.lt_of_succ_lt hk)]

/-- The correction-pair buffer length of `spbfgsIter` never exceeds the memory cap `l`. -/
theorem spbfgsIter_pairs_length_le (k : ℕ) (ω : Ω) :
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).pairs.length ≤ l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spbfgsIter_succ]
    by_cases hupd : 0 < r ∧ r ∣ k + 1
    · rw [(spbfgsStep_B_pairs_of_dvd _ _ _ _ hupd _ _ _ _).2]
      exact spbfgsLbfgsState_pairs_length_le _ _ _ _ _ ih
    · dsimp only [spbfgsStep]; simp only [hupd, ↓reduceIte]; exact ih

/-- Running block-sum invariant of `spbfgsIter`. -/
theorem spbfgsIter_blockSum_eq (hr : 0 < r) (k : ℕ) (ω : Ω) :
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).blockSum =
      ∑ j ∈ Finset.Icc (k - k % r + 1) k,
        (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω).x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [spbfgsIter_succ, spbfgsStep]
    by_cases hd : r ∣ k + 1
    · have hmod : (k + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hr, hd, and_self, ↓reduceIte, hmod, tsub_zero]
      symm; exact Finset.sum_eq_zero fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega
    · simp only [hd, and_false, ↓reduceIte]
      have hlt : k % r + 1 < r := by
        have h1 := Nat.mod_lt k hr
        by_contra hge
        have hdm := Nat.div_add_mod k r
        have hma := Nat.mul_add_one r (k / r)
        exact hd ⟨k / r + 1, by omega⟩
      have hmod : (k + 1) % r = k % r + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mod_eq_of_lt hlt]
      have hstart : k + 1 - (k + 1) % r + 1 = k - k % r + 1 := by have := Nat.mod_le k r; omega
      rw [hstart, Finset.sum_Icc_succ_top (by omega), ih, spbfgsIter_x_succ]

/-- At every Hessian-update index `k + 1` divisible by `r > 0`, `xBarPrev` equals the exact
`r`-iterate block average `r⁻¹ • ∑_{j = k + 1 - r + 1}^{k + 1} x_j`. -/
theorem spbfgsIter_xBarPrev_of_dvd (hr : 0 < r) {k : ℕ} (hd : r ∣ k + 1) (ω : Ω) :
    (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S (k + 1) ω).xBarPrev =
      (r : ℝ)⁻¹ • ∑ j ∈ Finset.Icc (k + 1 - r + 1) (k + 1),
        (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω).x := by
  have hkr : r ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hd
  have hmod : k % r = r - 1 := by
    obtain ⟨q, hq⟩ := hd; have hq_pos : 0 < q := by nlinarith
    have hk : k = r * (q - 1) + (r - 1) := by
      have : r * (q - 1) + r = r * q := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
      omega
    rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsum := spbfgsIter_blockSum_eq f_comp g_comp h η r l x₀ idx refresh S hr k ω
  rw [show k - k % r + 1 = k + 1 - r + 1 by omega] at hsum
  rw [spbfgsIter_succ, spbfgsStep]; simp only [hr, hd, and_self, ↓reduceIte]
  rw [hsum, ← spbfgsIter_x_succ f_comp g_comp h η r l x₀ idx refresh S k ω,
    Finset.sum_Icc_succ_top (by omega)]

/-- Whenever `B_j = 1` for all `j < k`, `(x_k, w_k)` of `spbfgsIter` agrees with `plsvrgIter`. -/
theorem spbfgsIter_eq_plsvrgIter_of_B_eq_one (k : ℕ) (ω : Ω)
    (hB : ∀ j < k, (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω).B = 1) :
    ((spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).x,
      (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).w) =
      plsvrgIter g_comp h η x₀ idx refresh k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)
    have hBk := hB k (Nat.lt_succ_self k)
    have hx : (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).x =
        (plsvrgIter g_comp h η x₀ idx refresh k ω).1 := congrArg Prod.fst ih'
    have hw : (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).w =
        (plsvrgIter g_comp h η x₀ idx refresh k ω).2 := congrArg Prod.snd ih'
    ext1
    · rw [spbfgsIter_x_succ, plsvrgIter_succ, plsvrgStep_def, hBk, hx, hw]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    · rw [spbfgsIter_w_succ, plsvrgIter_succ, plsvrgStep_def, hx, hw]

end SpbfgsIterProps

/-- Zero-memory specialization (`l = 0`): `spbfgsIter` keeps `B_k = 1` for all `k` and reduces
identically to `plsvrgIter`. -/
theorem spbfgsIter_zero_mem_eq_plsvrgIter {Ω : Type*}
    (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (r : ℕ) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (S : ℕ → Ω → Finset (Fin n))
    (k : ℕ) (ω : Ω) :
    (spbfgsIter f_comp g_comp h η r 0 x₀ idx refresh S k ω).B = 1 ∧
      ((spbfgsIter f_comp g_comp h η r 0 x₀ idx refresh S k ω).x,
        (spbfgsIter f_comp g_comp h η r 0 x₀ idx refresh S k ω).w) =
        plsvrgIter g_comp h η x₀ idx refresh k ω := by
  have hB : ∀ j, (spbfgsIter f_comp g_comp h η r 0 x₀ idx refresh S j ω).B = 1 := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [spbfgsIter_succ]
      by_cases hupd : 0 < r ∧ r ∣ j + 1
      · rw [(spbfgsStep_B_pairs_of_dvd _ _ _ _ hupd _ _ _ _).1, spbfgsLbfgsState_zero_mem]; exact ih
      · dsimp only [spbfgsStep]; simp only [hupd, ↓reduceIte]; exact ih
  exact ⟨hB k, spbfgsIter_eq_plsvrgIter_of_B_eq_one _ _ _ _ _ _ _ _ _ _ k ω fun j _ ↦ hB j⟩

end Algorithms

/-! ### 2. Uniform Spectral Bounds for Compact L-BFGS Hessian Approximations -/

section BoundedHessian

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma smul_one_le_smul_one {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix ι ι ℝ) ≤ b • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.2 hab)

/-- Uniform spectral bounds for compact L-BFGS matrices built from subsampled Hessian-vector
products under `HasBoundedSubsampleHessian`: for any memory cap `l`, there exist `0 < m₁ ≤ m₂`
such that every compact L-BFGS matrix with `1 ≤ m ≤ l` correction pairs satisfies
`m₁ • 1 ≤ B ≤ m₂ • 1`. -/
theorem exists_loewner_bounds_lbfgsCompact {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L) (l : ℕ) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ ≤ m₂ ∧
      ∀ (m : ℕ) (hm1 : 1 ≤ m), m ≤ l → ∀ (s : Fin m → (ι → ℝ)),
        (∀ j, s j ≠ 0) → ∀ (S : Fin m → Finset (Fin n)), (∀ j, (S j).Nonempty) →
        ∀ (xBar : Fin m → EuclideanSpace ℝ ι),
        let y : Fin m → (ι → ℝ) := fun j ↦
          Optimization.hessianMatrix (subsampleObj f_comp (S j)) (xBar j) *ᵥ s j
        let σ₀ : ℝ :=
          Optimization.lbfgsInitScale (s ⟨m - 1, by omega⟩) (y ⟨m - 1, by omega⟩)
        let B : Matrix ι ι ℝ := Optimization.lbfgsCompact σ₀ s y
        m₁ • (1 : Matrix ι ι ℝ) ≤ B ∧ B ≤ m₂ • (1 : Matrix ι ι ℝ) := by
  by_cases hne : Nonempty ι
  · let m₂ : ℝ := ((Fintype.card ι : ℝ) + l) * L
    let m₁_raw : ℝ := μ ^ (Fintype.card ι + l) / m₂ ^ (Fintype.card ι + l - 1)
    let m₁ : ℝ := min m₁_raw m₂
    have hm₂_pos : 0 < m₂ := mul_pos (by have : 0 < Fintype.card ι := Fintype.card_pos; positivity)
      hH.L_pos
    refine ⟨m₁, m₂, lt_min (div_pos (pow_pos hH.mu_pos _) (pow_pos hm₂_pos _)) hm₂_pos,
      min_le_right _ _, fun m hm1 hml s hs S hS xBar ↦ ?_⟩
    dsimp only
    set y : Fin m → (ι → ℝ) := fun j ↦
      Optimization.hessianMatrix (subsampleObj f_comp (S j)) (xBar j) *ᵥ s j
    set last : Fin m := ⟨m - 1, by omega⟩
    have hpd := Matrix.posDef_of_smul_one_le hH.mu_pos (hH.hessian_lower (hS last) (xBar last))
    have hcb := Optimization.curvature_bounds_of_loewner hH.mu_pos hpd.isHermitian.isSymm
      (hH.hessian_lower (hS last) (xBar last)) (hH.hessian_upper (hS last) (xBar last)) (hs last)
    rw [Optimization.lbfgsCompact_eq_lbfgsPrimal (hH.mu_pos.trans_le hcb.2.2.1) hs
      (fun j ↦ hH.dotProduct_mulVec_pos (hS j) (xBar j) (hs j))]
    have hbd := Optimization.lbfgsPrimal_loewner_bounds_of_le hH.mu_pos hH.L_pos hcb.2.2.1 hcb.2.2.2
      hml hs (fun j ↦ (hH.curvature_bounds (hS j) (xBar j) (s j)).1)
      (fun j ↦ (hH.curvature_bounds (hS j) (xBar j) (s j)).2)
    exact ⟨(smul_one_le_smul_one (min_le_left m₁_raw m₂)).trans hbd.2.2.1, hbd.2.2.2⟩
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    refine ⟨1, 1, zero_lt_one, le_rfl, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
    dsimp only; rw [Subsingleton.elim (Optimization.lbfgsCompact _ _ _) (1 : Matrix ι ι ℝ)]; simp

/-- Uniform spectral bounds for compact L-BFGS matrices covering both the initial identity matrix
`1` (`k < r`) and all compact L-BFGS approximations (`k ≥ r`): yields `0 < m₁ ≤ 1 ≤ m₂`. -/
theorem exists_loewner_bounds_lbfgsCompact_with_one {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {μ L : ℝ} (hH : HasBoundedSubsampleHessian f_comp μ L) (l : ℕ) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ ≤ 1 ∧ 1 ≤ m₂ ∧
      (m₁ • (1 : Matrix ι ι ℝ) ≤ 1 ∧ (1 : Matrix ι ι ℝ) ≤ m₂ • 1) ∧
      ∀ (m : ℕ) (hm1 : 1 ≤ m), m ≤ l → ∀ (s : Fin m → (ι → ℝ)),
        (∀ j, s j ≠ 0) → ∀ (S : Fin m → Finset (Fin n)), (∀ j, (S j).Nonempty) →
        ∀ (xBar : Fin m → EuclideanSpace ℝ ι),
        let y : Fin m → (ι → ℝ) := fun j ↦
          Optimization.hessianMatrix (subsampleObj f_comp (S j)) (xBar j) *ᵥ s j
        let σ₀ : ℝ :=
          Optimization.lbfgsInitScale (s ⟨m - 1, by omega⟩) (y ⟨m - 1, by omega⟩)
        let B : Matrix ι ι ℝ := Optimization.lbfgsCompact σ₀ s y
        m₁ • (1 : Matrix ι ι ℝ) ≤ B ∧ B ≤ m₂ • (1 : Matrix ι ι ℝ) := by
  obtain ⟨m₁, m₂, hm₁, _, hbd⟩ := exists_loewner_bounds_lbfgsCompact hH l
  refine ⟨min m₁ 1, max m₂ 1, lt_min hm₁ zero_lt_one, min_le_right _ _, le_max_right _ _,
    ⟨by simpa only [one_smul] using smul_one_le_smul_one (ι := ι) (min_le_right m₁ 1),
      by simpa only [one_smul] using smul_one_le_smul_one (ι := ι) (le_max_right m₂ 1)⟩,
    fun m hm1 hml s hs S hS xBar ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd m hm1 hml s hs S hS xBar
  exact ⟨(smul_one_le_smul_one (min_le_left m₁ 1)).trans hlo,
    hhi.trans (smul_one_le_smul_one (le_max_left m₂ 1))⟩

/-- Uniform Loewner bounds along any `spbfgsIter` trajectory (including `k < r` and `k ≥ r`)
under `HasBoundedSubsampleHessian` and nonempty subsamples `S`: the constants `m₁, m₂` depend only
on `μ, L`, the dimension, and the memory size `l` (independent of `η, r, x₀`, and the iterates). -/
theorem spbfgsIter_B_loewner_bounds {Ω : Type*} {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L) (l : ℕ) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ ≤ 1 ∧ 1 ≤ m₂ ∧
      ∀ (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (r : ℕ) (x₀ : EuclideanSpace ℝ ι)
        (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) {S : ℕ → Ω → Finset (Fin n)},
        (∀ t ω, (S t ω).Nonempty) →
        ∀ k ω, m₁ • (1 : Matrix ι ι ℝ) ≤ (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).B ∧
          (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω).B ≤ m₂ • (1 : Matrix ι ι ℝ) := by
  classical
  obtain ⟨m₁, m₂, hm₁, hm₁1, h1m₂, h1bd, hbd⟩ := exists_loewner_bounds_lbfgsCompact_with_one hH l
  refine ⟨m₁, m₂, hm₁, hm₁1, h1m₂, fun g_comp h η r x₀ idx refresh S hS k ω ↦ ?_⟩
  let ValidPair : (ι → ℝ) × (ι → ℝ) → Prop := fun p ↦
    p.1 ≠ 0 ∧ ∃ (T : Finset (Fin n)) (xBar : EuclideanSpace ℝ ι),
      T.Nonempty ∧ p.2 = Optimization.hessianMatrix (subsampleObj f_comp T) xBar *ᵥ p.1
  have hinv : ∀ j, (m₁ • (1 : Matrix ι ι ℝ) ≤
      (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω).B ∧
      (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω).B ≤ m₂ • (1 : Matrix ι ι ℝ)) ∧
      (∀ p ∈ (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω).pairs, ValidPair p) := by
    intro j; induction j with
    | zero => exact ⟨h1bd, fun _ hp ↦ nomatch hp⟩
    | succ j ih =>
      have hplen := spbfgsIter_pairs_length_le f_comp g_comp h η r l x₀ idx refresh S j ω
      rw [spbfgsIter_succ]
      by_cases hupd : 0 < r ∧ r ∣ j + 1
      · obtain ⟨hB_eq, hp_eq⟩ := spbfgsStep_B_pairs_of_dvd f_comp g_comp h η hupd (idx j ω)
          (refresh j ω) (S ((j + 1) / r) ω) (spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω)
        rw [hB_eq, hp_eq]
        set st := spbfgsIter f_comp g_comp h η r l x₀ idx refresh S j ω
        set xBarNew : EuclideanSpace ℝ ι := (r : ℝ)⁻¹ • (st.blockSum +
          scaledProx st.B η h (st.x - η • st.B⁻¹.toEuclideanLin
            (lsvrgGrad g_comp (idx j ω) st.x st.w)))
        set sNew : ι → ℝ := (xBarNew - st.xBarPrev).ofLp
        set yNew : ι → ℝ :=
          Optimization.hessianMatrix (subsampleObj f_comp (S ((j + 1) / r) ω)) xBarNew *ᵥ sNew
        dsimp only [spbfgsLbfgsState]
        split_ifs with hs
        · set nextPairs :=
            (st.pairs ++ [(sNew, yNew)]).drop ((st.pairs ++ [(sNew, yNew)]).length - l)
          have hmem : ∀ p ∈ nextPairs, ValidPair p := fun p hp ↦ by
            have hp' := List.mem_of_mem_drop hp
            rw [List.mem_append, List.mem_singleton] at hp'
            exact hp'.elim (ih.2 p) fun hEq ↦ hEq ▸ ⟨hs.1, S ((j + 1) / r) ω, xBarNew, hS _ ω, rfl⟩
          have hlen_pos : 1 ≤ nextPairs.length := by
            simp only [nextPairs, List.length_drop, List.length_append, List.length_singleton]
            omega
          have hlen_le : nextPairs.length ≤ l := by
            simp only [nextPairs, List.length_drop, List.length_append, List.length_singleton]
            omega
          have hvp (i : Fin nextPairs.length) : ValidPair (nextPairs[i.1]'i.2) :=
            hmem _ (List.getElem_mem i.2)
          let Tfn : Fin nextPairs.length → Finset (Fin n) := fun i ↦ (hvp i).2.choose
          let xfn : Fin nextPairs.length → EuclideanSpace ℝ ι :=
            fun i ↦ (hvp i).2.choose_spec.choose
          have hBbd := hbd nextPairs.length hlen_pos hlen_le (fun i ↦ (nextPairs[i.1]'i.2).1)
            (fun i ↦ (hvp i).1) Tfn (fun i ↦ (hvp i).2.choose_spec.choose_spec.1) xfn
          have hyEq : (fun i : Fin nextPairs.length ↦ (nextPairs[i.1]'i.2).2) = fun i ↦
              Optimization.hessianMatrix (subsampleObj f_comp (Tfn i)) (xfn i) *ᵥ
                (nextPairs[i.1]'i.2).1 :=
            funext fun i ↦ (hvp i).2.choose_spec.choose_spec.2
          rw [← hyEq] at hBbd; exact ⟨hBbd, hmem⟩
        · exact ih
      · dsimp only [spbfgsStep]; simp only [hupd, ↓reduceIte]; exact ih
  exact (hinv k).1

end BoundedHessian

end Papers.arxiv_2409_16971
