module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Claire Carson, Jakub Hercík, "The
   Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods",
   arXiv:2409.16796, https://arxiv.org/abs/2409.16796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact-Arithmetic Preconditioned HS-CG and Pipe-PR-CG Identities

This module formalizes the exact-arithmetic preconditioned Hestenes–Stiefel conjugate gradient
algorithm (`HS-CG`), the pipelined predict-and-recompute conjugate gradient algorithm
(`Pipe-PR-CG`), their unpreconditioned specialization (`M = 1`), exact-arithmetic recurrence
invariants and gap-vanishing identities, exact equivalence between `Pipe-PR-CG` and `HS-CG`,
mutual `M⁻¹`-orthogonality of residuals and `A`-conjugacy of search directions, and the `μ`-gap
vanishing identity from Sections 2.2, 3.1, 4.1–4.3, and Appendix A of Carson and Hercík
(`arXiv:2409.16796`).

## Main declarations

- `Papers.arxiv_2409_16796.HSCGState`, `Papers.arxiv_2409_16796.hscgInit`,
  `Papers.arxiv_2409_16796.hscgStep`, `Papers.arxiv_2409_16796.hscgRun`.
- `Papers.arxiv_2409_16796.PipePRCGState`, `Papers.arxiv_2409_16796.pipePRCGInit`,
  `Papers.arxiv_2409_16796.pipePRCGStep`, `Papers.arxiv_2409_16796.pipePRCGRun`.
- `Papers.arxiv_2409_16796.pipePRCGRun_one_rTilde_eq_r`,
  `Papers.arxiv_2409_16796.pipePRCGRun_one_sTilde_eq_s`,
  `Papers.arxiv_2409_16796.pipePRCGRun_one_wTilde_eq_w`,
  `Papers.arxiv_2409_16796.pipePRCGRun_one_uTilde_eq_u`,
  `Papers.arxiv_2409_16796.pipePRCGRun_one_phi_eq_sigma`,
  `Papers.arxiv_2409_16796.pipePRCGRun_one_nuPrime_eq`.
- `Papers.arxiv_2409_16796.pipePRCGRun_r_eq_residual`,
  `Papers.arxiv_2409_16796.pipePRCGRun_rTilde_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_s_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_sTilde_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_w_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_wTilde_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_u_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_uTilde_eq`,
  `Papers.arxiv_2409_16796.pipePRCGRun_wPrime_eq_w`,
  `Papers.arxiv_2409_16796.pipePRCGRun_wTildePrime_eq_wTilde`,
  `Papers.arxiv_2409_16796.pipePRCGRun_sigma_eq_phi`,
  `Papers.arxiv_2409_16796.pipePRCGRun_nuPrime_eq_nu`.
- `Papers.arxiv_2409_16796.pipePRCGRun_eq_hscgRun`,
  `Papers.arxiv_2409_16796.hscgRun_orthog`,
  `Papers.arxiv_2409_16796.pipePRCGRun_mu_eq_sigma`,
  `Papers.arxiv_2409_16796.exists_pipePRCG_nontrivial_fin_two`.

## Source correspondence

- Carson & Hercík (`arXiv:2409.16796`), Section 2.2 and
  Appendix A:
  `HSCGState`, `hscgInit`, `hscgStep`, `hscgRun`, `PipePRCGState`, `pipePRCGInit`, `pipePRCGStep`,
  `pipePRCGRun`.
- Section 3.1: unpreconditioned specialization `M = 1`
  (`pipePRCGRun_one_*`).
- Sections 4.1–4.3: exact-arithmetic `ν`-gap, `w`-gap, `w̃`-gap,
  `μ`-gap vanishing and equivalence with `HS-CG` (`pipePRCGRun_nuPrime_eq_nu`,
  `pipePRCGRun_wPrime_eq_w`, `pipePRCGRun_wTildePrime_eq_wTilde`, `pipePRCGRun_eq_hscgRun`,
  `hscgRun_orthog`, `pipePRCGRun_mu_eq_sigma`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2409_16796

/-! ### Preconditioned HS-CG state and recurrence -/

section HSCG

/-- State of preconditioned Hestenes–Stiefel conjugate gradient (`HS-CG`) at iteration `k`. -/
@[ext]
structure HSCGState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k`. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Current preconditioned residual `r̃_k = M⁻¹ r_k`. -/
  rTilde : EuclideanSpace ℝ (Fin n)
  /-- Current search direction `p_k`. -/
  p : EuclideanSpace ℝ (Fin n)
  /-- Current matrix-direction product `s_k = A p_k`. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Preconditioned residual inner product `ν_k = ⟪r̃_k, r_k⟫`. -/
  ν : ℝ
  /-- Search-direction `A`-norm squared `μ_k = ⟪p_k, s_k⟫`. -/
  μ : ℝ
  /-- Step size `α_k = ν_k / μ_k`. -/
  α : ℝ
  /-- Direction update scalar `β_k` (`0` at initialization, `ν_k / ν_{k-1}` for `k ≥ 1`). -/
  β : ℝ

/-- Initialization of preconditioned `HS-CG` from `(A, M, b, x₀)`. -/
noncomputable def hscgInit {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : HSCGState n :=
  let r₀ := b - A.toEuclideanLin x₀
  let rTilde₀ := M⁻¹.toEuclideanLin r₀
  let ν₀ := ⟪rTilde₀, r₀⟫_ℝ
  let p₀ := rTilde₀
  let s₀ := A.toEuclideanLin p₀
  let μ₀ := ⟪p₀, s₀⟫_ℝ
  { x := x₀
    r := r₀
    rTilde := rTilde₀
    p := p₀
    s := s₀
    ν := ν₀
    μ := μ₀
    α := ν₀ / μ₀
    β := 0 }

/-- Definitional expansion of `hscgInit`. -/
theorem hscgInit_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    hscgInit A M b x₀ =
      let r₀ := b - A.toEuclideanLin x₀
      let rTilde₀ := M⁻¹.toEuclideanLin r₀
      let ν₀ := ⟪rTilde₀, r₀⟫_ℝ
      let p₀ := rTilde₀
      let s₀ := A.toEuclideanLin p₀
      let μ₀ := ⟪p₀, s₀⟫_ℝ
      { x := x₀, r := r₀, rTilde := rTilde₀, p := p₀, s := s₀,
        ν := ν₀, μ := μ₀, α := ν₀ / μ₀, β := 0 } :=
  rfl

@[simp] theorem hscgInit_x {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (hscgInit A M b x₀).x = x₀ := rfl

@[simp] theorem hscgInit_r {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).r = b - A.toEuclideanLin x₀ := rfl

@[simp] theorem hscgInit_rTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).rTilde = M⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀) := rfl

@[simp] theorem hscgInit_p {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).p = (hscgInit A M b x₀).rTilde := rfl

@[simp] theorem hscgInit_s {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).s = A.toEuclideanLin (hscgInit A M b x₀).p := rfl

@[simp] theorem hscgInit_ν {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).ν = ⟪(hscgInit A M b x₀).rTilde, (hscgInit A M b x₀).r⟫_ℝ := rfl

@[simp] theorem hscgInit_μ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).μ = ⟪(hscgInit A M b x₀).p, (hscgInit A M b x₀).s⟫_ℝ := rfl

@[simp] theorem hscgInit_α {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (hscgInit A M b x₀).α = (hscgInit A M b x₀).ν / (hscgInit A M b x₀).μ := rfl

@[simp] theorem hscgInit_β {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (hscgInit A M b x₀).β = 0 := rfl

/-- Single iteration step of preconditioned `HS-CG`. -/
noncomputable def hscgStep {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : HSCGState n) : HSCGState n :=
  let x' := st.x + st.α • st.p
  let r' := st.r - st.α • st.s
  let rTilde' := M⁻¹.toEuclideanLin r'
  let ν' := ⟪rTilde', r'⟫_ℝ
  let β' := ν' / st.ν
  let p' := rTilde' + β' • st.p
  let s' := A.toEuclideanLin p'
  let μ' := ⟪p', s'⟫_ℝ
  { x := x'
    r := r'
    rTilde := rTilde'
    p := p'
    s := s'
    ν := ν'
    μ := μ'
    α := ν' / μ'
    β := β' }

/-- Definitional expansion of `hscgStep`. -/
theorem hscgStep_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    hscgStep A M st =
      let x' := st.x + st.α • st.p
      let r' := st.r - st.α • st.s
      let rTilde' := M⁻¹.toEuclideanLin r'
      let ν' := ⟪rTilde', r'⟫_ℝ
      let β' := ν' / st.ν
      let p' := rTilde' + β' • st.p
      let s' := A.toEuclideanLin p'
      let μ' := ⟪p', s'⟫_ℝ
      { x := x', r := r', rTilde := rTilde', p := p', s := s',
        ν := ν', μ := μ', α := ν' / μ', β := β' } :=
  rfl

@[simp] theorem hscgStep_x {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).x = st.x + st.α • st.p := rfl

@[simp] theorem hscgStep_r {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).r = st.r - st.α • st.s := rfl

@[simp] theorem hscgStep_rTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).rTilde = M⁻¹.toEuclideanLin (hscgStep A M st).r := rfl

@[simp] theorem hscgStep_ν {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).ν = ⟪(hscgStep A M st).rTilde, (hscgStep A M st).r⟫_ℝ := rfl

@[simp] theorem hscgStep_β {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).β = (hscgStep A M st).ν / st.ν := rfl

@[simp] theorem hscgStep_p {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).p = (hscgStep A M st).rTilde + (hscgStep A M st).β • st.p := rfl

@[simp] theorem hscgStep_s {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).s = A.toEuclideanLin (hscgStep A M st).p := rfl

@[simp] theorem hscgStep_μ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).μ = ⟪(hscgStep A M st).p, (hscgStep A M st).s⟫_ℝ := rfl

@[simp] theorem hscgStep_α {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : HSCGState n) :
    (hscgStep A M st).α = (hscgStep A M st).ν / (hscgStep A M st).μ := rfl

/-- Sequence of preconditioned `HS-CG` states indexed by iteration `k : ℕ`. -/
noncomputable def hscgRun {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → HSCGState n :=
  Nat.rec (hscgInit A M b x₀) fun _ st ↦ hscgStep A M st

/-- Definitional expansion of `hscgRun`. -/
theorem hscgRun_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hscgRun A M b x₀ k =
      Nat.rec (hscgInit A M b x₀) (fun _ st ↦ hscgStep A M st) k :=
  rfl

@[simp] theorem hscgRun_zero {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    hscgRun A M b x₀ 0 = hscgInit A M b x₀ :=
  rfl

@[simp] theorem hscgRun_succ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hscgRun A M b x₀ (k + 1) = hscgStep A M (hscgRun A M b x₀ k) :=
  rfl

end HSCG

/-! ### Preconditioned Pipe-PR-CG state and recurrence -/

section PipePRCG

/-- State of preconditioned pipelined predict-and-recompute conjugate gradient
(`Pipe-PR-CG`) at iteration `k`. -/
@[ext]
structure PipePRCGState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k`. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Current preconditioned residual `r̃_k`. -/
  rTilde : EuclideanSpace ℝ (Fin n)
  /-- Recomputed `w_k = A r̃_k`. -/
  w : EuclideanSpace ℝ (Fin n)
  /-- Predicted `w'_k = w_{k-1} - α_{k-1} u_{k-1}`. -/
  wPrime : EuclideanSpace ℝ (Fin n)
  /-- Recomputed `w̃_k = M⁻¹ w_k`. -/
  wTilde : EuclideanSpace ℝ (Fin n)
  /-- Predicted `w̃'_k = w̃_{k-1} - α_{k-1} ũ_{k-1}`. -/
  wTildePrime : EuclideanSpace ℝ (Fin n)
  /-- Current search direction `p_k`. -/
  p : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary direction `s_k`. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary preconditioned direction `s̃_k`. -/
  sTilde : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary vector `u_k = A s̃_k`. -/
  u : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary vector `ũ_k = M⁻¹ u_k`. -/
  uTilde : EuclideanSpace ℝ (Fin n)
  /-- Recomputed scalar `ν_k = ⟪r̃_k, r_k⟫`. -/
  nu : ℝ
  /-- Predicted scalar `ν'_k`. -/
  nuPrime : ℝ
  /-- Direction update scalar `β_k`. -/
  beta : ℝ
  /-- Scalar `μ_k = ⟪p_k, s_k⟫`. -/
  mu : ℝ
  /-- Scalar `σ_k = ⟪r̃_k, s_k⟫`. -/
  sigma : ℝ
  /-- Scalar `φ_k = ⟪s̃_k, r_k⟫`. -/
  phi : ℝ
  /-- Scalar `γ_k = ⟪s̃_k, s_k⟫`. -/
  gamma : ℝ
  /-- Step size `α_k = ν_k / μ_k`. -/
  alpha : ℝ

/-- Initialization of preconditioned `Pipe-PR-CG` from `(A, M, b, x₀)`. -/
noncomputable def pipePRCGInit {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : PipePRCGState n :=
  let r₀ := b - A.toEuclideanLin x₀
  let rTilde₀ := M⁻¹.toEuclideanLin r₀
  let p₀ := rTilde₀
  let s₀ := A.toEuclideanLin p₀
  let sTilde₀ := M⁻¹.toEuclideanLin s₀
  let u₀ := A.toEuclideanLin sTilde₀
  let uTilde₀ := M⁻¹.toEuclideanLin u₀
  let w₀ := A.toEuclideanLin rTilde₀
  let wTilde₀ := M⁻¹.toEuclideanLin w₀
  let sigma₀ := ⟪rTilde₀, s₀⟫_ℝ
  let phi₀ := ⟪sTilde₀, r₀⟫_ℝ
  let gamma₀ := ⟪sTilde₀, s₀⟫_ℝ
  let nu₀ := ⟪rTilde₀, r₀⟫_ℝ
  let mu₀ := ⟪p₀, s₀⟫_ℝ
  { x := x₀
    r := r₀
    rTilde := rTilde₀
    w := w₀
    wPrime := w₀
    wTilde := wTilde₀
    wTildePrime := wTilde₀
    p := p₀
    s := s₀
    sTilde := sTilde₀
    u := u₀
    uTilde := uTilde₀
    nu := nu₀
    nuPrime := nu₀
    beta := 0
    mu := mu₀
    sigma := sigma₀
    phi := phi₀
    gamma := gamma₀
    alpha := nu₀ / mu₀ }

/-- Definitional expansion of `pipePRCGInit`. -/
theorem pipePRCGInit_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    pipePRCGInit A M b x₀ =
      let r₀ := b - A.toEuclideanLin x₀
      let rTilde₀ := M⁻¹.toEuclideanLin r₀
      let p₀ := rTilde₀
      let s₀ := A.toEuclideanLin p₀
      let sTilde₀ := M⁻¹.toEuclideanLin s₀
      let u₀ := A.toEuclideanLin sTilde₀
      let uTilde₀ := M⁻¹.toEuclideanLin u₀
      let w₀ := A.toEuclideanLin rTilde₀
      let wTilde₀ := M⁻¹.toEuclideanLin w₀
      let sigma₀ := ⟪rTilde₀, s₀⟫_ℝ
      let phi₀ := ⟪sTilde₀, r₀⟫_ℝ
      let gamma₀ := ⟪sTilde₀, s₀⟫_ℝ
      let nu₀ := ⟪rTilde₀, r₀⟫_ℝ
      let mu₀ := ⟪p₀, s₀⟫_ℝ
      { x := x₀, r := r₀, rTilde := rTilde₀, w := w₀, wPrime := w₀,
        wTilde := wTilde₀, wTildePrime := wTilde₀, p := p₀, s := s₀,
        sTilde := sTilde₀, u := u₀, uTilde := uTilde₀, nu := nu₀, nuPrime := nu₀,
        beta := 0, mu := mu₀, sigma := sigma₀, phi := phi₀, gamma := gamma₀,
        alpha := nu₀ / mu₀ } :=
  rfl

@[simp] theorem pipePRCGInit_x {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (pipePRCGInit A M b x₀).x = x₀ := rfl

@[simp] theorem pipePRCGInit_r {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).r = b - A.toEuclideanLin x₀ := rfl

@[simp] theorem pipePRCGInit_rTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).rTilde = M⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀) := rfl

@[simp] theorem pipePRCGInit_p {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).p = (pipePRCGInit A M b x₀).rTilde := rfl

@[simp] theorem pipePRCGInit_s {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).s = A.toEuclideanLin (pipePRCGInit A M b x₀).p := rfl

@[simp] theorem pipePRCGInit_sTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).sTilde = M⁻¹.toEuclideanLin (pipePRCGInit A M b x₀).s := rfl

@[simp] theorem pipePRCGInit_u {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).u = A.toEuclideanLin (pipePRCGInit A M b x₀).sTilde := rfl

@[simp] theorem pipePRCGInit_uTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).uTilde = M⁻¹.toEuclideanLin (pipePRCGInit A M b x₀).u := rfl

@[simp] theorem pipePRCGInit_w {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).w = A.toEuclideanLin (pipePRCGInit A M b x₀).rTilde := rfl

@[simp] theorem pipePRCGInit_wPrime {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).wPrime = (pipePRCGInit A M b x₀).w := rfl

@[simp] theorem pipePRCGInit_wTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).wTilde = M⁻¹.toEuclideanLin (pipePRCGInit A M b x₀).w := rfl

@[simp] theorem pipePRCGInit_wTildePrime {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).wTildePrime = (pipePRCGInit A M b x₀).wTilde := rfl

@[simp] theorem pipePRCGInit_sigma {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).sigma =
      ⟪(pipePRCGInit A M b x₀).rTilde, (pipePRCGInit A M b x₀).s⟫_ℝ := rfl

@[simp] theorem pipePRCGInit_phi {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).phi =
      ⟪(pipePRCGInit A M b x₀).sTilde, (pipePRCGInit A M b x₀).r⟫_ℝ := rfl

@[simp] theorem pipePRCGInit_gamma {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).gamma =
      ⟪(pipePRCGInit A M b x₀).sTilde, (pipePRCGInit A M b x₀).s⟫_ℝ := rfl

@[simp] theorem pipePRCGInit_nu {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).nu =
      ⟪(pipePRCGInit A M b x₀).rTilde, (pipePRCGInit A M b x₀).r⟫_ℝ := rfl

@[simp] theorem pipePRCGInit_nuPrime {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).nuPrime = (pipePRCGInit A M b x₀).nu := rfl

@[simp] theorem pipePRCGInit_mu {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).mu =
      ⟪(pipePRCGInit A M b x₀).p, (pipePRCGInit A M b x₀).s⟫_ℝ := rfl

@[simp] theorem pipePRCGInit_alpha {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    (pipePRCGInit A M b x₀).alpha =
      (pipePRCGInit A M b x₀).nu / (pipePRCGInit A M b x₀).mu := rfl

@[simp] theorem pipePRCGInit_beta {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : (pipePRCGInit A M b x₀).beta = 0 := rfl

/-- Single iteration step of preconditioned `Pipe-PR-CG`. -/
noncomputable def pipePRCGStep {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) : PipePRCGState n :=
  let x' := st.x + st.alpha • st.p
  let r' := st.r - st.alpha • st.s
  let rTilde' := st.rTilde - st.alpha • st.sTilde
  let wPrime' := st.w - st.alpha • st.u
  let wTildePrime' := st.wTilde - st.alpha • st.uTilde
  let nuPrime' := st.nu - st.alpha * st.sigma - st.alpha * st.phi + st.alpha ^ 2 * st.gamma
  let beta' := nuPrime' / st.nu
  let p' := rTilde' + beta' • st.p
  let s' := wPrime' + beta' • st.s
  let sTilde' := wTildePrime' + beta' • st.sTilde
  let u' := A.toEuclideanLin sTilde'
  let uTilde' := M⁻¹.toEuclideanLin u'
  let w' := A.toEuclideanLin rTilde'
  let wTilde' := M⁻¹.toEuclideanLin w'
  let mu' := ⟪p', s'⟫_ℝ
  let sigma' := ⟪rTilde', s'⟫_ℝ
  let phi' := ⟪sTilde', r'⟫_ℝ
  let gamma' := ⟪sTilde', s'⟫_ℝ
  let nu' := ⟪rTilde', r'⟫_ℝ
  { x := x'
    r := r'
    rTilde := rTilde'
    w := w'
    wPrime := wPrime'
    wTilde := wTilde'
    wTildePrime := wTildePrime'
    p := p'
    s := s'
    sTilde := sTilde'
    u := u'
    uTilde := uTilde'
    nu := nu'
    nuPrime := nuPrime'
    beta := beta'
    mu := mu'
    sigma := sigma'
    phi := phi'
    gamma := gamma'
    alpha := nu' / mu' }

/-- Definitional expansion of `pipePRCGStep`. -/
theorem pipePRCGStep_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (st : PipePRCGState n) :
    pipePRCGStep A M st =
      let x' := st.x + st.alpha • st.p
      let r' := st.r - st.alpha • st.s
      let rTilde' := st.rTilde - st.alpha • st.sTilde
      let wPrime' := st.w - st.alpha • st.u
      let wTildePrime' := st.wTilde - st.alpha • st.uTilde
      let nuPrime' := st.nu - st.alpha * st.sigma - st.alpha * st.phi + st.alpha ^ 2 * st.gamma
      let beta' := nuPrime' / st.nu
      let p' := rTilde' + beta' • st.p
      let s' := wPrime' + beta' • st.s
      let sTilde' := wTildePrime' + beta' • st.sTilde
      let u' := A.toEuclideanLin sTilde'
      let uTilde' := M⁻¹.toEuclideanLin u'
      let w' := A.toEuclideanLin rTilde'
      let wTilde' := M⁻¹.toEuclideanLin w'
      let mu' := ⟪p', s'⟫_ℝ
      let sigma' := ⟪rTilde', s'⟫_ℝ
      let phi' := ⟪sTilde', r'⟫_ℝ
      let gamma' := ⟪sTilde', s'⟫_ℝ
      let nu' := ⟪rTilde', r'⟫_ℝ
      { x := x', r := r', rTilde := rTilde', w := w', wPrime := wPrime',
        wTilde := wTilde', wTildePrime := wTildePrime', p := p', s := s',
        sTilde := sTilde', u := u', uTilde := uTilde', nu := nu', nuPrime := nuPrime',
        beta := beta', mu := mu', sigma := sigma', phi := phi', gamma := gamma',
        alpha := nu' / mu' } :=
  rfl

@[simp] theorem pipePRCGStep_x {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) : (pipePRCGStep A M st).x = st.x + st.alpha • st.p := rfl

@[simp] theorem pipePRCGStep_r {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) : (pipePRCGStep A M st).r = st.r - st.alpha • st.s := rfl

@[simp] theorem pipePRCGStep_rTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).rTilde = st.rTilde - st.alpha • st.sTilde := rfl

@[simp] theorem pipePRCGStep_wPrime {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) : (pipePRCGStep A M st).wPrime = st.w - st.alpha • st.u := rfl

@[simp] theorem pipePRCGStep_wTildePrime {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).wTildePrime = st.wTilde - st.alpha • st.uTilde := rfl

@[simp] theorem pipePRCGStep_nuPrime {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).nuPrime =
      st.nu - st.alpha * st.sigma - st.alpha * st.phi + st.alpha ^ 2 * st.gamma := rfl

@[simp] theorem pipePRCGStep_beta {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).beta = (pipePRCGStep A M st).nuPrime / st.nu := rfl

@[simp] theorem pipePRCGStep_p {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).p =
      (pipePRCGStep A M st).rTilde + (pipePRCGStep A M st).beta • st.p := rfl

@[simp] theorem pipePRCGStep_s {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).s =
      (pipePRCGStep A M st).wPrime + (pipePRCGStep A M st).beta • st.s := rfl

@[simp] theorem pipePRCGStep_sTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).sTilde =
      (pipePRCGStep A M st).wTildePrime + (pipePRCGStep A M st).beta • st.sTilde := rfl

@[simp] theorem pipePRCGStep_u {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).u = A.toEuclideanLin (pipePRCGStep A M st).sTilde := rfl

@[simp] theorem pipePRCGStep_uTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).uTilde = M⁻¹.toEuclideanLin (pipePRCGStep A M st).u := rfl

@[simp] theorem pipePRCGStep_w {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).w = A.toEuclideanLin (pipePRCGStep A M st).rTilde := rfl

@[simp] theorem pipePRCGStep_wTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).wTilde = M⁻¹.toEuclideanLin (pipePRCGStep A M st).w := rfl

@[simp] theorem pipePRCGStep_mu {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).mu =
      ⟪(pipePRCGStep A M st).p, (pipePRCGStep A M st).s⟫_ℝ := rfl

@[simp] theorem pipePRCGStep_sigma {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).sigma =
      ⟪(pipePRCGStep A M st).rTilde, (pipePRCGStep A M st).s⟫_ℝ := rfl

@[simp] theorem pipePRCGStep_phi {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).phi =
      ⟪(pipePRCGStep A M st).sTilde, (pipePRCGStep A M st).r⟫_ℝ := rfl

@[simp] theorem pipePRCGStep_gamma {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).gamma =
      ⟪(pipePRCGStep A M st).sTilde, (pipePRCGStep A M st).s⟫_ℝ := rfl

@[simp] theorem pipePRCGStep_nu {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).nu =
      ⟪(pipePRCGStep A M st).rTilde, (pipePRCGStep A M st).r⟫_ℝ := rfl

@[simp] theorem pipePRCGStep_alpha {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    (pipePRCGStep A M st).alpha =
      (pipePRCGStep A M st).nu / (pipePRCGStep A M st).mu := rfl

/-- Sequence of preconditioned `Pipe-PR-CG` states indexed by iteration `k : ℕ`. -/
noncomputable def pipePRCGRun {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → PipePRCGState n :=
  Nat.rec (pipePRCGInit A M b x₀) fun _ st ↦ pipePRCGStep A M st

/-- Definitional expansion of `pipePRCGRun`. -/
theorem pipePRCGRun_def {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pipePRCGRun A M b x₀ k =
      Nat.rec (pipePRCGInit A M b x₀) (fun _ st ↦ pipePRCGStep A M st) k :=
  rfl

@[simp] theorem pipePRCGRun_zero {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) :
    pipePRCGRun A M b x₀ 0 = pipePRCGInit A M b x₀ :=
  rfl

@[simp] theorem pipePRCGRun_succ {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pipePRCGRun A M b x₀ (k + 1) = pipePRCGStep A M (pipePRCGRun A M b x₀ k) :=
  rfl

end PipePRCG

/-! ### Exact-arithmetic invariants for preconditioned Pipe-PR-CG -/

section ExactInvariants

private lemma inv_isSymm_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) : M⁻¹.IsSymm := by
  change M⁻¹ᵀ = M⁻¹
  rw [Matrix.transpose_nonsing_inv, hM.eq]

private lemma inv_toEuclideanLin_isSymmetric {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) : M⁻¹.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (inv_isSymm_of_isSymm hM))

private lemma pipePRCGRun_core_invariants {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let st := pipePRCGRun A M b x₀ k
    st.r = b - A.toEuclideanLin st.x ∧
      st.rTilde = M⁻¹.toEuclideanLin st.r ∧
      st.s = A.toEuclideanLin st.p ∧
      st.sTilde = M⁻¹.toEuclideanLin st.s ∧
      st.w = A.toEuclideanLin st.rTilde ∧
      st.wTilde = M⁻¹.toEuclideanLin st.w ∧
      st.u = A.toEuclideanLin st.sTilde ∧
      st.uTilde = M⁻¹.toEuclideanLin st.u := by
  induction k with
  | zero =>
    simp [pipePRCGRun_zero]
  | succ k ih =>
    rcases ih with ⟨hr, hrT, hs, hsT, hw, hwT, hu, huT⟩
    dsimp only
    rw [pipePRCGRun_succ]
    set st := pipePRCGRun A M b x₀ k
    have hr' : (pipePRCGStep A M st).r =
        b - A.toEuclideanLin (pipePRCGStep A M st).x := by
      simp only [pipePRCGStep_r, pipePRCGStep_x, map_add, map_smul, hr, hs]
      abel
    have hrT' : (pipePRCGStep A M st).rTilde =
        M⁻¹.toEuclideanLin (pipePRCGStep A M st).r := by
      simp only [pipePRCGStep_rTilde, pipePRCGStep_r, map_sub, map_smul, hrT, hsT]
    have hwPrime : (pipePRCGStep A M st).wPrime =
        A.toEuclideanLin (pipePRCGStep A M st).rTilde := by
      simp only [pipePRCGStep_wPrime, pipePRCGStep_rTilde, map_sub, map_smul, hw, hu]
    have hwTPrime : (pipePRCGStep A M st).wTildePrime =
        M⁻¹.toEuclideanLin (pipePRCGStep A M st).wPrime := by
      simp only [pipePRCGStep_wTildePrime, pipePRCGStep_wPrime, map_sub, map_smul, hwT, huT]
    have hs' : (pipePRCGStep A M st).s =
        A.toEuclideanLin (pipePRCGStep A M st).p := by
      simp only [pipePRCGStep_s, pipePRCGStep_p, map_add, map_smul, hwPrime, hs]
    have hsT' : (pipePRCGStep A M st).sTilde =
        M⁻¹.toEuclideanLin (pipePRCGStep A M st).s := by
      simp only [pipePRCGStep_sTilde, pipePRCGStep_s, map_add, map_smul, hwTPrime, hsT]
    refine ⟨hr', hrT', hs', hsT', rfl, rfl, rfl, rfl⟩

/-- At every iteration `k`, `r_k = b - A x_k` in exact arithmetic. -/
theorem pipePRCGRun_r_eq_residual {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).r =
      b - A.toEuclideanLin (pipePRCGRun A M b x₀ k).x :=
  (pipePRCGRun_core_invariants A M b x₀ k).1

/-- At every iteration `k`, `r̃_k = M⁻¹ r_k` in exact arithmetic. -/
theorem pipePRCGRun_rTilde_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).rTilde =
      M⁻¹.toEuclideanLin (pipePRCGRun A M b x₀ k).r :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.1

/-- At every iteration `k`, `s_k = A p_k` in exact arithmetic. -/
theorem pipePRCGRun_s_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).s =
      A.toEuclideanLin (pipePRCGRun A M b x₀ k).p :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.2.1

/-- At every iteration `k`, `s̃_k = M⁻¹ s_k` in exact arithmetic. -/
theorem pipePRCGRun_sTilde_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).sTilde =
      M⁻¹.toEuclideanLin (pipePRCGRun A M b x₀ k).s :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.2.2.1

/-- At every iteration `k`, `w_k = A r̃_k` in exact arithmetic. -/
theorem pipePRCGRun_w_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).w =
      A.toEuclideanLin (pipePRCGRun A M b x₀ k).rTilde :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.2.2.2.1

/-- At every iteration `k`, `w̃_k = M⁻¹ w_k` in exact arithmetic. -/
theorem pipePRCGRun_wTilde_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).wTilde =
      M⁻¹.toEuclideanLin (pipePRCGRun A M b x₀ k).w :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.2.2.2.2.1

/-- At every iteration `k`, `u_k = A s̃_k` in exact arithmetic. -/
theorem pipePRCGRun_u_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).u =
      A.toEuclideanLin (pipePRCGRun A M b x₀ k).sTilde :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.2.2.2.2.2.1

/-- At every iteration `k`, `ũ_k = M⁻¹ u_k` in exact arithmetic. -/
theorem pipePRCGRun_uTilde_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).uTilde =
      M⁻¹.toEuclideanLin (pipePRCGRun A M b x₀ k).u :=
  (pipePRCGRun_core_invariants A M b x₀ k).2.2.2.2.2.2.2

/-- Exact `w`-gap vanishing: at every iteration `k`, `w'_k = w_k`. -/
theorem pipePRCGRun_wPrime_eq_w {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).wPrime = (pipePRCGRun A M b x₀ k).w := by
  cases k with
  | zero =>
    simp [pipePRCGRun_zero]
  | succ k =>
    rw [pipePRCGRun_succ]
    simp only [pipePRCGStep_wPrime, pipePRCGStep_w, pipePRCGStep_rTilde, map_sub, map_smul,
      pipePRCGRun_w_eq, pipePRCGRun_u_eq]

/-- Exact `w̃`-gap vanishing: at every iteration `k`, `w̃'_k = w̃_k`. -/
theorem pipePRCGRun_wTildePrime_eq_wTilde {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).wTildePrime = (pipePRCGRun A M b x₀ k).wTilde := by
  cases k with
  | zero =>
    simp [pipePRCGRun_zero]
  | succ k =>
    rw [pipePRCGRun_succ]
    simp only [pipePRCGStep_wTildePrime, pipePRCGStep_wTilde, pipePRCGStep_w,
      pipePRCGStep_rTilde, map_sub, map_smul, pipePRCGRun_wTilde_eq, pipePRCGRun_uTilde_eq,
      pipePRCGRun_w_eq, pipePRCGRun_u_eq]

/-- When `M` is symmetric, `σ_k = φ_k` at every iteration `k`. -/
theorem pipePRCGRun_sigma_eq_phi {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).sigma = (pipePRCGRun A M b x₀ k).phi := by
  have hMsym := inv_toEuclideanLin_isSymmetric hM
  cases k with
  | zero =>
    simp only [pipePRCGRun_zero, pipePRCGInit_sigma, pipePRCGInit_phi, pipePRCGInit_sTilde,
      pipePRCGInit_rTilde]
    rw [hMsym, real_inner_comm]
    rfl
  | succ k =>
    rw [pipePRCGRun_succ]
    set st := pipePRCGRun A M b x₀ k
    have hrT := pipePRCGRun_rTilde_eq A M b x₀ (k + 1)
    have hsT := pipePRCGRun_sTilde_eq A M b x₀ (k + 1)
    rw [pipePRCGRun_succ] at hrT hsT
    simp only [pipePRCGStep_sigma, pipePRCGStep_phi]
    rw [hrT, hsT, hMsym (pipePRCGStep A M st).r (pipePRCGStep A M st).s, real_inner_comm]

/-- When `M` is symmetric, exact `ν`-gap vanishing holds at every iteration `k`: `ν'_k = ν_k`. -/
theorem pipePRCGRun_nuPrime_eq_nu {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A M b x₀ k).nuPrime = (pipePRCGRun A M b x₀ k).nu := by
  cases k with
  | zero =>
    simp [pipePRCGRun_zero]
  | succ k =>
    have hMsym := inv_toEuclideanLin_isSymmetric hM
    rw [pipePRCGRun_succ]
    set st := pipePRCGRun A M b x₀ k
    have hnu : st.nu = ⟪st.rTilde, st.r⟫_ℝ := by
      cases k <;> rfl
    have hsigma : st.sigma = ⟪st.rTilde, st.s⟫_ℝ := by
      cases k <;> rfl
    have hphi : st.phi = ⟪st.sTilde, st.r⟫_ℝ := by
      cases k <;> rfl
    have hgamma : st.gamma = ⟪st.sTilde, st.s⟫_ℝ := by
      cases k <;> rfl
    have hsr : ⟪st.rTilde, st.s⟫_ℝ = ⟪st.sTilde, st.r⟫_ℝ := by
      have hrT := pipePRCGRun_rTilde_eq A M b x₀ k
      have hsT := pipePRCGRun_sTilde_eq A M b x₀ k
      change st.rTilde = M⁻¹.toEuclideanLin st.r at hrT
      change st.sTilde = M⁻¹.toEuclideanLin st.s at hsT
      rw [hrT, hsT, hMsym st.r st.s, real_inner_comm]
    simp only [pipePRCGStep_nuPrime, pipePRCGStep_nu, pipePRCGStep_rTilde, pipePRCGStep_r]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hnu, hsigma, hphi, hgamma, hsr]
    ring

end ExactInvariants

/-! ### Unpreconditioned specialization (`M = 1`) -/

section Unpreconditioned

private lemma one_inv_eq_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

/-- In the unpreconditioned specialization `M = 1`, `r̃_k = r_k` for all `k`. -/
theorem pipePRCGRun_one_rTilde_eq_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A 1 b x₀ k).rTilde = (pipePRCGRun A 1 b x₀ k).r := by
  rw [pipePRCGRun_rTilde_eq, one_inv_eq_one, Matrix.toLpLin_one, LinearMap.id_apply]

/-- In the unpreconditioned specialization `M = 1`, `s̃_k = s_k` for all `k`. -/
theorem pipePRCGRun_one_sTilde_eq_s {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A 1 b x₀ k).sTilde = (pipePRCGRun A 1 b x₀ k).s := by
  rw [pipePRCGRun_sTilde_eq, one_inv_eq_one, Matrix.toLpLin_one, LinearMap.id_apply]

/-- In the unpreconditioned specialization `M = 1`, `w̃_k = w_k` for all `k`. -/
theorem pipePRCGRun_one_wTilde_eq_w {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A 1 b x₀ k).wTilde = (pipePRCGRun A 1 b x₀ k).w := by
  rw [pipePRCGRun_wTilde_eq, one_inv_eq_one, Matrix.toLpLin_one, LinearMap.id_apply]

/-- In the unpreconditioned specialization `M = 1`, `ũ_k = u_k` for all `k`. -/
theorem pipePRCGRun_one_uTilde_eq_u {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A 1 b x₀ k).uTilde = (pipePRCGRun A 1 b x₀ k).u := by
  rw [pipePRCGRun_uTilde_eq, one_inv_eq_one, Matrix.toLpLin_one, LinearMap.id_apply]

/-- In the unpreconditioned specialization `M = 1`, `φ_k = σ_k` for all `k`. -/
theorem pipePRCGRun_one_phi_eq_sigma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A 1 b x₀ k).phi = (pipePRCGRun A 1 b x₀ k).sigma :=
  (pipePRCGRun_sigma_eq_phi Matrix.isSymm_one A b x₀ k).symm

/-- In the unpreconditioned specialization `M = 1`, `ν'_{k+1}` simplifies to
`ν_k - 2 α_k σ_k + α_k^2 γ_k`. -/
theorem pipePRCGRun_one_nuPrime_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (pipePRCGRun A 1 b x₀ (k + 1)).nuPrime =
      (pipePRCGRun A 1 b x₀ k).nu -
        2 * (pipePRCGRun A 1 b x₀ k).alpha * (pipePRCGRun A 1 b x₀ k).sigma +
        (pipePRCGRun A 1 b x₀ k).alpha ^ 2 * (pipePRCGRun A 1 b x₀ k).gamma := by
  rw [pipePRCGRun_succ, pipePRCGStep_nuPrime, pipePRCGRun_one_phi_eq_sigma]
  ring

end Unpreconditioned

/-! ### Equivalence with HS-CG, CG orthogonality, and exact μ-gap vanishing -/

section EquivalenceAndOrthogonality

/-- When `M` is symmetric, the state components `(x, r, r̃, p, s, ν, μ, α, β)` of `Pipe-PR-CG`
coincide with those of `HS-CG` at every iteration `k` in exact arithmetic. -/
theorem pipePRCGRun_eq_hscgRun {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let ps := pipePRCGRun A M b x₀ k
    let hs := hscgRun A M b x₀ k
    ps.x = hs.x ∧ ps.r = hs.r ∧ ps.rTilde = hs.rTilde ∧ ps.p = hs.p ∧
      ps.s = hs.s ∧ ps.nu = hs.ν ∧ ps.mu = hs.μ ∧ ps.alpha = hs.α ∧ ps.beta = hs.β := by
  induction k with
  | zero =>
    simp [pipePRCGRun_zero, hscgRun_zero]
  | succ k ih =>
    rcases ih with ⟨hx, hr, hrT, hp, hs, hnu, hmu, halpha, hbeta⟩
    dsimp only
    have hnuPrime : (pipePRCGRun A M b x₀ (k + 1)).nuPrime =
        (pipePRCGRun A M b x₀ (k + 1)).nu :=
      pipePRCGRun_nuPrime_eq_nu hM A b x₀ (k + 1)
    have hrT_eq := pipePRCGRun_rTilde_eq A M b x₀ (k + 1)
    have hs_eq := pipePRCGRun_s_eq A M b x₀ (k + 1)
    rw [pipePRCGRun_succ, hscgRun_succ] at *
    have hx' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).x =
        (hscgStep A M (hscgRun A M b x₀ k)).x := by
      simp [hx, halpha, hp]
    have hr' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).r =
        (hscgStep A M (hscgRun A M b x₀ k)).r := by
      simp [hr, halpha, hs]
    have hrT' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).rTilde =
        (hscgStep A M (hscgRun A M b x₀ k)).rTilde := by
      rw [hrT_eq, hscgStep_rTilde, hr']
    have hnu' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).nu =
        (hscgStep A M (hscgRun A M b x₀ k)).ν := by
      simp only [pipePRCGStep_nu, hscgStep_ν, hrT', hr']
    have hbeta' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).beta =
        (hscgStep A M (hscgRun A M b x₀ k)).β := by
      simp only [pipePRCGStep_beta, hscgStep_β, hnuPrime, hnu', hnu]
    have hp' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).p =
        (hscgStep A M (hscgRun A M b x₀ k)).p := by
      simp only [pipePRCGStep_p, hscgStep_p, hrT', hbeta', hp]
    have hs' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).s =
        (hscgStep A M (hscgRun A M b x₀ k)).s := by
      rw [hs_eq, hscgStep_s, hp']
    have hmu' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).mu =
        (hscgStep A M (hscgRun A M b x₀ k)).μ := by
      simp only [pipePRCGStep_mu, hscgStep_μ, hp', hs']
    have halpha' : (pipePRCGStep A M (pipePRCGRun A M b x₀ k)).alpha =
        (hscgStep A M (hscgRun A M b x₀ k)).α := by
      simp only [pipePRCGStep_alpha, hscgStep_α, hnu', hmu']
    exact ⟨hx', hr', hrT', hp', hs', hnu', hmu', halpha', hbeta'⟩

private lemma hscgRun_rTilde_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (hscgRun A M b x₀ k).rTilde = M⁻¹.toEuclideanLin (hscgRun A M b x₀ k).r := by
  cases k <;> simp

private lemma hscgRun_s_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (hscgRun A M b x₀ k).s = A.toEuclideanLin (hscgRun A M b x₀ k).p := by
  cases k <;> simp

private lemma hscgRun_nu_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (hscgRun A M b x₀ k).ν = ⟪(hscgRun A M b x₀ k).rTilde, (hscgRun A M b x₀ k).r⟫_ℝ := by
  cases k <;> simp

private lemma hscgRun_mu_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (hscgRun A M b x₀ k).μ = ⟪(hscgRun A M b x₀ k).p, (hscgRun A M b x₀ k).s⟫_ℝ := by
  cases k <;> simp

private lemma hscgRun_alpha_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (hscgRun A M b x₀ k).α = (hscgRun A M b x₀ k).ν / (hscgRun A M b x₀ k).μ := by
  cases k <;> simp

private lemma hscgRun_orthog_aux {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hnb : ∀ j < k, (hscgRun A M b x₀ j).ν ≠ 0 ∧ (hscgRun A M b x₀ j).μ ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ k →
      ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ j).r⟫_ℝ = 0 ∧
        ⟪(hscgRun A M b x₀ i).p, (hscgRun A M b x₀ j).s⟫_ℝ = 0 := by
  have hAsym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hMsym : M⁻¹.toEuclideanLin.IsSymmetric := inv_toEuclideanLin_isSymmetric hM
  induction k with
  | zero =>
    intro i j hij hj0
    omega
  | succ k ih =>
    have hnb_prev : ∀ j < k, (hscgRun A M b x₀ j).ν ≠ 0 ∧ (hscgRun A M b x₀ j).μ ≠ 0 :=
      fun j hjk ↦ hnb j (Nat.lt_succ_of_lt hjk)
    have ihk := ih hnb_prev
    have h_rk_orth : ∀ i < k + 1,
        ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ = 0 := by
      intro i hik
      have hnbk := hnb k (Nat.lt_succ_self k)
      have hαk : (hscgRun A M b x₀ k).α * (hscgRun A M b x₀ k).μ =
          (hscgRun A M b x₀ k).ν := by
        rw [hscgRun_alpha_eq]
        exact div_mul_cancel₀ _ hnbk.2
      rw [hscgRun_succ, hscgStep_r, inner_sub_right, real_inner_smul_right]
      by_cases hik_eq : i = k
      · subst hik_eq
        have h1 : ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ i).r⟫_ℝ =
            (hscgRun A M b x₀ i).ν :=
          (hscgRun_nu_eq A M b x₀ i).symm
        have h2 : ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ i).s⟫_ℝ =
            (hscgRun A M b x₀ i).μ := by
          cases i with
          | zero =>
            simp [hscgRun_zero]
          | succ m =>
            have hpm : (hscgRun A M b x₀ (m + 1)).p =
                (hscgRun A M b x₀ (m + 1)).rTilde +
                  (hscgRun A M b x₀ (m + 1)).β • (hscgRun A M b x₀ m).p := rfl
            have hsm_orth :
                ⟪(hscgRun A M b x₀ m).p, (hscgRun A M b x₀ (m + 1)).s⟫_ℝ = 0 :=
              (ihk m (m + 1) (Nat.lt_succ_self m) (Nat.le_refl _)).2
            calc ⟪(hscgRun A M b x₀ (m + 1)).rTilde, (hscgRun A M b x₀ (m + 1)).s⟫_ℝ
                = ⟪(hscgRun A M b x₀ (m + 1)).p -
                    (hscgRun A M b x₀ (m + 1)).β • (hscgRun A M b x₀ m).p,
                    (hscgRun A M b x₀ (m + 1)).s⟫_ℝ := by
                  rw [hpm, add_sub_cancel_right]
              _ = ⟪(hscgRun A M b x₀ (m + 1)).p, (hscgRun A M b x₀ (m + 1)).s⟫_ℝ -
                    (hscgRun A M b x₀ (m + 1)).β *
                      ⟪(hscgRun A M b x₀ m).p, (hscgRun A M b x₀ (m + 1)).s⟫_ℝ := by
                  rw [inner_sub_left, real_inner_smul_left]
              _ = (hscgRun A M b x₀ (m + 1)).μ := by
                  rw [hsm_orth, mul_zero, sub_zero, hscgRun_mu_eq]
        rw [h1, h2, hαk, sub_self]
      · have hik_lt : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hik) hik_eq
        have h1 : ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ k).r⟫_ℝ = 0 :=
          (ihk i k hik_lt (Nat.le_refl k)).1
        have h2 : ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ k).s⟫_ℝ = 0 := by
          have hps : ⟪(hscgRun A M b x₀ i).p, (hscgRun A M b x₀ k).s⟫_ℝ = 0 :=
            (ihk i k hik_lt (Nat.le_refl k)).2
          cases i with
          | zero =>
            simpa [hscgRun_zero] using hps
          | succ m =>
            have hpm : (hscgRun A M b x₀ (m + 1)).p =
                (hscgRun A M b x₀ (m + 1)).rTilde +
                  (hscgRun A M b x₀ (m + 1)).β • (hscgRun A M b x₀ m).p := rfl
            have hmk : m < k := Nat.lt_trans (Nat.lt_succ_self m) hik_lt
            have hm_orth : ⟪(hscgRun A M b x₀ m).p, (hscgRun A M b x₀ k).s⟫_ℝ = 0 :=
              (ihk m k hmk (Nat.le_refl k)).2
            have hsub : (hscgRun A M b x₀ (m + 1)).rTilde =
                (hscgRun A M b x₀ (m + 1)).p -
                  (hscgRun A M b x₀ (m + 1)).β • (hscgRun A M b x₀ m).p := by
              rw [hpm, add_sub_cancel_right]
            rw [hsub, inner_sub_left, real_inner_smul_left, hps, hm_orth, mul_zero, sub_zero]
        rw [h1, h2, mul_zero, sub_zero]
    have h_p_orth : ∀ i < k + 1,
        ⟪(hscgRun A M b x₀ i).p, (hscgRun A M b x₀ (k + 1)).s⟫_ℝ = 0 := by
      intro i hik
      rw [hscgRun_s_eq, ← hAsym (hscgRun A M b x₀ i).p (hscgRun A M b x₀ (k + 1)).p,
        ← hscgRun_s_eq]
      rw [hscgRun_succ, hscgStep_p, inner_add_right, real_inner_smul_right]
      have hsr : ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ (k + 1)).rTilde⟫_ℝ =
          ⟪(hscgRun A M b x₀ (k + 1)).r,
            M⁻¹.toEuclideanLin (hscgRun A M b x₀ i).s⟫_ℝ := by
        rw [hscgRun_rTilde_eq, real_inner_comm, hMsym]
      have hnbi := hnb i (Nat.lt_of_lt_of_le hik (Nat.le_refl (k + 1)))
      have hαi_ne : (hscgRun A M b x₀ i).α ≠ 0 := by
        rw [hscgRun_alpha_eq]
        exact div_ne_zero hnbi.1 hnbi.2
      have hstep_ri : (hscgRun A M b x₀ (i + 1)).r =
          (hscgRun A M b x₀ i).r -
            (hscgRun A M b x₀ i).α • (hscgRun A M b x₀ i).s := rfl
      have hs_eq_sub : (hscgRun A M b x₀ i).α • (hscgRun A M b x₀ i).s =
          (hscgRun A M b x₀ i).r - (hscgRun A M b x₀ (i + 1)).r := by
        rw [hstep_ri, sub_sub_cancel]
      have hlin :
          (hscgRun A M b x₀ i).α *
            ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ (k + 1)).rTilde⟫_ℝ =
          ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ -
            ⟪(hscgRun A M b x₀ (i + 1)).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ := by
        calc (hscgRun A M b x₀ i).α *
              ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ (k + 1)).rTilde⟫_ℝ
            = (hscgRun A M b x₀ i).α *
                ⟪(hscgRun A M b x₀ (k + 1)).r,
                  M⁻¹.toEuclideanLin (hscgRun A M b x₀ i).s⟫_ℝ := by
              rw [hsr]
          _ = ⟪(hscgRun A M b x₀ (k + 1)).r,
                M⁻¹.toEuclideanLin
                  ((hscgRun A M b x₀ i).α • (hscgRun A M b x₀ i).s)⟫_ℝ := by
              rw [map_smul, real_inner_smul_right]
          _ = ⟪(hscgRun A M b x₀ (k + 1)).r,
                M⁻¹.toEuclideanLin
                  ((hscgRun A M b x₀ i).r - (hscgRun A M b x₀ (i + 1)).r)⟫_ℝ := by
              rw [hs_eq_sub]
          _ = ⟪(hscgRun A M b x₀ (k + 1)).r,
                (hscgRun A M b x₀ i).rTilde - (hscgRun A M b x₀ (i + 1)).rTilde⟫_ℝ := by
              rw [map_sub, ← hscgRun_rTilde_eq, ← hscgRun_rTilde_eq]
          _ = ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ -
                ⟪(hscgRun A M b x₀ (i + 1)).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ := by
              rw [inner_sub_right, real_inner_comm (hscgRun A M b x₀ (k + 1)).r,
                real_inner_comm (hscgRun A M b x₀ (k + 1)).r]
      by_cases hi1 : i + 1 = k + 1
      · have hik_eq : i = k := Nat.succ_inj.mp hi1
        subst hik_eq
        have h1 : ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ (i + 1)).r⟫_ℝ = 0 :=
          h_rk_orth i (Nat.lt_succ_self i)
        have h2 : ⟪(hscgRun A M b x₀ (i + 1)).rTilde, (hscgRun A M b x₀ (i + 1)).r⟫_ℝ =
            (hscgRun A M b x₀ (i + 1)).ν :=
          (hscgRun_nu_eq A M b x₀ (i + 1)).symm
        rw [h1, h2, zero_sub] at hlin
        have hsr_val :
            ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ (i + 1)).rTilde⟫_ℝ =
              -((hscgRun A M b x₀ (i + 1)).ν / (hscgRun A M b x₀ i).α) := by
          apply eq_of_sub_eq_zero
          rw [sub_neg_eq_add]
          apply mul_left_cancel₀ hαi_ne
          rw [mul_zero, mul_add, hlin, mul_div_cancel₀ _ hαi_ne, neg_add_cancel]
        have hβ_val :
            (hscgRun A M b x₀ (i + 1)).β *
              ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ i).p⟫_ℝ =
              (hscgRun A M b x₀ (i + 1)).ν / (hscgRun A M b x₀ i).α := by
          have hβ_eq : (hscgRun A M b x₀ (i + 1)).β =
              (hscgRun A M b x₀ (i + 1)).ν / (hscgRun A M b x₀ i).ν := rfl
          have hμ_eq : ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ i).p⟫_ℝ =
              (hscgRun A M b x₀ i).μ := by
            rw [real_inner_comm, hscgRun_mu_eq]
          have hα_eq : (hscgRun A M b x₀ i).α =
              (hscgRun A M b x₀ i).ν / (hscgRun A M b x₀ i).μ :=
            hscgRun_alpha_eq A M b x₀ i
          rw [hβ_eq, hμ_eq, hα_eq]
          field_simp [hnbi.1, hnbi.2]
        rw [← hscgRun_succ, hsr_val, hβ_val]
        ring
      · have hi1_lt : i + 1 < k + 1 := Nat.lt_of_le_of_ne hik hi1
        have h1 : ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ = 0 :=
          h_rk_orth i hik
        have h2 : ⟪(hscgRun A M b x₀ (i + 1)).rTilde, (hscgRun A M b x₀ (k + 1)).r⟫_ℝ = 0 :=
          h_rk_orth (i + 1) hi1_lt
        rw [h1, h2, sub_zero] at hlin
        have hsr_zero :
            ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ (k + 1)).rTilde⟫_ℝ = 0 :=
          (mul_eq_zero.mp hlin).resolve_left hαi_ne
        have hik_lt : i < k := Nat.lt_succ_iff.mp hi1_lt
        have hsp_zero : ⟪(hscgRun A M b x₀ i).s, (hscgRun A M b x₀ k).p⟫_ℝ = 0 := by
          rw [hscgRun_s_eq, hAsym, ← hscgRun_s_eq]
          exact (ihk i k hik_lt (Nat.le_refl k)).2
        rw [← hscgRun_succ, hsr_zero, hsp_zero, mul_zero, add_zero]
    intro i j hij hjk
    by_cases hj : j = k + 1
    · subst hj
      exact ⟨h_rk_orth i hij, h_p_orth i hij⟩
    · exact ihk i j hij (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hjk hj))

/-- Exact-arithmetic CG orthogonality: when `A` and `M` are symmetric and no breakdown occurs
before iteration `k` (`∀ j < k, ν_j ≠ 0 ∧ μ_j ≠ 0`), for all `0 ≤ i < j ≤ k`, the residuals are
`M⁻¹`-orthogonal (`⟪r̃_i, r_j⟫ = 0`) and the search directions are `A`-conjugate
(`⟪p_i, s_j⟫ = 0`, where `s_j = A p_j`). -/
theorem hscgRun_orthog {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hnb : ∀ j < k, (hscgRun A M b x₀ j).ν ≠ 0 ∧ (hscgRun A M b x₀ j).μ ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ k →
      ⟪(hscgRun A M b x₀ i).rTilde, (hscgRun A M b x₀ j).r⟫_ℝ = 0 ∧
        ⟪(hscgRun A M b x₀ i).p, (hscgRun A M b x₀ j).s⟫_ℝ = 0 :=
  hscgRun_orthog_aux hA hM b x₀ k hnb

/-- Exact `μ`-gap vanishing (Section 4.3): when `A` and `M` are symmetric and no breakdown occurs
before iteration `k ≥ 1`, `μ_k = σ_k` in exact arithmetic. -/
theorem pipePRCGRun_mu_eq_sigma {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm)
    (b x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k)
    (hnb : ∀ j < k, (pipePRCGRun A M b x₀ j).nu ≠ 0 ∧ (pipePRCGRun A M b x₀ j).mu ≠ 0) :
    (pipePRCGRun A M b x₀ k).mu = (pipePRCGRun A M b x₀ k).sigma := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  have hnb_hs : ∀ j < m + 1, (hscgRun A M b x₀ j).ν ≠ 0 ∧ (hscgRun A M b x₀ j).μ ≠ 0 := by
    intro j hj
    have heq := pipePRCGRun_eq_hscgRun hM A b x₀ j
    dsimp only at heq
    rw [← heq.2.2.2.2.2.1, ← heq.2.2.2.2.2.2.1]
    exact hnb j hj
  have horth := (hscgRun_orthog hA hM b x₀ (m + 1) hnb_hs m (m + 1)
    (Nat.lt_succ_self m) (Nat.le_refl _)).2
  have heq_m := pipePRCGRun_eq_hscgRun hM A b x₀ m
  have heq_m1 := pipePRCGRun_eq_hscgRun hM A b x₀ (m + 1)
  dsimp only at heq_m heq_m1
  have hpm_sm1 :
      ⟪(pipePRCGRun A M b x₀ m).p, (pipePRCGRun A M b x₀ (m + 1)).s⟫_ℝ = 0 := by
    rw [heq_m.2.2.2.1, heq_m1.2.2.2.2.1]
    exact horth
  rw [pipePRCGRun_succ, pipePRCGStep_mu, pipePRCGStep_p, inner_add_left, real_inner_smul_left,
    ← pipePRCGStep_sigma, ← pipePRCGRun_succ, hpm_sm1, mul_zero, add_zero]

end EquivalenceAndOrthogonality

/-! ### Non-trivial concrete witness on `Fin 2` -/

section NonVacuity

/-- Non-trivial `Fin 2` witness: there exist a non-diagonal `2 × 2` symmetric positive definite
matrix `A`, a non-identity symmetric positive definite preconditioner `M`, right-hand side `b`,
and `x₀ = 0` with non-breakdown at iterations `0` and `1` such that `r_1 ≠ 0`, `ν'_1 = ν_1`,
`w'_1 = w_1`, and `μ_1 = σ_1`. -/
theorem exists_pipePRCG_nontrivial_fin_two :
    ∃ (A M : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ M.PosDef ∧
      A 0 1 ≠ 0 ∧ M ≠ 1 ∧ x₀ = 0 ∧
      (pipePRCGRun A M b x₀ 0).nu ≠ 0 ∧ (pipePRCGRun A M b x₀ 0).mu ≠ 0 ∧
      (pipePRCGRun A M b x₀ 1).nu ≠ 0 ∧ (pipePRCGRun A M b x₀ 1).mu ≠ 0 ∧
      (pipePRCGRun A M b x₀ 1).r ≠ 0 ∧
      (pipePRCGRun A M b x₀ 1).nuPrime = (pipePRCGRun A M b x₀ 1).nu ∧
      (pipePRCGRun A M b x₀ 1).wPrime = (pipePRCGRun A M b x₀ 1).w ∧
      (pipePRCGRun A M b x₀ 1).mu = (pipePRCGRun A M b x₀ 1).sigma := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hAsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hMsym : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hApos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hAsym)
      fun v hv ↦ ?_
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
    have hcalc : star v ⬝ᵥ (A *ᵥ v) = (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_apply]
      change v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) =
        (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2
      have h00 : A 0 0 = 2 := rfl
      have h01 : A 0 1 = 1 := rfl
      have h10 : A 1 0 = 1 := rfl
      have h11 : A 1 1 = 2 := rfl
      rw [h00, h01, h10, h11]
      ring
    rw [hcalc]
    rcases hv' with h0 | h1
    · positivity
    · positivity
  have hMpos : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMsym)
      fun v hv ↦ ?_
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
    have hcalc : star v ⬝ᵥ (M *ᵥ v) = 2 * (v 0) ^ 2 + (v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_apply]
      change v 0 * (M 0 0 * v 0 + M 0 1 * v 1) + v 1 * (M 1 0 * v 0 + M 1 1 * v 1) =
        2 * v 0 ^ 2 + v 1 ^ 2
      have h00 : M 0 0 = 2 := rfl
      have h01 : M 0 1 = 0 := rfl
      have h10 : M 1 0 = 0 := rfl
      have h11 : M 1 1 = 1 := rfl
      rw [h00, h01, h10, h11]
      ring
    rw [hcalc]
    rcases hv' with h0 | h1
    · positivity
    · positivity
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    have hmul : M * Matrix.diagonal ![1 / 2, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
    exact Matrix.inv_eq_right_inv hmul
  have hr0 : (pipePRCGRun A M b x₀ 0).r = b := by
    simp only [pipePRCGRun_zero, pipePRCGInit_r, x₀, map_zero, sub_zero]
  have hrT0 : (pipePRCGRun A M b x₀ 0).rTilde = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [pipePRCGRun_rTilde_eq, hr0, hMinv]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [b, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp0 : (pipePRCGRun A M b x₀ 0).p = WithLp.toLp 2 ![1 / 2, 0] := by
    simpa [pipePRCGRun_zero, pipePRCGInit_p] using hrT0
  have hs0 : (pipePRCGRun A M b x₀ 0).s = WithLp.toLp 2 ![1, 1 / 2] := by
    rw [pipePRCGRun_s_eq, hp0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      norm_num [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnu0 : (pipePRCGRun A M b x₀ 0).nu = 1 / 2 := by
    have hdef : (pipePRCGRun A M b x₀ 0).nu =
        ⟪(pipePRCGRun A M b x₀ 0).rTilde, (pipePRCGRun A M b x₀ 0).r⟫_ℝ := rfl
    rw [hdef, hrT0, hr0, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hmu0 : (pipePRCGRun A M b x₀ 0).mu = 1 / 2 := by
    have hdef : (pipePRCGRun A M b x₀ 0).mu =
        ⟪(pipePRCGRun A M b x₀ 0).p, (pipePRCGRun A M b x₀ 0).s⟫_ℝ := rfl
    rw [hdef, hp0, hs0, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have halpha0 : (pipePRCGRun A M b x₀ 0).alpha = 1 := by
    have hdef : (pipePRCGRun A M b x₀ 0).alpha =
        (pipePRCGRun A M b x₀ 0).nu / (pipePRCGRun A M b x₀ 0).mu := rfl
    rw [hdef, hnu0, hmu0]
    norm_num
  have hr1 : (pipePRCGRun A M b x₀ 1).r = WithLp.toLp 2 ![0, -(1 / 2)] := by
    rw [pipePRCGRun_succ, pipePRCGStep_r, hr0, hs0, halpha0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> norm_num [b]
  have hrT1 : (pipePRCGRun A M b x₀ 1).rTilde = WithLp.toLp 2 ![0, -(1 / 2)] := by
    rw [pipePRCGRun_rTilde_eq, hr1, hMinv]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnu1 : (pipePRCGRun A M b x₀ 1).nu = 1 / 4 := by
    have hdef : (pipePRCGRun A M b x₀ 1).nu =
        ⟪(pipePRCGRun A M b x₀ 1).rTilde, (pipePRCGRun A M b x₀ 1).r⟫_ℝ := rfl
    rw [hdef, hrT1, hr1, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hbeta1 : (pipePRCGRun A M b x₀ 1).beta = 1 / 2 := by
    have hnuP1 : (pipePRCGRun A M b x₀ 1).nuPrime = (pipePRCGRun A M b x₀ 1).nu :=
      pipePRCGRun_nuPrime_eq_nu hMsym A b x₀ 1
    have hdef : (pipePRCGRun A M b x₀ 1).beta =
        (pipePRCGRun A M b x₀ 1).nuPrime / (pipePRCGRun A M b x₀ 0).nu := rfl
    rw [hdef, hnuP1, hnu1, hnu0]
    norm_num
  have hp1 : (pipePRCGRun A M b x₀ 1).p = WithLp.toLp 2 ![1 / 4, -(1 / 2)] := by
    rw [pipePRCGRun_succ, pipePRCGStep_p, ← pipePRCGRun_succ, hrT1, hbeta1, hp0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> norm_num
  have hs1 : (pipePRCGRun A M b x₀ 1).s = WithLp.toLp 2 ![0, -(3 / 4)] := by
    rw [pipePRCGRun_s_eq, hp1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      norm_num [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmu1 : (pipePRCGRun A M b x₀ 1).mu = 3 / 8 := by
    have hdef : (pipePRCGRun A M b x₀ 1).mu =
        ⟪(pipePRCGRun A M b x₀ 1).p, (pipePRCGRun A M b x₀ 1).s⟫_ℝ := rfl
    rw [hdef, hp1, hs1, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hnb1 : ∀ j < 1, (pipePRCGRun A M b x₀ j).nu ≠ 0 ∧
      (pipePRCGRun A M b x₀ j).mu ≠ 0 := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [hnu0, hmu0]
    exact ⟨by norm_num, by norm_num⟩
  refine ⟨A, M, b, x₀, hApos, hMpos, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    pipePRCGRun_nuPrime_eq_nu hMsym A b x₀ 1,
    pipePRCGRun_wPrime_eq_w A M b x₀ 1,
    pipePRCGRun_mu_eq_sigma hAsym hMsym b x₀ (le_refl 1) hnb1⟩
  · simp [A]
  · intro hM1
    have h00 := congr_fun (congr_fun hM1 0) 0
    simp [M] at h00
  · rw [hnu0]; norm_num
  · rw [hmu0]; norm_num
  · rw [hnu1]; norm_num
  · rw [hmu1]; norm_num
  · intro hr_zero
    have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hr_zero) 1
    rw [hr1] at h1
    norm_num at h1

end NonVacuity

end Papers.arxiv_2409_16796
