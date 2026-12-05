module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2411_13531.NonlinearFormulation
public import Papers.arxiv_2411_13531.PerturbationAnalysis

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# DEIM Hyper-Reduction and Online Algorithms 1–3

Formalization of Section 3.2.1 (`\S 3.2.1`) and Appendix D (Algorithms 1–3) of Frame and Towne
(arXiv:2411.13531, 2025-10-30):

1. **Locality & DEIM hyper-reduction (§3.2.1)**: `Papers.arxiv_2411_13531.componentwiseMap`,
   `Papers.arxiv_2411_13531.localComponentMap`,
   `Papers.arxiv_2411_13531.stencil_conjTranspose_complexDeimSelection_mulVec`,
   `Papers.arxiv_2411_13531.deimLift`, `Papers.arxiv_2411_13531.deimApprox`,
   `Papers.arxiv_2411_13531.spodSampleMatrix`, `Papers.arxiv_2411_13531.sampledNonlinearity`,
   `Papers.arxiv_2411_13531.deim_nonlinearity_commutation`, `Papers.arxiv_2411_13531.ssopDeimN`,
   `Papers.arxiv_2411_13531.ssopDeimM`, repaired
   `Papers.arxiv_2411_13531.deimNonlinearSSOP`, exact consistency with
   `Papers.arxiv_2411_13531.nonlinearSpatialSSOP`, and exact
   full-trajectory subspace recovery
   (`Papers.arxiv_2411_13531.deimNonlinearSSOP_eq_exact_of_subspace_trunc`).
2. **Online Algorithms 2 & 3 and fixed-point equivalence (Appendix D)**:
`Papers.arxiv_2411_13531.alg2ConstTerm`,
   `Papers.arxiv_2411_13531.alg3DeimTerm`,
   `Papers.arxiv_2411_13531.deimNonlinearSSOP_eq_alg2_add_alg3`, and
   `Papers.arxiv_2411_13531.isFixedPoint_deimNonlinearSSOP_iff`.
3. **Nontrivial joint `Fin 2` witness & source discrepancy verifications**:
   `Papers.arxiv_2411_13531.hyperReduction_deim_witness_fin_two`,
   `Papers.arxiv_2411_13531.deim_selection_transpose_line480_discrepancy`,
   and `Papers.arxiv_2411_13531.deimNonlinearSSOP_line505_discrepancy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section `\label{sec:nonlinear:deim}` (lines 476–508):
  - Locality & DEIM approximation (`Papers.arxiv_2411_13531.componentwiseMap`,
    `Papers.arxiv_2411_13531.localComponentMap`,
    `Papers.arxiv_2411_13531.stencil_conjTranspose_complexDeimSelection_mulVec`,
    `Papers.arxiv_2411_13531.deimLift`, `Papers.arxiv_2411_13531.deimApprox`).
  - `\eqref{eq:nonlinear:deim:aprx1}`–`\eqref{eq:nonlinear:deim:aprx2}`
    (`Papers.arxiv_2411_13531.spodSampleMatrix`,
    `Papers.arxiv_2411_13531.sampledNonlinearity`,
    `Papers.arxiv_2411_13531.deim_nonlinearity_commutation`).
  - `\eqref{eq:nonlinear:deim:matrix1}`–`\eqref{eq:nonlinear:deim:system}`
    (`Papers.arxiv_2411_13531.ssopDeimN`,
    `Papers.arxiv_2411_13531.ssopDeimM`, `Papers.arxiv_2411_13531.deimNonlinearSSOP`,
    `Papers.arxiv_2411_13531.deimNonlinearSSOP_eq_nonlinearSpatialSSOP`,
    `Papers.arxiv_2411_13531.deimNonlinearSSOP_eq_exact_of_subspace_trunc`).
- Appendix `\label{app:algorithms}` (lines 1071–1175): Algorithms 1–3
  (`Papers.arxiv_2411_13531.alg2ConstTerm`,
  `Papers.arxiv_2411_13531.alg3DeimTerm`,
  `Papers.arxiv_2411_13531.deimNonlinearSSOP_eq_alg2_add_alg3`,
  `Papers.arxiv_2411_13531.isFixedPoint_deimNonlinearSSOP_iff`).

## Formalization Notes

- **DEIM sampling matrix transpose (Section 3.2.1, line 480)**: writing
  $\mathbf{P}^n = [\boldsymbol{e}_{s_1}, \dots, \boldsymbol{e}_{s_{p_2}}]^T \in
  \mathbb{R}^{p_2 \times N_x}$ contradicts $\mathbf{P}^{nT} \in \mathbb{R}^{p_2 \times N_x}$
  (`Papers.arxiv_2411_13531.deim_selection_transpose_line480_discrepancy`).
- **Inverse DFT scaling in DEIM formulas (Section 3.2.1, lines 485, 490, 507)**: omitting
  $N_\omega^{-1}$ inside `\eqref{eq:SPOD:SPOD_st_rep}` scales the decoded state by $N_\omega$
  before applying $\boldsymbol{n}$ (`Papers.arxiv_2411_13531.sampledNonlinearity_eq_invDFT`).
- **DEIM ROM equation (Section 3.2.1, line 505)**: `\eqref{eq:nonlinear:deim:system}` omits
  $\mathbf{W}$ in $\mathbf{\Phi}^* \mathbf{W} \boldsymbol{q}_0$, omits $\sum_l$ and $N_\omega^{-1}$
  scaling on the nonlinear transient sum, and uses $+$ instead of $-$ on the nonlinear transient
  term (`Papers.arxiv_2411_13531.deimNonlinearSSOP_line505_discrepancy`).
-/

@[expose] public section

open NormedSpace PaperLib
open scoped BigOperators ComplexOrder Matrix MatrixOrder ZMod

namespace Papers.arxiv_2411_13531

/-! ### 1. DEIM Hyper-Reduction and Algorithms 1–3 (§3.2.1, Appendix D) -/

section DeimHyperReduction

/-- Uniform componentwise evaluation $n_i(q) = \varphi(q_i)$ on `Fin N → ℂ`. -/
def componentwiseMap {N : ℕ} (φ : ℂ → ℂ) (q : Fin N → ℂ) : Fin N → ℂ := fun i ↦ φ (q i)

/-- Definitional formula for `Papers.arxiv_2411_13531.componentwiseMap`. -/
theorem componentwiseMap_def {N : ℕ} (φ : ℂ → ℂ) (q : Fin N → ℂ) :
    componentwiseMap φ q = fun i ↦ φ (q i) := rfl

@[simp, grind =]
theorem componentwiseMap_apply {N : ℕ} (φ : ℂ → ℂ) (q : Fin N → ℂ) (i : Fin N) :
    componentwiseMap φ q i = φ (q i) := rfl

/-- Position-dependent componentwise evaluation $n_i(q) = \varphi_i(q_i)$ on `Fin N → ℂ`. -/
def localComponentMap {N : ℕ} (φ : Fin N → ℂ → ℂ) (q : Fin N → ℂ) : Fin N → ℂ :=
  fun i ↦ φ i (q i)

/-- Definitional formula for `Papers.arxiv_2411_13531.localComponentMap`. -/
theorem localComponentMap_def {N : ℕ} (φ : Fin N → ℂ → ℂ) (q : Fin N → ℂ) :
    localComponentMap φ q = fun i ↦ φ i (q i) := rfl

@[simp, grind =]
theorem localComponentMap_apply {N : ℕ} (φ : Fin N → ℂ → ℂ) (q : Fin N → ℂ) (i : Fin N) :
    localComponentMap φ q i = φ i (q i) := rfl

/-- Selection matrix `(Matrix.complexDeimSelection s)ᴴ` commutes with uniform componentwise
nonlinearities: $P^{n*} (\varphi \circ q) = \varphi \circ (P^{n*} q)$. -/
theorem conjTranspose_complexDeimSelection_mulVec_componentwiseMap {Nx p2 : ℕ}
    (s : Fin p2 → Fin Nx) (φ : ℂ → ℂ) (q : Fin Nx → ℂ) :
    (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ componentwiseMap φ q =
      componentwiseMap φ ((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ q) := by
  ext j; simp [Matrix.conjTranspose_complexDeimSelection_mulVec]

/-- Selection matrix `(Matrix.complexDeimSelection s)ᴴ` commutes with position-dependent
componentwise nonlinearities along the sampled coordinates `s`. -/
theorem conjTranspose_complexDeimSelection_mulVec_localComponentMap {Nx p2 : ℕ}
    (s : Fin p2 → Fin Nx) (φ : Fin Nx → ℂ → ℂ) (q : Fin Nx → ℂ) :
    (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ localComponentMap φ q =
      localComponentMap (fun j ↦ φ (s j)) ((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ q) := by
  ext j; simp [Matrix.conjTranspose_complexDeimSelection_mulVec]

/-- Stencil sampling locality: sampling $n_i(q) = \psi(q_i, (D q)_i)$ depends only on the sampled
state `P^{n*} q` and the sampled derivative `(P^{n*} D) q`. -/
theorem stencil_conjTranspose_complexDeimSelection_mulVec {Nx p2 : ℕ}
    (s : Fin p2 → Fin Nx) (D : Matrix (Fin Nx) (Fin Nx) ℂ) (ψ : ℂ → ℂ → ℂ) (q : Fin Nx → ℂ) :
    (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ (fun i ↦ ψ (q i) ((D *ᵥ q) i)) =
      fun j ↦ ψ (((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ q) j)
        ((((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ * D) *ᵥ q) j) := by
  ext j
  simp only [Matrix.conjTranspose_complexDeimSelection_mulVec, ← Matrix.mulVec_mulVec]
  rfl

/-- DEIM oblique lifting operator $U^n (P^{n*} U^n)^{-1} \in \mathbb{C}^{N_x \times p_2}$. -/
noncomputable def deimLift {Nx p2 : ℕ} (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) :
    Matrix (Fin Nx) (Fin p2) ℂ := Un * (Pnᴴ * Un)⁻¹

/-- Definitional formula for `Papers.arxiv_2411_13531.deimLift`. -/
theorem deimLift_def {Nx p2 : ℕ} (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) :
    deimLift Un Pn = Un * (Pnᴴ * Un)⁻¹ := rfl

/-- DEIM state-space approximation $U^n (P^{n*} U^n)^{-1} P^{n*} n(q)$ via
`Matrix.complexDeimProj`. -/
noncomputable def deimApprox {Nx p2 : ℕ} (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (q : Fin Nx → ℂ) : Fin Nx → ℂ :=
  Matrix.complexDeimProj Un Pn *ᵥ n q

/-- Definitional formula for `Papers.arxiv_2411_13531.deimApprox`. -/
theorem deimApprox_def {Nx p2 : ℕ} (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ)
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (q : Fin Nx → ℂ) :
    deimApprox Un Pn n q = Matrix.complexDeimProj Un Pn *ᵥ n q := rfl

/-- For a uniform componentwise nonlinearity `componentwiseMap φ`,
`Papers.arxiv_2411_13531.deimApprox` evaluates
$\varphi$ only at the $p_2$ sampled coordinates `s` and lifts via
`Papers.arxiv_2411_13531.deimLift`. -/
theorem deimApprox_eq_deimLift_componentwiseMap {Nx p2 : ℕ} (Un : Matrix (Fin Nx) (Fin p2) ℂ)
    (s : Fin p2 → Fin Nx) (φ : ℂ → ℂ) (q : Fin Nx → ℂ) :
    deimApprox Un (Matrix.complexDeimSelection s) (componentwiseMap φ) q =
      deimLift Un (Matrix.complexDeimSelection s) *ᵥ
        componentwiseMap φ ((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ q) := by
  rw [deimApprox_def, Matrix.complexDeimProj_def, ← Matrix.mulVec_mulVec, deimLift_def,
    conjTranspose_complexDeimSelection_mulVec_componentwiseMap]

/-- Exact DEIM recovery when `n q` lies in `col(Un)` and `Pnᴴ * Un` is invertible. -/
theorem deimApprox_eq_self_of_mem_range {Nx p2 : ℕ} {Un Pn : Matrix (Fin Nx) (Fin p2) ℂ}
    (hInv : IsUnit (Pnᴴ * Un)) {n : (Fin Nx → ℂ) → (Fin Nx → ℂ)} {q : Fin Nx → ℂ}
    (hn : n q ∈ LinearMap.range Un.mulVecLin) : deimApprox Un Pn n q = n q := by
  rw [deimApprox_def]; exact Matrix.complexDeimProj_mulVec_eq_self_of_mem_range hInv hn

/-- DEIM interpolation exactness at the sampled coordinates when `Pnᴴ * Un` is invertible. -/
theorem conjTranspose_complexDeimSelection_deimApprox {Nx p2 : ℕ}
    {Un : Matrix (Fin Nx) (Fin p2) ℂ} (s : Fin p2 → Fin Nx)
    (hInv : IsUnit ((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ * Un))
    (n : (Fin Nx → ℂ) → (Fin Nx → ℂ)) (q : Fin Nx → ℂ) :
    (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ
        deimApprox Un (Matrix.complexDeimSelection s) n q =
      (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ n q := by
  rw [deimApprox_def]; exact Matrix.complexDeimProj_interp_eq hInv (n q)

/-- Sampled SPOD mode matrix $S_k = P^{n*} \Psi_k \in \mathbb{C}^{p_2 \times r_k}$. -/
noncomputable def spodSampleMatrix {Nx p2 rk : ℕ} (s : Fin p2 → Fin Nx)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) : Matrix (Fin p2) (Fin rk) ℂ :=
  (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ * Ψk

/-- Definitional formula for `Papers.arxiv_2411_13531.spodSampleMatrix`. -/
theorem spodSampleMatrix_def {Nx p2 rk : ℕ} (s : Fin p2 → Fin Nx)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) :
    spodSampleMatrix s Ψk = (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ * Ψk := rfl

/-- `Papers.arxiv_2411_13531.spodSampleMatrix s Ψk` extracts the rows of `Ψk` indexed by `s`. -/
theorem spodSampleMatrix_eq_submatrix {Nx p2 rk : ℕ} (s : Fin p2 → Fin Nx)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) : spodSampleMatrix s Ψk = Ψk.submatrix s id := by
  rw [spodSampleMatrix_def, Matrix.conjTranspose_complexDeimSelection_mul]

/-- Linear matrix action commutes with `Papers.arxiv_2411_13531.spodDecoder`. -/
theorem mulVec_spodDecoder {Nω Nx Ny : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (M : Matrix (Fin Ny) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Δt T : ℝ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (j : ZMod Nω) :
    M *ᵥ spodDecoder r Ψ Δt T a j = spodDecoder r (fun k ↦ M * Ψ k) Δt T a j := by
  simp only [spodDecoder_apply, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_mulVec]

/-- Applying `P^{n*}` to `spodDecoder r Ψ` reduces to `spodDecoder` on `S_k = P^{n*} Ψ_k`. -/
theorem conjTranspose_complexDeimSelection_spodDecoder {Nω Nx p2 : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (s : Fin p2 → Fin Nx)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (j : ZMod Nω) :
    (Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ *ᵥ spodDecoder r Ψ Δt T a j =
      spodDecoder r (fun k ↦ spodSampleMatrix s (Ψ k)) Δt T a j :=
  mulVec_spodDecoder r _ Ψ Δt T a j

/-- Sampled frequency-domain nonlinearity
$\hat{n}_k^s(a) = \mathrm{DFT}_k[j \mapsto n_s(d_j^{x,t}(S; a))]$ using the $N_\omega^{-1}$-scaled
inverse DFT via `Papers.arxiv_2411_13531.spodDecoder`. -/
noncomputable def sampledNonlinearity {Nω p2 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ) (Δt T : ℝ)
    (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    Fin p2 → ℂ := 𝓕 (fun j : ZMod Nω ↦ ns (spodDecoder r S Δt T a j)) k

/-- Definitional formula for `Papers.arxiv_2411_13531.sampledNonlinearity`. -/
theorem sampledNonlinearity_def {Nω p2 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ) (Δt T : ℝ)
    (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    sampledNonlinearity r S Δt T ns a k =
      𝓕 (fun j : ZMod Nω ↦ ns (spodDecoder r S Δt T a j)) k := rfl

/-- Identification of `Papers.arxiv_2411_13531.sampledNonlinearity` with
`𝓕 (j ↦ ns (𝓕⁻ (l ↦ S l *ᵥ a l) j))`. -/
theorem sampledNonlinearity_eq_invDFT {Nω p2 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ))
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    sampledNonlinearity r S Δt T ns a k =
      𝓕 (fun j : ZMod Nω ↦ ns (𝓕⁻ (fun l ↦ S l *ᵥ a l) j)) k := by
  rw [sampledNonlinearity_def]
  rw [show (fun j : ZMod Nω ↦ ns (spodDecoder r S Δt T a j)) =
      fun j : ZMod Nω ↦ ns (𝓕⁻ (fun l ↦ S l *ᵥ a l) j) from
    funext fun j ↦ congrArg ns (spodDecoder_eq_invDFT r S hΔt hT a j)]

private lemma dft_mulVec {Nω m n : ℕ} [NeZero Nω] (M : Matrix (Fin n) (Fin m) ℂ)
    (x : ZMod Nω → Fin m → ℂ) (k : ZMod Nω) :
    𝓕 (fun j : ZMod Nω ↦ M *ᵥ x j) k = M *ᵥ 𝓕 x k := by
  simp only [ZMod.dft_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- **DEIM-DFT commutation identity**: evaluating `deimApprox` on `spodDecoder` and taking
`DFT_k` factors out the time-independent DEIM lift `U^n (P^{n*} U^n)^{-1}` applied to
`Papers.arxiv_2411_13531.sampledNonlinearity` along `S_l = P^{n*} Ψ_l`. -/
theorem deim_nonlinearity_commutation {Nω Nx p2 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Un : Matrix (Fin Nx) (Fin p2) ℂ) (s : Fin p2 → Fin Nx)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ) (φ : ℂ → ℂ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    nlFreqFromSpod r Ψ Δt T
        (deimApprox Un (Matrix.complexDeimSelection s) (componentwiseMap φ)) a k =
      deimLift Un (Matrix.complexDeimSelection s) *ᵥ
        sampledNonlinearity r (fun l ↦ spodSampleMatrix s (Ψ l)) Δt T (componentwiseMap φ) a k := by
  rw [nlFreqFromSpod_def, sampledNonlinearity_def]
  have hfn : (fun j : ZMod Nω ↦ deimApprox Un (Matrix.complexDeimSelection s)
        (componentwiseMap φ) (spodDecoder r Ψ Δt T a j)) =
      fun j : ZMod Nω ↦ deimLift Un (Matrix.complexDeimSelection s) *ᵥ
        componentwiseMap φ (spodDecoder r (fun l ↦ spodSampleMatrix s (Ψ l)) Δt T a j) := by
    funext j
    rw [deimApprox_eq_deimLift_componentwiseMap, conjTranspose_complexDeimSelection_spodDecoder]
  rw [hfn, dft_mulVec]

/-- DEIM-reduced SPOD nonlinear operator
$N_k = \Psi_k^* W \hat{Q}_k G_k^+ U^n (P^{n*} U^n)^{-1} \in \mathbb{C}^{r_k \times p_2}$. -/
noncomputable def ssopDeimN {Nx Nd p2 rk : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) : Matrix (Fin rk) (Fin p2) ℂ :=
  Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk * deimLift Un Pn

/-- Definitional formula for `Papers.arxiv_2411_13531.ssopDeimN`. -/
theorem ssopDeimN_def {Nx Nd p2 rk : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) :
    ssopDeimN W Ψk Qhatk Gk Un Pn = Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk * deimLift Un Pn := rfl

/-- Identification of `Papers.arxiv_2411_13531.ssopDeimN` with `Papers.arxiv_2411_13531.ssopE`
evaluated on `deimLift Un Pn`. -/
theorem ssopDeimN_eq_ssopE {Nx Nd p2 rk : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) :
    ssopDeimN W Ψk Qhatk Gk Un Pn = ssopE W Ψk Qhatk Gk (deimLift Un Pn) := rfl

/-- DEIM-reduced intermediary-basis nonlinear operator
$M_k = \Phi^* W \hat{Q}_k G_k^+ U^n (P^{n*} U^n)^{-1} \in \mathbb{C}^{p_1 \times p_2}$. -/
noncomputable def ssopDeimM {Nx Nd p1 p2 : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) : Matrix (Fin p1) (Fin p2) ℂ :=
  Φᴴ * W * Qhatk * Matrix.wPinv W Gk * deimLift Un Pn

/-- Definitional formula for `Papers.arxiv_2411_13531.ssopDeimM`. -/
theorem ssopDeimM_def {Nx Nd p1 p2 : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) :
    ssopDeimM W Φ Qhatk Gk Un Pn = Φᴴ * W * Qhatk * Matrix.wPinv W Gk * deimLift Un Pn := rfl

/-- Identification of `Papers.arxiv_2411_13531.ssopDeimM` with `Papers.arxiv_2411_13531.ssopJ`
evaluated on `deimLift Un Pn`. -/
theorem ssopDeimM_eq_ssopJ {Nx Nd p1 p2 : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Qhatk Gk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) :
    ssopDeimM W Φ Qhatk Gk Un Pn = ssopJ W Φ Qhatk Gk (deimLift Un Pn) := rfl

private lemma col_mul_mem_range_of_col_mem_range {Nx Nd p2 : ℕ}
    {G : Matrix (Fin Nx) (Fin Nd) ℂ} {Un : Matrix (Fin Nx) (Fin p2) ℂ}
    (C : Matrix (Fin p2) (Fin p2) ℂ) (hcol : ∀ j : Fin p2, Un.col j ∈ LinearMap.range G.mulVecLin)
    (j : Fin p2) : (Un * C).col j ∈ LinearMap.range G.mulVecLin := by
  have hcol_eq : (Un * C).col j = ∑ a : Fin p2, C a j • Un.col a := by
    ext i; simp [Matrix.col_apply, Matrix.mul_apply, mul_comm]
  rw [hcol_eq]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hcol a)

/-- Exactness of `Papers.arxiv_2411_13531.ssopDeimN` when $i \omega_k I - A$ and $G_k^* W G_k$ are
invertible and
every column of `Un` lies in $\mathrm{col}(G_k)$. -/
theorem ssopDeimN_eq_exact_of_mem_col {Nω Nx Nd p2 rk : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin rk) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ)
    (k : ZMod Nω) (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    (hcolUn : ∀ j : Fin p2,
      Un.col j ∈ LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    ssopDeimN W Ψk (Qhat k) (resolventResidualData A ω Qhat k) Un Pn =
      Ψkᴴ * W * resolventOp A ω k * deimLift Un Pn := by
  rw [ssopDeimN_eq_ssopE]
  exact ssopE_eq_exact_of_mem_col W A Ψk ω Qhat (deimLift Un Pn) k hRes hG fun j ↦
    col_mul_mem_range_of_col_mem_range _ hcolUn j

/-- Exactness of `Papers.arxiv_2411_13531.ssopDeimM` when $i \omega_k I - A$ and $G_k^* W G_k$ are
invertible and
every column of `Un` lies in $\mathrm{col}(G_k)$. -/
theorem ssopDeimM_eq_exact_of_mem_col {Nω Nx Nd p1 p2 : ℕ} (W A : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (ω : ZMod Nω → ℝ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ)
    (k : ZMod Nω) (hRes : IsUnit ((Complex.I * ω k) • 1 - A))
    (hG : IsUnit ((resolventResidualData A ω Qhat k)ᴴ * W * resolventResidualData A ω Qhat k))
    (hcolUn : ∀ j : Fin p2,
      Un.col j ∈ LinearMap.range (resolventResidualData A ω Qhat k).mulVecLin) :
    ssopDeimM W Φ (Qhat k) (resolventResidualData A ω Qhat k) Un Pn =
      Φᴴ * W * resolventOp A ω k * deimLift Un Pn :=
  ssopDeimN_eq_exact_of_mem_col W A Φ ω Qhat Un Pn k hRes hG hcolUn

/-- Repaired DEIM nonlinear SSOP right-hand side (with $\Phi^* W q_0$, $N_\omega^{-1}$ scaling on
both sums, and minus sign on the summed transient term):
$$E_k \hat{f}_k + N_k \hat{n}_k^s + H_k \Bigl(\Phi^* W q_0 -
\frac{1}{N_\omega} \sum_l J_l \hat{f}_l - \frac{1}{N_\omega} \sum_l M_l \hat{n}_l^s\Bigr).$$ -/
noncomputable def deimNonlinearSSOP {Nω Nx Nf p1 p2 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : Matrix (Fin rk) (Fin p2) ℂ) (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (nhatS : ZMod Nω → Fin p2 → ℂ)
    (k : ZMod Nω) : Fin rk → ℂ :=
  Ek *ᵥ fhat k + Nk *ᵥ nhatS k +
    Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, M l *ᵥ nhatS l)

/-- Definitional formula for `Papers.arxiv_2411_13531.deimNonlinearSSOP`. -/
theorem deimNonlinearSSOP_def {Nω Nx Nf p1 p2 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : Matrix (Fin rk) (Fin p2) ℂ) (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (nhatS : ZMod Nω → Fin p2 → ℂ)
    (k : ZMod Nω) :
    deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat nhatS k =
      Ek *ᵥ fhat k + Nk *ᵥ nhatS k +
        Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
          (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, M l *ᵥ nhatS l) := rfl

@[simp, grind =]
theorem deimNonlinearSSOP_apply {Nω Nx Nf p1 p2 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : Matrix (Fin rk) (Fin p2) ℂ) (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (nhatS : ZMod Nω → Fin p2 → ℂ)
    (k : ZMod Nω) :
    deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat nhatS k =
      Ek *ᵥ fhat k + Nk *ᵥ nhatS k +
        Hk *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l -
          (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, M l *ᵥ nhatS l) := rfl

/-- When `nhatS = 0`, `Papers.arxiv_2411_13531.deimNonlinearSSOP` reduces identically to
`Papers.arxiv_2411_13531.linearSSOP`. -/
theorem deimNonlinearSSOP_zero_nonlinearity {Nω Nx Nf p1 p2 rk : ℕ} [NeZero Nω]
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ek : Matrix (Fin rk) (Fin Nf) ℂ) (Hk : Matrix (Fin rk) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (Nk : Matrix (Fin rk) (Fin p2) ℂ) (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) :
    deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat 0 k = linearSSOP W Φ Ek Hk J q₀ fhat k := by
  simp [deimNonlinearSSOP_apply, linearSSOP_apply]

/-- **Exact consistency of `Papers.arxiv_2411_13531.deimNonlinearSSOP` with
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP`**:
when $i\omega_l I - A$ and $G_l^* W G_l$ are invertible and $\mathrm{col}(U^n) \subseteq
\mathrm{col}(G_l)$ at every frequency `l`, `Papers.arxiv_2411_13531.deimNonlinearSSOP` equals
`Papers.arxiv_2411_13531.nonlinearSpatialSSOP` evaluated on the DEIM-approximated frequency-domain
nonlinearity. -/
theorem deimNonlinearSSOP_eq_nonlinearSpatialSSOP {Nω Nx Nf Nd p1 p2 : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (Un : Matrix (Fin Nx) (Fin p2) ℂ)
    (s : Fin p2 → Fin Nx) (Δt T : ℝ) (φ : ℂ → ℂ)
    (Ek : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (Hk : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fhat : ZMod Nω → Fin Nf → ℂ) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hG : ∀ l : ZMod Nω,
      IsUnit ((resolventResidualData A (spodFreq Nω T) Qhat l)ᴴ * W *
        resolventResidualData A (spodFreq Nω T) Qhat l))
    (hcolUn : ∀ l : ZMod Nω, ∀ j : Fin p2,
      Un.col j ∈ LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat l).mulVecLin)
    (k : ZMod Nω) :
    let G : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ := resolventResidualData A (spodFreq Nω T) Qhat
    let R : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventOp A (spodFreq Nω T)
    let Pn : Matrix (Fin Nx) (Fin p2) ℂ := Matrix.complexDeimSelection s
    let Nk := ssopDeimN W (Ψ k) (Qhat k) (G k) Un Pn
    let M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ := fun l ↦ ssopDeimM W Φ (Qhat l) (G l) Un Pn
    let S : ∀ l : ZMod Nω, Matrix (Fin p2) (Fin (r l)) ℂ := fun l ↦ spodSampleMatrix s (Ψ l)
    let nhatS := sampledNonlinearity r S Δt T (componentwiseMap φ) a
    let nhatDeim := nlFreqFromSpod r Ψ Δt T (deimApprox Un Pn (componentwiseMap φ)) a
    deimNonlinearSSOP W Φ (Ek k) (Hk k) J Nk M q₀ fhat nhatS k =
      nonlinearSpatialSSOP W Φ (Ψ k) R (Ek k) (Hk k) J q₀ fhat nhatDeim k := by
  intro G R Pn Nk M S nhatS nhatDeim
  have hNk : Nk = (Ψ k)ᴴ * W * R k * deimLift Un Pn :=
    ssopDeimN_eq_exact_of_mem_col W A (Ψ k) (spodFreq Nω T) Qhat Un Pn k (hRes k) (hG k)
      (hcolUn k)
  have hMl (l : ZMod Nω) : M l = Φᴴ * W * R l * deimLift Un Pn :=
    ssopDeimM_eq_exact_of_mem_col W A Φ (spodFreq Nω T) Qhat Un Pn l (hRes l) (hG l)
      (hcolUn l)
  have hnDeim (l : ZMod Nω) : nhatDeim l = deimLift Un Pn *ᵥ nhatS l :=
    deim_nonlinearity_commutation r Un s Ψ Δt T φ a l
  rw [deimNonlinearSSOP_apply, nonlinearSpatialSSOP_apply, hNk, hnDeim k,
    Matrix.mulVec_mulVec (nhatS k) ((Ψ k)ᴴ * W * R k) (deimLift Un Pn)]
  have hsum : ∑ l : ZMod Nω, M l *ᵥ nhatS l = ∑ l : ZMod Nω, (Φᴴ * W * R l) *ᵥ nhatDeim l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hMl l, hnDeim l, Matrix.mulVec_mulVec (nhatS l) (Φᴴ * W * R l) (deimLift Un Pn)]
  rw [hsum]

/-- **Full-trajectory DEIM consistency (truncated SPOD rank `r k ≤ Nx`)**: when an exact ODE
trajectory `q` lies in the truncated SPOD basis, `deimApprox` recovers `n (qGrid j)` identically
(`n (qGrid j) ∈ col(Un)` and `IsUnit (P^{n*} U^n)`), and `col(B), col(Un) ⊆ col(G_l)`,
`Papers.arxiv_2411_13531.deimNonlinearSSOP` recovers `spodEncoder r W Ψ qGrid k` identically. -/
theorem deimNonlinearSSOP_eq_exact_of_subspace_trunc {Nω Nx Nf p2 : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W A : Matrix (Fin Nx) (Fin Nx) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (φ : ℂ → ℂ) (Φ : Matrix (Fin Nx) (Fin Nx) ℂ) (hΦ : Matrix.IsWOrthonormal W Φ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Ψfull : Matrix (Fin Nx) (Fin Nx) ℂ)
    (hΨfull : Matrix.IsWOrthonormal W Ψfull) (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Un : Matrix (Fin Nx) (Fin p2) ℂ) (s : Fin p2 → Fin Nx) (Δt T : ℝ) (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (f : ℝ → Fin Nf → ℂ)
    (hf : ∀ t : ℝ,
      f t = (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • fhat l)
    (q : ℝ → Fin Nx → ℂ) (hq : IsNonlinearODESol A B (componentwiseMap φ) q₀ f q)
    (nhat : ZMod Nω → Fin Nx → ℂ)
    (hn : ∀ t : ℝ, componentwiseMap φ (q t) =
      (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, Complex.exp (Complex.I * spodFreq Nω T l * t) • nhat l)
    (hRes : ∀ l : ZMod Nω, IsUnit ((Complex.I * spodFreq Nω T l) • 1 - A))
    (hGeom : ∀ k' : ZMod Nω,
      IsUnit (1 - NormedSpace.exp ((Δt : ℂ) • (A - (Complex.I * spodFreq Nω T k') • 1))))
    (hG : ∀ l : ZMod Nω,
      IsUnit ((resolventResidualData A (spodFreq Nω T) Qhat l)ᴴ * W *
        resolventResidualData A (spodFreq Nω T) Qhat l))
    (hcolB : ∀ l : ZMod Nω, ∀ j : Fin Nf,
      B.col j ∈ LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat l).mulVecLin)
    (hcolUn : ∀ l : ZMod Nω, ∀ j : Fin p2,
      Un.col j ∈ LinearMap.range (resolventResidualData A (spodFreq Nω T) Qhat l).mulVecLin)
    (hDeimInv : IsUnit ((Matrix.complexDeimSelection (𝕜 := ℂ) s)ᴴ * Un))
    (hExactQ : ∀ j : ZMod Nω,
      spodDecoder r Ψ Δt T (spodEncoder r W Ψ (fun m ↦ q (timeGrid Δt m))) j = q (timeGrid Δt j))
    (hExactN : ∀ j : ZMod Nω,
      componentwiseMap φ (q (timeGrid Δt j)) ∈ LinearMap.range Un.mulVecLin)
    (k : ZMod Nω) (hr : r k ≤ Nx)
    (hΨk : ∀ i (m : Fin (r k)), Ψ k i m = Ψfull i (Fin.castLE hr m)) :
    let G : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ := resolventResidualData A (spodFreq Nω T) Qhat
    let qGrid : ZMod Nω → Fin Nx → ℂ := fun j ↦ q (timeGrid Δt j)
    let aExact := spodEncoder r W Ψ qGrid
    let Pn : Matrix (Fin Nx) (Fin p2) ℂ := Matrix.complexDeimSelection s
    let Ek := ssopE W (Ψ k) (Qhat k) (G k) B
    let Hk := ssopH W A Ψfull Φ (r k) Δt T (spodFreq Nω T k)
    let J := fun l : ZMod Nω ↦ ssopJ W Φ (Qhat l) (G l) B
    let Nk := ssopDeimN W (Ψ k) (Qhat k) (G k) Un Pn
    let M := fun l : ZMod Nω ↦ ssopDeimM W Φ (Qhat l) (G l) Un Pn
    let S := fun l : ZMod Nω ↦ spodSampleMatrix s (Ψ l)
    deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat
        (sampledNonlinearity r S Δt T (componentwiseMap φ) aExact) k = aExact k := by
  intro G qGrid aExact Pn Ek Hk J Nk M S
  have hdeim := deimNonlinearSSOP_eq_nonlinearSpatialSSOP r W A Φ Ψ Qhat Un s Δt T φ
    (fun l ↦ ssopE W (Ψ l) (Qhat l) (G l) B)
    (fun l ↦ ssopH W A Ψfull Φ (r l) Δt T (spodFreq Nω T l))
    J q₀ fhat aExact hRes hG hcolUn k
  dsimp only at hdeim
  have hn_eq : nlFreqFromSpod r Ψ Δt T (deimApprox Un Pn (componentwiseMap φ)) aExact =
      nlFreqFromGrid (componentwiseMap φ) (𝓕 qGrid) := by
    ext l idx
    rw [nlFreqFromSpod_def, nlFreqFromGrid_def]
    have hfun : (fun j : ZMod Nω ↦
        deimApprox Un Pn (componentwiseMap φ) (spodDecoder r Ψ Δt T aExact j)) =
        fun j : ZMod Nω ↦ componentwiseMap φ (𝓕⁻ (𝓕 qGrid) j) := by
      funext j
      rw [hExactQ j, ZMod.dft.symm_apply_apply qGrid]
      exact deimApprox_eq_self_of_mem_range hDeimInv (hExactN j)
    rw [hfun]
  rw [hdeim, hn_eq]
  exact nonlinearSpatialSSOP_eq_exact_of_subspace_trunc r W A B (componentwiseMap φ) Φ hΦ Ψ
    Ψfull hΨfull Qhat Δt T hΔt hT q₀ fhat f hf q hq nhat hn hRes hGeom hG hcolB k hr hΨk

/-- Online constant term `c_k`:
$c_k = E_k \hat{f}_k + H_k (\Phi^* W q_0 - N_\omega^{-1} \sum_l J_l \hat{f}_l)$. -/
noncomputable def alg2ConstTerm {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (E : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fGrid : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) : Fin (r k) → ℂ :=
  let fhat := 𝓕 fGrid
  E k *ᵥ fhat k + H k *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ fhat l)

/-- Definitional formula for `Papers.arxiv_2411_13531.alg2ConstTerm`. -/
theorem alg2ConstTerm_def {Nω Nx Nf p1 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (E : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ) (q₀ : Fin Nx → ℂ)
    (fGrid : ZMod Nω → Fin Nf → ℂ) (k : ZMod Nω) :
    alg2ConstTerm r W Φ E H J q₀ fGrid k = E k *ᵥ 𝓕 fGrid k +
      H k *ᵥ (Φᴴ *ᵥ (W *ᵥ q₀) - (Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, J l *ᵥ 𝓕 fGrid l) := rfl

/-- Online DEIM nonlinear term `w_k(a)`: evaluates
$\hat{n}^s = \mathcal{F}(n_s \circ \mathcal{F}^{-1}(l \mapsto S_l a_l))$ and returns
$N_k \hat{n}^s_k - H_k (N_\omega^{-1} \sum_l M_l \hat{n}^s_l)$. -/
noncomputable def alg3DeimTerm {Nω p1 p2 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ)
    (N : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p2) ℂ)
    (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    Fin (r k) → ℂ :=
  let nhatS := 𝓕 (fun j : ZMod Nω ↦ ns (𝓕⁻ (fun l ↦ S l *ᵥ a l) j))
  N k *ᵥ nhatS k - H k *ᵥ ((Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, M l *ᵥ nhatS l)

/-- Definitional formula for `Papers.arxiv_2411_13531.alg3DeimTerm`. -/
theorem alg3DeimTerm_def {Nω p1 p2 : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ)
    (N : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p2) ℂ)
    (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    alg3DeimTerm r S N M H ns a k =
      let nhatS := 𝓕 (fun j : ZMod Nω ↦ ns (𝓕⁻ (fun l ↦ S l *ᵥ a l) j))
      N k *ᵥ nhatS k - H k *ᵥ ((Nω : ℂ)⁻¹ • ∑ l : ZMod Nω, M l *ᵥ nhatS l) := rfl

/-- **Online constant + DEIM nonlinear decomposition**: summing
`Papers.arxiv_2411_13531.alg2ConstTerm` (on `fGrid = 𝓕⁻ fhat`) and
`Papers.arxiv_2411_13531.alg3DeimTerm` equals `Papers.arxiv_2411_13531.deimNonlinearSSOP`
whenever `0 < Δt` and `T = Nω * Δt`. -/
theorem deimNonlinearSSOP_eq_alg2_add_alg3 {Nω Nx Nf p1 p2 : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (E : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (N : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p2) ℂ)
    (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (k : ZMod Nω) :
    deimNonlinearSSOP W Φ (E k) (H k) J (N k) M q₀ fhat
        (sampledNonlinearity r S Δt T ns a) k =
      alg2ConstTerm r W Φ E H J q₀ (𝓕⁻ fhat) k + alg3DeimTerm r S N M H ns a k := by
  have hdft : 𝓕 (𝓕⁻ fhat) = fhat := ZMod.dft.apply_symm_apply fhat
  have hnS (l : ZMod Nω) : sampledNonlinearity r S Δt T ns a l =
      𝓕 (fun j : ZMod Nω ↦ ns (𝓕⁻ (fun m ↦ S m *ᵥ a m) j)) l :=
    sampledNonlinearity_eq_invDFT r S hΔt hT ns a l
  rw [deimNonlinearSSOP_apply, alg2ConstTerm_def, alg3DeimTerm_def, hdft]
  simp_rw [hnS, Matrix.mulVec_sub]; abel

/-- Equivalence between solving the DEIM nonlinear SSOP system and
`Papers.arxiv_2411_13531.IsFixedPoint` on
`c = alg2ConstTerm ... (𝓕⁻ fhat)` and `w a = alg3DeimTerm ... a`. -/
theorem isFixedPoint_deimNonlinearSSOP_iff {Nω Nx Nf p1 p2 : ℕ} [NeZero Nω]
    (r : ZMod Nω → ℕ) (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (E : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin Nf) ℂ)
    (H : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p1) ℂ)
    (J : ZMod Nω → Matrix (Fin p1) (Fin Nf) ℂ)
    (N : ∀ k : ZMod Nω, Matrix (Fin (r k)) (Fin p2) ℂ)
    (M : ZMod Nω → Matrix (Fin p1) (Fin p2) ℂ)
    (S : ∀ k : ZMod Nω, Matrix (Fin p2) (Fin (r k)) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (q₀ : Fin Nx → ℂ) (fhat : ZMod Nω → Fin Nf → ℂ)
    (ns : (Fin p2 → ℂ) → (Fin p2 → ℂ)) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) :
    (∀ k : ZMod Nω, a k = deimNonlinearSSOP W Φ (E k) (H k) J (N k) M q₀ fhat
        (sampledNonlinearity r S Δt T ns a) k) ↔
      IsFixedPoint (alg2ConstTerm r W Φ E H J q₀ (𝓕⁻ fhat))
        (alg3DeimTerm r S N M H ns) a := by
  rw [isFixedPoint_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.add_apply, deimNonlinearSSOP_eq_alg2_add_alg3 r W Φ E H J N M S hΔt hT q₀ fhat ns a k]

end DeimHyperReduction

/-! ### 2. Nontrivial `Fin 2` DEIM Witness and Source Discrepancy Verifications -/

section Witnesses

private lemma complex_diag_one_four_posDef : (Matrix.diagonal ![(1 : ℂ), 4]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma isWOrthonormal_diag_one_half :
    Matrix.IsWOrthonormal (Matrix.diagonal ![(1 : ℂ), 4]) (Matrix.diagonal ![(1 : ℂ), 1 / 2]) := by
  rw [Matrix.isWOrthonormal_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num

private lemma isWOrthonormal_psi_fin_two :
    Matrix.IsWOrthonormal (Matrix.diagonal ![(1 : ℂ), 4])
      (Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![2 / 5, 3 / 10]]) := by
  rw [Matrix.isWOrthonormal_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num

private lemma isUnit_resolvent_dampedCoupled_fin_two (l : ZMod 2) :
    IsUnit ((Complex.I * spodFreq 2 2 l) • 1 - SpectralPod.dampedCoupledTwoMatrix) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    (Complex.I * spodFreq 2 2 l) • 1 - SpectralPod.dampedCoupledTwoMatrix
  change IsUnit L
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  have h10 : L 1 0 = 0 := by simp [L]
  have h00 : L 0 0 = Complex.I * spodFreq 2 2 l + 1 := by simp [L, sub_neg_eq_add]
  have h11 : L 1 1 = Complex.I * spodFreq 2 2 l + 2 := by simp [L, sub_neg_eq_add]
  rw [h10, h00, h11, mul_zero, sub_zero]
  exact mul_ne_zero (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
    (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)

private lemma isUnit_one_sub_exp_dampedCoupled_fin_two (k : ZMod 2) :
    IsUnit (1 - NormedSpace.exp ((1 : ℂ) •
      (SpectralPod.dampedCoupledTwoMatrix - (Complex.I * spodFreq 2 2 k) • 1))) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : ℂ) • (SpectralPod.dampedCoupledTwoMatrix - (Complex.I * spodFreq 2 2 k) • 1)
  have hM_tri : M.IsUpperTriangular := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [M]
  have hexp10 : (NormedSpace.exp M) 1 0 = 0 :=
    (Matrix.BlockTriangular.exp hM_tri) (by decide : (0 : Fin 2) < 1)
  have hexp00 : (NormedSpace.exp M) 0 0 = Complex.exp (-1 - Complex.I * spodFreq 2 2 k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 0, Complex.exp_eq_exp_ℂ]; simp [M]
  have hexp11 : (NormedSpace.exp M) 1 1 = Complex.exp (-2 - Complex.I * spodFreq 2 2 k) := by
    rw [Matrix.IsUpperTriangular.exp_apply_diag hM_tri 1, Complex.exp_eq_exp_ℂ]; simp [M]
  have hdiag_ne (c : ℝ) (hc : c < 0) :
      1 - Complex.exp ((c : ℂ) - Complex.I * spodFreq 2 2 k) ≠ 0 := by
    rw [sub_ne_zero]; intro heq; have hnorm := congrArg norm heq.symm
    rw [Complex.norm_exp, show ((c : ℂ) - Complex.I * spodFreq 2 2 k).re = c by simp,
      norm_one] at hnorm
    exact hc.ne ((Real.exp_eq_one_iff c).mp hnorm)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, zero_sub,
    one_ne_zero, hexp10, hexp00, hexp11, mul_zero, sub_zero]
  exact mul_ne_zero (by simpa using hdiag_ne (-1) (by norm_num))
    (by simpa using hdiag_ne (-2) (by norm_num))

private lemma isUnit_gram_and_full_range_of_unit {Nx : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) {G : Matrix (Fin Nx) (Fin Nx) ℂ} (hG : IsUnit G) :
    IsUnit (Gᴴ * W * G) ∧ ∀ v : Fin Nx → ℂ, v ∈ LinearMap.range G.mulVecLin := by
  obtain ⟨u, hu⟩ := hG
  have hinvL : (↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) * G = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinvR : G * (↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinj : Function.Injective G.mulVec := fun x y hxy ↦ by
    simpa only [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec] using
      congrArg ((↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) *ᵥ ·) hxy
  refine ⟨Matrix.isUnit_conjTranspose_mul_mul_of_injective hW hinj,
    fun v ↦ ⟨(↑u⁻¹ : Matrix _ _ ℂ) *ᵥ v, ?_⟩⟩
  change G *ᵥ ((↑u⁻¹ : Matrix (Fin Nx) (Fin Nx) ℂ) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]

private lemma ssopH_neg_one_k1_fin_two :
    ssopH (Matrix.diagonal ![(1 : ℂ), 4]) (-1) (Matrix.diagonal ![(1 : ℂ), 1 / 2])
        (Matrix.diagonal ![(1 : ℂ), 1 / 2]) 2 1 2 (spodFreq 2 2 1) =
      (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
  let A : Matrix (Fin 2) (Fin 2) ℂ := -1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
  have hsp1 : spodFreq 2 2 (1 : ZMod 2) = -Real.pi := by
    rw [spodFreq_def, show (1 : ZMod 2).val = 1 by decide]; norm_num; ring
  have hgal : ssopGalerkinA W A Φ = -1 := by
    rw [ssopGalerkinA_def]
    calc Φᴴ * W * A * Φ = -(Φᴴ * W * Φ) := by simp [A]
      _ = -1 := by rw [Matrix.isWOrthonormal_iff.mp isWOrthonormal_diag_one_half]
  have hA1 : ((1 : ℝ) : ℂ) • (ssopGalerkinA W A Φ -
      (Complex.I * spodFreq 2 2 (1 : ZMod 2)) • 1) =
      Matrix.diagonal (fun _ ↦ (-1 + Complex.I * Real.pi : ℂ)) := by
    rw [hgal, hsp1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, mul_neg]
  have hA2 : ((2 : ℝ) : ℂ) • ssopGalerkinA W A Φ = Matrix.diagonal (fun _ ↦ (-2 : ℂ)) := by
    rw [hgal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp_fn (c : ℂ) : NormedSpace.exp (fun _ : Fin 2 ↦ c) = fun _ ↦ Complex.exp c := by
    ext _; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have hexp_pi : Complex.exp (-1 + Complex.I * Real.pi) = -Complex.exp (-1) := by
    rw [Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hne : 1 + Complex.exp (-1) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos (-1 : ℝ)]
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Matrix.diagonal (fun _ ↦ -Complex.exp (-1)))⁻¹ = ((1 + Complex.exp (-1))⁻¹) • 1 :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, sub_neg_eq_add, mul_inv_cancel₀ hne])
  have halg : (1 + Complex.exp (-1))⁻¹ * (1 - Complex.exp (-2)) = 1 - Complex.exp (-1) := by
    have hexp2 : Complex.exp (-2) = Complex.exp (-1) * Complex.exp (-1) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hexp2]; field_simp [hne]; ring
  have hΦ : Φᴴ * W * Φ = 1 := Matrix.isWOrthonormal_iff.mp isWOrthonormal_diag_one_half
  change ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 1) = _
  rw [ssopH_def, hA1, hA2, Matrix.exp_diagonal, Matrix.exp_diagonal,
    hexp_fn (-1 + Complex.I * Real.pi), hexp_fn (-2), ssopTruncP_self, Matrix.one_mul]
  simp_rw [hexp_pi]
  rw [h1]
  calc ((1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) * Φᴴ * W * Φ)
      = (1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) * (Φᴴ * W * Φ) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + Complex.exp (-1))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (1 - Matrix.diagonal fun _ ↦ Complex.exp (-2)) := by rw [hΦ, Matrix.mul_one]
    _ = (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, halg]

/-- **Nontrivial joint `Fin 2` DEIM witness**: on
$W = \mathrm{diag}(1, 4)$, non-diagonal $A = \mathrm{dampedCoupledTwoMatrix}$, non-diagonal
$\Psi_{\mathrm{full}}$, full-rank snapshots $\hat{Q}_k$, and rank-1 DEIM basis `p2 = 1 < Nx = 2`,
`Papers.arxiv_2411_13531.deimNonlinearSSOP` recovers `spodEncoder` of an exact ODE trajectory and
satisfies
`Papers.arxiv_2411_13531.IsFixedPoint` with `Papers.arxiv_2411_13531.alg2ConstTerm` +
`Papers.arxiv_2411_13531.alg3DeimTerm`. -/
theorem hyperReduction_deim_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := SpectralPod.dampedCoupledTwoMatrix
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let Ψfull : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![2 / 5, 3 / 10]]
    let Ψ : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Ψfull
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 : ℂ), 1], ![0, 1]]
    let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
    let q₀ : Fin 2 → ℂ := ![1, 2]
    let q : ℝ → Fin 2 → ℂ := fun _ ↦ q₀
    let qGrid : ZMod 2 → Fin 2 → ℂ := fun j ↦ q (timeGrid 1 j)
    let aExact := spodEncoder (fun _ ↦ 2) W Ψ qGrid
    let Un : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![4]]
    let s : Fin 1 → Fin 2 := ![0]
    let Pn : Matrix (Fin 2) (Fin 1) ℂ := Matrix.complexDeimSelection s
    let φ : ℂ → ℂ := fun z ↦ z ^ 2
    let fhat : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![-4, 0] else 0
    let f : ℝ → Fin 2 → ℂ := fun t ↦
      (2 : ℂ)⁻¹ • ∑ l : ZMod 2, Complex.exp (Complex.I * spodFreq 2 2 l * t) • fhat l
    let E : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ssopE W (Ψ k) (Qhat k) (G k) 1
    let H : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ ssopH W A Ψfull Φ 2 1 2 (spodFreq 2 2 k)
    let J : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦ ssopJ W Φ (Qhat l) (G l) 1
    let N : ZMod 2 → Matrix (Fin 2) (Fin 1) ℂ := fun k ↦ ssopDeimN W (Ψ k) (Qhat k) (G k) Un Pn
    let M : ZMod 2 → Matrix (Fin 2) (Fin 1) ℂ := fun l ↦ ssopDeimM W Φ (Qhat l) (G l) Un Pn
    let S : ∀ _ : ZMod 2, Matrix (Fin 1) (Fin 2) ℂ := fun _ ↦ spodSampleMatrix s Ψfull
    IsNonlinearODESol A 1 (componentwiseMap φ) q₀ f q ∧
      (∀ k : ZMod 2, deimNonlinearSSOP W Φ (E k) (H k) J (N k) M q₀ fhat
        (sampledNonlinearity (fun _ ↦ 2) S 1 2 (componentwiseMap φ) aExact) k = aExact k) ∧
      IsFixedPoint (alg2ConstTerm (fun _ ↦ 2) W Φ E H J q₀ (𝓕⁻ fhat))
        (alg3DeimTerm (fun _ ↦ 2) S N M H (componentwiseMap φ)) aExact := by
  extract_lets W A Φ Ψfull Ψ Qhat G q₀ q qGrid aExact Un s Pn φ fhat f E H J N M S
  have hG_unit (l : ZMod 2) : IsUnit (G l) := by
    rw [show G l = ((Complex.I * spodFreq 2 2 l) • 1 - A) * Qhat l from
      resolventResidualData_def A (spodFreq 2 2) Qhat l]
    refine (isUnit_resolvent_dampedCoupled_fin_two l).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [Qhat]
  have hG_gram (l : ZMod 2) : IsUnit ((G l)ᴴ * W * G l) :=
    (isUnit_gram_and_full_range_of_unit complex_diag_one_four_posDef (hG_unit l)).1
  have hG_range (l : ZMod 2) (v : Fin 2 → ℂ) : v ∈ LinearMap.range (G l).mulVecLin :=
    (isUnit_gram_and_full_range_of_unit complex_diag_one_four_posDef (hG_unit l)).2 v
  have hDeimInv : IsUnit (Pnᴴ * Un) := by
    have heq : Pnᴴ * Un = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Pn, Un, Matrix.conjTranspose_complexDeimSelection_mul, s]
    rw [heq]; exact isUnit_one
  have hf_const (t : ℝ) : f t = ![-2, 0] := by
    dsimp only [f]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ext i; fin_cases i <;> simp [fhat, show (1 : ZMod 2) ≠ 0 by decide]; norm_num
  have hq : IsNonlinearODESol A 1 (componentwiseMap φ) q₀ f q := by
    refine ⟨rfl, fun t ↦ ?_⟩
    have hzero :
        A *ᵥ q t + (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ f t + componentwiseMap φ (q t) = 0 := by
      rw [hf_const t]
      have hA : A *ᵥ q t = ![1, -4] := by
        ext i; fin_cases i <;>
          simp [A, SpectralPod.dampedCoupledTwoMatrix_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, q, q₀] <;> norm_num
      rw [hA]; ext i; fin_cases i <;> simp [q, q₀, φ] <;> norm_num
    rw [hzero]; exact hasDerivAt_const t _
  have hΨ_proj : Ψfull * (Ψfullᴴ * W) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.wOrthProj_def]
    exact isWOrthonormal_psi_fin_two.wOrthProj_eq_one_of_card_eq rfl
  have hExactQ (j : ZMod 2) : spodDecoder (fun _ ↦ 2) Ψ 1 2 aExact j = qGrid j := by
    rw [spodDecoder_eq_invDFT (fun _ ↦ 2) Ψ one_pos (by norm_num) aExact j]
    have hfn : (fun l : ZMod 2 ↦ Ψ l *ᵥ aExact l) = 𝓕 qGrid := by
      funext l
      rw [show aExact l = (Ψfull)ᴴ *ᵥ (W *ᵥ (𝓕 qGrid l)) from rfl, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, show Ψ l = Ψfull from rfl, hΨ_proj,
        Matrix.one_mulVec]
    rw [hfn, ZMod.dft.symm_apply_apply]
  have hExactN (j : ZMod 2) : componentwiseMap φ (qGrid j) ∈ LinearMap.range Un.mulVecLin := by
    refine ⟨![1], ?_⟩
    ext i; fin_cases i <;>
      simp [Un, qGrid, q, q₀, φ, Matrix.mulVec, dotProduct]; norm_num
  have hn (t : ℝ) : componentwiseMap φ (q t) = (2 : ℂ)⁻¹ • ∑ l : ZMod 2,
      Complex.exp (Complex.I * spodFreq 2 2 l * t) • (if l = 0 then ![2, 8] else 0) := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ext i; fin_cases i <;>
      simp [q, q₀, φ, show (1 : ZMod 2) ≠ 0 by decide]; norm_num
  have hDeimExact (k : ZMod 2) : deimNonlinearSSOP W Φ (E k) (H k) J (N k) M q₀ fhat
      (sampledNonlinearity (fun _ ↦ 2) S 1 2 (componentwiseMap φ) aExact) k = aExact k :=
    deimNonlinearSSOP_eq_exact_of_subspace_trunc (fun _ ↦ 2) W A 1 φ Φ isWOrthonormal_diag_one_half
      Ψ Ψfull isWOrthonormal_psi_fin_two Qhat Un s 1 2 one_pos (by norm_num) q₀ fhat f
      (fun _ ↦ rfl) q hq (fun l ↦ if l = 0 then ![2, 8] else 0) hn
      isUnit_resolvent_dampedCoupled_fin_two isUnit_one_sub_exp_dampedCoupled_fin_two hG_gram
      (fun l j ↦ hG_range l _) (fun l j ↦ hG_range l _) hDeimInv hExactQ hExactN k le_rfl
      (fun _ _ ↦ rfl)
  exact ⟨hq, hDeimExact,
    (isFixedPoint_deimNonlinearSSOP_iff (fun _ ↦ 2) W Φ E H J N M S one_pos (T := 2) (by norm_num)
      q₀ fhat (componentwiseMap φ) aExact).mp fun k ↦ (hDeimExact k).symm⟩

/-- **Discrepancy witness for DEIM selection transpose**:
defining $\mathbf{P}^n = [\boldsymbol{e}_{s_1}, \dots, \boldsymbol{e}_{s_{p_2}}]^T$ causes
$\mathbf{P}^{nT}$ to perform the inverse permutation instead of sampling coordinates `s`. -/
theorem deim_selection_transpose_line480_discrepancy :
    let s : Fin 3 → Fin 3 := ![1, 2, 0]
    let P_col : Matrix (Fin 3) (Fin 3) ℂ := Matrix.complexDeimSelection s
    let P_line480 : Matrix (Fin 3) (Fin 3) ℂ := P_colᴴ
    P_colᴴ *ᵥ ![3, 7, 11] = ![7, 11, 3] ∧
      P_line480ᴴ *ᵥ ![3, 7, 11] = ![11, 3, 7] ∧
      P_line480ᴴ *ᵥ ![3, 7, 11] ≠ P_colᴴ *ᵥ ![3, 7, 11] := by
  extract_lets s P_col P_line480
  have h1 : P_colᴴ *ᵥ ![3, 7, 11] = ![7, 11, 3] := by
    ext i; fin_cases i <;>
      simp [P_col, Matrix.conjTranspose_complexDeimSelection_mulVec, s]
  have h2 : P_line480ᴴ *ᵥ ![3, 7, 11] = ![11, 3, 7] := by
    have hP : P_line480ᴴ = P_col := Matrix.conjTranspose_conjTranspose P_col
    rw [hP]
    ext i; fin_cases i <;>
      simp [P_col, Matrix.complexDeimSelection_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        s]
  refine ⟨h1, h2, fun hne ↦ ?_⟩
  rw [h1, h2] at hne
  have h0 := congr_fun hne 0
  simp at h0

/-- **Discrepancy witness for DEIM nonlinear SSOP**: on
$W = \mathrm{diag}(1, 4)$, $A = -I_2$, $N_\omega = 2$, $\Delta t = 1, T = 2$, $q_0 = 0$,
$\hat{f} = 0$, $\Phi = \Psi_k = \mathrm{diag}(1, 1/2)$, $U^n = I_2$, $s = ![0, 1]$, and
$\hat{n}^s_0 = [1, 0]$, $\hat{n}^s_1 = 0$, both the unsummed transient expression and the summed
expression without $N_\omega^{-1}$ and minus sign differ strictly from
`Papers.arxiv_2411_13531.deimNonlinearSSOP` at $k = 1$. -/
theorem deimNonlinearSSOP_line505_discrepancy :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let G : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := resolventResidualData A (spodFreq 2 2) Qhat
    let Pn : Matrix (Fin 2) (Fin 2) ℂ := Matrix.complexDeimSelection ![0, 1]
    let Ek : Matrix (Fin 2) (Fin 2) ℂ := ssopE W Φ (Qhat 1) (G 1) 1
    let Hk : Matrix (Fin 2) (Fin 2) ℂ := ssopH W A Φ Φ 2 1 2 (spodFreq 2 2 1)
    let J : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦ ssopJ W Φ (Qhat l) (G l) 1
    let Nk : Matrix (Fin 2) (Fin 2) ℂ := ssopDeimN W Φ (Qhat 1) (G 1) 1 Pn
    let M : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun l ↦ ssopDeimM W Φ (Qhat l) (G l) 1 Pn
    let q₀ : Fin 2 → ℂ := 0
    let fhat : ZMod 2 → Fin 2 → ℂ := 0
    let nhatS : ZMod 2 → Fin 2 → ℂ := fun l ↦ if l = 0 then ![1, 0] else 0
    let rhs_line505_unsummed : Fin 2 → ℂ :=
      Ek *ᵥ fhat 1 + Nk *ᵥ nhatS 1 +
        Hk *ᵥ (Φᴴ *ᵥ q₀ - ∑ l : ZMod 2, J l *ᵥ fhat l + M 1 *ᵥ nhatS 1)
    let rhs_line505_summed : Fin 2 → ℂ :=
      Ek *ᵥ fhat 1 + Nk *ᵥ nhatS 1 +
        Hk *ᵥ (Φᴴ *ᵥ q₀ - ∑ l : ZMod 2, J l *ᵥ fhat l + ∑ l : ZMod 2, M l *ᵥ nhatS l)
    rhs_line505_unsummed ≠ deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat nhatS 1 ∧
      rhs_line505_summed ≠ deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat nhatS 1 := by
  extract_lets W A Φ Qhat G Pn Ek Hk J Nk M q₀ fhat nhatS rhs_unsummed rhs_summed
  have hPn : Pn = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pn, Matrix.complexDeimSelection_def]
  have hG0 : G 0 = 1 := by simp [G, resolventResidualData_def, A, Qhat]
  have hM0 : M 0 *ᵥ ![1, 0] = ![1, 0] := by
    have hPinv : Matrix.wPinv W (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Matrix.wPinv_def]
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      exact Matrix.nonsing_inv_mul W (by simp [W, Matrix.det_diagonal])
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one _)
    rw [show M 0 = ssopDeimM W Φ (Qhat 0) (G 0) 1 Pn from rfl, ssopDeimM_def, hG0,
      show Qhat 0 = 1 from rfl, hPinv, deimLift_def, hPn]
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, hinv1]
    ext i; fin_cases i <;> simp [Φ, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsumM : ∑ l : ZMod 2, M l *ᵥ nhatS l = ![1, 0] := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [nhatS, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, Matrix.mulVec_zero, add_zero,
      hM0]
  have h_exact : deimNonlinearSSOP W Φ Ek Hk J Nk M q₀ fhat nhatS 1 =
      -(2 : ℂ)⁻¹ • (Hk *ᵥ ![1, 0]) := by
    have hneg : -(((2 : ℕ) : ℂ)⁻¹ • (![1, 0] : Fin 2 → ℂ)) = (-(2 : ℂ)⁻¹) • ![1, 0] := by
      ext i; fin_cases i <;> simp
    rw [deimNonlinearSSOP_apply, hsumM]
    simp only [fhat, q₀, nhatS, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply,
      Matrix.mulVec_zero, Finset.sum_const_zero, smul_zero, sub_zero, zero_sub, zero_add]
    rw [hneg, Matrix.mulVec_smul, neg_smul]
  have h_unsummed : rhs_unsummed = 0 := by
    simp [rhs_unsummed, fhat, q₀, nhatS, show (1 : ZMod 2) ≠ 0 by decide]
  have h_summed : rhs_summed = Hk *ᵥ ![1, 0] := by
    dsimp only [rhs_summed]; rw [hsumM]
    simp [fhat, q₀, nhatS, show (1 : ZMod 2) ≠ 0 by decide]
  have hH1 : Hk = (1 - Complex.exp (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ssopH_neg_one_k1_fin_two
  have hexp_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hexp_re : (Complex.exp (-1)).re = Real.exp (-1) := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h_unsummed, h_exact, hH1] at h
    have h0 := congr_fun h 0
    simp only [Pi.zero_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
    rw [show -(2 : ℂ)⁻¹ = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by norm_num] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re,
      hexp_re] at hre
    linarith
  · rw [h_summed, h_exact, hH1] at h
    have h0 := congr_fun h 0
    simp only [Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
    rw [show -(2 : ℂ)⁻¹ = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by norm_num] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, hexp_re] at hre
    linarith

end Witnesses

end Papers.arxiv_2411_13531
