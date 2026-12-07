module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v2),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.SpinChain.LiebRobinson
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Projectors and Disordered Spin-Chain Model

This module introduces the spectral eigenbasis, real eigenvalues, and orthogonal rank-1
eigenprojectors of self-adjoint single-site operators on `LocalSpace d`, together with the
time-dependent nearest-neighbor disordered spin-chain structure `DisorderedSpinChain N d` from
Baldwin (`arXiv:2409.17242v2`, Sec. II.A & Sec. III), its forgetful coercion to
`NearestNeighborChain N d`, and its horizon-$T$ time-reversal operation.

## Main declarations

- `Papers.«arxiv-2409.17242».localEigBasis`, `Papers.«arxiv-2409.17242».localEigval`,
  `Papers.«arxiv-2409.17242».localEigproj`: orthonormal eigenbasis, real eigenvalues $e^a$, and
  rank-1 orthogonal eigenprojectors $P^a = \lvert v^a \rangle \langle v^a \rvert$ of a self-adjoint
  bounded operator on `LocalSpace d`.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain`: $N$-site $d$-state spin chain with $C^1$
  self-adjoint nearest-neighbor bonds ($\lVert H_{j,j+1}(t) \rVert \le J$,
  $\lVert \partial_t H_{j,j+1}(t) \rVert \le \zeta J$), bounded non-degenerate local operators
  ($\lVert \hat{s}_j \rVert \le b$, spectral gap $\Delta > 0$), and static on-site fields $h_j$.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.toNearestNeighborChain`: canonical forgetful map
  to `QuantumInformation.NearestNeighborChain N d`.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.reverse`: horizon-$T$ time-reversed chain
  $H^{(T)}(s) = \sum_j H_{j,j+1}(T - s) - \sum_j h_j \iota_j(\hat{s}_j)$.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.siteProj`: embedded single-site eigenprojector
  $\iota_j(P_j^a)$ on site $j$.
- `Papers.«arxiv-2409.17242».localTrace`, `Papers.«arxiv-2409.17242».opTrace`,
  `Papers.«arxiv-2409.17242».hsInner`: single-site trace, full-chain trace, and normalized
  Hilbert–Schmidt inner product $d^{-N} \mathrm{Tr}(A^\dagger B)$.
- `Papers.«arxiv-2409.17242».operatorString`,
  `Papers.«arxiv-2409.17242».projSuperop_operatorString_eq`: tensor-product operator strings
  $X^\nu = \bigotimes_j X_j^{\nu_j}$ and exact string-projection identity
  $\mathcal{P}_\omega X^\nu = [1 - \prod_{j \in \omega} \delta_{\nu_j, 0}] X^\nu$ (Eqs. (5)–(6)).
- `Papers.«arxiv-2409.17242».hsInner_superProp_adjoint`,
  `Papers.«arxiv-2409.17242».superProp_deriv_eqns`: Hilbert–Schmidt adjoint identity
  $\mathcal{U}_H(t, t')^\dagger = \mathcal{U}_H(t', t)$ and all four superoperator evolution
  differential equations (Eq. (8)).

## Source correspondence

- `main.tex` (`arXiv:2409.17242v2`):
  - Sec. II.A (`\label{eq:general_Hamiltonian_form}`–`\label{eq:local_norm_bound}`) and Sec. III
    (`\label{eq:local_term_gap_bound}`): `DisorderedSpinChain`, `localEigval`, `localEigproj`.
  - Sec. II.B (`\label{eq:basis_operators_definition}`,
    `\label{eq:projection_superoperator_definition}`, `\label{eq:evolution_superoperator_facts}`):
    `localTrace`, `opTrace`, `hsInner`, `operatorString`, `projSuperop_operatorString_eq`,
    `hsInner_superProp_adjoint`, `superProp_deriv_eqns`.
  - `[Heisenberg_note]` (`main.bbl`): `DisorderedSpinChain.reverse`.
-/

public section

open scoped BigOperators InnerProductSpace
open PaperLib.QuantumInformation

namespace Papers.arxiv_2409_17242

section LocalSpectral

/-- Any self-adjoint bounded operator on `LocalSpace d` defines a symmetric linear endomorphism. -/
lemma localOpIsSymmetric {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) :
    (T : LocalSpace d →ₗ[ℂ] LocalSpace d).IsSymmetric := by
  intro x y
  change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hT]

/-- Canonical orthonormal eigenbasis of a self-adjoint operator on `LocalSpace d`. -/
noncomputable def localEigBasis {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) :
    OrthonormalBasis (Fin d) ℂ (LocalSpace d) :=
  (localOpIsSymmetric hT).eigenvectorBasis finrank_euclideanSpace_fin

/-- Definitional expansion of `localEigBasis`. -/
lemma localEigBasis_def {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) :
    localEigBasis hT = (localOpIsSymmetric hT).eigenvectorBasis finrank_euclideanSpace_fin := by
  rfl

/-- Real eigenvalues $e^a \in \mathbb{R}$ associated with `localEigBasis hT`. -/
noncomputable def localEigval {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) : ℝ :=
  (localOpIsSymmetric hT).eigenvalues finrank_euclideanSpace_fin a

/-- Definitional expansion of `localEigval`. -/
lemma localEigval_def {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    localEigval hT a = (localOpIsSymmetric hT).eigenvalues finrank_euclideanSpace_fin a := by
  rfl

/-- Congruence of `localEigBasis` under equality of self-adjoint local operators. -/
lemma localEigBasis_congr {d : ℕ} {T₁ T₂ : LocalOp d} (h : T₁ = T₂)
    (hT₁ : T₁.adjoint = T₁) (hT₂ : T₂.adjoint = T₂) :
    localEigBasis hT₁ = localEigBasis hT₂ := by
  subst h
  rfl

/-- Congruence of `localEigval` under equality of self-adjoint local operators. -/
lemma localEigval_congr {d : ℕ} {T₁ T₂ : LocalOp d} (h : T₁ = T₂)
    (hT₁ : T₁.adjoint = T₁) (hT₂ : T₂.adjoint = T₂) (a : Fin d) :
    localEigval hT₁ a = localEigval hT₂ a := by
  subst h
  rfl

/-- Orthonormality inner product of eigenvectors in `localEigBasis hT`. -/
lemma inner_localEigBasis {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a c : Fin d) :
    ⟪localEigBasis hT a, localEigBasis hT c⟫_ℂ = if a = c then 1 else 0 :=
  orthonormal_iff_ite.1 (localEigBasis hT).orthonormal a c

/-- Unit norm of each eigenvector in `localEigBasis hT`. -/
lemma norm_localEigBasis_eq_one {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    ‖localEigBasis hT a‖ = 1 :=
  (localEigBasis hT).orthonormal.norm_eq_one a

/-- Eigenvalue equation $T v^a = e^a v^a$ for `localEigBasis hT`. -/
lemma apply_localEigBasis {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    T (localEigBasis hT a) = (localEigval hT a : ℂ) • localEigBasis hT a :=
  (localOpIsSymmetric hT).apply_eigenvectorBasis finrank_euclideanSpace_fin a

/-- Rank-1 orthogonal projector $P^a := \lvert v^a \rangle \langle v^a \rvert$ onto the $a$-th
eigenspace of a self-adjoint operator on `LocalSpace d`. -/
noncomputable def localEigproj {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    LocalOp d :=
  mkBoundedOp
    (fun ψ ↦ ⟪localEigBasis hT a, ψ⟫_ℂ • localEigBasis hT a)
    (fun ψ φ ↦ by rw [inner_add_right, add_smul])
    (fun c ψ ↦ by rw [inner_smul_right, smul_smul])

/-- Definitional expansion of `localEigproj`. -/
lemma localEigproj_def {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    localEigproj hT a =
      mkBoundedOp
        (fun ψ ↦ ⟪localEigBasis hT a, ψ⟫_ℂ • localEigBasis hT a)
        (fun ψ φ ↦ by rw [inner_add_right, add_smul])
        (fun c ψ ↦ by rw [inner_smul_right, smul_smul]) := by
  rfl

@[simp]
lemma localEigproj_apply {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d)
    (ψ : LocalSpace d) :
    localEigproj hT a ψ = ⟪localEigBasis hT a, ψ⟫_ℂ • localEigBasis hT a := by
  rw [localEigproj_def, mkBoundedOp_apply]

/-- Congruence of `localEigproj` under equality of self-adjoint local operators. -/
lemma localEigproj_congr {d : ℕ} {T₁ T₂ : LocalOp d} (h : T₁ = T₂)
    (hT₁ : T₁.adjoint = T₁) (hT₂ : T₂.adjoint = T₂) (a : Fin d) :
    localEigproj hT₁ a = localEigproj hT₂ a := by
  subst h
  rfl

@[simp]
lemma localEigproj_adjoint {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    (localEigproj hT a).adjoint = localEigproj hT a := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_right ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_left, localEigproj_apply, localEigproj_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

@[simp]
lemma localEigproj_mul {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a c : Fin d) :
    localEigproj hT a * localEigproj hT c = if a = c then localEigproj hT a else 0 := by
  apply ContinuousLinearMap.ext
  intro ψ
  change localEigproj hT a (localEigproj hT c ψ) = _
  conv_lhs =>
    arg 2
    rw [localEigproj_apply]
  rw [map_smul, localEigproj_apply, inner_localEigBasis]
  split_ifs with hac
  · subst hac
    simp
  · simp

@[simp]
lemma sum_localEigproj {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) :
    ∑ a : Fin d, localEigproj hT a = 1 := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [localEigproj_apply, one_apply_eq_self]
  exact (localEigBasis hT).sum_repr' ψ

/-- Left eigenvalue identity $T P^a = e^a P^a$. -/
lemma mul_localEigproj {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    T * localEigproj hT a = (localEigval hT a : ℂ) • localEigproj hT a := by
  apply ContinuousLinearMap.ext
  intro ψ
  change T (localEigproj hT a ψ) = (localEigval hT a : ℂ) • localEigproj hT a ψ
  rw [localEigproj_apply, map_smul, apply_localEigBasis, smul_smul, mul_comm, ← smul_smul]

/-- Right eigenvalue identity $P^a T = e^a P^a$. -/
lemma localEigproj_mul_local {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    localEigproj hT a * T = (localEigval hT a : ℂ) • localEigproj hT a := by
  apply ContinuousLinearMap.ext
  intro ψ
  change localEigproj hT a (T ψ) = (localEigval hT a : ℂ) • localEigproj hT a ψ
  rw [localEigproj_apply, localEigproj_apply, ← ContinuousLinearMap.adjoint_inner_left, hT,
    apply_localEigBasis, inner_smul_left, Complex.conj_ofReal, mul_smul]

/-- Operator-norm bound $\lVert P^a \rVert \le 1$. -/
lemma norm_localEigproj_le {d : ℕ} {T : LocalOp d} (hT : T.adjoint = T) (a : Fin d) :
    ‖localEigproj hT a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [localEigproj_apply, norm_smul, one_mul]
  have hv : ‖localEigBasis hT a‖ = 1 := norm_localEigBasis_eq_one hT a
  calc ‖⟪localEigBasis hT a, ψ⟫_ℂ‖ * ‖localEigBasis hT a‖
      ≤ (‖localEigBasis hT a‖ * ‖ψ‖) * ‖localEigBasis hT a‖ := by
        gcongr
        exact norm_inner_le_norm _ _
    _ = ‖ψ‖ := by rw [hv]; ring

end LocalSpectral

section SpinChainModel

/-- A one-dimensional $N$-site $d$-state nearest-neighbor disordered spin chain with $C^1$
self-adjoint bond interactions, bounded non-degenerate local operators, and static on-site fields.
-/
structure DisorderedSpinChain (N d : ℕ) where
  /-- Uniform operator-norm bound $J \ge 0$ on nearest-neighbor interactions. -/
  J : ℝ
  /-- Nonnegativity of the interaction norm bound $J$. -/
  hJ : 0 ≤ J
  /-- Dimensionless time-derivative rate $\zeta \ge 0$
  ($\lVert \partial_t H_{j,j+1}(t) \rVert \le \zeta J$). -/
  ζ : ℝ
  /-- Nonnegativity of the derivative rate $\zeta$. -/
  hζ : 0 ≤ ζ
  /-- Uniform operator-norm bound $b \ge 0$ on single-site operators $\hat{s}_j$. -/
  b : ℝ
  /-- Nonnegativity of the single-site operator norm bound $b$. -/
  hb : 0 ≤ b
  /-- Uniform spectral gap lower bound $\Delta > 0$ between distinct eigenvalues of each
  $\hat{s}_j$. -/
  Δ : ℝ
  /-- Strict positivity of the uniform spectral gap $\Delta$. -/
  hΔ : 0 < Δ
  /-- Time-dependent nearest-neighbor bond Hamiltonian $H_{j,j+1}(t)$ on $\{j, j+1\}$. -/
  bond : Fin (N - 1) → ℝ → SpinChainOp N d
  /-- Time derivative $\partial_t H_{j,j+1}(t)$. -/
  bondDeriv : Fin (N - 1) → ℝ → SpinChainOp N d
  /-- Differentiability of each bond interaction with derivative `bondDeriv j`. -/
  hbond_deriv : ∀ j t, HasDerivAt (bond j) (bondDeriv j t) t
  /-- Continuity of each bond time derivative `bondDeriv j`. -/
  hbond_deriv_cont : ∀ j, Continuous (bondDeriv j)
  /-- Self-adjointness of each bond interaction $H_{j,j+1}(t)$. -/
  hbond_sa : ∀ j t, (bond j t).adjoint = bond j t
  /-- Two-site support of $H_{j,j+1}(t)$ on $\{j, j+1\}$. -/
  hbond_supp : ∀ j t, IsSupportedOn ({⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩} : Finset (Fin N))
    (bond j t)
  /-- Uniform operator-norm bound $\lVert H_{j,j+1}(t) \rVert \le J$. -/
  hbond_norm : ∀ j t, ‖bond j t‖ ≤ J
  /-- Uniform derivative norm bound $\lVert \partial_t H_{j,j+1}(t) \rVert \le \zeta J$. -/
  hbond_deriv_norm : ∀ j t, ‖bondDeriv j t‖ ≤ ζ * J
  /-- Static self-adjoint single-site operator $\hat{s}_j$ on site $j$. -/
  localOp : Fin N → LocalOp d
  /-- Self-adjointness of each local field operator $\hat{s}_j$. -/
  hlocal_sa : ∀ j, (localOp j).adjoint = localOp j
  /-- Uniform operator-norm bound $\lVert \hat{s}_j \rVert \le b$. -/
  hlocal_norm : ∀ j, ‖localOp j‖ ≤ b
  /-- Uniform spectral non-degeneracy gap $\Delta \le \lvert e_j^a - e_j^c \rvert$ for $a \ne c$.
  -/
  hlocal_gap : ∀ j (a c : Fin d), a ≠ c →
    Δ ≤ |localEigval (hlocal_sa j) a - localEigval (hlocal_sa j) c|
  /-- Real static on-site field strength $h_j \in \mathbb{R}$ at site $j$. -/
  field : Fin N → ℝ

namespace DisorderedSpinChain

/-- Forgetful map viewing a `DisorderedSpinChain` as a `NearestNeighborChain`. -/
noncomputable def toNearestNeighborChain {N d : ℕ} (C : DisorderedSpinChain N d) :
    NearestNeighborChain N d where
  J := C.J
  hJ := C.hJ
  bond := C.bond
  hbond_cont := fun j ↦ continuous_iff_continuousAt.2 fun t ↦ (C.hbond_deriv j t).continuousAt
  hbond_sa := C.hbond_sa
  hbond_supp := C.hbond_supp
  hbond_norm := C.hbond_norm
  localOp := C.localOp
  hlocal_sa := C.hlocal_sa
  field := C.field

/-- Definitional expansion of `toNearestNeighborChain`. -/
lemma toNearestNeighborChain_def {N d : ℕ} (C : DisorderedSpinChain N d) :
    C.toNearestNeighborChain =
      { J := C.J
        hJ := C.hJ
        bond := C.bond
        hbond_cont := fun j ↦ continuous_iff_continuousAt.2 fun t ↦ (C.hbond_deriv j t).continuousAt
        hbond_sa := C.hbond_sa
        hbond_supp := C.hbond_supp
        hbond_norm := C.hbond_norm
        localOp := C.localOp
        hlocal_sa := C.hlocal_sa
        field := C.field } := by
  rfl

@[simp]
lemma toNearestNeighborChain_J {N d : ℕ} (C : DisorderedSpinChain N d) :
    C.toNearestNeighborChain.J = C.J := by
  rfl

@[simp]
lemma toNearestNeighborChain_bond {N d : ℕ} (C : DisorderedSpinChain N d) :
    C.toNearestNeighborChain.bond = C.bond := by
  rfl

@[simp]
lemma toNearestNeighborChain_localOp {N d : ℕ} (C : DisorderedSpinChain N d) :
    C.toNearestNeighborChain.localOp = C.localOp := by
  rfl

@[simp]
lemma toNearestNeighborChain_field {N d : ℕ} (C : DisorderedSpinChain N d) :
    C.toNearestNeighborChain.field = C.field := by
  rfl

/-- Horizon-$T$ time-reversed chain
$H^{(T)}(s) := \sum_j H_{j,j+1}(T - s) - \sum_j h_j \iota_j(\hat{s}_j)$
converting Heisenberg evolution at horizon $T$ to forward superoperator evolution. -/
noncomputable def reverse {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    DisorderedSpinChain N d where
  J := C.J
  hJ := C.hJ
  ζ := C.ζ
  hζ := C.hζ
  b := C.b
  hb := C.hb
  Δ := C.Δ
  hΔ := C.hΔ
  bond := fun j s ↦ C.bond j (T - s)
  bondDeriv := fun j s ↦ -C.bondDeriv j (T - s)
  hbond_deriv := fun j s ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := (hasDerivAt_id s).const_sub T
    refine ((C.hbond_deriv j (T - s)).scomp s hsub).congr_deriv ?_
    simp
  hbond_deriv_cont := fun j ↦
    ((C.hbond_deriv_cont j).comp (continuous_const.sub continuous_id)).neg
  hbond_sa := fun j s ↦ C.hbond_sa j (T - s)
  hbond_supp := fun j s ↦ C.hbond_supp j (T - s)
  hbond_norm := fun j s ↦ C.hbond_norm j (T - s)
  hbond_deriv_norm := fun j s ↦ by
    rw [norm_neg]
    exact C.hbond_deriv_norm j (T - s)
  localOp := C.localOp
  hlocal_sa := C.hlocal_sa
  hlocal_norm := C.hlocal_norm
  hlocal_gap := C.hlocal_gap
  field := C.field

/-- Definitional expansion of `DisorderedSpinChain.reverse`. -/
lemma reverse_def {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    C.reverse T =
      { J := C.J
        hJ := C.hJ
        ζ := C.ζ
        hζ := C.hζ
        b := C.b
        hb := C.hb
        Δ := C.Δ
        hΔ := C.hΔ
        bond := fun j s ↦ C.bond j (T - s)
        bondDeriv := fun j s ↦ -C.bondDeriv j (T - s)
        hbond_deriv := fun j s ↦ by
          have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := (hasDerivAt_id s).const_sub T
          refine ((C.hbond_deriv j (T - s)).scomp s hsub).congr_deriv ?_
          simp
        hbond_deriv_cont := fun j ↦
          ((C.hbond_deriv_cont j).comp (continuous_const.sub continuous_id)).neg
        hbond_sa := fun j s ↦ C.hbond_sa j (T - s)
        hbond_supp := fun j s ↦ C.hbond_supp j (T - s)
        hbond_norm := fun j s ↦ C.hbond_norm j (T - s)
        hbond_deriv_norm := fun j s ↦ by
          rw [norm_neg]
          exact C.hbond_deriv_norm j (T - s)
        localOp := C.localOp
        hlocal_sa := C.hlocal_sa
        hlocal_norm := C.hlocal_norm
        hlocal_gap := C.hlocal_gap
        field := C.field } := by
  rfl

@[simp]
lemma reverse_J {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    (C.reverse T).J = C.J := by
  rfl

@[simp]
lemma reverse_ζ {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    (C.reverse T).ζ = C.ζ := by
  rfl

@[simp]
lemma reverse_b {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    (C.reverse T).b = C.b := by
  rfl

@[simp]
lemma reverse_Δ {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    (C.reverse T).Δ = C.Δ := by
  rfl

@[simp]
lemma reverse_bond {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) (j : Fin (N - 1)) (s : ℝ) :
    (C.reverse T).bond j s = C.bond j (T - s) := by
  rfl

@[simp]
lemma reverse_bondDeriv {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) (j : Fin (N - 1))
    (s : ℝ) :
    (C.reverse T).bondDeriv j s = -C.bondDeriv j (T - s) := by
  rfl

@[simp]
lemma reverse_localOp {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    (C.reverse T).localOp = C.localOp := by
  rfl

@[simp]
lemma reverse_field {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) :
    (C.reverse T).field = C.field := by
  rfl

/-- Embedded eigenprojector $\iota_j(P_j^a)$ on site $j$. -/
noncomputable def siteProj {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    SpinChainOp N d :=
  embedSiteOp j (localEigproj (C.hlocal_sa j) a)

/-- Definitional expansion of `siteProj`. -/
lemma siteProj_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    C.siteProj j a = embedSiteOp j (localEigproj (C.hlocal_sa j) a) := by
  rfl

/-- Single-site support $\{j\}$ of `C.siteProj j a`. -/
lemma isSupportedOn_siteProj {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    IsSupportedOn ({j} : Finset (Fin N)) (C.siteProj j a) := by
  rw [siteProj_def]
  exact isSupportedOn_embedSiteOp j (localEigproj (C.hlocal_sa j) a)

@[simp]
lemma siteProj_adjoint {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    (C.siteProj j a).adjoint = C.siteProj j a := by
  rw [siteProj_def, ← embedSiteOp_adjoint, localEigproj_adjoint]

private lemma embedSiteOp_zero {N d : ℕ} (j : Fin N) :
    embedSiteOp j (0 : LocalOp d) = 0 := by
  simpa using embedSiteOp_smul j (0 : ℂ) (0 : LocalOp d)

@[simp]
lemma siteProj_mul {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a c : Fin d) :
    C.siteProj j a * C.siteProj j c = if a = c then C.siteProj j a else 0 := by
  rw [siteProj_def, siteProj_def, ← embedSiteOp_mul, localEigproj_mul]
  split_ifs
  · rfl
  · exact embedSiteOp_zero j

private lemma embedSiteOp_sum {N d : ℕ} {ι : Type*} (j : Fin N) (s : Finset ι)
    (f : ι → LocalOp d) :
    embedSiteOp j (∑ i ∈ s, f i) = ∑ i ∈ s, embedSiteOp j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using embedSiteOp_smul j (0 : ℂ) (0 : LocalOp d)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, embedSiteOp_add, ih, Finset.sum_insert ha]

@[simp]
lemma sum_siteProj {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) :
    ∑ a : Fin d, C.siteProj j a = 1 := by
  simp only [siteProj_def]
  rw [← embedSiteOp_sum, sum_localEigproj, embedSiteOp_one]

/-- Operator-norm bound $\lVert \iota_j(P_j^a) \rVert \le 1$. -/
lemma norm_siteProj_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    ‖C.siteProj j a‖ ≤ 1 := by
  have : NeZero d := ⟨(Fin.pos a).ne'⟩
  rw [siteProj_def, norm_embedSiteOp]
  exact norm_localEigproj_le (C.hlocal_sa j) a

/-- Embedded left eigenvalue identity $\iota_j(\hat{s}_j) \iota_j(P_j^a) = e_j^a \iota_j(P_j^a)$. -/
lemma embed_localOp_mul_siteProj {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a : Fin d) :
    embedSiteOp j (C.localOp j) * C.siteProj j a =
      (localEigval (C.hlocal_sa j) a : ℂ) • C.siteProj j a := by
  rw [siteProj_def, ← embedSiteOp_mul, mul_localEigproj, embedSiteOp_smul]

/-- Time-reversal invariance of embedded site eigenprojectors. -/
lemma reverse_siteProj {N d : ℕ} (C : DisorderedSpinChain N d) (T : ℝ) (j : Fin N) (a : Fin d) :
    (C.reverse T).siteProj j a = C.siteProj j a := by
  rw [siteProj_def, siteProj_def]
  exact congr_arg (embedSiteOp j) (localEigproj_congr (congr_fun (C.reverse_localOp T) j)
    ((C.reverse T).hlocal_sa j) (C.hlocal_sa j) a)

end DisorderedSpinChain

end SpinChainModel

section OperatorStringsAndSuperoperatorAdjoint

/-- Trace $\mathrm{Tr}(T) = \sum_{q=0}^{d-1} \langle e_q, T e_q \rangle_{\mathbb{C}}$ of a
single-site operator on `LocalSpace d`. -/
noncomputable def localTrace {d : ℕ} (T : LocalOp d) : ℂ :=
  ∑ q : Fin d, ⟪EuclideanSpace.single q (1 : ℂ), T (EuclideanSpace.single q (1 : ℂ))⟫_ℂ

/-- Definitional expansion of `localTrace`. -/
lemma localTrace_def {d : ℕ} (T : LocalOp d) :
    localTrace T =
      ∑ q : Fin d, ⟪EuclideanSpace.single q (1 : ℂ), T (EuclideanSpace.single q (1 : ℂ))⟫_ℂ := by
  rfl

/-- Operator trace
$\mathrm{Tr}(A) = \sum_x \langle |x\rangle, A |x\rangle \rangle_{\mathbb{C}}$
on `SpinChainOp N d`. -/
noncomputable def opTrace {N d : ℕ} (A : SpinChainOp N d) : ℂ :=
  ∑ x : Fin N → Fin d, ⟪chainKet x, A (chainKet x)⟫_ℂ

/-- Definitional expansion of `opTrace`. -/
lemma opTrace_def {N d : ℕ} (A : SpinChainOp N d) :
    opTrace A = ∑ x : Fin N → Fin d, ⟪chainKet x, A (chainKet x)⟫_ℂ := by
  rfl

/-- Cyclic invariance $\mathrm{Tr}(A B) = \mathrm{Tr}(B A)$ of `opTrace`. -/
lemma opTrace_mul_comm {N d : ℕ} (A B : SpinChainOp N d) :
    opTrace (A * B) = opTrace (B * A) := by
  simp only [opTrace_def, matrixElem_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Normalized Hilbert–Schmidt trace inner product
$\langle A, B \rangle_{\mathrm{HS}} := d^{-N} \mathrm{Tr}(A^\dagger B)$ on `SpinChainOp N d`
(Sec. II.B). -/
noncomputable def hsInner {N d : ℕ} (A B : SpinChainOp N d) : ℂ :=
  ((d : ℂ) ^ N)⁻¹ * opTrace (A.adjoint * B)

/-- Definitional expansion of `hsInner`. -/
lemma hsInner_def {N d : ℕ} (A B : SpinChainOp N d) :
    hsInner A B = ((d : ℂ) ^ N)⁻¹ * opTrace (A.adjoint * B) := by
  rfl

/-- For self-adjoint observables ($A^\dagger = A$), `hsInner A B = d^{-N} opTrace (A * B)`. -/
lemma hsInner_of_selfAdjoint {N d : ℕ} {A : SpinChainOp N d} (hA : A.adjoint = A)
    (B : SpinChainOp N d) :
    hsInner A B = ((d : ℂ) ^ N)⁻¹ * opTrace (A * B) := by
  rw [hsInner_def, hA]

/-- Tensor-product operator string $X^\nu := \bigotimes_{j=0}^{N-1} X_j^{\nu_j}$ represented as
the commuting product of embedded single-site operators (Sec. II.B, Eq. (5)). -/
noncomputable def operatorString {N d : ℕ} (T : Fin N → LocalOp d) : SpinChainOp N d :=
  ((List.finRange N).map fun j ↦ embedSiteOp j (T j)).prod

/-- Definitional expansion of `operatorString`. -/
lemma operatorString_def {N d : ℕ} (T : Fin N → LocalOp d) :
    operatorString T = ((List.finRange N).map fun j ↦ embedSiteOp j (T j)).prod := by
  rfl

private def splitSiteEquiv_def {N d : ℕ} (j : Fin N) :
    (Fin N → Fin d) ≃ Fin d × ({i : Fin N // i ≠ j} → Fin d) where
  toFun x := (x j, fun i ↦ x i.1)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp [i.2]

private lemma sum_cfg_site_collapse {N d : ℕ} (j : Fin N) (m : Fin N → Fin d)
    (f : (Fin N → Fin d) → ℂ) (hf : ∀ w, (∃ i ≠ j, w i ≠ m i) → f w = 0) :
    ∑ w : Fin N → Fin d, f w = ∑ q : Fin d, f (Function.update m j q) := by
  rw [Fintype.sum_equiv (splitSiteEquiv_def j) _
    (fun p ↦ f ((splitSiteEquiv_def j).symm p)) (fun _ ↦ by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single (fun i : {i : Fin N // i ≠ j} ↦ m i.1)]
  · have hupd :
        (splitSiteEquiv_def j).symm (q, fun i : {i : Fin N // i ≠ j} ↦ m i.1) =
          Function.update m j q := by
      ext i
      by_cases hij : i = j <;> simp [splitSiteEquiv_def, hij]
    rw [hupd]
  · intro u _ hu
    refine hf _ ?_
    by_contra hall
    push Not at hall
    exact hu (funext fun i ↦ by simpa [splitSiteEquiv_def, i.2] using hall i.1 i.2)
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma matrixElem_list_prod_embedSiteOp {N d : ℕ} (T : Fin N → LocalOp d) :
    ∀ (L : List (Fin N)), L.Nodup → ∀ (x z : Fin N → Fin d),
      ⟪chainKet x, (L.map fun j ↦ embedSiteOp j (T j)).prod (chainKet z)⟫_ℂ =
        if ∀ i, i ∉ L → x i = z i then
          ∏ j ∈ L.toFinset,
            ⟪EuclideanSpace.single (x j) (1 : ℂ), T j (EuclideanSpace.single (z j) (1 : ℂ))⟫_ℂ
        else 0
  | [], _, x, z => by
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self, inner_chainKet_chainKet,
      List.not_mem_nil, not_false_eq_true, forall_true_left, List.toFinset_nil, Finset.prod_empty]
    by_cases hxz : x = z
    · subst hxz
      simp
    · have hnot : ¬ ∀ i : Fin N, x i = z i := fun hall ↦ hxz (funext hall)
      simp [hxz, hnot]
  | j :: L, hnd, x, z => by
    obtain ⟨hjL, hndL⟩ := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.prod_cons]
    rw [matrixElem_mul, sum_cfg_site_collapse j x]
    · have hterm : ∀ q : Fin d,
          ⟪chainKet x, embedSiteOp j (T j) (chainKet (Function.update x j q))⟫_ℂ *
            ⟪chainKet (Function.update x j q),
              (L.map fun k ↦ embedSiteOp k (T k)).prod (chainKet z)⟫_ℂ =
          if q = z j ∧ ∀ i, i ∉ j :: L → x i = z i then
            ⟪EuclideanSpace.single (x j) (1 : ℂ), T j (EuclideanSpace.single (z j) (1 : ℂ))⟫_ℂ *
              ∏ k ∈ L.toFinset,
                ⟪EuclideanSpace.single (x k) (1 : ℂ),
                  T k (EuclideanSpace.single (z k) (1 : ℂ))⟫_ℂ
          else 0 := by
        intro q
        rw [matrixElem_embedSiteOp,
          ite_eq_left (fun i hi ↦ by simp [hi]),
          Function.update_self,
          matrixElem_list_prod_embedSiteOp T L hndL (Function.update x j q) z]
        by_cases hcond : q = z j ∧ ∀ i, i ∉ j :: L → x i = z i
        · obtain ⟨rfl, hout⟩ := hcond
          have hallL : ∀ i, i ∉ L → Function.update x j (z j) i = z i := by
            intro i hiL
            by_cases hij : i = j
            · subst hij
              simp
            · simp [hij, hout i (List.not_mem_cons_of_ne_of_not_mem hij hiL)]
          rw [ite_eq_left hallL, ite_eq_left ⟨rfl, hout⟩]
          congr 1
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := fun h ↦ hjL (h ▸ List.mem_toFinset.1 hk)
          simp [hkj]
        · rw [ite_eq_right hcond]
          have hnotL : ¬ ∀ i, i ∉ L → Function.update x j q i = z i := by
            intro hallL
            apply hcond
            refine ⟨by simpa using hallL j hjL, fun i hi ↦ ?_⟩
            have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
            have hiL : i ∉ L := fun h ↦ hi (List.mem_cons_of_mem j h)
            simpa [hij] using hallL i hiL
          rw [ite_eq_right hnotL, mul_zero]
      simp_rw [hterm]
      by_cases hout : ∀ i, i ∉ j :: L → x i = z i
      · rw [ite_eq_left hout, List.toFinset_cons,
          Finset.prod_insert (mt List.mem_toFinset.1 hjL)]
        by_cases hj_univ : (z j : Fin d) ∈ (Finset.univ : Finset (Fin d))
        · rw [Finset.sum_eq_single (z j)]
          · rw [ite_eq_left ⟨rfl, hout⟩]
          · intro q _ hq
            rw [ite_eq_right (fun h ↦ hq h.1)]
          · intro hmem
            exact (hmem hj_univ).elim
        · exact (hj_univ (Finset.mem_univ _)).elim
      · rw [ite_eq_right hout]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [ite_eq_right (fun h ↦ hout h.2)]
    · intro w ⟨i, hij, hwi⟩
      rw [matrixElem_embedSiteOp, ite_eq_right (fun hall ↦ hwi (hall i hij).symm), zero_mul]

/-- Matrix element of `operatorString T` in the computational basis:
$\langle |x\rangle, X^\nu |z\rangle \rangle = \prod_j \langle e_{x_j}, T_j e_{z_j} \rangle$. -/
lemma matrixElem_operatorString {N d : ℕ} (T : Fin N → LocalOp d) (x z : Fin N → Fin d) :
    ⟪chainKet x, operatorString T (chainKet z)⟫_ℂ =
      ∏ j : Fin N,
        ⟪EuclideanSpace.single (x j) (1 : ℂ), T j (EuclideanSpace.single (z j) (1 : ℂ))⟫_ℂ := by
  rw [operatorString_def, matrixElem_list_prod_embedSiteOp T (List.finRange N)
    (List.nodup_finRange N) x z]
  have hall : ∀ i : Fin N, i ∉ List.finRange N → x i = z i :=
    fun i hi ↦ (hi (List.mem_finRange i)).elim
  have htoFin : (List.finRange N).toFinset = Finset.univ := by
    ext i
    simp
  rw [ite_eq_left hall, htoFin]

/-- Support of `operatorString T` on any subset `S` outside which `T j = 1`. -/
lemma isSupportedOn_operatorString_of_eq_one {N d : ℕ} {S : Finset (Fin N)}
    {T : Fin N → LocalOp d} (hT : ∀ j ∉ S, T j = 1) :
    IsSupportedOn S (operatorString T) := by
  rw [operatorString_def]
  suffices ∀ L : List (Fin N),
      IsSupportedOn S ((L.map fun j ↦ embedSiteOp j (T j)).prod) from
    this (List.finRange N)
  intro L
  induction L with
  | nil => exact isSupportedOn_one S
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons]
    by_cases hj : j ∈ S
    · exact ((isSupportedOn_embedSiteOp j (T j)).mono
        (Finset.singleton_subset_iff.2 hj)).mul ih
    · rw [hT j hj, embedSiteOp_one, one_mul]
      exact ih

/-- Action of the projection superoperator $\mathcal{P}_\omega$ on a tensor-product operator
string $X^\nu = \bigotimes_j X_j^{\nu_j}$ with $X_j^0 = I_j$ and $\mathrm{Tr}(X_j^\mu) = 0$
for $\mu \ne 0$ (Sec. II.B, Eq. (6)):
$\mathcal{P}_\omega X^\nu = \bigl(1 - \prod_{j \in \omega} \delta_{\nu_j, 0}\bigr) X^\nu$. -/
theorem projSuperop_operatorString_eq {N d : ℕ} {ι : Type*} [DecidableEq ι]
    (X : Fin N → ι → LocalOp d) (ν₀ : ι) (hX0 : ∀ j, X j ν₀ = 1)
    (hXtr : ∀ j μ, μ ≠ ν₀ → localTrace (X j μ) = 0)
    (ω : Finset (Fin N)) (ν : Fin N → ι) :
    projSuperop ω (operatorString fun j ↦ X j (ν j)) =
      ((1 : ℂ) - ∏ j ∈ ω, if ν j = ν₀ then 1 else 0) •
        operatorString (fun j ↦ X j (ν j)) := by
  let T : Fin N → LocalOp d := fun j ↦ X j (ν j)
  by_cases hall : ∀ j ∈ ω, ν j = ν₀
  · have hprod_one : (∏ j ∈ ω, if ν j = ν₀ then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ ite_eq_left (hall j hj)
    have hsupp : IsSupportedOn (Finset.univ \ ω) (operatorString T) := by
      refine isSupportedOn_operatorString_of_eq_one fun j hj ↦ ?_
      have hjω : j ∈ ω := by
        by_contra hnot
        exact hj (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hnot⟩)
      dsimp only [T]
      rw [hall j hjω, hX0 j]
    have hzero : projSuperop ω (operatorString T) = 0 :=
      projSuperop_eq_zero_of_disjoint disjoint_sdiff_self_right hsupp
    rw [hprod_one, sub_self, zero_smul]
    exact hzero
  · push Not at hall
    obtain ⟨j₀, hj₀ω, hj₀ne⟩ := hall
    have hprod_zero : (∏ j ∈ ω, if ν j = ν₀ then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero hj₀ω (ite_eq_right hj₀ne)
    have hpt_zero : partialTraceChannel ω (operatorString T) = 0 := by
      apply ext_chainKet
      intro x z
      rw [matrixElem_partialTraceChannel, zero_apply, inner_zero_right]
      split_ifs with hxz
      · have hsum_zero :
            ∑ y : ω → Fin d,
              ⟪chainKet (spliceSubset ω y x), operatorString T (chainKet (spliceSubset ω y z))⟫_ℂ =
            0 := by
          simp_rw [matrixElem_operatorString]
          have hsplit : ∀ y : ω → Fin d,
              (∏ j : Fin N,
                ⟪EuclideanSpace.single (spliceSubset ω y x j) (1 : ℂ),
                  T j (EuclideanSpace.single (spliceSubset ω y z j) (1 : ℂ))⟫_ℂ) =
              (∏ i : ω,
                ⟪EuclideanSpace.single (y i) (1 : ℂ),
                  T i.1 (EuclideanSpace.single (y i) (1 : ℂ))⟫_ℂ) *
              (∏ j ∈ Finset.univ \ ω,
                ⟪EuclideanSpace.single (x j) (1 : ℂ),
                  T j (EuclideanSpace.single (z j) (1 : ℂ))⟫_ℂ) := by
            intro y
            have huniv : (Finset.univ : Finset (Fin N)) = ω ∪ (Finset.univ \ ω) := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
              exact em (j ∈ ω)
            conv_lhs => rw [huniv]
            rw [Finset.prod_union disjoint_sdiff_self_right]
            congr 1
            · rw [← Finset.prod_coe_sort ω]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [spliceSubset_of_mem ω y x i.2, spliceSubset_of_mem ω y z i.2]
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hjnot : j ∉ ω := (Finset.mem_sdiff.1 hj).2
              rw [spliceSubset_of_notMem ω y x hjnot, spliceSubset_of_notMem ω y z hjnot]
          simp_rw [hsplit]
          rw [← Finset.sum_mul,
            ← Fintype.prod_sum (fun (i : ω) (q : Fin d) ↦
              ⟪EuclideanSpace.single q (1 : ℂ), T i.1 (EuclideanSpace.single q (1 : ℂ))⟫_ℂ)]
          have htr0 : (∏ i : ω, localTrace (T i.1)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀ω⟩ : ω)) (hXtr j₀ (ν j₀) hj₀ne)
          change (∏ i : ω, localTrace (T i.1)) * _ = 0
          rw [htr0, zero_mul]
        rw [hsum_zero, mul_zero]
      · rfl
    rw [projSuperop_def, hpt_zero, sub_zero, hprod_zero, sub_zero, one_smul]

/-- Hilbert–Schmidt adjoint identity $\langle X, \mathcal{U}_H(t, t') Y \rangle_{\mathrm{HS}} =
\langle \mathcal{U}_H(t', t) X, Y \rangle_{\mathrm{HS}}$, showing $\mathcal{U}_H(t, t')^\dagger =
\mathcal{U}_H(t', t)$ with respect to `hsInner` (Sec. II.B, above Eq. (8)). -/
theorem hsInner_superProp_adjoint {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (t t' : ℝ) (X Y : SpinChainOp N d) :
    hsInner X (superProp H t t' Y) = hsInner (superProp H t' t X) Y := by
  set U : SpinChainOp N d :=
    backwardSchrodingerProp H t * (backwardSchrodingerProp H t').adjoint
  have hst : superProp H t t' Y = U * Y * U.adjoint := by
    simp only [superProp_def, U, adjoint_mul_op, ContinuousLinearMap.adjoint_adjoint, mul_assoc]
  have hts : superProp H t' t X = U.adjoint * X * U := by
    simp only [superProp_def, U, adjoint_mul_op, ContinuousLinearMap.adjoint_adjoint, mul_assoc]
  rw [hsInner_def, hsInner_def, hst, hts]
  congr 1
  have hadj : (U.adjoint * X * U).adjoint = U.adjoint * X.adjoint * U := by
    simp only [adjoint_mul_op, ContinuousLinearMap.adjoint_adjoint, mul_assoc]
  rw [hadj]
  calc opTrace (X.adjoint * (U * Y * U.adjoint))
      = opTrace ((X.adjoint * U * Y) * U.adjoint) := by simp only [mul_assoc]
    _ = opTrace (U.adjoint * (X.adjoint * U * Y)) := opTrace_mul_comm _ _
    _ = opTrace ((U.adjoint * X.adjoint * U) * Y) := by simp only [mul_assoc]

/-- All four evolution superoperator differential equations (Sec. II.B, Eq. (8)), identifying
$\mathcal{U}_H(t, t')^\dagger = \mathcal{U}_H(t', t)$ via `hsInner_superProp_adjoint`:
1. $\partial_t \mathcal{U}_H(t, t') B = \mathcal{L}_H(t) \mathcal{U}_H(t, t') B$,
2. $\partial_{t'} \mathcal{U}_H(t, t') B = -\mathcal{U}_H(t, t') \mathcal{L}_H(t') B$,
3. $\partial_t \mathcal{U}_H(t', t) B = -\mathcal{U}_H(t', t) \mathcal{L}_H(t) B$,
4. $\partial_{t'} \mathcal{U}_H(t', t) B = \mathcal{L}_H(t') \mathcal{U}_H(t', t) B$. -/
theorem superProp_deriv_eqns {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (hsa : ∀ u, (H u).adjoint = H u) (t t' : ℝ) (B : SpinChainOp N d) :
    HasDerivAt (fun u ↦ superProp H u t' B) (liouvillian H t (superProp H t t' B)) t ∧
    HasDerivAt (fun u ↦ superProp H t u B) (-superProp H t t' (liouvillian H t' B)) t' ∧
    HasDerivAt (fun u ↦ superProp H t' u B) (-superProp H t' t (liouvillian H t B)) t ∧
    HasDerivAt (fun u ↦ superProp H u t B) (liouvillian H t' (superProp H t' t B)) t' :=
  ⟨hasDerivAt_superProp_left hH hsa t t' B,
   hasDerivAt_superProp_right hH hsa t t' B,
   hasDerivAt_superProp_right hH hsa t' t B,
   hasDerivAt_superProp_left hH hsa t' t B⟩

end OperatorStringsAndSuperoperatorAdjoint

end Papers.arxiv_2409_17242
