module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Papers.arxiv_2411_07951.PolygonAnsatz

/-!
# Symmetry Subspaces and Weak PDE Systems in Dimension 3

Symmetric Hilbert subspaces `X_k` and `\tilde{X}_k`, kernel decomposition `K_{k,t}` /
`K_{k,t}^\perp`, coupling matrix `(β_{ij})`, and weak `\dot{H}^1(ℝ³)` solution predicates for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.XkSubmodule`, `Xk`, `tildeXkSubmodule`, `tildeXk`, `Kkt`, `KktPerp`:
  symmetric Hilbert subspaces `X_k` and `\tilde{X}_k`, finite-dimensional kernel `K_{k,t}`, and
  orthogonal complement `K_{k,t}^\perp`.
* `couplingMatrix`, `IsWeakSys2`, `IsWeakSys2PosPart`, `IsWeakSysM`, `IsWeakNonlocalSys`,
  `IsWeakNonlocalSysPosPart`:
  weak `D^{1,2}_0(ℝ³)` solution predicates for the 2-component, `m`-component, and reduced
  nonlocal systems.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.invarianceEven}`–`\eqref{E.Xk}`, `\eqref{E.Kk}` (repaired), Remark L1495–1498:
    `XkSubmodule`, `Xk`, `tildeXkSubmodule`, `tildeXk`, `Kkt`, `KktPerp`.
  * `\eqref{E.systemGeneralIntro}`, `\eqref{E.beta}`, `\eqref{2m}`, `\eqref{E.system2eq}`,
    `\eqref{E.system2eq+}`, `\eqref{2222}`, `\eqref{E.problem+}`:
    `couplingMatrix`, `IsWeakSysM`, `IsWeakSys2`, `IsWeakSys2PosPart`, `IsWeakNonlocalSys`,
    `IsWeakNonlocalSysPosPart`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Symmetry Hilbert Subspaces `X_k`, `\tilde{X}_k`, and Kernel `K_{k,t}` -/

private def fixedClosedSubmodule (L : DotH1 ≃ₗᵢ[ℝ] DotH1) : ClosedSubmodule ℝ DotH1 where
  toSubmodule := LinearMap.eqLocus L.toLinearMap LinearMap.id
  isClosed' := isClosed_eq L.continuous continuous_id

private lemma mem_fixedClosedSubmodule_iff {L : DotH1 ≃ₗᵢ[ℝ] DotH1} {u : DotH1} :
    u ∈ fixedClosedSubmodule L ↔ L u = u :=
  Iff.rfl

/-- Symmetry Hilbert subspace `X_k ⊂ \dot{H}^1(ℝ³)` as a closed submodule. -/
def XkSubmodule (k : ℕ) : ClosedSubmodule ℝ DotH1 :=
  fixedClosedSubmodule (Sobolev.d1p0CompLinearIsometryEquiv reflX2) ⊓
    fixedClosedSubmodule (Sobolev.d1p0CompLinearIsometryEquiv reflX3) ⊓
    fixedClosedSubmodule (Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k))) ⊓
    fixedClosedSubmodule (Sobolev.kelvinD1p0Equiv 3 (by omega))

/-- Symmetry Hilbert subspace `X_k` as a `Submodule ℝ DotH1`. -/
def Xk (k : ℕ) : Submodule ℝ DotH1 := (XkSubmodule k).toSubmodule

/-- Membership characterization for `X_k`. -/
@[simp]
theorem mem_Xk_iff {k : ℕ} {φ : DotH1} :
    φ ∈ Xk k ↔
      Sobolev.d1p0CompLinearIsometryEquiv reflX2 φ = φ ∧
      Sobolev.d1p0CompLinearIsometryEquiv reflX3 φ = φ ∧
      Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k)) φ = φ ∧
      Sobolev.kelvinD1p0Equiv 3 (by omega) φ = φ := by
  simp only [Xk, ClosedSubmodule.mem_toSubmodule_iff, XkSubmodule, ClosedSubmodule.mem_inf,
    mem_fixedClosedSubmodule_iff, and_assoc]

/-- `Xk k` is a complete inner product space. -/
scoped instance instCompleteSpaceXk (k : ℕ) : CompleteSpace (Xk k) :=
  (XkSubmodule k).isClosed.completeSpace_coe

/-- Extended symmetry subspace `\tilde{X}_k ⊂ X_k` for `m ≥ 3` (`q = m - 1`). -/
def tildeXkSubmodule (m k : ℕ) : ClosedSubmodule ℝ DotH1 :=
  XkSubmodule k ⊓
    ⨅ r : Fin (m - 1),
      fixedClosedSubmodule (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r))

/-- Extended symmetry subspace `\tilde{X}_k` as a `Submodule ℝ DotH1`. -/
def tildeXk (m k : ℕ) : Submodule ℝ DotH1 := (tildeXkSubmodule m k).toSubmodule

/-- Membership characterization for `\tilde{X}_k`. -/
@[simp]
theorem mem_tildeXk_iff {m k : ℕ} {φ : DotH1} :
    φ ∈ tildeXk m k ↔
      φ ∈ Xk k ∧
      ∀ r : Fin (m - 1), Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) φ = φ := by
  simp only [tildeXk, Xk, ClosedSubmodule.mem_toSubmodule_iff, tildeXkSubmodule,
    ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf, mem_fixedClosedSubmodule_iff]

/-- Inclusion `\tilde{X}_k ≤ X_k`. -/
theorem tildeXk_le_Xk (m k : ℕ) : tildeXk m k ≤ Xk k := fun _ h ↦ (mem_tildeXk_iff.mp h).1

/-- `\tilde{X}_k` is a complete inner product space. -/
scoped instance instCompleteSpaceTildeXk (m k : ℕ) : CompleteSpace (tildeXk m k) :=
  (tildeXkSubmodule m k).isClosed.completeSpace_coe

/-- Repaired kernel subspace `\mathcal{K}_{k,t} := \mathrm{span}\{P_{X_k}(Z_{k,t})\} ⊂ X_k`. -/
def Kkt (k : ℕ) (t β : ℝ) : Submodule ℝ DotH1 :=
  Submodule.span ℝ {(Xk k).starProjection (ZktD1p0 k t β)}

/-- Orthogonality complement `\mathcal{K}_{k,t}^\perp = \{φ ∈ X_k : ⟪φ, Z_{k,t}⟫ = 0\}`. -/
def KktPerp (k : ℕ) (t β : ℝ) : Submodule ℝ DotH1 :=
  (Kkt k t β)ᗮ ⊓ Xk k

/-- Inclusion `Kkt k t β ≤ Xk k`. -/
theorem Kkt_le_Xk (k : ℕ) (t β : ℝ) : Kkt k t β ≤ Xk k := by
  rw [Kkt, Submodule.span_singleton_le_iff_mem]
  exact Submodule.starProjection_apply_mem (Xk k) _

/-- Inclusion `KktPerp k t β ≤ Xk k`. -/
theorem KktPerp_le_Xk (k : ℕ) (t β : ℝ) : KktPerp k t β ≤ Xk k := inf_le_right

/-- Membership characterization `φ ∈ KktPerp k t β ↔ φ ∈ Xk k ∧ ⟪φ, ZktD1p0 k t β⟫ = 0`. -/
@[simp]
theorem mem_KktPerp_iff {k : ℕ} {t β : ℝ} {φ : DotH1} :
    φ ∈ KktPerp k t β ↔ φ ∈ Xk k ∧ ⟪φ, ZktD1p0 k t β⟫_ℝ = 0 := by
  rw [KktPerp, Submodule.mem_inf, Submodule.mem_orthogonal, Kkt]
  constructor
  · rintro ⟨horth, hφ⟩
    refine ⟨hφ, ?_⟩
    have hp := horth ((Xk k).starProjection (ZktD1p0 k t β)) (Submodule.subset_span rfl)
    have hdiff := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β) φ hφ
    rw [inner_sub_left] at hdiff
    rw [real_inner_comm]
    linarith
  · rintro ⟨hφ, horth⟩
    refine ⟨fun w hw ↦ ?_, hφ⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    have hdiff := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β) φ hφ
    rw [inner_sub_left] at hdiff
    rw [real_inner_comm] at horth
    rw [real_inner_smul_left]
    have hproj : ⟪(Xk k).starProjection (ZktD1p0 k t β), φ⟫_ℝ = 0 := by linarith
    rw [hproj, mul_zero]

/-- `KktPerp k t β` is a closed, complete subspace of `DotH1`. -/
theorem isClosed_KktPerp (k : ℕ) (t β : ℝ) : IsClosed (KktPerp k t β : Set DotH1) :=
  (Submodule.isClosed_orthogonal (Kkt k t β)).inter (XkSubmodule k).isClosed

/-- `KktPerp k t β` is a complete inner product space. -/
scoped instance instCompleteSpaceKktPerp (k : ℕ) (t β : ℝ) : CompleteSpace (KktPerp k t β) :=
  (isClosed_KktPerp k t β).completeSpace_coe

/-- `Kkt k t β` is finite-dimensional (and hence complete). -/
scoped instance instFiniteDimensionalKkt (k : ℕ) (t β : ℝ) : FiniteDimensional ℝ (Kkt k t β) := by
  rw [Kkt]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)

/-! ### 2. Coupling Matrix and Weak PDE Predicates -/

/-- Coupling matrix `(β_{ij})` satisfying `\eqref{E.beta}`: `β_{ii} = 1`, `β_{im} = β_{mi} = β`,
and `β_{ij} = α` for `i ≠ j` in `{1, ..., m - 1}`. -/
def couplingMatrix (m : ℕ) (α β : ℝ) (i j : Fin m) : ℝ :=
  if i = j then 1 else if (i : ℕ) + 1 = m ∨ (j : ℕ) + 1 = m then β else α

/-- Unfolding lemma for `couplingMatrix`. -/
theorem couplingMatrix_def (m : ℕ) (α β : ℝ) (i j : Fin m) :
    couplingMatrix m α β i j =
      if i = j then 1 else if (i : ℕ) + 1 = m ∨ (j : ℕ) + 1 = m then β else α := by rfl

/-- Weak `\dot{H}^1(ℝ³)` solution predicate for the 2-component system `\eqref{E.system2eq}`:
`-Δ u = u⁵ + β u² v³`, `-Δ v = v⁵ + β u³ v²`, `u, v ≩ 0`. -/
def IsWeakSys2 (β : ℝ) (u v : DotH1) : Prop :=
  (∀ᵐ x ∂volume, 0 ≤ embVal u x) ∧ u ≠ 0 ∧
  (∀ᵐ x ∂volume, 0 ≤ embVal v x) ∧ v ≠ 0 ∧
  (∀ w : DotH1, ⟪u, w⟫_ℝ =
    ∫ x, (embVal u x ^ 5 + β * embVal u x ^ 2 * embVal v x ^ 3) * embVal w x) ∧
  (∀ w : DotH1, ⟪v, w⟫_ℝ =
    ∫ x, (embVal v x ^ 5 + β * embVal u x ^ 3 * embVal v x ^ 2) * embVal w x)

/-- Unfolding lemma for `IsWeakSys2`. -/
theorem isWeakSys2_def (β : ℝ) (u v : DotH1) :
    IsWeakSys2 β u v ↔
      (∀ᵐ x ∂volume, 0 ≤ embVal u x) ∧ u ≠ 0 ∧
      (∀ᵐ x ∂volume, 0 ≤ embVal v x) ∧ v ≠ 0 ∧
      (∀ w : DotH1, ⟪u, w⟫_ℝ =
        ∫ x, (embVal u x ^ 5 + β * embVal u x ^ 2 * embVal v x ^ 3) * embVal w x) ∧
      (∀ w : DotH1, ⟪v, w⟫_ℝ =
        ∫ x, (embVal v x ^ 5 + β * embVal u x ^ 3 * embVal v x ^ 2) * embVal w x) := Iff.rfl

/-- Weak `\dot{H}^1(ℝ³)` solution predicate for the truncated positive-part system
`\eqref{E.system2eq+}`. -/
def IsWeakSys2PosPart (β : ℝ) (u v : DotH1) : Prop :=
  (∀ w : DotH1, ⟪u, w⟫_ℝ =
    ∫ x, (max (embVal u x) 0 ^ 5 +
      β * max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3) * embVal w x) ∧
  (∀ w : DotH1, ⟪v, w⟫_ℝ =
    ∫ x, (max (embVal v x) 0 ^ 5 +
      β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2) * embVal w x)

/-- Unfolding lemma for `IsWeakSys2PosPart`. -/
theorem isWeakSys2PosPart_def (β : ℝ) (u v : DotH1) :
    IsWeakSys2PosPart β u v ↔
      (∀ w : DotH1, ⟪u, w⟫_ℝ =
        ∫ x, (max (embVal u x) 0 ^ 5 +
          β * max (embVal u x) 0 ^ 2 * max (embVal v x) 0 ^ 3) * embVal w x) ∧
      (∀ w : DotH1, ⟪v, w⟫_ℝ =
        ∫ x, (max (embVal v x) 0 ^ 5 +
          β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2) * embVal w x) := Iff.rfl

/-- Weak `\dot{H}^1(ℝ³)` solution predicate for the general `m`-component system
`\eqref{E.systemGeneralIntro}`. -/
def IsWeakSysM {m : ℕ} (βmat : Fin m → Fin m → ℝ) (u : Fin m → DotH1) : Prop :=
  ∀ i : Fin m,
    (∀ᵐ x ∂volume, 0 ≤ embVal (u i) x) ∧ u i ≠ 0 ∧
    ∀ w : DotH1, ⟪u i, w⟫_ℝ =
      ∫ x, (∑ j : Fin m, βmat i j * embVal (u i) x ^ 2 * embVal (u j) x ^ 3) * embVal w x

/-- Unfolding lemma for `IsWeakSysM`. -/
theorem isWeakSysM_def {m : ℕ} (βmat : Fin m → Fin m → ℝ) (u : Fin m → DotH1) :
    IsWeakSysM βmat u ↔
      ∀ i : Fin m,
        (∀ᵐ x ∂volume, 0 ≤ embVal (u i) x) ∧ u i ≠ 0 ∧
        ∀ w : DotH1, ⟪u i, w⟫_ℝ =
          ∫ x, (∑ j : Fin m, βmat i j * embVal (u i) x ^ 2 * embVal (u j) x ^ 3) *
            embVal w x := Iff.rfl

/-- Weak `\dot{H}^1(ℝ³)` solution predicate for the reduced nonlocal system `\eqref{2222}`. -/
def IsWeakNonlocalSys (m k : ℕ) (α β : ℝ) (u v : DotH1) : Prop :=
  (∀ᵐ x ∂volume, 0 ≤ embVal u x) ∧ u ≠ 0 ∧
  (∀ᵐ x ∂volume, 0 ≤ embVal v x) ∧ v ≠ 0 ∧
  (∀ w : DotH1, ⟪u, w⟫_ℝ =
    ∫ x, (embVal u x ^ 5 + β * embVal u x ^ 2 *
      ∑ r : Fin (m - 1),
        embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x ^ 3) *
      embVal w x) ∧
  (∀ w : DotH1, ⟪v, w⟫_ℝ =
    ∫ x, (embVal v x ^ 5 + β * embVal u x ^ 3 * embVal v x ^ 2 +
      α * embVal v x ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x ^ 3) *
      embVal w x)

/-- Unfolding lemma for `IsWeakNonlocalSys`. -/
theorem isWeakNonlocalSys_def (m k : ℕ) (α β : ℝ) (u v : DotH1) :
    IsWeakNonlocalSys m k α β u v ↔
      (∀ᵐ x ∂volume, 0 ≤ embVal u x) ∧ u ≠ 0 ∧
      (∀ᵐ x ∂volume, 0 ≤ embVal v x) ∧ v ≠ 0 ∧
      (∀ w : DotH1, ⟪u, w⟫_ℝ =
        ∫ x, (embVal u x ^ 5 + β * embVal u x ^ 2 *
          ∑ r : Fin (m - 1),
            embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x ^ 3) *
          embVal w x) ∧
      (∀ w : DotH1, ⟪v, w⟫_ℝ =
        ∫ x, (embVal v x ^ 5 + β * embVal u x ^ 3 * embVal v x ^ 2 +
          α * embVal v x ^ 2 *
            ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
              embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x ^ 3) *
          embVal w x) := Iff.rfl

/-- Weak `\dot{H}^1(ℝ³)` solution predicate for the truncated nonlocal system
`\eqref{E.problem+}`. -/
def IsWeakNonlocalSysPosPart (m k : ℕ) (α β : ℝ) (u v : DotH1) : Prop :=
  (∀ w : DotH1, ⟪u, w⟫_ℝ =
    ∫ x, (max (embVal u x) 0 ^ 5 + β * max (embVal u x) 0 ^ 2 *
      ∑ r : Fin (m - 1),
        max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3) *
      embVal w x) ∧
  (∀ w : DotH1, ⟪v, w⟫_ℝ =
    ∫ x, (max (embVal v x) 0 ^ 5 + β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2 +
      α * max (embVal v x) 0 ^ 2 *
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
          max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3) *
      embVal w x)

/-- Unfolding lemma for `IsWeakNonlocalSysPosPart`. -/
theorem isWeakNonlocalSysPosPart_def (m k : ℕ) (α β : ℝ) (u v : DotH1) :
    IsWeakNonlocalSysPosPart m k α β u v ↔
      (∀ w : DotH1, ⟪u, w⟫_ℝ =
        ∫ x, (max (embVal u x) 0 ^ 5 + β * max (embVal u x) 0 ^ 2 *
          ∑ r : Fin (m - 1),
            max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3) *
          embVal w x) ∧
      (∀ w : DotH1, ⟪v, w⟫_ℝ =
        ∫ x, (max (embVal v x) 0 ^ 5 + β * max (embVal u x) 0 ^ 3 * max (embVal v x) 0 ^ 2 +
          α * max (embVal v x) 0 ^ 2 *
            ∑ r ∈ Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0),
              max (embVal (Sobolev.d1p0CompLinearIsometryEquiv (rotPoly (m - 1) k r) v) x) 0 ^ 3) *
          embVal w x) := Iff.rfl

end Papers.arxiv_2411_07951
