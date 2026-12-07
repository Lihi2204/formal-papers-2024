module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Hodge Theory for Cochain Complexes of Finite-Dimensional Hilbert Spaces

This module formalizes the Hilbert-space cochain Hodge theory of Section 3.2 (codifferential and
nilpotency) and Section 3.3 (harmonic representatives, the Hodge isomorphism, the Hodge
decomposition, and the Hodge Laplacian characterization of harmonic forms) of *Hodge Theory for
Entanglement Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms.

All definitions and theorems are stated directly on a `ℤ`-indexed family `V : ℤ → Type*` of
finite-dimensional complex inner product spaces (`[∀ i, NormedAddCommGroup (V i)]`,
`[∀ i, InnerProductSpace ℂ (V i)]`, `[∀ i, FiniteDimensional ℂ (V i)]`) equipped with coboundary
maps `d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)`, assuming nilpotency
`hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0` only where mathematically required:

1. **Inner-product convention and codifferential $\delta^i$**: Mathlib's `inner ℂ x y` is
   conjugate-linear in `x` and linear in `y`, whereas Equation (85) of `arXiv:2410.12529v4` writes
   $\langle x, y \rangle_{\mathrm{paper}} = \overline{\langle x, y \rangle_{\mathrm{Mathlib}}} =
   \langle y, x \rangle_{\mathrm{Mathlib}}$ (explicitly noted as equivalent in Section 3.2). Under
   this correspondence, `cochainCodiff d i := LinearMap.adjoint (d i) : V (i + 1) →ₗ[ℂ] V i`
   satisfies both `inner ℂ (d i η) ω = inner ℂ η (cochainCodiff d i ω)` and
   `inner ℂ (cochainCodiff d i ω) η = inner ℂ ω (d i η)`, and inherits $\delta \circ \delta = 0$.
2. **Orthogonal decompositions and unique norm-minimizing harmonic representatives**:
   $V_i = \mathrm{im}(d^{i-1}) \oplus \ker(\delta^{i-1})$ and $V_i = \mathrm{im}(\delta^i) \oplus
   \ker(d^i)$, yielding in every cohomology class $c \in H^i$ a unique co-closed (hence harmonic)
   representative $\eta$, which strictly minimizes the Hilbert norm across all closed
   representatives of $c$.
3. **Hodge isomorphism and Hodge decomposition**: the canonical linear isomorphism
   $\mathrm{Harm}^i \simeq_{\mathbb{C}} H^i$ (`cochainHarmonicEquivCohomology`) and the unique
   orthogonal decomposition $\omega = d^{i-1}\lambda + \delta^i\eta + \xi$
   (`exists_cochainHodgeDecomposition`, `cochainHodgeDecomposition_summands_unique`,
   `cochainHodgeDecompositionEquiv`).
4. **Hodge Laplacian $\Delta^i = d^{i-1}\delta^{i-1} + \delta^i d^i$**: self-adjointness,
   $\langle \omega, \Delta^i \omega \rangle = \langle \delta^{i-1}\omega, \delta^{i-1}\omega
   \rangle + \langle d^i\omega, d^i\omega \rangle$, the Hodge-decomposition Laplacian reduction,
   and $\Delta^i \omega = 0 \iff d^i \omega = 0 \wedge \delta^{i-1}\omega = 0$.

## Main declarations

- `Papers.arxiv-2410.12529.cochainShiftEquiv`, `Papers.arxiv-2410.12529.dPrev`,
  `Papers.arxiv-2410.12529.CochainClosedSubmodule`, `Papers.arxiv-2410.12529.CochainExactSubmodule`,
  `Papers.arxiv-2410.12529.cochainExact_le_closed`, `Papers.arxiv-2410.12529.CochainCohomology`
- `Papers.arxiv-2410.12529.cochainCodiff`, `Papers.arxiv-2410.12529.codiffPrev`,
  `Papers.arxiv-2410.12529.cochainCodiff_comp_cochainCodiff`,
  `Papers.arxiv-2410.12529.codiffPrev_comp_cochainCodiff`
- `Papers.arxiv-2410.12529.CochainCoclosedSubmodule`,
  `Papers.arxiv-2410.12529.CochainCoexactSubmodule`,
  `Papers.arxiv-2410.12529.CochainHarmonicSubmodule`
- `Papers.arxiv-2410.12529.orthogonal_cochainExactSubmodule`,
  `Papers.arxiv-2410.12529.isCompl_cochainExact_coclosed`,
  `Papers.arxiv-2410.12529.orthogonal_cochainCoexactSubmodule`,
  `Papers.arxiv-2410.12529.isCompl_cochainCoexact_closed`
- `Papers.arxiv-2410.12529.norm_sq_add_dPrev_of_mem_coclosed`,
  `Papers.arxiv-2410.12529.existsUnique_cochainHarmonic_rep`,
  `Papers.arxiv-2410.12529.exists_cochainHarmonic_rep_norm_min`
- `Papers.arxiv-2410.12529.cochainHarmonicToCohomology`,
  `Papers.arxiv-2410.12529.cochainHarmonicEquivCohomology`
- `Papers.arxiv-2410.12529.exists_cochainHodgeDecomposition`,
  `Papers.arxiv-2410.12529.cochainHodgeDecomposition_summands_unique`,
  `Papers.arxiv-2410.12529.existsUnique_cochainHodgeDecomposition_summands`,
  `Papers.arxiv-2410.12529.cochainHodgeDecompositionEquiv`
- `Papers.arxiv-2410.12529.cochainLaplacian`, `Papers.arxiv-2410.12529.inner_cochainLaplacian_self`,
  `Papers.arxiv-2410.12529.cochainLaplacian_hodgeDecomposition`,
  `Papers.arxiv-2410.12529.cochainLaplacian_eq_zero_iff`,
  `Papers.arxiv-2410.12529.cochainLaplacian_eq_zero_iff_mem_harmonic`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 3.2 (Equations (92)–(93)): `cochainCodiff`, `inner_d_left`,
  `inner_cochainCodiff_left`, `eq_cochainCodiff_iff`, `cochainCodiff_comp_cochainCodiff`,
  `cochainCodiff_cochainCodiff`, `codiffPrev`, `codiffPrev_comp_cochainCodiff`,
  `CochainCoclosedSubmodule`.
- Section 3.3 Lemma 3.1 (`\label{lemma_harmonic_rep}`, Equations (96)–(101)):
  `orthogonal_cochainExactSubmodule`,
  `isCompl_cochainExact_coclosed`, `inner_add_dPrev_self_of_mem_coclosed`,
  `norm_sq_add_dPrev_of_mem_coclosed`, `norm_le_norm_add_dPrev_of_mem_coclosed`,
  `norm_le_of_cochainHarmonic_rep`, `existsUnique_cochainHarmonic_rep`,
  `exists_cochainHarmonic_rep_norm_min`.
- Section 3.3 Theorem 3.1 (`\label{bijection}`, Equation (102)): `cochainHarmonicToCohomology`,
  `cochainHarmonicToCohomology_injective`, `cochainHarmonicToCohomology_surjective`,
  `cochainHarmonicEquivCohomology`, `finrank_cochainHarmonicSubmodule_eq`.
- Section 3.3 Theorem 3.2 (`\label{hodge_decomp}`,
  Equations (103)–(107)): `orthogonal_cochainCoexactSubmodule`, `isCompl_cochainCoexact_closed`,
  `exists_cochainHodgeDecomposition`, `cochainHodgeDecomposition_summands_unique`,
  `existsUnique_cochainHodgeDecomposition_summands`, `cochainHodgeDecompositionEquiv`,
  `norm_sq_cochainHodgeDecomposition`.
- Section 3.3 Hodge Laplacian (`\label{harmonic_condition}`, Equations (108)–(115)):
  `cochainLaplacian`, `inner_cochainLaplacian_self`, `cochainLaplacian_hodgeDecomposition`,
  `cochainLaplacian_eq_zero_iff`, `cochainLaplacian_eq_zero_iff_mem_harmonic`,
  `ker_cochainLaplacian`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_12529

/-! ### 1. Cochain Degree Shifts, Closed and Exact Submodules, and Cohomology -/
section CochainComplex
variable {V : ℤ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
/-- Canonical complex linear isometric equivalence `V i ≃ₗᵢ[ℂ] V j` induced by a degree equality
`i = j` in a `ℤ`-graded family of complex inner product spaces. -/
def cochainShiftEquiv (V : ℤ → Type*) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] {i j : ℤ} (h : i = j) : V i ≃ₗᵢ[ℂ] V j :=
  h ▸ LinearIsometryEquiv.refl ℂ (V i)
theorem cochainShiftEquiv_def {i j : ℤ} (h : i = j) :
    cochainShiftEquiv V h = (h ▸ LinearIsometryEquiv.refl ℂ (V i)) := by rfl
@[simp] theorem cochainShiftEquiv_rfl (i : ℤ) :
    cochainShiftEquiv V (rfl : i = i) = LinearIsometryEquiv.refl ℂ (V i) := by rfl
@[simp] theorem cochainShiftEquiv_symm {i j : ℤ} (h : i = j) :
    (cochainShiftEquiv V h).symm = cochainShiftEquiv V h.symm := by subst h; rfl
@[simp] theorem cochainShiftEquiv_trans {i j k : ℤ} (hij : i = j) (hjk : j = k) :
    (cochainShiftEquiv V hij).trans (cochainShiftEquiv V hjk) =
      cochainShiftEquiv V (hij.trans hjk) := by subst hij; subst hjk; rfl
@[simp] theorem cochainShiftEquiv_apply_cochainShiftEquiv {i j k : ℤ} (hij : i = j)
    (hjk : j = k) (v : V i) :
    cochainShiftEquiv V hjk (cochainShiftEquiv V hij v) =
      cochainShiftEquiv V (hij.trans hjk) v := by subst hij; subst hjk; rfl
/-- The degree-$(i - 1)$ coboundary operator $d^{i-1} : V_{i-1} \to V_i$, transported along the
identity $(i - 1) + 1 = i$ so its codomain is $V_i$. -/
def dPrev (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : V (i - 1) →ₗ[ℂ] V i :=
  (cochainShiftEquiv V (sub_add_cancel i 1)).toLinearIsometry.toLinearMap.comp (d (i - 1))
theorem dPrev_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    dPrev d i = (cochainShiftEquiv V (sub_add_cancel i 1)).toLinearIsometry.toLinearMap.comp
      (d (i - 1)) := by rfl
theorem dPrev_apply (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) (lam : V (i - 1)) :
    dPrev d i lam = cochainShiftEquiv V (sub_add_cancel i 1) (d (i - 1) lam) := by rfl
private lemma cochainShiftEquiv_comp_d_eq (d : ∀ k : ℤ, V k →ₗ[ℂ] V (k + 1)) {j i : ℤ}
    (h : j = i) (h' : j + 1 = i + 1) :
    (cochainShiftEquiv V h').toLinearIsometry.toLinearMap.comp (d j) =
      (d i).comp (cochainShiftEquiv V h).toLinearIsometry.toLinearMap := by
  subst h; obtain rfl : h' = rfl := Subsingleton.elim _ _; rfl
/-- At degree $i + 1$, `dPrev d (i + 1)` coincides with `d i` precomposed with the canonical
degree-shift equivalence $(i + 1) - 1 = i$. -/
theorem dPrev_add_one (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    dPrev d (i + 1) =
      (d i).comp (cochainShiftEquiv V (add_sub_cancel_right i 1)).toLinearIsometry.toLinearMap :=
  cochainShiftEquiv_comp_d_eq d (add_sub_cancel_right i 1) (sub_add_cancel (i + 1) 1)
private lemma d_comp_cochainShiftEquiv_comp_d {d : ∀ k : ℤ, V k →ₗ[ℂ] V (k + 1)}
    (hd : ∀ k : ℤ, (d (k + 1)).comp (d k) = 0) {j i : ℤ} (h : j + 1 = i) :
    (d i).comp ((cochainShiftEquiv V h).toLinearIsometry.toLinearMap.comp (d j)) = 0 := by
  subst h; ext x; exact LinearMap.congr_fun (hd j) x
/-- Nilpotency $d^i \circ d^{i-1} = 0$ on $V_{i-1} \to V_i \to V_{i+1}$. -/
theorem d_comp_dPrev {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) : (d i).comp (dPrev d i) = 0 :=
  d_comp_cochainShiftEquiv_comp_d hd (sub_add_cancel i 1)
@[simp] theorem d_dPrev {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (lam : V (i - 1)) :
    d i (dPrev d i lam) = 0 := LinearMap.congr_fun (d_comp_dPrev hd i) lam
/-- The submodule $\ker(d^i) \subseteq V_i$ of closed $i$-cochains. -/
def CochainClosedSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : Submodule ℂ (V i) :=
  LinearMap.ker (d i)
theorem cochainClosedSubmodule_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainClosedSubmodule d i = LinearMap.ker (d i) := by rfl
@[simp, grind =] theorem mem_cochainClosedSubmodule_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    {i : ℤ} {ω : V i} : ω ∈ CochainClosedSubmodule d i ↔ d i ω = 0 := by exact LinearMap.mem_ker
/-- The submodule $\mathrm{im}(d^{i-1}) \subseteq V_i$ of exact $i$-cochains. -/
def CochainExactSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : Submodule ℂ (V i) :=
  LinearMap.range (dPrev d i)
theorem cochainExactSubmodule_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainExactSubmodule d i = LinearMap.range (dPrev d i) := by rfl
theorem mem_cochainExactSubmodule_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ} {ω : V i} :
    ω ∈ CochainExactSubmodule d i ↔ ∃ lam : V (i - 1), dPrev d i lam = ω := by
  exact LinearMap.mem_range
@[simp] theorem dPrev_mem_cochainExactSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ)
    (lam : V (i - 1)) : dPrev d i lam ∈ CochainExactSubmodule d i := by
  exact LinearMap.mem_range_self (dPrev d i) lam
/-- Every exact $i$-cochain is closed ($\mathrm{im}(d^{i-1}) \subseteq \ker(d^i)$) whenever
$d \circ d = 0$. -/
theorem cochainExact_le_closed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    CochainExactSubmodule d i ≤ CochainClosedSubmodule d i := by
  rintro _ ⟨lam, rfl⟩; exact d_dPrev hd i lam
/-- The $i$-th cohomology vector space $H^i = \ker(d^i) / \mathrm{im}(d^{i-1})$ of a cochain
family. -/
abbrev CochainCohomology (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : Type _ :=
  CochainClosedSubmodule d i ⧸
    (CochainExactSubmodule d i).comap (CochainClosedSubmodule d i).subtype
/-- Two closed $i$-cochains represent the same cohomology class in `CochainCohomology d i` if and
only if their difference lies in $\mathrm{im}(d^{i-1})$. -/
theorem cochainCohomology_mk_eq_mk_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ}
    {ω₁ ω₂ : CochainClosedSubmodule d i} :
    (Submodule.Quotient.mk ω₁ : CochainCohomology d i) = Submodule.Quotient.mk ω₂ ↔
      ∃ lam : V (i - 1), ω₁.1 - ω₂.1 = dPrev d i lam := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub,
    mem_cochainExactSubmodule_iff]
  exact exists_congr fun _ ↦ eq_comm
end CochainComplex

/-! ### 2. Codifferential, Nilpotency $\delta \circ \delta = 0$, and Orthogonal Complements -/
section CodifferentialAndHodge
variable {V : ℤ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
/-- The $i$-th codifferential operator $\delta^i : V_{i+1} \to V_i$, defined as the Hilbert-space
adjoint of the coboundary operator $d^i : V_i \to V_{i+1}$. -/
def cochainCodiff (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : V (i + 1) →ₗ[ℂ] V i :=
  LinearMap.adjoint (d i)
theorem cochainCodiff_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    cochainCodiff d i = LinearMap.adjoint (d i) := by rfl
/-- Right adjointness identity $\langle d^i \eta, \omega \rangle = \langle \eta, \delta^i \omega
\rangle$ for the codifferential `cochainCodiff`. -/
theorem inner_d_left (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) (η : V i) (ω : V (i + 1)) :
    inner ℂ (d i η) ω = inner ℂ η (cochainCodiff d i ω) := by
  exact (LinearMap.adjoint_inner_right (d i) η ω).symm
/-- Left adjointness identity $\langle \delta^i \omega, \eta \rangle = \langle \omega, d^i \eta
\rangle$ for the codifferential `cochainCodiff`. -/
theorem inner_cochainCodiff_left (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) (ω : V (i + 1))
    (η : V i) : inner ℂ (cochainCodiff d i ω) η = inner ℂ ω (d i η) := by
  exact LinearMap.adjoint_inner_left (d i) η ω
/-- Uniqueness of the codifferential as the Hilbert-space adjoint of $d^i$: a linear map
$\delta : V_{i+1} \to V_i$ equals `cochainCodiff d i` if and only if
$\langle \delta \omega, \eta \rangle = \langle \omega, d^i \eta \rangle$ for all $\omega$ and
$\eta$. -/
theorem eq_cochainCodiff_iff (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ)
    (δ : V (i + 1) →ₗ[ℂ] V i) :
    δ = cochainCodiff d i ↔ ∀ (ω : V (i + 1)) (η : V i), inner ℂ (δ ω) η = inner ℂ ω (d i η) := by
  exact LinearMap.eq_adjoint_iff δ (d i)
@[simp] theorem adjoint_cochainCodiff (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    LinearMap.adjoint (cochainCodiff d i) = d i := by exact LinearMap.adjoint_adjoint (d i)
/-- Nilpotency of the codifferential ($\delta^i \circ \delta^{i+1} = 0$), proved from
$0 = \langle \omega, d^{i+1}(d^i \eta) \rangle = \langle \delta^i(\delta^{i+1}\omega), \eta
\rangle$. -/
theorem cochainCodiff_comp_cochainCodiff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    (cochainCodiff d i).comp (cochainCodiff d (i + 1)) = 0 := by
  ext ω; refine ext_inner_right ℂ fun η ↦ ?_
  have hdd : d (i + 1) (d i η) = 0 := LinearMap.congr_fun (hd i) η
  rw [LinearMap.comp_apply, LinearMap.zero_apply, inner_cochainCodiff_left,
    inner_cochainCodiff_left, hdd, inner_zero_right, inner_zero_left]
@[simp] theorem cochainCodiff_cochainCodiff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V (i + 1 + 1)) :
    cochainCodiff d i (cochainCodiff d (i + 1) ω) = 0 :=
  LinearMap.congr_fun (cochainCodiff_comp_cochainCodiff hd i) ω
/-- The degree-$(i - 1)$ codifferential $\delta^{i-1} : V_i \to V_{i-1}$, defined as the
Hilbert-space adjoint of $d^{i-1} : V_{i-1} \to V_i$. -/
def codiffPrev (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : V i →ₗ[ℂ] V (i - 1) :=
  LinearMap.adjoint (dPrev d i)
theorem codiffPrev_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    codiffPrev d i = LinearMap.adjoint (dPrev d i) := by rfl
/-- Right adjointness identity $\langle d^{i-1} \omega, \eta \rangle = \langle \omega,
\delta^{i-1} \eta \rangle$ for `dPrev` and `codiffPrev`. -/
theorem inner_dPrev_left (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) (ω : V (i - 1)) (η : V i) :
    inner ℂ (dPrev d i ω) η = inner ℂ ω (codiffPrev d i η) := by
  exact (LinearMap.adjoint_inner_right (dPrev d i) ω η).symm
/-- Left adjointness identity $\langle \delta^{i-1} \eta, \omega \rangle = \langle \eta,
d^{i-1} \omega \rangle$ for `codiffPrev` and `dPrev`. -/
theorem inner_codiffPrev_left (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) (η : V i)
    (ω : V (i - 1)) : inner ℂ (codiffPrev d i η) ω = inner ℂ η (dPrev d i ω) := by
  exact LinearMap.adjoint_inner_left (dPrev d i) ω η
@[simp] theorem adjoint_codiffPrev (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    LinearMap.adjoint (codiffPrev d i) = dPrev d i := by exact LinearMap.adjoint_adjoint (dPrev d i)
/-- Compatibility between `codiffPrev d i` and `cochainCodiff d (i - 1)` along the degree-shift
isometry $(i - 1) + 1 = i$. -/
theorem codiffPrev_eq_cochainCodiff_comp (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    codiffPrev d i = (cochainCodiff d (i - 1)).comp
      (cochainShiftEquiv V (sub_add_cancel i 1)).symm.toLinearIsometry.toLinearMap := by
  let e := cochainShiftEquiv V (sub_add_cancel i 1)
  symm; rw [codiffPrev_def, LinearMap.eq_adjoint_iff]; intro y x
  rw [LinearMap.comp_apply, inner_cochainCodiff_left, dPrev_apply]
  change inner ℂ (e.symm y) (d (i - 1) x) = inner ℂ y (e (d (i - 1) x))
  have hiso := e.inner_map_map (e.symm y) (d (i - 1) x)
  rw [e.apply_symm_apply] at hiso; exact hiso.symm
/-- Nilpotency $\delta^{i-1} \circ \delta^i = 0$ on $V_{i+1} \to V_i \to V_{i-1}$. -/
theorem codiffPrev_comp_cochainCodiff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    (codiffPrev d i).comp (cochainCodiff d i) = 0 := by
  rw [codiffPrev_def, cochainCodiff_def, ← LinearMap.adjoint_comp, d_comp_dPrev hd i, map_zero]
@[simp] theorem codiffPrev_cochainCodiff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V (i + 1)) :
    codiffPrev d i (cochainCodiff d i ω) = 0 :=
  LinearMap.congr_fun (codiffPrev_comp_cochainCodiff hd i) ω
/-- The submodule $\ker(\delta^{i-1}) \subseteq V_i$ of co-closed $i$-cochains. -/
def CochainCoclosedSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : Submodule ℂ (V i) :=
  LinearMap.ker (codiffPrev d i)
theorem cochainCoclosedSubmodule_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainCoclosedSubmodule d i = LinearMap.ker (codiffPrev d i) := by rfl
@[simp, grind =] theorem mem_cochainCoclosedSubmodule_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    {i : ℤ} {ω : V i} : ω ∈ CochainCoclosedSubmodule d i ↔ codiffPrev d i ω = 0 := by
  exact LinearMap.mem_ker
/-- The submodule $\mathrm{im}(\delta^i) \subseteq V_i$ of co-exact $i$-cochains. -/
def CochainCoexactSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : Submodule ℂ (V i) :=
  LinearMap.range (cochainCodiff d i)
theorem cochainCoexactSubmodule_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainCoexactSubmodule d i = LinearMap.range (cochainCodiff d i) := by rfl
theorem mem_cochainCoexactSubmodule_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ} {ω : V i} :
    ω ∈ CochainCoexactSubmodule d i ↔ ∃ η : V (i + 1), cochainCodiff d i η = ω := by
  exact LinearMap.mem_range
@[simp] theorem cochainCodiff_mem_cochainCoexactSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1))
    (i : ℤ) (η : V (i + 1)) : cochainCodiff d i η ∈ CochainCoexactSubmodule d i := by
  exact LinearMap.mem_range_self (cochainCodiff d i) η
/-- Every co-exact $i$-cochain is co-closed ($\mathrm{im}(\delta^i) \subseteq
\ker(\delta^{i-1})$) whenever $d \circ d = 0$. -/
theorem cochainCoexact_le_coclosed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    CochainCoexactSubmodule d i ≤ CochainCoclosedSubmodule d i := by
  rintro _ ⟨η, rfl⟩; exact codiffPrev_cochainCodiff hd i η
/-- The submodule $\mathrm{Harm}^i = \ker(d^i) \cap \ker(\delta^{i-1}) \subseteq V_i$ of harmonic
$i$-cochains. -/
def CochainHarmonicSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : Submodule ℂ (V i) :=
  CochainClosedSubmodule d i ⊓ CochainCoclosedSubmodule d i
theorem cochainHarmonicSubmodule_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainHarmonicSubmodule d i =
      CochainClosedSubmodule d i ⊓ CochainCoclosedSubmodule d i := by rfl
@[simp, grind =] theorem mem_cochainHarmonicSubmodule_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    {i : ℤ} {ω : V i} :
    ω ∈ CochainHarmonicSubmodule d i ↔ d i ω = 0 ∧ codiffPrev d i ω = 0 := by rfl
theorem cochainHarmonic_le_closed (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainHarmonicSubmodule d i ≤ CochainClosedSubmodule d i := by
  rw [cochainHarmonicSubmodule_def]; exact inf_le_left
theorem cochainHarmonic_le_coclosed (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainHarmonicSubmodule d i ≤ CochainCoclosedSubmodule d i := by
  rw [cochainHarmonicSubmodule_def]; exact inf_le_right
/-- Orthogonal complement identity $(\mathrm{im}(d^{i-1}))^\perp = \ker(\delta^{i-1})$ in the
finite-dimensional Hilbert space $V_i$. -/
theorem orthogonal_cochainExactSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    (CochainExactSubmodule d i)ᗮ = CochainCoclosedSubmodule d i := by
  exact LinearMap.orthogonal_range (dPrev d i)
/-- Direct-sum decomposition $V_i = \mathrm{im}(d^{i-1}) \oplus \ker(\delta^{i-1})$ into exact and
co-closed $i$-cochains. -/
theorem isCompl_cochainExact_coclosed (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    IsCompl (CochainExactSubmodule d i) (CochainCoclosedSubmodule d i) := by
  let _ := FiniteDimensional.completeSpace ℂ (CochainExactSubmodule d i)
  rw [← orthogonal_cochainExactSubmodule]; exact (CochainExactSubmodule d i).isCompl_orthogonal
/-- Orthogonal complement identity $(\mathrm{im}(\delta^i))^\perp = \ker(d^i)$ in the
finite-dimensional Hilbert space $V_i$. -/
theorem orthogonal_cochainCoexactSubmodule (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    (CochainCoexactSubmodule d i)ᗮ = CochainClosedSubmodule d i := by
  rw [cochainCoexactSubmodule_def, LinearMap.orthogonal_range, adjoint_cochainCodiff,
    cochainClosedSubmodule_def]
/-- Direct-sum decomposition $V_i = \mathrm{im}(\delta^i) \oplus \ker(d^i)$ into co-exact and
closed $i$-cochains. -/
theorem isCompl_cochainCoexact_closed (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    IsCompl (CochainCoexactSubmodule d i) (CochainClosedSubmodule d i) := by
  let _ := FiniteDimensional.completeSpace ℂ (CochainCoexactSubmodule d i)
  rw [← orthogonal_cochainCoexactSubmodule]; exact (CochainCoexactSubmodule d i).isCompl_orthogonal
/-- Exact and co-closed $i$-cochains are mutually orthogonal. -/
theorem inner_eq_zero_of_mem_exact_of_mem_coclosed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ}
    {u η : V i} (hu : u ∈ CochainExactSubmodule d i) (hη : η ∈ CochainCoclosedSubmodule d i) :
    inner ℂ u η = 0 := by
  rw [← orthogonal_cochainExactSubmodule] at hη
  exact (Submodule.mem_orthogonal (CochainExactSubmodule d i) η).mp hη u hu
/-- Co-exact and closed $i$-cochains are mutually orthogonal. -/
theorem inner_eq_zero_of_mem_coexact_of_mem_closed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ}
    {v ω : V i} (hv : v ∈ CochainCoexactSubmodule d i) (hω : ω ∈ CochainClosedSubmodule d i) :
    inner ℂ v ω = 0 := by
  rw [← orthogonal_cochainCoexactSubmodule] at hω
  exact (Submodule.mem_orthogonal (CochainCoexactSubmodule d i) ω).mp hω v hv
/-- Exact and co-exact $i$-cochains are mutually orthogonal whenever $d \circ d = 0$. -/
theorem inner_eq_zero_of_mem_exact_of_mem_coexact {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) {i : ℤ} {u v : V i}
    (hu : u ∈ CochainExactSubmodule d i) (hv : v ∈ CochainCoexactSubmodule d i) :
    inner ℂ u v = 0 :=
  inner_eq_zero_of_mem_exact_of_mem_coclosed hu (cochainCoexact_le_coclosed hd i hv)

/-! ### 3. Harmonic Representatives and Norm Minimization -/
/-- Orthogonal inner-product expansion $\langle \eta + d^{i-1}\lambda, \eta + d^{i-1}\lambda
\rangle = \langle \eta, \eta \rangle + \langle d^{i-1}\lambda, d^{i-1}\lambda \rangle$ for any
co-closed $i$-cochain $\eta \in \ker(\delta^{i-1})$ and $\lambda \in V_{i-1}$. -/
theorem inner_add_dPrev_self_of_mem_coclosed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ} {η : V i}
    (hη : η ∈ CochainCoclosedSubmodule d i) (lam : V (i - 1)) :
    inner ℂ (η + dPrev d i lam) (η + dPrev d i lam) =
      inner ℂ η η + inner ℂ (dPrev d i lam) (dPrev d i lam) := by
  have horth1 : inner ℂ η (dPrev d i lam) = 0 := by
    rw [← inner_codiffPrev_left, mem_cochainCoclosedSubmodule_iff.mp hη, inner_zero_left]
  have horth2 : inner ℂ (dPrev d i lam) η = 0 := by
    rw [inner_dPrev_left, mem_cochainCoclosedSubmodule_iff.mp hη, inner_zero_right]
  rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, add_zero, zero_add]
/-- Pythagorean squared-norm identity $\|\eta + d^{i-1}\lambda\|^2 = \|\eta\|^2 +
\|d^{i-1}\lambda\|^2$ for any co-closed $i$-cochain $\eta \in \ker(\delta^{i-1})$ and
$\lambda \in V_{i-1}$. -/
theorem norm_sq_add_dPrev_of_mem_coclosed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ} {η : V i}
    (hη : η ∈ CochainCoclosedSubmodule d i) (lam : V (i - 1)) :
    ‖η + dPrev d i lam‖ ^ 2 = ‖η‖ ^ 2 + ‖dPrev d i lam‖ ^ 2 := by
  have horth : inner ℂ η (dPrev d i lam) = 0 := by
    rw [← inner_codiffPrev_left, mem_cochainCoclosedSubmodule_iff.mp hη, inner_zero_left]
  simp only [sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero η (dPrev d i lam) horth
/-- Every co-closed $i$-cochain $\eta$ satisfies $\|\eta\| \le \|\eta + d^{i-1}\lambda\|$ for all
$\lambda \in V_{i-1}$. -/
theorem norm_le_norm_add_dPrev_of_mem_coclosed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ}
    {η : V i} (hη : η ∈ CochainCoclosedSubmodule d i) (lam : V (i - 1)) :
    ‖η‖ ≤ ‖η + dPrev d i lam‖ := by
  have hsq : ‖η‖ ^ 2 ≤ ‖η + dPrev d i lam‖ ^ 2 := by
    rw [norm_sq_add_dPrev_of_mem_coclosed hη lam]; linarith [sq_nonneg ‖dPrev d i lam‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
/-- For $\eta \in \ker(\delta^{i-1})$, equality $\|\eta + d^{i-1}\lambda\| = \|\eta\|$ holds if
and only if $d^{i-1}\lambda = 0$. -/
theorem norm_add_dPrev_eq_norm_iff_of_mem_coclosed {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ}
    {η : V i} (hη : η ∈ CochainCoclosedSubmodule d i) (lam : V (i - 1)) :
    ‖η + dPrev d i lam‖ = ‖η‖ ↔ dPrev d i lam = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, add_zero]⟩
  have hsq := norm_sq_add_dPrev_of_mem_coclosed hη lam; rw [heq] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
/-- A co-closed closed representative $\eta$ of a cohomology class minimizes the Hilbert norm
among all closed representatives $\omega$ in the same class, with equality $\|\eta\| = \|\omega\|$
if and only if $\omega = \eta$. -/
theorem norm_le_of_cochainHarmonic_rep {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} {i : ℤ} {η : V i}
    {hη : η ∈ CochainClosedSubmodule d i} (hcocl : η ∈ CochainCoclosedSubmodule d i)
    {ω : CochainClosedSubmodule d i}
    (hclass : (Submodule.Quotient.mk ω : CochainCohomology d i) =
      Submodule.Quotient.mk ⟨η, hη⟩) :
    ‖η‖ ≤ ‖ω.1‖ ∧ (‖η‖ = ‖ω.1‖ ↔ ω.1 = η) := by
  obtain ⟨lam, hlam⟩ := cochainCohomology_mk_eq_mk_iff.mp hclass
  rw [eq_add_of_sub_eq' hlam]
  refine ⟨norm_le_norm_add_dPrev_of_mem_coclosed hcocl lam, ?_⟩
  rw [eq_comm, norm_add_dPrev_eq_norm_iff_of_mem_coclosed hcocl lam, add_eq_left]
/-- In a cochain complex of finite-dimensional complex Hilbert spaces, every cohomology class
$c \in H^i$ contains a unique co-closed (hence harmonic) representative $\eta \in V_i$. -/
theorem existsUnique_cochainHarmonic_rep {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (c : CochainCohomology d i) :
    ∃! η : V i,
      (∃ hη : η ∈ CochainClosedSubmodule d i,
        (Submodule.Quotient.mk ⟨η, hη⟩ : CochainCohomology d i) = c) ∧
      η ∈ CochainCoclosedSubmodule d i := by
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective
    ((CochainExactSubmodule d i).comap (CochainClosedSubmodule d i).subtype) c
  let _ := FiniteDimensional.completeSpace ℂ (CochainExactSubmodule d i)
  obtain ⟨u, hu, hη_orth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := CochainExactSubmodule d i) ω.1
  obtain ⟨lam, rfl⟩ := mem_cochainExactSubmodule_iff.mp hu
  let η : V i := ω.1 - dPrev d i lam
  have hη_cocl : η ∈ CochainCoclosedSubmodule d i := by
    rwa [orthogonal_cochainExactSubmodule] at hη_orth
  have hη_cl : η ∈ CochainClosedSubmodule d i := by
    rw [mem_cochainClosedSubmodule_iff]; dsimp only [η]
    rw [map_sub, mem_cochainClosedSubmodule_iff.mp ω.2, d_dPrev hd i lam, sub_zero]
  have hmk : (Submodule.Quotient.mk ⟨η, hη_cl⟩ : CochainCohomology d i) =
      Submodule.Quotient.mk ω := by
    rw [cochainCohomology_mk_eq_mk_iff]; refine ⟨-lam, ?_⟩; dsimp only [η]; rw [map_neg]; abel
  refine ⟨η, ⟨⟨hη_cl, hmk⟩, hη_cocl⟩, ?_⟩
  rintro η' ⟨⟨_, hmk'⟩, hη'_cocl⟩
  obtain ⟨μ, hμ⟩ := cochainCohomology_mk_eq_mk_iff.mp (hmk'.trans hmk.symm)
  have hdiff_ex : η' - η ∈ CochainExactSubmodule d i :=
    hμ.symm ▸ dPrev_mem_cochainExactSubmodule d i μ
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (isCompl_cochainExact_coclosed d i).disjoint
    (η' - η) hdiff_ex (Submodule.sub_mem _ hη'_cocl hη_cocl))
/-- Complete harmonic-representative theorem for a finite-dimensional Hilbert cochain complex:
every cohomology class $c \in H^i$ admits a closed, co-closed representative $\eta \in V_i$ that
is both the unique co-closed representative of $c$ and the unique minimum-norm representative in
$c$. -/
theorem exists_cochainHarmonic_rep_norm_min {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (c : CochainCohomology d i) :
    ∃ η : V i, (∃ hη : η ∈ CochainClosedSubmodule d i,
        (Submodule.Quotient.mk ⟨η, hη⟩ : CochainCohomology d i) = c) ∧
      η ∈ CochainCoclosedSubmodule d i ∧
      (∀ η' : V i, (∃ hη' : η' ∈ CochainClosedSubmodule d i,
          (Submodule.Quotient.mk ⟨η', hη'⟩ : CochainCohomology d i) = c) →
        η' ∈ CochainCoclosedSubmodule d i → η' = η) ∧
      (∀ ω : CochainClosedSubmodule d i,
        (Submodule.Quotient.mk ω : CochainCohomology d i) = c →
          ‖η‖ ≤ ‖ω.1‖ ∧ (‖η‖ = ‖ω.1‖ ↔ ω.1 = η)) := by
  obtain ⟨η, ⟨⟨hη_cl, hmk⟩, hη_cocl⟩, huniq⟩ := existsUnique_cochainHarmonic_rep hd i c
  exact ⟨η, ⟨hη_cl, hmk⟩, hη_cocl, fun η' hcl' hcocl' ↦ huniq η' ⟨hcl', hcocl'⟩,
    fun _ hω ↦ norm_le_of_cochainHarmonic_rep hη_cocl (hω.trans hmk.symm)⟩

/-! ### 4. Hodge Isomorphism $\mathrm{Harm}^i \simeq_{\mathbb{C}} H^i$ -/
/-- Canonical linear map $\mathrm{Harm}^i \to H^i$ sending each harmonic $i$-cochain $\omega$ to
its cohomology class $[\omega]$. -/
def cochainHarmonicToCohomology (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    CochainHarmonicSubmodule d i →ₗ[ℂ] CochainCohomology d i :=
  ((CochainExactSubmodule d i).comap (CochainClosedSubmodule d i).subtype).mkQ.comp
    (Submodule.inclusion (cochainHarmonic_le_closed d i))
theorem cochainHarmonicToCohomology_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    cochainHarmonicToCohomology d i = ((CochainExactSubmodule d i).comap
      (CochainClosedSubmodule d i).subtype).mkQ.comp
        (Submodule.inclusion (cochainHarmonic_le_closed d i)) := by rfl
@[simp, grind =] theorem cochainHarmonicToCohomology_apply (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1))
    (i : ℤ) (ω : CochainHarmonicSubmodule d i) : cochainHarmonicToCohomology d i ω =
      Submodule.Quotient.mk ⟨ω.1, cochainHarmonic_le_closed d i ω.2⟩ := by rfl
/-- Injectivity of $\mathrm{Harm}^i \to H^i$: if two harmonic $i$-cochains $\omega, \eta$ differ
by $d^{i-1}\lambda$, then $\langle \omega - \eta, \omega - \eta \rangle =
\langle \lambda, \delta^{i-1}(\omega - \eta) \rangle = 0$, so $\omega = \eta$. -/
theorem cochainHarmonicToCohomology_injective (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    Function.Injective (cochainHarmonicToCohomology d i) := by
  intro ω η hfeq; rw [cochainHarmonicToCohomology_apply, cochainHarmonicToCohomology_apply] at hfeq
  obtain ⟨lam, hlam⟩ := cochainCohomology_mk_eq_mk_iff.mp hfeq
  change ω.1 - η.1 = dPrev d i lam at hlam
  have hinner : inner ℂ (ω.1 - η.1) (ω.1 - η.1) = 0 := by
    calc inner ℂ (ω.1 - η.1) (ω.1 - η.1)
        = inner ℂ lam (codiffPrev d i (ω.1 - η.1)) := by rw [hlam, inner_dPrev_left]
      _ = 0 := by
          rw [map_sub, (mem_cochainHarmonicSubmodule_iff.mp ω.2).2,
            (mem_cochainHarmonicSubmodule_iff.mp η.2).2, sub_zero, inner_zero_right]
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hinner))
/-- Surjectivity of $\mathrm{Harm}^i \to H^i$ for any finite-dimensional Hilbert cochain complex
satisfying $d \circ d = 0$. -/
theorem cochainHarmonicToCohomology_surjective {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    Function.Surjective (cochainHarmonicToCohomology d i) := by
  intro c; obtain ⟨η, ⟨⟨hη_cl, hmk⟩, hη_cocl⟩, _⟩ := existsUnique_cochainHarmonic_rep hd i c
  refine ⟨⟨η, by rw [cochainHarmonicSubmodule_def]; exact ⟨hη_cl, hη_cocl⟩⟩, ?_⟩
  rwa [cochainHarmonicToCohomology_apply]
/-- The Hodge isomorphism $\mathrm{Harm}^i \simeq_{\mathbb{C}} H^i$ between the space of harmonic
$i$-cochains and the $i$-th cohomology space of a finite-dimensional Hilbert cochain complex. -/
def cochainHarmonicEquivCohomology {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    CochainHarmonicSubmodule d i ≃ₗ[ℂ] CochainCohomology d i :=
  LinearEquiv.ofBijective (cochainHarmonicToCohomology d i)
    ⟨cochainHarmonicToCohomology_injective d i, cochainHarmonicToCohomology_surjective hd i⟩
@[simp, grind =] theorem cochainHarmonicEquivCohomology_apply {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : CochainHarmonicSubmodule d i) :
    cochainHarmonicEquivCohomology hd i ω =
      Submodule.Quotient.mk ⟨ω.1, cochainHarmonic_le_closed d i ω.2⟩ := by rfl
@[simp] theorem toLinearMap_cochainHarmonicEquivCohomology {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    (cochainHarmonicEquivCohomology hd i).toLinearMap = cochainHarmonicToCohomology d i := by rfl
@[simp] theorem mk_cochainHarmonicEquivCohomology_symm {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (c : CochainCohomology d i) :
    (Submodule.Quotient.mk ⟨((cochainHarmonicEquivCohomology hd i).symm c).1,
      cochainHarmonic_le_closed d i ((cochainHarmonicEquivCohomology hd i).symm c).2⟩ :
        CochainCohomology d i) = c := by
  exact (cochainHarmonicEquivCohomology hd i).apply_symm_apply c
/-- The harmonic representative `(cochainHarmonicEquivCohomology hd i).symm c` minimizes the
Hilbert norm over all closed representatives of $c$. -/
theorem norm_cochainHarmonicEquivCohomology_symm_le {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) {ω : CochainClosedSubmodule d i}
    {c : CochainCohomology d i} (hω : (Submodule.Quotient.mk ω : CochainCohomology d i) = c) :
    ‖((cochainHarmonicEquivCohomology hd i).symm c).1‖ ≤ ‖ω.1‖ := by
  let ξ := (cochainHarmonicEquivCohomology hd i).symm c
  refine (norm_le_of_cochainHarmonic_rep (hη := cochainHarmonic_le_closed d i ξ.2)
    (cochainHarmonic_le_coclosed d i ξ.2) ?_).1
  rw [hω]; exact (mk_cochainHarmonicEquivCohomology_symm hd i c).symm
/-- Equality of dimensions $\dim_{\mathbb{C}} \mathrm{Harm}^i = \dim_{\mathbb{C}} H^i$ for any
finite-dimensional Hilbert cochain complex. -/
theorem finrank_cochainHarmonicSubmodule_eq {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    Module.finrank ℂ (CochainHarmonicSubmodule d i) = Module.finrank ℂ (CochainCohomology d i) :=
  (cochainHarmonicEquivCohomology hd i).finrank_eq

/-! ### 5. Hodge Decomposition $V_i = \mathrm{im}(d^{i-1}) \oplus \mathrm{im}(\delta^i) \oplus
\mathrm{Harm}^i$ -/
/-- Existence of the Hodge decomposition: every $i$-cochain $\omega \in V_i$ decomposes as
$\omega = d^{i-1}\lambda + \delta^i\eta + \xi$ with $\lambda \in V_{i-1}$, $\eta \in V_{i+1}$,
and $\xi \in \mathrm{Harm}^i$. -/
theorem exists_cochainHodgeDecomposition {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V i) :
    ∃ (lam : V (i - 1)) (η : V (i + 1)) (ξ : CochainHarmonicSubmodule d i),
      ω = dPrev d i lam + cochainCodiff d i η + ξ.1 := by
  let _ := FiniteDimensional.completeSpace ℂ (CochainExactSubmodule d i)
  let _ := FiniteDimensional.completeSpace ℂ (CochainCoexactSubmodule d i)
  obtain ⟨u, hu, hη_tilde_orth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := CochainExactSubmodule d i) ω
  obtain ⟨lam, rfl⟩ := mem_cochainExactSubmodule_iff.mp hu
  let η_tilde : V i := ω - dPrev d i lam
  have hη_tilde : η_tilde ∈ CochainCoclosedSubmodule d i := by
    rwa [orthogonal_cochainExactSubmodule] at hη_tilde_orth
  obtain ⟨v, hv, hξ_orth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := CochainCoexactSubmodule d i) η_tilde
  obtain ⟨η, rfl⟩ := mem_cochainCoexactSubmodule_iff.mp hv
  let ξ₀ : V i := η_tilde - cochainCodiff d i η
  have hξ_cl : ξ₀ ∈ CochainClosedSubmodule d i := by
    rwa [orthogonal_cochainCoexactSubmodule] at hξ_orth
  have hξ_cocl : ξ₀ ∈ CochainCoclosedSubmodule d i := by
    rw [mem_cochainCoclosedSubmodule_iff]; dsimp only [ξ₀]
    rw [map_sub, mem_cochainCoclosedSubmodule_iff.mp hη_tilde,
      codiffPrev_cochainCodiff hd i η, sub_zero]
  refine ⟨lam, η, ⟨ξ₀, by rw [cochainHarmonicSubmodule_def]; exact ⟨hξ_cl, hξ_cocl⟩⟩, ?_⟩
  dsimp only [ξ₀, η_tilde]; abel
/-- Uniqueness of the exact, co-exact, and harmonic summands in the Hodge decomposition
$\omega = u + v + \xi$ with $u \in \mathrm{im}(d^{i-1})$, $v \in \mathrm{im}(\delta^i)$, and
$\xi \in \mathrm{Harm}^i$. -/
theorem cochainHodgeDecomposition_summands_unique {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ)
    {u₁ u₂ v₁ v₂ : V i} {ξ₁ ξ₂ : CochainHarmonicSubmodule d i}
    (hu₁ : u₁ ∈ CochainExactSubmodule d i) (hu₂ : u₂ ∈ CochainExactSubmodule d i)
    (hv₁ : v₁ ∈ CochainCoexactSubmodule d i) (hv₂ : v₂ ∈ CochainCoexactSubmodule d i)
    (heq : u₁ + v₁ + ξ₁.1 = u₂ + v₂ + ξ₂.1) : u₁ = u₂ ∧ v₁ = v₂ ∧ ξ₁ = ξ₂ := by
  have hsum : (u₁ - u₂) + ((v₁ - v₂) + (ξ₁.1 - ξ₂.1)) = 0 := by
    calc (u₁ - u₂) + ((v₁ - v₂) + (ξ₁.1 - ξ₂.1))
        = (u₁ + v₁ + ξ₁.1) - (u₂ + v₂ + ξ₂.1) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hu_diff : u₁ - u₂ ∈ CochainExactSubmodule d i := Submodule.sub_mem _ hu₁ hu₂
  have hv_diff : v₁ - v₂ ∈ CochainCoexactSubmodule d i := Submodule.sub_mem _ hv₁ hv₂
  have hξ_diff : ξ₁.1 - ξ₂.1 ∈ CochainHarmonicSubmodule d i := Submodule.sub_mem _ ξ₁.2 ξ₂.2
  have hvξ_cocl : (v₁ - v₂) + (ξ₁.1 - ξ₂.1) ∈ CochainCoclosedSubmodule d i := Submodule.add_mem _
    (cochainCoexact_le_coclosed hd i hv_diff) (cochainHarmonic_le_coclosed d i hξ_diff)
  have hu0 : u₁ - u₂ = 0 := Submodule.disjoint_def.mp
    (isCompl_cochainExact_coclosed d i).disjoint (u₁ - u₂) hu_diff
    (by rw [eq_neg_of_add_eq_zero_left hsum]; exact Submodule.neg_mem _ hvξ_cocl)
  have hvξ0 : (v₁ - v₂) + (ξ₁.1 - ξ₂.1) = 0 := by rwa [hu0, zero_add] at hsum
  have hv0 : v₁ - v₂ = 0 := Submodule.disjoint_def.mp
    (isCompl_cochainCoexact_closed d i).disjoint (v₁ - v₂) hv_diff (by
      rw [eq_neg_of_add_eq_zero_left hvξ0]
      exact Submodule.neg_mem _ (cochainHarmonic_le_closed d i hξ_diff))
  have hξ0 : ξ₁.1 - ξ₂.1 = 0 := by rwa [hv0, zero_add] at hvξ0
  exact ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hv0, Subtype.ext (sub_eq_zero.mp hξ0)⟩
/-- Every $i$-cochain $\omega \in V_i$ admits a unique triple $(u, v, \xi) \in
\mathrm{im}(d^{i-1}) \times \mathrm{im}(\delta^i) \times \mathrm{Harm}^i$ such that
$\omega = u + v + \xi$. -/
theorem existsUnique_cochainHodgeDecomposition_summands {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V i) :
    ∃! t : CochainExactSubmodule d i × CochainCoexactSubmodule d i × CochainHarmonicSubmodule d i,
      ω = t.1.1 + t.2.1.1 + t.2.2.1 := by
  obtain ⟨lam, η, ξ, hω⟩ := exists_cochainHodgeDecomposition hd i ω
  refine ⟨(⟨dPrev d i lam, dPrev_mem_cochainExactSubmodule d i lam⟩,
      ⟨cochainCodiff d i η, cochainCodiff_mem_cochainCoexactSubmodule d i η⟩, ξ), hω, ?_⟩
  rintro ⟨u, v, ξ'⟩ hω'
  obtain ⟨hu, hv, hξ⟩ := cochainHodgeDecomposition_summands_unique hd i u.2
    (dPrev_mem_cochainExactSubmodule d i lam) v.2
    (cochainCodiff_mem_cochainCoexactSubmodule d i η) (hω'.symm.trans hω)
  exact Prod.ext (Subtype.ext hu) (Prod.ext (Subtype.ext hv) hξ)
private def cochainHodgeSumLinearMap (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    (CochainExactSubmodule d i × CochainCoexactSubmodule d i ×
      CochainHarmonicSubmodule d i) →ₗ[ℂ] V i where
  toFun t := t.1.1 + t.2.1.1 + t.2.2.1
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
/-- Bundled complex linear Hodge decomposition isomorphism
$V_i \simeq_{\mathbb{C}} \mathrm{im}(d^{i-1}) \times \mathrm{im}(\delta^i) \times
\mathrm{Harm}^i$. -/
def cochainHodgeDecompositionEquiv {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    V i ≃ₗ[ℂ] CochainExactSubmodule d i × CochainCoexactSubmodule d i ×
      CochainHarmonicSubmodule d i :=
  (LinearEquiv.ofBijective (cochainHodgeSumLinearMap d i)
    ⟨fun ⟨u₁, v₁, ξ₁⟩ ⟨u₂, v₂, ξ₂⟩ heq ↦ by
      obtain ⟨hu, hv, hξ⟩ := cochainHodgeDecomposition_summands_unique hd i u₁.2 u₂.2 v₁.2 v₂.2 heq
      exact Prod.ext (Subtype.ext hu) (Prod.ext (Subtype.ext hv) hξ),
     fun ω ↦ by
      obtain ⟨lam, η, ξ, hω⟩ := exists_cochainHodgeDecomposition hd i ω
      exact ⟨(⟨dPrev d i lam, dPrev_mem_cochainExactSubmodule d i lam⟩,
        ⟨cochainCodiff d i η, cochainCodiff_mem_cochainCoexactSubmodule d i η⟩, ξ), hω.symm⟩⟩).symm
@[simp, grind =] theorem cochainHodgeDecompositionEquiv_symm_apply
    {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)} (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ)
    (t : CochainExactSubmodule d i × CochainCoexactSubmodule d i × CochainHarmonicSubmodule d i) :
    (cochainHodgeDecompositionEquiv hd i).symm t = t.1.1 + t.2.1.1 + t.2.2.1 := by rfl
@[simp] theorem add_cochainHodgeDecompositionEquiv_eq {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V i) :
    (cochainHodgeDecompositionEquiv hd i ω).1.1 + (cochainHodgeDecompositionEquiv hd i ω).2.1.1 +
      (cochainHodgeDecompositionEquiv hd i ω).2.2.1 = ω := by
  exact (cochainHodgeDecompositionEquiv hd i).symm_apply_apply ω
/-- Pythagorean squared-norm identity $\|d^{i-1}\lambda + \delta^i\eta + \xi\|^2 =
\|d^{i-1}\lambda\|^2 + \|\delta^i\eta\|^2 + \|\xi\|^2$ for the three mutually orthogonal Hodge
summands. -/
theorem norm_sq_cochainHodgeDecomposition {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ)
    (lam : V (i - 1)) (η : V (i + 1)) (ξ : CochainHarmonicSubmodule d i) :
    ‖dPrev d i lam + cochainCodiff d i η + ξ.1‖ ^ 2 =
      ‖dPrev d i lam‖ ^ 2 + ‖cochainCodiff d i η‖ ^ 2 + ‖ξ.1‖ ^ 2 := by
  have hcocl : cochainCodiff d i η + ξ.1 ∈ CochainCoclosedSubmodule d i := Submodule.add_mem _
    (cochainCoexact_le_coclosed hd i (cochainCodiff_mem_cochainCoexactSubmodule d i η))
    (cochainHarmonic_le_coclosed d i ξ.2)
  have horth : inner ℂ (cochainCodiff d i η) ξ.1 = 0 := inner_eq_zero_of_mem_coexact_of_mem_closed
    (cochainCodiff_mem_cochainCoexactSubmodule d i η) (cochainHarmonic_le_closed d i ξ.2)
  rw [add_assoc, add_comm (dPrev d i lam), norm_sq_add_dPrev_of_mem_coclosed hcocl lam]
  have h2 : ‖cochainCodiff d i η + ξ.1‖ ^ 2 = ‖cochainCodiff d i η‖ ^ 2 + ‖ξ.1‖ ^ 2 := by
    simp only [sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [h2]; ring

/-! ### 6. Hodge Laplacian $\Delta^i = d^{i-1}\delta^{i-1} + \delta^i d^i$ and Harmonicity -/
/-- The degree-$i$ Hodge Laplacian $\Delta^i = d^{i-1} \circ \delta^{i-1} + \delta^i \circ d^i :
V_i \to V_i$ of a Hilbert cochain family. -/
def cochainLaplacian (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : V i →ₗ[ℂ] V i :=
  (dPrev d i).comp (codiffPrev d i) + (cochainCodiff d i).comp (d i)
theorem cochainLaplacian_def (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) : cochainLaplacian d i =
    (dPrev d i).comp (codiffPrev d i) + (cochainCodiff d i).comp (d i) := by rfl
@[simp, grind =] theorem cochainLaplacian_apply (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ)
    (ω : V i) :
    cochainLaplacian d i ω = dPrev d i (codiffPrev d i ω) + cochainCodiff d i (d i ω) := by rfl
/-- The Hodge Laplacian $\Delta^i : V_i \to V_i$ is self-adjoint. -/
@[simp] theorem adjoint_cochainLaplacian (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) :
    LinearMap.adjoint (cochainLaplacian d i) = cochainLaplacian d i := by
  rw [cochainLaplacian_def, map_add, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    adjoint_codiffPrev, adjoint_cochainCodiff, codiffPrev_def, cochainCodiff_def]
/-- Positive-semidefinite quadratic-form identity $\langle \omega, \Delta^i \omega \rangle =
\langle \delta^{i-1}\omega, \delta^{i-1}\omega \rangle + \langle d^i\omega, d^i\omega \rangle$. -/
theorem inner_cochainLaplacian_self (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) (i : ℤ) (ω : V i) :
    inner ℂ ω (cochainLaplacian d i ω) =
      inner ℂ (codiffPrev d i ω) (codiffPrev d i ω) + inner ℂ (d i ω) (d i ω) := by
  rw [cochainLaplacian_apply, inner_add_right, ← inner_codiffPrev_left, ← inner_d_left]
/-- Action of the Hodge Laplacian on a Hodge-decomposed cochain:
$\Delta^i(d^{i-1}\lambda + \delta^i\eta + \xi) = d^{i-1}\delta^{i-1}d^{i-1}\lambda +
\delta^i d^i \delta^i \eta$ when $d \circ d = 0$. -/
theorem cochainLaplacian_hodgeDecomposition {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ)
    (lam : V (i - 1)) (η : V (i + 1)) (ξ : CochainHarmonicSubmodule d i) :
    cochainLaplacian d i (dPrev d i lam + cochainCodiff d i η + ξ.1) =
      dPrev d i (codiffPrev d i (dPrev d i lam)) +
        cochainCodiff d i (d i (cochainCodiff d i η)) := by
  rw [map_add, map_add, cochainLaplacian_apply, cochainLaplacian_apply, cochainLaplacian_apply,
    d_dPrev hd i lam, codiffPrev_cochainCodiff hd i η,
    (mem_cochainHarmonicSubmodule_iff.mp ξ.2).1, (mem_cochainHarmonicSubmodule_iff.mp ξ.2).2,
    map_zero, map_zero]; abel
/-- Kernel equivalence for the Hodge Laplacian on a finite-dimensional Hilbert cochain complex:
$\Delta^i \omega = 0$ if and only if $d^i \omega = 0$ and $\delta^{i-1} \omega = 0$, proved via
the Hodge decomposition $\omega = d^{i-1}\lambda + \delta^i\eta + \xi$. -/
theorem cochainLaplacian_eq_zero_iff {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V i) :
    cochainLaplacian d i ω = 0 ↔ d i ω = 0 ∧ codiffPrev d i ω = 0 := by
  refine ⟨fun hΔ ↦ ?_, fun ⟨hd0, hδ0⟩ ↦ by
    rw [cochainLaplacian_apply, hd0, hδ0, map_zero, map_zero, add_zero]⟩
  obtain ⟨lam, η, ξ, hω⟩ := exists_cochainHodgeDecomposition hd i ω
  have hcond : dPrev d i (codiffPrev d i (dPrev d i lam)) +
      cochainCodiff d i (d i (cochainCodiff d i η)) = 0 := by
    rwa [hω, cochainLaplacian_hodgeDecomposition hd i lam η ξ] at hΔ
  have hdω : d i ω = d i (cochainCodiff d i η) := by
    rw [hω, map_add, map_add, d_dPrev hd i lam, (mem_cochainHarmonicSubmodule_iff.mp ξ.2).1,
      zero_add, add_zero]
  have hδω : codiffPrev d i ω = codiffPrev d i (dPrev d i lam) := by
    rw [hω, map_add, map_add, codiffPrev_cochainCodiff hd i η,
      (mem_cochainHarmonicSubmodule_iff.mp ξ.2).2, add_zero, add_zero]
  have hd0 : inner ℂ (d i ω) (d i ω) = 0 := by
    calc inner ℂ (d i ω) (d i ω)
        = inner ℂ (cochainCodiff d i η) (cochainCodiff d i (d i (cochainCodiff d i η))) := by
          rw [hdω, inner_d_left]
      _ = -inner ℂ (codiffPrev d i (cochainCodiff d i η)) (codiffPrev d i (dPrev d i lam)) := by
          rw [eq_neg_of_add_eq_zero_right hcond, inner_neg_right, ← inner_codiffPrev_left]
      _ = 0 := by rw [codiffPrev_cochainCodiff hd i η, inner_zero_left, neg_zero]
  have hδ0 : inner ℂ (codiffPrev d i ω) (codiffPrev d i ω) = 0 := by
    calc inner ℂ (codiffPrev d i ω) (codiffPrev d i ω)
        = inner ℂ (dPrev d i lam) (dPrev d i (codiffPrev d i (dPrev d i lam))) := by
          rw [hδω, inner_codiffPrev_left]
      _ = -inner ℂ (d i (dPrev d i lam)) (d i (cochainCodiff d i η)) := by
          rw [eq_neg_of_add_eq_zero_left hcond, inner_neg_right, ← inner_d_left]
      _ = 0 := by rw [d_dPrev hd i lam, inner_zero_left, neg_zero]
  exact ⟨inner_self_eq_zero.mp hd0, inner_self_eq_zero.mp hδ0⟩
/-- An $i$-cochain is annihilated by the Hodge Laplacian $\Delta^i$ if and only if it belongs to
the harmonic submodule $\mathrm{Harm}^i$. -/
theorem cochainLaplacian_eq_zero_iff_mem_harmonic {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) (ω : V i) :
    cochainLaplacian d i ω = 0 ↔ ω ∈ CochainHarmonicSubmodule d i := by
  rw [cochainLaplacian_eq_zero_iff hd i ω, mem_cochainHarmonicSubmodule_iff]
/-- Equality of submodules $\ker(\Delta^i) = \mathrm{Harm}^i$ for a finite-dimensional Hilbert
cochain complex. -/
theorem ker_cochainLaplacian {d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)}
    (hd : ∀ i : ℤ, (d (i + 1)).comp (d i) = 0) (i : ℤ) :
    LinearMap.ker (cochainLaplacian d i) = CochainHarmonicSubmodule d i := by
  ext ω; exact cochainLaplacian_eq_zero_iff_mem_harmonic hd i ω
end CodifferentialAndHodge

end Papers.arxiv_2410_12529
