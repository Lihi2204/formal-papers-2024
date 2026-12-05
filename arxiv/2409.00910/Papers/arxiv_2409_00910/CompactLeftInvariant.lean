module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v1), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import Papers.arxiv_2409_00910.QuasiEinsteinLie

/-!
# Milnor-Frame Divergence and Left-Invariance on Compact 3D Lie Groups

This module formalizes:
1. **Lemma 3.1 (`\label{lemma3.1}`, `\label{eq3.1}`–`\label{eq3.10}`)**: the explicit Milnor-frame
   divergence formula $\langle X, \mathrm{div}_\gamma B \rangle = (c_3 - c_2) B^{23} X_1 +
   (c_1 - c_3) B^{31} X_2 + (c_2 - c_1) B^{12} X_3$ for a left-invariant symmetric $(0,2)$-tensor
   $B$ on a 3-dimensional unimodular Lie algebra, and vanishing of $\mathrm{div}_\gamma B$ when $B$
   is diagonal in the Milnor frame.
2. **Lemma 3.2**: the partial converse $\kappa \langle X, \mathrm{div}_\gamma B
   \rangle = 0$ when $(G, \gamma, X)$ solves `\label{eq1.1}` with left-invariant $(\gamma, X, B)$
   and Killing $X$ on a 3-dimensional unimodular Lie group.
3. **Lemma 2.8 (`\label{lemma2.8}`, `\label{eq2.20}`–`\label{eq2.23}`)**: on a compact connected
   3-dimensional Lie group $G$ with left-invariant metric $\gamma$ and $m \ne 0$, if
   $q = \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m} X^\flat \otimes X^\flat$ is left-invariant,
   then the smooth vector field $X$ is itself left-invariant.

## Main declarations

* `Papers.arxiv_2409_00910.algDivergence`: algebraic divergence $\mathrm{div}_\gamma T \in L$
  satisfying $\langle x, \mathrm{div}_\gamma T \rangle = \mathrm{innerAlgDivergence}\;T\;x$.
* `Papers.arxiv_2409_00910.lemma3_1_sum_eq`: `\label{eq3.2}`, contraction of $B$ with
  $\nabla_{e_j} e_k$ in a Milnor basis.
* `Papers.arxiv_2409_00910.lemma3_1_div_eq`,
  `Papers.arxiv_2409_00910.lemma3_1_explicit`: `\label{eq3.3}`, explicit structure-constant
  vector and pairing formulas for $\mathrm{div}_\gamma B$ and $\langle X, \mathrm{div}_\gamma B
  \rangle$.
* `Papers.arxiv_2409_00910.lemma3_1_diag_eq_zero`: vanishing of $\langle X, \mathrm{div}_\gamma B
  \rangle$ when $B$ is diagonal in a Milnor basis.
* `Papers.arxiv_2409_00910.lemma3_2`, `Papers.arxiv_2409_00910.lemma3_2_manifold`:
  `\label{lemma3.2}`, $\kappa \langle X, \mathrm{div}_\gamma B \rangle = 0$ for Killing $X$ in a
  3D unimodular Lie group.
* `Papers.arxiv_2409_00910.lemma2_8`: `\label{lemma2.8}`, left-invariance of $X$ from
  left-invariance of $q$ on a compact connected 3D Lie group with $m \ne 0$.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* `\label{lemma3.1}` (`\label{eq3.1}`–`\label{eq3.10}`): `lemma3_1_sum_eq`, `algDivergence`,
  `lemma3_1_div_eq`, `lemma3_1_explicit`, `lemma3_1_diag_eq_zero`.
* `\label{lemma3.2}`: `lemma3_2`, `lemma3_2_manifold`.
* `\label{lemma2.8}` (`\label{eq2.20}`–`\label{eq2.23}`): `riccati_mul_deriv_sign_invariant`,
  `lemma2_8`.

## Formalization Notes

* In `\label{lemma2.8}` (line 338), the paper omits the hypothesis that $G$ is connected;
  disconnected compact 3-dimensional Lie groups such as
  `TauCeti.SU2 × TopologicalGroup.circleOrderTwoSubgroup` ($\mathrm{SU}(2) \times \{\pm 1\}$)
  admit non-left-invariant Killing fields $X$ with left-invariant $q$.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_00910

section Section3MilnorDivergence

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Lemma 3.1, geodesic-basis contraction (`\label{eq3.2}`, `\label{eq3.4}`–`\label{eq3.6}`)**:
in an orthonormal Milnor basis $\{e_i\}$ of a 3-dimensional metric Lie algebra,
$\langle x, \mathrm{div}_\gamma B_0 \rangle = \sum_{j, k} B_0(e_j, e_k)
\langle x, \nabla_{e_j} e_k \rangle$. -/
theorem lemma3_1_sum_eq {e : OrthonormalBasis (Fin 3) ℝ L} {c₁ c₂ c₃ : ℝ}
    (hm : LieAlgebra.IsMilnorBasis e c₁ c₂ c₃) {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u) (x : L) :
    innerAlgDivergence B₀ x =
      ∑ j : Fin 3, ∑ k : Fin 3, B₀ (e j) (e k) * ⟪x, LieAlgebra.metricLeviCivita (e j) (e k)⟫ := by
  rw [innerAlgDivergence_eq_sum e]
  have hterm (j : Fin 3) :
      algCovDerivBilin B₀ (e j) x (e j) =
        ∑ k : Fin 3, B₀ (e j) (e k) * ⟪x, LieAlgebra.metricLeviCivita (e j) (e k)⟫ := by
    rw [algCovDerivBilin_def]
    have hx : x = ∑ k : Fin 3, ⟪e k, x⟫ • e k := (e.sum_repr' x).symm
    have hmc : LieAlgebra.metricLeviCivita (e j) x =
        ∑ k : Fin 3, ⟪e k, x⟫ • LieAlgebra.metricLeviCivita (e j) (e k) := by
      conv_lhs => rw [hx]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [LieAlgebra.metricLeviCivita_add_right, LieAlgebra.metricLeviCivita_smul_right]
    have h1 : B₀ (LieAlgebra.metricLeviCivita (e j) x) (e j) =
        ∑ k : Fin 3, ⟪e k, x⟫ * B₀ (e j) (LieAlgebra.metricLeviCivita (e j) (e k)) := by
      rw [hmc]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hB _ (e j)]
    have h2 : B₀ x (LieAlgebra.metricLeviCivita (e j) (e j)) = 0 := by
      rw [hm.metricLeviCivita_self j, map_zero]
    rw [h1, h2, sub_zero, ← Finset.sum_neg_distrib]
    have hsum1 :
        ∑ k : Fin 3, -(⟪e k, x⟫ * B₀ (e j) (LieAlgebra.metricLeviCivita (e j) (e k))) =
          ∑ q : Fin 3, ∑ k : Fin 3,
            ⟪e k, x⟫ * ⟪e k, LieAlgebra.metricLeviCivita (e j) (e q)⟫ * B₀ (e j) (e q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : LieAlgebra.metricLeviCivita (e j) (e k) =
          ∑ q : Fin 3, ⟪e q, LieAlgebra.metricLeviCivita (e j) (e k)⟫ • e q :=
        (e.sum_repr' _).symm
      have hBexp : B₀ (e j) (LieAlgebra.metricLeviCivita (e j) (e k)) =
          ∑ q : Fin 3, ⟪e q, LieAlgebra.metricLeviCivita (e j) (e k)⟫ * B₀ (e j) (e q) := by
        conv_lhs => rw [hexp]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [hBexp, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have had := LieAlgebra.inner_metricLeviCivita_add (e j) (e k) (e q)
      have hskew : ⟪e q, LieAlgebra.metricLeviCivita (e j) (e k)⟫ =
          -⟪e k, LieAlgebra.metricLeviCivita (e j) (e q)⟫ := by
        rw [real_inner_comm (y := e q)]
        linarith
      rw [hskew]
      ring
    have hsum2 :
        ∑ k : Fin 3, B₀ (e j) (e k) * ⟪x, LieAlgebra.metricLeviCivita (e j) (e k)⟫ =
          ∑ q : Fin 3, ∑ k : Fin 3,
            B₀ (e j) (e q) * ⟪e k, x⟫ * ⟪e k, LieAlgebra.metricLeviCivita (e j) (e q)⟫ := by
      have hexp2 :
          ∑ k : Fin 3, B₀ (e j) (e k) * ⟪x, LieAlgebra.metricLeviCivita (e j) (e k)⟫ =
            ∑ k : Fin 3, ∑ q : Fin 3,
              B₀ (e j) (e k) * ⟪e q, x⟫ * ⟪e q, LieAlgebra.metricLeviCivita (e j) (e k)⟫ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hx_inner : ⟪x, LieAlgebra.metricLeviCivita (e j) (e k)⟫ =
            ∑ q : Fin 3, ⟪e q, x⟫ * ⟪e q, LieAlgebra.metricLeviCivita (e j) (e k)⟫ := by
          conv_lhs => rw [hx]
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [inner_add_left, real_inner_smul_left]
        rw [hx_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hexp2, Finset.sum_comm]
    rw [hsum1, hsum2]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

/-- **Lemma 3.1, explicit structure-constant divergence (`\label{lemma3.1}`,
`\label{eq3.7}`–`\label{eq3.10}`)**: in an orthonormal Milnor basis $\{e_0, e_1, e_2\}$ with
$[e_1, e_2] = c_1 e_0$, $[e_2, e_0] = c_2 e_1$, $[e_0, e_1] = c_3 e_2$, for any symmetric
bilinear form $B_0$ and any $x \in L$,
$\langle x, \mathrm{div}_\gamma B_0 \rangle = (c_3 - c_2) B_0(e_1, e_2) \langle x, e_0 \rangle +
(c_1 - c_3) B_0(e_2, e_0) \langle x, e_1 \rangle +
(c_2 - c_1) B_0(e_0, e_1) \langle x, e_2 \rangle$. -/
theorem lemma3_1_explicit {e : OrthonormalBasis (Fin 3) ℝ L} {c₁ c₂ c₃ : ℝ}
    (hm : LieAlgebra.IsMilnorBasis e c₁ c₂ c₃) {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u) (x : L) :
    innerAlgDivergence B₀ x =
      (c₃ - c₂) * B₀ (e 1) (e 2) * ⟪x, e 0⟫ +
        (c₁ - c₃) * B₀ (e 2) (e 0) * ⟪x, e 1⟫ +
        (c₂ - c₁) * B₀ (e 0) (e 1) * ⟪x, e 2⟫ := by
  rw [lemma3_1_sum_eq hm hB x, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, hm.metricLeviCivita_self, hm.metricLeviCivita_zero_one,
    hm.metricLeviCivita_zero_two, hm.metricLeviCivita_one_zero, hm.metricLeviCivita_one_two,
    hm.metricLeviCivita_two_zero, hm.metricLeviCivita_two_one, inner_zero_right,
    real_inner_smul_right, LieAlgebra.milnorMu_zero, LieAlgebra.milnorMu_one,
    LieAlgebra.milnorMu_two]
  rw [hB (e 1) (e 0), hB (e 2) (e 0), hB (e 2) (e 1)]
  ring

/-- Algebraic divergence vector $\mathrm{div}_\gamma T \in L$ of a left-invariant $(0,2)$-tensor
$T$, characterized by
$\langle x, \mathrm{div}_\gamma T \rangle = \mathrm{innerAlgDivergence}\,T\,x$. -/
def algDivergence (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) : L :=
  let b := stdOrthonormalBasis ℝ L
  ∑ i, innerAlgDivergence T (b i) • b i

theorem algDivergence_def (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) :
    algDivergence T =
      ∑ i, innerAlgDivergence T (stdOrthonormalBasis ℝ L i) • stdOrthonormalBasis ℝ L i := by
  simp only [algDivergence]

@[simp]
theorem inner_algDivergence (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (x : L) :
    ⟪x, algDivergence T⟫ = innerAlgDivergence T x := by
  let b₀ := stdOrthonormalBasis ℝ L
  have hx : x = ∑ i, ⟪b₀ i, x⟫ • b₀ i := (b₀.sum_repr' x).symm
  have hlin_add (u v : L) :
      innerAlgDivergence T (u + v) = innerAlgDivergence T u + innerAlgDivergence T v := by
    rw [innerAlgDivergence_eq_sum b₀, innerAlgDivergence_eq_sum b₀, innerAlgDivergence_eq_sum b₀,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [algCovDerivBilin_def, LieAlgebra.metricLeviCivita_add_right, map_add,
      LinearMap.add_apply]
    ring
  have hlin_smul (c : ℝ) (u : L) :
      innerAlgDivergence T (c • u) = c * innerAlgDivergence T u := by
    rw [innerAlgDivergence_eq_sum b₀, innerAlgDivergence_eq_sum b₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [algCovDerivBilin_def, LieAlgebra.metricLeviCivita_smul_right, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ L)),
      innerAlgDivergence T (∑ i ∈ s, ⟪b₀ i, x⟫ • b₀ i) =
        ∑ i ∈ s, ⟪b₀ i, x⟫ * innerAlgDivergence T (b₀ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hlin_smul 0 0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_add, hlin_smul, ih]
  rw [algDivergence_def, inner_sum]
  conv_rhs => rw [hx, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm, mul_comm]

/-- **Lemma 3.1, vector divergence**: in an orthonormal Milnor
basis $\{e_0, e_1, e_2\}$,
$\mathrm{div}_\gamma B_0 = (c_3 - c_2) B_0(e_1, e_2) e_0 + (c_1 - c_3) B_0(e_2, e_0) e_1 +
(c_2 - c_1) B_0(e_0, e_1) e_2$. -/
theorem lemma3_1_div_eq {e : OrthonormalBasis (Fin 3) ℝ L} {c₁ c₂ c₃ : ℝ}
    (hm : LieAlgebra.IsMilnorBasis e c₁ c₂ c₃) {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u) :
    algDivergence B₀ =
      ((c₃ - c₂) * B₀ (e 1) (e 2)) • e 0 +
        ((c₁ - c₃) * B₀ (e 2) (e 0)) • e 1 +
        ((c₂ - c₁) * B₀ (e 0) (e 1)) • e 2 := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_algDivergence, lemma3_1_explicit hm hB x, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]

/-- **Lemma 3.1, diagonal corollary (line 444)**: if $B_0$ is symmetric and diagonal in an
orthonormal Milnor basis $\{e_0, e_1, e_2\}$, then $\langle x, \mathrm{div}_\gamma B_0 \rangle = 0$
for all $x \in L$. -/
theorem lemma3_1_diag_eq_zero {e : OrthonormalBasis (Fin 3) ℝ L} {c₁ c₂ c₃ : ℝ}
    (hm : LieAlgebra.IsMilnorBasis e c₁ c₂ c₃) {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u) (hdiag : ∀ i j : Fin 3, i ≠ j → B₀ (e i) (e j) = 0)
    (x : L) :
    innerAlgDivergence B₀ x = 0 := by
  rw [lemma3_1_explicit hm hB x,
    hdiag 1 2 (by decide), hdiag 2 0 (by decide), hdiag 0 1 (by decide)]
  ring

/-- **Lemma 3.1, vector diagonal corollary (line 444)**: if $B_0$ is symmetric and diagonal in an
orthonormal Milnor basis, then $\mathrm{div}_\gamma B_0 = 0$. -/
theorem lemma3_1_diag_div_eq_zero {e : OrthonormalBasis (Fin 3) ℝ L} {c₁ c₂ c₃ : ℝ}
    (hm : LieAlgebra.IsMilnorBasis e c₁ c₂ c₃) {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u) (hdiag : ∀ i j : Fin 3, i ≠ j → B₀ (e i) (e j) = 0) :
    algDivergence B₀ = 0 := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_algDivergence, lemma3_1_diag_eq_zero hm hB hdiag x, inner_zero_right]

/-- **Lemma 3.2**: on a 3-dimensional unimodular metric Lie algebra $L$, if
$(\xi, B_0)$ solves the algebraic near-horizon equation `\label{eq1.1}` and $\xi$ is
algebraically Killing ($\mathcal{L}_\xi \gamma = 0$), then
$\kappa \langle \xi, \mathrm{div}_\gamma B_0 \rangle = 0$. -/
theorem lemma3_2 [LieAlgebra.IsUnimodular ℝ L] (hdim : Module.finrank ℝ L = 3)
    {ξ : L} {m Λ κ : ℝ} {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hnh : IsAlgebraicNearHorizon ξ m Λ κ B₀)
    (hkilling : ∀ u v : L, algLieDerivMetric ξ u v = 0) :
    κ * innerAlgDivergence B₀ ξ = 0 := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · obtain ⟨e, c₁, c₂, c₃, _, _, _, hm⟩ := LieAlgebra.exists_isMilnorBasis_of_isUnimodular hdim
    have hoff (i j : Fin 3) (hij : i ≠ j) :
        κ * B₀ (e i) (e j) = -(1 / m : ℝ) * (⟪ξ, e i⟫ * ⟪ξ, e j⟫) := by
      have heq := hnh.2.2 (e i) (e j)
      rw [hm.metricRicci_eq_zero_of_ne hij, ← algLieDerivMetric_def, hkilling (e i) (e j),
        e.inner_eq_zero hij] at heq
      linarith
    rw [lemma3_1_explicit hm hnh.2.1 ξ]
    have h12 := hoff 1 2 (by decide)
    have h20 := hoff 2 0 (by decide)
    have h01 := hoff 0 1 (by decide)
    calc
      κ * ((c₃ - c₂) * B₀ (e 1) (e 2) * ⟪ξ, e 0⟫ +
          (c₁ - c₃) * B₀ (e 2) (e 0) * ⟪ξ, e 1⟫ +
          (c₂ - c₁) * B₀ (e 0) (e 1) * ⟪ξ, e 2⟫)
        = (c₃ - c₂) * (κ * B₀ (e 1) (e 2)) * ⟪ξ, e 0⟫ +
          (c₁ - c₃) * (κ * B₀ (e 2) (e 0)) * ⟪ξ, e 1⟫ +
          (c₂ - c₁) * (κ * B₀ (e 0) (e 1)) * ⟪ξ, e 2⟫ := by ring
      _ = (c₃ - c₂) * (-(1 / m : ℝ) * (⟪ξ, e 1⟫ * ⟪ξ, e 2⟫)) * ⟪ξ, e 0⟫ +
          (c₁ - c₃) * (-(1 / m : ℝ) * (⟪ξ, e 2⟫ * ⟪ξ, e 0⟫)) * ⟪ξ, e 1⟫ +
          (c₂ - c₁) * (-(1 / m : ℝ) * (⟪ξ, e 0⟫ * ⟪ξ, e 1⟫)) * ⟪ξ, e 2⟫ := by
            rw [h12, h20, h01]
      _ = 0 := by ring

end Section3MilnorDivergence

section Lemma32Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

/-- **Lemma 3.2, manifold version**: on a 3-dimensional unimodular Lie group
$G$ with left-invariant $(\gamma, X, B)$ solving `\label{eq1.1}` and $X$ Killing,
$\kappa \langle X, \mathrm{div}_\gamma B \rangle = 0$. -/
theorem lemma3_2_manifold [T2Space G]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (hunim : let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
      LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)))
    (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    (ξ : TangentSpace I (1 : G)) (m Λ κ : ℝ)
    (B : ∀ g : G, TangentSpace I g →ₗ[ℝ] TangentSpace I g →ₗ[ℝ] ℝ)
    (hB : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      B g (mulInvariantVectorField a g) (mulInvariantVectorField b g) = B 1 a b)
    (hnh : IsNearHorizonGeometry I (mulInvariantVectorField ξ) m Λ κ B)
    (hkilling : TauCeti.Manifold.IsKillingField I (mulInvariantVectorField ξ)) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    κ * innerAlgDivergence (B 1) ξ = 0 := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have _ : LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)) := hunim
  have halg := (isNearHorizonGeometry_mulInvariant_iff hL ξ m Λ κ B hB).mp hnh
  have hlie0 : ∀ u v : TangentSpace I (1 : G), algLieDerivMetric ξ u v = 0 := by
    intro u v
    rw [← lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ u v 1]
    have h0 := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hkilling).2 1
    rw [h0]
    rfl
  exact lemma3_2 hdim halg hlie0

end Lemma32Manifold

section RiccatiSignInvariance

/-- Along any global solution $\phi : \mathbb{R} \to \mathbb{R}$ of the Riccati ODE
$\phi'(t) = a + b \phi(t)^2$, the quantity $w(t) = b(a + b \phi(t)^2)$ satisfies
$w(t) = w(0) \exp\bigl(\int_0^t 2 b \phi(s)\,ds\bigr)$, so $w(t)$ has the same strict sign as
$w(0)$ for all $t \in \mathbb{R}$. -/
theorem riccati_mul_deriv_sign_invariant {φ : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt φ (a + b * (φ t) ^ 2) t) :
    ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧ b * (a + b * (φ t) ^ 2) = c * (b * (a + b * (φ 0) ^ 2)) := by
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hderiv t).differentiableAt
  have hφ_cont : Continuous φ := hφ_diff.continuous
  let w : ℝ → ℝ := fun t ↦ b * (a + b * (φ t) ^ 2)
  have hw_deriv (t : ℝ) : HasDerivAt w ((2 * b * φ t) * w t) t := by
    have hsq : HasDerivAt (φ ^ 2) (2 * φ t * (a + b * (φ t) ^ 2)) t := by
      convert (hderiv t).pow 2 using 1
      ring
    have h1 : HasDerivAt w (b * (0 + b * (2 * φ t * (a + b * (φ t) ^ 2)))) t :=
      ((hasDerivAt_const t a).add (hsq.const_mul b)).const_mul b
    convert h1 using 1
    dsimp only [w]
    ring
  let Iint : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, 2 * b * φ s
  have hI_deriv (t : ℝ) : HasDerivAt Iint (2 * b * φ t) t := by
    have hcont : Continuous (fun s ↦ 2 * b * φ s) := continuous_const.mul hφ_cont
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hI_diff : Differentiable ℝ Iint := fun t ↦ (hI_deriv t).differentiableAt
  let z : ℝ → ℝ := fun t ↦ w t * Real.exp (-Iint t)
  have hz_deriv (t : ℝ) : deriv z t = 0 := by
    have h1 : HasDerivAt z
        (((2 * b * φ t) * w t) * Real.exp (-Iint t) +
          w t * (Real.exp (-Iint t) * (-(2 * b * φ t)))) t :=
      (hw_deriv t).mul (Real.hasDerivAt_exp _ |>.comp t (hI_deriv t).neg)
    rw [h1.deriv]
    ring
  have hz_const (t : ℝ) : z t = z 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ ((hw_deriv s).differentiableAt).mul
      (Real.differentiable_exp.comp hI_diff.neg s)) hz_deriv t 0
  intro t
  refine ⟨Real.exp (Iint t), Real.exp_pos _, ?_⟩
  have hz0 : z 0 = w 0 := by simp [z, Iint]
  have hzt : w t * Real.exp (-Iint t) = w 0 := (hz_const t).trans hz0
  calc
    w t = (w t * Real.exp (-Iint t)) * Real.exp (Iint t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = w 0 * Real.exp (Iint t) := by rw [hzt]
    _ = Real.exp (Iint t) * w 0 := mul_comm _ _

end RiccatiSignInvariance

section Lemma28LeftInvariance

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [BoundarylessManifold I G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

/-- **Lemma 2.8 (`\label{lemma2.8}`, `\label{eq2.20}`–`\label{eq2.23}`)**: on a compact connected
3-dimensional Lie group $G$ with left-invariant metric $\gamma$ and $m \ne 0$, if
$q = \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat \otimes X^\flat$ is left-invariant
for a smooth vector field $X$, then $X$ is left-invariant
($X = \mathrm{mulInvariantVectorField}(X_1)$). -/
theorem lemma2_8 [T2Space G] [FirstCountableTopology G]
    [CompactSpace G] [ConnectedSpace G]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (hdim : Module.finrank ℝ (TangentSpace I (1 : G)) = 3)
    {m : ℝ} (hm : m ≠ 0)
    (X : Π g : G, TangentSpace I g) (hX : CMDiff ∞ (T% X))
    (hq : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X g
          (mulInvariantVectorField a g) (mulInvariantVectorField b g) -
        (1 / m : ℝ) * (⟪X g, mulInvariantVectorField a g⟫ * ⟪X g, mulInvariantVectorField b g⟫) =
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X 1 a b -
        (1 / m : ℝ) * (⟪X 1, a⟫ * ⟪X 1, b⟫)) :
    ∀ g : G, X g = mulInvariantVectorField (X 1) g := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have _ : LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)) :=
    TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace (I := I) (G := G)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨e, c₁, c₂, c₃, _, _, _, hmilnor⟩ := LieAlgebra.exists_isMilnorBasis_of_isUnimodular hdim
  let E_field (i : Fin 3) : Π g : G, TangentSpace I g := mulInvariantVectorField (e i)
  have hE_smooth (i : Fin 3) : CMDiff ∞ (T% (E_field i)) :=
    contMDiff_mulInvariantVectorField_infty (e i)
  let f (i : Fin 3) (g : G) : ℝ := ⟪X g, E_field i g⟫
  have hf_smooth (i : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (f i) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : G ↦ TangentSpace I y)
      (b := id) hX (hE_smooth i)
  have hX_expand (g : G) : X g = ∑ j : Fin 3, f j g • E_field j g := by
    let v : TangentSpace I (1 : G) := mfderiv I I (g⁻¹ * ·) g (X g)
    have hv_eq : mulInvariantVectorField v g = X g :=
      TauCeti.mulInvariantVectorField_mfderiv_inv_mul (X g)
    have hv_sum : v = ∑ j : Fin 3, ⟪e j, v⟫ • e j := (e.sum_repr' v).symm
    have hcoeff (j : Fin 3) : ⟪e j, v⟫ = f j g := by
      have h1 := hL g (e j) v
      rw [hv_eq, real_inner_comm] at h1
      exact h1.symm
    have hlin : mulInvariantVectorField (∑ j : Fin 3, f j g • e j) g =
        ∑ j : Fin 3, f j g • E_field j g := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, mulInvariantVectorField_add,
        mulInvariantVectorField_add, mulInvariantVectorField_smul, mulInvariantVectorField_smul,
        mulInvariantVectorField_smul]
      rfl
    calc
      X g = mulInvariantVectorField v g := hv_eq.symm
      _ = mulInvariantVectorField (∑ j : Fin 3, f j g • e j) g := by
            congr 1; rw [hv_sum]; simp only [hcoeff]
      _ = ∑ j : Fin 3, f j g • E_field j g := hlin
  have hX_fun : X = ∑ j : Fin 3, f j • E_field j := by
    ext g; simpa using hX_expand g
  have hbracket_inner (i : Fin 3) (g : G) :
      ⟪mlieBracket I X (E_field i) g, E_field i g⟫ = -(mvfderiv I (f i) g (E_field i g)) := by
    have hsmul_smooth (j : Fin 3) : CMDiff ∞ (T% (f j • E_field j)) :=
      (hf_smooth j).smul_section (hE_smooth j)
    have hsmul_diff (j : Fin 3) : MDiffAt (T% (f j • E_field j)) g :=
      (hsmul_smooth j).mdifferentiableAt (by simp)
    have h01_diff : MDiffAt (T% (f 0 • E_field 0 + f 1 • E_field 1)) g :=
      ((hsmul_smooth 0).add_section (hsmul_smooth 1)).mdifferentiableAt (by simp)
    have hsum_bracket :
        mlieBracket I (∑ j : Fin 3, f j • E_field j) (E_field i) g =
          ∑ j : Fin 3, mlieBracket I (f j • E_field j) (E_field i) g := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      rw [VectorField.mlieBracket_add_left (V := f 0 • E_field 0 + f 1 • E_field 1)
          (V₁ := f 2 • E_field 2) h01_diff (hsmul_diff 2),
        VectorField.mlieBracket_add_left (V := f 0 • E_field 0)
          (V₁ := f 1 • E_field 1) (hsmul_diff 0) (hsmul_diff 1)]
    have hterm (j : Fin 3) :
        ⟪mlieBracket I (f j • E_field j) (E_field i) g, E_field i g⟫ =
          if j = i then -(mvfderiv I (f i) g (E_field i g)) else 0 := by
      rw [VectorField.mlieBracket_smul_left ((hf_smooth j).mdifferentiableAt (by simp))
        ((hE_smooth j).mdifferentiableAt (by simp))]
      rw [inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
      have hEE : ⟪E_field j g, E_field i g⟫ = if j = i then 1 else 0 := by
        rw [hL g (e j) (e i), e.inner_eq_ite]
      have hbr : mlieBracket I (E_field j) (E_field i) g =
          mulInvariantVectorField ⁅e j, e i⁆ g := by
        have hbr0 := mulInvariantVector_mlieBracket (I := I) (e j) (e i)
        have h1 : ⁅e j, e i⁆ = mlieBracket I (E_field j) (E_field i) 1 := rfl
        rw [h1]
        exact (congrFun hbr0 g).symm
      have hbr_orth : ⟪mlieBracket I (E_field j) (E_field i) g, E_field i g⟫ = 0 := by
        rw [hbr, hL g ⁅e j, e i⁆ (e i)]
        fin_cases j <;> fin_cases i <;>
          simp [lie_self, hmilnor.lie_zero_one, hmilnor.lie_zero_two, hmilnor.lie_one_zero,
            hmilnor.lie_one_two, hmilnor.lie_two_zero, hmilnor.lie_two_one, e.inner_eq_ite,
            real_inner_smul_left]
      rw [hEE, hbr_orth, mul_zero, add_zero]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, mul_one]
      · simp only [hji, ↓reduceIte, mul_zero, neg_zero]
    rw [hX_fun, hsum_bracket, Fin.sum_univ_three, inner_add_left, inner_add_left,
      hterm 0, hterm 1, hterm 2]
    fin_cases i <;> simp
  have hode_pt (i : Fin 3) (g : G) :
      mvfderiv I (f i) g (E_field i g) - (1 / m : ℝ) * (f i g) ^ 2 =
        (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X 1 (e i) (e i) -
          (1 / m : ℝ) * (⟪X 1, e i⟫ * ⟪X 1, e i⟫) := by
    have hlie := TauCeti.Manifold.lieDerivMetric_eq_mvfderiv_inner hX (hE_smooth i) (hE_smooth i) g
    have hnorm_const : (fun y : G ↦ ⟪E_field i y, E_field i y⟫) = fun _ ↦ (1 : ℝ) := by
      ext y
      rw [hL y (e i) (e i), e.inner_eq_one i]
    rw [hnorm_const, mvfderiv_const, zero_apply, zero_sub,
      real_inner_comm (y := E_field i g), hbracket_inner i g] at hlie
    have hq_i := hq g (e i) (e i)
    dsimp only [E_field, f] at hlie hq_i ⊢
    linarith
  have hcrit (i : Fin 3) (g : G) :
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X 1 (e i) (e i) -
        (1 / m : ℝ) * (⟪X 1, e i⟫ * ⟪X 1, e i⟫) + (1 / m : ℝ) * (f i g) ^ 2 = 0 := by
    let c : ℝ → G := mulInvariantIntegralCurve (e i) g
    let φ : ℝ → ℝ := f i ∘ c
    have hc_curve : IsMIntegralCurve c (E_field i) :=
      isMIntegralCurve_mulInvariantIntegralCurve (e i) g
    let μᵢ : ℝ := (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X 1 (e i) (e i) -
      (1 / m : ℝ) * (⟪X 1, e i⟫ * ⟪X 1, e i⟫)
    have hφ_deriv (s : ℝ) : HasDerivAt φ (μᵢ + (1 / m : ℝ) * (φ s) ^ 2) s := by
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve
        ((hf_smooth i).mdifferentiableAt (by simp)) (hc_curve s)
      convert hd using 1
      have hop := hode_pt i (c s)
      dsimp only [φ, Function.comp_apply, μᵢ]
      linarith
    have hsign := riccati_mul_deriv_sign_invariant hφ_deriv
    have hw_zero : (1 / m : ℝ) * (μᵢ + (1 / m : ℝ) * (φ 0) ^ 2) = 0 := by
      by_contra hne
      let ψ : ℝ → ℝ := fun s ↦ (1 / m : ℝ) * φ s
      have hψ_deriv (s : ℝ) : HasDerivAt ψ ((1 / m : ℝ) * (μᵢ + (1 / m : ℝ) * (φ s) ^ 2)) s :=
        (hφ_deriv s).const_mul (1 / m : ℝ)
      let a : ℕ → G := fun n ↦ mulInvariantIntegralCurve (e i) 1 (n : ℝ)
      obtain ⟨y, _, σ, hσ_mono, hσ_lim⟩ := isCompact_univ.tendsto_subseq (x := a)
        (fun _ ↦ Set.mem_univ _)
      let tk : ℕ → ℝ := fun k ↦ ((σ (k + 1) - σ k : ℕ) : ℝ)
      have htk_ge_one (k : ℕ) : (1 : ℝ) ≤ tk k := by
        have hlt : σ k < σ (k + 1) := hσ_mono (Nat.lt_succ_self k)
        have h1 : 1 ≤ σ (k + 1) - σ k := Nat.sub_pos_of_lt hlt
        dsimp only [tk]
        exact_mod_cast h1
      have ha_tk (k : ℕ) :
          mulInvariantIntegralCurve (e i) 1 (tk k) = (a (σ k))⁻¹ * a (σ (k + 1)) := by
        have hsub : (σ (k + 1) : ℝ) = (σ k : ℝ) + tk k := by
          have hle : σ k ≤ σ (k + 1) := (hσ_mono (Nat.lt_succ_self k)).le
          simp only [tk, Nat.cast_sub hle, add_sub_cancel]
        have hadd := mulInvariantIntegralCurve_add (I := I) (e i) (σ k : ℝ) (tk k)
        rw [← hsub] at hadd
        exact eq_inv_mul_of_mul_eq hadd.symm
      have ha_lim : Tendsto (fun k ↦ mulInvariantIntegralCurve (e i) 1 (tk k)) atTop (𝓝 1) := by
        simp_rw [ha_tk]
        have hinv : Tendsto (fun k ↦ (a (σ k))⁻¹) atTop (𝓝 y⁻¹) := hσ_lim.inv
        have hnext : Tendsto (fun k ↦ a (σ (k + 1))) atTop (𝓝 y) :=
          hσ_lim.comp (tendsto_add_atTop_nat 1)
        simpa only [inv_mul_cancel] using hinv.mul hnext
      have hc_tk (k : ℕ) : c (tk k) = g * mulInvariantIntegralCurve (e i) 1 (tk k) :=
        congrFun (mulInvariantIntegralCurve_eq_const_mul (e i) g) (tk k)
      have hψ_lim : Tendsto (fun k ↦ ψ (tk k)) atTop (𝓝 (ψ 0)) := by
        have hc0 : c 0 = g := mulInvariantIntegralCurve_zero (e i) g
        have h1 : Tendsto (fun k ↦ c (tk k)) atTop (𝓝 g) := by
          simp_rw [hc_tk]
          simpa using tendsto_const_nhds.mul ha_lim
        have h2 : Tendsto (fun k ↦ (1 / m : ℝ) * f i (c (tk k))) atTop
            (𝓝 ((1 / m : ℝ) * f i g)) :=
          tendsto_const_nhds.mul ((hf_smooth i).continuous.continuousAt.tendsto.comp h1)
        simpa [ψ, φ, hc0] using h2
      rcases lt_trichotomy ((1 / m : ℝ) * (μᵢ + (1 / m : ℝ) * (φ 0) ^ 2)) 0 with hneg | hz | hpos
      · have hanti : StrictAnti ψ :=
          strictAnti_of_deriv_neg fun s ↦ by
            rw [(hψ_deriv s).deriv]
            obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := hsign s
            rw [hc₀_eq]
            exact mul_neg_of_pos_of_neg hc₀_pos hneg
        have h1 : ψ 1 < ψ 0 := hanti zero_lt_one
        have h2 : ∀ k : ℕ, ψ (tk k) ≤ ψ 1 := fun k ↦ hanti.antitone (htk_ge_one k)
        have hlim_le : ψ 0 ≤ ψ 1 := le_of_tendsto' hψ_lim h2
        linarith
      · exact hne hz
      · have hmono : StrictMono ψ :=
          strictMono_of_deriv_pos fun s ↦ by
            rw [(hψ_deriv s).deriv]
            obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ := hsign s
            rw [hc₀_eq]
            exact mul_pos hc₀_pos hpos
        have h1 : ψ 0 < ψ 1 := hmono zero_lt_one
        have h2 : ∀ k : ℕ, ψ 1 ≤ ψ (tk k) := fun k ↦ hmono.monotone (htk_ge_one k)
        have hle_lim : ψ 1 ≤ ψ 0 := ge_of_tendsto' hψ_lim h2
        linarith
    have hφ0 : φ 0 = f i g := by
      dsimp only [φ, c, Function.comp_apply]
      rw [mulInvariantIntegralCurve_zero]
    rw [hφ0] at hw_zero
    exact (mul_eq_zero.mp hw_zero).resolve_left (one_div_ne_zero hm)
  have hsq_eq (i : Fin 3) (g : G) : (f i g) ^ 2 = (f i 1) ^ 2 := by
    have hg := hcrit i g
    have h1 := hcrit i 1
    have hmul_eq : (1 / m : ℝ) * ((f i g) ^ 2 - (f i 1) ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left (one_div_ne_zero hm))
  have hf_const (i : Fin 3) (g : G) : f i g = f i 1 := by
    let Sᵢ : Set G := {x : G | f i x = f i 1}
    have hSᵢ_closed : IsClosed Sᵢ :=
      isClosed_eq (hf_smooth i).continuous continuous_const
    have hSᵢ_open : IsOpen Sᵢ := by
      by_cases h0 : f i 1 = 0
      · have huniv : Sᵢ = Set.univ := by
          ext x
          simp only [Sᵢ, Set.mem_ofPred_eq, Set.mem_univ, iff_true, h0]
          have hsq := hsq_eq i x
          rw [h0] at hsq
          exact sq_eq_zero_iff.mp (by simpa using hsq)
        rw [huniv]
        exact isOpen_univ
      · have heq : Sᵢ = f i ⁻¹' Metric.ball (f i 1) |f i 1| := by
          ext x
          simp only [Sᵢ, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, Real.dist_eq]
          constructor
          · intro hx
            rw [hx, sub_self, abs_zero]
            exact abs_pos.mpr h0
          · intro hball
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq i x) with hx | hx
            · exact hx
            · exfalso
              rw [hx] at hball
              have h2 : |-(f i 1) - f i 1| = 2 * |f i 1| := by
                rw [show -(f i 1) - f i 1 = -(2 * f i 1) by ring, abs_neg, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith [abs_pos.mpr h0]
        rw [heq]
        exact Metric.isOpen_ball.preimage (hf_smooth i).continuous
    have hSᵢ_univ : Sᵢ = Set.univ :=
      IsClopen.eq_univ ⟨hSᵢ_closed, hSᵢ_open⟩ ⟨1, rfl⟩
    have hmem : g ∈ Sᵢ := hSᵢ_univ ▸ Set.mem_univ g
    exact hmem
  intro g
  have hlin1 : mulInvariantVectorField (∑ j : Fin 3, f j 1 • e j) g =
      ∑ j : Fin 3, f j 1 • E_field j g := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, mulInvariantVectorField_add,
      mulInvariantVectorField_add, mulInvariantVectorField_smul, mulInvariantVectorField_smul,
      mulInvariantVectorField_smul]
    rfl
  have hX1 : X 1 = ∑ j : Fin 3, f j 1 • e j := by
    have h1 := hX_expand 1
    have he1 (j : Fin 3) : E_field j 1 = e j := mulInvariantVectorField_one (e j)
    simpa only [he1] using h1
  calc
    X g = ∑ j : Fin 3, f j g • E_field j g := hX_expand g
    _ = ∑ j : Fin 3, f j 1 • E_field j g := by simp only [hf_const]
    _ = mulInvariantVectorField (∑ j : Fin 3, f j 1 • e j) g := hlin1.symm
    _ = mulInvariantVectorField (X 1) g := by rw [← hX1]

end Lemma28LeftInvariance

end Papers.arxiv_2409_00910
