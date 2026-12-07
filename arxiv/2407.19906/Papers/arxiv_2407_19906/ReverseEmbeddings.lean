module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Arnott, Dimitri Papaioannou, Kieran
   McDowall, Phalgun Lolur, Bambordé Baldé, "Reverse Map Projections as Equivariant Quantum
   Embeddings", arXiv:2407.19906 (v2), https://arxiv.org/abs/2407.19906. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2407_19906.MapProjections

/-!
# Reverse Map Projection Embeddings $E_\alpha$ and Complex Quantum State Encodings

This module formalizes Section 4 of Max Arnott et al., *Reverse Map Projections as Equivariant
Quantum Embeddings* (`arXiv:2407.19906v2`):

1. The family $(E_\alpha)_{\alpha \in [-\infty, 1)}$ of reverse map projections
   $E_\alpha : \mathbb{R}^n \to \mathbb{R}^{n+1}$ (`reverseMapProj`), extending
   $(P_\alpha|_{S_\alpha}^{R_\alpha})^{-1}$ to all of $\mathbb{R}^n$ by radially scaling points
   outside $R_\alpha$ onto the boundary of $R_\alpha$ (`projScaleFactor`), and mapping into the
   unit sphere $\mathbb{S}_{\mathbb{R}^{n+1}}$ (`reverseMapProj_mem_sphere`,
   `norm_reverseMapProj`).
2. The closed-form quadratic formula for the final coordinate $E_\alpha(x)_n$ (`firstcoordinate`:
   `reverseMapProj_lastCoord_real`, `reverseMapProj_lastCoord_negInfty`), together with radial
   invariance of both $E_\alpha(x)_n$ (`reverseMapProj_lastCoord_eq_of_norm_eq`) and the initial
   scaling factor (`initScaleCoeff`, `reverseMapProj_initCoords_eq`,
   `initScaleCoeff_eq_of_norm_eq`).
3. Canonical isometric embedding $\mathbb{R}^{n+1} \hookrightarrow \mathbb{C}^{n+1}$
   (`complexEmbed`), the complex unit-sphere quantum embedding `quantumReverseMapProj`, and the
   $m$-qubit Dirac state encoding $|E_\alpha(x)\rangle \in \mathcal{H}_m$
   (`qubitReverseMapProj`, `isNormalizedState_qubitReverseMapProj`).

## Main declarations

- `Papers.arxiv_2407_19906.projScaleFactor`: the boundary-projection scaling factor $\beta$
  for $x \notin R_\alpha$.
- `Papers.arxiv_2407_19906.reverseMapProj`: the reverse map projection $E_\alpha : \mathbb{R}^n
  \to \mathbb{R}^{n+1}$ for $\alpha \in [-\infty, 1)$.
- `Papers.arxiv_2407_19906.reverseMapProj_mem_projDomain`,
  `Papers.arxiv_2407_19906.reverseMapProj_mem_sphere`,
  `Papers.arxiv_2407_19906.norm_reverseMapProj`: range and unit-sphere normalization properties
  of $E_\alpha$.
- `Papers.arxiv_2407_19906.reverseMapProj_lastCoord_real`,
  `Papers.arxiv_2407_19906.reverseMapProj_lastCoord_negInfty`,
  `Papers.arxiv_2407_19906.reverseMapProj_lastCoord_eq_of_norm_eq`: closed-form coordinate
  formula and norm-only dependence of $E_\alpha(x)_n$.
- `Papers.arxiv_2407_19906.initScaleCoeff`,
  `Papers.arxiv_2407_19906.reverseMapProj_initCoords_eq`,
  `Papers.arxiv_2407_19906.initScaleCoeff_eq_of_norm_eq`: radial factorization of
  $\mathrm{initCoords}(E_\alpha(x))$.
- `Papers.arxiv_2407_19906.complexEmbed`, `Papers.arxiv_2407_19906.quantumReverseMapProj`,
  `Papers.arxiv_2407_19906.qubitReverseMapProj`: complex Hilbert-space and multi-qubit Dirac
  state embeddings.

## Source correspondence

- `main.tex` (`arXiv:2407.19906v2`):
  - Definition 4.1 (`main.tex:352-356`): `projScaleFactor`, `reverseMapProj`.
  - Lemma 4.2 (`main.tex:360-368`): `reverseMapProj_lastCoord_real`,
    `reverseMapProj_lastCoord_negInfty`, `reverseMapProj_lastCoord_eq_of_norm_eq`.
  - Equation (2) (`main.tex:385`): `complexEmbed`, `quantumReverseMapProj`, `qubitReverseMapProj`,
    `isNormalizedState_qubitReverseMapProj`.

## Formalization Notes

- In Lemma 4.2 (`main.tex:360-368`), `main.tex` prints $B = -2\alpha s$ instead of
  $B = -2\alpha s^2$ in the quadratic equation $(s^2 + (1 - \alpha)^2) t^2 - 2\alpha s^2 t +
  (s^2\alpha^2 - (1 - \alpha)^2) = 0$, and states $E_{-\infty}(x)_n = 1$ instead of
  $E_{-\infty}(x)_n = 0$ when $x \notin R_{-\infty}$. Both formulas are repaired here; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_19906

open scoped InnerProductSpace

section ReverseMapProjDef

/-- Radial scaling factor $\beta$ sending $x \in \mathbb{R}^n \setminus R_\alpha$ onto the
boundary of $R_\alpha$ in Definition 4.1. -/
@[expose] noncomputable def projScaleFactor {n : ℕ} (α : WithBot ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match α with
  | ⊥ => ‖x‖⁻¹
  | (r : ℝ) => Real.sqrt ((r - 1) / (r + 1)) * ‖x‖⁻¹

/-- Definitional expansion of `projScaleFactor` at $\alpha = -\infty$. -/
@[simp]
lemma projScaleFactor_negInfty {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    projScaleFactor ⊥ x = ‖x‖⁻¹ :=
  rfl

/-- Definitional expansion of `projScaleFactor` at finite $\alpha = (r : \mathbb{R})$. -/
@[simp]
lemma projScaleFactor_coe {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projScaleFactor (r : WithBot ℝ) x = Real.sqrt ((r - 1) / (r + 1)) * ‖x‖⁻¹ :=
  rfl

/-- For any $x \notin R_\alpha$, the scaled vector $\beta x$ lies in $R_\alpha$. -/
lemma projScaleFactor_smul_mem_projRange {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ projRange n α) :
    projScaleFactor α x • x ∈ projRange n α := by
  cases α with
  | bot =>
    have hgt : 1 < ‖x‖ := by
      simpa [mem_projRange_negInfty, mem_closedBall_zero_iff] using hx
    have hpos : 0 < ‖x‖ := by linarith
    rw [mem_projRange_negInfty, mem_closedBall_zero_iff, projScaleFactor_negInfty, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  | coe r =>
    have hr : ¬ (-1 ≤ r) := by
      intro hle
      exact hx (mem_projRange_of_neg_one_le hle)
    push Not at hr
    have hgt : Real.sqrt ((r - 1) / (r + 1)) < ‖x‖ := by
      simpa [mem_projRange_of_lt_neg_one hr, mem_closedBall_zero_iff] using hx
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((r - 1) / (r + 1)) := Real.sqrt_nonneg _
    have hpos : 0 < ‖x‖ := by linarith
    rw [mem_projRange_of_lt_neg_one hr, mem_closedBall_zero_iff, projScaleFactor_coe, norm_smul,
      Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hsqrt_nonneg (inv_nonneg.mpr (le_of_lt hpos))),
      mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one]

/-- Definition 4.1: the reverse map projection embedding
$E_\alpha : \mathbb{R}^n \to \mathbb{R}^{n+1}$ for $\alpha \in [-\infty, 1)$. -/
noncomputable def reverseMapProj {n : ℕ} (α : WithBot ℝ) (_hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) := by
  classical
  exact if x ∈ projRange n α then
    mapProjSectionInv α x
  else
    mapProjSectionInv α (projScaleFactor α x • x)

/-- Evaluation of `reverseMapProj` for $x \in R_\alpha$. -/
lemma reverseMapProj_of_mem {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ projRange n α) :
    reverseMapProj α hα x = mapProjSectionInv α x := by
  classical
  simp [reverseMapProj, hx]

/-- Evaluation of `reverseMapProj` for $x \notin R_\alpha$. -/
lemma reverseMapProj_of_not_mem {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ projRange n α) :
    reverseMapProj α hα x = mapProjSectionInv α (projScaleFactor α x • x) := by
  classical
  simp [reverseMapProj, hx]

/-- For every $x \in \mathbb{R}^n$, $E_\alpha(x) \in S_\alpha$. -/
theorem reverseMapProj_mem_projDomain {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    reverseMapProj α hα x ∈ projDomain n α := by
  by_cases hx : x ∈ projRange n α
  · rw [reverseMapProj_of_mem α hα hx]
    exact mapProjSectionInv_mem_projDomain α hα hx
  · rw [reverseMapProj_of_not_mem α hα hx]
    exact mapProjSectionInv_mem_projDomain α hα (projScaleFactor_smul_mem_projRange α hα hx)

/-- Every image $E_\alpha(x)$ lies on the unit sphere $\mathbb{S}_{\mathbb{R}^{n+1}}$. -/
theorem reverseMapProj_mem_sphere {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    reverseMapProj α hα x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have hdom := reverseMapProj_mem_projDomain α hα x
  cases α with
  | bot => exact (mem_projDomain_negInfty.mp hdom).1
  | coe r =>
    by_cases hr : -1 ≤ r
    · exact ((mem_projDomain_of_neg_one_le hr).mp hdom).1
    · exact ((mem_projDomain_of_lt_neg_one (not_le.mp hr)).mp hdom).1

/-- Euclidean norm of $E_\alpha(x)$ is $1$ for every $x \in \mathbb{R}^n$. -/
@[simp]
theorem norm_reverseMapProj {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖reverseMapProj α hα x‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (reverseMapProj_mem_sphere α hα x)

/-- Right-inverse property $P_\alpha(E_\alpha(x)) = x$ for $x \in R_\alpha$. -/
theorem mapProj_reverseMapProj_of_mem {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ projRange n α) :
    mapProj α hα (reverseMapProj α hα x) = x := by
  rw [reverseMapProj_of_mem α hα hx]
  exact mapProj_mapProjSectionInv α hα hx

/-- Boundary projection property $P_\alpha(E_\alpha(x)) = \beta x$ for $x \notin R_\alpha$. -/
theorem mapProj_reverseMapProj_of_not_mem {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ projRange n α) :
    mapProj α hα (reverseMapProj α hα x) = projScaleFactor α x • x := by
  rw [reverseMapProj_of_not_mem α hα hx]
  exact mapProj_mapProjSectionInv α hα (projScaleFactor_smul_mem_projRange α hα hx)

/-- Left-inverse property $E_\alpha(P_\alpha(z)) = z$ for $z \in S_\alpha$. -/
theorem reverseMapProj_mapProj {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ projDomain n α) :
    reverseMapProj α hα (mapProj α hα z) = z := by
  have hy : mapProj α hα z ∈ projRange n α := (mapProj_bijOn n α hα).mapsTo hz
  rw [reverseMapProj_of_mem α hα hy]
  exact mapProjSectionInv_mapProj α hα hz

end ReverseMapProjDef

section LastCoordAndRadialFactorization

/-- Lemma 4.2, finite $\alpha = (r : \mathbb{R}) < 1$: closed-form
quadratic root formula for the final coordinate $E_r(x)_n$. -/
theorem reverseMapProj_lastCoord_real {n : ℕ} (r : ℝ) (hα : ((r : ℝ) : WithBot ℝ) < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    let s := by
      classical
      exact if x ∈ projRange n (r : WithBot ℝ) then ‖x‖ else Real.sqrt ((r - 1) / (r + 1))
    let A := s ^ 2 + (1 - r) ^ 2
    let B := -2 * r * s ^ 2
    let C := s ^ 2 * r ^ 2 - (1 - r) ^ 2
    lastCoord (reverseMapProj (r : WithBot ℝ) hα x) =
      (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
  classical
  dsimp only
  by_cases hx : x ∈ projRange n (r : WithBot ℝ)
  · simp [hx, reverseMapProj_of_mem, mapProjSectionInv_coe, inverseLastCoordReal_def]
  · have hr : ¬ (-1 ≤ r) := fun hle ↦ hx (mem_projRange_of_neg_one_le hle)
    push Not at hr
    have hgt : Real.sqrt ((r - 1) / (r + 1)) < ‖x‖ := by
      simpa [mem_projRange_of_lt_neg_one hr, mem_closedBall_zero_iff] using hx
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((r - 1) / (r + 1)) := Real.sqrt_nonneg _
    have hpos : 0 < ‖x‖ := by linarith
    have hnorm : ‖projScaleFactor (r : WithBot ℝ) x • x‖ = Real.sqrt ((r - 1) / (r + 1)) := by
      rw [projScaleFactor_coe, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hsqrt_nonneg (inv_nonneg.mpr (le_of_lt hpos))),
        mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one]
    rw [reverseMapProj_of_not_mem (r : WithBot ℝ) hα hx, mapProjSectionInv_coe,
      lastCoord_snocVec, hnorm]
    simp [hx, inverseLastCoordReal_def]

/-- Lemma 4.2, $\alpha = -\infty$: $E_{-\infty}(x)_n =
\sqrt{1 - \|x\|^2}$ when $x \in R_{-\infty}$ and $E_{-\infty}(x)_n = 0$ when
$x \notin R_{-\infty}$. -/
theorem reverseMapProj_lastCoord_negInfty {n : ℕ} (hα : (⊥ : WithBot ℝ) < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (reverseMapProj ⊥ hα x) =
      if ‖x‖ ≤ 1 then Real.sqrt (1 - ‖x‖ ^ 2) else 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · have hxR : x ∈ projRange n ⊥ := by
      simpa [mem_projRange_negInfty, mem_closedBall_zero_iff] using hx
    simp [hx, hxR, reverseMapProj_of_mem, mapProjSectionInv_negInfty]
  · have hxR : x ∉ projRange n ⊥ := by
      simpa [mem_projRange_negInfty, mem_closedBall_zero_iff] using hx
    push Not at hx
    have hpos : 0 < ‖x‖ := by linarith
    have hnorm : ‖projScaleFactor ⊥ x • x‖ = 1 := by
      rw [projScaleFactor_negInfty, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    rw [reverseMapProj_of_not_mem ⊥ hα hxR, mapProjSectionInv_negInfty, lastCoord_snocVec, hnorm]
    simp [not_le.mpr hx]

/-- Norm-only dependence of $E_\alpha(x)_n$: if $\|x\| = \|y\|$, then
$E_\alpha(x)_n = E_\alpha(y)_n$. -/
theorem reverseMapProj_lastCoord_eq_of_norm_eq {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ = ‖y‖) :
    lastCoord (reverseMapProj α hα x) = lastCoord (reverseMapProj α hα y) := by
  cases α with
  | bot =>
    rw [reverseMapProj_lastCoord_negInfty, reverseMapProj_lastCoord_negInfty, hxy]
  | coe r =>
    have hmem : x ∈ projRange n (r : WithBot ℝ) ↔ y ∈ projRange n (r : WithBot ℝ) := by
      by_cases hr : -1 ≤ r
      · simp [mem_projRange_of_neg_one_le hr]
      · simp [mem_projRange_of_lt_neg_one (not_le.mp hr), hxy]
    have h1 := reverseMapProj_lastCoord_real r hα x
    have h2 := reverseMapProj_lastCoord_real r hα y
    dsimp only at h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ projRange n (r : WithBot ℝ)
    · have hy : y ∈ projRange n (r : WithBot ℝ) := hmem.mp hx
      simp [hx, hy, hxy]
    · have hy : y ∉ projRange n (r : WithBot ℝ) := fun h ↦ hx (hmem.mpr h)
      simp [hx, hy]

/-- Scalar multiplier $c_\alpha(x) \in \mathbb{R}$ such that
$\mathrm{initCoords}(E_\alpha(x)) = c_\alpha(x) \cdot x$. -/
noncomputable def initScaleCoeff {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact match α with
  | ⊥ => if x ∈ projRange n ⊥ then 1 else projScaleFactor ⊥ x
  | (r : ℝ) =>
      let c := (lastCoord (reverseMapProj (r : WithBot ℝ) hα x) - r) / (1 - r)
      if x ∈ projRange n (r : WithBot ℝ) then c else c * projScaleFactor (r : WithBot ℝ) x

/-- Radial factorization of the initial $n$ coordinates of $E_\alpha(x)$:
$\mathrm{initCoords}(E_\alpha(x)) = c_\alpha(x) \cdot x$. -/
theorem reverseMapProj_initCoords_eq {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    initCoords (reverseMapProj α hα x) = initScaleCoeff α hα x • x := by
  cases α with
  | bot =>
    dsimp only [initScaleCoeff]
    split_ifs with hx
    · simp [hx, reverseMapProj_of_mem, mapProjSectionInv_negInfty]
    · simp [hx, reverseMapProj_of_not_mem, mapProjSectionInv_negInfty]
  | coe r =>
    dsimp only [initScaleCoeff]
    split_ifs with hx
    · simp [hx, reverseMapProj_of_mem, mapProjSectionInv_coe]
    · simp [hx, reverseMapProj_of_not_mem, mapProjSectionInv_coe, mul_smul]

/-- Norm-only dependence of `initScaleCoeff`: if $\|x\| = \|y\|$, then
$c_\alpha(x) = c_\alpha(y)$. -/
theorem initScaleCoeff_eq_of_norm_eq {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ = ‖y‖) :
    initScaleCoeff α hα x = initScaleCoeff α hα y := by
  cases α with
  | bot =>
    have hmem : x ∈ projRange n ⊥ ↔ y ∈ projRange n ⊥ := by
      simp [mem_projRange_negInfty, hxy]
    dsimp only [initScaleCoeff]
    split_ifs with hx hy hy'
    · rfl
    · exact absurd (hmem.mp hx) hy
    · exact absurd (hmem.mpr hy') hx
    · simp [hxy]
  | coe r =>
    have hmem : x ∈ projRange n (r : WithBot ℝ) ↔ y ∈ projRange n (r : WithBot ℝ) := by
      by_cases hr : -1 ≤ r
      · simp [mem_projRange_of_neg_one_le hr]
      · simp [mem_projRange_of_lt_neg_one (not_le.mp hr), hxy]
    have hlast : lastCoord (reverseMapProj (r : WithBot ℝ) hα x) =
        lastCoord (reverseMapProj (r : WithBot ℝ) hα y) :=
      reverseMapProj_lastCoord_eq_of_norm_eq (r : WithBot ℝ) hα hxy
    dsimp only [initScaleCoeff]
    split_ifs with hx hy hy'
    · simp [hlast]
    · exact absurd (hmem.mp hx) hy
    · exact absurd (hmem.mpr hy') hx
    · simp [hlast, hxy]

end LastCoordAndRadialFactorization

section ComplexQuantumEmbedding

/-- Canonical $\mathbb{R}$-linear isometric embedding $\mathbb{R}^m \hookrightarrow \mathbb{C}^m$
sending real amplitudes to complex state amplitudes (Section 4, Equation (2)). -/
@[expose] noncomputable def complexEmbed (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun x := WithLp.toLp 2 (fun i : Fin m ↦ (x i : ℂ))
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp

/-- Coordinate evaluation of `complexEmbed`. -/
@[simp, grind =]
lemma complexEmbed_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    complexEmbed m x i = (x i : ℂ) :=
  rfl

/-- Complex quantum state embedding $\mathbb{R}^n \to \mathbb{C}^{n+1}$ obtained by composing
$E_\alpha$ with `complexEmbed (n + 1)`. -/
@[expose] noncomputable def quantumReverseMapProj {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin (n + 1)) :=
  complexEmbed (n + 1) (reverseMapProj α hα x)

/-- Every image of `quantumReverseMapProj` lies on the complex unit sphere
$\mathbb{S}_{\mathbb{C}^{n+1}}$. -/
theorem quantumReverseMapProj_mem_sphere {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    quantumReverseMapProj α hα x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, quantumReverseMapProj, (complexEmbed (n + 1)).norm_map,
    norm_reverseMapProj]

/-- Embedding of a classical vector $x \in \mathbb{R}^{2^m - 1}$ into the $m$-qubit state space
`QuantumInformation.QubitSpace m` as $|E_\alpha(x)\rangle = \sum_{i=0}^{2^m-1} E_\alpha(x)_i
|i\rangle$ (Section 4, Equation (2)). -/
@[expose] noncomputable def qubitReverseMapProj {m : ℕ} (_hm : 1 ≤ m) (α : WithBot ℝ)
    (hα : α < (1 : ℝ)) (x : EuclideanSpace ℝ (Fin (2 ^ m - 1))) :
    QuantumInformation.QubitSpace m :=
  have hdim : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_two_pow)
  let e : (Fin m → Bool) ≃ Fin ((2 ^ m - 1) + 1) :=
    (Fintype.equivFin (Fin m → Bool)).trans
      (finCongr (by simp [Fintype.card_bool, hdim]))
  WithLp.toLp 2 (fun b : Fin m → Bool ↦ (reverseMapProj α hα x (e b) : ℂ))

/-- Every state $|E_\alpha(x)\rangle$ produced by `qubitReverseMapProj` is a normalized quantum
state (`QuantumInformation.IsNormalizedState`). -/
theorem isNormalizedState_qubitReverseMapProj {m : ℕ} (hm : 1 ≤ m) (α : WithBot ℝ)
    (hα : α < (1 : ℝ)) (x : EuclideanSpace ℝ (Fin (2 ^ m - 1))) :
    QuantumInformation.IsNormalizedState (qubitReverseMapProj hm α hα x) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hdim : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_two_pow)
  let e : (Fin m → Bool) ≃ Fin ((2 ^ m - 1) + 1) :=
    (Fintype.equivFin (Fin m → Bool)).trans
      (finCongr (by simp [Fintype.card_bool, hdim]))
  have hsq : ‖qubitReverseMapProj hm α hα x‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ b : Fin m → Bool, ‖(reverseMapProj α hα x (e b) : ℂ)‖ ^ 2) =
        ∑ i : Fin ((2 ^ m - 1) + 1), (reverseMapProj α hα x i) ^ 2 := by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact e.sum_comp (fun i ↦ (reverseMapProj α hα x i) ^ 2)
    dsimp only [qubitReverseMapProj]
    rw [hsum, ← EuclideanSpace.real_norm_sq_eq, norm_reverseMapProj, one_pow]
  have hnonneg : 0 ≤ ‖qubitReverseMapProj hm α hα x‖ := norm_nonneg _
  nlinarith

end ComplexQuantumEmbedding

end Papers.arxiv_2407_19906
