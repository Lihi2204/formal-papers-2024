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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.WithBot

/-!
# Higher-Dimensional Map Projections and Bijective Domain-Range Restrictions

This module formalizes Sections 2 and 3 of Max Arnott et al., *Reverse Map Projections as
Equivariant Quantum Embeddings* (`arXiv:2407.19906v2`):

1. Coordinate decomposition of $\mathbb{R}^{n+1} = \mathrm{EuclideanSpace}\;\mathbb{R}\;
   (\mathrm{Fin}\;(n + 1))$ into its initial $n$ coordinates and last coordinate (`initCoords`,
   `lastCoord`, `snocVec`).
2. Hyperplane projections from $0$ and from a projection centre $p$: both the literal orthogonal
   affine projection (`orthoHyperplaneProjZero`, `orthoHyperplaneProj`) and the geometric central
   (perspective) projection (`centralHyperplaneProjZero`, `centralHyperplaneProj`) onto an affine
   hyperplane $W = \{x \in \mathcal{H} : \langle a, x \rangle = b\}$.
3. The parametric family of higher-dimensional map projections $P_\alpha : \mathbb{R}^{n+1} \to
   \mathbb{R}^n$ for $\alpha \in [-\infty, 1)$ (`mapProj`, `mapProjNegInftyCLM`), together with
   its explicit sphere formula (`mapProj_sphere_eq`) and the bijection
   $P_\alpha|_{S_\alpha}^{R_\alpha} : S_\alpha \to R_\alpha$ (`projDomain`, `projRange`,
   `mapProj_bijOn`).

## Main declarations

- `Papers.arxiv_2407_19906.initCoords`, `Papers.arxiv_2407_19906.lastCoord`,
  `Papers.arxiv_2407_19906.snocVec`: coordinate splitting and reconstruction on
  `EuclideanSpace ℝ (Fin (n + 1))`.
- `Papers.arxiv_2407_19906.orthoHyperplaneProjZero`,
  `Papers.arxiv_2407_19906.orthoHyperplaneProj`,
  `Papers.arxiv_2407_19906.centralHyperplaneProjZero`,
  `Papers.arxiv_2407_19906.centralHyperplaneProj`: orthogonal and central projections onto an
  affine hyperplane $W = \{x \in \mathcal{H} : \langle a, x \rangle = b\}$.
- `Papers.arxiv_2407_19906.mapProj`, `Papers.arxiv_2407_19906.mapProjNegInftyCLM`: the map
  projection $P_\alpha : \mathbb{R}^{n+1} \to \mathbb{R}^n$ for $\alpha \in [-\infty, 1)$ and the
  bounded linear orthogonal coordinate projection for $\alpha = -\infty$.
- `Papers.arxiv_2407_19906.mapProj_sphere_eq`: explicit coordinate formula
  $P_\alpha(x) = \frac{1 - \alpha}{x_n - \alpha}(x_0, \dots, x_{n-1})$ for $x \in
  \mathbb{S}_{\mathbb{R}^{n+1}}$ and $\alpha \in (-\infty, 1)$.
- `Papers.arxiv_2407_19906.projDomain`, `Papers.arxiv_2407_19906.projRange`,
  `Papers.arxiv_2407_19906.mapProj_bijOn`: the domain $S_\alpha \subseteq
  \mathbb{S}_{\mathbb{R}^{n+1}}$, codomain $R_\alpha \subseteq \mathbb{R}^n$, and proof that
  $P_\alpha|_{S_\alpha}^{R_\alpha}$ is a bijection for every $\alpha \in [-\infty, 1)$.

## Source correspondence

- `main.tex` (`arXiv:2407.19906v2`):
  - Section 2 (`main.tex:136-147`): `initCoords`, `lastCoord`, `snocVec`, `Metric.closedBall`,
    `Metric.sphere`.
  - Definition 3.1 (`main.tex:202-209`): `orthoHyperplaneProjZero`, `orthoHyperplaneProj`,
    `centralHyperplaneProjZero`, `centralHyperplaneProj`.
  - Definition 3.3 (`main.tex:218-221`): `mapProj`, `mapProjNegInftyCLM`.
  - Lemma 3.4 (`main.tex:228-234`): `mapProj_sphere_eq`.
  - Proposition 3.5 (`main.tex:279-293`): `projDomain`, `projRange`, `mapProj_bijOn`.

## Formalization Notes

- In Definition 3.1 (`main.tex:202-209`) and Definition 3.3 (`main.tex:218-221`), `main.tex`
  writes the orthogonal affine projection formula
  $P_0^W(x) = x - \frac{\langle a, x \rangle - b}{\|a\|^2} a$ and $P_p^W(x) = P_0^{W-p}(x) + p$
  and denotes $P_\alpha \in \mathscr{B}(\mathbb{R}^{n+1}; \mathbb{R}^n)$, whereas Lemma 3.4
  (`main.tex:228-234`) and Proposition 3.5 (`main.tex:279-293`) use the geometric central
  (perspective) projection from $(0, \dots, 0, \alpha)$ onto $\{x_n = 1\}$ (which is nonlinear
  and singular at $x_n = \alpha$ for finite $\alpha$). Both operators are formalized here; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_19906

open scoped InnerProductSpace

section Coordinates

/-- The first $n$ coordinates of a vector in $\mathbb{R}^{n+1}$. -/
@[expose] noncomputable def initCoords {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc)

/-- Definitional expansion of `initCoords`. -/
lemma initCoords_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    initCoords x = WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc) :=
  rfl

/-- Coordinate evaluation of `initCoords`. -/
@[simp, grind =]
lemma initCoords_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    initCoords x i = x i.castSucc :=
  rfl

/-- The final ($n$-th, $0$-indexed) coordinate of a vector in $\mathbb{R}^{n+1}$. -/
@[expose] def lastCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  x (Fin.last n)

/-- Definitional expansion of `lastCoord`. -/
lemma lastCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lastCoord x = x (Fin.last n) :=
  rfl

/-- Construct a vector in $\mathbb{R}^{n+1}$ from its initial $n$ coordinates $y \in \mathbb{R}^n$
and final coordinate $t \in \mathbb{R}$. -/
@[expose] noncomputable def snocVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ y i) t)

/-- Definitional expansion of `snocVec`. -/
lemma snocVec_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec y t = WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ y i) t) :=
  rfl

/-- Initial coordinates of `snocVec y t`. -/
@[simp, grind =]
lemma initCoords_snocVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    initCoords (snocVec y t) = y := by
  ext i
  simp [initCoords, snocVec]

/-- Last coordinate of `snocVec y t`. -/
@[simp, grind =]
lemma lastCoord_snocVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lastCoord (snocVec y t) = t := by
  simp [lastCoord, snocVec]

/-- Reconstruct any vector $x \in \mathbb{R}^{n+1}$ from `initCoords x` and `lastCoord x`. -/
@[simp]
lemma snocVec_initCoords_lastCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    snocVec (initCoords x) (lastCoord x) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocVec, lastCoord]
  · intro j
    simp [snocVec, initCoords]

/-- Extensionality on $\mathbb{R}^{n+1}$ via `initCoords` and `lastCoord`. -/
lemma eq_of_initCoords_eq_of_lastCoord_eq {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hinit : initCoords x = initCoords y) (hlast : lastCoord x = lastCoord y) : x = y := by
  rw [← snocVec_initCoords_lastCoord x, ← snocVec_initCoords_lastCoord y, hinit, hlast]

/-- Squared Euclidean norm decomposition $\|x\|^2 = \|\mathrm{initCoords}(x)\|^2 + x_n^2$. -/
lemma norm_sq_eq_initCoords_add_lastCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ‖initCoords x‖ ^ 2 + lastCoord x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [initCoords, lastCoord]

/-- Norm bound $\|\mathrm{initCoords}(x)\| \le \|x\|$. -/
lemma norm_initCoords_le {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖initCoords x‖ ≤ ‖x‖ := by
  have h : ‖initCoords x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_initCoords_add_lastCoord]
    nlinarith [sq_nonneg (lastCoord x)]
  nlinarith [norm_nonneg (initCoords x), norm_nonneg x]

/-- Squared Euclidean norm of `snocVec y t`. -/
@[simp]
lemma norm_sq_snocVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖snocVec y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_eq_initCoords_add_lastCoord, initCoords_snocVec, lastCoord_snocVec]

/-- Membership of `snocVec y t` in the unit sphere $\mathbb{S}_{\mathbb{R}^{n+1}}$. -/
lemma snocVec_mem_sphere_iff {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec y t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔ ‖y‖ ^ 2 + t ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hnonneg : 0 ≤ ‖snocVec y t‖ := norm_nonneg _
  constructor <;> intro h <;> nlinarith [norm_sq_snocVec y t]

end Coordinates

section HyperplaneProjection

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Literal orthogonal affine projection $P_0^W(x) = x - \frac{\langle a, x \rangle - b}{\|a\|^2} a$
onto the hyperplane $W = \{x \in \mathcal{H} : \langle a, x \rangle = b\}$ from Definition 3.1. -/
@[expose] noncomputable def orthoHyperplaneProjZero (a : H) (b : 𝕜) (x : H) : H :=
  x - ((inner 𝕜 a x - b) / (‖a‖ ^ 2 : 𝕜)) • a

/-- Definitional expansion of `orthoHyperplaneProjZero`. -/
lemma orthoHyperplaneProjZero_def (a : H) (b : 𝕜) (x : H) :
    orthoHyperplaneProjZero a b x = x - ((inner 𝕜 a x - b) / (‖a‖ ^ 2 : 𝕜)) • a :=
  rfl

/-- Literal shifted projection $P_p^W(x) = P_0^{W - p}(x) + p$ from Definition 3.1, where
$W - p = \{y \in \mathcal{H} : \langle a, y \rangle = b - \langle a, p \rangle\}$. -/
@[expose] noncomputable def orthoHyperplaneProj (a : H) (b : 𝕜) (p x : H) : H :=
  orthoHyperplaneProjZero a (b - inner 𝕜 a p) x + p

/-- Definitional expansion of `orthoHyperplaneProj`. -/
lemma orthoHyperplaneProj_def (a : H) (b : 𝕜) (p x : H) :
    orthoHyperplaneProj a b p x = orthoHyperplaneProjZero a (b - inner 𝕜 a p) x + p :=
  rfl

/-- For $a \ne 0$, `orthoHyperplaneProjZero a b x` lies on the hyperplane
$\langle a, y \rangle = b$. -/
lemma inner_orthoHyperplaneProjZero {a : H} (ha : a ≠ 0) (b : 𝕜) (x : H) :
    inner 𝕜 a (orthoHyperplaneProjZero a b x) = b := by
  have hnorm1 : (‖a‖ : 𝕜) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr ha
  simp only [orthoHyperplaneProjZero, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  field_simp [hnorm1]
  ring

/-- For $a \ne 0$, `orthoHyperplaneProj a b p x` lies on the hyperplane
$\langle a, y \rangle = b$. -/
lemma inner_orthoHyperplaneProj {a : H} (ha : a ≠ 0) (b : 𝕜) (p x : H) :
    inner 𝕜 a (orthoHyperplaneProj a b p x) = b := by
  simp only [orthoHyperplaneProj, inner_add_right, inner_orthoHyperplaneProjZero ha]
  ring

/-- Central (perspective) projection from $0$ onto the affine hyperplane
$W = \{x \in \mathcal{H} : \langle a, x \rangle = b\}$:
$x \mapsto \frac{b}{\langle a, x \rangle} x$. -/
@[expose] noncomputable def centralHyperplaneProjZero (a : H) (b : 𝕜) (x : H) : H :=
  (b / inner 𝕜 a x) • x

/-- Definitional expansion of `centralHyperplaneProjZero`. -/
lemma centralHyperplaneProjZero_def (a : H) (b : 𝕜) (x : H) :
    centralHyperplaneProjZero a b x = (b / inner 𝕜 a x) • x :=
  rfl

/-- Central (perspective) projection from $p \in \mathcal{H}$ onto the affine hyperplane
$W = \{x \in \mathcal{H} : \langle a, x \rangle = b\}$:
$x \mapsto P_{0,\mathrm{central}}^{W - p}(x - p) + p = p + \frac{b - \langle a, p \rangle}
{\langle a, x - p \rangle}(x - p)$. -/
@[expose] noncomputable def centralHyperplaneProj (a : H) (b : 𝕜) (p x : H) : H :=
  centralHyperplaneProjZero a (b - inner 𝕜 a p) (x - p) + p

/-- Definitional expansion of `centralHyperplaneProj`. -/
lemma centralHyperplaneProj_def (a : H) (b : 𝕜) (p x : H) :
    centralHyperplaneProj a b p x =
      centralHyperplaneProjZero a (b - inner 𝕜 a p) (x - p) + p :=
  rfl

/-- Whenever $\langle a, x - p \rangle \ne 0$, `centralHyperplaneProj a b p x` lies on the
hyperplane $W = \{y \in \mathcal{H} : \langle a, y \rangle = b\}$. -/
lemma inner_centralHyperplaneProj {a : H} (b : 𝕜) (p x : H) (hx : inner 𝕜 a (x - p) ≠ 0) :
    inner 𝕜 a (centralHyperplaneProj a b p x) = b := by
  simp only [centralHyperplaneProj, centralHyperplaneProjZero, inner_add_right, inner_smul_right]
  field_simp [hx]
  ring

/-- `centralHyperplaneProj a b p x` is the unique point of the form $p + t(x - p)$ lying on
$W = \{y \in \mathcal{H} : \langle a, y \rangle = b\}$ whenever $\langle a, x - p \rangle \ne 0$. -/
lemma centralHyperplaneProj_unique {a : H} (b : 𝕜) (p x : H) (hx : inner 𝕜 a (x - p) ≠ 0) (t : 𝕜)
    (ht : inner 𝕜 a (p + t • (x - p)) = b) :
    p + t • (x - p) = centralHyperplaneProj a b p x := by
  have hinner : inner 𝕜 a p + t * inner 𝕜 a (x - p) = b := by
    simpa [inner_add_right, inner_smul_right] using ht
  have ht_eq : t = (b - inner 𝕜 a p) / inner 𝕜 a (x - p) := by
    rw [eq_div_iff hx]
    linear_combination hinner
  rw [ht_eq, centralHyperplaneProj, centralHyperplaneProjZero, add_comm]

end HyperplaneProjection

section MapProj

/-- The bounded linear projection $P_{-\infty} \in \mathscr{B}(\mathbb{R}^{n+1}; \mathbb{R}^n)$
dropping the final coordinate, from Definition 3.3. -/
@[expose] noncomputable def mapProjNegInftyCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := initCoords
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact norm_initCoords_le x)

/-- Evaluation of `mapProjNegInftyCLM`. -/
@[simp]
lemma mapProjNegInftyCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    mapProjNegInftyCLM n x = initCoords x :=
  rfl

/-- Higher-dimensional map projection $P_\alpha : \mathbb{R}^{n+1} \to \mathbb{R}^n$ for
$\alpha \in [-\infty, 1)$ (`WithBot ℝ` with $\alpha < 1$), from Definition 3.3 (formalizing the
geometric central projection required by Lemma 3.4 and Proposition 3.5; see
`README.md#formalization-notes`). -/
@[expose] noncomputable def mapProj {n : ℕ} (α : WithBot ℝ) (_hα : α < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  match α with
  | ⊥ => initCoords x
  | (r : ℝ) => ((1 - r) / (lastCoord x - r)) • initCoords x

/-- Evaluation of `mapProj` at $\alpha = -\infty$ (`⊥`). -/
@[simp]
lemma mapProj_negInfty {n : ℕ} (hα : (⊥ : WithBot ℝ) < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    mapProj ⊥ hα x = initCoords x :=
  rfl

/-- Evaluation of `mapProj` at a finite parameter $\alpha = (r : \mathbb{R}) < 1$. -/
@[simp]
lemma mapProj_coe {n : ℕ} (r : ℝ) (hα : ((r : ℝ) : WithBot ℝ) < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    mapProj (r : WithBot ℝ) hα x = ((1 - r) / (lastCoord x - r)) • initCoords x :=
  rfl

/-- Agreement between `mapProj` at finite $r < 1$ and the geometric central projection from
$p = (0, \dots, 0, r)$ onto $W = \{z \in \mathbb{R}^{n+1} : z_n = 1\}$. -/
lemma mapProj_coe_eq_initCoords_centralHyperplaneProj {n : ℕ} (r : ℝ)
    (hα : ((r : ℝ) : WithBot ℝ) < (1 : ℝ)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    mapProj (r : WithBot ℝ) hα x =
      initCoords (centralHyperplaneProj (𝕜 := ℝ) (EuclideanSpace.single (Fin.last n) 1) 1
        (EuclideanSpace.single (Fin.last n) r) x) := by
  ext i
  have h1 : inner ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (EuclideanSpace.single (Fin.last n) r) = r := by
    simp [EuclideanSpace.single, PiLp.inner_apply]
  have h2 : inner ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      (x - EuclideanSpace.single (Fin.last n) r) = lastCoord x - r := by
    simp [EuclideanSpace.single, PiLp.inner_apply, lastCoord]
  simp [mapProj, centralHyperplaneProj, centralHyperplaneProjZero, h1, h2, initCoords]

/-- The literal orthogonal formula of Definition 3.1/3.3 with $a = e_n$, $b = 1$, and
$p = (0, \dots, 0, r)$ drops the last coordinate identically, independently of $r$ and $x_n$. -/
lemma initCoords_orthoHyperplaneProj {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    initCoords (orthoHyperplaneProj (𝕜 := ℝ) (EuclideanSpace.single (Fin.last n) 1) 1
      (EuclideanSpace.single (Fin.last n) r) x) = initCoords x := by
  ext i
  simp [orthoHyperplaneProj_def, orthoHyperplaneProjZero_def, EuclideanSpace.single, initCoords,
    Fin.castSucc_ne_last]

/-- Lemma 3.4: concrete coordinate formula for $P_\alpha(x)$ on
the unit sphere $\mathbb{S}_{\mathbb{R}^{n+1}}$ for $\alpha \in (-\infty, 1)$. -/
theorem mapProj_sphere_eq {n : ℕ} (r : ℝ) (hα : ((r : ℝ) : WithBot ℝ) < (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin (n + 1)))
    (_hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mapProj (r : WithBot ℝ) hα x = ((1 - r) / (lastCoord x - r)) • initCoords x :=
  mapProj_coe r hα x

end MapProj

section DomainRangeBijection

/-- The domain $S_\alpha \subseteq \mathbb{S}_{\mathbb{R}^{n+1}}$ of the restricted map projection
from Proposition 3.5. -/
@[expose] noncomputable def projDomain (n : ℕ) (α : WithBot ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  match α with
  | ⊥ => {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | 0 ≤ lastCoord x}
  | (r : ℝ) =>
      if -1 ≤ r then
        {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | r < lastCoord x}
      else
        {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | 1 / r ≤ lastCoord x}

/-- The codomain $R_\alpha \subseteq \mathbb{R}^n$ of the restricted map projection from
Proposition 3.5. -/
@[expose] noncomputable def projRange (n : ℕ) (α : WithBot ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  match α with
  | ⊥ => Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  | (r : ℝ) =>
      if -1 ≤ r then
        Set.univ
      else
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((r - 1) / (r + 1)))

/-- Membership in `projDomain` for $\alpha = -\infty$. -/
@[simp]
lemma mem_projDomain_negInfty {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ projDomain n ⊥ ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧ 0 ≤ lastCoord x :=
  Iff.rfl

/-- Membership in `projDomain` for $\alpha = r \in [-1, 1)$. -/
lemma mem_projDomain_of_neg_one_le {n : ℕ} {r : ℝ} (hr : -1 ≤ r)
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ projDomain n (r : WithBot ℝ) ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧ r < lastCoord x := by
  simp [projDomain, hr]

/-- Membership in `projDomain` for $\alpha = r < -1$. -/
lemma mem_projDomain_of_lt_neg_one {n : ℕ} {r : ℝ} (hr : r < -1)
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ projDomain n (r : WithBot ℝ) ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧ 1 / r ≤ lastCoord x := by
  simp [projDomain, not_le.mpr hr]

/-- Membership in `projRange` for $\alpha = -\infty$. -/
@[simp]
lemma mem_projRange_negInfty {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ projRange n ⊥ ↔ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Iff.rfl

/-- Membership in `projRange` for $\alpha = r \in [-1, 1)$. -/
lemma mem_projRange_of_neg_one_le {n : ℕ} {r : ℝ} (hr : -1 ≤ r)
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ projRange n (r : WithBot ℝ) := by
  simp [projRange, hr]

/-- Membership in `projRange` for $\alpha = r < -1$. -/
lemma mem_projRange_of_lt_neg_one {n : ℕ} {r : ℝ} (hr : r < -1)
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ projRange n (r : WithBot ℝ) ↔
      y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((r - 1) / (r + 1))) := by
  simp [projRange, not_le.mpr hr]

/-- Every point $x \in S_\alpha$ satisfies $x_n > r$ when $\alpha = (r : \mathbb{R}) < 1$. -/
lemma lastCoord_gt_of_mem_projDomain {n : ℕ} {r : ℝ} (hr1 : r < 1)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ projDomain n (r : WithBot ℝ)) :
    r < lastCoord x := by
  by_cases hr : -1 ≤ r
  · exact ((mem_projDomain_of_neg_one_le hr).mp hx).2
  · push Not at hr
    have h1 : 1 / r ≤ lastCoord x := ((mem_projDomain_of_lt_neg_one hr).mp hx).2
    have hr0 : r < 0 := by linarith
    have h1r : r < 1 / r := by
      rw [lt_div_iff_of_neg hr0]
      nlinarith
    linarith

/-- Quadratic discriminant identity for the radial sphere-line intersection equation
$(s^2 + (1-r)^2) t^2 - 2 r s^2 t + (s^2 r^2 - (1-r)^2) = 0$. -/
private lemma quad_discriminant_eq (r s : ℝ) :
    (-2 * r * s ^ 2) ^ 2 - 4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2) =
      4 * (1 - r) ^ 2 * ((1 - r) ^ 2 + (1 - r ^ 2) * s ^ 2) := by
  ring

/-- Nonnegativity of the quadratic discriminant for $r < 1$ and $y \in R_r$. -/
private lemma quad_discriminant_nonneg {n : ℕ} {r : ℝ} (hr1 : r < 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ projRange n (r : WithBot ℝ)) :
    0 ≤ (-2 * r * ‖y‖ ^ 2) ^ 2 -
      4 * (‖y‖ ^ 2 + (1 - r) ^ 2) * (‖y‖ ^ 2 * r ^ 2 - (1 - r) ^ 2) := by
  rw [quad_discriminant_eq]
  have h1r : 0 ≤ 4 * (1 - r) ^ 2 := by positivity
  refine mul_nonneg h1r ?_
  by_cases hr : -1 ≤ r
  · have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hs : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hr
    have hyb : ‖y‖ ≤ Real.sqrt ((r - 1) / (r + 1)) := by
      simpa [mem_closedBall_zero_iff] using (mem_projRange_of_lt_neg_one hr).mp hy
    have hpos : 0 ≤ (r - 1) / (r + 1) := div_nonneg_of_nonpos (by linarith) (by linarith)
    have hsq : ‖y‖ ^ 2 ≤ (r - 1) / (r + 1) := by
      calc
        ‖y‖ ^ 2 ≤ Real.sqrt ((r - 1) / (r + 1)) ^ 2 := by gcongr
        _ = (r - 1) / (r + 1) := Real.sq_sqrt hpos
    have h1r2 : 1 - r ^ 2 < 0 := by nlinarith
    have hmul : (1 - r ^ 2) * ((r - 1) / (r + 1)) ≤ (1 - r ^ 2) * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonpos_left hsq (le_of_lt h1r2)
    have hrp1 : r + 1 ≠ 0 := by linarith
    have hid : (1 - r ^ 2) * ((r - 1) / (r + 1)) = -(1 - r) ^ 2 := by
      field_simp [hrp1]
      ring
    linarith

/-- Explicit positive-branch last coordinate $t_+(r, \|y\|)$ for the inverse of $P_r$. -/
noncomputable def inverseLastCoordReal (r s : ℝ) : ℝ :=
  let A := s ^ 2 + (1 - r) ^ 2
  let B := -2 * r * s ^ 2
  let C := s ^ 2 * r ^ 2 - (1 - r) ^ 2
  (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)

/-- Definitional expansion of `inverseLastCoordReal`. -/
lemma inverseLastCoordReal_def (r s : ℝ) :
    inverseLastCoordReal r s =
      (2 * r * s ^ 2 + Real.sqrt ((-2 * r * s ^ 2) ^ 2 -
        4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2))) /
        (2 * (s ^ 2 + (1 - r) ^ 2)) := by
  simp [inverseLastCoordReal]

/-- The quadratic equation satisfied by `inverseLastCoordReal r s`. -/
private lemma inverseLastCoordReal_quad {r s : ℝ} (hr1 : r < 1)
    (hdisc : 0 ≤ (-2 * r * s ^ 2) ^ 2 -
      4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2)) :
    let t := inverseLastCoordReal r s
    (s ^ 2 + (1 - r) ^ 2) * t ^ 2 + (-2 * r * s ^ 2) * t + (s ^ 2 * r ^ 2 - (1 - r) ^ 2) = 0 := by
  dsimp only [inverseLastCoordReal]
  have hA : 0 < s ^ 2 + (1 - r) ^ 2 := by
    have : 0 < (1 - r) ^ 2 := pow_pos (sub_pos.mpr hr1) 2
    positivity
  have h2A : 2 * (s ^ 2 + (1 - r) ^ 2) ≠ 0 := by positivity
  have hmul : 2 * (s ^ 2 + (1 - r) ^ 2) *
      ((-(-2 * r * s ^ 2) + Real.sqrt ((-2 * r * s ^ 2) ^ 2 -
        4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2))) /
        (2 * (s ^ 2 + (1 - r) ^ 2))) + (-2 * r * s ^ 2) =
      Real.sqrt ((-2 * r * s ^ 2) ^ 2 -
        4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2)) := by
    rw [mul_div_cancel₀ _ h2A]
    ring
  have hsq := congrArg (· ^ 2) hmul
  rw [Real.sq_sqrt hdisc] at hsq
  have hzero : 4 * (s ^ 2 + (1 - r) ^ 2) *
      ((s ^ 2 + (1 - r) ^ 2) * ((-(-2 * r * s ^ 2) + Real.sqrt ((-2 * r * s ^ 2) ^ 2 -
        4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2))) /
        (2 * (s ^ 2 + (1 - r) ^ 2))) ^ 2 +
      (-2 * r * s ^ 2) * ((-(-2 * r * s ^ 2) + Real.sqrt ((-2 * r * s ^ 2) ^ 2 -
        4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2))) /
        (2 * (s ^ 2 + (1 - r) ^ 2))) +
      (s ^ 2 * r ^ 2 - (1 - r) ^ 2)) = 0 := by
    linear_combination hsq
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

/-- Sphere normalization identity corresponding to the quadratic root equation. -/
private lemma inverseLastCoordReal_sphere_eq {r s : ℝ} (hr1 : r < 1)
    (hdisc : 0 ≤ (-2 * r * s ^ 2) ^ 2 -
      4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2)) :
    let t := inverseLastCoordReal r s
    ((t - r) / (1 - r)) ^ 2 * s ^ 2 + t ^ 2 = 1 := by
  have hquad := inverseLastCoordReal_quad hr1 hdisc
  dsimp only at hquad ⊢
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  field_simp [h1r]
  linear_combination hquad

/-- When $r \in [-1, 1)$, `inverseLastCoordReal r s > r`. -/
private lemma inverseLastCoordReal_gt_of_neg_one_le {r s : ℝ} (hr : -1 ≤ r) (hr1 : r < 1) :
    r < inverseLastCoordReal r s := by
  dsimp only [inverseLastCoordReal]
  have hA : 0 < s ^ 2 + (1 - r) ^ 2 := by
    have : 0 < (1 - r) ^ 2 := pow_pos (sub_pos.mpr hr1) 2
    positivity
  rw [lt_div_iff₀ (by positivity)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsqrt_ge : 2 * (1 - r) ^ 2 ≤ Real.sqrt ((-2 * r * s ^ 2) ^ 2 -
      4 * (s ^ 2 + (1 - r) ^ 2) * (s ^ 2 * r ^ 2 - (1 - r) ^ 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [quad_discriminant_eq]
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hnonneg : 0 ≤ 4 * (1 - r) ^ 2 * (1 - r ^ 2) * s ^ 2 := by positivity
    linarith [show 4 * (1 - r) ^ 2 * ((1 - r) ^ 2 + (1 - r ^ 2) * s ^ 2) =
        (2 * (1 - r) ^ 2) ^ 2 + 4 * (1 - r) ^ 2 * (1 - r ^ 2) * s ^ 2 by ring]
  have hcube : 0 < 2 * (1 - r) ^ 3 := by positivity
  linarith [show r * (2 * (s ^ 2 + (1 - r) ^ 2)) - -(-2 * r * s ^ 2) =
      2 * (1 - r) ^ 2 - 2 * (1 - r) ^ 3 by ring]

/-- When $r < -1$ and $y \in R_r$, `inverseLastCoordReal r ‖y‖ ≥ 1 / r`. -/
private lemma inverseLastCoordReal_ge_inv_of_lt_neg_one {n : ℕ} {r : ℝ} (hr : r < -1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ projRange n (r : WithBot ℝ)) :
    1 / r ≤ inverseLastCoordReal r ‖y‖ := by
  dsimp only [inverseLastCoordReal]
  have hr1 : r < 1 := by linarith
  have hA : 0 < ‖y‖ ^ 2 + (1 - r) ^ 2 := by
    have : 0 < (1 - r) ^ 2 := pow_pos (sub_pos.mpr hr1) 2
    positivity
  rw [le_div_iff₀ (by positivity)]
  have hyb : ‖y‖ ≤ Real.sqrt ((r - 1) / (r + 1)) := by
    simpa [mem_closedBall_zero_iff] using (mem_projRange_of_lt_neg_one hr).mp hy
  have hpos : 0 ≤ (r - 1) / (r + 1) := div_nonneg_of_nonpos (by linarith) (by linarith)
  have hsq : ‖y‖ ^ 2 ≤ (r - 1) / (r + 1) := by
    calc
      ‖y‖ ^ 2 ≤ Real.sqrt ((r - 1) / (r + 1)) ^ 2 := by gcongr
      _ = (r - 1) / (r + 1) := Real.sq_sqrt hpos
  have hrp1 : r + 1 < 0 := by linarith
  have hbound : (r ^ 2 - 1) * ‖y‖ ^ 2 ≤ (1 - r) ^ 2 := by
    have h1 : (r ^ 2 - 1) * ‖y‖ ^ 2 ≤ (r ^ 2 - 1) * ((r - 1) / (r + 1)) :=
      mul_le_mul_of_nonneg_left hsq (by nlinarith)
    have h2 : (r ^ 2 - 1) * ((r - 1) / (r + 1)) = (1 - r) ^ 2 := by
      have : r + 1 ≠ 0 := ne_of_lt hrp1
      field_simp [this]
      ring
    linarith
  have hsqrt : 0 ≤ Real.sqrt ((-2 * r * ‖y‖ ^ 2) ^ 2 -
      4 * (‖y‖ ^ 2 + (1 - r) ^ 2) * (‖y‖ ^ 2 * r ^ 2 - (1 - r) ^ 2)) :=
    Real.sqrt_nonneg _
  have hmid : 1 / r * (2 * (‖y‖ ^ 2 + (1 - r) ^ 2)) ≤ 2 * r * ‖y‖ ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff_of_neg (by linarith)]
    nlinarith
  linarith

/-- Uniqueness of the root $t \in S_r$ solving $(s^2 + (1-r)^2) t^2 - 2 r s^2 t +
(s^2 r^2 - (1-r)^2) = 0$. -/
private lemma eq_inverseLastCoordReal_of_quad {r s t : ℝ} (hr1 : r < 1)
    (ht_cond : if -1 ≤ r then r < t else 1 / r ≤ t)
    (hquad : (s ^ 2 + (1 - r) ^ 2) * t ^ 2 + (-2 * r * s ^ 2) * t +
      (s ^ 2 * r ^ 2 - (1 - r) ^ 2) = 0) :
    t = inverseLastCoordReal r s := by
  dsimp only [inverseLastCoordReal]
  set A := s ^ 2 + (1 - r) ^ 2
  set B := -2 * r * s ^ 2
  set C := s ^ 2 * r ^ 2 - (1 - r) ^ 2
  set u := 2 * A * t + B
  set u0 := 2 * A * (1 / r) + B
  have hA : 0 < A := by
    dsimp only [A]
    have : 0 < (1 - r) ^ 2 := pow_pos (sub_pos.mpr hr1) 2
    positivity
  have hcomp : u ^ 2 = B ^ 2 - 4 * A * C := by
    dsimp only [u, A, B, C]
    linear_combination 4 * (s ^ 2 + (1 - r) ^ 2) * hquad
  have hnonneg : 0 ≤ u := by
    by_cases hr : -1 ≤ r
    · simp only [hr, ↓reduceIte] at ht_cond
      by_contra hlt
      push Not at hlt
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hsq_ge : (2 * (1 - r) ^ 2) ^ 2 ≤ u ^ 2 := by
        rw [hcomp]
        dsimp only [A, B, C]
        rw [quad_discriminant_eq]
        have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
        have hextra : 0 ≤ 4 * (1 - r) ^ 2 * (1 - r ^ 2) * s ^ 2 := by positivity
        linarith [show 4 * (1 - r) ^ 2 * ((1 - r) ^ 2 + (1 - r ^ 2) * s ^ 2) =
            (2 * (1 - r) ^ 2) ^ 2 + 4 * (1 - r) ^ 2 * (1 - r ^ 2) * s ^ 2 by ring]
      have hle_neg : u ≤ -2 * (1 - r) ^ 2 := by nlinarith [pow_pos h1r 2]
      have hpos_tr : 0 < 2 * A * (t - r) := by nlinarith
      have h1pr : 0 ≤ 1 + r := by linarith
      have hnonneg_r : 0 ≤ 2 * (1 + r) * (1 - r) ^ 2 := by positivity
      have hdiff : 2 * A * (t - r) = u - 2 * r * (1 - r) ^ 2 := by
        dsimp only [u, A, B]
        ring
      linarith
    · simp only [hr, ↓reduceIte] at ht_cond
      push Not at hr
      by_contra hlt
      push Not at hlt
      have hr0 : r ≠ 0 := by linarith
      have h2 : (r ^ 2 - 1) * s ^ 2 ≤ (1 - r) ^ 2 := by
        have hpos_disc : 0 ≤ B ^ 2 - 4 * A * C := by
          rw [← hcomp]
          exact sq_nonneg u
        dsimp only [A, B, C] at hpos_disc
        rw [quad_discriminant_eq] at hpos_disc
        have h4 : 0 < 4 * (1 - r) ^ 2 := by positivity
        have h3 := nonneg_of_mul_nonneg_right hpos_disc h4
        linarith
      have hu0_mul : u0 * r = 2 * ((1 - r) ^ 2 - (r ^ 2 - 1) * s ^ 2) := by
        dsimp only [u0, A, B]
        field_simp [hr0]
        ring
      have hu0_nonpos : u0 ≤ 0 := by nlinarith
      have hu0_le_u : u0 ≤ u := by
        have : u - u0 = 2 * A * (t - 1 / r) := by
          dsimp only [u, u0, A, B]
          ring
        nlinarith
      have hu0_sq : u0 ^ 2 ≤ B ^ 2 - 4 * A * C := by
        have hid : u0 ^ 2 - (B ^ 2 - 4 * A * C) =
            4 * A * (r ^ 2 - 1) / r ^ 2 * ((r ^ 2 - 1) * s ^ 2 - (1 - r) ^ 2) := by
          dsimp only [u0, A, B, C]
          field_simp [hr0]
          ring
        have hr2 : 0 < r ^ 2 - 1 := by nlinarith
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
        have hcoeff : 0 ≤ 4 * A * (r ^ 2 - 1) / r ^ 2 := by positivity
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos hcoeff (sub_nonpos.mpr h2)
        linarith
      by_cases hlt' : u0 < u
      · have hsum_neg : u0 + u < 0 := by linarith
        have hprod := mul_pos_of_neg_of_neg (sub_neg.mpr hlt') hsum_neg
        have hsq_lt : u ^ 2 < u0 ^ 2 := by nlinarith
        linarith
      · have heq : u0 = u := le_antisymm hu0_le_u (not_lt.mp hlt')
        have ht_inv : t = 1 / r := by
          have hdiff : 2 * A * (t - 1 / r) = 0 := by
            have : u - u0 = 2 * A * (t - 1 / r) := by
              dsimp only [u, u0, A, B]
              ring
            linarith
          have h2A : 2 * A ≠ 0 := by positivity
          linarith [(mul_eq_zero.mp hdiff).resolve_left h2A]
        have hquad_r : (1 - r) ^ 2 - (r ^ 2 - 1) * s ^ 2 = 0 := by
          have hq := hquad
          rw [ht_inv] at hq
          have hmul : r ^ 2 * (A * (1 / r) ^ 2 + B * (1 / r) + C) = 0 := by rw [hq, mul_zero]
          have hid : r ^ 2 * (A * (1 / r) ^ 2 + B * (1 / r) + C) =
              (r ^ 2 - 1) * ((r ^ 2 - 1) * s ^ 2 - (1 - r) ^ 2) := by
            dsimp only [A, B, C]
            field_simp [hr0]
            ring
          rw [hid] at hmul
          have hr2 : r ^ 2 - 1 ≠ 0 := by nlinarith
          linarith [(mul_eq_zero.mp hmul).resolve_left hr2]
        have hu0_zero : u0 = 0 := by
          have : u0 * r = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hr0
        linarith
  have hsqrt : Real.sqrt (B ^ 2 - 4 * A * C) = u := by
    rw [← hcomp, Real.sqrt_sq hnonneg]
  change t = (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
  rw [hsqrt, eq_div_iff (by positivity)]
  dsimp only [u]
  ring

/-- Explicit inverse of $P_\alpha|_{S_\alpha}^{R_\alpha}$ on $R_\alpha$ for
$\alpha \in [-\infty, 1)$. -/
@[expose] noncomputable def mapProjSectionInv {n : ℕ} (α : WithBot ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  match α with
  | ⊥ => snocVec y (Real.sqrt (1 - ‖y‖ ^ 2))
  | (r : ℝ) =>
      let t := inverseLastCoordReal r ‖y‖
      snocVec (((t - r) / (1 - r)) • y) t

/-- Evaluation of `mapProjSectionInv` at $\alpha = -\infty$ (`⊥`). -/
@[simp]
lemma mapProjSectionInv_negInfty {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    mapProjSectionInv ⊥ y = snocVec y (Real.sqrt (1 - ‖y‖ ^ 2)) :=
  rfl

/-- Evaluation of `mapProjSectionInv` at finite $\alpha = (r : \mathbb{R})$. -/
@[simp]
lemma mapProjSectionInv_coe {n : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    mapProjSectionInv (r : WithBot ℝ) y =
      let t := inverseLastCoordReal r ‖y‖
      snocVec (((t - r) / (1 - r)) • y) t :=
  rfl

/-- `mapProjSectionInv α y` belongs to $S_\alpha$ whenever $y \in R_\alpha$. -/
lemma mapProjSectionInv_mem_projDomain {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ projRange n α) :
    mapProjSectionInv α y ∈ projDomain n α := by
  cases α with
  | bot =>
    have hyb : ‖y‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hy
    have h1y : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rw [mem_projDomain_negInfty]
    refine ⟨?_, ?_⟩
    · dsimp only [mapProjSectionInv]
      rw [snocVec_mem_sphere_iff, Real.sq_sqrt h1y]
      ring
    · simp [mapProjSectionInv, Real.sqrt_nonneg]
  | coe r =>
    have hr1 : r < 1 := WithBot.coe_lt_coe.mp hα
    have hdisc := quad_discriminant_nonneg hr1 hy
    have hsphere : mapProjSectionInv (r : WithBot ℝ) y ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      dsimp only [mapProjSectionInv]
      rw [snocVec_mem_sphere_iff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact inverseLastCoordReal_sphere_eq hr1 hdisc
    by_cases hr : -1 ≤ r
    · rw [mem_projDomain_of_neg_one_le hr]
      refine ⟨hsphere, ?_⟩
      simpa [mapProjSectionInv] using inverseLastCoordReal_gt_of_neg_one_le hr hr1
    · push Not at hr
      rw [mem_projDomain_of_lt_neg_one hr]
      refine ⟨hsphere, ?_⟩
      simpa [mapProjSectionInv] using inverseLastCoordReal_ge_inv_of_lt_neg_one hr hy

/-- Right-inverse identity $P_\alpha(\mathrm{mapProjSectionInv}_\alpha(y)) = y$ for
$y \in R_\alpha$. -/
lemma mapProj_mapProjSectionInv {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ projRange n α) :
    mapProj α hα (mapProjSectionInv α y) = y := by
  cases α with
  | bot =>
    simp [mapProj, mapProjSectionInv]
  | coe r =>
    have hr1 : r < 1 := WithBot.coe_lt_coe.mp hα
    have hxdom := mapProjSectionInv_mem_projDomain (r : WithBot ℝ) hα hy
    have htr : r < lastCoord (mapProjSectionInv (r : WithBot ℝ) y) :=
      lastCoord_gt_of_mem_projDomain hr1 hxdom
    have htr_ne : inverseLastCoordReal r ‖y‖ - r ≠ 0 := by
      simpa [mapProjSectionInv] using sub_ne_zero.mpr (ne_of_gt htr)
    have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
    simp only [mapProj_coe, mapProjSectionInv, lastCoord_snocVec, initCoords_snocVec, smul_smul]
    have hcoeff : (1 - r) / (inverseLastCoordReal r ‖y‖ - r) *
        ((inverseLastCoordReal r ‖y‖ - r) / (1 - r)) = 1 := by
      field_simp [htr_ne, h1r_ne]
    rw [hcoeff, one_smul]

/-- Left-inverse identity $\mathrm{mapProjSectionInv}_\alpha(P_\alpha(x)) = x$ for
$x \in S_\alpha$. -/
lemma mapProjSectionInv_mapProj {n : ℕ} (α : WithBot ℝ) (hα : α < (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ projDomain n α) :
    mapProjSectionInv α (mapProj α hα x) = x := by
  cases α with
  | bot =>
    rcases (mem_projDomain_negInfty.mp hx) with ⟨hsph, hlast⟩
    have hnorm : ‖initCoords x‖ ^ 2 + lastCoord x ^ 2 = 1 := by
      rw [← norm_sq_eq_initCoords_add_lastCoord, mem_sphere_zero_iff_norm.mp hsph, one_pow]
    have hsqrt : Real.sqrt (1 - ‖initCoords x‖ ^ 2) = lastCoord x := by
      have : 1 - ‖initCoords x‖ ^ 2 = lastCoord x ^ 2 := by linarith
      rw [this, Real.sqrt_sq hlast]
    simp [mapProj, mapProjSectionInv, hsqrt]
  | coe r =>
    have hr1 : r < 1 := WithBot.coe_lt_coe.mp hα
    have hxsph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      by_cases hr : -1 ≤ r
      · exact ((mem_projDomain_of_neg_one_le hr).mp hx).1
      · exact ((mem_projDomain_of_lt_neg_one (not_le.mp hr)).mp hx).1
    have htr : r < lastCoord x := lastCoord_gt_of_mem_projDomain hr1 hx
    have htr_ne : lastCoord x - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt htr)
    have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
    have hnorm : ‖initCoords x‖ ^ 2 + lastCoord x ^ 2 = 1 := by
      rw [← norm_sq_eq_initCoords_add_lastCoord, mem_sphere_zero_iff_norm.mp hxsph, one_pow]
    set y := mapProj (r : WithBot ℝ) hα x
    have hy_norm_sq : ‖y‖ ^ 2 = ((1 - r) / (lastCoord x - r)) ^ 2 * ‖initCoords x‖ ^ 2 := by
      simp [y, mapProj_coe, norm_smul, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
    have hquad_mul : (lastCoord x - r) ^ 2 *
        ((‖y‖ ^ 2 + (1 - r) ^ 2) * lastCoord x ^ 2 + (-2 * r * ‖y‖ ^ 2) * lastCoord x +
          (‖y‖ ^ 2 * r ^ 2 - (1 - r) ^ 2)) = 0 := by
      have hcancel : (lastCoord x - r) ^ 2 * ‖y‖ ^ 2 = (1 - r) ^ 2 * ‖initCoords x‖ ^ 2 := by
        rw [hy_norm_sq]
        field_simp [htr_ne]
      calc
        (lastCoord x - r) ^ 2 *
            ((‖y‖ ^ 2 + (1 - r) ^ 2) * lastCoord x ^ 2 + (-2 * r * ‖y‖ ^ 2) * lastCoord x +
              (‖y‖ ^ 2 * r ^ 2 - (1 - r) ^ 2))
          = ((lastCoord x - r) ^ 2 * ‖y‖ ^ 2) * (lastCoord x - r) ^ 2 +
              (1 - r) ^ 2 * (lastCoord x - r) ^ 2 * (lastCoord x ^ 2 - 1) := by ring
        _ = ((1 - r) ^ 2 * ‖initCoords x‖ ^ 2) * (lastCoord x - r) ^ 2 +
              (1 - r) ^ 2 * (lastCoord x - r) ^ 2 * (lastCoord x ^ 2 - 1) := by rw [hcancel]
        _ = (1 - r) ^ 2 * (lastCoord x - r) ^ 2 * (‖initCoords x‖ ^ 2 + lastCoord x ^ 2 - 1) := by
              ring
        _ = 0 := by linear_combination (1 - r) ^ 2 * (lastCoord x - r) ^ 2 * hnorm
    have hquad : (‖y‖ ^ 2 + (1 - r) ^ 2) * lastCoord x ^ 2 + (-2 * r * ‖y‖ ^ 2) * lastCoord x +
        (‖y‖ ^ 2 * r ^ 2 - (1 - r) ^ 2) = 0 :=
      (mul_eq_zero.mp hquad_mul).resolve_left (pow_ne_zero 2 htr_ne)
    have ht_cond : if -1 ≤ r then r < lastCoord x else 1 / r ≤ lastCoord x := by
      by_cases hr : -1 ≤ r
      · simp [hr, htr]
      · simp only [hr, ↓reduceIte]
        exact ((mem_projDomain_of_lt_neg_one (not_le.mp hr)).mp hx).2
    have ht_eq : lastCoord x = inverseLastCoordReal r ‖y‖ :=
      eq_inverseLastCoordReal_of_quad hr1 ht_cond hquad
    refine eq_of_initCoords_eq_of_lastCoord_eq ?_ ?_
    · simp only [mapProjSectionInv, initCoords_snocVec, ← ht_eq]
      simp only [y, mapProj_coe, smul_smul]
      have hcoeff : (lastCoord x - r) / (1 - r) * ((1 - r) / (lastCoord x - r)) = 1 := by
        field_simp [htr_ne, h1r_ne]
      rw [hcoeff, one_smul]
    · simp [mapProjSectionInv, ← ht_eq]

/-- Proposition 3.5: for every $n \in \mathbb{N}$ and
$\alpha \in [-\infty, 1)$, the restricted map projection $P_\alpha|_{S_\alpha}^{R_\alpha} :
S_\alpha \to R_\alpha$ is a bijection. -/
theorem mapProj_bijOn (n : ℕ) (α : WithBot ℝ) (hα : α < (1 : ℝ)) :
    Set.BijOn (mapProj α hα) (projDomain n α) (projRange n α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases α with
    | bot =>
      rcases mem_projDomain_negInfty.mp hx with ⟨hsph, _⟩
      have hnorm : ‖initCoords x‖ ^ 2 + lastCoord x ^ 2 = 1 := by
        rw [← norm_sq_eq_initCoords_add_lastCoord, mem_sphere_zero_iff_norm.mp hsph, one_pow]
      rw [mem_projRange_negInfty, mem_closedBall_zero_iff, mapProj_negInfty]
      have : ‖initCoords x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (lastCoord x)]
      nlinarith [norm_nonneg (initCoords x)]
    | coe r =>
      have hr1 : r < 1 := WithBot.coe_lt_coe.mp hα
      by_cases hr : -1 ≤ r
      · exact mem_projRange_of_neg_one_le hr
      · push Not at hr
        rw [mem_projRange_of_lt_neg_one hr, mem_closedBall_zero_iff]
        rcases (mem_projDomain_of_lt_neg_one hr).mp hx with ⟨hsph, _hlow⟩
        have htr : r < lastCoord x := lastCoord_gt_of_mem_projDomain hr1 hx
        have hnorm : ‖initCoords x‖ ^ 2 + lastCoord x ^ 2 = 1 := by
          rw [← norm_sq_eq_initCoords_add_lastCoord, mem_sphere_zero_iff_norm.mp hsph, one_pow]
        have hsq : ‖mapProj (r : WithBot ℝ) hα x‖ ^ 2 ≤ (r - 1) / (r + 1) := by
          simp only [mapProj_coe, norm_smul, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
          have hinit_sq : ‖initCoords x‖ ^ 2 = 1 - lastCoord x ^ 2 := by linarith
          rw [hinit_sq]
          have htr_ne : lastCoord x - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt htr)
          have hrp1 : r + 1 < 0 := by linarith
          have hrp1_ne : r + 1 ≠ 0 := ne_of_lt hrp1
          have hratio : (r - 1) / (r + 1) = (1 - r) / (-1 - r) := by
            field_simp [hrp1_ne]
            ring
          rw [hratio, div_mul_eq_mul_div,
            div_le_div_iff₀ (sq_pos_of_ne_zero htr_ne) (by linarith)]
          nlinarith [sq_nonneg (r * lastCoord x - 1), sub_pos.mpr hr1]
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
  · intro x₁ hx₁ x₂ hx₂ h_eq
    rw [← mapProjSectionInv_mapProj α hα hx₁, ← mapProjSectionInv_mapProj α hα hx₂, h_eq]
  · intro y hy
    exact ⟨mapProjSectionInv α y, mapProjSectionInv_mem_projDomain α hα hy,
      mapProj_mapProjSectionInv α hα hy⟩

/-- Bundled equivalence $S_\alpha \simeq R_\alpha$ induced by `mapProj_bijOn` (Proposition 3.5). -/
noncomputable def mapProjEquiv (n : ℕ) (α : WithBot ℝ) (hα : α < (1 : ℝ)) :
    projDomain n α ≃ projRange n α :=
  (mapProj_bijOn n α hα).equiv

/-- Evaluation of `mapProjEquiv`. -/
@[simp]
lemma mapProjEquiv_apply (n : ℕ) (α : WithBot ℝ) (hα : α < (1 : ℝ)) (x : projDomain n α) :
    (mapProjEquiv n α hα x : EuclideanSpace ℝ (Fin n)) = mapProj α hα x := by
  rfl

end DomainRangeBijection

end Papers.arxiv_2407_19906
