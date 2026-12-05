module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2407_07815.HaarCubeMeasures

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cubic Products, Face Operators, and the Gowers–Cauchy–Schwarz Inequality

This module formalizes the cubic product $(\mathcal{F})_{U_n}$, the face projection operators
$Q_{i,j}$, and Theorem 5.3 (positivity of face-symmetrized products and the
Gowers–Cauchy–Schwarz inequality) from Section 5 of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2407_07815.IsBoundedBorel`, `parityConj`, `cubicProd`, `constCubeSystem`,
  `noncommGowersNorm`: bounded Borel functions, alternating conjugation $J^{h(v)}$, the cubic
  product $(\mathcal{F})_{U_n}$, and the non-commutative Gowers norm $\|f\|_{U_n}$.
* `Papers.arxiv_2407_07815.cubicProd_eq_integral_simpleCubeMeasure`,
  `cubicProd_eq_integral_generalCubeMeasure`: alternative integral formulas over $\nu_{G,n}$ and
  $\nu'_{G,n}$.
* `Papers.arxiv_2407_07815.cubeFaceProj`, `faceSystemOp`, `codimOneFace`: face projections
  $q_{i,j}$, face system operators $Q_{i,j}$, and codimension-$1$ faces $L_{i,j}$.
* `Papers.arxiv_2407_07815.cubicProd_faceSystemOp_im_eq_zero`,
  `cubicProd_faceSystemOp_re_nonneg`, `norm_cubicProd_le_faceSystemOp`,
  `norm_cubicProd_le_prod_noncommGowersNorm`: positivity and Gowers–Cauchy–Schwarz inequalities
  (Theorem 5.3).

## Source correspondence

* Section 5, Definition 5.1 (`\label{non-comm-gow}`, line 335), Definition 5.2
  (`\label{non-comm-prod}`, line 341), and Eq. `\label{alternativ-prod}` (line 347):
  `IsBoundedBorel`, `parityConj`, `cubicProd`, `constCubeSystem`, `noncommGowersNorm`,
  `cubicProd_eq_integral_simpleCubeMeasure`, `cubicProd_eq_integral_generalCubeMeasure`.
* Section 5, face projections and Theorem 5.3 (`\label{innerprop}`, lines 352–363):
  `cubeFaceProj`, `faceSystemOp`, `codimOneFace`, `cubicProd_faceSystemOp_re_nonneg`,
  `norm_cubicProd_le_faceSystemOp`, `norm_cubicProd_le_prod_noncommGowersNorm`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ComplexOrder ComplexConjugate ENNReal Finset InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_07815

/-! ### Bounded Borel functions, alternating conjugation, and cubic products -/

section CubicProducts

/-- A function $f : G \to \mathbb{C}$ is bounded and Borel measurable (representing $L^\infty(G)$
up to a.e. equality). -/
def IsBoundedBorel {G : Type*} [MeasurableSpace G] (f : G → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x : G, ‖f x‖ ≤ C

theorem isBoundedBorel_def {G : Type*} [MeasurableSpace G] (f : G → ℂ) :
    IsBoundedBorel f ↔ Measurable f ∧ ∃ C : ℝ, ∀ x : G, ‖f x‖ ≤ C := Iff.rfl

/-- Boundedness and Borel measurability implies membership in $L^p$ (and integrability) with
respect to normalized Haar measure on a compact group $G$. -/
theorem IsBoundedBorel.memLp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℂ} (hf : IsBoundedBorel f) (p : ℝ≥0∞) :
    MemLp f p (TauCeti.haarProb G) := by
  obtain ⟨hmeas, C, hC⟩ := hf
  exact MemLp.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Boundedness and Borel measurability implies Haar integrability on a compact group $G$. -/
theorem IsBoundedBorel.integrable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    Integrable f (TauCeti.haarProb G) :=
  (memLp_one_iff_integrable).mp (hf.memLp 1)

/-- Pointwise complex conjugation preserves `IsBoundedBorel`. -/
theorem IsBoundedBorel.conj {G : Type*} [MeasurableSpace G]
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    IsBoundedBorel (fun x ↦ starRingEnd ℂ (f x)) := by
  obtain ⟨hmeas, C, hC⟩ := hf
  refine ⟨continuous_star.measurable.comp hmeas, C, fun x ↦ ?_⟩
  simpa using hC x

/-- Pointwise addition preserves `IsBoundedBorel`. -/
theorem IsBoundedBorel.add {G : Type*} [MeasurableSpace G]
    {f g : G → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    IsBoundedBorel (f + g) := by
  obtain ⟨hmf, Cf, hCf⟩ := hf
  obtain ⟨hmg, Cg, hCg⟩ := hg
  refine ⟨hmf.add hmg, Cf + Cg, fun x ↦ ?_⟩
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))

/-- Scalar multiplication preserves `IsBoundedBorel`. -/
theorem IsBoundedBorel.smul {G : Type*} [MeasurableSpace G]
    {f : G → ℂ} (c : ℂ) (hf : IsBoundedBorel f) :
    IsBoundedBorel (c • f) := by
  obtain ⟨hmf, C, hC⟩ := hf
  refine ⟨hmf.const_smul c, ‖c‖ * C, fun x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Pointwise multiplication preserves `IsBoundedBorel`. -/
theorem IsBoundedBorel.mul {G : Type*} [MeasurableSpace G] [Nonempty G]
    {f g : G → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    IsBoundedBorel (f * g) := by
  obtain ⟨hmf, Cf, hCf⟩ := hf
  obtain ⟨hmg, Cg, hCg⟩ := hg
  let x₀ : G := Classical.arbitrary G
  have hCf0 : 0 ≤ Cf := (norm_nonneg (f x₀)).trans (hCf x₀)
  refine ⟨hmf.mul hmg, Cf * Cg, fun x ↦ ?_⟩
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hCf x) (hCg x) (norm_nonneg _) hCf0

/-- The zero function is bounded and Borel measurable. -/
theorem IsBoundedBorel.zero {G : Type*} [MeasurableSpace G] :
    IsBoundedBorel (0 : G → ℂ) :=
  ⟨measurable_zero, 0, fun _ ↦ by simp⟩

/-- Every constant function $G \to \mathbb{C}$ is bounded and Borel measurable. -/
theorem IsBoundedBorel.const {G : Type*} [MeasurableSpace G] (c : ℂ) :
    IsBoundedBorel (fun _ : G ↦ c) :=
  ⟨measurable_const, ‖c‖, fun _ ↦ le_rfl⟩

/-- Alternating conjugation operator $J^{h(v)}(z)$: identity if $h(v)$ is even and complex
conjugation if $h(v)$ is odd. -/
def parityConj {n : ℕ} (v : Cube n) (z : ℂ) : ℂ :=
  if cubeHeight v % 2 = 0 then z else starRingEnd ℂ z

theorem parityConj_def {n : ℕ} (v : Cube n) (z : ℂ) :
    parityConj v z = if cubeHeight v % 2 = 0 then z else starRingEnd ℂ z := rfl

@[simp, grind =]
theorem parityConj_even {n : ℕ} {v : Cube n} (hv : cubeHeight v % 2 = 0) (z : ℂ) :
    parityConj v z = z := by
  simp [parityConj, hv]

@[simp, grind =]
theorem parityConj_odd {n : ℕ} {v : Cube n} (hv : cubeHeight v % 2 ≠ 0) (z : ℂ) :
    parityConj v z = starRingEnd ℂ z := by
  simp [parityConj, hv]

@[simp]
theorem norm_parityConj {n : ℕ} (v : Cube n) (z : ℂ) :
    ‖parityConj v z‖ = ‖z‖ := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

@[simp]
theorem parityConj_conj {n : ℕ} (v : Cube n) (z : ℂ) :
    starRingEnd ℂ (parityConj v z) = parityConj v (starRingEnd ℂ z) := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

@[simp]
theorem parityConj_mul {n : ℕ} (v : Cube n) (z w : ℂ) :
    parityConj v (z * w) = parityConj v z * parityConj v w := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

@[simp]
theorem parityConj_add {n : ℕ} (v : Cube n) (z w : ℂ) :
    parityConj v (z + w) = parityConj v z + parityConj v w := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

@[simp]
theorem parityConj_parityConj {n : ℕ} (v : Cube n) (z : ℂ) :
    parityConj v (parityConj v z) = z := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

@[simp]
theorem parityConj_zero {n : ℕ} (v : Cube n) : parityConj v 0 = 0 := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

@[simp]
theorem parityConj_one {n : ℕ} (v : Cube n) : parityConj v 1 = 1 := by
  by_cases hv : cubeHeight v % 2 = 0 <;> simp [parityConj, hv]

/-- Measurability of the parity conjugation operator `parityConj v : ℂ → ℂ`. -/
lemma measurable_parityConj {n : ℕ} (v : Cube n) : Measurable (parityConj v) := by
  by_cases hv : cubeHeight v % 2 = 0
  · change Measurable (fun z ↦ if cubeHeight v % 2 = 0 then z else starRingEnd ℂ z)
    simp only [hv, ↓reduceIte]
    exact measurable_id
  · change Measurable (fun z ↦ if cubeHeight v % 2 = 0 then z else starRingEnd ℂ z)
    simp only [hv, ↓reduceIte]
    exact continuous_star.measurable

/-- The cubic product $(\mathcal{F})_{U_n} = \int_{c \sim \nu_{G,n}}
\prod_{v \in \{0,1\}^n} J^{h(v)}(f_v(c(v)))$ for a system $\mathcal{F} : \{0,1\}^n \to G \to
\mathbb{C}$. -/
noncomputable def cubicProd (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {n : ℕ} (F : Cube n → G → ℂ) : ℂ :=
  ∫ a : Fin (n + 1) → G,
    ∏ v : Cube n, parityConj v (F v (simpleCubeParam n a v))
    ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)

theorem cubicProd_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {n : ℕ} (F : Cube n → G → ℂ) :
    cubicProd G F =
      ∫ a : Fin (n + 1) → G,
        ∏ v : Cube n, parityConj v (F v (simpleCubeParam n a v))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) := rfl

/-- Constant cube system $\mathcal{F}_f(v) = f$ for a function $f : G \to \mathbb{C}$. -/
def constCubeSystem {G : Type*} {n : ℕ} (f : G → ℂ) : Cube n → G → ℂ := fun _ ↦ f

@[simp, grind =]
theorem constCubeSystem_apply {G : Type*} {n : ℕ} (f : G → ℂ) (v : Cube n) :
    constCubeSystem (n := n) f v = f := rfl

/-- The non-commutative Gowers uniformity norm $\|f\|_{U_n} = (\mathrm{Re}((\mathcal{F}_f)_{U_n}))
^{2^{-n}}$ for $f : G \to \mathbb{C}$. For every $n \ge 1$ and bounded Borel $f$,
$(\mathcal{F}_f)_{U_n}$ is real and nonnegative, so taking $\mathrm{Re}$ and raising to $2^{-n}$
matches the exact mathematical value while ensuring total real-valuedness. -/
noncomputable def noncommGowersNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (f : G → ℂ) : ℝ :=
  (Complex.re (cubicProd G (constCubeSystem (n := n) f))) ^ ((2 : ℝ)⁻¹ ^ n)

theorem noncommGowersNorm_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (n : ℕ) (f : G → ℂ) :
    noncommGowersNorm G n f =
      (Complex.re (cubicProd G (constCubeSystem (n := n) f))) ^ ((2 : ℝ)⁻¹ ^ n) := rfl

private lemma bounded_cubeProd_integrand {G : Type*} [MeasurableSpace G] {n : ℕ}
    (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    (Measurable fun c : Cube n → G ↦ ∏ v : Cube n, parityConj v (F v (c v))) ∧
      ∃ C : ℝ, ∀ c : Cube n → G, ‖∏ v : Cube n, parityConj v (F v (c v))‖ ≤ C := by
  have hmeas : Measurable fun c : Cube n → G ↦ ∏ v : Cube n, parityConj v (F v (c v)) := by
    refine Finset.measurable_prod Finset.univ fun v _ ↦ ?_
    exact (measurable_parityConj v).comp ((hF v).1.comp (measurable_pi_apply v))
  choose B hB using fun v ↦ (hF v).2
  refine ⟨hmeas, ∏ v : Cube n, B v, fun c ↦ ?_⟩
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) ?_
  intro v _
  rw [norm_parityConj]
  exact hB v (c v)

/-- Integrability of the cubic-product integrand against `simpleCubeMeasure G n`. -/
lemma integrable_cubeProd_integrand {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {n : ℕ} (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    Integrable (fun c : Cube n → G ↦ ∏ v : Cube n, parityConj v (F v (c v)))
      (simpleCubeMeasure G n) := by
  obtain ⟨hmeas, C, hC⟩ := bounded_cubeProd_integrand F hF
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

section CompactGroupProducts

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Integral representation of `cubicProd` against the random simple cube distribution
$\nu_{G,n}$. -/
theorem cubicProd_eq_integral_simpleCubeMeasure [MeasurableMul₂ G] {n : ℕ}
    (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    cubicProd G F =
      ∫ c : Cube n → G, ∏ v : Cube n, parityConj v (F v (c v)) ∂(simpleCubeMeasure G n) := by
  obtain ⟨hmeas, _, _⟩ := bounded_cubeProd_integrand F hF
  rw [simpleCubeMeasure_def,
    integral_map (measurable_simpleCubeParam n).aemeasurable hmeas.aestronglyMeasurable,
    cubicProd_def]

/-- Integral representation of `cubicProd` against the random general cube distribution
$\nu'_{G,n}$ for $n > 0$. -/
theorem cubicProd_eq_integral_generalCubeMeasure [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    cubicProd G F =
      ∫ c : Cube n → G, ∏ v : Cube n, parityConj v (F v (c v)) ∂(generalCubeMeasure G n) := by
  rw [cubicProd_eq_integral_simpleCubeMeasure F hF,
    simpleCubeMeasure_eq_generalCubeMeasure G hn]

/-- Integral representation of `cubicProd` against `generalCubeParam` on
$(G^{\mathrm{Fin}\,n \times \mathrm{Fin}\,2}, \mu_G^{\otimes 2n})$ for $n > 0$. -/
theorem cubicProd_eq_integral_generalParam [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    cubicProd G F =
      ∫ a : Fin n × Fin 2 → G,
        ∏ v : Cube n, parityConj v (F v (generalCubeParam n a v))
        ∂(Measure.pi fun _ : Fin n × Fin 2 ↦ TauCeti.haarProb G) := by
  obtain ⟨hmeas, _, _⟩ := bounded_cubeProd_integrand F hF
  rw [cubicProd_eq_integral_generalCubeMeasure hn F hF, generalCubeMeasure_def,
    integral_map (measurable_generalCubeParam n).aemeasurable hmeas.aestronglyMeasurable]

end CompactGroupProducts

/-! #### Face projections $q_{i,j}$ and face system operators $Q_{i,j}$ -/

/-- The face projection map $q_{i,j} : \{0,1\}^n \to \{0,1\}^n$ which sets the $i$-th
coordinate to $j \in \{0,1\}$. -/
def cubeFaceProj {n : ℕ} (i : Fin n) (j : Fin 2) (v : Cube n) : Cube n :=
  Function.update v i j

theorem cubeFaceProj_def {n : ℕ} (i : Fin n) (j : Fin 2) (v : Cube n) :
    cubeFaceProj i j v = Function.update v i j := rfl

@[simp, grind =]
theorem cubeFaceProj_apply_self {n : ℕ} (i : Fin n) (j : Fin 2) (v : Cube n) :
    cubeFaceProj i j v i = j := by
  simp [cubeFaceProj]

@[simp, grind =]
theorem cubeFaceProj_apply_of_ne {n : ℕ} (i : Fin n) (j : Fin 2) (v : Cube n)
    {k : Fin n} (hk : k ≠ i) :
    cubeFaceProj i j v k = v k := by
  simp [cubeFaceProj, hk]

/-- The codimension-1 face $L_{i,j} = \{v \in \{0,1\}^n \mid v_i = j\}$. -/
def codimOneFace {n : ℕ} (i : Fin n) (j : Fin 2) : Finset (Cube n) :=
  Finset.univ.filter (fun v ↦ v i = j)

theorem codimOneFace_def {n : ℕ} (i : Fin n) (j : Fin 2) :
    codimOneFace i j = Finset.univ.filter (fun v ↦ v i = j) := rfl

@[simp, grind =]
theorem mem_codimOneFace {n : ℕ} {i : Fin n} {j : Fin 2} {v : Cube n} :
    v ∈ codimOneFace i j ↔ v i = j := by
  simp [codimOneFace]

/-- The face system operator $Q_{i,j}(\mathcal{F}) = \mathcal{F} \circ q_{i,j}$. -/
def faceSystemOp {G : Type*} {n : ℕ} (i : Fin n) (j : Fin 2) (F : Cube n → G → ℂ) :
    Cube n → G → ℂ :=
  fun v ↦ F (cubeFaceProj i j v)

theorem faceSystemOp_def {G : Type*} {n : ℕ} (i : Fin n) (j : Fin 2) (F : Cube n → G → ℂ) :
    faceSystemOp i j F = fun v ↦ F (cubeFaceProj i j v) := rfl

@[simp, grind =]
theorem faceSystemOp_apply {G : Type*} {n : ℕ} (i : Fin n) (j : Fin 2) (F : Cube n → G → ℂ)
    (v : Cube n) :
    faceSystemOp i j F v = F (cubeFaceProj i j v) := rfl

/-- The face system operator $Q_{i,j}$ preserves the property of being everywhere bounded Borel. -/
lemma isBoundedBorel_faceSystemOp {G : Type*} [MeasurableSpace G] {n : ℕ}
    (i : Fin n) (j : Fin 2) (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    ∀ v, IsBoundedBorel (faceSystemOp i j F v) := fun v ↦ hF (cubeFaceProj i j v)

/-- Multilinearity of `cubicProd` in coordinate `v₀`. -/
theorem cubicProd_update_add {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    {n : ℕ} (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) (v₀ : Cube n)
    {f g : G → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    cubicProd G (Function.update F v₀ (f + g)) =
      cubicProd G (Function.update F v₀ f) + cubicProd G (Function.update F v₀ g) := by
  have hFu_add : ∀ v, IsBoundedBorel (Function.update F v₀ (f + g) v) := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; simpa using hf.add hg
    · simpa [hv] using hF v
  have hFu_f : ∀ v, IsBoundedBorel (Function.update F v₀ f v) := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; simpa using hf
    · simpa [hv] using hF v
  have hFu_g : ∀ v, IsBoundedBorel (Function.update F v₀ g v) := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; simpa using hg
    · simpa [hv] using hF v
  rw [cubicProd_eq_integral_simpleCubeMeasure _ hFu_add,
    cubicProd_eq_integral_simpleCubeMeasure _ hFu_f,
    cubicProd_eq_integral_simpleCubeMeasure _ hFu_g,
    ← integral_add (integrable_cubeProd_integrand _ hFu_f)
      (integrable_cubeProd_integrand _ hFu_g)]
  congr 1
  funext c
  have hsplit : ∀ h : G → ℂ,
      (∏ v : Cube n, parityConj v (Function.update F v₀ h v (c v))) =
        parityConj v₀ (h (c v₀)) *
          ∏ v ∈ Finset.univ.erase v₀, parityConj v (F v (c v)) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hsplit (f + g), hsplit f, hsplit g]
  simp only [Pi.add_apply, parityConj_add, add_mul]

/-- Scalar homogeneity of `cubicProd` in coordinate `v₀` (conjugated when $h(v_0)$ is odd). -/
theorem cubicProd_update_smul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    {n : ℕ} (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) (v₀ : Cube n)
    (α : ℂ) {f : G → ℂ} (hf : IsBoundedBorel f) :
    cubicProd G (Function.update F v₀ (α • f)) =
      parityConj v₀ α * cubicProd G (Function.update F v₀ f) := by
  have hFu_smul : ∀ v, IsBoundedBorel (Function.update F v₀ (α • f) v) := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; simpa using hf.smul α
    · simpa [hv] using hF v
  have hFu_f : ∀ v, IsBoundedBorel (Function.update F v₀ f v) := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv; simpa using hf
    · simpa [hv] using hF v
  rw [cubicProd_eq_integral_simpleCubeMeasure _ hFu_smul,
    cubicProd_eq_integral_simpleCubeMeasure _ hFu_f, ← integral_const_mul]
  congr 1
  funext c
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, parityConj_mul]
  have htail : (∏ v ∈ Finset.univ.erase v₀,
        parityConj v (Function.update F v₀ (α • f) v (c v))) =
      ∏ v ∈ Finset.univ.erase v₀,
        parityConj v (Function.update F v₀ f v (c v)) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hv),
      Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [htail, mul_assoc]

/-! #### Fiber decomposition along coordinate `i` and Theorem 5.3 -/

private lemma cubeHeight_update_zero_add_one {n : ℕ} (v : Cube n) (i : Fin n) :
    cubeHeight (Function.update v i 0) % 2 ≠ cubeHeight (Function.update v i 1) % 2 := by
  rw [cubeHeight_def, cubeHeight_def]
  have hsum : ∀ j : Fin 2,
      (∑ k : Fin n, (Function.update v i j k : ℕ)) =
        (j : ℕ) + ∑ k ∈ Finset.univ.erase i, (v k : ℕ) := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum 0, hsum 1, Fin.val_zero, Fin.val_one, zero_add]
  omega

private lemma parityConj_update_one_eq_conj_zero {n : ℕ} (v : Cube n) (i : Fin n) (z : ℂ) :
    parityConj (Function.update v i 1) z =
      starRingEnd ℂ (parityConj (Function.update v i 0) z) := by
  have hne := cubeHeight_update_zero_add_one v i
  by_cases h0 : cubeHeight (Function.update v i 0) % 2 = 0
  · have h1 : cubeHeight (Function.update v i 1) % 2 ≠ 0 := by omega
    simp [parityConj, h0, h1]
  · have h1 : cubeHeight (Function.update v i 1) % 2 = 0 := by
      have hlt0 : cubeHeight (Function.update v i 0) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hlt1 : cubeHeight (Function.update v i 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    simp [parityConj, h0, h1]

private def cubeCoordSplitEquiv {n : ℕ} (G : Type*) [MeasurableSpace G] (i : Fin n) :
    (Fin n × Fin 2 → G) ≃ᵐ
      (({k : Fin n // k ≠ i} × Fin 2 → G) × (Fin 2 → G)) :=
  let e_idx : (({k : Fin n // k ≠ i} × Fin 2) ⊕ Fin 2) ≃ (Fin n × Fin 2) :=
    { toFun := fun s ↦ match s with
        | .inl p => (p.1.1, p.2)
        | .inr j => (i, j)
      invFun := fun q ↦ if h : q.1 = i then .inr q.2 else .inl (⟨q.1, h⟩, q.2)
      left_inv := fun s ↦ by
        rcases s with ⟨⟨k, hk⟩, j⟩ | j
        · simp [hk]
        · simp
      right_inv := fun ⟨k, j⟩ ↦ by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  let e_pi : (({k : Fin n // k ≠ i} × Fin 2 ⊕ Fin 2) → G) ≃ᵐ (Fin n × Fin 2 → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) e_idx
  e_pi.symm.trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun s : ({k : Fin n // k ≠ i} × Fin 2) ⊕ Fin 2 ↦ G))

private lemma measurePreserving_cubeCoordSplitEquiv {n : ℕ} (G : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (i : Fin n) :
    MeasurePreserving (cubeCoordSplitEquiv G i)
      (Measure.pi fun _ : Fin n × Fin 2 ↦ TauCeti.haarProb G)
      ((Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)) := by
  let e_idx : (({k : Fin n // k ≠ i} × Fin 2) ⊕ Fin 2) ≃ (Fin n × Fin 2) :=
    { toFun := fun s ↦ match s with
        | .inl p => (p.1.1, p.2)
        | .inr j => (i, j)
      invFun := fun q ↦ if h : q.1 = i then .inr q.2 else .inl (⟨q.1, h⟩, q.2)
      left_inv := fun s ↦ by
        rcases s with ⟨⟨k, hk⟩, j⟩ | j
        · simp [hk]
        · simp
      right_inv := fun ⟨k, j⟩ ↦ by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin n × Fin 2 ↦ TauCeti.haarProb G) e_idx
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun s : ({k : Fin n // k ≠ i} × Fin 2) ⊕ Fin 2 ↦ TauCeti.haarProb G)
  exact h2.comp (h1.symm _)

private lemma orderedProd_split_at {n : ℕ} {G : Type*} [Group G] (f : Fin n → G) (i : Fin n) :
    ∃ L R : Fin n → G, (∀ k, (k < i → L k = f k) ∧ (i ≤ k → L k = 1)) ∧
      (∀ k, (i < k → R k = f k) ∧ (k ≤ i → R k = 1)) ∧
      orderedProd f = orderedProd L * f i * orderedProd R := by
  let L : Fin n → G := fun k ↦ if k < i then f k else 1
  let R : Fin n → G := fun k ↦ if i < k then f k else 1
  refine ⟨L, R, fun k ↦ ⟨fun hk ↦ by simp [L, hk], fun hk ↦ by simp [L, not_lt.mpr hk]⟩,
    fun k ↦ ⟨fun hk ↦ by simp [R, hk], fun hk ↦ by simp [R, not_lt.mpr hk]⟩, ?_⟩
  rw [orderedProd_def, orderedProd_def, orderedProd_def, List.ofFn_eq_map, List.ofFn_eq_map,
    List.ofFn_eq_map]
  have hprod : ∀ (l : List (Fin n)) (_hlen : l.SortedLT) (hi : i ∈ l),
      (l.map f).prod = (l.map L).prod * f i * (l.map R).prod := by
    intro l
    induction l with
    | nil => intro _ hi; simp at hi
    | cons a t ih =>
      intro hsort hi
      rw [List.sortedLT_iff_pairwise] at hsort
      have ha_lt : ∀ b ∈ t, a < b := fun b hb ↦ List.rel_of_pairwise_cons hsort hb
      have ht_sort : t.SortedLT := List.sortedLT_iff_pairwise.mpr (hsort.of_cons)
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi_t
      · have hLt : t.map L = t.map (fun _ ↦ (1 : G)) := by
          refine List.map_congr_left fun b hb ↦ ?_
          simp [L, not_lt.mpr (ha_lt b hb).le]
        have hRt : t.map R = t.map f := by
          refine List.map_congr_left fun b hb ↦ ?_
          simp [R, ha_lt b hb]
        have hLprod : (t.map L).prod = 1 := by
          rw [hLt]
          induction t with
          | nil => rfl
          | cons _ _ _ => simp
        simp [L, R, hLprod, hRt]
      · have hai : a < i := ha_lt i hi_t
        have hLa : L a = f a := by simp [L, hai]
        have hRa : R a = 1 := by simp [R, not_lt.mpr hai.le]
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, hLa, hRa, one_mul, ih ht_sort hi_t]
        simp only [mul_assoc]
  exact hprod (List.finRange n) (List.sortedLT_finRange n) (List.mem_finRange i)

private lemma generalCubeParam_coordSplit_eq {n : ℕ} (G : Type*) [Group G] [MeasurableSpace G]
    (i : Fin n) (a : Fin n × Fin 2 → G) :
    let p := cubeCoordSplitEquiv G i a
    let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else p.1 (⟨q.1, h⟩, q.2)
    ∀ v : Cube n,
      generalCubeParam n a v =
        (orderedProd (fun k ↦ if k < i then b (k, v k) else 1)) * p.2 (v i) *
        (orderedProd (fun k ↦ if i < k then b (k, v k) else 1)) := by
  intro p b v
  have hsplit' : generalCubeParam n a v =
      (orderedProd (fun k ↦ if k < i then a (k, v k) else 1)) * a (i, v i) *
        (orderedProd (fun k ↦ if i < k then a (k, v k) else 1)) := by
    obtain ⟨L, R, hL, hR, hprod⟩ := orderedProd_split_at (fun k ↦ a (k, v k)) i
    have hLx : L = fun k ↦ if k < i then a (k, v k) else 1 := by
      funext k
      by_cases hk : k < i
      · simp [hk, (hL k).1 hk]
      · simp [hk, (hL k).2 (not_lt.mp hk)]
    have hRx : R = fun k ↦ if i < k then a (k, v k) else 1 := by
      funext k
      by_cases hk : i < k
      · simp [hk, (hR k).1 hk]
      · simp [hk, (hR k).2 (not_lt.mp hk)]
    rw [generalCubeParam_apply, hprod, hLx, hRx]
  rw [hsplit']
  have hp2 : p.2 (v i) = a (i, v i) := rfl
  have hb_eq : ∀ (k : Fin n) (hk : k ≠ i) (j : Fin 2), b (k, j) = a (k, j) := by
    intro k hk j
    change (if h : k = i then (1 : G) else (cubeCoordSplitEquiv G i a).1 (⟨k, h⟩, j)) = a (k, j)
    split_ifs with h
    · exact absurd h hk
    · rfl
  have hL : orderedProd (fun k ↦ if k < i then b (k, v k) else 1) =
      orderedProd (fun k ↦ if k < i then a (k, v k) else 1) := by
    congr 1
    funext k
    by_cases hk : k < i
    · simp [hk, hb_eq k hk.ne (v k)]
    · simp [hk]
  have hR : orderedProd (fun k ↦ if i < k then b (k, v k) else 1) =
      orderedProd (fun k ↦ if i < k then a (k, v k) else 1) := by
    congr 1
    funext k
    by_cases hk : i < k
    · simp [hk, hb_eq k hk.ne' (v k)]
    · simp [hk]
  rw [hp2, hL, hR]

private noncomputable def fiberCondProd {n : ℕ} (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (i : Fin n) (F : Cube n → G → ℂ) (p : {k : Fin n // k ≠ i} × Fin 2 → G)
    (j : Fin 2) : ℂ :=
  let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else p (⟨q.1, h⟩, q.2)
  let xL : Cube n → G := fun v ↦ orderedProd (fun k ↦ if k < i then b (k, v k) else 1)
  let xR : Cube n → G := fun v ↦ orderedProd (fun k ↦ if i < k then b (k, v k) else 1)
  ∫ y : G,
    ∏ w ∈ codimOneFace i j, parityConj w (F w (xL w * y * xR w))
    ∂(TauCeti.haarProb G)

private lemma measurable_fiberCondProd {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] (i : Fin n) (F : Cube n → G → ℂ)
    (hF : ∀ v, IsBoundedBorel (F v)) (j : Fin 2) :
    Measurable (fun p : {k : Fin n // k ≠ i} × Fin 2 → G ↦ fiberCondProd G i F p j) := by
  let b_of : ({k : Fin n // k ≠ i} × Fin 2 → G) → (Fin n × Fin 2 → G) :=
    fun p q ↦ if h : q.1 = i then 1 else p (⟨q.1, h⟩, q.2)
  have hb_meas : Measurable b_of := by
    refine measurable_pi_iff.mpr fun q ↦ ?_
    by_cases hq : q.1 = i
    · simp only [b_of, hq, ↓reduceDIte]
      exact measurable_const
    · simp only [b_of, hq, ↓reduceDIte]
      exact measurable_pi_apply ((⟨q.1, hq⟩, q.2) : {k : Fin n // k ≠ i} × Fin 2)
  let xL_of : (Fin n × Fin 2 → G) → Cube n → G :=
    fun b w ↦ orderedProd (fun k ↦ if k < i then b (k, w k) else 1)
  let xR_of : (Fin n × Fin 2 → G) → Cube n → G :=
    fun b w ↦ orderedProd (fun k ↦ if i < k then b (k, w k) else 1)
  have hxL_meas : ∀ w, Measurable (fun b ↦ xL_of b w) := fun w ↦ by
    refine (measurable_orderedProd (n := n)).comp ?_
    refine measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hk : k < i
    · simp only [hk, ↓reduceIte]; exact measurable_pi_apply (k, w k)
    · simp only [hk, ↓reduceIte]; exact measurable_const
  have hxR_meas : ∀ w, Measurable (fun b ↦ xR_of b w) := fun w ↦ by
    refine (measurable_orderedProd (n := n)).comp ?_
    refine measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hk : i < k
    · simp only [hk, ↓reduceIte]; exact measurable_pi_apply (k, w k)
    · simp only [hk, ↓reduceIte]; exact measurable_const
  have hind_meas : Measurable
      (fun q : ({k : Fin n // k ≠ i} × Fin 2 → G) × G ↦
        ∏ w ∈ codimOneFace i j,
          parityConj w (F w (xL_of (b_of q.1) w * q.2 * xR_of (b_of q.1) w))) := by
    refine Finset.measurable_prod (codimOneFace i j) fun w _ ↦ ?_
    refine (measurable_parityConj w).comp ((hF w).1.comp ?_)
    have hmL : Measurable (fun q : ({k : Fin n // k ≠ i} × Fin 2 → G) × G ↦ xL_of (b_of q.1) w) :=
      ((hxL_meas w).comp hb_meas).comp measurable_fst
    have hmR : Measurable (fun q : ({k : Fin n // k ≠ i} × Fin 2 → G) × G ↦ xR_of (b_of q.1) w) :=
      ((hxR_meas w).comp hb_meas).comp measurable_fst
    exact (hmL.mul measurable_snd).mul hmR
  exact hind_meas.stronglyMeasurable.integral_prod_right.measurable

private lemma bounded_fiberCondProd {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (i : Fin n) (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) (j : Fin 2) :
    ∃ C : ℝ, ∀ p : {k : Fin n // k ≠ i} × Fin 2 → G, ‖fiberCondProd G i F p j‖ ≤ C := by
  choose B hB using fun v ↦ (hF v).2
  refine ⟨∏ w ∈ codimOneFace i j, B w, fun p ↦ ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ y : G,
      ‖∏ w ∈ codimOneFace i j,
        parityConj w (F w ((orderedProd (fun k ↦ if k < i then
          (if h : k = i then (1 : G) else p (⟨k, h⟩, w k)) else 1)) * y *
          (orderedProd (fun k ↦ if i < k then
            (if h : k = i then (1 : G) else p (⟨k, h⟩, w k)) else 1))))‖ ≤
        ∏ w ∈ codimOneFace i j, B w := by
    intro y
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun w _ ↦ norm_nonneg _) fun w _ ↦ ?_
    rw [norm_parityConj]
    exact hB w _
  calc
    ∫ y : G, ‖∏ w ∈ codimOneFace i j, _‖ ∂(TauCeti.haarProb G) ≤
        ∫ _y : G, (∏ w ∈ codimOneFace i j, B w) ∂(TauCeti.haarProb G) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall hle)
    _ = ∏ w ∈ codimOneFace i j, B w := by simp

private lemma fiberCondProd_faceSystemOp_zero_eq {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (i : Fin n) (F : Cube n → G → ℂ) (p : {k : Fin n // k ≠ i} × Fin 2 → G) :
    fiberCondProd G i (faceSystemOp i 0 F) p 1 =
      starRingEnd ℂ (fiberCondProd G i (faceSystemOp i 0 F) p 0) := by
  let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else p (⟨q.1, h⟩, q.2)
  let xL : Cube n → G := fun v ↦ orderedProd (fun k ↦ if k < i then b (k, v k) else 1)
  let xR : Cube n → G := fun v ↦ orderedProd (fun k ↦ if i < k then b (k, v k) else 1)
  have hbij : ∀ y : G,
      (∏ w ∈ codimOneFace i 1,
        parityConj w (faceSystemOp i 0 F w (xL w * y * xR w))) =
      starRingEnd ℂ
        (∏ w ∈ codimOneFace i 0,
          parityConj w (faceSystemOp i 0 F w (xL w * y * xR w))) := by
    intro y
    rw [map_prod]
    refine Finset.prod_bij (fun w _ ↦ Function.update w i 0) ?_ ?_ ?_ ?_
    · intro w _
      simp [codimOneFace]
    · intro w₁ hw₁ w₂ hw₂ hupd
      rw [mem_codimOneFace] at hw₁ hw₂
      funext k
      by_cases hk : k = i
      · subst hk; rw [hw₁, hw₂]
      · have h := congr_fun hupd k
        simpa [Function.update_of_ne hk] using h
    · intro w hw
      rw [mem_codimOneFace] at hw
      refine ⟨Function.update w i 1, ?_, ?_⟩
      · simp [codimOneFace]
      · funext k
        by_cases hk : k = i
        · subst hk; simp [Function.update_self, hw]
        · simp [Function.update_of_ne hk]
    · intro w hw
      rw [mem_codimOneFace] at hw
      have hw_upd : w = Function.update w i 1 := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [hw]
        · simp [Function.update_of_ne hk]
      have hface : faceSystemOp i 0 F w = faceSystemOp i 0 F (Function.update w i 0) := by
        simp [faceSystemOp_apply, cubeFaceProj_def]
      have hxL : xL w = xL (Function.update w i 0) := by
        simp only [xL]
        congr 1
        funext k
        split_ifs with hk
        · simp [Function.update_of_ne hk.ne]
        · rfl
      have hxR : xR w = xR (Function.update w i 0) := by
        simp only [xR]
        congr 1
        funext k
        split_ifs with hk
        · simp [Function.update_of_ne hk.ne']
        · rfl
      rw [hface, hxL, hxR]
      have hupd_idem : Function.update (Function.update w i 1) i 0 = Function.update w i 0 := by
        funext k; by_cases hk : k = i <;> simp [hk]
      rw [hw_upd]
      conv_lhs => rw [← hw_upd]
      have hlhs : parityConj (Function.update w i 1)
          (faceSystemOp i 0 F (Function.update w i 0)
            (xL (Function.update w i 0) * y * xR (Function.update w i 0))) =
          starRingEnd ℂ (parityConj (Function.update w i 0)
            (faceSystemOp i 0 F (Function.update w i 0)
              (xL (Function.update w i 0) * y * xR (Function.update w i 0)))) :=
        parityConj_update_one_eq_conj_zero w i _
      have hrhs : Function.update (Function.update w i 1) i 0 = Function.update w i 0 := hupd_idem
      rw [hrhs]
      simpa [← hw_upd] using hlhs
  change ∫ y : G, ∏ w ∈ codimOneFace i 1,
      parityConj w (faceSystemOp i 0 F w (xL w * y * xR w)) ∂(TauCeti.haarProb G) =
    starRingEnd ℂ (∫ y : G, ∏ w ∈ codimOneFace i 0,
      parityConj w (faceSystemOp i 0 F w (xL w * y * xR w)) ∂(TauCeti.haarProb G))
  rw [← integral_conj]
  congr 1
  funext y
  exact hbij y

private lemma fiberCondProd_faceSystemOp_one_eq {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (i : Fin n) (F : Cube n → G → ℂ) (p : {k : Fin n // k ≠ i} × Fin 2 → G) :
    fiberCondProd G i (faceSystemOp i 1 F) p 0 =
      starRingEnd ℂ (fiberCondProd G i (faceSystemOp i 1 F) p 1) := by
  let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else p (⟨q.1, h⟩, q.2)
  let xL : Cube n → G := fun v ↦ orderedProd (fun k ↦ if k < i then b (k, v k) else 1)
  let xR : Cube n → G := fun v ↦ orderedProd (fun k ↦ if i < k then b (k, v k) else 1)
  have hbij : ∀ y : G,
      (∏ w ∈ codimOneFace i 0,
        parityConj w (faceSystemOp i 1 F w (xL w * y * xR w))) =
      starRingEnd ℂ
        (∏ w ∈ codimOneFace i 1,
          parityConj w (faceSystemOp i 1 F w (xL w * y * xR w))) := by
    intro y
    rw [map_prod]
    refine Finset.prod_bij (fun w _ ↦ Function.update w i 1) ?_ ?_ ?_ ?_
    · intro w _
      simp [codimOneFace]
    · intro w₁ hw₁ w₂ hw₂ hupd
      rw [mem_codimOneFace] at hw₁ hw₂
      funext k
      by_cases hk : k = i
      · subst hk; rw [hw₁, hw₂]
      · have h := congr_fun hupd k
        simpa [Function.update_of_ne hk] using h
    · intro w hw
      rw [mem_codimOneFace] at hw
      refine ⟨Function.update w i 0, ?_, ?_⟩
      · simp [codimOneFace]
      · funext k
        by_cases hk : k = i
        · subst hk; simp [Function.update_self, hw]
        · simp [Function.update_of_ne hk]
    · intro w hw
      rw [mem_codimOneFace] at hw
      have hw_upd : w = Function.update w i 0 := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [hw]
        · simp [Function.update_of_ne hk]
      have hface : faceSystemOp i 1 F w = faceSystemOp i 1 F (Function.update w i 1) := by
        simp [faceSystemOp_apply, cubeFaceProj_def]
      have hxL : xL w = xL (Function.update w i 1) := by
        simp only [xL]
        congr 1
        funext k
        split_ifs with hk
        · simp [Function.update_of_ne hk.ne]
        · rfl
      have hxR : xR w = xR (Function.update w i 1) := by
        simp only [xR]
        congr 1
        funext k
        split_ifs with hk
        · simp [Function.update_of_ne hk.ne']
        · rfl
      rw [hface, hxL, hxR]
      have hupd_idem : Function.update (Function.update w i 0) i 1 = Function.update w i 1 := by
        funext k; by_cases hk : k = i <;> simp [hk]
      have hconj := parityConj_update_one_eq_conj_zero w i
        (faceSystemOp i 1 F (Function.update w i 1)
          (xL (Function.update w i 1) * y * xR (Function.update w i 1)))
      have hconj' := congrArg (starRingEnd ℂ) hconj
      simp only [starRingEnd_self_apply] at hconj'
      conv_lhs => rw [hw_upd]
      change parityConj (Function.update w i 0)
          (faceSystemOp i 1 F (Function.update (Function.update w i 0) i 1)
            (xL (Function.update (Function.update w i 0) i 1) * y *
              xR (Function.update (Function.update w i 0) i 1))) =
        (starRingEnd ℂ)
          (parityConj (Function.update w i 1)
            (faceSystemOp i 1 F (Function.update w i 1)
              (xL (Function.update w i 1) * y * xR (Function.update w i 1))))
      rw [hupd_idem]
      exact hconj'.symm
  change ∫ y : G, ∏ w ∈ codimOneFace i 0,
      parityConj w (faceSystemOp i 1 F w (xL w * y * xR w)) ∂(TauCeti.haarProb G) =
    starRingEnd ℂ (∫ y : G, ∏ w ∈ codimOneFace i 1,
      parityConj w (faceSystemOp i 1 F w (xL w * y * xR w)) ∂(TauCeti.haarProb G))
  rw [← integral_conj]
  congr 1
  funext y
  exact hbij y

/-- Integral identity decomposing $(\mathcal{F})_{U_n}$ along coordinate $i$ into the $L^2$ inner
product of the two codimension-$1$ conditional expectations. -/
private theorem cubicProd_eq_integral_fiberCondProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (i : Fin n) (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    cubicProd G F =
      ∫ p : {k : Fin n // k ≠ i} × Fin 2 → G,
        fiberCondProd G i F p 0 * fiberCondProd G i F p 1
        ∂(Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G) := by
  rw [cubicProd_eq_integral_generalParam hn F hF]
  let split := cubeCoordSplitEquiv G i
  have hmp := measurePreserving_cubeCoordSplitEquiv G i
  have hmeas_int : Measurable fun a : Fin n × Fin 2 → G ↦
      ∏ v : Cube n, parityConj v (F v (generalCubeParam n a v)) := by
    refine Finset.measurable_prod Finset.univ fun v _ ↦ ?_
    exact (measurable_parityConj v).comp
      ((hF v).1.comp ((measurable_pi_apply v).comp (measurable_generalCubeParam n)))
  let Φ : ({k : Fin n // k ≠ i} × Fin 2 → G) × (Fin 2 → G) → ℂ :=
    fun pq ↦
      let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else pq.1 (⟨q.1, h⟩, q.2)
      let xL : Cube n → G := fun v ↦ orderedProd (fun k ↦ if k < i then b (k, v k) else 1)
      let xR : Cube n → G := fun v ↦ orderedProd (fun k ↦ if i < k then b (k, v k) else 1)
      (∏ w ∈ codimOneFace i 0, parityConj w (F w (xL w * pq.2 0 * xR w))) *
        (∏ w ∈ codimOneFace i 1, parityConj w (F w (xL w * pq.2 1 * xR w)))
  have hΦ_eq : ∀ a : Fin n × Fin 2 → G,
      (∏ v : Cube n, parityConj v (F v (generalCubeParam n a v))) = Φ (split a) := by
    intro a
    have hdisj : Disjoint (codimOneFace i 0) (codimOneFace i 1) := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      rw [mem_codimOneFace] at hv0 hv1
      have : (0 : Fin 2) = 1 := hv0.symm.trans hv1
      cases this
    have hunion : codimOneFace i 0 ∪ codimOneFace i 1 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, mem_codimOneFace, Finset.mem_univ, iff_true]
      exact Fin.exists_fin_two.mp ⟨v i, rfl⟩
    rw [← hunion, Finset.prod_union hdisj]
    have hpar : ∀ j : Fin 2, ∀ w ∈ codimOneFace i j,
        generalCubeParam n a w =
          (orderedProd (fun k ↦ if k < i then
            (if h : k = i then 1 else (split a).1 (⟨k, h⟩, w k)) else 1)) * (split a).2 j *
          (orderedProd (fun k ↦ if i < k then
            (if h : k = i then 1 else (split a).1 (⟨k, h⟩, w k)) else 1)) := by
      intro j w hw
      rw [mem_codimOneFace] at hw
      simpa [hw] using generalCubeParam_coordSplit_eq G i a w
    congr 1
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [hpar 0 w hw]
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [hpar 1 w hw]
  have hΦ_meas : Measurable Φ := by
    have hcomp : Φ = (fun a ↦ ∏ v : Cube n, parityConj v (F v (generalCubeParam n a v))) ∘
        split.symm := by
      funext pq
      simp only [Function.comp_apply, hΦ_eq, MeasurableEquiv.apply_symm_apply]
    rw [hcomp]
    exact hmeas_int.comp split.symm.measurable
  choose B hB using fun v ↦ (hF v).2
  have hΦ_bound : ∀ pq, ‖Φ pq‖ ≤ ∏ v : Cube n, B v := by
    intro pq
    rw [← split.apply_symm_apply pq, ← hΦ_eq (split.symm pq), norm_prod]
    refine Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ ?_
    rw [norm_parityConj]
    exact hB v _
  have hΦ_int : Integrable Φ
      ((Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable (∏ v : Cube n, B v)
      (Filter.Eventually.of_forall hΦ_bound)
  have hpush : (∫ a : Fin n × Fin 2 → G,
        ∏ v : Cube n, parityConj v (F v (generalCubeParam n a v))
        ∂(Measure.pi fun _ : Fin n × Fin 2 ↦ TauCeti.haarProb G)) =
      ∫ pq, Φ pq ∂((Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G)) := by
    simp_rw [hΦ_eq]
    exact hmp.integral_comp' Φ
  rw [hpush, integral_prod _ hΦ_int]
  congr 1
  funext p
  let e₂ : (Fin 2 → G) ≃ᵐ G × G := MeasurableEquiv.piFinTwo (fun _ ↦ G)
  have he₂ := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ TauCeti.haarProb G)
  let g₀ : G → ℂ := fun y ↦
    let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else p (⟨q.1, h⟩, q.2)
    let xL : Cube n → G := fun v ↦ orderedProd (fun k ↦ if k < i then b (k, v k) else 1)
    let xR : Cube n → G := fun v ↦ orderedProd (fun k ↦ if i < k then b (k, v k) else 1)
    ∏ w ∈ codimOneFace i 0, parityConj w (F w (xL w * y * xR w))
  let g₁ : G → ℂ := fun y ↦
    let b : Fin n × Fin 2 → G := fun q ↦ if h : q.1 = i then 1 else p (⟨q.1, h⟩, q.2)
    let xL : Cube n → G := fun v ↦ orderedProd (fun k ↦ if k < i then b (k, v k) else 1)
    let xR : Cube n → G := fun v ↦ orderedProd (fun k ↦ if i < k then b (k, v k) else 1)
    ∏ w ∈ codimOneFace i 1, parityConj w (F w (xL w * y * xR w))
  have hΦ_split : (fun y : Fin 2 → G ↦ Φ (p, y)) =
      (fun z : G × G ↦ g₀ z.1 * g₁ z.2) ∘ e₂ := by
    funext y
    rfl
  change ∫ y : Fin 2 → G, Φ (p, y) ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G) =
    fiberCondProd G i F p 0 * fiberCondProd G i F p 1
  rw [hΦ_split]
  have he₂_int : ∫ y : Fin 2 → G, (fun z : G × G ↦ g₀ z.1 * g₁ z.2) (e₂ y)
      ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G) =
      ∫ z : G × G, g₀ z.1 * g₁ z.2 ∂((TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
    he₂.integral_comp' (f := e₂) (fun z : G × G ↦ g₀ z.1 * g₁ z.2)
  change ∫ y : Fin 2 → G, (fun z : G × G ↦ g₀ z.1 * g₁ z.2) (e₂ y)
      ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G) =
    fiberCondProd G i F p 0 * fiberCondProd G i F p 1
  rw [he₂_int]
  exact integral_prod_mul g₀ g₁

section TheoremFiveThree

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The face-symmetrized cubic product $(Q_{i,j}(\mathcal{F}))_{U_n}$ has zero imaginary part. -/
theorem cubicProd_faceSystemOp_im_eq_zero [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (i : Fin n) (j : Fin 2) (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    (cubicProd G (faceSystemOp i j F)).im = 0 := by
  rw [cubicProd_eq_integral_fiberCondProd hn i _ (isBoundedBorel_faceSystemOp i j F hF)]
  have hre : ∀ p : {k : Fin n // k ≠ i} × Fin 2 → G,
      (fiberCondProd G i (faceSystemOp i j F) p 0 *
        fiberCondProd G i (faceSystemOp i j F) p 1).im = 0 := by
    intro p
    fin_cases j
    · change (fiberCondProd G i (faceSystemOp i 0 F) p 0 *
        fiberCondProd G i (faceSystemOp i 0 F) p 1).im = 0
      rw [fiberCondProd_faceSystemOp_zero_eq]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    · change (fiberCondProd G i (faceSystemOp i 1 F) p 0 *
        fiberCondProd G i (faceSystemOp i 1 F) p 1).im = 0
      rw [fiberCondProd_faceSystemOp_one_eq]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hprod_int : Integrable (fun p : {k : Fin n // k ≠ i} × Fin 2 → G ↦
      fiberCondProd G i (faceSystemOp i j F) p 0 *
        fiberCondProd G i (faceSystemOp i j F) p 1)
      (Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G) := by
    have hm0 := measurable_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 0
    have hm1 := measurable_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 1
    obtain ⟨C0, hC0⟩ := bounded_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 0
    obtain ⟨C1, hC1⟩ := bounded_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 1
    have hC0' : 0 ≤ C0 := (norm_nonneg _).trans (hC0 (fun _ ↦ 1))
    refine Integrable.of_bound (hm0.mul hm1).aestronglyMeasurable (C0 * C1)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hC0 p) (hC1 p) (norm_nonneg _) hC0'
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hprod_int]
  simp [hre]

/-- Nonnegativity of the real part of $(Q_{i,j}(\mathcal{F}))_{U_n}$. -/
theorem cubicProd_faceSystemOp_re_nonneg [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (i : Fin n) (j : Fin 2) (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    0 ≤ (cubicProd G (faceSystemOp i j F)).re := by
  rw [cubicProd_eq_integral_fiberCondProd hn i _ (isBoundedBorel_faceSystemOp i j F hF)]
  have hprod_int : Integrable (fun p : {k : Fin n // k ≠ i} × Fin 2 → G ↦
      fiberCondProd G i (faceSystemOp i j F) p 0 *
        fiberCondProd G i (faceSystemOp i j F) p 1)
      (Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G) := by
    have hm0 := measurable_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 0
    have hm1 := measurable_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 1
    obtain ⟨C0, hC0⟩ := bounded_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 0
    obtain ⟨C1, hC1⟩ := bounded_fiberCondProd i (faceSystemOp i j F)
      (isBoundedBorel_faceSystemOp i j F hF) 1
    have hC0' : 0 ≤ C0 := (norm_nonneg _).trans (hC0 (fun _ ↦ 1))
    refine Integrable.of_bound (hm0.mul hm1).aestronglyMeasurable (C0 * C1)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hC0 p) (hC1 p) (norm_nonneg _) hC0'
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod_int]
  refine integral_nonneg fun p ↦ ?_
  fin_cases j
  · change 0 ≤ (fiberCondProd G i (faceSystemOp i 0 F) p 0 *
      fiberCondProd G i (faceSystemOp i 0 F) p 1).re
    rw [fiberCondProd_faceSystemOp_zero_eq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · change 0 ≤ (fiberCondProd G i (faceSystemOp i 1 F) p 0 *
      fiberCondProd G i (faceSystemOp i 1 F) p 1).re
    rw [fiberCondProd_faceSystemOp_one_eq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Single-step Cauchy–Schwarz inequality for cubic products:
$|(\mathcal{F})_{U_n}|^2 \le (Q_{i,0}(\mathcal{F}))_{U_n} (Q_{i,1}(\mathcal{F}))_{U_n}$. -/
theorem norm_cubicProd_le_faceSystemOp [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (i : Fin n) (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    ‖cubicProd G F‖ ^ 2 ≤
      (cubicProd G (faceSystemOp i 0 F)).re * (cubicProd G (faceSystemOp i 1 F)).re := by
  let μ : Measure ({k : Fin n // k ≠ i} × Fin 2 → G) :=
    Measure.pi fun _ : {k : Fin n // k ≠ i} × Fin 2 ↦ TauCeti.haarProb G
  let g₀ : ({k : Fin n // k ≠ i} × Fin 2 → G) → ℂ := fun p ↦ fiberCondProd G i F p 0
  let g₁ : ({k : Fin n // k ≠ i} × Fin 2 → G) → ℂ := fun p ↦ fiberCondProd G i F p 1
  have hg₀_meas : Measurable g₀ := measurable_fiberCondProd i F hF 0
  have hg₁_meas : Measurable g₁ := measurable_fiberCondProd i F hF 1
  obtain ⟨C0, hC0⟩ := bounded_fiberCondProd i F hF 0
  obtain ⟨C1, hC1⟩ := bounded_fiberCondProd i F hF 1
  have h_mem0 : MemLp g₀ 2 μ :=
    MemLp.of_bound hg₀_meas.aestronglyMeasurable C0 (Filter.Eventually.of_forall hC0)
  have h_mem1 : MemLp g₁ 2 μ :=
    MemLp.of_bound hg₁_meas.aestronglyMeasurable C1 (Filter.Eventually.of_forall hC1)
  have hF0_eq : (cubicProd G (faceSystemOp i 0 F)).re = ∫ p, ‖g₀ p‖ ^ 2 ∂μ := by
    rw [cubicProd_eq_integral_fiberCondProd hn i _ (isBoundedBorel_faceSystemOp i 0 F hF)]
    have hcon : ∀ p, fiberCondProd G i (faceSystemOp i 0 F) p 0 = g₀ p := fun p ↦ by
      simp only [fiberCondProd, faceSystemOp_apply, g₀]
      congr 1; funext y; refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [mem_codimOneFace] at hw
      have hupd : cubeFaceProj i 0 w = w := by
        funext k; by_cases hk : k = i <;> simp [hk, hw]
      rw [hupd]
    have hprod_int : Integrable (fun p ↦ fiberCondProd G i (faceSystemOp i 0 F) p 0 *
        fiberCondProd G i (faceSystemOp i 0 F) p 1) μ := by
      have hm0 := measurable_fiberCondProd i (faceSystemOp i 0 F)
        (isBoundedBorel_faceSystemOp i 0 F hF) 0
      have hm1 := measurable_fiberCondProd i (faceSystemOp i 0 F)
        (isBoundedBorel_faceSystemOp i 0 F hF) 1
      obtain ⟨D0, hD0⟩ := bounded_fiberCondProd i (faceSystemOp i 0 F)
        (isBoundedBorel_faceSystemOp i 0 F hF) 0
      obtain ⟨D1, hD1⟩ := bounded_fiberCondProd i (faceSystemOp i 0 F)
        (isBoundedBorel_faceSystemOp i 0 F hF) 1
      have hD0' : 0 ≤ D0 := (norm_nonneg _).trans (hD0 (fun _ ↦ 1))
      refine Integrable.of_bound (hm0.mul hm1).aestronglyMeasurable (D0 * D1)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hD0 p) (hD1 p) (norm_nonneg _) hD0'
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod_int]
    congr 1
    funext p
    rw [fiberCondProd_faceSystemOp_zero_eq, hcon]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply, Complex.ofReal_re]
  have hF1_eq : (cubicProd G (faceSystemOp i 1 F)).re = ∫ p, ‖g₁ p‖ ^ 2 ∂μ := by
    rw [cubicProd_eq_integral_fiberCondProd hn i _ (isBoundedBorel_faceSystemOp i 1 F hF)]
    have hcon : ∀ p, fiberCondProd G i (faceSystemOp i 1 F) p 1 = g₁ p := fun p ↦ by
      simp only [fiberCondProd, faceSystemOp_apply, g₁]
      congr 1; funext y; refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [mem_codimOneFace] at hw
      have hupd : cubeFaceProj i 1 w = w := by
        funext k; by_cases hk : k = i <;> simp [hk, hw]
      rw [hupd]
    have hprod_int : Integrable (fun p ↦ fiberCondProd G i (faceSystemOp i 1 F) p 0 *
        fiberCondProd G i (faceSystemOp i 1 F) p 1) μ := by
      have hm0 := measurable_fiberCondProd i (faceSystemOp i 1 F)
        (isBoundedBorel_faceSystemOp i 1 F hF) 0
      have hm1 := measurable_fiberCondProd i (faceSystemOp i 1 F)
        (isBoundedBorel_faceSystemOp i 1 F hF) 1
      obtain ⟨D0, hD0⟩ := bounded_fiberCondProd i (faceSystemOp i 1 F)
        (isBoundedBorel_faceSystemOp i 1 F hF) 0
      obtain ⟨D1, hD1⟩ := bounded_fiberCondProd i (faceSystemOp i 1 F)
        (isBoundedBorel_faceSystemOp i 1 F hF) 1
      have hD0' : 0 ≤ D0 := (norm_nonneg _).trans (hD0 (fun _ ↦ 1))
      refine Integrable.of_bound (hm0.mul hm1).aestronglyMeasurable (D0 * D1)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hD0 p) (hD1 p) (norm_nonneg _) hD0'
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod_int]
    congr 1
    funext p
    rw [fiberCondProd_faceSystemOp_one_eq, hcon]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply,
      Complex.ofReal_re]
  rw [hF0_eq, hF1_eq, cubicProd_eq_integral_fiberCondProd hn i F hF]
  have hnorm_int : ‖∫ p, g₀ p * g₁ p ∂μ‖ ≤ ∫ p, ‖g₀ p‖ * ‖g₁ p‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; funext p; exact norm_mul _ _
  have hcs : (∫ p, ‖g₀ p‖ * ‖g₁ p‖ ∂μ) ^ 2 ≤
      (∫ p, ‖g₀ p‖ ^ 2 ∂μ) * (∫ p, ‖g₁ p‖ ^ 2 ∂μ) := by
    let f₀ : ({k : Fin n // k ≠ i} × Fin 2 → G) →₂[μ] ℝ :=
      h_mem0.norm.toLp (fun p ↦ ‖g₀ p‖)
    let f₁ : ({k : Fin n // k ≠ i} × Fin 2 → G) →₂[μ] ℝ :=
      h_mem1.norm.toLp (fun p ↦ ‖g₁ p‖)
    have hinner_eq : ⟪f₀, f₁⟫_ℝ = ∫ p, ‖g₀ p‖ * ‖g₁ p‖ ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h_mem0.norm.coeFn_toLp, h_mem1.norm.coeFn_toLp] with p hp0 hp1
      change (f₁ : _ → ℝ) p * (f₀ : _ → ℝ) p = ‖g₀ p‖ * ‖g₁ p‖
      rw [hp0, hp1, mul_comm]
    have hf₀_sq : ‖f₀‖ ^ 2 = ∫ p, ‖g₀ p‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h_mem0.norm.coeFn_toLp] with p hp0
      change (f₀ : _ → ℝ) p * (f₀ : _ → ℝ) p = ‖g₀ p‖ ^ 2
      rw [hp0, sq]
    have hf₁_sq : ‖f₁‖ ^ 2 = ∫ p, ‖g₁ p‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h_mem1.norm.coeFn_toLp] with p hp1
      change (f₁ : _ → ℝ) p * (f₁ : _ → ℝ) p = ‖g₁ p‖ ^ 2
      rw [hp1, sq]
    have hsq : (∫ p, ‖g₀ p‖ * ‖g₁ p‖ ∂μ) ^ 2 ≤
        (∫ p, ‖g₀ p‖ ^ 2 ∂μ) * (∫ p, ‖g₁ p‖ ^ 2 ∂μ) := by
      have h0 : 0 ≤ ∫ p, ‖g₀ p‖ * ‖g₁ p‖ ∂μ :=
        integral_nonneg fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h1 : |⟪f₀, f₁⟫_ℝ| ≤ ‖f₀‖ * ‖f₁‖ := abs_real_inner_le_norm f₀ f₁
      have h2 : (∫ p, ‖g₀ p‖ * ‖g₁ p‖ ∂μ) ≤ ‖f₀‖ * ‖f₁‖ := by
        rw [← hinner_eq]
        exact (le_abs_self _).trans h1
      have h3 := pow_le_pow_left₀ h0 h2 2
      rwa [mul_pow, hf₀_sq, hf₁_sq] at h3
    exact hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2).trans hcs

/-- The Gowers–Cauchy–Schwarz inequality for arbitrary bounded Borel systems
$\mathcal{F} : \{0,1\}^n \to G \to \mathbb{C}$:
$|(\mathcal{F})_{U_n}| \le \prod_{v \in \{0,1\}^n} \|f_v\|_{U_n}$. -/
theorem norm_cubicProd_le_prod_noncommGowersNorm [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (F : Cube n → G → ℂ) (hF : ∀ v, IsBoundedBorel (F v)) :
    ‖cubicProd G F‖ ≤ ∏ v : Cube n, noncommGowersNorm G n (F v) := by
  have hstep : ∀ d : ℕ, d ≤ n →
      ∀ E : Cube n → G → ℂ, (∀ v, IsBoundedBorel (E v)) →
        (∀ v w : Cube n,
          (∀ j : Fin n, n - d ≤ j.1 → v j = w j) → E v = E w) →
        ‖cubicProd G E‖ ^ (2 ^ d) ≤
          ∏ x : (Fin d → Fin 2),
            (cubicProd G (constCubeSystem (n := n) (E (fun j : Fin n ↦
              if h : n - d ≤ j.1 then x ⟨j.1 - (n - d), by omega⟩ else 0)))).re := by
    intro d hd
    induction d with
    | zero =>
      intro E hE hE_ind
      simp only [pow_zero, pow_one]
      have hE_const : E = constCubeSystem (n := n) (E (fun _ ↦ 0)) := by
        funext v
        exact hE_ind v (fun _ ↦ 0) fun j hj ↦ by omega
      rw [hE_const]
      have hface : faceSystemOp ⟨0, hn⟩ 0 (constCubeSystem (n := n) (E (fun _ ↦ 0))) =
          constCubeSystem (n := n) (E (fun _ ↦ 0)) := rfl
      have hre : 0 ≤ (cubicProd G (constCubeSystem (n := n) (E (fun _ ↦ 0)))).re := by
        rw [← hface]; exact cubicProd_faceSystemOp_re_nonneg hn ⟨0, hn⟩ 0 _ (fun _ ↦ hE _)
      have him : (cubicProd G (constCubeSystem (n := n) (E (fun _ ↦ 0)))).im = 0 := by
        rw [← hface]; exact cubicProd_faceSystemOp_im_eq_zero hn ⟨0, hn⟩ 0 _ (fun _ ↦ hE _)
      have hnorm : ‖cubicProd G (constCubeSystem (n := n) (E (fun _ ↦ 0)))‖ =
          (cubicProd G (constCubeSystem (n := n) (E (fun _ ↦ 0)))).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
          Real.sqrt_mul_self hre]
      rw [hnorm]
      have huniq : (Finset.univ : Finset (Fin 0 → Fin 2)) = {fun j ↦ (0 : Fin 2)} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext j; exact j.elim0
      rw [huniq, Finset.prod_singleton]
      have heq0 : (fun j : Fin n ↦
          if h : n - 0 ≤ j.1 then (0 : Fin 2) else 0) = fun _ ↦ 0 := by
        funext j; split_ifs <;> rfl
      rw [heq0]
      simp only [constCubeSystem_apply, le_refl]
    | succ d ih =>
      intro E hE hE_ind
      have ih' := ih (Nat.le_of_succ_le hd)
      let k := n - (d + 1)
      have hk_lt : k < n := by omega
      have hnk : n - d = k + 1 := by omega
      let i : Fin n := ⟨k, hk_lt⟩
      have hcs := norm_cubicProd_le_faceSystemOp hn i E hE
      have hQ0_ind : ∀ v w : Cube n,
          (∀ j : Fin n, n - d ≤ j.1 → v j = w j) →
          faceSystemOp i 0 E v = faceSystemOp i 0 E w := by
        intro v w hvw
        refine hE_ind (cubeFaceProj i 0 v) (cubeFaceProj i 0 w) fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji; simp
        · have hj1 : n - d ≤ j.1 := by
            have : j.1 ≠ k := fun heq ↦ hji (Fin.ext heq)
            omega
          simp [cubeFaceProj_apply_of_ne i 0 _ hji, hvw j hj1]
      have hQ1_ind : ∀ v w : Cube n,
          (∀ j : Fin n, n - d ≤ j.1 → v j = w j) →
          faceSystemOp i 1 E v = faceSystemOp i 1 E w := by
        intro v w hvw
        refine hE_ind (cubeFaceProj i 1 v) (cubeFaceProj i 1 w) fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji; simp
        · have hj1 : n - d ≤ j.1 := by
            have : j.1 ≠ k := fun heq ↦ hji (Fin.ext heq)
            omega
          simp [cubeFaceProj_apply_of_ne i 1 _ hji, hvw j hj1]
      have ih0 := ih' (faceSystemOp i 0 E) (isBoundedBorel_faceSystemOp i 0 E hE) hQ0_ind
      have ih1 := ih' (faceSystemOp i 1 E) (isBoundedBorel_faceSystemOp i 1 E hE) hQ1_ind
      have him0 := cubicProd_faceSystemOp_im_eq_zero hn i 0 E hE
      have hre0 := cubicProd_faceSystemOp_re_nonneg hn i 0 E hE
      have him1 := cubicProd_faceSystemOp_im_eq_zero hn i 1 E hE
      have hre1 := cubicProd_faceSystemOp_re_nonneg hn i 1 E hE
      have hnorm0 : ‖cubicProd G (faceSystemOp i 0 E)‖ =
          (cubicProd G (faceSystemOp i 0 E)).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him0, mul_zero, add_zero,
          Real.sqrt_mul_self hre0]
      have hnorm1 : ‖cubicProd G (faceSystemOp i 1 E)‖ =
          (cubicProd G (faceSystemOp i 1 E)).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him1, mul_zero, add_zero,
          Real.sqrt_mul_self hre1]
      rw [hnorm0] at ih0
      rw [hnorm1] at ih1
      rw [pow_succ', pow_mul]
      have hsq_le : (‖cubicProd G E‖ ^ 2) ^ (2 ^ d) ≤
          ((cubicProd G (faceSystemOp i 0 E)).re *
            (cubicProd G (faceSystemOp i 1 E)).re) ^ (2 ^ d) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs _
      rw [mul_pow] at hsq_le
      have hnonneg : ∀ f : G → ℂ, IsBoundedBorel f →
          0 ≤ (cubicProd G (constCubeSystem (n := n) f)).re := fun f hf ↦ by
        have hface : faceSystemOp ⟨0, hn⟩ 0 (constCubeSystem (n := n) f) =
            constCubeSystem (n := n) f := rfl
        rw [← hface]
        exact cubicProd_faceSystemOp_re_nonneg hn ⟨0, hn⟩ 0 _ (fun _ ↦ hf)
      have hprod_le : (cubicProd G (faceSystemOp i 0 E)).re ^ (2 ^ d) *
            (cubicProd G (faceSystemOp i 1 E)).re ^ (2 ^ d) ≤
          (∏ x : Fin d → Fin 2,
            (cubicProd G (constCubeSystem (n := n) (faceSystemOp i 0 E (fun j : Fin n ↦
              if h : n - d ≤ j.1 then x ⟨j.1 - (n - d), by omega⟩ else 0)))).re) *
          (∏ x : Fin d → Fin 2,
            (cubicProd G (constCubeSystem (n := n) (faceSystemOp i 1 E (fun j : Fin n ↦
              if h : n - d ≤ j.1 then x ⟨j.1 - (n - d), by omega⟩ else 0)))).re) :=
        mul_le_mul ih0 ih1 (pow_nonneg hre1 _)
          (Finset.prod_nonneg fun x _ ↦ hnonneg _ (hE _))
      refine hsq_le.trans (hprod_le.trans_eq ?_)
      let e_dom : (Fin (d + 1) → Fin 2) ≃ Fin 2 × (Fin d → Fin 2) :=
        { toFun := fun y ↦ (y ⟨0, by omega⟩, fun m ↦ y ⟨m.1 + 1, by omega⟩)
          invFun := fun p m ↦ if hm : m.1 = 0 then p.1 else p.2 ⟨m.1 - 1, by omega⟩
          left_inv := fun y ↦ by
            funext m
            by_cases hm : m.1 = 0
            · simp only [hm, ↓reduceDIte]
              congr 1; exact Fin.ext hm.symm
            · simp only [hm, ↓reduceDIte]
              have hm1 : m.1 - 1 + 1 = m.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
              congr 1; exact Fin.ext hm1
          right_inv := fun ⟨j₀, y'⟩ ↦ by
            ext m
            · simp
            · simp }
      have heq_prod :
          (∏ x : Fin d → Fin 2,
            (cubicProd G (constCubeSystem (n := n) (faceSystemOp i 0 E (fun j : Fin n ↦
              if h : n - d ≤ j.1 then x ⟨j.1 - (n - d), by omega⟩ else 0)))).re) *
          (∏ x : Fin d → Fin 2,
            (cubicProd G (constCubeSystem (n := n) (faceSystemOp i 1 E (fun j : Fin n ↦
              if h : n - d ≤ j.1 then x ⟨j.1 - (n - d), by omega⟩ else 0)))).re) =
          ∏ p : Fin 2 × (Fin d → Fin 2),
            (cubicProd G (constCubeSystem (n := n) (faceSystemOp i p.1 E (fun j : Fin n ↦
              if h : n - d ≤ j.1 then p.2 ⟨j.1 - (n - d), by omega⟩ else 0)))).re := by
        rw [Fintype.prod_prod_type, Fin.prod_univ_two]
      rw [heq_prod]
      refine (Fintype.prod_equiv e_dom _ _ fun y ↦ ?_).symm
      have harg : (fun j : Fin n ↦
            if h : n - (d + 1) ≤ j.1 then y ⟨j.1 - (n - (d + 1)), by omega⟩ else 0) =
          cubeFaceProj i (e_dom y).1 (fun j : Fin n ↦
            if h : n - d ≤ j.1 then (e_dom y).2 ⟨j.1 - (n - d), by omega⟩ else 0) := by
        funext j
        by_cases hj : n - (d + 1) ≤ j.1
        · by_cases hji : j = i
          · subst hji
            have h0 : ¬ (n - d ≤ i.1) := by simp [i, k]; omega
            have h0' : i.1 - (n - (d + 1)) = 0 := by simp [i, k]
            simp [i, cubeFaceProj_apply_self, hj, e_dom, h0']
          · have hj1 : n - d ≤ j.1 := by
              have : j.1 ≠ k := fun heq ↦ hji (Fin.ext heq)
              omega
            have hsub_eq : j.1 - (n - (d + 1)) = (j.1 - (n - d)) + 1 := by omega
            simp only [hj, ↓reduceDIte, cubeFaceProj_apply_of_ne i _ _ hji, hj1]
            change y ⟨j.1 - (n - (d + 1)), _⟩ = y ⟨(j.1 - (n - d)) + 1, _⟩
            congr 1; exact Fin.ext hsub_eq
        · have hj1 : ¬ (n - d ≤ j.1) := by omega
          by_cases hji : j = i
          · subst hji; exfalso; exact hj (by simp [i, k])
          · simp only [hj, ↓reduceDIte, cubeFaceProj_apply_of_ne i _ _ hji, hj1]
      change (cubicProd G (constCubeSystem (n := n) (E fun j ↦
            if h : n - (d + 1) ≤ j.1 then y ⟨j.1 - (n - (d + 1)), _⟩ else 0))).re =
          (cubicProd G (constCubeSystem (n := n) (E (cubeFaceProj i (e_dom y).1 fun j ↦
            if h : n - d ≤ j.1 then (e_dom y).2 ⟨j.1 - (n - d), _⟩ else 0)))).re
      rw [harg]
  have h0 := hstep n (le_refl n) F hF (fun v w hvw ↦ by
    have : v = w := funext fun j ↦ hvw j (by omega)
    subst this; rfl)
  have hre_nonneg : ∀ v : Cube n, 0 ≤ (cubicProd G (constCubeSystem (n := n) (F v))).re :=
    fun v ↦ by
      have hface : faceSystemOp ⟨0, hn⟩ 0 (constCubeSystem (n := n) (F v)) =
          constCubeSystem (n := n) (F v) := rfl
      rw [← hface]
      exact cubicProd_faceSystemOp_re_nonneg hn ⟨0, hn⟩ 0 _ (fun _ ↦ hF v)
  have h0' : ‖cubicProd G F‖ ^ (2 ^ n) ≤
      ∏ v : Cube n, (cubicProd G (constCubeSystem (n := n) (F v))).re := by
    refine h0.trans_eq ?_
    let e_cube : (Fin n → Fin 2) ≃ Cube n := Equiv.refl (Cube n)
    refine Fintype.prod_equiv e_cube _ _ fun x ↦ ?_
    have hfun : (fun j : Fin n ↦
        if h : n - n ≤ j.1 then x ⟨j.1 - (n - n), by omega⟩ else 0) = e_cube x := by
      funext j
      have hge : n - n ≤ j.1 := by omega
      have hsub : j.1 - (n - n) = j.1 := by omega
      change (if h : n - n ≤ j.1 then x ⟨j.1 - (n - n), by omega⟩ else 0) = x j
      simp only [hge, ↓reduceDIte]
      congr 1; exact Fin.ext hsub
    change (cubicProd G (constCubeSystem (n := n) (F fun j ↦
        if h : n - n ≤ j.1 then x ⟨j.1 - (n - n), _⟩ else 0))).re =
      (cubicProd G (constCubeSystem (n := n) (F (e_cube x)))).re
    rw [hfun]
  have hrpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hle_rpow : ‖cubicProd G F‖ =
      (‖cubicProd G F‖ ^ (2 ^ n : ℕ)) ^ ((2 : ℝ)⁻¹ ^ n) := by
    rw [← Real.rpow_natCast ‖cubicProd G F‖ (2 ^ n), ← Real.rpow_mul (norm_nonneg _)]
    have hmul : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    rw [hmul, Real.rpow_one]
  have hprod_rpow : ∀ (S : Finset (Cube n)) (g : Cube n → ℝ),
      (∀ v ∈ S, 0 ≤ g v) →
      (∏ v ∈ S, g v) ^ ((2 : ℝ)⁻¹ ^ n) = ∏ v ∈ S, g v ^ ((2 : ℝ)⁻¹ ^ n) := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v₀ S hv₀ ih =>
      rw [Finset.prod_insert hv₀, Finset.prod_insert hv₀, Real.mul_rpow
        (hg v₀ (Finset.mem_insert_self v₀ S))
        (Finset.prod_nonneg fun v hv ↦ hg v (Finset.mem_insert_of_mem hv)),
        ih (fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))]
  rw [hle_rpow]
  calc
    (‖cubicProd G F‖ ^ (2 ^ n : ℕ)) ^ ((2 : ℝ)⁻¹ ^ n) ≤
        (∏ v : Cube n, (cubicProd G (constCubeSystem (n := n) (F v))).re) ^
          ((2 : ℝ)⁻¹ ^ n) := by
      exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h0' hrpow_pos.le
    _ = ∏ v : Cube n, noncommGowersNorm G n (F v) := by
      rw [hprod_rpow _ _ (fun v _ ↦ hre_nonneg v)]
      rfl

end TheoremFiveThree

end CubicProducts

end Papers.arxiv_2407_07815
