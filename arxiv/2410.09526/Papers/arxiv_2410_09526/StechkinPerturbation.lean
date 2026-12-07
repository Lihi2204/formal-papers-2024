module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v2), https://arxiv.org/abs/2410.09526v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2410_09526.BoundedSeminorms
public import Papers.arxiv_2410_09526.Foundations

/-!
# The Stečkin Perturbation Space and Metric Projection Bridges (`arXiv:2410.09526`)

Perturbation-space verification for bounded-seminorm difference shifts, isometric cone structure of
the Stečkin function cone, metric projection sets and well-posedness bridges, and the nontrivial
interior witness on bounded seminorms following Hristina Topalova and Nadia Zlateva,
*Generic continuity of the perturbed minima of certain parametric optimization problems*
(`arXiv:2410.09526v2`):

- Difference-shift evaluation `Papers.arxiv_2410_09526.stechkinEval` and the explicit
  two-variable function cone `Papers.arxiv_2410_09526.StechkinFunctionCone` consisting
  of maps `(p, x) ↦ ν (p - x)` for `ν : BoundedSeminorm E`, together with its unique underlying
  seminorm extractor, cone (`AddCommMonoid` and `Module ℝ≥0`) and complete metric structures, and
  the isometric equivalence
  `Papers.arxiv_2410_09526.BoundedSeminorm.toStechkinFunctionCone`.
- Verification that both `stechkinEval M` (indexed by `BoundedSeminorm E`) and
  `StechkinFunctionCone.evalOn M` (indexed by `StechkinFunctionCone E`) form perturbation spaces
  (`Papers.arxiv_2410_09526.IsPerturbationSpace`) for the zero objective on `E × M`
  whenever `M ⊆ E` is nonempty, closed, convex, and bounded
  (`Papers.arxiv_2410_09526.isPerturbationSpace_stechkinEval`,
  `Papers.arxiv_2410_09526.isPerturbationSpace_stechkinFunctionCone`).
- Seminorm distance to a set (`Papers.arxiv_2410_09526.metricDist`), metric projection
  sets (`Papers.arxiv_2410_09526.metricProjSet`), and strong-minimization bridges
  (`Papers.arxiv_2410_09526.isStrongMin_zero_add_stechkinEval_iff`,
  `Papers.arxiv_2410_09526.IsStrongMin.eq_metricDist_and_metricProjSet_eq_singleton`,
  `Papers.arxiv_2410_09526.isStrongMin_iff_tendsto_seminorm_of_mem_equivNorms`)
  connecting strong minima on `M` to distance attainment, single-valuedness of the metric
  projection, and convergence of minimizing sequences.
- Counterexample witnesses (`Papers.arxiv_2410_09526.equivNorms_ne_interior_univ`,
  `Papers.arxiv_2410_09526.equivNorms_real_ne_interior_univ`) confirming that on any
  nontrivial real normed space `E`, `equivNorms E` is strictly smaller than the interior of the
  ambient cone `Set.univ : Set (BoundedSeminorm E)`.

## Main declarations

- `Papers.arxiv_2410_09526.stechkinEval`,
  `Papers.arxiv_2410_09526.stechkinEval_def`,
  `Papers.arxiv_2410_09526.stechkinEval_apply`,
  `Papers.arxiv_2410_09526.stechkinEval_injective`
- `Papers.arxiv_2410_09526.StechkinFunctionCone`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.seminorm`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.ofSeminorm`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.ofSeminorm_seminorm`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.seminorm_ofSeminorm`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.apply_eq_seminorm_sub`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.dist_add_right`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.evalOn`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.evalOn_def`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.evalOn_apply`,
  `Papers.arxiv_2410_09526.StechkinFunctionCone.evalOn_injective`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.toStechkinFunctionCone`
- `Papers.arxiv_2410_09526.isPerturbationSpace_stechkinEval`,
  `Papers.arxiv_2410_09526.isPerturbationSpace_stechkinFunctionCone`
- `Papers.arxiv_2410_09526.metricDist`,
  `Papers.arxiv_2410_09526.metricDist_def`,
  `Papers.arxiv_2410_09526.metricProjSet`,
  `Papers.arxiv_2410_09526.metricProjSet_def`,
  `Papers.arxiv_2410_09526.mem_metricProjSet_iff`,
  `Papers.arxiv_2410_09526.mem_metricProjSet_iff_eq_metricDist`,
  `Papers.arxiv_2410_09526.isStrongMin_zero_add_stechkinEval_iff`,
  `Papers.arxiv_2410_09526.isStrongMin_zero_add_evalOn_iff`,
  `Papers.arxiv_2410_09526.IsStrongMin.eq_metricDist`,
  `Papers.arxiv_2410_09526.IsStrongMin.metricProjSet_eq_singleton`,
  `Papers.arxiv_2410_09526.IsStrongMin.tendsto_of_tendsto_metricDist`,
  `Papers.arxiv_2410_09526.IsStrongMin.eq_metricDist_and_metricProjSet_eq_singleton`,
  `Papers.arxiv_2410_09526.isStrongMin_iff_tendsto_seminorm_of_mem_equivNorms`
- `Papers.arxiv_2410_09526.equivNorms_ne_interior_univ`,
  `Papers.arxiv_2410_09526.equivNorms_real_ne_interior_univ`

## Source correspondence

- `intro-a.tex`: Stečkin function cone and perturbation-space proposition (Proposition 1.5,
  lines 155–170), and metric projection well-posedness formulation (Theorem 1.6, lines 172–182).
- `stech-a.tex`: interior prose remark on `\mathcal{N}_0` (line 19), proof of Proposition 1.5
  (lines 97–135), and strong-minimum to metric-distance / metric-projection bridge (lines 148–158).

## Formalization Notes

- Minor prose typo in `stech-a.tex`, line 19 (`arXiv:2410.09526v2`): after observing that
  `\mathcal{N}_0` is open in `\mathcal{N}`, the text writes `\mathcal{N}_0 = \mathcal{N}^\circ`
  ("the interior of `\mathcal{N}`") where `\mathcal{N}_0 = \mathcal{N}_0^\circ` (the interior of
  `\mathcal{N}_0` in `\mathcal{N}`, proved as `interior_equivNorms` in `BoundedSeminorms.lean`) is
  intended. Since `\mathcal{N}` is the ambient metric space, its topological interior is all of
  `\mathcal{N}`, whereas `(0 : BoundedSeminorm E) ∉ equivNorms E` whenever `E` is nontrivial; this
  discrepancy is witnessed by `equivNorms_ne_interior_univ` and `equivNorms_real_ne_interior_univ`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### 1. Seminorm-Shift Evaluation and the Stečkin Function Cone -/

section ConeStructure

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a bounded seminorm `ν : BoundedSeminorm E` on `E × M` via the difference shift
`(p, x) ↦ ν (p - x.1)`. -/
def stechkinEval (M : Set E) (ν : BoundedSeminorm E) (p : E) (x : M) : ℝ :=
  ν (p - x.1)

/-- Unfolding characterization of `stechkinEval`. -/
theorem stechkinEval_def (M : Set E) (ν : BoundedSeminorm E) (p : E) (x : M) :
    stechkinEval M ν p x = ν (p - x.1) := by
  rfl

@[simp, grind =]
theorem stechkinEval_apply (M : Set E) (ν : BoundedSeminorm E) (p : E) (x : M) :
    stechkinEval M ν p x = ν (p - x.1) := by
  rfl

/-- Whenever `M ⊆ E` is nonempty, the difference-shift evaluation `stechkinEval M` is injective on
`BoundedSeminorm E`. -/
theorem stechkinEval_injective {M : Set E} (hM : M.Nonempty) :
    Function.Injective (stechkinEval M) := by
  intro ν₁ ν₂ h
  refine BoundedSeminorm.eq_of_forall_sub_eq hM fun p x hx ↦ ?_
  exact congr_fun (congr_fun h p) ⟨x, hx⟩

variable (E) in
/-- The Stečkin cone of real functions `g : E → E → ℝ` representable as `g p x = ν (p - x)` for
some bounded seminorm `ν : BoundedSeminorm E`. -/
structure StechkinFunctionCone where
  /-- The underlying two-variable real function `(p, x) ↦ g p x` on `E`. -/
  toFun : E → E → ℝ
  /-- Existence of a bounded seminorm `ν` representing `toFun` via `toFun p x = ν (p - x)`. -/
  exists_seminorm : ∃ ν : BoundedSeminorm E, ∀ p x : E, toFun p x = ν (p - x)

namespace StechkinFunctionCone

/-- Coercion of an element of `StechkinFunctionCone E` to a two-argument function `E → E → ℝ`. -/
instance instCoeFun : CoeFun (StechkinFunctionCone E) (fun _ ↦ E → E → ℝ) where
  coe := toFun

/-- Two elements of `StechkinFunctionCone E` are equal if they agree at every `(p, x) : E × E`. -/
@[ext]
theorem ext {g₁ g₂ : StechkinFunctionCone E} (h : ∀ p x : E, g₁ p x = g₂ p x) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
  ext p x
  exact h p x

/-- Extract the unique `BoundedSeminorm E` representing `g : StechkinFunctionCone E`, given
pointwise by `z ↦ g.toFun z 0`. -/
def seminorm (g : StechkinFunctionCone E) : BoundedSeminorm E where
  toSeminorm :=
    { toFun := fun z ↦ g.toFun z 0
      map_zero' := by
        rcases g.exists_seminorm with ⟨ν, hν⟩
        rw [hν 0 0, sub_zero, map_zero]
      add_le' := fun x y ↦ by
        rcases g.exists_seminorm with ⟨ν, hν⟩
        simpa only [hν, sub_zero] using map_add_le_add ν x y
      neg' := fun x ↦ by
        rcases g.exists_seminorm with ⟨ν, hν⟩
        simpa only [hν, sub_zero] using map_neg_eq_map ν x
      smul' := fun r x ↦ by
        rcases g.exists_seminorm with ⟨ν, hν⟩
        simpa only [hν, sub_zero] using map_smul_eq_mul ν r x }
  exists_bound := by
    rcases g.exists_seminorm with ⟨ν, hν⟩
    rcases ν.exists_bound with ⟨C, hC⟩
    refine ⟨C, fun x hx ↦ ?_⟩
    change g.toFun x 0 ≤ C
    rw [hν x 0, sub_zero]
    exact hC x hx

/-- Pointwise formula `g.seminorm z = g z 0` recovering the underlying bounded seminorm. -/
theorem seminorm_def (g : StechkinFunctionCone E) (z : E) :
    g.seminorm z = g z 0 := by
  rfl

/-- Construct the Stečkin cone function `(p, x) ↦ ν (p - x)` associated with a bounded seminorm
`ν : BoundedSeminorm E`. -/
def ofSeminorm (ν : BoundedSeminorm E) : StechkinFunctionCone E where
  toFun p x := ν (p - x)
  exists_seminorm := ⟨ν, fun _ _ ↦ rfl⟩

/-- Unfolding characterization of `StechkinFunctionCone.ofSeminorm`. -/
theorem ofSeminorm_def (ν : BoundedSeminorm E) (p x : E) :
    ofSeminorm ν p x = ν (p - x) := by
  rfl

@[simp, grind =]
theorem seminorm_ofSeminorm (ν : BoundedSeminorm E) :
    (ofSeminorm ν).seminorm = ν := by
  ext z
  simp [seminorm_def, ofSeminorm_def]

@[simp, grind =]
theorem apply_eq_seminorm_sub (g : StechkinFunctionCone E) (p x : E) :
    g p x = g.seminorm (p - x) := by
  rcases g.exists_seminorm with ⟨ν, hν⟩
  change g.toFun p x = g.toFun (p - x) 0
  rw [hν p x, hν (p - x) 0, sub_zero]

@[simp, grind =]
theorem ofSeminorm_seminorm (g : StechkinFunctionCone E) :
    ofSeminorm g.seminorm = g := by
  ext p x
  exact (apply_eq_seminorm_sub g p x).symm

/-- `StechkinFunctionCone.seminorm` is injective. -/
theorem seminorm_injective : Function.Injective (seminorm (E := E)) :=
  Function.LeftInverse.injective ofSeminorm_seminorm

/-- `StechkinFunctionCone.ofSeminorm` is injective. -/
theorem ofSeminorm_injective : Function.Injective (ofSeminorm (E := E)) :=
  Function.LeftInverse.injective seminorm_ofSeminorm

/-- The zero element of `StechkinFunctionCone E`. -/
instance instZero : Zero (StechkinFunctionCone E) where
  zero := ofSeminorm 0

/-- `StechkinFunctionCone E` is inhabited by `0`. -/
instance instInhabited : Inhabited (StechkinFunctionCone E) :=
  ⟨0⟩

/-- Pointwise addition on `StechkinFunctionCone E`. -/
instance instAdd : Add (StechkinFunctionCone E) where
  add g₁ g₂ :=
    { toFun := fun p x ↦ g₁ p x + g₂ p x
      exists_seminorm :=
        ⟨g₁.seminorm + g₂.seminorm, fun p x ↦ by
          simp [apply_eq_seminorm_sub]⟩ }

/-- Nonnegative scalar multiplication on `StechkinFunctionCone E`. -/
instance instSMulNNReal : SMul ℝ≥0 (StechkinFunctionCone E) where
  smul c g :=
    { toFun := fun p x ↦ (c : ℝ) * g p x
      exists_seminorm :=
        ⟨c • g.seminorm, fun p x ↦ by
          simp [apply_eq_seminorm_sub, NNReal.smul_def]⟩ }

@[simp, grind =]
theorem seminorm_zero : (0 : StechkinFunctionCone E).seminorm = 0 :=
  seminorm_ofSeminorm 0

@[simp, grind =]
theorem seminorm_add (g₁ g₂ : StechkinFunctionCone E) :
    (g₁ + g₂).seminorm = g₁.seminorm + g₂.seminorm := by
  ext z
  change g₁ z 0 + g₂ z 0 = g₁.seminorm z + g₂.seminorm z
  simp

@[simp, grind =]
theorem seminorm_smul (c : ℝ≥0) (g : StechkinFunctionCone E) :
    (c • g).seminorm = c • g.seminorm := by
  ext z
  change (c : ℝ) * g z 0 = (c • g.seminorm) z
  simp [NNReal.smul_def]

@[simp, grind =]
theorem ofSeminorm_zero : ofSeminorm (0 : BoundedSeminorm E) = 0 := by rfl

@[simp, grind =]
theorem ofSeminorm_add (ν₁ ν₂ : BoundedSeminorm E) :
    ofSeminorm (ν₁ + ν₂) = ofSeminorm ν₁ + ofSeminorm ν₂ := by
  apply seminorm_injective
  simp

@[simp, grind =]
theorem ofSeminorm_smul (c : ℝ≥0) (ν : BoundedSeminorm E) :
    ofSeminorm (c • ν) = c • ofSeminorm ν := by
  apply seminorm_injective
  simp

/-- Additive commutative monoid structure on `StechkinFunctionCone E`. -/
instance instAddCommMonoid : AddCommMonoid (StechkinFunctionCone E) where
  add_assoc g₁ g₂ g₃ := by apply seminorm_injective; simp [add_assoc]
  zero_add g := by apply seminorm_injective; simp
  add_zero g := by apply seminorm_injective; simp
  nsmul n g := (n : ℝ≥0) • g
  nsmul_zero g := by
    apply seminorm_injective
    change (((0 : ℕ) : ℝ≥0) • g).seminorm = 0
    simp
  nsmul_succ n g := by
    apply seminorm_injective
    change (((n + 1 : ℕ) : ℝ≥0) • g).seminorm = (((n : ℕ) : ℝ≥0) • g).seminorm + g.seminorm
    simp [Nat.cast_add, add_smul]
  add_comm g₁ g₂ := by apply seminorm_injective; simp [add_comm]

/-- Convex cone (`Module ℝ≥0`) structure on `StechkinFunctionCone E`. -/
instance instModuleNNReal : Module ℝ≥0 (StechkinFunctionCone E) where
  one_smul g := by apply seminorm_injective; simp
  mul_smul a b g := by apply seminorm_injective; simp [mul_smul]
  smul_zero a := by apply seminorm_injective; simp
  smul_add a g₁ g₂ := by apply seminorm_injective; simp [smul_add]
  add_smul a b g := by apply seminorm_injective; simp [add_smul]
  zero_smul g := by apply seminorm_injective; simp

/-- Metric space structure on `StechkinFunctionCone E` induced by `seminorm`:
`dist g₁ g₂ = dist g₁.seminorm g₂.seminorm`. -/
noncomputable instance instMetricSpace : MetricSpace (StechkinFunctionCone E) :=
  MetricSpace.induced seminorm seminorm_injective inferInstance

/-- Explicit distance formula on `StechkinFunctionCone E`. -/
theorem dist_def (g₁ g₂ : StechkinFunctionCone E) :
    dist g₁ g₂ = dist g₁.seminorm g₂.seminorm := by
  rfl

@[simp, grind =]
theorem dist_ofSeminorm (ν₁ ν₂ : BoundedSeminorm E) :
    dist (ofSeminorm ν₁) (ofSeminorm ν₂) = dist ν₁ ν₂ := by
  simp [dist_def]

/-- Right translation invariance of the metric on `StechkinFunctionCone E`. -/
@[simp, grind =]
theorem dist_add_right (g₁ g₂ h : StechkinFunctionCone E) :
    dist (g₁ + h) (g₂ + h) = dist g₁ g₂ := by
  simp [dist_def]

/-- Left translation invariance of the metric on `StechkinFunctionCone E`. -/
@[simp, grind =]
theorem dist_add_left (h g₁ g₂ : StechkinFunctionCone E) :
    dist (h + g₁) (h + g₂) = dist g₁ g₂ := by
  simp [dist_def]

/-- Positive homogeneity of the metric on `StechkinFunctionCone E` under `ℝ≥0`-scaling. -/
theorem dist_smul (c : ℝ≥0) (g₁ g₂ : StechkinFunctionCone E) :
    dist (c • g₁) (c • g₂) = (c : ℝ) * dist g₁ g₂ := by
  simp [dist_def, BoundedSeminorm.dist_smul]

/-- Evaluate `g : StechkinFunctionCone E` at parameter `p : E` and point `x : M`. -/
def evalOn (M : Set E) (g : StechkinFunctionCone E) (p : E) (x : M) : ℝ :=
  g.toFun p x.1

/-- Unfolding characterization of `StechkinFunctionCone.evalOn`. -/
theorem evalOn_def (M : Set E) (g : StechkinFunctionCone E) (p : E) (x : M) :
    evalOn M g p x = g.toFun p x.1 := by
  rfl

@[simp, grind =]
theorem evalOn_apply (M : Set E) (g : StechkinFunctionCone E) (p : E) (x : M) :
    evalOn M g p x = g.seminorm (p - x.1) := by
  exact apply_eq_seminorm_sub g p x.1

/-- Agreement between `StechkinFunctionCone.evalOn M g` and `stechkinEval M g.seminorm`. -/
theorem evalOn_eq_stechkinEval (M : Set E) (g : StechkinFunctionCone E) :
    evalOn M g = stechkinEval M g.seminorm := by
  ext p x
  simp

/-- Whenever `M ⊆ E` is nonempty, `StechkinFunctionCone.evalOn M` is injective. -/
theorem evalOn_injective {M : Set E} (hM : M.Nonempty) :
    Function.Injective (evalOn M) := by
  intro g₁ g₂ h
  apply seminorm_injective
  apply stechkinEval_injective hM
  simpa only [← evalOn_eq_stechkinEval] using h

end StechkinFunctionCone

/-- Isometric equivalence `BoundedSeminorm E ≃ᵢ StechkinFunctionCone E` sending `ν` to
`(p, x) ↦ ν (p - x)` and recovering `ν` via `g ↦ g.seminorm`. -/
noncomputable def BoundedSeminorm.toStechkinFunctionCone :
    BoundedSeminorm E ≃ᵢ StechkinFunctionCone E where
  toFun := StechkinFunctionCone.ofSeminorm
  invFun := StechkinFunctionCone.seminorm
  left_inv := StechkinFunctionCone.seminorm_ofSeminorm
  right_inv := StechkinFunctionCone.ofSeminorm_seminorm
  isometry_toFun := Isometry.of_dist_eq fun ν₁ ν₂ ↦ StechkinFunctionCone.dist_ofSeminorm ν₁ ν₂

@[simp, grind =]
theorem BoundedSeminorm.toStechkinFunctionCone_apply (ν : BoundedSeminorm E) :
    BoundedSeminorm.toStechkinFunctionCone ν = StechkinFunctionCone.ofSeminorm ν := by
  rfl

@[simp, grind =]
theorem BoundedSeminorm.toStechkinFunctionCone_symm_apply (g : StechkinFunctionCone E) :
    BoundedSeminorm.toStechkinFunctionCone.symm g = g.seminorm := by
  rfl

/-- Completeness of `StechkinFunctionCone E` inherited isometrically from `BoundedSeminorm E`. -/
instance StechkinFunctionCone.instCompleteSpace : CompleteSpace (StechkinFunctionCone E) := by
  exact (BoundedSeminorm.toStechkinFunctionCone (E := E)).symm.completeSpace

end ConeStructure

/-! ### 2. Metric Distance, Metric Projection Sets, and Infimum Helpers -/

section MetricProjection

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distance `inf_{x ∈ M} ν (p - x)` from `p : E` to `M ⊆ E` with respect to a bounded seminorm
`ν : BoundedSeminorm E`. -/
noncomputable def metricDist (ν : BoundedSeminorm E) (p : E) (M : Set E) : ℝ :=
  sInf ((fun x : E ↦ ν (p - x)) '' M)

/-- Unfolding characterization of `metricDist`. -/
theorem metricDist_def (ν : BoundedSeminorm E) (p : E) (M : Set E) :
    metricDist ν p M = sInf ((fun x : E ↦ ν (p - x)) '' M) := by
  rfl

/-- `metricDist ν p M` is always nonnegative. -/
theorem metricDist_nonneg (ν : BoundedSeminorm E) (p : E) (M : Set E) :
    0 ≤ metricDist ν p M := by
  rw [metricDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact apply_nonneg ν (p - x)

private lemma bddBelow_sub_image (ν : BoundedSeminorm E) (p : E) (M : Set E) :
    BddBelow ((fun x : E ↦ ν (p - x)) '' M) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact apply_nonneg ν (p - x)⟩

/-- Upper bound `metricDist ν p M ≤ ν (p - x)` for every `x ∈ M`. -/
theorem metricDist_le_of_mem {ν : BoundedSeminorm E} {p x : E} {M : Set E} (hx : x ∈ M) :
    metricDist ν p M ≤ ν (p - x) :=
  csInf_le (bddBelow_sub_image ν p M) ⟨x, hx, rfl⟩

/-- When `p ∈ M`, the seminorm distance `metricDist ν p M` vanishes. -/
theorem metricDist_eq_zero_of_mem {ν : BoundedSeminorm E} {p : E} {M : Set E} (hp : p ∈ M) :
    metricDist ν p M = 0 := by
  apply le_antisymm
  · have h := metricDist_le_of_mem (ν := ν) (p := p) hp
    rwa [sub_self, map_zero] at h
  · exact metricDist_nonneg ν p M

/-- Metric projection set `{x ∈ M | ∀ y ∈ M, ν (p - x) ≤ ν (p - y)}` of `p : E` onto `M ⊆ E`
with respect to a bounded seminorm `ν : BoundedSeminorm E`. -/
def metricProjSet (ν : BoundedSeminorm E) (M : Set E) (p : E) : Set E :=
  {x ∈ M | ∀ y ∈ M, ν (p - x) ≤ ν (p - y)}

/-- Unfolding characterization of `metricProjSet`. -/
theorem metricProjSet_def (ν : BoundedSeminorm E) (M : Set E) (p : E) :
    metricProjSet ν M p = {x ∈ M | ∀ y ∈ M, ν (p - x) ≤ ν (p - y)} := by
  rfl

@[simp, grind =]
theorem mem_metricProjSet_iff {ν : BoundedSeminorm E} {M : Set E} {p x : E} :
    x ∈ metricProjSet ν M p ↔ x ∈ M ∧ ∀ y ∈ M, ν (p - x) ≤ ν (p - y) := by
  rfl

/-- Characterization of `metricProjSet ν M p` by exact attainment of `metricDist ν p M`. -/
theorem mem_metricProjSet_iff_eq_metricDist {ν : BoundedSeminorm E} {M : Set E} {p x : E} :
    x ∈ metricProjSet ν M p ↔ x ∈ M ∧ ν (p - x) = metricDist ν p M := by
  constructor
  · rintro ⟨hxM, hmin⟩
    refine ⟨hxM, le_antisymm ?_ (metricDist_le_of_mem hxM)⟩
    rw [metricDist_def]
    refine le_csInf ⟨ν (p - x), x, hxM, rfl⟩ ?_
    rintro _ ⟨y, hyM, rfl⟩
    exact hmin y hyM
  · rintro ⟨hxM, hxeq⟩
    refine ⟨hxM, fun y hyM ↦ ?_⟩
    rw [hxeq]
    exact metricDist_le_of_mem hyM

private lemma range_sub_subtype_eq_image (M : Set E) (ν : BoundedSeminorm E) (p : E) :
    Set.range (fun x : M ↦ ν (p - x.1)) = (fun x : E ↦ ν (p - x)) '' M := by
  ext r
  simp

private lemma iInf_coe_eq_coe_sInf_range {α : Type*} [Nonempty α] {φ : α → ℝ}
    (hbdd : BddBelow (Set.range φ)) :
    (⨅ x : α, (φ x : EReal)) = ((sInf (Set.range φ) : ℝ) : EReal) := by
  have hle : ((sInf (Set.range φ) : ℝ) : EReal) ≤ ⨅ x : α, (φ x : EReal) :=
    le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, rfl⟩)
  apply le_antisymm ?_ hle
  generalize hv : (⨅ x : α, (φ x : EReal)) = v
  rw [hv] at hle
  cases v with
  | bot => exact bot_le
  | top =>
    let x₀ : α := Classical.arbitrary α
    have htop : (⊤ : EReal) ≤ (φ x₀ : EReal) := hv ▸ iInf_le (fun x : α ↦ (φ x : EReal)) x₀
    exact absurd (top_unique htop) (EReal.coe_ne_top _)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine le_csInf (Set.range_nonempty φ) ?_
    rintro _ ⟨x, rfl⟩
    have hrx : (r : EReal) ≤ (φ x : EReal) := hv ▸ iInf_le (fun y : α ↦ (φ y : EReal)) x
    exact EReal.coe_le_coe_iff.mp hrx

/-- On a nonempty set `M ⊆ E`, the extended-real infimum `⨅ x : M, (ν (p - x.1) : EReal)` coincides
with `(metricDist ν p M : EReal)`. -/
theorem iInf_coe_sub_eq_metricDist {M : Set E} (hM : M.Nonempty) (ν : BoundedSeminorm E) (p : E) :
    (⨅ x : M, (ν (p - x.1) : EReal)) = (metricDist ν p M : EReal) := by
  have : Nonempty M := hM.to_subtype
  have hrange := range_sub_subtype_eq_image M ν p
  have hbdd : BddBelow (Set.range (fun x : M ↦ ν (p - x.1))) := by
    rw [hrange]
    exact bddBelow_sub_image ν p M
  rw [iInf_coe_eq_coe_sInf_range hbdd, hrange, metricDist_def]

private lemma mem_epsArgmin_zero_add_stechkinEval_iff {M : Set E} (hM : M.Nonempty)
    (ν : BoundedSeminorm E) (p : E) (δ : ℝ) (x : M) :
    x ∈ epsArgmin (fun y : M ↦ (0 : EReal) + (stechkinEval M ν p y : EReal)) δ ↔
      ν (p - x.1) ≤ metricDist ν p M + δ := by
  simp only [mem_epsArgmin_iff, zero_add, stechkinEval_apply, iInf_coe_sub_eq_metricDist hM ν p,
    ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- Equivalence between `IsStrongMin` for the zero-perturbed Stečkin objective
`x ↦ (0 : EReal) + (stechkinEval M ν p x : EReal)` and `IsStrongMin` for `x ↦ (ν (p - x.1) : EReal)`
on `M`. -/
theorem isStrongMin_zero_add_stechkinEval_iff {M : Set E} {ν : BoundedSeminorm E} {p : E}
    {x₀ : M} :
    IsStrongMin (fun x : M ↦ (0 : EReal) + (stechkinEval M ν p x : EReal)) x₀ ↔
      IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀ := by
  simp only [zero_add, stechkinEval_apply]

/-- Equivalence between `IsStrongMin` for `x ↦ (0 : EReal) + (g.evalOn M p x : EReal)` and
`IsStrongMin` for `x ↦ (g.seminorm (p - x.1) : EReal)` on `M`. -/
theorem isStrongMin_zero_add_evalOn_iff {M : Set E} {g : StechkinFunctionCone E} {p : E}
    {x₀ : M} :
    IsStrongMin (fun x : M ↦ (0 : EReal) + (g.evalOn M p x : EReal)) x₀ ↔
      IsStrongMin (fun x : M ↦ (g.seminorm (p - x.1) : EReal)) x₀ := by
  simp only [zero_add, StechkinFunctionCone.evalOn_apply]

/-- A strong minimum `x₀ : M` of `x ↦ (ν (p - x.1) : EReal)` attains `metricDist ν p M`. -/
theorem IsStrongMin.eq_metricDist {M : Set E} {ν : BoundedSeminorm E} {p : E} {x₀ : M}
    (h : IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀) :
    ν (p - x₀.1) = metricDist ν p M := by
  have hlsc : LowerSemicontinuous (fun x : M ↦ (ν (p - x.1) : EReal)) := by
    refine (continuous_coe_real_ereal.comp ?_).lowerSemicontinuous
    exact ν.continuous.comp (continuous_const.sub continuous_subtype_val)
  have heq : (ν (p - x₀.1) : EReal) = (metricDist ν p M : EReal) :=
    (h.eq_iInf hlsc).trans (iInf_coe_sub_eq_metricDist ⟨x₀.1, x₀.2⟩ ν p)
  exact EReal.coe_eq_coe_iff.mp heq

/-- A strong minimum `x₀ : M` of `x ↦ (ν (p - x.1) : EReal)` belongs to `metricProjSet ν M p`. -/
theorem IsStrongMin.mem_metricProjSet {M : Set E} {ν : BoundedSeminorm E} {p : E} {x₀ : M}
    (h : IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀) :
    x₀.1 ∈ metricProjSet ν M p :=
  mem_metricProjSet_iff_eq_metricDist.mpr ⟨x₀.2, h.eq_metricDist⟩

/-- Every sequence `u : ℕ → E` in `M` with `ν (p - u n) → metricDist ν p M` converges to the strong
minimum `x₀.1` in `E`. -/
theorem IsStrongMin.tendsto_of_tendsto_metricDist {M : Set E} {ν : BoundedSeminorm E} {p : E}
    {x₀ : M} (h : IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀) {u : ℕ → E}
    (huM : ∀ n, u n ∈ M)
    (hu_min : Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M))) :
    Tendsto u atTop (𝓝 x₀.1) := by
  let uSub : ℕ → M := fun n ↦ ⟨u n, huM n⟩
  have hu_ereal : Tendsto (fun n ↦ (ν (p - (uSub n).1) : EReal)) atTop
      (𝓝 (⨅ x : M, (ν (p - x.1) : EReal))) := by
    rw [iInf_coe_sub_eq_metricDist ⟨x₀.1, x₀.2⟩ ν p]
    exact EReal.tendsto_coe.mpr hu_min
  exact (continuous_subtype_val.tendsto x₀).comp (isStrongMin_iff.mp h uSub hu_ereal)

/-- Every sequence `u : ℕ → E` in `M` with `ν (p - u n) → metricDist ν p M` satisfies
`ν (u n - x₀.1) → 0` when `x₀` is a strong minimum. -/
theorem IsStrongMin.tendsto_seminorm_sub_of_tendsto_metricDist {M : Set E} {ν : BoundedSeminorm E}
    {p : E} {x₀ : M} (h : IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀) {u : ℕ → E}
    (huM : ∀ n, u n ∈ M)
    (hu_min : Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M))) :
    Tendsto (fun n ↦ ν (u n - x₀.1)) atTop (𝓝 0) := by
  have hu := h.tendsto_of_tendsto_metricDist huM hu_min
  have hsub : Tendsto (fun n ↦ u n - x₀.1) atTop (𝓝 (x₀.1 - x₀.1)) := hu.sub tendsto_const_nhds
  rw [sub_self] at hsub
  have hcomp : Tendsto (fun n ↦ ν (u n - x₀.1)) atTop (𝓝 (ν 0)) :=
    (ν.continuous.tendsto 0).comp hsub
  rwa [map_zero] at hcomp

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space `E`, if `x₀ : M` is a strong minimum of `x ↦ (ν (p - x.1) : EReal)`, then the
metric projection set `metricProjSet ν M p` equals the singleton `{x₀.1}`. -/
theorem IsStrongMin.metricProjSet_eq_singleton {M : Set E} {ν : BoundedSeminorm E} {p : E}
    {x₀ : M} (h : IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀) :
    metricProjSet ν M p = {x₀.1} := by
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    obtain ⟨hyM, hyeq⟩ := mem_metricProjSet_iff_eq_metricDist.mp hy
    have hconst : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 x₀.1) :=
      h.tendsto_of_tendsto_metricDist (fun _ ↦ hyM) (hyeq ▸ tendsto_const_nhds)
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  · rintro rfl
    exact h.mem_metricProjSet

/-- Bridge from strong minimization of `x ↦ (ν (p - x.1) : EReal)` on `M` to distance attainment,
single-valuedness of `metricProjSet ν M p`, and convergence of minimizing sequences in both ambient
norm and `ν`. -/
theorem IsStrongMin.eq_metricDist_and_metricProjSet_eq_singleton {M : Set E}
    {ν : BoundedSeminorm E} {p : E} {x₀ : M}
    (h : IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀) :
    ν (p - x₀.1) = metricDist ν p M ∧
      metricProjSet ν M p = {x₀.1} ∧
      ∀ u : ℕ → E, (∀ n, u n ∈ M) →
        Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M)) →
          Tendsto u atTop (𝓝 x₀.1) ∧ Tendsto (fun n ↦ ν (u n - x₀.1)) atTop (𝓝 0) :=
  ⟨h.eq_metricDist, h.metricProjSet_eq_singleton, fun _ huM hu_min ↦
    ⟨h.tendsto_of_tendsto_metricDist huM hu_min,
      h.tendsto_seminorm_sub_of_tendsto_metricDist huM hu_min⟩⟩

/-- When `ν ∈ equivNorms E` is an equivalent norm, `x₀ : M` is a strong minimum of
`x ↦ (ν (p - x.1) : EReal)` if and only if every sequence `u : ℕ → M` with
`ν (p - (u n).1) → metricDist ν p M` converges to `x₀` in `ν` (`ν ((u n).1 - x₀.1) → 0`). -/
theorem isStrongMin_iff_tendsto_seminorm_of_mem_equivNorms {M : Set E} {ν : BoundedSeminorm E}
    {p : E} {x₀ : M} (hν : ν ∈ equivNorms E) :
    IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) x₀ ↔
      ∀ u : ℕ → M,
        Tendsto (fun n ↦ ν (p - (u n).1)) atTop (𝓝 (metricDist ν p M)) →
          Tendsto (fun n ↦ ν ((u n).1 - x₀.1)) atTop (𝓝 0) := by
  constructor
  · intro h u hu_min
    exact (tendsto_sub_zero_iff_of_mem_equivNorms hν).mpr
      (h.tendsto_of_tendsto_metricDist (fun n ↦ (u n).2) hu_min)
  · intro h
    rw [isStrongMin_iff]
    intro u hu_ereal
    rw [iInf_coe_sub_eq_metricDist ⟨x₀.1, x₀.2⟩ ν p, EReal.tendsto_coe] at hu_ereal
    have hu_val : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x₀.1) :=
      (tendsto_sub_zero_iff_of_mem_equivNorms hν).mp (h u hu_ereal)
    exact tendsto_subtype_rng.mpr hu_val

end Normed

end MetricProjection

/-! ### 3. The Stečkin Perturbation Space -/

section StechkinPerturbationSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Small-diameter perturbation step at `p ∈ M`: adding `(ε / 2) • normBoundedSeminorm E`
concentrates the `δ`-argmin set inside the closed ball of radius `ε / 4` around `⟨p, hp⟩`. -/
private lemma exists_stechkin_perturbation_of_mem {M : Set E} (hM_ne : M.Nonempty) {p : E}
    (hp : p ∈ M) {ε : ℝ} (hε : 0 < ε) (ν : BoundedSeminorm E) :
    ∃ δ > 0, ∃ ν' : BoundedSeminorm E,
      dist ν ν' < ε ∧
        Metric.ediam
          (epsArgmin (fun x : M ↦ (0 : EReal) + (stechkinEval M ν' p x : EReal)) δ) <
          ENNReal.ofReal ε := by
  let η : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  let ν' : BoundedSeminorm E := ν + η • normBoundedSeminorm E
  let δ : ℝ := (ε / 2) * (ε / 4)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ν', ?_, ?_⟩
  · rw [dist_comm]
    exact (dist_add_smul_normBoundedSeminorm_le ν η).trans_lt (half_lt_self hε)
  · have hsub : epsArgmin (fun x : M ↦ (0 : EReal) + (stechkinEval M ν' p x : EReal)) δ ⊆
        Metric.closedBall (⟨p, hp⟩ : M) (ε / 4) := by
      intro x hx
      rw [mem_epsArgmin_zero_add_stechkinEval_iff hM_ne ν' p δ x,
        metricDist_eq_zero_of_mem hp, zero_add] at hx
      have hlow : (ε / 2) * ‖p - x.1‖ ≤ ν' (p - x.1) := by
        have hν'_eq : ν' (p - x.1) = ν (p - x.1) + (ε / 2) * ‖p - x.1‖ := by
          simp [ν', NNReal.smul_def, show (η : ℝ) = ε / 2 from rfl]
        rw [hν'_eq]
        linarith [apply_nonneg ν (p - x.1)]
      have hnorm : ‖p - x.1‖ ≤ ε / 4 :=
        le_of_mul_le_mul_left (hlow.trans hx) (half_pos hε)
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      exact hnorm
    refine (ediam_le_of_subset_closedBall hsub (by positivity)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- Small-diameter perturbation step at a parameter `p ∉ M`: first shift `ν` into `equivNorms E` so
its infimum on `K = (p - ·) '' M` is strictly positive, then apply the Stečkin renorming lemma on
`K`. -/
private lemma exists_stechkin_perturbation_of_notMem {M : Set E} (hM_ne : M.Nonempty)
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M) {p : E}
    (hp : p ∉ M) {ε : ℝ} (hε : 0 < ε) (ν : BoundedSeminorm E) :
    ∃ δ > 0, ∃ ν' : BoundedSeminorm E,
      dist ν ν' < ε ∧
        Metric.ediam
          (epsArgmin (fun x : M ↦ (0 : EReal) + (stechkinEval M ν' p x : EReal)) δ) <
          ENNReal.ofReal ε := by
  let η : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hη : 0 < η := NNReal.coe_pos.mp (half_pos hε)
  let νTilde : BoundedSeminorm E := ν + η • normBoundedSeminorm E
  have hνTilde_mem : νTilde ∈ equivNorms E := add_smul_normBoundedSeminorm_mem_equivNorms ν hη
  have hdist_tilde : dist ν νTilde ≤ ε / 2 := by
    rw [dist_comm]
    exact dist_add_smul_normBoundedSeminorm_le ν η
  let K : Set E := (fun x : E ↦ p - x) '' M
  have hK_ne : K.Nonempty := hM_ne.image _
  have hK_eq_preimage : K = (fun z : E ↦ p - z) ⁻¹' M := by
    ext z
    constructor
    · rintro ⟨x, hxM, rfl⟩
      rw [Set.mem_preimage]
      simpa only [sub_sub_cancel] using hxM
    · intro hpz
      exact ⟨p - z, hpz, sub_sub_cancel p z⟩
  have hK_closed : IsClosed K := by
    rw [hK_eq_preimage]
    exact hM_closed.preimage (continuous_const.sub continuous_id)
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨x, hxM, rfl⟩ _ ⟨y, hyM, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hM_conv hxM hyM ha hb hab, ?_⟩
    calc
      p - (a • x + b • y) = (a + b) • p - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (p - x) + b • (p - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hK_bdd : Bornology.IsBounded K := by
    rcases isBounded_iff_forall_norm_le.mp hM_bdd with ⟨B, hB⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖ + B, ?_⟩
    rintro _ ⟨x, hxM, rfl⟩
    exact (norm_sub_le p x).trans (add_le_add le_rfl (hB x hxM))
  have h0_notMem : (0 : E) ∉ K := by
    rintro ⟨x, hxM, hpx⟩
    have hxp : x = p := (sub_eq_zero.mp hpx).symm
    exact hp (hxp ▸ hxM)
  have hinf_pos : 0 < sInf (νTilde '' K) :=
    sInf_image_pos_of_mem_equivNorms hK_ne hK_closed h0_notMem hνTilde_mem
  obtain ⟨ν', hdist', δ, hδ, hediam⟩ :=
    exists_boundedSeminorm_ediam_lt_of_pos_inf hK_ne hK_closed hK_conv hK_bdd νTilde hinf_pos
      (half_pos hε)
  refine ⟨δ, hδ, ν', ?_, ?_⟩
  · calc
      dist ν ν' ≤ dist ν νTilde + dist νTilde ν' := dist_triangle ν νTilde ν'
      _ = dist ν νTilde + dist ν' νTilde := by rw [dist_comm νTilde ν']
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdist_tilde hdist'
      _ = ε := add_halves ε
  · have hK_inf : sInf (ν' '' K) = metricDist ν' p M := by
      rw [metricDist_def, Set.image_image]
    have hediam_le :
        Metric.ediam (epsArgmin (fun x : M ↦ (0 : EReal) + (stechkinEval M ν' p x : EReal)) δ) ≤
          Metric.ediam {z ∈ K | ν' z ≤ sInf (ν' '' K) + δ} := by
      refine Metric.ediam_le fun x hx y hy ↦ ?_
      rw [mem_epsArgmin_zero_add_stechkinEval_iff hM_ne ν' p δ, ← hK_inf] at hx hy
      have hxK : p - x.1 ∈ {z ∈ K | ν' z ≤ sInf (ν' '' K) + δ} := ⟨⟨x.1, x.2, rfl⟩, hx⟩
      have hyK : p - y.1 ∈ {z ∈ K | ν' z ≤ sInf (ν' '' K) + δ} := ⟨⟨y.1, y.2, rfl⟩, hy⟩
      have heq_edist : edist x y = edist (p - x.1) (p - y.1) := by
        rw [edist_dist, edist_dist, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        congr 1
        have hsub : (p - x.1) - (p - y.1) = -(x.1 - y.1) := by abel
        rw [hsub, norm_neg]
      rw [heq_edist]
      exact Metric.edist_le_ediam_of_mem hxK hyK
    exact lt_trans (lt_of_le_of_lt hediam_le hediam)
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

/-- For any nonempty, closed, convex, and bounded subset `M` of a real normed space `E`, the
bounded-seminorm cone `BoundedSeminorm E` acting via `stechkinEval M` forms a perturbation space for
the zero objective on `E × M`. -/
theorem isPerturbationSpace_stechkinEval {M : Set E} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M) :
    IsPerturbationSpace (fun (_ : E) (_ : M) ↦ (0 : EReal)) (stechkinEval M) where
  dist_add_right := BoundedSeminorm.dist_add_right
  eval_zero p x := by simp
  eval_add ν₁ ν₂ p x := by simp
  eval_smul c ν p x := by simp [NNReal.smul_def]
  uniformContinuous ν p :=
    ν.uniformContinuous.comp (uniformContinuous_const.sub uniformContinuous_subtype_val)
  bounded ν p := by
    rcases isBounded_iff_forall_norm_le.mp hM_bdd with ⟨B, hB⟩
    refine ⟨dist ν 0 * (‖p‖ + max B 0), fun x ↦ ?_⟩
    rw [stechkinEval_apply, abs_of_nonneg (apply_nonneg ν _)]
    have hnorm : ‖p - x.1‖ ≤ ‖p‖ + max B 0 :=
      (norm_sub_le p x.1).trans (add_le_add le_rfl ((hB x.1 x.2).trans (le_max_left B 0)))
    exact (ν.apply_le_dist_zero_mul_norm (p - x.1)).trans
      (mul_le_mul_of_nonneg_left hnorm dist_nonneg)
  continuous_buc ν p ε hε := by
    refine ⟨ε / (dist ν 0 + 1), div_pos hε (by positivity), fun q hqp x ↦ ?_⟩
    simp only [stechkinEval_apply]
    have hsub : (q - x.1) - (p - x.1) = q - p := by abel
    calc
      |ν (q - x.1) - ν (p - x.1)| ≤ dist ν 0 * ‖(q - x.1) - (p - x.1)‖ :=
        ν.abs_sub_apply_le_dist_zero_mul_norm _ _
      _ = dist ν 0 * dist q p := by rw [hsub, dist_eq_norm]
      _ ≤ (dist ν 0 + 1) * dist q p := by
        gcongr
        linarith
      _ < (dist ν 0 + 1) * (ε / (dist ν 0 + 1)) :=
        mul_lt_mul_of_pos_left hqp (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  lipschitz_eval p := by
    rcases isBounded_iff_forall_norm_le.mp hM_bdd with ⟨B, hB⟩
    let c : ℝ := ‖p‖ + max B 0 + 1
    refine ⟨c, by positivity, fun ν₁ ν₂ x ↦ ?_⟩
    simp only [stechkinEval_apply]
    have hnorm : ‖p - x.1‖ ≤ c := by
      have h1 : ‖p - x.1‖ ≤ ‖p‖ + max B 0 :=
        (norm_sub_le p x.1).trans (add_le_add le_rfl ((hB x.1 x.2).trans (le_max_left B 0)))
      dsimp [c]
      linarith
    calc
      |ν₁ (p - x.1) - ν₂ (p - x.1)| ≤ dist ν₁ ν₂ * ‖p - x.1‖ :=
        BoundedSeminorm.abs_sub_le_dist_mul_norm ν₁ ν₂ (p - x.1)
      _ ≤ dist ν₁ ν₂ * c := mul_le_mul_of_nonneg_left hnorm dist_nonneg
      _ = c * dist ν₁ ν₂ := mul_comm _ _
  perturbs p ε hε ν := by
    by_cases hp : p ∈ M
    · exact exists_stechkin_perturbation_of_mem hM_ne hp hε ν
    · exact exists_stechkin_perturbation_of_notMem hM_ne hM_closed hM_conv hM_bdd hp hε ν

/-- For any nonempty, closed, convex, and bounded subset `M` of a real normed space `E`, the
Stečkin function cone `StechkinFunctionCone E` acting via `StechkinFunctionCone.evalOn M` forms a
perturbation space for the zero objective on `E × M`. -/
theorem isPerturbationSpace_stechkinFunctionCone {M : Set E} (hM_ne : M.Nonempty)
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M) :
    IsPerturbationSpace (fun (_ : E) (_ : M) ↦ (0 : EReal))
      (StechkinFunctionCone.evalOn M) := by
  have hEval := isPerturbationSpace_stechkinEval hM_ne hM_closed hM_conv hM_bdd
  refine
    { dist_add_right := StechkinFunctionCone.dist_add_right
      eval_zero := fun p x ↦ by simp
      eval_add := fun g₁ g₂ p x ↦ by simp
      eval_smul := fun c g p x ↦ by simp [NNReal.smul_def]
      uniformContinuous := fun g p ↦ by
        rw [StechkinFunctionCone.evalOn_eq_stechkinEval]
        exact hEval.uniformContinuous g.seminorm p
      bounded := fun g p ↦ by
        rw [StechkinFunctionCone.evalOn_eq_stechkinEval]
        exact hEval.bounded g.seminorm p
      continuous_buc := fun g p ε hε ↦ by
        rw [StechkinFunctionCone.evalOn_eq_stechkinEval]
        exact hEval.continuous_buc g.seminorm p ε hε
      lipschitz_eval := fun p ↦ by
        obtain ⟨c, hc, hlip⟩ := hEval.lipschitz_eval p
        refine ⟨c, hc, fun g₁ g₂ x ↦ ?_⟩
        simpa only [StechkinFunctionCone.evalOn_apply, StechkinFunctionCone.dist_def,
          stechkinEval_apply] using hlip g₁.seminorm g₂.seminorm x
      perturbs := fun p ε hε g ↦ ?_ }
  obtain ⟨δ, hδ, ν', hdist, hediam⟩ := hEval.perturbs p ε hε g.seminorm
  refine ⟨δ, hδ, StechkinFunctionCone.ofSeminorm ν', ?_, ?_⟩
  · simpa only [StechkinFunctionCone.dist_def, StechkinFunctionCone.seminorm_ofSeminorm] using hdist
  · simpa only [StechkinFunctionCone.evalOn_apply, StechkinFunctionCone.seminorm_ofSeminorm,
      stechkinEval_apply] using hediam

end StechkinPerturbationSpace

/-! ### 4. Nontrivial Interior Witness on `BoundedSeminorm` -/

section InteriorWitness

/-- On any nontrivial real normed space `E`, the cone `equivNorms E` of equivalent norms is strictly
smaller than `interior (Set.univ : Set (BoundedSeminorm E))`, witnessed by
`(0 : BoundedSeminorm E)`. -/
theorem equivNorms_ne_interior_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    equivNorms E ≠ interior (Set.univ : Set (BoundedSeminorm E)) := by
  intro h
  apply zero_notMem_equivNorms (E := E)
  rw [h, interior_univ]
  exact mem_univ 0

/-- Concrete specialization on `ℝ`: the cone `equivNorms ℝ` of equivalent norms does not equal
`interior (Set.univ : Set (BoundedSeminorm ℝ))`. -/
theorem equivNorms_real_ne_interior_univ :
    equivNorms ℝ ≠ interior (Set.univ : Set (BoundedSeminorm ℝ)) :=
  equivNorms_ne_interior_univ

end InteriorWitness

end Papers.arxiv_2410_09526
