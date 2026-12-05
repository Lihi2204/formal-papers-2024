module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12387.CubeOrthogonality
public import Papers.arxiv_2410_12387.ThinThreeDim

/-!
# Dimension Lifting, Cartesian Products, and Affine Dimension Bounds

Formalization of Section 5 (`\label{sec:higher}`) of Kolountzakis, Lev, and Matolcsi,
*Maximality and completeness of orthogonal exponentials on the cube* (`arXiv:2410.12387`):
lifting maximal incomplete orthogonal exponential sets for the closed centered unit cube
$Q = [-\frac{1}{2}, \frac{1}{2}]^d$ to higher dimensions via both the $\Gamma = A \cup B$
construction and Cartesian products, existence of maximal incomplete orthogonal sets in all
dimensions $d \ge 3$, and the affine dimension problem with the $k = 2q + r$ construction for
$d = 3q + r$.

## Main declarations

* `MeasureTheory.concatVec`, `MeasureTheory.concatSet`,
  `MeasureTheory.fourierMeasure_closedCenteredCube_concatVec`,
  `MeasureTheory.concatVec_mem_cubeZeroSet_iff`: concatenation of Euclidean vectors and sets via
  `EuclideanSpace.finAddEquivProd`.
* `MeasureTheory.liftSetA`, `MeasureTheory.liftSetB`, `MeasureTheory.liftGamma`,
  `MeasureTheory.disjoint_liftSetA_liftSetB`, `MeasureTheory.isOrthogonalExpSet_liftGamma`,
  `MeasureTheory.isMaximalOrthogonalExpSet_liftGamma`,
  `MeasureTheory.not_isSpectrumExpSet_liftGamma`,
  `MeasureTheory.isMaximalOrthogonalExpSet_and_not_isSpectrumExpSet_liftGamma`: lifting a
  maximal incomplete orthogonal exponential set from $\mathbb{R}^n$ to $\mathbb{R}^{n + m}$.
* `MeasureTheory.isOrthogonalExpSet_concatSet`,
  `MeasureTheory.isMaximalOrthogonalExpSet_concatSet`,
  `MeasureTheory.spectralSum_closedCenteredCube_concatSet`,
  `MeasureTheory.isSpectrumExpSet_concatSet_iff`: Cartesian product preservation of maximality
  and completeness (`\label{thm:maxprod}`).
* `MeasureTheory.exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_of_three_le`: existence
  of maximal incomplete orthogonal exponential sets for `closedCenteredCube d` in all dimensions
  $d \ge 3$.
* `MeasureTheory.affineDim`, `MeasureTheory.minimalAffineDim`,
  `MeasureTheory.minimalAffineDim_le_of_witness`,
  `MeasureTheory.isCoveredByFiniteAffineSubspacesOfDim_concatSet`,
  `MeasureTheory.thinProduct`,
  `MeasureTheory.exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_affineDim_le`,
  `MeasureTheory.minimalAffineDim_le_two_mul_div_three_add_mod`: affine dimension, product
  subspace-cover bound, and the $k = 2q + r$ witness for $d = 3q + r$.

## Source correspondence

* `main.tex` (`arXiv:2410.12387`), §5 (`\label{sec:higher}`,
  lines 637–821):
  * Unlabelled lifting construction and theorem (lines 646–732): `liftSetA`, `liftSetB`,
    `liftGamma`, `disjoint_liftSetA_liftSetB`, `isOrthogonalExpSet_liftGamma`,
    `isMaximalOrthogonalExpSet_liftGamma`, `not_isSpectrumExpSet_liftGamma`,
    `isMaximalOrthogonalExpSet_and_not_isSpectrumExpSet_liftGamma`.
  * Product theorem (`\label{thm:maxprod}`, lines 745–787): `isOrthogonalExpSet_concatSet`,
    `isMaximalOrthogonalExpSet_concatSet`, `isSpectrumExpSet_concatSet_iff`.
  * Higher-dimensional existence (lines 639–641):
    `exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_of_three_le`.
  * Affine dimension problem and $d = 3q + r$, $k = 2q + r$ construction (lines 795–820):
    `affineDim`, `minimalAffineDim`, `minimalAffineDim_le_of_witness`,
    `isCoveredByFiniteAffineSubspacesOfDim_concatSet`, `thinProduct`,
    `exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_affineDim_le`,
    `minimalAffineDim_le_two_mul_div_three_add_mod`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-! ### 1. Product concatenation via `EuclideanSpace.finAddEquivProd` -/

section Concatenation

/-- Concatenation of `u ∈ ℝ^n` and `v ∈ ℝ^m` into `ℝ^(n + m)` via
`EuclideanSpace.finAddEquivProd`. -/
def concatVec {n m : ℕ} (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm (u, v)

lemma concatVec_def {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    concatVec u v =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm (u, v) := rfl

/-- First component projection of `concatVec u v` under `EuclideanSpace.finAddEquivProd`. -/
lemma concatVec_fst {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) (concatVec u v)).1 = u := by
  rw [concatVec_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Second component projection of `concatVec u v` under `EuclideanSpace.finAddEquivProd`. -/
lemma concatVec_snd {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) (concatVec u v)).2 = v := by
  rw [concatVec_def, ContinuousLinearEquiv.apply_symm_apply]

/-- Reconstructing a vector in `ℝ^(n + m)` as the concatenation of its `finAddEquivProd`
components. -/
lemma concatVec_finAddEquivProd {n m : ℕ} (x : EuclideanSpace ℝ (Fin (n + m))) :
    concatVec (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) x).1
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) x).2 = x := by
  rw [concatVec_def, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

@[simp] lemma concatVec_castAdd {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    concatVec u v (Fin.castAdd m i) = u i := by
  simp [concatVec_def, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp] lemma concatVec_natAdd {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    concatVec u v (Fin.natAdd n j) = v j := by
  simp [concatVec_def, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

@[simp] lemma concatVec_zero (n m : ℕ) :
    concatVec (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  rw [concatVec_def, ← Prod.zero_eq_mk, map_zero]

lemma concatVec_add {n m : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n))
    (v₁ v₂ : EuclideanSpace ℝ (Fin m)) :
    concatVec (u₁ + u₂) (v₁ + v₂) = concatVec u₁ v₁ + concatVec u₂ v₂ := by
  rw [concatVec_def, ← Prod.mk_add_mk, map_add]; rfl

lemma concatVec_sub {n m : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n))
    (v₁ v₂ : EuclideanSpace ℝ (Fin m)) :
    concatVec (u₁ - u₂) (v₁ - v₂) = concatVec u₁ v₁ - concatVec u₂ v₂ := by
  rw [concatVec_def, ← Prod.mk_sub_mk, map_sub]; rfl

lemma concatVec_neg {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    concatVec (-u) (-v) = -concatVec u v := by
  rw [concatVec_def, ← Prod.neg_mk, map_neg]; rfl

lemma concatVec_injective (n m : ℕ) :
    Function.Injective
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ concatVec p.1 p.2) :=
  fun _ _ h ↦
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm.injective h

@[simp] lemma concatVec_inj {n m : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    {v₁ v₂ : EuclideanSpace ℝ (Fin m)} :
    concatVec u₁ v₁ = concatVec u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@concatVec_injective n m (u₁, v₁) (u₂, v₂) h),
   fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩

/-- Factorization of the cube Fourier transform on concatenated frequencies. -/
theorem fourierMeasure_closedCenteredCube_concatVec {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    fourierMeasure (volume.restrict (closedCenteredCube (n + m))) (concatVec u v) =
      fourierMeasure (volume.restrict (closedCenteredCube n)) u *
        fourierMeasure (volume.restrict (closedCenteredCube m)) v := by
  rw [concatVec_def]
  exact fourierMeasure_closedCenteredCube_finAddEquivProd u v

/-- A concatenated vector belongs to `cubeZeroSet (n + m)` if and only if at least one of its
components belongs to the corresponding `cubeZeroSet`. -/
theorem concatVec_mem_cubeZeroSet_iff {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    concatVec u v ∈ cubeZeroSet (n + m) ↔ u ∈ cubeZeroSet n ∨ v ∈ cubeZeroSet m := by
  rw [← fourierMeasure_closedCenteredCube_eq_zero_iff,
    fourierMeasure_closedCenteredCube_concatVec, mul_eq_zero,
    fourierMeasure_closedCenteredCube_eq_zero_iff,
    fourierMeasure_closedCenteredCube_eq_zero_iff]

/-- Cartesian product of `A ⊆ ℝ^n` and `B ⊆ ℝ^m` embedded in `ℝ^(n + m)` via `concatVec`. -/
def concatSet {n m : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (B : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin (n + m))) :=
  {x | ∃ a ∈ A, ∃ b ∈ B, x = concatVec a b}

lemma concatSet_def {n m : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (B : Set (EuclideanSpace ℝ (Fin m))) :
    concatSet A B =
      {x : EuclideanSpace ℝ (Fin (n + m)) | ∃ a ∈ A, ∃ b ∈ B, x = concatVec a b} := rfl

@[simp, grind =] lemma mem_concatSet_iff {n m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {B : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ concatSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, x = concatVec a b := Iff.rfl

lemma concatVec_mem_concatSet_iff {n m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {B : Set (EuclideanSpace ℝ (Fin m))} {u : EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin m)} :
    concatVec u v ∈ concatSet A B ↔ u ∈ A ∧ v ∈ B := by
  rw [mem_concatSet_iff]
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ⟨u, hu, v, hv, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := concatVec_inj.mp hab
  exact ⟨ha, hb⟩

end Concatenation

/-! ### 2. Unlabelled lifting theorem ($\Gamma = A \cup B \subset \mathbb{R}^{n+m}$) -/

section UnlabelledLifting

/-- The first component $A = \{(\lambda, 0) : \lambda \in \Lambda\} \subset \mathbb{R}^{n + m}$
of the lifted set $\Gamma$. -/
def liftSetA (m : ℕ) {n : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + m))) :=
  {x | ∃ l ∈ Λ, x = concatVec l 0}

lemma liftSetA_def (m : ℕ) {n : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    liftSetA m Λ = {x : EuclideanSpace ℝ (Fin (n + m)) | ∃ l ∈ Λ, x = concatVec l 0} := rfl

@[simp, grind =] lemma mem_liftSetA_iff {m n : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ liftSetA m Λ ↔ ∃ l ∈ Λ, x = concatVec l 0 := Iff.rfl

/-- The second component $B = \{(p, q) \in \mathbb{Z}^n \times \mathbb{Z}^m : q \neq 0\} \subset
\mathbb{R}^{n + m}$ of the lifted set $\Gamma$. -/
def liftSetB (n m : ℕ) : Set (EuclideanSpace ℝ (Fin (n + m))) :=
  {x | ∃ (p : Fin n → ℤ) (q : Fin m → ℤ), q ≠ 0 ∧ x = concatVec (zLatticeVec p) (zLatticeVec q)}

lemma liftSetB_def (n m : ℕ) :
    liftSetB n m = {x : EuclideanSpace ℝ (Fin (n + m)) |
      ∃ (p : Fin n → ℤ) (q : Fin m → ℤ), q ≠ 0 ∧
        x = concatVec (zLatticeVec p) (zLatticeVec q)} := rfl

@[simp, grind =] lemma mem_liftSetB_iff {n m : ℕ} {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ liftSetB n m ↔ ∃ (p : Fin n → ℤ) (q : Fin m → ℤ), q ≠ 0 ∧
      x = concatVec (zLatticeVec p) (zLatticeVec q) := Iff.rfl

/-- The lifted frequency set $\Gamma = A \cup B \subset \mathbb{R}^{n + m}$. -/
def liftGamma (n m : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + m))) :=
  liftSetA m Λ ∪ liftSetB n m

lemma liftGamma_def (n m : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    liftGamma n m Λ = liftSetA m Λ ∪ liftSetB n m := rfl

@[simp, grind =] lemma mem_liftGamma_iff {n m : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin (n + m))} :
    x ∈ liftGamma n m Λ ↔ x ∈ liftSetA m Λ ∨ x ∈ liftSetB n m := Iff.rfl

/-- The sets `liftSetA m Λ` and `liftSetB n m` are disjoint. -/
theorem disjoint_liftSetA_liftSetB (n m : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    Disjoint (liftSetA m Λ) (liftSetB n m) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  rw [mem_liftSetA_iff] at hxA
  rw [mem_liftSetB_iff] at hxB
  obtain ⟨l, _, rfl⟩ := hxA
  obtain ⟨p, q, hq, hEq⟩ := hxB
  obtain ⟨_, h0⟩ := concatVec_inj.mp hEq
  exact hq (zLatticeVec_injective m (by simpa [zLatticeVec_zero] using h0.symm))

private lemma zLatticeVec_mem_cubeZeroSet_of_ne_zero {d : ℕ} {q : Fin d → ℤ} (hq : q ≠ 0) :
    zLatticeVec q ∈ cubeZeroSet d := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  exact mem_cubeZeroSet_iff.mpr ⟨j, q j, hj, zLatticeVec_apply q j⟩

private lemma exists_sub_notMem_cubeZeroSet_of_isMaximalOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ l ∈ Λ, x - l ∉ cubeZeroSet d := by
  by_cases hx : x ∈ Λ
  · exact ⟨x, hx, by rw [sub_self]; exact zero_notMem_cubeZeroSet d⟩
  · have hnot := (isMaximalOrthogonalExpSet_closedCenteredCube_iff.mp hΛ).2 x hx
    push Not at hnot
    exact hnot

/-- If `Λ ⊆ ℝ^n` is an orthogonal exponential set for `closedCenteredCube n`, then
`liftGamma n m Λ` is an orthogonal exponential set for `closedCenteredCube (n + m)`. -/
theorem isOrthogonalExpSet_liftGamma {n : ℕ} (m : ℕ)
    {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsOrthogonalExpSet (closedCenteredCube n) Λ) :
    IsOrthogonalExpSet (closedCenteredCube (n + m)) (liftGamma n m Λ) := by
  rw [isOrthogonalExpSet_closedCenteredCube_iff] at hΛ ⊢
  intro x hx y hy hne
  rw [mem_liftGamma_iff] at hx hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · obtain ⟨l₁, hl₁, rfl⟩ := mem_liftSetA_iff.mp hxA
    obtain ⟨l₂, hl₂, rfl⟩ := mem_liftSetA_iff.mp hyA
    have hl_ne : l₁ ≠ l₂ := fun h ↦ hne (by rw [h])
    rw [← concatVec_sub, sub_self, concatVec_mem_cubeZeroSet_iff]
    exact Or.inl (hΛ l₁ hl₁ l₂ hl₂ hl_ne)
  · obtain ⟨l, _, rfl⟩ := mem_liftSetA_iff.mp hxA
    obtain ⟨p, q, hq, rfl⟩ := mem_liftSetB_iff.mp hyB
    rw [← concatVec_sub, zero_sub, concatVec_mem_cubeZeroSet_iff]
    exact Or.inr (neg_mem_cubeZeroSet_iff.mpr (zLatticeVec_mem_cubeZeroSet_of_ne_zero hq))
  · obtain ⟨p, q, hq, rfl⟩ := mem_liftSetB_iff.mp hxB
    obtain ⟨l, _, rfl⟩ := mem_liftSetA_iff.mp hyA
    rw [← concatVec_sub, sub_zero, concatVec_mem_cubeZeroSet_iff]
    exact Or.inr (zLatticeVec_mem_cubeZeroSet_of_ne_zero hq)
  · obtain ⟨p₁, q₁, _, rfl⟩ := mem_liftSetB_iff.mp hxB
    obtain ⟨p₂, q₂, _, rfl⟩ := mem_liftSetB_iff.mp hyB
    rw [← concatVec_sub, ← zLatticeVec_sub, ← zLatticeVec_sub, concatVec_mem_cubeZeroSet_iff]
    by_cases hp : p₁ = p₂
    · have hq_ne : q₁ ≠ q₂ := fun hq ↦ hne (by rw [hp, hq])
      exact Or.inr (zLatticeVec_mem_cubeZeroSet_of_ne_zero (sub_ne_zero.mpr hq_ne))
    · exact Or.inl (zLatticeVec_mem_cubeZeroSet_of_ne_zero (sub_ne_zero.mpr hp))

/-- If `Λ ⊆ ℝ^n` is a maximal orthogonal exponential set for `closedCenteredCube n`, then
`liftGamma n m Λ` is a maximal orthogonal exponential set for `closedCenteredCube (n + m)`. -/
theorem isMaximalOrthogonalExpSet_liftGamma {n : ℕ} (m : ℕ)
    {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsMaximalOrthogonalExpSet (closedCenteredCube n) Λ) :
    IsMaximalOrthogonalExpSet (closedCenteredCube (n + m)) (liftGamma n m Λ) := by
  classical
  rw [isMaximalOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨isOrthogonalExpSet_liftGamma m hΛ.1, fun s hs_not hs ↦ ?_⟩
  have hs_eq := concatVec_finAddEquivProd s
  set u := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) s).1
  set v := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) s).2
  by_cases hv : v = 0
  · have hu_not : u ∉ Λ := fun hu ↦
      hs_not (mem_liftGamma_iff.mpr (Or.inl (mem_liftSetA_iff.mpr ⟨u, hu, by rw [← hs_eq, hv]⟩)))
    refine (isMaximalOrthogonalExpSet_closedCenteredCube_iff.mp hΛ).2 u hu_not fun l hl ↦ ?_
    have hmem := hs (concatVec l 0)
      (mem_liftGamma_iff.mpr (Or.inl (mem_liftSetA_iff.mpr ⟨l, hl, rfl⟩)))
    rw [← hs_eq, hv, ← concatVec_sub, sub_self, concatVec_mem_cubeZeroSet_iff] at hmem
    exact hmem.resolve_right (zero_notMem_cubeZeroSet m)
  · let q : Fin m → ℤ := fun j ↦ if h : ∃ k : ℤ, v j = (k : ℝ) then h.choose else 1
    have hq_ne : q ≠ 0 := by
      have hv_coord : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (PiLp.ext hall)
      obtain ⟨j₀, hj₀⟩ := hv_coord
      intro hq0
      have hj0 := congrFun hq0 j₀
      dsimp only [q] at hj0
      split_ifs at hj0 with h
      · exact hj₀ (by simpa [hj0] using h.choose_spec)
      · exact one_ne_zero hj0
    have hv_not : v - zLatticeVec q ∉ cubeZeroSet m := by
      intro hmem
      obtain ⟨j, r, hr, hjr⟩ := mem_cubeZeroSet_iff.mp hmem
      rw [PiLp.sub_apply, zLatticeVec_apply] at hjr
      dsimp only [q] at hjr
      split_ifs at hjr with h
      · have h0 : (r : ℝ) = 0 := by linarith [h.choose_spec, hjr]
        exact hr (Int.cast_eq_zero.mp h0)
      · rw [Int.cast_one] at hjr
        exact h ⟨r + 1, by push_cast; linarith⟩
    have hu_orth : ∀ p : Fin n → ℤ, u - zLatticeVec p ∈ cubeZeroSet n := fun p ↦ by
      have hmem := hs (concatVec (zLatticeVec p) (zLatticeVec q))
        (mem_liftGamma_iff.mpr (Or.inr (mem_liftSetB_iff.mpr ⟨p, q, hq_ne, rfl⟩)))
      rw [← hs_eq, ← concatVec_sub, concatVec_mem_cubeZeroSet_iff] at hmem
      exact hmem.resolve_right hv_not
    obtain ⟨l, hl_range, hl_not⟩ :=
      exists_sub_notMem_cubeZeroSet_of_isMaximalOrthogonalExpSet
        (isSpectrumExpSet_closedCenteredCube_range_zLatticeVec n).isMaximalOrthogonalExpSet u
    obtain ⟨p, rfl⟩ := hl_range
    exact hl_not (hu_orth p)

/-- If `Λ ⊆ ℝ^n` is not a spectrum of `closedCenteredCube n`, then `liftGamma n m Λ` is not
a spectrum of `closedCenteredCube (n + m)`. -/
theorem not_isSpectrumExpSet_liftGamma {n : ℕ} (m : ℕ)
    {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ : ¬ IsSpectrumExpSet (closedCenteredCube n) Λ) :
    ¬ IsSpectrumExpSet (closedCenteredCube (n + m)) (liftGamma n m Λ) := by
  classical
  intro hspec
  apply hΛ
  rw [isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one] at hspec ⊢
  intro u
  have hQ := hspec (concatVec u 0)
  have hsumm : Summable (fun l : liftGamma n m Λ ↦
      ‖fourierMeasure (volume.restrict (closedCenteredCube (n + m)))
        (concatVec u 0 + l.1)‖ ^ 2) :=
    summable_of_spectralSum_eq_one hQ
  rw [spectralSum_def] at hQ
  have hdisj := disjoint_liftSetA_liftSetB n m Λ
  let eUnion : liftSetA m Λ ⊕ liftSetB n m ≃ liftGamma n m Λ := (Equiv.Set.union hdisj).symm
  rw [← eUnion.tsum_eq] at hQ
  have hsumm_sum : Summable (fun s : liftSetA m Λ ⊕ liftSetB n m ↦
      ‖fourierMeasure (volume.restrict (closedCenteredCube (n + m)))
        (concatVec u 0 + (eUnion s).1)‖ ^ 2) :=
    (eUnion.summable_iff).mpr hsumm
  rw [Summable.tsum_sum (hsumm_sum.comp_injective Sum.inl_injective)
    (hsumm_sum.comp_injective Sum.inr_injective)] at hQ
  have hB0 : ∀ b : liftSetB n m,
      ‖fourierMeasure (volume.restrict (closedCenteredCube (n + m)))
        (concatVec u 0 + (eUnion (Sum.inr b)).1)‖ ^ 2 = 0 := by
    intro b
    obtain ⟨p, q, hq, hb_eq⟩ := mem_liftSetB_iff.mp b.2
    have hval : (eUnion (Sum.inr b)).1 = concatVec (zLatticeVec p) (zLatticeVec q) := hb_eq
    rw [hval, ← concatVec_add, zero_add, fourierMeasure_closedCenteredCube_concatVec,
      fourierMeasure_closedCenteredCube_eq_zero_iff.mpr
        (zLatticeVec_mem_cubeZeroSet_of_ne_zero hq),
      mul_zero, norm_zero, zero_pow two_ne_zero]
  simp_rw [hB0, tsum_zero, add_zero] at hQ
  let eA : Λ ≃ liftSetA m Λ :=
    Equiv.ofBijective
      (fun l ↦ ⟨concatVec l.1 0, mem_liftSetA_iff.mpr ⟨l.1, l.2, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (concatVec_inj.mp (congrArg Subtype.val h)).1,
       fun a ↦ let ⟨l, hl, ha⟩ := mem_liftSetA_iff.mp a.2
         ⟨⟨l, hl⟩, Subtype.ext ha.symm⟩⟩
  rw [← eA.tsum_eq] at hQ
  rw [spectralSum_def, ← hQ]
  refine tsum_congr fun l ↦ ?_
  have hval : (eUnion (Sum.inl (eA l))).1 = concatVec l.1 0 := rfl
  rw [hval, ← concatVec_add, add_zero, fourierMeasure_closedCenteredCube_concatVec,
    fourierMeasure_zero_eq_one, mul_one]

/-- If `Λ ⊆ ℝ^n` is a maximal incomplete orthogonal exponential set for `closedCenteredCube n`,
then `liftGamma n m Λ` is a maximal incomplete orthogonal exponential set for
`closedCenteredCube (n + m)`. -/
theorem isMaximalOrthogonalExpSet_and_not_isSpectrumExpSet_liftGamma {n : ℕ} (m : ℕ)
    {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hmax : IsMaximalOrthogonalExpSet (closedCenteredCube n) Λ)
    (hnot : ¬ IsSpectrumExpSet (closedCenteredCube n) Λ) :
    IsMaximalOrthogonalExpSet (closedCenteredCube (n + m)) (liftGamma n m Λ) ∧
      ¬ IsSpectrumExpSet (closedCenteredCube (n + m)) (liftGamma n m Λ) :=
  ⟨isMaximalOrthogonalExpSet_liftGamma m hmax, not_isSpectrumExpSet_liftGamma m hnot⟩

end UnlabelledLifting

/-! ### 3. Cartesian products (`\label{thm:maxprod}`) -/

section ProductTheorem

/-- The Cartesian product `concatSet A B` of two orthogonal exponential sets for
`closedCenteredCube` is an orthogonal exponential set for `closedCenteredCube (n + m)`. -/
theorem isOrthogonalExpSet_concatSet {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {B : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsOrthogonalExpSet (closedCenteredCube n) A)
    (hB : IsOrthogonalExpSet (closedCenteredCube m) B) :
    IsOrthogonalExpSet (closedCenteredCube (n + m)) (concatSet A B) := by
  rw [isOrthogonalExpSet_closedCenteredCube_iff] at hA hB ⊢
  intro l₁ hl₁ l₂ hl₂ hne
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_concatSet_iff.mp hl₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_concatSet_iff.mp hl₂
  rw [← concatVec_sub, concatVec_mem_cubeZeroSet_iff]
  by_cases ha : a₁ = a₂
  · have hb : b₁ ≠ b₂ := fun h ↦ hne (by rw [ha, h])
    exact Or.inr (hB b₁ hb₁ b₂ hb₂ hb)
  · exact Or.inl (hA a₁ ha₁ a₂ ha₂ ha)

/-- The Cartesian product `concatSet A B` of two maximal orthogonal exponential sets for
`closedCenteredCube` is a maximal orthogonal exponential set for `closedCenteredCube (n + m)`. -/
theorem isMaximalOrthogonalExpSet_concatSet {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {B : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsMaximalOrthogonalExpSet (closedCenteredCube n) A)
    (hB : IsMaximalOrthogonalExpSet (closedCenteredCube m) B) :
    IsMaximalOrthogonalExpSet (closedCenteredCube (n + m)) (concatSet A B) := by
  rw [isMaximalOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨isOrthogonalExpSet_concatSet hA.1 hB.1, fun s _ hs ↦ ?_⟩
  have hs_eq := concatVec_finAddEquivProd s
  set u := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) s).1
  set v := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) s).2
  obtain ⟨a, ha, hua⟩ := exists_sub_notMem_cubeZeroSet_of_isMaximalOrthogonalExpSet hA u
  obtain ⟨b, hb, hvb⟩ := exists_sub_notMem_cubeZeroSet_of_isMaximalOrthogonalExpSet hB v
  have hmem := hs (concatVec a b) (concatVec_mem_concatSet_iff.mpr ⟨ha, hb⟩)
  rw [← hs_eq, ← concatVec_sub, concatVec_mem_cubeZeroSet_iff] at hmem
  exact hmem.elim hua hvb

private lemma orthonormal_expCharLp_of_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp (volume.restrict (closedCenteredCube d)) l.1) := by
  rw [orthonormal_expCharLp_iff]
  intro l₁ hl₁ l₂ hl₂ hne
  have h := (isOrthogonalExpSet_iff_fourierMeasure.mp hΛ).2.2.2 l₁ hl₁ l₂ hl₂ hne
  rw [show l₂ - l₁ = -(l₁ - l₂) by abel, fourierMeasure_neg, h, star_zero]

/-- Factorization of the cube Parseval sum on a Cartesian product of orthogonal exponential
sets. -/
theorem spectralSum_closedCenteredCube_concatSet {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {B : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsOrthogonalExpSet (closedCenteredCube n) A)
    (hB : IsOrthogonalExpSet (closedCenteredCube m) B)
    (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    spectralSum (volume.restrict (closedCenteredCube (n + m))) (concatSet A B)
        (concatVec ξ η) =
      spectralSum (volume.restrict (closedCenteredCube n)) A ξ *
        spectralSum (volume.restrict (closedCenteredCube m)) B η := by
  classical
  let μn := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (closedCenteredCube n)
  let μm := (volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (closedCenteredCube m)
  let μnm := (volume : Measure (EuclideanSpace ℝ (Fin (n + m)))).restrict
    (closedCenteredCube (n + m))
  have hf : Summable (fun a : A ↦ ‖fourierMeasure μn (ξ + a.1)‖ ^ 2) :=
    summable_norm_fourierMeasure_sq_of_orthonormal (orthonormal_expCharLp_of_isOrthogonalExpSet hA)
      ξ
  have hg : Summable (fun b : B ↦ ‖fourierMeasure μm (η + b.1)‖ ^ 2) :=
    summable_norm_fourierMeasure_sq_of_orthonormal (orthonormal_expCharLp_of_isOrthogonalExpSet hB)
      η
  have hf_norm : Summable (fun a : A ↦ ‖‖fourierMeasure μn (ξ + a.1)‖ ^ 2‖) :=
    hf.congr fun a ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hg_norm : Summable (fun b : B ↦ ‖‖fourierMeasure μm (η + b.1)‖ ^ 2‖) :=
    hg.congr fun b ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  let eProd : A × B ≃ concatSet A B :=
    Equiv.ofBijective
      (fun p ↦ ⟨concatVec p.1.1 p.2.1, concatVec_mem_concatSet_iff.mpr ⟨p.1.2, p.2.2⟩⟩)
      ⟨fun p₁ p₂ h ↦ by
        obtain ⟨h1, h2⟩ := concatVec_inj.mp (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2),
       fun x ↦ let ⟨a, ha, b, hb, hEq⟩ := mem_concatSet_iff.mp x.2
        ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hEq.symm⟩⟩
  rw [spectralSum_def, spectralSum_def, spectralSum_def,
    tsum_mul_tsum_of_summable_norm hf_norm hg_norm, ← eProd.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hval : (eProd p).1 = concatVec p.1.1 p.2.1 := rfl
  change ‖fourierMeasure μnm (concatVec ξ η + (eProd p).1)‖ ^ 2 =
    ‖fourierMeasure μn (ξ + p.1.1)‖ ^ 2 * ‖fourierMeasure μm (η + p.2.1)‖ ^ 2
  rw [hval, ← concatVec_add, fourierMeasure_closedCenteredCube_concatVec, norm_mul, mul_pow]

/-- The Cartesian product `concatSet A B` of two maximal orthogonal exponential sets for
`closedCenteredCube` is a spectrum of `closedCenteredCube (n + m)` if and only if both `A` and
`B` are spectra. -/
theorem isSpectrumExpSet_concatSet_iff {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {B : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsMaximalOrthogonalExpSet (closedCenteredCube n) A)
    (hB : IsMaximalOrthogonalExpSet (closedCenteredCube m) B) :
    IsSpectrumExpSet (closedCenteredCube (n + m)) (concatSet A B) ↔
      IsSpectrumExpSet (closedCenteredCube n) A ∧ IsSpectrumExpSet (closedCenteredCube m) B := by
  rw [isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one,
    isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one,
    isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one]
  constructor
  · intro h
    have hprod : ∀ (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)),
        spectralSum (volume.restrict (closedCenteredCube n)) A ξ *
          spectralSum (volume.restrict (closedCenteredCube m)) B η = 1 := fun ξ η ↦ by
      rw [← spectralSum_closedCenteredCube_concatSet hA.1 hB.1 ξ η]
      exact h (concatVec ξ η)
    have hA_le : ∀ ξ, spectralSum (volume.restrict (closedCenteredCube n)) A ξ ≤ 1 :=
      spectralSum_le_one_of_orthonormal (orthonormal_expCharLp_of_isOrthogonalExpSet hA.1)
    have hB_le : ∀ η, spectralSum (volume.restrict (closedCenteredCube m)) B η ≤ 1 :=
      spectralSum_le_one_of_orthonormal (orthonormal_expCharLp_of_isOrthogonalExpSet hB.1)
    refine ⟨fun ξ ↦ ?_, fun η ↦ ?_⟩
    · have h0 := hprod ξ 0
      have ha_nn := spectralSum_nonneg (volume.restrict (closedCenteredCube n)) A ξ
      have hle : spectralSum (volume.restrict (closedCenteredCube n)) A ξ *
          spectralSum (volume.restrict (closedCenteredCube m)) B 0 ≤
          spectralSum (volume.restrict (closedCenteredCube n)) A ξ :=
        mul_le_of_le_one_right ha_nn (hB_le 0)
      exact le_antisymm (hA_le ξ) (h0 ▸ hle)
    · have h0 := hprod 0 η
      have hb_nn := spectralSum_nonneg (volume.restrict (closedCenteredCube m)) B η
      have hle : spectralSum (volume.restrict (closedCenteredCube n)) A 0 *
          spectralSum (volume.restrict (closedCenteredCube m)) B η ≤
          spectralSum (volume.restrict (closedCenteredCube m)) B η :=
        mul_le_of_le_one_left hb_nn (hA_le 0)
      exact le_antisymm (hB_le η) (h0 ▸ hle)
  · rintro ⟨hspecA, hspecB⟩ ζ
    rw [← concatVec_finAddEquivProd ζ,
      spectralSum_closedCenteredCube_concatSet hA.1 hB.1, hspecA, hspecB, mul_one]

end ProductTheorem

/-! ### 4. Coordinate reindexing and existence in all dimensions `d ≥ 3` -/

section DimensionTransfer

private def congrEquiv {m d : ℕ} (h : m = d) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)

private lemma mem_cubeZeroSet_congrEquiv_iff {m d : ℕ} (h : m = d)
    (x : EuclideanSpace ℝ (Fin m)) :
    congrEquiv h x ∈ cubeZeroSet d ↔ x ∈ cubeZeroSet m := by
  rw [mem_cubeZeroSet_iff, mem_cubeZeroSet_iff]
  refine ⟨fun ⟨j, k, hk, hj⟩ ↦ ⟨(finCongr h).symm j, k, hk, ?_⟩,
    fun ⟨i, k, hk, hi⟩ ↦ ⟨finCongr h i, k, hk, ?_⟩⟩
  · simpa [congrEquiv, LinearIsometryEquiv.piLpCongrLeft_apply] using hj
  · simpa [congrEquiv, LinearIsometryEquiv.piLpCongrLeft_apply] using hi

private lemma isOrthogonalExpSet_closedCenteredCube_image_congr {m d : ℕ} (h : m = d)
    (Λ : Set (EuclideanSpace ℝ (Fin m))) :
    IsOrthogonalExpSet (closedCenteredCube d) (congrEquiv h '' Λ) ↔
      IsOrthogonalExpSet (closedCenteredCube m) Λ := by
  rw [isOrthogonalExpSet_closedCenteredCube_iff, isOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨fun hO l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun hO y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
  · have hmem := hO (congrEquiv h l₁) ⟨l₁, hl₁, rfl⟩ (congrEquiv h l₂) ⟨l₂, hl₂, rfl⟩
      (fun heq ↦ hne ((congrEquiv h).injective heq))
    rwa [← map_sub, mem_cubeZeroSet_congrEquiv_iff] at hmem
  · obtain ⟨l₁, hl₁, rfl⟩ := hy₁
    obtain ⟨l₂, hl₂, rfl⟩ := hy₂
    rw [← map_sub, mem_cubeZeroSet_congrEquiv_iff]
    exact hO l₁ hl₁ l₂ hl₂ (fun heq ↦ hne (by rw [heq]))

private lemma isMaximalOrthogonalExpSet_closedCenteredCube_image_congr {m d : ℕ} (h : m = d)
    (Λ : Set (EuclideanSpace ℝ (Fin m))) :
    IsMaximalOrthogonalExpSet (closedCenteredCube d) (congrEquiv h '' Λ) ↔
      IsMaximalOrthogonalExpSet (closedCenteredCube m) Λ := by
  rw [isMaximalOrthogonalExpSet_closedCenteredCube_iff,
    isMaximalOrthogonalExpSet_closedCenteredCube_iff,
    isOrthogonalExpSet_closedCenteredCube_image_congr]
  refine and_congr_right fun _ ↦ ⟨fun hM s hs hsub ↦ ?_, fun hM y hy hsub ↦ ?_⟩
  · refine hM (congrEquiv h s) (fun ⟨t, ht, heq⟩ ↦ hs ((congrEquiv h).injective heq ▸ ht)) ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [← map_sub, mem_cubeZeroSet_congrEquiv_iff]
    exact hsub l hl
  · obtain ⟨s, rfl⟩ := (congrEquiv h).surjective y
    refine hM s (fun hs ↦ hy ⟨s, hs, rfl⟩) fun l hl ↦ ?_
    have hmem := hsub (congrEquiv h l) ⟨l, hl, rfl⟩
    rwa [← map_sub, mem_cubeZeroSet_congrEquiv_iff] at hmem

private lemma fourierMeasure_closedCenteredCube_congrEquiv {m d : ℕ} (h : m = d)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierMeasure (volume.restrict (closedCenteredCube d)) (congrEquiv h ξ) =
      fourierMeasure (volume.restrict (closedCenteredCube m)) ξ := by
  rw [fourierMeasure_closedCenteredCube, fourierMeasure_closedCenteredCube]
  refine Fintype.prod_equiv (finCongr h).symm _ _ fun j ↦ ?_
  simp [congrEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma spectralSum_closedCenteredCube_image_congr {m d : ℕ} (h : m = d)
    (Λ : Set (EuclideanSpace ℝ (Fin m))) (ξ : EuclideanSpace ℝ (Fin m)) :
    spectralSum (volume.restrict (closedCenteredCube d)) (congrEquiv h '' Λ) (congrEquiv h ξ) =
      spectralSum (volume.restrict (closedCenteredCube m)) Λ ξ := by
  rw [spectralSum_def, spectralSum_def]
  let e : Λ ≃ congrEquiv h '' Λ := Equiv.Set.image (congrEquiv h) Λ (congrEquiv h).injective
  rw [← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  change ‖fourierMeasure (volume.restrict (closedCenteredCube d))
    (congrEquiv h ξ + congrEquiv h l.1)‖ ^ 2 = _
  rw [← map_add, fourierMeasure_closedCenteredCube_congrEquiv]

private lemma isSpectrumExpSet_closedCenteredCube_image_congr {m d : ℕ} (h : m = d)
    (Λ : Set (EuclideanSpace ℝ (Fin m))) :
    IsSpectrumExpSet (closedCenteredCube d) (congrEquiv h '' Λ) ↔
      IsSpectrumExpSet (closedCenteredCube m) Λ := by
  rw [isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one,
    isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one]
  refine ⟨fun hS ξ ↦ ?_, fun hS η ↦ ?_⟩
  · rw [← spectralSum_closedCenteredCube_image_congr h]
    exact hS (congrEquiv h ξ)
  · obtain ⟨ξ, rfl⟩ := (congrEquiv h).surjective η
    rw [spectralSum_closedCenteredCube_image_congr h]
    exact hS ξ

private lemma isCoveredByFiniteAffineSubspacesOfDim_image_congr {m d k : ℕ} (h : m = d)
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    (hcov : IsCoveredByFiniteAffineSubspacesOfDim m k Λ) :
    IsCoveredByFiniteAffineSubspacesOfDim d k (congrEquiv h '' Λ) := by
  rw [isCoveredByFiniteAffineSubspacesOfDim_iff] at hcov ⊢
  obtain ⟨ι, hfin, S, hS, hsub⟩ := hcov
  let f := (congrEquiv h).toLinearEquiv.toAffineMap
  refine ⟨ι, hfin, fun i ↦ (S i).map f, fun i ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨p, hp⟩ := (hS i).1
      exact ⟨f p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩
    · rw [AffineSubspace.map_direction]
      change Module.finrank ℝ ((S i).direction.map (congrEquiv h).toLinearEquiv.toLinearMap) ≤ k
      rw [LinearEquiv.finrank_map_eq]
      exact (hS i).2
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hx)
    exact Set.mem_iUnion.mpr ⟨i, AffineSubspace.mem_map.mpr ⟨x, hi, rfl⟩⟩

/-- For every dimension $d \ge 3$, there exists a maximal orthogonal exponential set for
`closedCenteredCube d` that is not a spectrum of `closedCenteredCube d`. -/
theorem exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_of_three_le {d : ℕ}
    (hd : 3 ≤ d) :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
      IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ∧
        ¬ IsSpectrumExpSet (closedCenteredCube d) Λ := by
  obtain ⟨Λ₀, hmax₀, _, hnot₀⟩ :=
    exists_isMaximalOrthogonalExpSet_subset_planes_not_isSpectrumExpSet_finThree
  have hlift := isMaximalOrthogonalExpSet_and_not_isSpectrumExpSet_liftGamma (d - 3) hmax₀ hnot₀
  have hdim : 3 + (d - 3) = d := by omega
  refine ⟨congrEquiv hdim '' liftGamma 3 (d - 3) Λ₀, ?_, ?_⟩
  · exact (isMaximalOrthogonalExpSet_closedCenteredCube_image_congr hdim _).mpr hlift.1
  · intro hspec
    exact hlift.2 ((isSpectrumExpSet_closedCenteredCube_image_congr hdim _).mp hspec)

end DimensionTransfer

/-! ### 5. Affine dimension problem and `k = 2q + r` construction -/

section AffineDimension

/-- The affine dimension of `Λ ⊆ ℝ^d`: the smallest `k : ℕ` such that `Λ` can be covered by
finitely many affine subspaces of dimension at most `k`. -/
def affineDim {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sInf {k : ℕ | IsCoveredByFiniteAffineSubspacesOfDim d k Λ}

lemma affineDim_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    affineDim Λ = sInf {k : ℕ | IsCoveredByFiniteAffineSubspacesOfDim d k Λ} := rfl

/-- Every subset `Λ ⊆ ℝ^d` is covered by the single `d`-dimensional affine subspace `⊤`. -/
theorem isCoveredByFiniteAffineSubspacesOfDim_dim {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoveredByFiniteAffineSubspacesOfDim d d Λ := by
  rw [isCoveredByFiniteAffineSubspacesOfDim_iff]
  refine ⟨Unit, inferInstance, fun _ ↦ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
    fun _ ↦ ⟨⟨0, AffineSubspace.mem_top _ _ _⟩, ?_⟩, fun _ _ ↦ Set.mem_iUnion.mpr ⟨(), by simp⟩⟩
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- If `Λ` is covered by finitely many affine subspaces of dimension at most `k`, then
`affineDim Λ ≤ k`. -/
theorem affineDim_le_of_covered {d k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : IsCoveredByFiniteAffineSubspacesOfDim d k Λ) : affineDim Λ ≤ k :=
  Nat.sInf_le hcov

/-- The affine dimension of any subset of `ℝ^d` is at most `d`. -/
theorem affineDim_le_dim {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) : affineDim Λ ≤ d :=
  affineDim_le_of_covered (isCoveredByFiniteAffineSubspacesOfDim_dim Λ)

/-- Every subset `Λ ⊆ ℝ^d` is covered by finitely many affine subspaces of dimension at most
`affineDim Λ`. -/
theorem isCoveredByFiniteAffineSubspacesOfDim_affineDim {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoveredByFiniteAffineSubspacesOfDim d (affineDim Λ) Λ := by
  rw [affineDim_def]
  exact Nat.sInf_mem (s := {k : ℕ | IsCoveredByFiniteAffineSubspacesOfDim d k Λ})
    ⟨d, isCoveredByFiniteAffineSubspacesOfDim_dim Λ⟩

/-- `affineDim Λ ≤ k` if and only if `Λ` is covered by finitely many affine subspaces of dimension
at most `k`. -/
theorem affineDim_le_iff {d k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    affineDim Λ ≤ k ↔ IsCoveredByFiniteAffineSubspacesOfDim d k Λ :=
  ⟨fun h ↦ isCoveredByFiniteAffineSubspacesOfDim_mono Set.Subset.rfl h
    (isCoveredByFiniteAffineSubspacesOfDim_affineDim Λ), affineDim_le_of_covered⟩

/-- The minimal affine dimension among all maximal orthogonal exponential sets for
`closedCenteredCube d`. -/
def minimalAffineDim (d : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
    IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ∧
      IsCoveredByFiniteAffineSubspacesOfDim d k Λ}

lemma minimalAffineDim_def (d : ℕ) :
    minimalAffineDim d = sInf {k : ℕ | ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
      IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ∧
        IsCoveredByFiniteAffineSubspacesOfDim d k Λ} := rfl

/-- Any maximal orthogonal exponential set for `closedCenteredCube d` covered by finitely many
affine subspaces of dimension at most `k` yields `minimalAffineDim d ≤ k`. -/
theorem minimalAffineDim_le_of_witness {d k : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmax : IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ)
    (hcov : IsCoveredByFiniteAffineSubspacesOfDim d k Λ) :
    minimalAffineDim d ≤ k :=
  Nat.sInf_le ⟨Λ, hmax, hcov⟩

/-- The minimal affine dimension `minimalAffineDim d` is at most the affine dimension of any
maximal orthogonal exponential set for `closedCenteredCube d`. -/
theorem minimalAffineDim_le_affineDim {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmax : IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ) :
    minimalAffineDim d ≤ affineDim Λ :=
  minimalAffineDim_le_of_witness hmax (isCoveredByFiniteAffineSubspacesOfDim_affineDim Λ)

/-- The minimal affine dimension of a maximal orthogonal exponential set for `closedCenteredCube d`
is at most `d`. -/
theorem minimalAffineDim_le_dim (d : ℕ) : minimalAffineDim d ≤ d :=
  minimalAffineDim_le_of_witness
    (isSpectrumExpSet_closedCenteredCube_zLattice d).isMaximalOrthogonalExpSet
    (isCoveredByFiniteAffineSubspacesOfDim_dim _)

/-- The minimal affine dimension `minimalAffineDim d` is attained by some maximal orthogonal
exponential set for `closedCenteredCube d`. -/
theorem exists_isMaximalOrthogonalExpSet_of_minimalAffineDim (d : ℕ) :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
      IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ∧
        IsCoveredByFiniteAffineSubspacesOfDim d (minimalAffineDim d) Λ := by
  rw [minimalAffineDim_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
    IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ∧
      IsCoveredByFiniteAffineSubspacesOfDim d k Λ})
    ⟨d, (zLattice d : Set (EuclideanSpace ℝ (Fin d))),
      (isSpectrumExpSet_closedCenteredCube_zLattice d).isMaximalOrthogonalExpSet,
      isCoveredByFiniteAffineSubspacesOfDim_dim _⟩

/-- If `A ⊆ ℝ^n` is covered by finitely many affine subspaces of dimension at most `k₁` and
`B ⊆ ℝ^m` is covered by finitely many affine subspaces of dimension at most `k₂`, then
`concatSet A B ⊆ ℝ^(n + m)` is covered by finitely many affine subspaces of dimension at most
`k₁ + k₂`. -/
theorem isCoveredByFiniteAffineSubspacesOfDim_concatSet {n m k₁ k₂ : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {B : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsCoveredByFiniteAffineSubspacesOfDim n k₁ A)
    (hB : IsCoveredByFiniteAffineSubspacesOfDim m k₂ B) :
    IsCoveredByFiniteAffineSubspacesOfDim (n + m) (k₁ + k₂) (concatSet A B) := by
  rw [isCoveredByFiniteAffineSubspacesOfDim_iff] at hA hB ⊢
  obtain ⟨ι₁, hfin₁, S₁, hS₁, hsub₁⟩ := hA
  obtain ⟨ι₂, hfin₂, S₂, hS₂, hsub₂⟩ := hB
  let f :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm.toLinearEquiv.toAffineMap
  refine ⟨ι₁ × ι₂, inferInstance, fun p ↦ ((S₁ p.1).prod (S₂ p.2)).map f, fun p ↦ ?_, ?_⟩
  · obtain ⟨x₁, hx₁⟩ := (hS₁ p.1).1
    obtain ⟨x₂, hx₂⟩ := (hS₂ p.2).1
    have hne₁ : S₁ p.1 ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot (S₁ p.1)).mp ⟨x₁, hx₁⟩
    have hne₂ : S₂ p.2 ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot (S₂ p.2)).mp ⟨x₂, hx₂⟩
    refine ⟨⟨f (x₁, x₂), AffineSubspace.mem_map.mpr ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩⟩, ?_⟩
    rw [AffineSubspace.map_direction, AffineSubspace.direction_prod_eq hne₁ hne₂]
    change Module.finrank ℝ (((S₁ p.1).direction.prod (S₂ p.2).direction).map
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm.toLinearEquiv.toLinearMap) ≤
      k₁ + k₂
    rw [LinearEquiv.finrank_map_eq,
      (Submodule.prodEquiv (S₁ p.1).direction (S₂ p.2).direction).finrank_eq,
      Module.finrank_prod]
    exact add_le_add (hS₁ p.1).2 (hS₂ p.2).2
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_concatSet_iff.mp hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub₁ ha)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsub₂ hb)
    exact Set.mem_iUnion.mpr ⟨(i, j), AffineSubspace.mem_map.mpr ⟨(a, b), ⟨hi, hj⟩, rfl⟩⟩

/-- The $q$-fold Cartesian product $\Lambda(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})^q \subset
\mathbb{R}^{3q}$ (taking the singleton `{0} ⊂ ℝ^0` at `q = 0`). -/
def thinProduct : (q : ℕ) → Set (EuclideanSpace ℝ (Fin (3 * q)))
  | 0 => {(0 : EuclideanSpace ℝ (Fin 0))}
  | q + 1 => concatSet (thinProduct q) (thinLambda (1 / 2) (1 / 2) (1 / 2))

@[simp] lemma thinProduct_zero : thinProduct 0 = {(0 : EuclideanSpace ℝ (Fin 0))} := rfl

@[simp] lemma thinProduct_succ (q : ℕ) :
    thinProduct (q + 1) = concatSet (thinProduct q) (thinLambda (1 / 2) (1 / 2) (1 / 2)) := rfl

private lemma isMaximalOrthogonalExpSet_halfThinLambda :
    IsMaximalOrthogonalExpSet (closedCenteredCube 3) (thinLambda (1 / 2) (1 / 2) (1 / 2)) := by
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
    have h12 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  exact isMaximalOrthogonalExpSet_thinLambda hhalf hhalf hhalf

private lemma zLattice_zero_eq_singleton :
    (zLattice 0 : Set (EuclideanSpace ℝ (Fin 0))) = {(0 : EuclideanSpace ℝ (Fin 0))} := by
  ext x
  rw [SetLike.mem_coe, mem_zLattice_iff, Set.mem_singleton_iff]
  exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hx ↦ ⟨0, by rw [zLatticeVec_zero, hx]⟩⟩

/-- For every `q : ℕ`, `thinProduct q` is a maximal orthogonal exponential set for
`closedCenteredCube (3 * q)`. -/
theorem isMaximalOrthogonalExpSet_thinProduct (q : ℕ) :
    IsMaximalOrthogonalExpSet (closedCenteredCube (3 * q)) (thinProduct q) := by
  induction q with
  | zero =>
    rw [thinProduct_zero, ← zLattice_zero_eq_singleton]
    exact (isSpectrumExpSet_closedCenteredCube_zLattice 0).isMaximalOrthogonalExpSet
  | succ q ih =>
    rw [thinProduct_succ]
    exact isMaximalOrthogonalExpSet_concatSet ih isMaximalOrthogonalExpSet_halfThinLambda

/-- For every `q ≥ 1`, `thinProduct q` is not a spectrum of `closedCenteredCube (3 * q)`. -/
theorem not_isSpectrumExpSet_thinProduct {q : ℕ} (hq : 1 ≤ q) :
    ¬ IsSpectrumExpSet (closedCenteredCube (3 * q)) (thinProduct q) := by
  cases q with
  | zero => omega
  | succ k =>
    change ¬ IsSpectrumExpSet (closedCenteredCube (3 * k + 3))
      (concatSet (thinProduct k) (thinLambda (1 / 2) (1 / 2) (1 / 2)))
    rw [isSpectrumExpSet_concatSet_iff (isMaximalOrthogonalExpSet_thinProduct k)
      isMaximalOrthogonalExpSet_halfThinLambda]
    rintro ⟨_, hspec⟩
    exact not_isSpectrumExpSet_thinLambda (1 / 2) (1 / 2) (1 / 2) hspec

/-- For every `q : ℕ`, `thinProduct q` is covered by finitely many affine subspaces of dimension
at most `2 * q`. -/
theorem isCoveredByFiniteAffineSubspacesOfDim_thinProduct (q : ℕ) :
    IsCoveredByFiniteAffineSubspacesOfDim (3 * q) (2 * q) (thinProduct q) := by
  induction q with
  | zero =>
    rw [thinProduct_zero]
    exact isCoveredByFiniteAffineSubspacesOfDim_dim _
  | succ q ih =>
    rw [thinProduct_succ, show 2 * (q + 1) = 2 * q + 2 by ring]
    exact isCoveredByFiniteAffineSubspacesOfDim_concatSet ih
      (isCoveredByFiniteAffineSubspacesOfDim_two_thinLambda (1 / 2) (1 / 2) (1 / 2))

/-- For every dimension $d \ge 3$, writing $d = 3q + r$ with $q = d / 3$ and $r = d \bmod 3$,
there exists a maximal incomplete orthogonal exponential set $\Gamma \subset \mathbb{R}^d$ for
`closedCenteredCube d` that is covered by finitely many affine subspaces of dimension at most
$2q + r$. -/
theorem exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_affineDim_le {d : ℕ}
    (hd : 3 ≤ d) :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
      IsMaximalOrthogonalExpSet (closedCenteredCube d) Γ ∧
        ¬ IsSpectrumExpSet (closedCenteredCube d) Γ ∧
          IsCoveredByFiniteAffineSubspacesOfDim d (2 * (d / 3) + d % 3) Γ := by
  let q := d / 3
  let r := d % 3
  have hdim : 3 * q + r = d := Nat.div_add_mod d 3
  have hq1 : 1 ≤ q := Nat.div_pos hd (by decide)
  let Γ₀ := concatSet (thinProduct q) (zLattice r : Set (EuclideanSpace ℝ (Fin r)))
  have hmax₀ : IsMaximalOrthogonalExpSet (closedCenteredCube (3 * q + r)) Γ₀ :=
    isMaximalOrthogonalExpSet_concatSet (isMaximalOrthogonalExpSet_thinProduct q)
      (isSpectrumExpSet_closedCenteredCube_zLattice r).isMaximalOrthogonalExpSet
  have hnot₀ : ¬ IsSpectrumExpSet (closedCenteredCube (3 * q + r)) Γ₀ := by
    rw [isSpectrumExpSet_concatSet_iff (isMaximalOrthogonalExpSet_thinProduct q)
      (isSpectrumExpSet_closedCenteredCube_zLattice r).isMaximalOrthogonalExpSet]
    rintro ⟨hspec, _⟩
    exact not_isSpectrumExpSet_thinProduct hq1 hspec
  have hcov₀ : IsCoveredByFiniteAffineSubspacesOfDim (3 * q + r) (2 * q + r) Γ₀ :=
    isCoveredByFiniteAffineSubspacesOfDim_concatSet
      (isCoveredByFiniteAffineSubspacesOfDim_thinProduct q)
      (isCoveredByFiniteAffineSubspacesOfDim_dim _)
  refine ⟨congrEquiv hdim '' Γ₀, ?_, ?_, ?_⟩
  · exact (isMaximalOrthogonalExpSet_closedCenteredCube_image_congr hdim Γ₀).mpr hmax₀
  · intro hspec
    exact hnot₀ ((isSpectrumExpSet_closedCenteredCube_image_congr hdim Γ₀).mp hspec)
  · exact isCoveredByFiniteAffineSubspacesOfDim_image_congr hdim hcov₀

/-- For every dimension $d \in \mathbb{N}$, the minimal affine dimension of a maximal orthogonal
exponential set for `closedCenteredCube d` is at most $2 \lfloor d / 3 \rfloor + (d \bmod 3)$. -/
theorem minimalAffineDim_le_two_mul_div_three_add_mod (d : ℕ) :
    minimalAffineDim d ≤ 2 * (d / 3) + d % 3 := by
  by_cases hd : 3 ≤ d
  · obtain ⟨_, hmax, _, hcov⟩ :=
      exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_affineDim_le hd
    exact minimalAffineDim_le_of_witness hmax hcov
  · have hq : d / 3 = 0 := Nat.div_eq_of_lt (lt_of_not_ge hd)
    have hr : d % 3 = d := Nat.mod_eq_of_lt (lt_of_not_ge hd)
    rw [hq, hr, mul_zero, zero_add]
    exact minimalAffineDim_le_dim d

end AffineDimension

end MeasureTheory

end Papers.arxiv_2410_12387
