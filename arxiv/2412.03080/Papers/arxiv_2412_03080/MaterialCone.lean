module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.ModelSpaces

/-!
# Material Cone $\mathbb{R}^+ \mathbb{X}^n$, Mass, Bracket Projection, and Cosine Laws

The nonnegative cone $\mathbb{R}^+ \mathbb{X}^n \subseteq \mathbb{R}^{n+1}$ of material vectors
in Euclidean, spherical, and hyperbolic geometry, its additive and nonnegative-scaling monoid and
subspace topology, scalar mass $m_{\mathbf{a}}$ and bracket projection $[\mathbf{a}] \in
\mathbb{X}^n$, unique cone decomposition $\mathbf{a} = m_{\mathbf{a}} [\mathbf{a}]$, squared
mass identity $\langle \mathbf{a}, \mathbf{a} \rangle = \delta_X m_{\mathbf{a}}^2$, and
material-vector cosine and equal-mass midpoint laws.

## Main declarations

* `Papers.arxiv_2412_03080.materialCone`,
  `Papers.arxiv_2412_03080.mem_materialCone_euclidean_iff`,
  `Papers.arxiv_2412_03080.mem_materialCone_spherical`,
  `Papers.arxiv_2412_03080.mem_materialCone_hyperbolic_iff`,
  `Papers.arxiv_2412_03080.add_mem_materialCone`:
  ambient characterization and additive closure of $\mathbb{R}^+ \mathbb{X}^n$.
* `Papers.arxiv_2412_03080.MaterialVec`,
  `Papers.arxiv_2412_03080.MaterialVec.instAddCommMonoid`,
  `Papers.arxiv_2412_03080.MaterialVec.instContinuousAdd`,
  `Papers.arxiv_2412_03080.MaterialVec.instContinuousSMulNNReal`,
  `Papers.arxiv_2412_03080.MaterialVec.scaleNonneg`,
  `Papers.arxiv_2412_03080.MaterialVec.ofMassPoint`:
  material vector carrier with additive monoid, continuous addition, continuous `ℝ≥0`-scaling, and
  material-point constructor $m \mathbf{r}$.
* `Papers.arxiv_2412_03080.MaterialVec.mass`,
  `Papers.arxiv_2412_03080.MaterialVec.pointVec`,
  `Papers.arxiv_2412_03080.MaterialVec.toModelSpace`,
  `Papers.arxiv_2412_03080.MaterialVec.existsUnique_mass_modelSpace`,
  `Papers.arxiv_2412_03080.MaterialVec.ambientBilin_vec_self`,
  `Papers.arxiv_2412_03080.MaterialVec.mass_mul_mass_mul_cosX_dist`,
  `Papers.arxiv_2412_03080.MaterialVec.dist_toModelSpace_add_self_of_eq_mass`:
  mass $m_{\mathbf{a}}$, bracket projection $[\mathbf{a}]$, unique cone decomposition, squared mass
  law, material-vector cosine law, and equal-mass midpoint equidistance.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Section 2
  (`\label{f3}`, lines 155–220) and Subsection 3.1
  (`\label{1-1 correspondence}`, lines 369–387, plus equal-mass midpoint at lines 587–591).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Cone $\mathbb{R}^+ \mathbb{X}^n$ and Ambient Characterizations -/

/-- The nonnegative cone $\mathbb{R}^+ \mathbb{X}^n = \{ m \mathbf{r} \in \mathbb{R}^{n+1} \mid
m \ge 0,\; \mathbf{r} \in \mathbb{X}^n \}$ over $\mathbb{X}^n$. -/
def materialCone (G : GeometryKind) (n : ℕ) : Set (Ambient n) :=
  {a | ∃ m : ℝ, 0 ≤ m ∧ ∃ r : ModelSpace G n, a = m • r.val}

theorem materialCone_def (G : GeometryKind) (n : ℕ) :
    materialCone G n = {a : Ambient n | ∃ m : ℝ, 0 ≤ m ∧ ∃ r : ModelSpace G n, a = m • r.val} :=
  by rfl

@[simp, grind =] theorem mem_materialCone {G : GeometryKind} {n : ℕ} {a : Ambient n} :
    a ∈ materialCone G n ↔ ∃ m : ℝ, 0 ≤ m ∧ ∃ r : ModelSpace G n, a = m • r.val := Iff.rfl

/-- Zero belongs to the cone $\mathbb{R}^+ \mathbb{X}^n$. -/
theorem zero_mem_materialCone (G : GeometryKind) (n : ℕ) : (0 : Ambient n) ∈ materialCone G n :=
  ⟨0, le_rfl, ModelSpace.basePoint G n, (zero_smul ℝ _).symm⟩

/-- Every point of $\mathbb{X}^n$ lies in the cone $\mathbb{R}^+ \mathbb{X}^n$ with unit mass. -/
theorem val_mem_materialCone {G : GeometryKind} {n : ℕ} (r : ModelSpace G n) :
    r.val ∈ materialCone G n :=
  ⟨1, zero_le_one, r, (one_smul ℝ r.val).symm⟩

/-- Nonnegative scalar multiples preserve `materialCone G n`. -/
theorem smul_mem_materialCone {G : GeometryKind} {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {a : Ambient n}
    (ha : a ∈ materialCone G n) : s • a ∈ materialCone G n := by
  rcases ha with ⟨m, hm, r, rfl⟩
  exact ⟨s * m, mul_nonneg hs hm, r, by rw [smul_smul]⟩

/-- Ambient vector characterization of `materialCone .euclidean n`: a vector `a` belongs to
$\mathbb{R}^+ \mathbb{E}^n$ if and only if $a_{n+1} \ge 0$ and $(a_{n+1} = 0 \implies a = 0)$. -/
theorem mem_materialCone_euclidean_iff {n : ℕ} {a : Ambient n} :
    a ∈ materialCone .euclidean n ↔
      0 ≤ a (Fin.last n) ∧ (a (Fin.last n) = 0 → a = 0) := by
  constructor
  · rintro ⟨m, hm, r, rfl⟩
    refine ⟨by simp [r.last_val_euclidean, hm], fun h0 ↦ ?_⟩
    simp [r.last_val_euclidean] at h0
    simp [h0]
  · rintro ⟨hnonneg, hzero⟩
    rcases eq_or_lt_of_le hnonneg with heq | hpos
    · rw [hzero heq.symm]
      exact zero_mem_materialCone .euclidean n
    · refine ⟨a (Fin.last n), hnonneg,
        ⟨(a (Fin.last n))⁻¹ • a, by simp [hpos.ne']⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Ambient vector characterization of `materialCone .spherical n`: every vector of
$\mathbb{R}^{n+1}$ belongs to $\mathbb{R}^+ \mathbb{S}^n$. -/
theorem mem_materialCone_spherical {n : ℕ} (a : Ambient n) : a ∈ materialCone .spherical n := by
  by_cases ha : a = 0
  · subst ha; exact zero_mem_materialCone .spherical n
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine ⟨‖a‖, hpos.le, ⟨‖a‖⁻¹ • a, ?_⟩, ?_⟩
    · rw [mem_modelSet_spherical_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Ambient vector characterization of `materialCone .hyperbolic n`: a vector `a` belongs to
$\mathbb{R}^+ \mathbb{H}^n$ if and only if `a = 0` or ($\langle \mathbf{a}, \mathbf{a} \rangle < 0$
and $a_{n+1} > 0$). -/
theorem mem_materialCone_hyperbolic_iff {n : ℕ} {a : Ambient n} :
    a ∈ materialCone .hyperbolic n ↔
      a = 0 ∨ (ambientBilin .hyperbolic n a a < 0 ∧ 0 < a (Fin.last n)) := by
  constructor
  · rintro ⟨m, hm, r, rfl⟩
    rcases eq_or_lt_of_le hm with rfl | hmpos
    · exact Or.inl (zero_smul ℝ _)
    · right
      refine ⟨?_, mul_pos hmpos r.last_val_pos_hyperbolic⟩
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        r.ambientBilin_val_self_hyperbolic]
      nlinarith [sq_pos_of_pos hmpos]
  · rintro (rfl | ⟨hneg, hlast⟩)
    · exact zero_mem_materialCone .hyperbolic n
    · have hpos : 0 < -ambientBilin .hyperbolic n a a := neg_pos.mpr hneg
      set m : ℝ := Real.sqrt (-ambientBilin .hyperbolic n a a)
      have hmpos : 0 < m := Real.sqrt_pos.mpr hpos
      have hm_sq : m ^ 2 = -ambientBilin .hyperbolic n a a := Real.sq_sqrt hpos.le
      refine ⟨m, hmpos.le, ⟨m⁻¹ • a, ?_⟩, ?_⟩
      · rw [mem_modelSet_hyperbolic]
        refine ⟨?_, mul_pos (inv_pos.mpr hmpos) hlast⟩
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        calc m⁻¹ * (m⁻¹ * ambientBilin .hyperbolic n a a)
            = -((m ^ 2)⁻¹ * (-ambientBilin .hyperbolic n a a)) := by ring
          _ = -1 := by rw [hm_sq, inv_mul_cancel₀ hpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hmpos.ne', one_smul]

/-- The cone $\mathbb{R}^+ \mathbb{X}^n$ is closed under ambient addition in all three
geometries. -/
theorem add_mem_materialCone {G : GeometryKind} {n : ℕ} {a b : Ambient n}
    (ha : a ∈ materialCone G n) (hb : b ∈ materialCone G n) : a + b ∈ materialCone G n := by
  cases G
  · rcases mem_materialCone_euclidean_iff.mp ha with ⟨ha0, haz⟩
    rcases mem_materialCone_euclidean_iff.mp hb with ⟨hb0, hbz⟩
    refine mem_materialCone_euclidean_iff.mpr ⟨add_nonneg ha0 hb0, fun hsum ↦ ?_⟩
    have ha' : a (Fin.last n) = 0 := by
      simp only [PiLp.add_apply] at hsum; linarith
    have hb' : b (Fin.last n) = 0 := by
      simp only [PiLp.add_apply] at hsum; linarith
    rw [haz ha', hbz hb', add_zero]
  · exact mem_materialCone_spherical (a + b)
  · rcases mem_materialCone_hyperbolic_iff.mp ha with rfl | ⟨_, ha_last⟩
    · rwa [zero_add]
    rcases mem_materialCone_hyperbolic_iff.mp hb with rfl | ⟨_, hb_last⟩
    · rwa [add_zero]
    rcases ha with ⟨ma, hma0, ra, rfl⟩
    rcases hb with ⟨mb, hmb0, rb, rfl⟩
    have hma_pos : 0 < ma := lt_of_le_of_ne hma0 (fun h ↦ by simp [← h] at ha_last)
    have hmb_pos : 0 < mb := lt_of_le_of_ne hmb0 (fun h ↦ by simp [← h] at hb_last)
    refine mem_materialCone_hyperbolic_iff.mpr (Or.inr ⟨?_, ?_⟩)
    · rw [ambientBilin_add_self]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        ra.ambientBilin_val_self_hyperbolic, rb.ambientBilin_val_self_hyperbolic]
      have hcs := ModelSpace.ambientBilin_hyperbolic_le_neg_one ra rb
      nlinarith [mul_pos hma_pos hmb_pos]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_pos (mul_pos hma_pos ra.last_val_pos_hyperbolic)
        (mul_pos hmb_pos rb.last_val_pos_hyperbolic)

/-! ### 2. Material Vectors, Additive Structure, Topology, Mass, and Bracket Projection -/

/-- A material vector in $\mathbb{R}^+ \mathbb{X}^n$: an ambient vector `vec : Ambient n` together
with a proof `mem_cone : vec ∈ materialCone G n`. -/
@[ext]
structure MaterialVec (G : GeometryKind) (n : ℕ) where
  /-- Ambient vector in $\mathbb{R}^{n+1}$. -/
  vec : Ambient n
  /-- Proof that `vec` belongs to the cone $\mathbb{R}^+ \mathbb{X}^n$. -/
  mem_cone : vec ∈ materialCone G n

namespace MaterialVec

variable {G : GeometryKind} {n : ℕ}

/-- The zero material vector `0` in $\mathbb{R}^+ \mathbb{X}^n$. -/
instance instZero (G : GeometryKind) (n : ℕ) : Zero (MaterialVec G n) where
  zero := ⟨0, zero_mem_materialCone G n⟩

@[simp, grind =] theorem vec_zero (G : GeometryKind) (n : ℕ) :
    (0 : MaterialVec G n).vec = 0 := by rfl

/-- Addition of material vectors (ambient vector sum inside $\mathbb{R}^+ \mathbb{X}^n$). -/
instance instAdd (G : GeometryKind) (n : ℕ) : Add (MaterialVec G n) where
  add a b := ⟨a.vec + b.vec, add_mem_materialCone a.mem_cone b.mem_cone⟩

@[simp, grind =] theorem vec_add (a b : MaterialVec G n) :
    (a + b).vec = a.vec + b.vec := by rfl

/-- Commutative monoid structure on `MaterialVec G n`. -/
instance instAddCommMonoid (G : GeometryKind) (n : ℕ) : AddCommMonoid (MaterialVec G n) where
  add_assoc a b c := MaterialVec.ext (add_assoc a.vec b.vec c.vec)
  zero_add a := MaterialVec.ext (zero_add a.vec)
  add_zero a := MaterialVec.ext (add_zero a.vec)
  add_comm a b := MaterialVec.ext (add_comm a.vec b.vec)
  nsmul := nsmulRec

@[simp, grind =] theorem vec_nsmul (k : ℕ) (a : MaterialVec G n) :
    (k • a).vec = k • a.vec := by
  induction k with
  | zero => simp
  | succ k ih => simp [succ_nsmul, ih]

@[simp, grind =] theorem vec_sum {ι : Type*} (s : Finset ι) (f : ι → MaterialVec G n) :
    (∑ i ∈ s, f i).vec = ∑ i ∈ s, (f i).vec := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Nonnegative real scalar multiplication `SMul ℝ≥0 (MaterialVec G n)`. -/
instance instSMulNNReal (G : GeometryKind) (n : ℕ) : SMul ℝ≥0 (MaterialVec G n) where
  smul r a := ⟨(r : ℝ) • a.vec, smul_mem_materialCone r.2 a.mem_cone⟩

@[simp, grind =] theorem vec_smul_nnreal (r : ℝ≥0) (a : MaterialVec G n) :
    (r • a).vec = (r : ℝ) • a.vec := by rfl

/-- Scalar multiplication by a nonnegative real number `r ≥ 0`. -/
def scaleNonneg (r : ℝ) (hr : 0 ≤ r) (a : MaterialVec G n) : MaterialVec G n :=
  ⟨r • a.vec, smul_mem_materialCone hr a.mem_cone⟩

theorem scaleNonneg_def (r : ℝ) (hr : 0 ≤ r) (a : MaterialVec G n) :
    scaleNonneg r hr a = ⟨r • a.vec, smul_mem_materialCone hr a.mem_cone⟩ := by rfl

@[simp, grind =] theorem vec_scaleNonneg (r : ℝ) (hr : 0 ≤ r) (a : MaterialVec G n) :
    (scaleNonneg r hr a).vec = r • a.vec := by rfl

@[simp, grind =] theorem scaleNonneg_zero_left (a : MaterialVec G n) :
    scaleNonneg 0 le_rfl a = 0 :=
  MaterialVec.ext (zero_smul ℝ a.vec)

@[simp, grind =] theorem scaleNonneg_one_left (a : MaterialVec G n) :
    scaleNonneg 1 zero_le_one a = a :=
  MaterialVec.ext (one_smul ℝ a.vec)

@[simp, grind =] theorem scaleNonneg_zero_right (r : ℝ) (hr : 0 ≤ r) :
    scaleNonneg r hr (0 : MaterialVec G n) = 0 :=
  MaterialVec.ext (smul_zero r)

theorem scaleNonneg_add (r₁ r₂ : ℝ) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (a : MaterialVec G n) :
    scaleNonneg r₁ h₁ a + scaleNonneg r₂ h₂ a = scaleNonneg (r₁ + r₂) (add_nonneg h₁ h₂) a :=
  MaterialVec.ext (add_smul r₁ r₂ a.vec).symm

theorem scaleNonneg_add_right (r : ℝ) (hr : 0 ≤ r) (a b : MaterialVec G n) :
    scaleNonneg r hr (a + b) = scaleNonneg r hr a + scaleNonneg r hr b :=
  MaterialVec.ext (smul_add r a.vec b.vec)

theorem scaleNonneg_scaleNonneg (r₁ r₂ : ℝ) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (a : MaterialVec G n) :
    scaleNonneg r₁ h₁ (scaleNonneg r₂ h₂ a) = scaleNonneg (r₁ * r₂) (mul_nonneg h₁ h₂) a :=
  MaterialVec.ext (smul_smul r₁ r₂ a.vec)

/-- Construct the material vector $m \mathbf{r} \in \mathbb{R}^+ \mathbb{X}^n$ representing a
material point $(\mathbf{r}, m) \in \mathbb{X}^n \times \mathbb{R}^+$. -/
def ofMassPoint (m : ℝ) (hm : 0 ≤ m) (p : ModelSpace G n) : MaterialVec G n :=
  ⟨m • p.val, mem_materialCone.mpr ⟨m, hm, p, rfl⟩⟩

theorem ofMassPoint_def (m : ℝ) (hm : 0 ≤ m) (p : ModelSpace G n) :
    ofMassPoint m hm p = ⟨m • p.val, mem_materialCone.mpr ⟨m, hm, p, rfl⟩⟩ := by rfl

@[simp, grind =] theorem vec_ofMassPoint (m : ℝ) (hm : 0 ≤ m) (p : ModelSpace G n) :
    (ofMassPoint m hm p).vec = m • p.val := by rfl

@[simp, grind =] theorem ofMassPoint_zero (p : ModelSpace G n) :
    ofMassPoint 0 le_rfl p = 0 :=
  MaterialVec.ext (zero_smul ℝ p.val)

theorem scaleNonneg_ofMassPoint (r m : ℝ) (hr : 0 ≤ r) (hm : 0 ≤ m) (p : ModelSpace G n) :
    scaleNonneg r hr (ofMassPoint m hm p) = ofMassPoint (r * m) (mul_nonneg hr hm) p :=
  MaterialVec.ext (smul_smul r m p.val)

/-- Subspace topology on `MaterialVec G n` induced by `MaterialVec.vec : MaterialVec G n →
Ambient n` (Subsection 3.1, Axiom of continuity). -/
instance instTopologicalSpace (G : GeometryKind) (n : ℕ) : TopologicalSpace (MaterialVec G n) :=
  TopologicalSpace.induced MaterialVec.vec inferInstance

/-- `MaterialVec.vec` is topologically inducing (`IsInducing`). -/
theorem isInducing_vec (G : GeometryKind) (n : ℕ) :
    IsInducing (MaterialVec.vec : MaterialVec G n → Ambient n) :=
  ⟨rfl⟩

/-- `MaterialVec.vec` is continuous. -/
theorem continuous_vec (G : GeometryKind) (n : ℕ) :
    Continuous (MaterialVec.vec : MaterialVec G n → Ambient n) :=
  (isInducing_vec G n).continuous

/-- `MaterialVec G n` has a `ContinuousAdd` instance under the induced subspace topology. -/
instance instContinuousAdd (G : GeometryKind) (n : ℕ) : ContinuousAdd (MaterialVec G n) where
  continuous_add := by
    rw [(isInducing_vec G n).continuous_iff]
    change Continuous (fun p : MaterialVec G n × MaterialVec G n ↦ p.1.vec + p.2.vec)
    exact ((continuous_vec G n).comp continuous_fst).add
      ((continuous_vec G n).comp continuous_snd)

/-- `MaterialVec G n` has a `ContinuousSMul ℝ≥0 (MaterialVec G n)` instance under the induced
subspace topology. -/
instance instContinuousSMulNNReal (G : GeometryKind) (n : ℕ) :
    ContinuousSMul ℝ≥0 (MaterialVec G n) where
  continuous_smul := by
    rw [(isInducing_vec G n).continuous_iff]
    change Continuous (fun p : ℝ≥0 × MaterialVec G n ↦ (p.1 : ℝ) • p.2.vec)
    exact (NNReal.continuous_coe.comp continuous_fst).smul
      ((continuous_vec G n).comp continuous_snd)

/-- The unique nonnegative scalar mass $m_{\mathbf{a}}$ of a material vector
$\mathbf{a} \in \mathbb{R}^+ \mathbb{X}^n$: equal to $a_{n+1}$ in $\mathbb{E}^n$,
$\|\mathbf{a}\|$ in $\mathbb{S}^n$, and $\sqrt{-\langle \mathbf{a}, \mathbf{a} \rangle}$ in
$\mathbb{H}^n$. -/
def mass (a : MaterialVec G n) : ℝ :=
  match G with
  | .euclidean => a.vec (Fin.last n)
  | .spherical => ‖a.vec‖
  | .hyperbolic => Real.sqrt (-ambientBilin .hyperbolic n a.vec a.vec)

theorem mass_def (a : MaterialVec G n) :
    a.mass =
      match G with
      | .euclidean => a.vec (Fin.last n)
      | .spherical => ‖a.vec‖
      | .hyperbolic => Real.sqrt (-ambientBilin .hyperbolic n a.vec a.vec) := by rfl

@[simp, grind =] theorem mass_euclidean (a : MaterialVec .euclidean n) :
    a.mass = a.vec (Fin.last n) := by rfl

@[simp, grind =] theorem mass_spherical (a : MaterialVec .spherical n) :
    a.mass = ‖a.vec‖ := by rfl

@[simp, grind =] theorem mass_hyperbolic (a : MaterialVec .hyperbolic n) :
    a.mass = Real.sqrt (-ambientBilin .hyperbolic n a.vec a.vec) := by rfl

/-- Mass is always nonnegative: $0 \le m_{\mathbf{a}}$. -/
theorem mass_nonneg (a : MaterialVec G n) : 0 ≤ a.mass := by
  cases G
  · exact (mem_materialCone_euclidean_iff.mp a.mem_cone).1
  · exact norm_nonneg a.vec
  · exact Real.sqrt_nonneg _

/-- Zero material vector has mass `0`. -/
@[simp, grind =] theorem mass_zero (G : GeometryKind) (n : ℕ) :
    (0 : MaterialVec G n).mass = 0 := by
  cases G <;> simp

/-- Squared mass identity in non-Euclidean geometries: for
$G \neq \mathrm{.euclidean}$, $\langle \mathbf{a}, \mathbf{a} \rangle = \delta_X m_{\mathbf{a}}^2$.
-/
theorem ambientBilin_vec_self {G : GeometryKind} (hG : G ≠ .euclidean) (a : MaterialVec G n) :
    ambientBilin G n a.vec a.vec = deltaSign G * a.mass ^ 2 := by
  cases G
  · exact False.elim (hG rfl)
  · rw [ambientBilin_spherical, real_inner_self_eq_norm_sq, mass_spherical, deltaSign_spherical,
      one_mul]
  · rcases a.mem_cone with ⟨m, hm, r, hr⟩
    have hnonpos : ambientBilin .hyperbolic n a.vec a.vec ≤ 0 := by
      rw [hr]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, r.ambientBilin_val_self_hyperbolic]
      nlinarith [sq_nonneg m]
    have hsq : Real.sqrt (-ambientBilin .hyperbolic n a.vec a.vec) ^ 2 =
        -ambientBilin .hyperbolic n a.vec a.vec :=
      Real.sq_sqrt (neg_nonneg.mpr hnonpos)
    simp only [mass_hyperbolic, deltaSign_hyperbolic]
    linarith

/-- If $\mathbf{a} = m \mathbf{r}$ with $m \ge 0$ and $\mathbf{r} \in \mathbb{X}^n$, then
$m_{\mathbf{a}} = m$. -/
theorem mass_eq_of_eq_smul {a : MaterialVec G n} {m : ℝ} (hm : 0 ≤ m) {r : ModelSpace G n}
    (h : a.vec = m • r.val) : a.mass = m := by
  cases G
  · simp [mass_euclidean, h, r.last_val_euclidean]
  · simp [mass_spherical, h, norm_smul, Real.norm_of_nonneg hm, r.norm_val_spherical]
  · simp only [mass_hyperbolic, h, map_smul, LinearMap.smul_apply, smul_eq_mul,
      r.ambientBilin_val_self_hyperbolic]
    have heq : -(m * (m * (-1))) = m ^ 2 := by ring
    rw [heq, Real.sqrt_sq hm]

/-- Mass of `ofMassPoint m hm p` equals `m`. -/
@[simp, grind =] theorem mass_ofMassPoint (m : ℝ) (hm : 0 ≤ m) (p : ModelSpace G n) :
    (ofMassPoint m hm p).mass = m :=
  mass_eq_of_eq_smul hm (vec_ofMassPoint m hm p)

/-- Mass of a nonnegative rescaling `scaleNonneg r hr a` equals `r * a.mass`. -/
@[simp, grind =] theorem mass_scaleNonneg (r : ℝ) (hr : 0 ≤ r) (a : MaterialVec G n) :
    (scaleNonneg r hr a).mass = r * a.mass := by
  rcases a.mem_cone with ⟨m, hm, p, hp⟩
  have hm_eq : a.mass = m := mass_eq_of_eq_smul hm hp
  have hr_eq : (scaleNonneg r hr a).mass = r * m :=
    mass_eq_of_eq_smul (mul_nonneg hr hm) (by rw [vec_scaleNonneg, hp, smul_smul])
  rw [hr_eq, hm_eq]

/-- **Zero-mass characterization**: $m_{\mathbf{a}} = 0 \iff \mathbf{a} = \mathbf{0}$. -/
@[simp, grind =] theorem mass_eq_zero_iff (a : MaterialVec G n) : a.mass = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases a.mem_cone with ⟨m, hm, r, hr⟩
    have hm0 : m = 0 := (mass_eq_of_eq_smul hm hr).symm.trans h
    subst hm0
    exact MaterialVec.ext (by simpa using hr)
  · rintro rfl; exact mass_zero G n

/-- **Positive-mass characterization**: $0 < m_{\mathbf{a}} \iff \mathbf{a} \neq \mathbf{0}$. -/
theorem mass_pos_iff (a : MaterialVec G n) : 0 < a.mass ↔ a ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [a.mass_nonneg, a.mass_eq_zero_iff]

/-- Mass is continuous as a map `MaterialVec G n → ℝ`. -/
theorem continuous_mass (G : GeometryKind) (n : ℕ) :
    Continuous (MaterialVec.mass : MaterialVec G n → ℝ) := by
  cases G
  · exact (PiLp.continuous_apply 2 _ (Fin.last n)).comp (continuous_vec .euclidean n)
  · exact (continuous_norm).comp (continuous_vec .spherical n)
  · have hlin : Continuous (fun v : Ambient n ↦ -ambientBilin .hyperbolic n v v) := by
      have hbilin : Continuous (fun v : Ambient n ↦ ambientBilin .hyperbolic n v v) := by
        have hcomp : (fun v : Ambient n ↦ ambientBilin .hyperbolic n v v) =
            fun v ↦ ‖spatialCoords v‖ ^ 2 - v (Fin.last n) ^ 2 := by
          ext v
          rw [ambientBilin_apply, deltaSign_hyperbolic, EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, pow_two, sub_eq_add_neg]
        rw [hcomp]
        have hsp : Continuous (spatialCoords : Ambient n → EuclideanSpace ℝ (Fin n)) := by
          have heq_sp : (spatialCoords : Ambient n → EuclideanSpace ℝ (Fin n)) =
              WithLp.toLp 2 ∘ fun v i ↦ v i.castSucc :=
            funext fun v ↦ spatialCoords_def v
          rw [heq_sp]
          exact (PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
        exact ((continuous_norm.comp hsp).pow 2).sub
          ((PiLp.continuous_apply 2 _ (Fin.last n)).pow 2)
      exact hbilin.neg
    exact Real.continuous_sqrt.comp (hlin.comp (continuous_vec .hyperbolic n))

/-- The ambient bracket vector $[\mathbf{a}] \in \mathbb{R}^{n+1}$, equal to
$(m_{\mathbf{a}})^{-1} \mathbf{a}$ for $\mathbf{a} \neq \mathbf{0}$ and totalized to `0` at
$\mathbf{a} = \mathbf{0}$. -/
def pointVec (a : MaterialVec G n) : Ambient n := by
  classical exact if a = 0 then 0 else (a.mass)⁻¹ • a.vec

theorem pointVec_def (a : MaterialVec G n) :
    a.pointVec = by classical exact if a = 0 then 0 else (a.mass)⁻¹ • a.vec := by rfl

@[simp, grind =] theorem pointVec_zero (G : GeometryKind) (n : ℕ) :
    (0 : MaterialVec G n).pointVec = 0 := by
  classical simp [pointVec_def]

theorem pointVec_of_ne_zero {a : MaterialVec G n} (ha : a ≠ 0) :
    a.pointVec = (a.mass)⁻¹ • a.vec := by
  classical simp [pointVec_def, ha]

/-- **Fundamental cone decomposition identity**: $\mathbf{a} = m_{\mathbf{a}} [\mathbf{a}]$ in
`Ambient n`, valid for all material vectors including `0`. -/
theorem vec_eq_mass_smul_pointVec (a : MaterialVec G n) :
    a.vec = a.mass • a.pointVec := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hm : a.mass ≠ 0 := (a.mass_pos_iff.mpr ha).ne'
    rw [pointVec_of_ne_zero ha, smul_smul, mul_inv_cancel₀ hm, one_smul]

/-- For any nonzero material vector $\mathbf{a} \neq \mathbf{0}$, $[\mathbf{a}]$ lies in
`modelSet G n`. -/
theorem pointVec_mem_modelSet {a : MaterialVec G n} (ha : a ≠ 0) :
    a.pointVec ∈ modelSet G n := by
  rcases a.mem_cone with ⟨m, hm, r, hr⟩
  have hmpos : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hm_eq : a.mass = m := mass_eq_of_eq_smul hm hr
  rw [pointVec_of_ne_zero ha, hr, hm_eq, smul_smul,
    inv_mul_cancel₀ (hm_eq ▸ hmpos.ne'), one_smul]
  exact r.property

/-- The unique point $[\mathbf{a}] \in \mathbb{X}^n$ associated to a nonzero material vector
$\mathbf{a} \neq \mathbf{0}$. -/
def toModelSpace {a : MaterialVec G n} (ha : a ≠ 0) : ModelSpace G n :=
  ⟨a.pointVec, pointVec_mem_modelSet ha⟩

theorem toModelSpace_def {a : MaterialVec G n} (ha : a ≠ 0) :
    a.toModelSpace ha = ⟨a.pointVec, pointVec_mem_modelSet ha⟩ := by rfl

@[simp, grind =] theorem val_toModelSpace {a : MaterialVec G n} (ha : a ≠ 0) :
    (a.toModelSpace ha).val = a.pointVec := by rfl

/-- Zero-bracket characterization: $[\mathbf{a}] = \mathbf{0} \iff \mathbf{a} = \mathbf{0}$. -/
@[simp, grind =] theorem pointVec_eq_zero_iff (a : MaterialVec G n) :
    a.pointVec = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    exact (a.toModelSpace ha).val_ne_zero (by simpa using h)
  · rintro rfl; simp

/-- **Unique cone decomposition theorem**: for every nonzero material vector
$\mathbf{a} \in \mathbb{R}^+ \mathbb{X}^n \setminus \{\mathbf{0}\}$, there exists a unique pair
$(m, \mathbf{r}) \in (0, \infty) \times \mathbb{X}^n$ with $\mathbf{a} = m \mathbf{r}$, namely
$m = m_{\mathbf{a}}$ and $\mathbf{r} = [\mathbf{a}]$. -/
theorem existsUnique_mass_modelSpace {a : MaterialVec G n} (ha : a ≠ 0) :
    ∃! p : {m : ℝ // 0 < m} × ModelSpace G n, a.vec = p.1.1 • p.2.val := by
  refine ⟨(⟨a.mass, a.mass_pos_iff.mpr ha⟩, a.toModelSpace ha),
    a.vec_eq_mass_smul_pointVec, ?_⟩
  rintro ⟨⟨m, hm⟩, r⟩ hmr
  have hm_eq : m = a.mass := (mass_eq_of_eq_smul hm.le hmr).symm
  have hr_eq : r = a.toModelSpace ha := by
    apply ModelSpace.ext
    rw [val_toModelSpace, pointVec_of_ne_zero ha, hmr, ← hm_eq, smul_smul,
      inv_mul_cancel₀ hm.ne', one_smul]
  subst hm_eq hr_eq
  rfl

/-- Positive rescaling preserves the model point $[\cdot]$: $[r \mathbf{a}] = [\mathbf{a}]$ for
$r > 0$. -/
theorem pointVec_scaleNonneg_of_pos {r : ℝ} (hr : 0 < r) (a : MaterialVec G n) :
    (scaleNonneg r hr.le a).pointVec = a.pointVec := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hne : scaleNonneg r hr.le a ≠ 0 := by
      intro h0
      have hm := congrArg MaterialVec.mass h0
      rw [mass_scaleNonneg, mass_zero] at hm
      exact ha ((a.mass_eq_zero_iff).mp ((mul_eq_zero.mp hm).resolve_left hr.ne'))
    rw [pointVec_of_ne_zero hne, pointVec_of_ne_zero ha, vec_scaleNonneg, mass_scaleNonneg,
      smul_smul, mul_inv]
    have hcoeff : r⁻¹ * a.mass⁻¹ * r = a.mass⁻¹ := by
      rw [mul_assoc, mul_comm a.mass⁻¹ r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [hcoeff]

/-- Bracket of `ofMassPoint m hm p` for `0 < m` is `p.val`. -/
@[simp, grind =] theorem pointVec_ofMassPoint_of_pos {m : ℝ} (hm : 0 < m) (p : ModelSpace G n) :
    (ofMassPoint m hm.le p).pointVec = p.val := by
  have hne : ofMassPoint m hm.le p ≠ 0 := by
    intro h0
    have hmass := congrArg MaterialVec.mass h0
    rw [mass_ofMassPoint, mass_zero] at hmass
    exact hm.ne' hmass
  rw [pointVec_of_ne_zero hne, vec_ofMassPoint, mass_ofMassPoint, smul_smul,
    inv_mul_cancel₀ hm.ne', one_smul]

/-- `toModelSpace` of `ofMassPoint m hm p` for `0 < m` equals `p`. -/
@[simp, grind =] theorem toModelSpace_ofMassPoint_of_pos {m : ℝ} (hm : 0 < m)
    (p : ModelSpace G n) (hne : ofMassPoint m hm.le p ≠ 0 := by
      intro h0; have := congrArg MaterialVec.mass h0; simp at this; linarith) :
    (ofMassPoint m hm.le p).toModelSpace hne = p :=
  ModelSpace.ext (pointVec_ofMassPoint_of_pos hm p)

/-- **Material-vector cosine law**: in $\mathbb{S}^n$ or $\mathbb{H}^n$, for
nonzero material vectors $\mathbf{a}, \mathbf{b}$,
$m_{\mathbf{a}} m_{\mathbf{b}} \cos_X d([\mathbf{a}], [\mathbf{b}]) =
\delta_X \langle \mathbf{a}, \mathbf{b} \rangle$. -/
theorem mass_mul_mass_mul_cosX_dist {G : GeometryKind} (hG : G ≠ .euclidean)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.mass * b.mass * cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb)) =
      deltaSign G * ambientBilin G n a.vec b.vec := by
  rw [ModelSpace.cosX_dist_of_ne_euclidean hG, val_toModelSpace, val_toModelSpace]
  conv_rhs => rw [a.vec_eq_mass_smul_pointVec, b.vec_eq_mass_smul_pointVec]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Equal-mass midpoint formula: if $\mathbf{a}, \mathbf{b}$ have equal positive mass and
$\mathbf{a} + \mathbf{b} \neq \mathbf{0}$, then $[\mathbf{a} + \mathbf{b}]$ is equidistant from
$[\mathbf{a}]$ and $[\mathbf{b}]$. -/
theorem dist_toModelSpace_add_self_of_eq_mass {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hmass : a.mass = b.mass) (hab : a + b ≠ 0) :
    dist (a.toModelSpace ha) ((a + b).toModelSpace hab) =
      dist (b.toModelSpace hb) ((a + b).toModelSpace hab) := by
  cases G
  · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq,
      val_toModelSpace, val_toModelSpace, val_toModelSpace]
    have hmab : (a + b).mass = a.mass + b.mass := by simp [mass_euclidean, vec_add]
    rw [pointVec_of_ne_zero ha, pointVec_of_ne_zero hb, pointVec_of_ne_zero hab, vec_add, hmab,
      ← hmass]
    have heq1 : a.mass⁻¹ • a.vec - (a.mass + a.mass)⁻¹ • (a.vec + b.vec) =
        (2 * a.mass)⁻¹ • (a.vec - b.vec) := by
      rw [smul_add, smul_sub]; module
    have heq2 : a.mass⁻¹ • b.vec - (a.mass + a.mass)⁻¹ • (a.vec + b.vec) =
        -((2 * a.mass)⁻¹ • (a.vec - b.vec)) := by
      rw [smul_add, smul_sub]; module
    have hgoal : a.mass⁻¹ • a.vec - (a.mass + a.mass)⁻¹ • (a.vec + b.vec) =
        -((a.mass⁻¹ • b.vec - (a.mass + a.mass)⁻¹ • (a.vec + b.vec))) := by
      rw [heq1, heq2, neg_neg]
    rw [hgoal, norm_neg]
  · have hcos : Real.cos (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
        Real.cos (dist (b.toModelSpace hb) ((a + b).toModelSpace hab)) := by
      have hmpos : 0 < a.mass := a.mass_pos_iff.mpr ha
      have hmabpos : 0 < (a + b).mass := (a + b).mass_pos_iff.mpr hab
      have h1 := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.spherical ≠ .euclidean)
        ha hab
      have h2 := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.spherical ≠ .euclidean)
        hb hab
      simp only [cosX_spherical, deltaSign_spherical, one_mul, vec_add, map_add] at h1 h2
      have hself : ambientBilin .spherical n a.vec a.vec =
          ambientBilin .spherical n b.vec b.vec := by
        rw [ambientBilin_vec_self (by decide), ambientBilin_vec_self (by decide), hmass]
      have heq_rhs : ambientBilin .spherical n a.vec a.vec +
          ambientBilin .spherical n a.vec b.vec =
          ambientBilin .spherical n b.vec a.vec +
          ambientBilin .spherical n b.vec b.vec := by
        rw [ambientBilin_comm .spherical b.vec a.vec, hself]; ring
      have hprod : a.mass * (a + b).mass *
          Real.cos (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
          b.mass * (a + b).mass *
          Real.cos (dist (b.toModelSpace hb) ((a + b).toModelSpace hab)) :=
        h1.trans (heq_rhs.trans h2.symm)
      rw [← hmass] at hprod
      exact mul_left_cancel₀ (mul_pos hmpos hmabpos).ne' hprod
    have hI1 := ModelSpace.dist_spherical_mem_Icc (a.toModelSpace ha) ((a + b).toModelSpace hab)
    have hI2 := ModelSpace.dist_spherical_mem_Icc (b.toModelSpace hb) ((a + b).toModelSpace hab)
    exact Real.injOn_cos hI1 hI2 hcos
  · have hcosh : Real.cosh (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
        Real.cosh (dist (b.toModelSpace hb) ((a + b).toModelSpace hab)) := by
      have hmpos : 0 < a.mass := a.mass_pos_iff.mpr ha
      have hmabpos : 0 < (a + b).mass := (a + b).mass_pos_iff.mpr hab
      have h1 := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.hyperbolic ≠ .euclidean)
        ha hab
      have h2 := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.hyperbolic ≠ .euclidean)
        hb hab
      simp only [cosX_hyperbolic, vec_add, map_add] at h1 h2
      have hself : ambientBilin .hyperbolic n a.vec a.vec =
          ambientBilin .hyperbolic n b.vec b.vec := by
        rw [ambientBilin_vec_self (by decide), ambientBilin_vec_self (by decide), hmass]
      have heq_rhs : deltaSign .hyperbolic *
          (ambientBilin .hyperbolic n a.vec a.vec + ambientBilin .hyperbolic n a.vec b.vec) =
          deltaSign .hyperbolic *
          (ambientBilin .hyperbolic n b.vec a.vec + ambientBilin .hyperbolic n b.vec b.vec) := by
        rw [ambientBilin_comm .hyperbolic b.vec a.vec, hself]; ring
      have hprod : a.mass * (a + b).mass *
          Real.cosh (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
          b.mass * (a + b).mass *
          Real.cosh (dist (b.toModelSpace hb) ((a + b).toModelSpace hab)) :=
        h1.trans (heq_rhs.trans h2.symm)
      rw [← hmass] at hprod
      exact mul_left_cancel₀ (mul_pos hmpos hmabpos).ne' hprod
    have hd1 : 0 ≤ dist (a.toModelSpace ha) ((a + b).toModelSpace hab) := dist_nonneg
    have hd2 : 0 ≤ dist (b.toModelSpace hb) ((a + b).toModelSpace hab) := dist_nonneg
    rw [← Real.arcosh_cosh hd1, hcosh, Real.arcosh_cosh hd2]

end MaterialVec

end Papers.arxiv_2412_03080
