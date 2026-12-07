module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v2),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2402_17340.ComplexOrbits
public import Papers.arxiv_2402_17340.RealForm
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

/-!
# Real Orbit Decompositions and Real-Form Strata for $n = 2$

Formalization of Section 2.3.2 (including the real part of the Remark and the Euclidean closure of
$O_{11\mathbb{R}}$ in $X_\mathbb{R}$ used in Section 2.5) of Hiroyuki Ochiai, *A D-module approach
to invariant distributions with finitely many orbits* (`arXiv:2402.17340v2`), under standard Lean
axioms:

- Real Lie subgroups $H_{3\mathbb{R}} \le H_{2\mathbb{R}} = H_{1\mathbb{R}} \le G_\mathbb{R} \le
  \mathrm{GL}(4, \mathbb{C})$ preserving the real form $X_\mathbb{R} \subset \mathbb{C}^4$.
- Coordinate embedding $c(X_\mathbb{R}) \subset O_{22} \cup O_{11} \cup O_{00}$, the three real
  strata $O_{22\mathbb{R}}, O_{11\mathbb{R}}, O_{00\mathbb{R}} \subset X_\mathbb{R}$, their
  disjoint-union partition of $X_\mathbb{R}$, and the Euclidean closure
  $\overline{O_{11\mathbb{R}}} = O_{11\mathbb{R}} \cup O_{00\mathbb{R}}$.
- Identification of $O_{22\mathbb{R}}, O_{11\mathbb{R}}, O_{00\mathbb{R}}$ as the exact orbits on
  $X_\mathbb{R}$ under both $H_{3\mathbb{R}}$ and $H_{2\mathbb{R}} = H_{1\mathbb{R}}$, complex and
  real manifold structures on the strata inside the ambient subspaces $V_2 = \mathbb{C}^4$, $V_1$,
  $V_0 = \{0\}$ and their real forms $X_\mathbb{R}, V_{1\mathbb{R}}, V_{0\mathbb{R}}$, conjugation
  invariance under $J \overline{(\cdot)}$, and smooth closed real-form embeddings
  $O_{ii\mathbb{R}} \hookrightarrow c^{-1}(O_{ii})$ ($i = 0, 1, 2$).
- Finiteness and exact orbit count $3$ for $H_{3\mathbb{R}}$ acting on $X_\mathbb{R}$.

## Main declarations

- `GRealGrp`, `H1RealGrp`, `H2RealGrp`, `H3RealGrp`, `H1RealGrp_eq_H2RealGrp`,
  `H3RealGrp_le_H2RealGrp`, `smul_mem_XReal_of_mem_GRealGrp`: real Lie subgroups and invariance of
  `XReal`.
- `permC_mulVec_XReal_subset`, `O22Real`, `O11Real`, `O00Real`,
  `O22Real_union_O11Real_union_O00Real`, `disjoint_O22Real_O11Real`, `disjoint_O22Real_O00Real`,
  `disjoint_O11Real_O00Real`, `closure_O11Real_eq`: real strata, disjoint partition, and closure.
- `orbit_H3RealGrp_eq`, `orbit_H2RealGrp_eq`: real orbit decompositions.
- `V1Subspace`, `V0Subspace`, `V1RealSubspace`, `V0RealSubspace`, `isRealForm_V1RealSubspace`,
  `isRealForm_V0RealSubspace`, `finrank_V1Subspace`, `finrank_V1RealSubspace`,
  `finrank_V0Subspace`, `finrank_V0RealSubspace`: ambient subspaces, real forms, and dimensions.
- `permC_preimage_Oij_11_subset_V1Subspace`, `permC_preimage_Oij_00_eq`, `isOpen_O22Complex`,
  `dense_O22Complex`, `isOpen_O11Complex_in_V1`, `dense_O11Complex_in_V1`, `O22ComplexOpens`,
  `O11ComplexOpens`, `O00ComplexOpens`, `O22RealOpens`, `O11RealOpens`, `O00RealOpens`,
  `o22RealOpensHomeomorph`, `o11RealOpensHomeomorph`, `o00RealOpensHomeomorph`: complex and real
  open strata, `IsManifold` structures, conjugation involutions, smooth closed real-form
  embeddings `inclO22Real`, `inclO11Real`, `inclO00Real`, and `realForm_orbits_sec232`.
- `range_orbit_H3RealGrp_eq`, `finite_orbits_H3RealGrp`, `ncard_orbits_H3RealGrp`: finiteness and
  exact cardinality of $H_{3\mathbb{R}}$-orbits on $X_\mathbb{R}$.

## Source correspondence

- `main.tex` (§2.3.2, lines 373–402, including the Lemma on
  lines 376–395 and Remark real part on lines 397–402; §2.5 closure identity, line 606).
-/

public section

namespace Papers.arxiv_2402_17340

open scoped Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Real Lie Subgroups of $\mathrm{GL}(4, \mathbb{C})$ and Action on $X_\mathbb{R}$ -/

private lemma gl_mul_inv (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 = 1 :=
  congrArg Units.val (mul_inv_cancel g)

private lemma gl_inv_mul (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 * g.1 = 1 :=
  congrArg Units.val (inv_mul_cancel g)

private lemma gl_det_ne_zero (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) : g.1.det ≠ 0 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _

private lemma mem_gReal_one : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ gReal := by
  rw [mem_gReal_iff_conjInvolution, LinearMap.matrixLieConjInvolution_apply,
    Matrix.map_one (f := (star : ℂ → ℂ)) (star_zero _) (star_one _),
    Matrix.mul_one, involutionJ_mul_map_star]

/-- The real Lie group $G_\mathbb{R} = \{g \in \mathrm{GL}(4, \mathbb{C}) \mid
g \in \mathfrak{g}_\mathbb{R}\}$. -/
noncomputable def GRealGrp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) where
  carrier := {g | g.1 ∈ gReal}
  one_mem' := mem_gReal_one
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, mem_gReal_iff_conjInvolution] at h₁ h₂ ⊢
    change LinearMap.matrixLieConjInvolution involutionJ (g₁.1 * g₂.1) = g₁.1 * g₂.1
    rw [LinearMap.matrixLieConjInvolution_mul involutionJ_mul_map_star]
    exact congrArg₂ (· * ·) h₁ h₂
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, mem_gReal_iff_conjInvolution] at hg ⊢
    have hinv : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 * g.1 = 1 := gl_inv_mul g
    have hmul' : g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 = 1 := gl_mul_inv g
    have hmul : LinearMap.matrixLieConjInvolution involutionJ
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 * g.1 = 1 := by
      have h1 := (LinearMap.matrixLieConjInvolution_mul involutionJ_mul_map_star
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 g.1).symm
      rw [show LinearMap.matrixLieConjInvolution involutionJ g.1 = g.1 from hg, hinv] at h1
      change _ = LinearMap.matrixLieConjInvolution involutionJ 1 at h1
      rwa [(mem_gReal_iff_conjInvolution 1).mp mem_gReal_one] at h1
    calc
      LinearMap.matrixLieConjInvolution involutionJ (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1
        = LinearMap.matrixLieConjInvolution involutionJ
            (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 *
            (g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1) := by rw [hmul', Matrix.mul_one]
      _ = (LinearMap.matrixLieConjInvolution involutionJ
            (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 * g.1) *
            (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 := by rw [Matrix.mul_assoc]
      _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 := by rw [hmul, Matrix.one_mul]

@[simp, grind =] theorem mem_GRealGrp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ GRealGrp ↔ g.1 ∈ gReal := by rfl

/-- The real subgroup $H_{1\mathbb{R}} = H_1 \cap G_\mathbb{R}$. -/
noncomputable def H1RealGrp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) := H1Grp ⊓ GRealGrp

@[simp, grind =] theorem mem_H1RealGrp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ H1RealGrp ↔ g ∈ H1Grp ∧ g ∈ GRealGrp := by rfl

/-- The real subgroup $H_{2\mathbb{R}} = H_2 \cap G_\mathbb{R}$. -/
noncomputable def H2RealGrp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) := H2Grp ⊓ GRealGrp

@[simp, grind =] theorem mem_H2RealGrp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ H2RealGrp ↔ g ∈ H2Grp ∧ g ∈ GRealGrp := by rfl

/-- The real subgroup $H_{3\mathbb{R}} = H_3 \cap G_\mathbb{R}$. -/
noncomputable def H3RealGrp : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) := H3Grp ⊓ GRealGrp

@[simp, grind =] theorem mem_H3RealGrp_iff (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) :
    g ∈ H3RealGrp ↔ g ∈ H3Grp ∧ g ∈ GRealGrp := by rfl

/-- Equality of real subgroups $H_{1\mathbb{R}} = H_{2\mathbb{R}}$. -/
theorem H1RealGrp_eq_H2RealGrp : H1RealGrp = H2RealGrp := by
  ext g
  simp only [mem_H1RealGrp_iff, mem_H2RealGrp_iff, mem_H1Grp_iff, mem_H2Grp_iff, mem_GRealGrp_iff,
    ← mem_h1Real_iff_inf, ← mem_h2Real_iff_inf, h1Real_eq_h2Real]

/-- Subgroup inclusion $H_{3\mathbb{R}} \le H_{2\mathbb{R}}$. -/
theorem H3RealGrp_le_H2RealGrp : H3RealGrp ≤ H2RealGrp :=
  inf_le_inf_right GRealGrp H3Grp_le_H2Grp

/-- Matrix-vector multiplication by any $g \in G_\mathbb{R}$ preserves $X_\mathbb{R}$. -/
theorem smul_mem_XReal_of_mem_GRealGrp {g : Matrix.GeneralLinearGroup (Fin 4) ℂ}
    (hg : g ∈ GRealGrp) {z : Fin 4 → ℂ} (hz : z ∈ XReal) :
    g.1.mulVec z ∈ XReal := by
  have hg' : g.1 ∈ LieSubalgebra.matrixLieRealForm involutionJ involutionJ_mul_map_star := by
    rwa [← gReal_def]
  rw [XReal_def] at hz ⊢
  exact LieSubalgebra.mulVec_mem_matrixVecRealForm_of_mem involutionJ_mul_map_star hg' hz

/-- Action of $G_\mathbb{R}$ on $X_\mathbb{R}$ by matrix-vector multiplication. -/
noncomputable scoped instance instMulActionGRealGrpXReal : MulAction GRealGrp XReal where
  smul g z := ⟨g.1.1.mulVec z.1, smul_mem_XReal_of_mem_GRealGrp g.2 z.2⟩
  one_smul z := Subtype.ext (Matrix.one_mulVec z.1)
  mul_smul g₁ g₂ z := Subtype.ext (Matrix.mulVec_mulVec z.1 g₁.1.1 g₂.1.1).symm

@[simp, grind =] theorem gRealGrp_smul_coe (g : GRealGrp) (z : XReal) :
    ((g • z : XReal) : Fin 4 → ℂ) = g.1.1.mulVec z.1 := by rfl

/-- Subgroup inclusion homomorphism $H_{3\mathbb{R}} \to^* G_\mathbb{R}$. -/
def inclH3Real : H3RealGrp →* GRealGrp where
  toFun g := ⟨g.1, g.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Subgroup inclusion homomorphism $H_{2\mathbb{R}} \to^* G_\mathbb{R}$. -/
def inclH2Real : H2RealGrp →* GRealGrp where
  toFun g := ⟨g.1, g.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Action of $H_{3\mathbb{R}}$ on $X_\mathbb{R}$ via `inclH3Real`. -/
noncomputable scoped instance instMulActionH3RealGrpXReal : MulAction H3RealGrp XReal :=
  MulAction.compHom XReal inclH3Real

/-- Action of $H_{2\mathbb{R}}$ on $X_\mathbb{R}$ via `inclH2Real`. -/
noncomputable scoped instance instMulActionH2RealGrpXReal : MulAction H2RealGrp XReal :=
  MulAction.compHom XReal inclH2Real

@[simp, grind =] theorem h3RealGrp_smul_coe (g : H3RealGrp) (z : XReal) :
    ((g • z : XReal) : Fin 4 → ℂ) = g.1.1.mulVec z.1 := by rfl

@[simp, grind =] theorem h2RealGrp_smul_coe (g : H2RealGrp) (z : XReal) :
    ((g • z : XReal) : Fin 4 → ℂ) = g.1.1.mulVec z.1 := by rfl

/-! ### Real Strata $O_{22\mathbb{R}}, O_{11\mathbb{R}}, O_{00\mathbb{R}}$, Partition, and
Closure -/

/-- Under the coordinate permutation `permC`, $X_\mathbb{R}$ embeds into
$O_{22} \cup O_{11} \cup O_{00}$. -/
theorem permC_mulVec_XReal_subset :
    ∀ z ∈ XReal, permC.mulVec z ∈ Oij 2 2 ∪ Oij 1 1 ∪ Oij 0 0 := by
  intro z hz
  obtain ⟨hx2, hx3⟩ := (mem_XReal_iff z).mp hz
  have hvec : permC.mulVec z = ![z 2, z 1, z 0, z 3] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Equiv.swap_apply_def]
  rw [hvec]
  by_cases hz1 : z 1 = 0
  · have hz3 : z 3 = 0 := by simp [hx3, hz1]
    by_cases hz0 : z 0 = 0
    · have hz2 : z 2 = 0 := by simp [hx2, hz0]
      exact Or.inr ((mem_Oij_00_iff _).mpr ⟨⟨by simp [hz1], by simp [hz2]⟩,
        ⟨by simp [hz3], by simp [hz0]⟩⟩)
    · have hz2 : z 2 ≠ 0 := by simpa [hx2] using hz0
      exact Or.inl (Or.inr ((mem_Oij_11_iff _).mpr ⟨⟨by simp [hz1], by simp [hz2]⟩,
        ⟨by simp [hz3], by simp [hz0]⟩⟩))
  · have hz3 : z 3 ≠ 0 := by simpa [hx3] using hz1
    exact Or.inl (Or.inl ((mem_Oij_22_iff _).mpr ⟨by simp [hz1], by simp [hz3]⟩))

/-- The open real stratum $O_{22\mathbb{R}} = \{z \in X_\mathbb{R} \mid z_2 \neq 0\}$. -/
def O22Real : Set XReal := {z | z.1 1 ≠ 0}

/-- The intermediate real stratum $O_{11\mathbb{R}} = \{z \in X_\mathbb{R} \mid
z_2 = 0 \land z_1 \neq 0\}$. -/
def O11Real : Set XReal := {z | z.1 1 = 0 ∧ z.1 0 ≠ 0}

/-- The origin real stratum $O_{00\mathbb{R}} = \{z \in X_\mathbb{R} \mid z_2 = z_1 = 0\}$. -/
def O00Real : Set XReal := {z | z.1 1 = 0 ∧ z.1 0 = 0}

@[simp, grind =] theorem mem_O22Real_iff (z : XReal) : z ∈ O22Real ↔ z.1 1 ≠ 0 := by rfl

@[simp, grind =] theorem mem_O11Real_iff (z : XReal) :
    z ∈ O11Real ↔ z.1 1 = 0 ∧ z.1 0 ≠ 0 := by rfl

@[simp, grind =] theorem mem_O00Real_iff (z : XReal) :
    z ∈ O00Real ↔ z.1 1 = 0 ∧ z.1 0 = 0 := by rfl

/-- `O00Real` consists solely of the origin `0 : XReal`. -/
theorem O00Real_eq_singleton_zero : O00Real = {(0 : XReal)} := by
  ext z
  simp only [mem_O00Real_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz1, hz0⟩ ↦ Subtype.ext ?_, fun hz ↦ by simp [hz]⟩
  obtain ⟨hx2, hx3⟩ := (mem_XReal_iff z.1).mp z.2
  ext k; fin_cases k <;> simp [hz0, hz1, hx2, hx3]

/-- The strata $O_{22\mathbb{R}}, O_{11\mathbb{R}}, O_{00\mathbb{R}}$ cover $X_\mathbb{R}$. -/
theorem O22Real_union_O11Real_union_O00Real : O22Real ∪ O11Real ∪ O00Real = Set.univ := by
  ext z
  simp only [Set.mem_union, mem_O22Real_iff, mem_O11Real_iff, mem_O00Real_iff, Set.mem_univ,
    iff_true]
  by_cases hz1 : z.1 1 = 0
  · by_cases hz0 : z.1 0 = 0
    · exact Or.inr ⟨hz1, hz0⟩
    · exact Or.inl (Or.inr ⟨hz1, hz0⟩)
  · exact Or.inl (Or.inl hz1)

/-- `O22Real` and `O11Real` are disjoint. -/
theorem disjoint_O22Real_O11Real : Disjoint O22Real O11Real :=
  Set.disjoint_left.mpr fun _ hz22 hz11 ↦ hz22 hz11.1

/-- `O22Real` and `O00Real` are disjoint. -/
theorem disjoint_O22Real_O00Real : Disjoint O22Real O00Real :=
  Set.disjoint_left.mpr fun _ hz22 hz00 ↦ hz22 hz00.1

/-- `O11Real` and `O00Real` are disjoint. -/
theorem disjoint_O11Real_O00Real : Disjoint O11Real O00Real :=
  Set.disjoint_left.mpr fun _ hz11 hz00 ↦ hz11.2 hz00.2

/-- Standard representative point in $O_{22\mathbb{R}} \subset X_\mathbb{R}$. -/
def rep22R : XReal := ⟨![0, 1, 0, 1], (mem_XReal_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Standard representative point in $O_{11\mathbb{R}} \subset X_\mathbb{R}$. -/
def rep11R : XReal := ⟨![1, 0, 1, 0], (mem_XReal_iff _).mpr ⟨by simp, by simp⟩⟩

/-- Standard representative point in $O_{00\mathbb{R}} \subset X_\mathbb{R}$. -/
def rep00R : XReal := ⟨0, XReal.zero_mem⟩

@[simp] theorem rep00R_eq_zero : rep00R = 0 := by rfl

/-- `rep22R` belongs to `O22Real`. -/
theorem rep22R_mem_O22Real : rep22R ∈ O22Real := by simp [rep22R]

/-- `rep11R` belongs to `O11Real`. -/
theorem rep11R_mem_O11Real : rep11R ∈ O11Real := by simp [rep11R]

/-- `rep00R` belongs to `O00Real`. -/
theorem rep00R_mem_O00Real : rep00R ∈ O00Real := by simp [rep00R]

/-- `O22Real` is open in `XReal`. -/
theorem isOpen_O22Real : IsOpen O22Real :=
  isOpen_ne_fun ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val) continuous_const

/-- `O00Real` is closed in `XReal`. -/
theorem isClosed_O00Real : IsClosed O00Real := by
  rw [O00Real_eq_singleton_zero]; exact isClosed_singleton

/-- The union $O_{11\mathbb{R}} \cup O_{00\mathbb{R}} = \{z \in X_\mathbb{R} \mid z_2 = 0\}$ is
closed in $X_\mathbb{R}$. -/
theorem isClosed_O11Real_union_O00Real : IsClosed (O11Real ∪ O00Real) := by
  have heq : O11Real ∪ O00Real = {z : XReal | z.1 1 = 0} := by
    ext z
    simp only [Set.mem_union, mem_O11Real_iff, mem_O00Real_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hz1 ↦
      if hz0 : z.1 0 = 0 then Or.inr ⟨hz1, hz0⟩ else Or.inl ⟨hz1, hz0⟩⟩
  rw [heq]
  exact isClosed_eq ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val) continuous_const

/-- The Euclidean closure of $O_{11\mathbb{R}}$ in $X_\mathbb{R}$ is
$O_{11\mathbb{R}} \cup O_{00\mathbb{R}}$. -/
theorem closure_O11Real_eq : closure O11Real = O11Real ∪ O00Real := by
  refine Set.Subset.antisymm
    (closure_minimal Set.subset_union_left isClosed_O11Real_union_O00Real)
    (Set.union_subset subset_closure ?_)
  rw [O00Real_eq_singleton_zero, Set.singleton_subset_iff, mem_closure_iff]
  intro U hU h0
  let γ : ℝ → XReal := fun t ↦ ⟨t • rep11R.1, XReal.smul_mem t rep11R.2⟩
  have hγ : Continuous γ := Continuous.subtype_mk (continuous_id.smul continuous_const) _
  have h0' : (0 : ℝ) ∈ γ ⁻¹' U := by
    have hγ0 : γ 0 = 0 := Subtype.ext (zero_smul ℝ rep11R.1)
    simpa [Set.mem_preimage, hγ0] using h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 h0'
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_ball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hε
  refine ⟨γ (ε / 2), hball ht_ball, ?_⟩
  rw [mem_O11Real_iff]
  exact ⟨by simp [γ, rep11R], by simpa [γ, rep11R] using ht_pos.ne'⟩

/-! ### Real Orbit Decompositions and Real-Form Characterizations -/

private noncomputable def mkH3Real (a11 a14 : ℂ) (ha11 : a11 ≠ 0) : H3RealGrp :=
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![a11, 0, 0, a14], ![0, a11, 0, 0], ![0, star a14, star a11, 0], ![0, 0, 0, star a11]]
  have hM3 : M ∈ h3 := (mem_h3_iff M).mpr
    ⟨(mem_h2_iff M).mpr (by simp [M]), by simp [M], by simp [M]⟩
  have hdet : M.det ≠ 0 := by
    rw [det_eq_prod_diag_of_mem_h1 (h2_le_h1 (h3_le_h2 hM3))]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha11 ha11) (star_ne_zero.mpr ha11))
      (star_ne_zero.mpr ha11)
  let U := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  have hUg : U.1 ∈ gReal := (mem_gReal_iff U.1).mpr (by
    have hU : U.1 = M := rfl
    simp [hU, M])
  ⟨U, (mem_H3Grp_iff U).mpr hM3, hUg⟩

private lemma mkH3Real_val (a11 a14 : ℂ) (ha11 : a11 ≠ 0) :
    (mkH3Real a11 a14 ha11 : Matrix.GeneralLinearGroup (Fin 4) ℂ).1 =
      ![![a11, 0, 0, a14], ![0, a11, 0, 0], ![0, star a14, star a11, 0], ![0, 0, 0, star a11]] :=
  rfl

private lemma mkH3Real_mulVec (a11 a14 : ℂ) (ha11 : a11 ≠ 0) (z : Fin 4 → ℂ) :
    (mkH3Real a11 a14 ha11 : Matrix.GeneralLinearGroup (Fin 4) ℂ).1.mulVec z =
      ![a11 * z 0 + a14 * z 3, a11 * z 1, star a14 * z 1 + star a11 * z 2, star a11 * z 3] := by
  rw [mkH3Real_val]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma h2RealGrp_smul_rep22R_mem (g : H2RealGrp) : g • rep22R ∈ O22Real := by
  have hg2 : g.1.1 ∈ h2 := (mem_H2Grp_iff g.1).mp g.2.1
  have hg := (mem_h2Real_iff g.1.1).mp ((mem_h2Real_iff_inf g.1.1).mpr ⟨hg2, g.2.2⟩)
  have hdet : g.1.1.det ≠ 0 := gl_det_ne_zero g.1
  rw [det_eq_prod_diag_of_mem_h1 (h2_le_h1 hg2)] at hdet
  rcases hg with ⟨_, _, h10, h12, h13, _, _, _, _, _, _, _, _⟩
  have ha11 : g.1.1 1 1 ≠ 0 := fun h ↦ hdet (by simp [h])
  change (g.1.1.mulVec rep22R.1) 1 ≠ 0
  simpa [rep22R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h10, h12, h13] using ha11

private lemma h2RealGrp_smul_rep11R_mem (g : H2RealGrp) : g • rep11R ∈ O11Real := by
  have hg2 : g.1.1 ∈ h2 := (mem_H2Grp_iff g.1).mp g.2.1
  have hg := (mem_h2Real_iff g.1.1).mp ((mem_h2Real_iff_inf g.1.1).mpr ⟨hg2, g.2.2⟩)
  have hdet : g.1.1.det ≠ 0 := gl_det_ne_zero g.1
  rw [det_eq_prod_diag_of_mem_h1 (h2_le_h1 hg2)] at hdet
  rcases hg with ⟨_, h02, h10, h12, _, _, _, _, _, _, _, _, _⟩
  have ha00 : g.1.1 0 0 ≠ 0 := fun h ↦ hdet (by simp [h])
  refine ⟨?_, ?_⟩
  · change (g.1.1.mulVec rep11R.1) 1 = 0
    simp [rep11R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h10, h12]
  · change (g.1.1.mulVec rep11R.1) 0 ≠ 0
    simpa [rep11R, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h02] using ha00

/-- The three $H_{3\mathbb{R}}$-orbits on $X_\mathbb{R}$ are $O_{22\mathbb{R}}, O_{11\mathbb{R}},
O_{00\mathbb{R}}$. -/
theorem orbit_H3RealGrp_eq :
    MulAction.orbit H3RealGrp rep22R = O22Real ∧
    MulAction.orbit H3RealGrp rep11R = O11Real ∧
    MulAction.orbit H3RealGrp rep00R = O00Real := by
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨g, rfl⟩; exact h2RealGrp_smul_rep22R_mem ⟨g.1, H3RealGrp_le_H2RealGrp g.2⟩
  · intro z hz
    have hz1 : z.1 1 ≠ 0 := hz
    obtain ⟨hx2, hx3⟩ := (mem_XReal_iff z.1).mp z.2
    refine MulAction.mem_orbit_iff.mpr ⟨mkH3Real (z.1 1) (z.1 0) hz1, Subtype.ext ?_⟩
    rw [h3RealGrp_smul_coe, mkH3Real_mulVec]
    ext k; fin_cases k <;> simp [rep22R, hx2, hx3]
  · rintro _ ⟨g, rfl⟩; exact h2RealGrp_smul_rep11R_mem ⟨g.1, H3RealGrp_le_H2RealGrp g.2⟩
  · rintro z ⟨hz1, hz0⟩
    obtain ⟨hx2, hx3⟩ := (mem_XReal_iff z.1).mp z.2
    refine MulAction.mem_orbit_iff.mpr ⟨mkH3Real (z.1 0) 0 hz0, Subtype.ext ?_⟩
    rw [h3RealGrp_smul_coe, mkH3Real_mulVec]
    ext k; fin_cases k <;> simp [rep11R, hx2, hx3, hz1]
  · rintro _ ⟨g, rfl⟩
    change (g.1.1.mulVec (0 : Fin 4 → ℂ)) 1 = 0 ∧ (g.1.1.mulVec (0 : Fin 4 → ℂ)) 0 = 0; simp
  · rintro z ⟨hz1, hz0⟩
    obtain ⟨hx2, hx3⟩ := (mem_XReal_iff z.1).mp z.2
    refine MulAction.mem_orbit_iff.mpr ⟨1, Subtype.ext ?_⟩
    rw [one_smul]; ext k; fin_cases k <;> simp [rep00R, hz0, hz1, hx2, hx3]

/-- Each $H_{3\mathbb{R}}$-orbit on $X_\mathbb{R}$ is also an $H_{2\mathbb{R}}$-orbit. -/
theorem orbit_H2RealGrp_eq :
    MulAction.orbit H2RealGrp rep22R = O22Real ∧
    MulAction.orbit H2RealGrp rep11R = O11Real ∧
    MulAction.orbit H2RealGrp rep00R = O00Real := by
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨g, rfl⟩; exact h2RealGrp_smul_rep22R_mem g
  · rw [← orbit_H3RealGrp_eq.1]
    rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, H3RealGrp_le_H2RealGrp g.2⟩, rfl⟩
  · rintro _ ⟨g, rfl⟩; exact h2RealGrp_smul_rep11R_mem g
  · rw [← orbit_H3RealGrp_eq.2.1]
    rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, H3RealGrp_le_H2RealGrp g.2⟩, rfl⟩
  · rintro _ ⟨g, rfl⟩
    change (g.1.1.mulVec (0 : Fin 4 → ℂ)) 1 = 0 ∧ (g.1.1.mulVec (0 : Fin 4 → ℂ)) 0 = 0; simp
  · rw [← orbit_H3RealGrp_eq.2.2]
    rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, H3RealGrp_le_H2RealGrp g.2⟩, rfl⟩

/-! ### Ambient Subspaces, Open Strata, Manifold Structures, and Real-Form Embeddings -/

/-- The complex ambient linear subspace $V_1 = \{z \in \mathbb{C}^4 \mid z_2 = z_4 = 0\}$ whose
open dense locus $z_1, z_3 \neq 0$ is $c^{-1}(O_{11})$. -/
def V1Subspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {z | z 1 = 0 ∧ z 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' c {z} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

@[simp, grind =]
theorem mem_V1Subspace_iff (z : Fin 4 → ℂ) : z ∈ V1Subspace ↔ z 1 = 0 ∧ z 3 = 0 := by rfl

/-- The trivial complex ambient subspace $V_0 = \{0\} \subset \mathbb{C}^4$. -/
def V0Subspace : Submodule ℂ (Fin 4 → ℂ) := ⊥

@[simp, grind =]
theorem mem_V0Subspace_iff (z : Fin 4 → ℂ) : z ∈ V0Subspace ↔ z = 0 := by rfl

/-- The real subspace $V_{1\mathbb{R}} = V_1 \cap X_\mathbb{R}$ viewed inside $V_1$. -/
noncomputable def V1RealSubspace : Submodule ℝ V1Subspace :=
  (V1Subspace.restrictScalars ℝ ⊓ XReal).comap (V1Subspace.subtype.restrictScalars ℝ)

@[simp, grind =]
theorem mem_V1RealSubspace_iff (z : V1Subspace) : z ∈ V1RealSubspace ↔ z.1 ∈ XReal :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩

/-- The trivial real subspace $V_{0\mathbb{R}} = \{0\} \subset V_0$. -/
noncomputable def V0RealSubspace : Submodule ℝ V0Subspace := ⊥

@[simp, grind =]
theorem mem_V0RealSubspace_iff (z : V0Subspace) : z ∈ V0RealSubspace ↔ z = 0 := by rfl

private lemma v0Subspace_eq_zero (z : V0Subspace) : z = 0 := Subtype.ext z.2

private lemma v0RealSubspace_eq_zero (z : V0RealSubspace) : z = 0 :=
  Subtype.ext (v0Subspace_eq_zero z.1)

/-- $V_{1\mathbb{R}}$ is a real form of $V_1$. -/
theorem isRealForm_V1RealSubspace : V1RealSubspace.IsRealForm := by
  have hsub :
      V1RealSubspace =
        (TauCeti.realPoints (LinearMap.matrixVecConjInvolution involutionJ)).comap
          (V1Subspace.restrictScalars ℝ).subtype := by
    rw [V1RealSubspace, XReal_def, Submodule.matrixVecRealForm_def]
    ext ⟨x, hx⟩
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  rw [hsub]
  refine (Submodule.isRealForm_comap_realPoints_iff
    (LinearMap.matrixVecConjInvolution_involutive involutionJ_mul_map_star) V1Subspace).mpr ?_
  intro z hz
  rw [mem_V1Subspace_iff] at hz ⊢
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hz.1, hz.2]

/-- $V_{0\mathbb{R}}$ is a real form of $V_0$. -/
theorem isRealForm_V0RealSubspace : V0RealSubspace.IsRealForm := by
  rw [Submodule.isRealForm_iff, isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun x _ ↦ v0Subspace_eq_zero x,
    eq_top_iff.mpr fun x _ ↦ ?_⟩
  rw [v0Subspace_eq_zero x]
  exact zero_mem _

private def v1SubspaceEquiv : V1Subspace ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun z := ![z.1 0, z.1 2]
  invFun w := ⟨![w 0, 0, w 1, 0], by simp⟩
  left_inv z := by
    obtain ⟨hz1, hz3⟩ := (mem_V1Subspace_iff z.1).mp z.2
    ext k; fin_cases k <;> simp [hz1, hz3]
  right_inv w := by ext k; fin_cases k <;> simp
  map_add' z₁ z₂ := by ext k; fin_cases k <;> simp
  map_smul' c z := by ext k; fin_cases k <;> simp

/-- $\dim_\mathbb{C} V_1 = 2$. -/
theorem finrank_V1Subspace : Module.finrank ℂ V1Subspace = 2 := by
  rw [v1SubspaceEquiv.finrank_eq, Module.finrank_fin_fun]

/-- $\dim_\mathbb{R} V_{1\mathbb{R}} = 2$. -/
theorem finrank_V1RealSubspace : Module.finrank ℝ V1RealSubspace = 2 := by
  rw [isRealForm_V1RealSubspace.finrank_eq, finrank_V1Subspace]

/-- $\dim_\mathbb{C} V_0 = 0$. -/
theorem finrank_V0Subspace : Module.finrank ℂ V0Subspace = 0 :=
  _root_.finrank_bot ℂ (Fin 4 → ℂ)

/-- $\dim_\mathbb{R} V_{0\mathbb{R}} = 0$. -/
theorem finrank_V0RealSubspace : Module.finrank ℝ V0RealSubspace = 0 :=
  _root_.finrank_bot ℝ V0Subspace

private lemma permC_mulVec_eq (z : Fin 4 → ℂ) :
    permC.mulVec z = ![z 2, z 1, z 0, z 3] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Equiv.swap_apply_def]

private lemma permC_preimage_Oij_22_iff (z : Fin 4 → ℂ) :
    permC.mulVec z ∈ Oij 2 2 ↔ z 1 ≠ 0 ∧ z 3 ≠ 0 := by
  rw [permC_mulVec_eq, mem_Oij_22_iff]; simp

private lemma permC_preimage_Oij_11_iff (z : Fin 4 → ℂ) :
    permC.mulVec z ∈ Oij 1 1 ↔ (z 1 = 0 ∧ z 2 ≠ 0) ∧ (z 3 = 0 ∧ z 0 ≠ 0) := by
  rw [permC_mulVec_eq, mem_Oij_11_iff]; simp

/-- The preimage $c^{-1}(O_{11})$ lies in the complex linear subspace $V_1$. -/
theorem permC_preimage_Oij_11_subset_V1Subspace :
    permC.mulVec ⁻¹' Oij 1 1 ⊆ (V1Subspace : Set (Fin 4 → ℂ)) := by
  intro z hz
  obtain ⟨⟨hz1, _⟩, ⟨hz3, _⟩⟩ := (permC_preimage_Oij_11_iff z).mp hz
  exact ⟨hz1, hz3⟩

/-- The preimage $c^{-1}(O_{00})$ is the singleton $\{0\} \subset \mathbb{C}^4$. -/
theorem permC_preimage_Oij_00_eq : permC.mulVec ⁻¹' Oij 0 0 = {(0 : Fin 4 → ℂ)} := by
  ext z
  rw [Set.mem_preimage, permC_mulVec_eq, mem_Oij_00_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hz1, hz2⟩, ⟨hz3, hz0⟩⟩
    ext k; fin_cases k <;> simp_all
  · rintro rfl; simp

/-- $c^{-1}(O_{22})$ is open in $\mathbb{C}^4$. -/
theorem isOpen_O22Complex : IsOpen (permC.mulVec ⁻¹' Oij 2 2) := by
  have heq : permC.mulVec ⁻¹' Oij 2 2 =
      {z : Fin 4 → ℂ | z 1 ≠ 0} ∩ {z : Fin 4 → ℂ | z 3 ≠ 0} := by
    ext z; exact permC_preimage_Oij_22_iff z
  rw [heq]
  exact (isOpen_ne_fun (continuous_apply (1 : Fin 4)) continuous_const).inter
    (isOpen_ne_fun (continuous_apply (3 : Fin 4)) continuous_const)

private lemma tendsto_inv_add_one_complex :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
  simp only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_zero, one_div] at hcomp ⊢
  exact hcomp

/-- $c^{-1}(O_{22})$ is dense in $\mathbb{C}^4$. -/
theorem dense_O22Complex : Dense (permC.mulVec ⁻¹' Oij 2 2) := by
  intro z
  let f : ℕ → (Fin 4 → ℂ) := fun n i ↦ if z i = 0 then (1 : ℂ) / ((n : ℂ) + 1) else z i
  have hf_mem : ∀ n : ℕ, f n ∈ permC.mulVec ⁻¹' Oij 2 2 := by
    intro n
    rw [Set.mem_preimage, permC_preimage_Oij_22_iff]
    refine ⟨?_, ?_⟩ <;> dsimp [f] <;> split_ifs with h
    · exact div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero n)
    · exact h
    · exact div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero n)
    · exact h
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds z) := by
    rw [tendsto_pi_nhds]
    intro i
    dsimp [f]
    split_ifs with h
    · simpa [h] using tendsto_inv_add_one_complex
    · exact tendsto_const_nhds
  exact mem_closure_of_tendsto hf_tend (Filter.Eventually.of_forall hf_mem)

/-- $c^{-1}(O_{11})$ viewed inside $V_1$ is open in $V_1$. -/
theorem isOpen_O11Complex_in_V1 : IsOpen {z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1} := by
  have heq : {z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1} =
      {z : V1Subspace | z.1 0 ≠ 0} ∩ {z : V1Subspace | z.1 2 ≠ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, permC_preimage_Oij_11_iff]
    exact ⟨fun ⟨⟨_, hz2⟩, ⟨_, hz0⟩⟩ ↦ ⟨hz0, hz2⟩,
      fun ⟨hz0, hz2⟩ ↦ ⟨⟨z.2.1, hz2⟩, ⟨z.2.2, hz0⟩⟩⟩
  rw [heq]
  exact (isOpen_ne_fun ((continuous_apply (0 : Fin 4)).comp continuous_subtype_val)
      continuous_const).inter
    (isOpen_ne_fun ((continuous_apply (2 : Fin 4)).comp continuous_subtype_val) continuous_const)

/-- $c^{-1}(O_{11})$ viewed inside $V_1$ is dense in $V_1$. -/
theorem dense_O11Complex_in_V1 : Dense {z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1} := by
  intro z
  let f : ℕ → V1Subspace := fun n ↦
    ⟨![if z.1 0 = 0 then (1 : ℂ) / ((n : ℂ) + 1) else z.1 0, 0,
       if z.1 2 = 0 then (1 : ℂ) / ((n : ℂ) + 1) else z.1 2, 0], by simp⟩
  have hf_mem : ∀ n : ℕ, f n ∈ {z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1} := by
    intro n
    simp only [Set.mem_ofPred_eq, permC_preimage_Oij_11_iff]
    refine ⟨⟨by simp [f], ?_⟩, ⟨by simp [f], ?_⟩⟩ <;> dsimp [f] <;> split_ifs with h
    · exact div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero n)
    · exact h
    · exact div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero n)
    · exact h
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds z) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    fin_cases i
    · dsimp [f]; split_ifs with h
      · simpa [h] using tendsto_inv_add_one_complex
      · exact tendsto_const_nhds
    · simp [f, z.2.1]
    · dsimp [f]; split_ifs with h
      · simpa [h] using tendsto_inv_add_one_complex
      · exact tendsto_const_nhds
    · simp [f, z.2.2]
  exact mem_closure_of_tendsto hf_tend (Filter.Eventually.of_forall hf_mem)

/-- The open complex stratum $c^{-1}(O_{22}) \subset \mathbb{C}^4$. -/
def O22ComplexOpens : TopologicalSpace.Opens (Fin 4 → ℂ) :=
  ⟨permC.mulVec ⁻¹' Oij 2 2, isOpen_O22Complex⟩

@[simp, grind =]
theorem mem_O22ComplexOpens_iff (z : Fin 4 → ℂ) :
    z ∈ O22ComplexOpens ↔ permC.mulVec z ∈ Oij 2 2 := by rfl

/-- The open complex stratum $c^{-1}(O_{11}) \subset V_1$. -/
def O11ComplexOpens : TopologicalSpace.Opens V1Subspace :=
  ⟨{z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1}, isOpen_O11Complex_in_V1⟩

@[simp, grind =]
theorem mem_O11ComplexOpens_iff (z : V1Subspace) :
    z ∈ O11ComplexOpens ↔ permC.mulVec z.1 ∈ Oij 1 1 := by rfl

/-- The complex stratum $c^{-1}(O_{00}) = V_0 = \{0\}$. -/
noncomputable def O00ComplexOpens : TopologicalSpace.Opens V0Subspace := ⊤

/-- $O_{11\mathbb{R}}$ viewed inside $V_{1\mathbb{R}}$ is open in $V_{1\mathbb{R}}$. -/
theorem isOpen_O11Real_in_V1Real : IsOpen {z : V1RealSubspace | z.1.1 0 ≠ 0} :=
  isOpen_ne_fun
    ((continuous_apply (0 : Fin 4)).comp (continuous_subtype_val.comp continuous_subtype_val))
    continuous_const

/-- The open real stratum $O_{22\mathbb{R}} \subset X_\mathbb{R}$. -/
noncomputable def O22RealOpens : TopologicalSpace.Opens XReal := ⟨O22Real, isOpen_O22Real⟩

@[simp, grind =]
theorem mem_O22RealOpens_iff (z : XReal) : z ∈ O22RealOpens ↔ z ∈ O22Real := by rfl

/-- The open real stratum $O_{11\mathbb{R}} \subset V_{1\mathbb{R}}$. -/
noncomputable def O11RealOpens : TopologicalSpace.Opens V1RealSubspace :=
  ⟨{z : V1RealSubspace | z.1.1 0 ≠ 0}, isOpen_O11Real_in_V1Real⟩

@[simp, grind =]
theorem mem_O11RealOpens_iff (z : V1RealSubspace) : z ∈ O11RealOpens ↔ z.1.1 0 ≠ 0 := by rfl

/-- The real stratum $O_{00\mathbb{R}} = V_{0\mathbb{R}} = \{0\}$. -/
noncomputable def O00RealOpens : TopologicalSpace.Opens V0RealSubspace := ⊤

private lemma o00ComplexOpens_eq_zero (z : O00ComplexOpens) : z = ⟨0, trivial⟩ :=
  Subtype.ext (v0Subspace_eq_zero z.1)

private lemma o00RealOpens_eq_zero (z : O00RealOpens) : z = ⟨0, trivial⟩ :=
  Subtype.ext (v0RealSubspace_eq_zero z.1)

/-- Homeomorphism between `O22RealOpens` and `O22Real`. -/
noncomputable def o22RealOpensHomeomorph : O22RealOpens ≃ₜ O22Real where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- Homeomorphism between `O11RealOpens` and `O11Real`. -/
noncomputable def o11RealOpensHomeomorph : O11RealOpens ≃ₜ O11Real where
  toFun z := ⟨⟨z.1.1.1, z.1.2.2⟩, z.1.1.2.1, z.2⟩
  invFun z :=
    ⟨⟨⟨z.1.1, z.2.1, by simpa [z.2.1] using ((mem_XReal_iff z.1.1).mp z.1.2).2⟩,
      ⟨⟨z.2.1, by simpa [z.2.1] using ((mem_XReal_iff z.1.1).mp z.1.2).2⟩, z.1.2⟩⟩, z.2.2⟩
  left_inv z := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv z := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _) _) _

/-- Homeomorphism between `O00RealOpens` and `O00Real`. -/
noncomputable def o00RealOpensHomeomorph : O00RealOpens ≃ₜ O00Real where
  toFun _ := ⟨0, rep00R_mem_O00Real⟩
  invFun _ := ⟨0, trivial⟩
  left_inv z := (o00RealOpens_eq_zero z).symm
  right_inv z := by
    have hz : z.1 = 0 := Set.mem_singleton_iff.mp (O00Real_eq_singleton_zero ▸ z.2)
    exact Subtype.ext hz.symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- `O22ComplexOpens` is a complex analytic manifold modelled on $\mathbb{C}^4$. -/
theorem isManifold_O22ComplexOpens : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ⊤ O22ComplexOpens :=
  inferInstance

/-- `O11ComplexOpens` is a complex analytic manifold modelled on $V_1 \cong \mathbb{C}^2$. -/
theorem isManifold_O11ComplexOpens : IsManifold 𝓘(ℂ, V1Subspace) ⊤ O11ComplexOpens :=
  inferInstance

/-- `O00ComplexOpens` is a complex analytic manifold modelled on $V_0 = \{0\}$. -/
theorem isManifold_O00ComplexOpens : IsManifold 𝓘(ℂ, V0Subspace) ⊤ O00ComplexOpens :=
  inferInstance

/-- `O22RealOpens` is a real analytic manifold modelled on $X_\mathbb{R} \cong \mathbb{R}^4$. -/
theorem isManifold_O22RealOpens : IsManifold 𝓘(ℝ, XReal) ⊤ O22RealOpens :=
  inferInstance

/-- `O11RealOpens` is a real analytic manifold modelled on $V_{1\mathbb{R}} \cong \mathbb{R}^2$. -/
theorem isManifold_O11RealOpens : IsManifold 𝓘(ℝ, V1RealSubspace) ⊤ O11RealOpens :=
  inferInstance

/-- `O00RealOpens` is a real analytic manifold modelled on $V_{0\mathbb{R}} = \{0\}$. -/
theorem isManifold_O00RealOpens : IsManifold 𝓘(ℝ, V0RealSubspace) ⊤ O00RealOpens :=
  inferInstance

/-- The conjugation involution $\sigma(z) = J \overline{z}$ on $\mathbb{C}^4$. -/
abbrev conjInvolution : (Fin 4 → ℂ) →ₗ⋆[ℂ] (Fin 4 → ℂ) :=
  LinearMap.matrixVecConjInvolution involutionJ

/-- `conjInvolution` is an involution on $\mathbb{C}^4$. -/
theorem conjInvolution_involutive : Function.Involutive conjInvolution :=
  LinearMap.matrixVecConjInvolution_involutive involutionJ_mul_map_star

private lemma conjInvolution_coord (z : Fin 4 → ℂ) :
    conjInvolution z = ![star (z 2), star (z 3), star (z 0), star (z 1)] := by
  ext i
  fin_cases i <;>
    simp [LinearMap.matrixVecConjInvolution_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `conjInvolution` is continuous on $\mathbb{C}^4$. -/
theorem continuous_conjInvolution : Continuous conjInvolution := by
  have hfn : (conjInvolution : (Fin 4 → ℂ) → (Fin 4 → ℂ)) =
      fun z ↦ ![star (z 2), star (z 3), star (z 0), star (z 1)] := by
    ext z i; exact congrFun (conjInvolution_coord z) i
  rw [hfn]
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> exact continuous_star.comp (continuous_apply _)

/-- Each preimage stratum $c^{-1}(O_{ii})$ ($i = 0, 1, 2$) is invariant under
`LinearMap.matrixVecConjInvolution involutionJ`. -/
theorem conjInvolution_mem_preimage_Oij_iff (i : Fin 3) (z : Fin 4 → ℂ) :
    permC.mulVec (LinearMap.matrixVecConjInvolution involutionJ z) ∈ Oij i i ↔
      permC.mulVec z ∈ Oij i i := by
  have hcoord := conjInvolution_coord z
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change permC.mulVec (conjInvolution z) ∈ Oij 0 0 ↔ permC.mulVec z ∈ Oij 0 0
    rw [permC_mulVec_eq, permC_mulVec_eq, hcoord, mem_Oij_00_iff, mem_Oij_00_iff]
    simp [and_comm, and_left_comm, and_assoc]
  · change permC.mulVec (conjInvolution z) ∈ Oij 1 1 ↔ permC.mulVec z ∈ Oij 1 1
    rw [permC_mulVec_eq, permC_mulVec_eq, hcoord, mem_Oij_11_iff, mem_Oij_11_iff]
    simp [and_comm, and_left_comm, and_assoc]
  · change permC.mulVec (conjInvolution z) ∈ Oij 2 2 ↔ permC.mulVec z ∈ Oij 2 2
    rw [permC_mulVec_eq, permC_mulVec_eq, hcoord, mem_Oij_22_iff, mem_Oij_22_iff]
    simp [and_comm]
  · omega

/-- `V1Subspace` is invariant under `LinearMap.matrixVecConjInvolution involutionJ`. -/
theorem conjInvolution_mem_V1Subspace_iff (z : Fin 4 → ℂ) :
    LinearMap.matrixVecConjInvolution involutionJ z ∈ V1Subspace ↔ z ∈ V1Subspace := by
  rw [mem_V1Subspace_iff, mem_V1Subspace_iff, conjInvolution_coord]
  simp [and_comm]

/-- `V0Subspace` is invariant under `LinearMap.matrixVecConjInvolution involutionJ`. -/
theorem conjInvolution_mem_V0Subspace_iff (z : Fin 4 → ℂ) :
    LinearMap.matrixVecConjInvolution involutionJ z ∈ V0Subspace ↔ z ∈ V0Subspace := by
  rw [mem_V0Subspace_iff, mem_V0Subspace_iff, conjInvolution_coord]
  constructor
  · intro h
    ext k; fin_cases k
    · simpa using congrFun h 2
    · simpa using congrFun h 3
    · simpa using congrFun h 0
    · simpa using congrFun h 1
  · intro h; simp [h]

private def conjInvolutionCLM : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) where
  toFun := conjInvolution
  map_add' z w := conjInvolution.map_add z w
  map_smul' c z := by simpa using conjInvolution.map_smulₛₗ (c : ℂ) z
  cont := continuous_conjInvolution

private def conjInvolutionV1CLM : V1Subspace →L[ℝ] V1Subspace where
  toFun z := ⟨conjInvolution z.1, (conjInvolution_mem_V1Subspace_iff z.1).mpr z.2⟩
  map_add' z₁ z₂ := Subtype.ext (conjInvolution.map_add z₁.1 z₂.1)
  map_smul' c z := Subtype.ext (by simpa using conjInvolution.map_smulₛₗ (c : ℂ) z.1)
  cont := Continuous.subtype_mk (continuous_conjInvolution.comp continuous_subtype_val) _

private noncomputable def conjInvolutionV0CLM : V0Subspace →L[ℝ] V0Subspace := 0

private lemma contMDiff_opens_lift {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens F}
    (L : E →L[𝕜] F) (f : U → V) (hf : ∀ x : U, (f x : F) = L x.1) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) ⊤ f := by
  intro x
  rw [ContMDiffAt, ContMDiffWithinAt,
    ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := V) f Set.univ x]
  have hcomp : ((Subtype.val : V → F) ∘ f) = L ∘ (Subtype.val : U → E) := by
    ext y; exact hf y
  change ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) ⊤ ((Subtype.val : V → F) ∘ f) x
  rw [hcomp]
  exact (L.contMDiff.comp contMDiff_subtype_val).contMDiffAt

/-- Induced smooth involution of `O22ComplexOpens`. -/
def conjO22Complex (z : O22ComplexOpens) : O22ComplexOpens :=
  ⟨conjInvolution z.1, (conjInvolution_mem_preimage_Oij_iff 2 z.1).mpr z.2⟩

theorem conjO22Complex_involutive : Function.Involutive conjO22Complex :=
  fun z ↦ Subtype.ext (conjInvolution_involutive z.1)

theorem contMDiff_conjO22Complex :
    ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ⊤ conjO22Complex :=
  contMDiff_opens_lift conjInvolutionCLM conjO22Complex fun _ ↦ rfl

/-- Induced smooth involution of `O11ComplexOpens`. -/
def conjO11Complex (z : O11ComplexOpens) : O11ComplexOpens :=
  ⟨⟨conjInvolution z.1.1, (conjInvolution_mem_V1Subspace_iff z.1.1).mpr z.1.2⟩,
    (conjInvolution_mem_preimage_Oij_iff 1 z.1.1).mpr z.2⟩

theorem conjO11Complex_involutive : Function.Involutive conjO11Complex :=
  fun z ↦ Subtype.ext (Subtype.ext (conjInvolution_involutive z.1.1))

theorem contMDiff_conjO11Complex :
    ContMDiff 𝓘(ℝ, V1Subspace) 𝓘(ℝ, V1Subspace) ⊤ conjO11Complex :=
  contMDiff_opens_lift conjInvolutionV1CLM conjO11Complex fun _ ↦ rfl

/-- Induced smooth involution of `O00ComplexOpens`. -/
def conjO00Complex (z : O00ComplexOpens) : O00ComplexOpens :=
  ⟨⟨conjInvolution z.1.1, (conjInvolution_mem_V0Subspace_iff z.1.1).mpr z.1.2⟩, trivial⟩

theorem conjO00Complex_involutive : Function.Involutive conjO00Complex :=
  fun z ↦ (o00ComplexOpens_eq_zero (conjO00Complex (conjO00Complex z))).trans
    (o00ComplexOpens_eq_zero z).symm

theorem contMDiff_conjO00Complex :
    ContMDiff 𝓘(ℝ, V0Subspace) 𝓘(ℝ, V0Subspace) ⊤ conjO00Complex :=
  contMDiff_opens_lift conjInvolutionV0CLM conjO00Complex fun z ↦
    (v0Subspace_eq_zero (conjO00Complex z).1).trans (v0Subspace_eq_zero (0 : V0Subspace)).symm

/-- Canonical inclusion $O_{22\mathbb{R}} \hookrightarrow c^{-1}(O_{22})$. -/
noncomputable def inclO22Real (z : O22RealOpens) : O22ComplexOpens :=
  ⟨z.1.1, by
    have hz : z.1.1 1 ≠ 0 := z.2
    rw [mem_O22ComplexOpens_iff, permC_preimage_Oij_22_iff]
    exact ⟨hz, by simpa [((mem_XReal_iff z.1.1).mp z.1.2).2] using hz⟩⟩

/-- Canonical inclusion $O_{11\mathbb{R}} \hookrightarrow c^{-1}(O_{11}) \subset V_1$. -/
noncomputable def inclO11Real (z : O11RealOpens) : O11ComplexOpens :=
  ⟨z.1.1, by
    have hz0 : z.1.1.1 0 ≠ 0 := z.2
    rw [mem_O11ComplexOpens_iff, permC_preimage_Oij_11_iff]
    have hx := (mem_XReal_iff z.1.1.1).mp z.1.2.2
    exact ⟨⟨z.1.1.2.1, by simpa [hx.1] using hz0⟩, ⟨z.1.1.2.2, hz0⟩⟩⟩

/-- Canonical inclusion $O_{00\mathbb{R}} \hookrightarrow c^{-1}(O_{00}) = V_0$. -/
noncomputable def inclO00Real (z : O00RealOpens) : O00ComplexOpens :=
  ⟨⟨z.1.1.1, z.1.1.2⟩, trivial⟩

private lemma isClosed_XReal : IsClosed (XReal : Set (Fin 4 → ℂ)) := by
  have heq : (XReal : Set (Fin 4 → ℂ)) = {z | conjInvolution z = z} := by
    ext z; exact mem_XReal_iff_conjInvolution z
  rw [heq]
  exact isClosed_eq continuous_conjInvolution continuous_id

private lemma isClosed_V1RealSubspace : IsClosed (V1RealSubspace : Set V1Subspace) := by
  have heq : (V1RealSubspace : Set V1Subspace) = Subtype.val ⁻¹' (XReal : Set (Fin 4 → ℂ)) := by
    ext z; exact mem_V1RealSubspace_iff z
  rw [heq]
  exact isClosed_XReal.preimage continuous_subtype_val

private lemma isClosedEmbedding_restrict_preimage {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : Topology.IsClosedEmbedding f)
    {S : Set A} {T : Set B} (hST : S = f ⁻¹' T) (g : S → T)
    (hg : ∀ x : S, (g x : B) = f x.1) : Topology.IsClosedEmbedding g := by
  have hcomp : (Subtype.val : T → B) ∘ g = f ∘ (Subtype.val : S → A) := by
    ext x; exact hg x
  have hemb : Topology.IsEmbedding g := by
    refine Topology.IsEmbedding.subtypeVal.of_comp_iff.mp ?_
    rw [hcomp]
    exact hf.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range g = Subtype.val ⁻¹' Set.range f := by
    ext ⟨y, hy⟩
    simp only [Set.mem_range, Set.mem_preimage, Subtype.ext_iff]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x.1, hx.symm ▸ (hg x).symm⟩
    · rintro ⟨a, ha⟩
      have haS : a ∈ S := by rw [hST, Set.mem_preimage, ha]; exact hy
      exact ⟨⟨a, haS⟩, (hg ⟨a, haS⟩).trans ha⟩
  exact ⟨hemb, hrange ▸ hf.isClosed_range.preimage continuous_subtype_val⟩

/-- `inclO22Real` is smooth from `O22RealOpens` into `O22ComplexOpens` (with scalars
restricted to `ℝ`). -/
theorem contMDiff_inclO22Real :
    ContMDiff 𝓘(ℝ, XReal) (𝓘(ℂ, Fin 4 → ℂ).restrictScalars ℝ) ⊤ inclO22Real := by
  rw [modelWithCornersSelf_restrictScalars]
  let L : XReal →L[ℝ] (Fin 4 → ℂ) := ⟨XReal.subtype, continuous_subtype_val⟩
  exact contMDiff_opens_lift L inclO22Real fun _ ↦ rfl

/-- `inclO22Real` is a closed topological embedding. -/
theorem isClosedEmbedding_inclO22Real : Topology.IsClosedEmbedding inclO22Real := by
  have hpre : (O22RealOpens : Set XReal) = XReal.subtype ⁻¹' (O22ComplexOpens : Set (Fin 4 →
    ℂ)) := by
    ext z
    simp only [SetLike.mem_coe, mem_O22RealOpens_iff, mem_O22Real_iff, Set.mem_preimage,
      mem_O22ComplexOpens_iff, permC_preimage_Oij_22_iff]
    exact ⟨fun h ↦ ⟨h, by simpa [((mem_XReal_iff z.1).mp z.2).2] using h⟩, And.left⟩
  exact isClosedEmbedding_restrict_preimage isClosed_XReal.isClosedEmbedding_subtypeVal hpre
    inclO22Real fun _ ↦ rfl

private lemma contMDiff_opens_of_isLinear {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : TopologicalSpace.Opens E} {V : TopologicalSpace.Opens F}
    (g : E → F) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (c : 𝕜) x, g (c • x) = c • g x) (hcont : Continuous g)
    (f : U → V) (hf : ∀ x : U, (f x : F) = g x.1) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) ⊤ f :=
  contMDiff_opens_lift ⟨⟨⟨g, hadd⟩, hsmul⟩, hcont⟩ f hf

/-- `inclO11Real` is smooth from `O11RealOpens` into `O11ComplexOpens` (with scalars
restricted to `ℝ`). -/
theorem contMDiff_inclO11Real :
    ContMDiff 𝓘(ℝ, V1RealSubspace) (𝓘(ℂ, V1Subspace).restrictScalars ℝ) ⊤ inclO11Real := by
  rw [modelWithCornersSelf_restrictScalars ℝ]
  exact contMDiff_opens_of_isLinear (𝕜 := ℝ) (Subtype.val : V1RealSubspace → V1Subspace)
    (fun _ _ ↦ rfl) (fun c x ↦ Subtype.ext (by simp)) continuous_subtype_val inclO11Real
    fun _ ↦ rfl

/-- `inclO11Real` is a closed topological embedding. -/
theorem isClosedEmbedding_inclO11Real : Topology.IsClosedEmbedding inclO11Real := by
  have hpre : (O11RealOpens : Set V1RealSubspace) =
      V1RealSubspace.subtype ⁻¹' (O11ComplexOpens : Set V1Subspace) := by
    ext z
    simp only [SetLike.mem_coe, mem_O11RealOpens_iff, Set.mem_preimage, mem_O11ComplexOpens_iff,
      permC_preimage_Oij_11_iff]
    have hx := (mem_XReal_iff z.1.1).mp z.2.2
    exact ⟨fun h ↦ ⟨⟨z.1.2.1, by simpa [hx.1] using h⟩, ⟨z.1.2.2, h⟩⟩, fun h ↦ h.2.2⟩
  exact isClosedEmbedding_restrict_preimage
    isClosed_V1RealSubspace.isClosedEmbedding_subtypeVal hpre inclO11Real fun _ ↦ rfl

/-- `inclO00Real` is smooth from `O00RealOpens` into `O00ComplexOpens` (with scalars
restricted to `ℝ`). -/
theorem contMDiff_inclO00Real :
    ContMDiff 𝓘(ℝ, V0RealSubspace) (𝓘(ℂ, V0Subspace).restrictScalars ℝ) ⊤ inclO00Real := by
  rw [modelWithCornersSelf_restrictScalars ℝ]
  let L : V0RealSubspace →L[ℝ] V0Subspace := 0
  have h : ContMDiff 𝓘(ℝ, V0RealSubspace) 𝓘(ℝ, V0Subspace) ⊤ inclO00Real :=
    contMDiff_opens_lift L inclO00Real fun z ↦
      (v0Subspace_eq_zero (inclO00Real z).1).trans (v0Subspace_eq_zero (L z.1)).symm
  exact h

private noncomputable def inclO00RealHomeomorph : O00RealOpens ≃ₜ O00ComplexOpens where
  toFun := inclO00Real
  invFun _ := ⟨0, trivial⟩
  left_inv z := (o00RealOpens_eq_zero z).symm
  right_inv z := (o00ComplexOpens_eq_zero z).symm
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) _) _
  continuous_invFun := continuous_const

/-- `inclO00Real` is a closed topological embedding. -/
theorem isClosedEmbedding_inclO00Real : Topology.IsClosedEmbedding inclO00Real :=
  inclO00RealHomeomorph.isClosedEmbedding

/-- The image of `inclO22Real` is the fixed-point locus of `conjO22Complex`. -/
theorem range_inclO22Real_eq_fixed :
    Set.range inclO22Real = {z : O22ComplexOpens | conjO22Complex z = z} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩
    exact Subtype.ext ((mem_XReal_iff_conjInvolution w.1.1).mp w.1.2)
  · intro hfix
    have hzX : z.1 ∈ XReal := (mem_XReal_iff_conjInvolution z.1).mpr (congrArg Subtype.val hfix)
    have hz1 : z.1 1 ≠ 0 := ((permC_preimage_Oij_22_iff z.1).mp z.2).1
    exact ⟨⟨⟨z.1, hzX⟩, hz1⟩, rfl⟩

/-- The image of `inclO11Real` is the fixed-point locus of `conjO11Complex`. -/
theorem range_inclO11Real_eq_fixed :
    Set.range inclO11Real = {z : O11ComplexOpens | conjO11Complex z = z} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩
    exact Subtype.ext (Subtype.ext ((mem_XReal_iff_conjInvolution w.1.1.1).mp w.1.2.2))
  · intro hfix
    have hzX : z.1.1 ∈ XReal :=
      (mem_XReal_iff_conjInvolution z.1.1).mpr (congrArg (fun u : O11ComplexOpens ↦ u.1.1) hfix)
    have hz0 : z.1.1 0 ≠ 0 := ((permC_preimage_Oij_11_iff z.1.1).mp z.2).2.2
    exact ⟨⟨⟨z.1, (mem_V1RealSubspace_iff z.1).mpr hzX⟩, hz0⟩, rfl⟩

/-- The image of `inclO00Real` is the fixed-point locus of `conjO00Complex`. -/
theorem range_inclO00Real_eq_fixed :
    Set.range inclO00Real = {z : O00ComplexOpens | conjO00Complex z = z} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun _ ↦ (o00ComplexOpens_eq_zero (conjO00Complex z)).trans
      (o00ComplexOpens_eq_zero z).symm,
    fun _ ↦ ⟨⟨0, trivial⟩, (o00ComplexOpens_eq_zero _).trans (o00ComplexOpens_eq_zero z).symm⟩⟩

/-- Real-form relation between the real orbits $O_{ii\mathbb{R}}$ and the complex manifolds
$O_{ii}$ ($i = 0, 1, 2$): fixed-locus characterizations under `matrixVecConjInvolution
involutionJ`, openness/density/conjugation-invariance in the ambient subspaces $V_2 = \mathbb{C}^4$,
$V_1$, $V_0 = \{0\}$, `Submodule.IsRealForm` tangent-space decompositions with matching real and
complex dimensions $(4, 2, 0)$, complex and real `IsManifold` structures, smooth conjugation
involutions, and smooth closed real-form embeddings $O_{ii\mathbb{R}} \hookrightarrow
c^{-1}(O_{ii})$. -/
theorem realForm_orbits_sec232 :
    (∀ z : Fin 4 → ℂ, (z ∈ XReal ∧ z 1 ≠ 0) ↔
        (permC.mulVec z ∈ Oij 2 2 ∧ LinearMap.matrixVecConjInvolution involutionJ z = z)) ∧
    (∀ z : Fin 4 → ℂ, (z ∈ XReal ∧ z 1 = 0 ∧ z 0 ≠ 0) ↔
        (permC.mulVec z ∈ Oij 1 1 ∧ LinearMap.matrixVecConjInvolution involutionJ z = z)) ∧
    (∀ z : Fin 4 → ℂ, (z ∈ XReal ∧ z 1 = 0 ∧ z 0 = 0) ↔
        (permC.mulVec z ∈ Oij 0 0 ∧ LinearMap.matrixVecConjInvolution involutionJ z = z)) ∧
    V0RealSubspace.IsRealForm ∧
    V1RealSubspace.IsRealForm ∧
    XReal.IsRealForm ∧
    (Module.finrank ℝ XReal = 4 ∧ Module.finrank ℂ (Fin 4 → ℂ) = 4) ∧
    (Module.finrank ℝ V1RealSubspace = 2 ∧ Module.finrank ℂ V1Subspace = 2) ∧
    (Module.finrank ℝ V0RealSubspace = 0 ∧ Module.finrank ℂ V0Subspace = 0) ∧
    (permC.mulVec ⁻¹' Oij 1 1 ⊆ (V1Subspace : Set (Fin 4 → ℂ)) ∧
      permC.mulVec ⁻¹' Oij 0 0 = {(0 : Fin 4 → ℂ)}) ∧
    (IsOpen (permC.mulVec ⁻¹' Oij 2 2) ∧ Dense (permC.mulVec ⁻¹' Oij 2 2) ∧
      IsOpen {z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1} ∧
      Dense {z : V1Subspace | permC.mulVec z.1 ∈ Oij 1 1}) ∧
    ((∀ i : Fin 3, ∀ z : Fin 4 → ℂ,
        permC.mulVec (LinearMap.matrixVecConjInvolution involutionJ z) ∈ Oij i i ↔
          permC.mulVec z ∈ Oij i i) ∧
      (∀ z : Fin 4 → ℂ,
        LinearMap.matrixVecConjInvolution involutionJ z ∈ V1Subspace ↔ z ∈ V1Subspace) ∧
      (∀ z : Fin 4 → ℂ,
        LinearMap.matrixVecConjInvolution involutionJ z ∈ V0Subspace ↔ z ∈ V0Subspace)) ∧
    (IsManifold 𝓘(ℂ, Fin 4 → ℂ) ⊤ O22ComplexOpens ∧
      IsManifold 𝓘(ℂ, V1Subspace) ⊤ O11ComplexOpens ∧
      IsManifold 𝓘(ℂ, V0Subspace) ⊤ O00ComplexOpens ∧
      IsManifold 𝓘(ℝ, XReal) ⊤ O22RealOpens ∧
      IsManifold 𝓘(ℝ, V1RealSubspace) ⊤ O11RealOpens ∧
      IsManifold 𝓘(ℝ, V0RealSubspace) ⊤ O00RealOpens) ∧
    (Function.Involutive conjO22Complex ∧
      ContMDiff 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) ⊤ conjO22Complex ∧
      Function.Involutive conjO11Complex ∧
      ContMDiff 𝓘(ℝ, V1Subspace) 𝓘(ℝ, V1Subspace) ⊤ conjO11Complex ∧
      Function.Involutive conjO00Complex ∧
      ContMDiff 𝓘(ℝ, V0Subspace) 𝓘(ℝ, V0Subspace) ⊤ conjO00Complex) ∧
    (Set.range inclO22Real = {z : O22ComplexOpens | conjO22Complex z = z} ∧
      ContMDiff 𝓘(ℝ, XReal) (𝓘(ℂ, Fin 4 → ℂ).restrictScalars ℝ) ⊤ inclO22Real ∧
      Topology.IsClosedEmbedding inclO22Real) ∧
    (Set.range inclO11Real = {z : O11ComplexOpens | conjO11Complex z = z} ∧
      ContMDiff 𝓘(ℝ, V1RealSubspace) (𝓘(ℂ, V1Subspace).restrictScalars ℝ) ⊤ inclO11Real ∧
      Topology.IsClosedEmbedding inclO11Real) ∧
    (Set.range inclO00Real = {z : O00ComplexOpens | conjO00Complex z = z} ∧
      ContMDiff 𝓘(ℝ, V0RealSubspace) (𝓘(ℂ, V0Subspace).restrictScalars ℝ) ⊤ inclO00Real ∧
      Topology.IsClosedEmbedding inclO00Real) := by
  refine ⟨?_, ?_, ?_, isRealForm_V0RealSubspace, isRealForm_V1RealSubspace, isRealForm_XReal,
    ⟨finrank_XReal, by simp⟩, ⟨finrank_V1RealSubspace, finrank_V1Subspace⟩,
    ⟨finrank_V0RealSubspace, finrank_V0Subspace⟩,
    ⟨permC_preimage_Oij_11_subset_V1Subspace, permC_preimage_Oij_00_eq⟩,
    ⟨isOpen_O22Complex, dense_O22Complex, isOpen_O11Complex_in_V1, dense_O11Complex_in_V1⟩,
    ⟨conjInvolution_mem_preimage_Oij_iff, conjInvolution_mem_V1Subspace_iff,
      conjInvolution_mem_V0Subspace_iff⟩,
    ⟨isManifold_O22ComplexOpens, isManifold_O11ComplexOpens, isManifold_O00ComplexOpens,
      isManifold_O22RealOpens, isManifold_O11RealOpens, isManifold_O00RealOpens⟩,
    ⟨conjO22Complex_involutive, contMDiff_conjO22Complex, conjO11Complex_involutive,
      contMDiff_conjO11Complex, conjO00Complex_involutive, contMDiff_conjO00Complex⟩,
    ⟨range_inclO22Real_eq_fixed, contMDiff_inclO22Real, isClosedEmbedding_inclO22Real⟩,
    ⟨range_inclO11Real_eq_fixed, contMDiff_inclO11Real, isClosedEmbedding_inclO11Real⟩,
    ⟨range_inclO00Real_eq_fixed, contMDiff_inclO00Real, isClosedEmbedding_inclO00Real⟩⟩
  · intro z; constructor
    · rintro ⟨hz, hz1⟩
      have hfix := (mem_XReal_iff_conjInvolution z).mp hz
      have h3 : z 3 ≠ 0 := by simpa [((mem_XReal_iff z).mp hz).2] using hz1
      refine ⟨(mem_Oij_22_iff _).mpr ⟨?_, ?_⟩, hfix⟩ <;>
        simp [Matrix.mulVec, dotProduct, Equiv.swap_apply_def, hz1, h3]
    · rintro ⟨hzO, hfix⟩
      refine ⟨(mem_XReal_iff_conjInvolution z).mpr hfix, ?_⟩
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Equiv.swap_apply_def] using
        ((mem_Oij_22_iff _).mp hzO).1
  · intro z; constructor
    · rintro ⟨hz, hz1, hz0⟩
      have hfix := (mem_XReal_iff_conjInvolution z).mp hz
      have hx := (mem_XReal_iff z).mp hz
      have hz2 : z 2 ≠ 0 := by simpa [hx.1] using hz0
      have hz3 : z 3 = 0 := by simpa [hx.2] using hz1
      refine ⟨(mem_Oij_11_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hfix⟩ <;>
        simp [Matrix.mulVec, dotProduct, Equiv.swap_apply_def, hz0, hz1, hz2, hz3]
    · rintro ⟨hzO, hfix⟩
      have hO := (mem_Oij_11_iff _).mp hzO
      refine ⟨(mem_XReal_iff_conjInvolution z).mpr hfix, ?_, ?_⟩
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Equiv.swap_apply_def] using hO.1.1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Equiv.swap_apply_def] using hO.2.2
  · intro z; constructor
    · rintro ⟨hz, hz1, hz0⟩
      have hfix := (mem_XReal_iff_conjInvolution z).mp hz
      have hx := (mem_XReal_iff z).mp hz
      have hz2 : z 2 = 0 := by simpa [hx.1] using hz0
      have hz3 : z 3 = 0 := by simpa [hx.2] using hz1
      refine ⟨(mem_Oij_00_iff _).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hfix⟩ <;>
        simp [Matrix.mulVec, dotProduct, Equiv.swap_apply_def, hz0, hz1, hz2, hz3]
    · rintro ⟨hzO, hfix⟩
      have hO := (mem_Oij_00_iff _).mp hzO
      refine ⟨(mem_XReal_iff_conjInvolution z).mpr hfix, ?_, ?_⟩
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Equiv.swap_apply_def] using hO.1.1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Equiv.swap_apply_def] using hO.2.2

/-! ### Finiteness and Exact Count of $H_{3\mathbb{R}}$-Orbits on $X_\mathbb{R}$ -/

private lemma orbit_eq_of_mem_orbit {G : Type*} [Group G] {α : Type*} [MulAction G α]
    {x y : α} (hxy : x ∈ MulAction.orbit G y) :
    MulAction.orbit G x = MulAction.orbit G y := by
  rcases hxy with ⟨g, rfl⟩
  ext w
  simp only [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨h, hw⟩ ↦ ⟨h * g, by rw [mul_smul, hw]⟩,
    fun ⟨h, hw⟩ ↦ ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul, hw]⟩⟩

/-- The set of all $H_{3\mathbb{R}}$-orbits on $X_\mathbb{R}$ is precisely
$\{O_{22\mathbb{R}}, O_{11\mathbb{R}}, O_{00\mathbb{R}}\}$. -/
theorem range_orbit_H3RealGrp_eq :
    Set.range (MulAction.orbit H3RealGrp (α := XReal)) = {O22Real, O11Real, O00Real} := by
  rcases orbit_H3RealGrp_eq with ⟨h22, h11, h00⟩
  ext S
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ∈ O22Real ∪ O11Real ∪ O00Real :=
      O22Real_union_O11Real_union_O00Real.symm ▸ Set.mem_univ z
    rcases hz with (hz | hz) | hz
    · rw [← h22] at hz; exact Or.inl ((orbit_eq_of_mem_orbit hz).trans h22)
    · rw [← h11] at hz; exact Or.inr (Or.inl ((orbit_eq_of_mem_orbit hz).trans h11))
    · rw [← h00] at hz; exact Or.inr (Or.inr ((orbit_eq_of_mem_orbit hz).trans h00))
  · rintro (rfl | rfl | rfl)
    · exact ⟨rep22R, h22⟩
    · exact ⟨rep11R, h11⟩
    · exact ⟨rep00R, h00⟩

/-- $H_{3\mathbb{R}}$ has finitely many orbits in the real form $X_\mathbb{R}$. -/
theorem finite_orbits_H3RealGrp :
    (Set.range (MulAction.orbit H3RealGrp (α := XReal))).Finite := by
  rw [range_orbit_H3RealGrp_eq]
  exact ((Set.finite_singleton O00Real).insert O11Real).insert O22Real

/-- $H_{3\mathbb{R}}$ has exactly three orbits in the real form $X_\mathbb{R}$. -/
theorem ncard_orbits_H3RealGrp :
    (Set.range (MulAction.orbit H3RealGrp (α := XReal))).ncard = 3 := by
  have h22_11 : O22Real ≠ O11Real := fun h ↦
    Set.disjoint_left.mp disjoint_O22Real_O11Real rep22R_mem_O22Real (h ▸ rep22R_mem_O22Real)
  have h22_00 : O22Real ≠ O00Real := fun h ↦
    Set.disjoint_left.mp disjoint_O22Real_O00Real rep22R_mem_O22Real (h ▸ rep22R_mem_O22Real)
  have h11_00 : O11Real ≠ O00Real := fun h ↦
    Set.disjoint_left.mp disjoint_O11Real_O00Real rep11R_mem_O11Real (h ▸ rep11R_mem_O11Real)
  rw [range_orbit_H3RealGrp_eq,
    Set.ncard_insert_of_notMem (by simp [h22_11, h22_00]),
    Set.ncard_insert_of_notMem (by simp [h11_00]),
    Set.ncard_singleton]

end Papers.arxiv_2402_17340
