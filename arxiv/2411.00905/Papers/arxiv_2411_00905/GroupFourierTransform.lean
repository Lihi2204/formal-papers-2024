module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Harder, Feliks Nüske, Friedrich M.
   Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, "Group-Convolutional Extended
   Dynamic Mode Decomposition", arXiv:2411.00905v2, https://arxiv.org/abs/2411.00905, DOI:
   https://doi.org/10.1016/j.physd.2025.134725. Original paper copyright (c) 2024-2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Character.GroupFourier
public import PaperLib.RepresentationTheory.Rep.Cyclic.Fourier
public import Papers.arxiv_2411_00905.OrbitsAndEquivariance
public import TauCeti.RepresentationTheory.CharacterTable.BlockRepresentation

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matrix Group Representations, Generalized Fourier Transform, Convolution Theorem, and Plancherel

Formalization of Section 2.3 (`\label{sec:convolutions-and-fourier-transform}`) of Harder, Nüske,
Philipp, Schaller, Worthmann, and Peitz, *Group-Convolutional Extended Dynamic Mode Decomposition*
(`arXiv:2411.00905v2`):

- finite-dimensional complex matrix representations `ρ : G →* Matrix (Fin d) (Fin d) ℂ`, matrix
  equivalence, irreducibility, complete families `CompleteIrrepFamily G` satisfying
  `∑ i, d i ^ 2 = |G|`, and unconditional existence of unitary complete families via Weyl's
  unitarian trick;
- the cyclic group `ℤ₃` irreducible characters (`\label{ex:cyclic-group-representation}`) and the
  permutation matrix representation of `S₃` on `ℝ³`;
- the scalar, matrix-valued, and vector-valued generalized Fourier transforms `gftScalar`,
  `gftKernel`, and `gftVec` (`\eqref{eq:generalized-fourier-transform}`), the inverse generalized
  Fourier transform `igftScalar` (`\eqref{eq:generalized-inv-fourier-transform}`), and the matrix
  and vector convolution theorems (`\eqref{eq:convolution-theorem}`);
- Plancherel's identity (`\label{thr:plancherel}`) for unitary complete irreducible families,
  together with a non-unitary counterexample on `Equiv.Perm (Fin 3)` showing why unitarity of
  `Ĝ` is essential;
- specialization to finite abelian groups `ℤ_{p₁} ⊕ ⋯ ⊕ ℤ_{p_m}` and the multi-dimensional
  discrete Fourier transform.

## Main declarations

1. **Matrix representations and unitary complete irreducible families**: `toLinRep`,
   `AreEquivMatrixRep`, `areEquivMatrixRep_iff_nonempty_equiv`, `CompleteIrrepFamily`,
   `CompleteIrrepFamily.equivConjClasses`, `CompleteIrrepFamily.card_eq_card_conjClasses`,
   `IsUnitaryMatrixRep`, `CompleteIrrepFamily.IsUnitary`, and `exists_unitary_completeIrrepFamily`.
2. **Cyclic `ℤ₃` and symmetric `S₃` representation examples**: `cyclicThreeIrrep`,
   `isIrreducible_cyclicThreeIrrep`, `pairwise_inequiv_cyclicThreeIrrep`,
   `sum_deg_sq_cyclicThreeIrrep`, `permThreeMatrixRep`, and `isUnit_permThreeMatrixRep`.
3. **Generalized Fourier transform, inversion, and convolution theorem**: `gftScalar`,
   `igftScalar`, `igftScalar_gftScalar`, `gftScalar_groupConv`, `gftKernel`, `gftVec`,
   `gftVec_convKernelAct`, `convKernelComp`, and `gftKernel_convKernelComp`.
4. **Plancherel's identity and non-unitary counterexample**: `frobeniusNormSq`,
   `frobeniusNormSq_eq_trace_mul_conjTranspose`, `plancherel_scalar`, `plancherel_vec`, and
   `plancherel_not_hold_nonunitary_perm_fin3`.
5. **Abelian groups and multi-dimensional DFT**: `abelianGridChar`,
   `gftScalar_abelianGridChar_eq_dft`, `gftKernel_abelianGridChar_apply`, and
   `gftVec_abelianGridChar_apply`.

## Source correspondence

- `convolutional_edmd.tex` (`arXiv:2411.00905v2`):
  - `\label{sec:convolutions-and-fourier-transform}` & `\label{ex:cyclic-group-representation}`:
    `toLinRep`, `AreEquivMatrixRep`, `areEquivMatrixRep_iff_nonempty_equiv`,
    `CompleteIrrepFamily`, `CompleteIrrepFamily.equivConjClasses`,
    `exists_unitary_completeIrrepFamily`, `cyclicThreeIrrep`, `isIrreducible_cyclicThreeIrrep`,
    `pairwise_inequiv_cyclicThreeIrrep`, `permThreeMatrixRep`, `isUnit_permThreeMatrixRep`.
  - `\label{eq:generalized-fourier-transform}`, `\label{eq:generalized-inv-fourier-transform}`, &
    `\label{eq:convolution-theorem}`: `gftScalar`, `igftScalar`, `igftScalar_gftScalar`,
    `gftScalar_groupConv`, `gftKernel`, `gftVec`, `gftVec_convKernelAct`, `convKernelComp`,
    `gftKernel_convKernelComp`.
  - `\label{thr:plancherel}` & abelian DFT specialization: `frobeniusNormSq`, `plancherel_scalar`,
    `plancherel_vec`, `plancherel_not_hold_nonunitary_perm_fin3`, `abelianGridChar`,
    `gftScalar_abelianGridChar_eq_dft`, `gftKernel_abelianGridChar_apply`,
    `gftVec_abelianGridChar_apply`.

## Formalization notes

1. **Unitarity assumption in `\label{thr:plancherel}`**: Section 2.3 defines representations
   merely as invertible matrix homomorphisms `ρ : G →* Matrix (Fin d) (Fin d) ℂ` without
   requiring unitarity (`(ρ g)ᴴ * ρ g = 1`), yet Lemma 2 (`\label{thr:plancherel}`) states
   Plancherel's identity `‖u‖² = ‖û‖²` using the Frobenius norm without unitarity. Conjugating
   the 2D irreducible representation of `S₃` by `diag(2, 1)` yields a complete family of
   pairwise inequivalent irreducible matrix representations with `∑ d_ρ² = |S₃|` on which
   Plancherel's identity fails (`plancherel_not_hold_nonunitary_perm_fin3`). Under unitarity of
   `Ĝ` (guaranteed to exist for every finite group by `exists_unitary_completeIrrepFamily`),
   Plancherel's identity holds unconditionally (`plancherel_scalar`, `plancherel_vec`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2411_00905

/-! ### 1. Matrix representations, equivalence, and unitary complete irreducible families -/

section MatrixRepresentations

/-- Linear representation `Representation ℂ G (Fin d → ℂ)` induced by a matrix homomorphism
`ρ : G →* Matrix (Fin d) (Fin d) ℂ`. -/
noncomputable def toLinRep {G : Type*} [Monoid G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Representation ℂ G (Fin d → ℂ) :=
  (Matrix.toLinAlgEquiv' (n := Fin d) (R := ℂ)).toMonoidHom.comp ρ

theorem toLinRep_def {G : Type*} [Monoid G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    toLinRep ρ = (Matrix.toLinAlgEquiv' (n := Fin d) (R := ℂ)).toMonoidHom.comp ρ := rfl

@[simp, grind =] theorem toLinRep_apply {G : Type*} [Monoid G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) (v : Fin d → ℂ) :
    toLinRep ρ g v = (ρ g) *ᵥ v := rfl

/-- Matrix-entry recovery for `toLinRep ρ` in the standard basis `Pi.basisFun ℂ (Fin d)`. -/
theorem toMatrix_toLinRep {G : Type*} [Monoid G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)) (toLinRep ρ g) = ρ g := by
  ext i j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Two matrix representations `ρ, σ : G →* Matrix (Fin d) (Fin d) ℂ` are **equivalent** if there
exists an invertible matrix `T` such that `ρ g = T⁻¹ * σ g * T` for all `g : G`. -/
def AreEquivMatrixRep {G : Type*} [Monoid G] {d : ℕ}
    (ρ σ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ T : (Matrix (Fin d) (Fin d) ℂ)ˣ, ∀ g : G, ρ g = T⁻¹.1 * σ g * T.1

theorem areEquivMatrixRep_def {G : Type*} [Monoid G] {d : ℕ}
    (ρ σ : G →* Matrix (Fin d) (Fin d) ℂ) :
    AreEquivMatrixRep ρ σ ↔
      ∃ T : (Matrix (Fin d) (Fin d) ℂ)ˣ, ∀ g : G, ρ g = T⁻¹.1 * σ g * T.1 := Iff.rfl

/-- Matrix representation equivalence `AreEquivMatrixRep ρ σ` coincides with representation
equivalence `Nonempty ((toLinRep ρ).Equiv (toLinRep σ))`. -/
theorem areEquivMatrixRep_iff_nonempty_equiv {G : Type*} [Monoid G] {d : ℕ}
    (ρ σ : G →* Matrix (Fin d) (Fin d) ℂ) :
    AreEquivMatrixRep ρ σ ↔ Nonempty ((toLinRep ρ).Equiv (toLinRep σ)) := by
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · let eLin : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun v ↦ T.1 *ᵥ v
        invFun := fun v ↦ T⁻¹.1 *ᵥ v
        left_inv := fun v ↦ by
          change T⁻¹.1 *ᵥ (T.1 *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          change T.1 *ᵥ (T⁻¹.1 *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
        map_add' := fun u v ↦ Matrix.mulVec_add T.1 u v
        map_smul' := fun c v ↦ Matrix.mulVec_smul T.1 c v }
    refine ⟨Representation.Equiv.mk eLin fun g ↦ LinearMap.ext fun v ↦ ?_⟩
    simp [eLin, hT g, Matrix.mulVec_mulVec, mul_assoc]
  · let b := Pi.basisFun ℂ (Fin d)
    let M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b e.toLinearEquiv
    let Minv : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b e.symm.toLinearEquiv
    have h1 : Minv * M = 1 := by
      rw [← LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
        show (e.symm.toLinearEquiv : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp
          (e.toLinearEquiv : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = LinearMap.id from
          LinearMap.ext fun v ↦ e.symm_apply_apply v,
        LinearMap.toMatrix_id]
    have h2 : M * Minv = 1 := by
      rw [← LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
        show (e.toLinearEquiv : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp
          (e.symm.toLinearEquiv : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = LinearMap.id from
          LinearMap.ext fun v ↦ e.apply_symm_apply v,
        LinearMap.toMatrix_id]
    let T : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨M, Minv, h2, h1⟩
    refine ⟨T, fun g ↦ ?_⟩
    have hinter : (e.toLinearEquiv : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp (toLinRep ρ g) =
        (toLinRep σ g).comp (e.toLinearEquiv : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :=
      LinearMap.ext fun v ↦
        Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
    have hmat := congrArg (LinearMap.toMatrix b b) hinter
    rw [LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
      LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
      toMatrix_toLinRep, toMatrix_toLinRep] at hmat
    calc
      ρ g = 1 * ρ g := (Matrix.one_mul _).symm
      _ = Minv * (M * ρ g) := by rw [← h1, Matrix.mul_assoc]
      _ = T⁻¹.1 * σ g * T.1 := by rw [hmat, Matrix.mul_assoc]; rfl

end MatrixRepresentations

/-- A matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ` is **unitary** if `(ρ g)ᴴ * ρ g = 1`
for every `g : G`. -/
def IsUnitaryMatrixRep {G : Type*} [Monoid G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ g : G, (ρ g)ᴴ * ρ g = 1

theorem isUnitaryMatrixRep_def {G : Type*} [Monoid G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    IsUnitaryMatrixRep ρ ↔ ∀ g : G, (ρ g)ᴴ * ρ g = 1 := Iff.rfl

/-- Unitary matrix representations preserve the standard Hermitian inner product on `Fin d → ℂ`. -/
theorem isUnitaryMatrixRep_inner {G : Type*} [Monoid G] {d : ℕ}
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (hunit : IsUnitaryMatrixRep ρ)
    (g : G) (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪WithLp.toLp 2 (toLinRep ρ g u.ofLp), WithLp.toLp 2 (toLinRep ρ g v.ofLp)⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hcoord : ∀ x y : Fin d → ℂ,
      (∑ i : Fin d, star ((ρ g *ᵥ x) i) * (ρ g *ᵥ y) i) =
        ∑ j : Fin d, star (x j) * y j := by
    intro x y
    calc
      ∑ i : Fin d, star ((ρ g *ᵥ x) i) * (ρ g *ᵥ y) i
          = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              star (x j) * (((ρ g)ᴴ j i * ρ g i k) * y k) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = ∑ j : Fin d, ∑ k : Fin d,
            star (x j) * ((∑ i : Fin d, (ρ g)ᴴ j i * ρ g i k) * y k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ j : Fin d, ∑ k : Fin d, star (x j) * ((1 : Matrix (Fin d) (Fin d) ℂ) j k * y k) := by
          have hmul : ∀ j k : Fin d, (∑ i : Fin d, (ρ g)ᴴ j i * ρ g i k) =
              (1 : Matrix (Fin d) (Fin d) ℂ) j k := fun j k ↦
            congrFun (congrFun (hunit g) j) k
          simp_rw [hmul]
      _ = ∑ j : Fin d, star (x j) * y j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.one_apply]
  simpa [PiLp.inner_apply, RCLike.inner_apply, toLinRep_apply, mul_comm] using hcoord u.ofLp v.ofLp

/-- Complete set `Ĝ` of pairwise inequivalent complex irreducible matrix representations of a
finite group `G`, satisfying `∑ i, d i ^ 2 = |G|`. -/
structure CompleteIrrepFamily.{u} (G : Type u) [Group G] [Fintype G] where
  /-- Index set parameterizing the equivalence classes of irreducible representations. -/
  ι : Type u
  /-- Finiteness of the index set `ι`. -/
  [fintype_ι : Fintype ι]
  /-- Degree `d_ρ` of each irreducible representation. -/
  d : ι → ℕ
  /-- Matrix representation `ρ : G →* Matrix (Fin (d i)) (Fin (d i)) ℂ` for each `i : ι`. -/
  ρ : ∀ i : ι, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ
  /-- Each representation in the family is irreducible. -/
  isIrreducible : ∀ i : ι, (toLinRep (ρ i)).IsIrreducible
  /-- Distinct indices correspond to inequivalent representations. -/
  pairwise_inequiv : Pairwise fun i j ↦ IsEmpty ((toLinRep (ρ i)).Equiv (toLinRep (ρ j)))
  /-- Burnside-Wedderburn dimension identity `∑_{ρ ∈ Ĝ} d_ρ² = |G|`. -/
  sum_deg_sq : ∑ i : ι, d i ^ 2 = Fintype.card G

attribute [local instance] CompleteIrrepFamily.fintype_ι

/-- A complete irreducible family is **unitary** if every representation in `Ĝ` is unitary. -/
def CompleteIrrepFamily.IsUnitary {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) : Prop :=
  ∀ i : F.ι, IsUnitaryMatrixRep (F.ρ i)

section CompleteFamilyProps
variable {G : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)

/-- Every complete family of pairwise inequivalent irreducibles with `∑ d_i² = |G|` bijects with
`ConjClasses G`. -/
noncomputable def CompleteIrrepFamily.equivConjClasses : F.ι ≃ ConjClasses G := by
  classical
  have : ∀ i : F.ι, (toLinRep (F.ρ i)).IsIrreducible := F.isIrreducible
  have hwed := TauCeti.exists_irreducible_family_conjClasses ℂ G
  let d₀ : ConjClasses G → ℕ := hwed.choose
  let ρ₀ : ∀ C : ConjClasses G, Representation ℂ G (Fin (d₀ C) → ℂ) := hwed.choose_spec.choose
  have hirr₀ : ∀ C : ConjClasses G, (ρ₀ C).IsIrreducible := hwed.choose_spec.choose_spec.1
  have hind₀ : Pairwise fun C D ↦ IsEmpty ((ρ₀ C).Equiv (ρ₀ D)) :=
    hwed.choose_spec.choose_spec.2.1
  have hsum₀ : ∑ C : ConjClasses G, d₀ C ^ 2 = Fintype.card G := by
    simpa [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using
      hwed.choose_spec.choose_spec.2.2
  have hex : ∀ i : F.ι, ∃ C : ConjClasses G, Nonempty ((toLinRep (F.ρ i)).Equiv (ρ₀ C)) :=
    fun i ↦ TauCeti.ClassFunction.exists_nonempty_equiv ρ₀ hind₀ (by simp) (toLinRep (F.ρ i))
  choose f hf using hex
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have heq : Nonempty ((toLinRep (F.ρ i)).Equiv (toLinRep (F.ρ j))) :=
      ⟨(hf i).some.trans (hij ▸ (hf j).some.symm)⟩
    exact (F.pairwise_inequiv hne).elim heq.some
  have hdeg : ∀ i : F.ι, F.d i = d₀ (f i) := fun i ↦ by
    have hfin := (hf i).some.toLinearEquiv.finrank_eq
    simpa [Module.finrank_fin_fun] using hfin
  have hsurj : Function.Surjective f := by
    intro C
    by_contra hnot
    have hsub : Finset.univ.image f ⊆ Finset.univ.erase C := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨i, -, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnot ⟨i, hEq⟩, Finset.mem_univ _⟩
    have himg : (∑ i : F.ι, d₀ (f i) ^ 2) = ∑ D ∈ Finset.univ.image f, d₀ D ^ 2 :=
      (Finset.sum_image (f := fun D ↦ d₀ D ^ 2) (g := f) (fun _ _ _ _ h ↦ hinj h)).symm
    have hle : ∑ i : F.ι, F.d i ^ 2 ≤ ∑ D ∈ Finset.univ.erase C, d₀ D ^ 2 := by
      calc
        ∑ i : F.ι, F.d i ^ 2 = ∑ i : F.ι, d₀ (f i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hdeg i]
        _ = ∑ D ∈ Finset.univ.image f, d₀ D ^ 2 := himg
        _ ≤ ∑ D ∈ Finset.univ.erase C, d₀ D ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hfin_pos : 0 < d₀ C := by
      have hp := (hirr₀ C).finrank_pos
      simpa [Module.finrank_fin_fun] using hp
    have hpos : 0 < d₀ C ^ 2 := sq_pos_of_pos hfin_pos
    have hsplit : ∑ D : ConjClasses G, d₀ D ^ 2 =
        d₀ C ^ 2 + ∑ D ∈ Finset.univ.erase C, d₀ D ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ C)).symm
    linarith [F.sum_deg_sq, hsum₀]
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

/-- The number of equivalence classes in `CompleteIrrepFamily G` equals
`Nat.card (ConjClasses G)`. -/
theorem CompleteIrrepFamily.card_eq_card_conjClasses :
    Nat.card F.ι = Nat.card (ConjClasses G) :=
  Nat.card_congr F.equivConjClasses

end CompleteFamilyProps

section UnitaryExistence

private def avgInner (G : Type*) [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) : ℂ :=
  ∑ g : G, ∑ k : Fin d, star ((ρ g *ᵥ u) k) * (ρ g *ᵥ v) k

private lemma avgInner_conj_symm {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    starRingEnd ℂ (avgInner G ρ v u) = avgInner G ρ u v := by
  simp only [avgInner, map_sum, map_mul]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change star (star ((ρ g *ᵥ v) k)) * star ((ρ g *ᵥ u) k) =
    star ((ρ g *ᵥ u) k) * (ρ g *ᵥ v) k
  rw [star_star, mul_comm]

private lemma avgInner_re_self_nonneg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    0 ≤ (avgInner G ρ u u).re := by
  simp only [avgInner, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  have hmul : star ((ρ g *ᵥ u) k) * (ρ g *ᵥ u) k = ((‖(ρ g *ᵥ u) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]
  exact sq_nonneg _

private lemma avgInner_self_eq_zero_iff {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    avgInner G ρ u u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by subst hu; simp [avgInner]⟩
  have hre : (avgInner G ρ u u).re = 0 := by rw [h0, Complex.zero_re]
  have hterm : ∀ g : G, ∀ k : Fin d,
      (star ((ρ g *ᵥ u) k) * (ρ g *ᵥ u) k).re = ‖(ρ g *ᵥ u) k‖ ^ 2 := fun g k ↦ by
    have hmul : star ((ρ g *ᵥ u) k) * (ρ g *ᵥ u) k = ((‖(ρ g *ᵥ u) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  simp only [avgInner, Complex.re_sum, hterm] at hre
  have hg1 : ∑ k : Fin d, ‖(ρ 1 *ᵥ u) k‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
      hre 1 (Finset.mem_univ 1)
  ext k
  have hk0 : ‖(ρ 1 *ᵥ u) k‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hg1 k (Finset.mem_univ k)
  rw [map_one, Matrix.one_mulVec] at hk0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)

private lemma avgInner_mulVec_invariant {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) (u v : Fin d → ℂ) :
    avgInner G ρ (ρ g *ᵥ u) (ρ g *ᵥ v) = avgInner G ρ u v := by
  unfold avgInner
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  simp [Matrix.mulVec_mulVec, map_mul]

private structure AvgVec {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) where
  toFun : Fin d → ℂ

private instance {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : AddCommGroup (AvgVec ρ) where
  add u v := ⟨u.toFun + v.toFun⟩
  add_assoc _ _ _ := congrArg AvgVec.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg AvgVec.mk (zero_add _)
  add_zero _ := congrArg AvgVec.mk (add_zero _)
  nsmul n a := ⟨n • a.toFun⟩
  nsmul_zero _ := congrArg AvgVec.mk (zero_nsmul _)
  nsmul_succ n a := congrArg AvgVec.mk (succ_nsmul _ _)
  neg a := ⟨-a.toFun⟩
  zsmul n a := ⟨n • a.toFun⟩
  zsmul_zero' _ := congrArg AvgVec.mk (zero_zsmul _)
  zsmul_succ' n a := congrArg AvgVec.mk (SubNegMonoid.zsmul_succ' n a.toFun)
  zsmul_neg' n a := congrArg AvgVec.mk (SubNegMonoid.zsmul_neg' n a.toFun)
  neg_add_cancel _ := congrArg AvgVec.mk (neg_add_cancel _)
  add_comm _ _ := congrArg AvgVec.mk (add_comm _ _)

private instance {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Module ℂ (AvgVec ρ) where
  smul c a := ⟨c • a.toFun⟩
  one_smul _ := congrArg AvgVec.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg AvgVec.mk (mul_smul _ _ _)
  smul_zero _ := congrArg AvgVec.mk (smul_zero _)
  smul_add _ _ _ := congrArg AvgVec.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg AvgVec.mk (add_smul _ _ _)
  zero_smul _ := congrArg AvgVec.mk (zero_smul _ _)

@[instance_reducible]
private noncomputable def avgVecCore {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : PreInnerProductSpace.Core ℂ (AvgVec ρ) where
  inner u v := avgInner G ρ u.toFun v.toFun
  conj_inner_symm u v := avgInner_conj_symm ρ u.toFun v.toFun
  re_inner_nonneg u := avgInner_re_self_nonneg ρ u.toFun
  add_left u₁ u₂ v := by
    change avgInner G ρ (u₁.toFun + u₂.toFun) v.toFun =
      avgInner G ρ u₁.toFun v.toFun + avgInner G ρ u₂.toFun v.toFun
    simp only [avgInner, Matrix.mulVec_add, Pi.add_apply, star_add, add_mul,
      Finset.sum_add_distrib]
  smul_left u v c := by
    change avgInner G ρ (c • u.toFun) v.toFun = starRingEnd ℂ c * avgInner G ρ u.toFun v.toFun
    simp only [avgInner, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, star_mul',
      RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private noncomputable instance {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : NormedAddCommGroup (AvgVec ρ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (AvgVec ρ) _ _ _
    { __ := avgVecCore ρ
      definite := fun u h0 ↦ congrArg AvgVec.mk ((avgInner_self_eq_zero_iff ρ u.toFun).mp h0) }

private noncomputable instance {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : InnerProductSpace ℂ (AvgVec ρ) :=
  InnerProductSpace.ofCore (avgVecCore ρ)

private def avgVecLinearEquiv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : AvgVec ρ ≃ₗ[ℂ] (Fin d → ℂ) where
  toFun := AvgVec.toFun
  invFun := AvgVec.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : FiniteDimensional ℂ (AvgVec ρ) :=
  (avgVecLinearEquiv ρ).symm.finiteDimensional

/-- Every finite group `G` admits a unitary complete family of pairwise inequivalent irreducible
complex matrix representations `F : CompleteIrrepFamily G` (`F.IsUnitary`), constructed from the
Wedderburn block decomposition via Weyl's unitarian trick. -/
theorem exists_unitary_completeIrrepFamily (G : Type*) [Group G] [Fintype G] :
    ∃ F : CompleteIrrepFamily G, F.IsUnitary := by
  classical
  have hwed := TauCeti.exists_irreducible_family_conjClasses ℂ G
  let d : ConjClasses G → ℕ := hwed.choose
  let ρ₀ : ∀ C : ConjClasses G, Representation ℂ G (Fin (d C) → ℂ) := hwed.choose_spec.choose
  have hirr₀ : ∀ C : ConjClasses G, (ρ₀ C).IsIrreducible := hwed.choose_spec.choose_spec.1
  have hind₀ : Pairwise fun C D ↦ IsEmpty ((ρ₀ C).Equiv (ρ₀ D)) :=
    hwed.choose_spec.choose_spec.2.1
  have hsum₀ : ∑ C : ConjClasses G, d C ^ 2 = Fintype.card G := by
    simpa [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using
      hwed.choose_spec.choose_spec.2.2
  let ρMat₀ : ∀ C : ConjClasses G, G →* Matrix (Fin (d C)) (Fin (d C)) ℂ := fun C ↦
    (Matrix.toLinAlgEquiv' (n := Fin (d C)) (R := ℂ)).symm.toMonoidHom.comp (ρ₀ C)
  let ρAvg : ∀ C : ConjClasses G, Representation ℂ G (AvgVec (ρMat₀ C)) := fun C ↦
    { toFun g := (avgVecLinearEquiv (ρMat₀ C)).symm.toLinearMap.comp
        ((ρ₀ C g).comp (avgVecLinearEquiv (ρMat₀ C)).toLinearMap)
      map_one' := LinearMap.ext fun v ↦ by simp
      map_mul' g h := LinearMap.ext fun v ↦ by simp [map_mul] }
  have hfinrank : ∀ C : ConjClasses G, Module.finrank ℂ (AvgVec (ρMat₀ C)) = d C := fun C ↦ by
    rw [(avgVecLinearEquiv (ρMat₀ C)).finrank_eq, Module.finrank_fin_fun]
  let b : ∀ C : ConjClasses G, OrthonormalBasis (Fin (d C)) ℂ (AvgVec (ρMat₀ C)) := fun C ↦
    (stdOrthonormalBasis ℂ (AvgVec (ρMat₀ C))).reindex (finCongr (hfinrank C))
  let ρ : ∀ C : ConjClasses G, G →* Matrix (Fin (d C)) (Fin (d C)) ℂ := fun C ↦
    (LinearMap.toMatrixAlgEquiv (b C).toBasis).toMonoidHom.comp (ρAvg C)
  let eB : ∀ C : ConjClasses G, (Fin (d C) → ℂ) ≃ₗ[ℂ] AvgVec (ρMat₀ C) := fun C ↦
    ((b C).repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin (d C) → ℂ))).symm
  have hequiv : ∀ C : ConjClasses G, (toLinRep (ρ C)).Equiv (ρ₀ C) := fun C ↦
    Representation.Equiv.mk ((eB C).trans (avgVecLinearEquiv (ρMat₀ C))) fun g ↦
      LinearMap.ext fun v ↦ by
        have hrepr : ∀ w : Fin (d C) → ℂ, (b C).toBasis.repr (eB C w) = w := fun w ↦ by
          ext i
          rw [(b C).coe_toBasis_repr_apply]
          simp [eB]
        have hmv :=
          LinearMap.toMatrix_mulVec_repr (b C).toBasis (b C).toBasis (ρAvg C g) (eB C v)
        change ρ C g *ᵥ ((b C).toBasis.repr (eB C v)) =
          (b C).toBasis.repr (ρAvg C g (eB C v)) at hmv
        rw [hrepr v] at hmv
        have hstep : eB C (ρ C g *ᵥ v) = ρAvg C g (eB C v) := by
          apply (b C).toBasis.repr.injective
          ext i
          exact congrFun ((hrepr (ρ C g *ᵥ v)).trans hmv) i
        simpa [toLinRep_apply, ρAvg] using congrArg (avgVecLinearEquiv (ρMat₀ C)) hstep
  have hirr : ∀ C : ConjClasses G, (toLinRep (ρ C)).IsIrreducible := fun C ↦
    Representation.isIrreducible_of_linearEquiv (hequiv C).symm.toLinearEquiv
      (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _
        (hequiv C).symm.toIntertwiningMap g v)
      (hirr₀ C)
  have hind : Pairwise fun C D ↦ IsEmpty ((toLinRep (ρ C)).Equiv (toLinRep (ρ D))) :=
    fun C D hCD ↦ ⟨fun e ↦ (hind₀ hCD).elim ((hequiv C).symm.trans (e.trans (hequiv D)))⟩
  have hunit : ∀ C : ConjClasses G, IsUnitaryMatrixRep (ρ C) := fun C g ↦ by
    ext i j
    have hact : ∀ w : AvgVec (ρMat₀ C), (ρAvg C g w).toFun = ρMat₀ C g *ᵥ w.toFun := fun w ↦ by
      have hlin := AlgEquiv.apply_symm_apply
        (Matrix.toLinAlgEquiv' (n := Fin (d C)) (R := ℂ)) (ρ₀ C g)
      exact (LinearMap.congr_fun hlin w.toFun).symm
    have hinner_g : ∀ u v : AvgVec (ρMat₀ C), ⟪ρAvg C g u, ρAvg C g v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v ↦ by
      change avgInner G (ρMat₀ C) (ρAvg C g u).toFun (ρAvg C g v).toFun =
        avgInner G (ρMat₀ C) u.toFun v.toFun
      rw [hact u, hact v]
      exact avgInner_mulVec_invariant (ρMat₀ C) g u.toFun v.toFun
    have hentry : ∀ a c : Fin (d C), ρ C g a c = ⟪b C a, ρAvg C g (b C c)⟫_ℂ := fun a c ↦ by
      change LinearMap.toMatrix (b C).toBasis (b C).toBasis (ρAvg C g) a c = _
      rw [LinearMap.toMatrix_apply, (b C).coe_toBasis, (b C).coe_toBasis_repr_apply,
        (b C).repr_apply_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hentry]
    have hsum : (∑ k : Fin (d C), star ⟪b C k, ρAvg C g (b C i)⟫_ℂ *
        ⟪b C k, ρAvg C g (b C j)⟫_ℂ) = ⟪ρAvg C g (b C i), ρAvg C g (b C j)⟫_ℂ := by
      simpa only [inner_conj_symm, RCLike.star_def] using
        (b C).sum_inner_mul_inner (ρAvg C g (b C i)) (ρAvg C g (b C j))
    rw [hsum, hinner_g]
    exact orthonormal_iff_ite.mp (b C).orthonormal i j
  exact ⟨⟨ConjClasses G, d, ρ, hirr, hind, hsum₀⟩, hunit⟩

end UnitaryExistence

/-! ### 2. Examples: Cyclic group `ℤ₃` and symmetric group `S₃` representations -/

section RepresentationExamples

/-- The `k`-th one-dimensional irreducible complex representation `ρ_k(g) = exp(-2π i g k / 3)` of
the cyclic group `Multiplicative (ZMod 3)` (`\label{ex:cyclic-group-representation}`). -/
noncomputable def cyclicThreeIrrep (k : ZMod 3) :
    Multiplicative (ZMod 3) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ ↦
    Complex.exp (-2 * Real.pi * Complex.I * (g.toAdd.val : ℂ) * (k.val : ℂ) / 3)
  map_one' := by
    ext i j; fin_cases i; fin_cases j; simp
  map_mul' g h := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, toAdd_mul, ← Complex.exp_add]
    have hmod : ((g.toAdd + h.toAdd).val : ℂ) =
        (g.toAdd.val : ℂ) + (h.toAdd.val : ℂ) -
          3 * (((g.toAdd.val + h.toAdd.val) / 3 : ℕ) : ℂ) := by
      have hnat := Nat.mod_add_div (g.toAdd.val + h.toAdd.val) 3
      have hcast : (((g.toAdd + h.toAdd).val : ℕ) : ℂ) +
          3 * (((g.toAdd.val + h.toAdd.val) / 3 : ℕ) : ℂ) =
          (g.toAdd.val : ℂ) + (h.toAdd.val : ℂ) := by
        exact_mod_cast (by simpa [ZMod.val_add] using hnat)
      linear_combination hcast
    rw [hmod]
    have hexp_eq :
        -2 * (Real.pi : ℂ) * Complex.I *
            ((g.toAdd.val : ℂ) + (h.toAdd.val : ℂ) -
              3 * (((g.toAdd.val + h.toAdd.val) / 3 : ℕ) : ℂ)) * (k.val : ℂ) / 3 =
          (-2 * (Real.pi : ℂ) * Complex.I * (g.toAdd.val : ℂ) * (k.val : ℂ) / 3 +
            -2 * (Real.pi : ℂ) * Complex.I * (h.toAdd.val : ℂ) * (k.val : ℂ) / 3) +
            (((g.toAdd.val + h.toAdd.val) / 3 * k.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Each `cyclicThreeIrrep k` (`k : ZMod 3`) is irreducible. -/
theorem isIrreducible_cyclicThreeIrrep (k : ZMod 3) :
    (toLinRep (cyclicThreeIrrep k)).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℂ)

/-- The three characters `cyclicThreeIrrep k` (`k = 0, 1, 2`) are pairwise inequivalent. -/
theorem pairwise_inequiv_cyclicThreeIrrep :
    Pairwise fun j k : ZMod 3 ↦
      IsEmpty ((toLinRep (cyclicThreeIrrep j)).Equiv (toLinRep (cyclicThreeIrrep k))) := by
  intro j k hjk
  refine ⟨fun e ↦ ?_⟩
  have hchar := congrFun (Representation.char_iso e) (Multiplicative.ofAdd (1 : ZMod 3))
  have htr : ∀ m : ZMod 3,
      (toLinRep (cyclicThreeIrrep m)).character (Multiplicative.ofAdd (1 : ZMod 3)) =
        Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / 3) := fun m ↦ by
    let b1 := Pi.basisFun ℂ (Fin 1)
    have hcast1 : ((1 : ZMod 3).cast : ℂ) = 1 := by
      change (((1 : ZMod 3).val : ℕ) : ℂ) = 1
      exact Nat.cast_one
    unfold Representation.character
    rw [LinearMap.trace_eq_matrix_trace ℂ b1, toMatrix_toLinRep]
    simp [Matrix.trace, cyclicThreeIrrep, hcast1]
  rw [htr j, htr k] at hchar
  have h1 : Complex.exp (-2 * Real.pi * Complex.I * ((j.val : ℂ) - (k.val : ℂ)) / 3) = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) - (k.val : ℂ)) / 3 =
        (-2 * Real.pi * Complex.I * (j.val : ℂ) / 3) -
          (-2 * Real.pi * Complex.I * (k.val : ℂ) / 3) by ring,
      Complex.exp_sub, hchar, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hdiff : ((j.val : ℂ) - (k.val : ℂ)) = (-3 : ℂ) * (n : ℂ) := by
    have hmul : -2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) - (k.val : ℂ)) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * 3 := by
      calc
        -2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) - (k.val : ℂ))
            = (-2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) - (k.val : ℂ)) / 3) * 3 := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * 3 := by rw [hn]
    have hcancel : (2 * (Real.pi : ℂ) * Complex.I) * ((j.val : ℂ) - (k.val : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((-3 : ℂ) * (n : ℂ)) := by linear_combination -hmul
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI) hcancel
  have hint : (j.val : ℤ) - (k.val : ℤ) = -3 * n := by exact_mod_cast hdiff
  fin_cases j <;> fin_cases k <;> dsimp [ZMod.val] at hjk hint <;>
    first | exact (hjk rfl).elim | omega

/-- The squares of the degrees of `cyclicThreeIrrep k` (`k ∈ ZMod 3`) sum to `|ZMod 3| = 3`. -/
theorem sum_deg_sq_cyclicThreeIrrep :
    ∑ _k : ZMod 3, (1 : ℕ) ^ 2 = Fintype.card (Multiplicative (ZMod 3)) := by decide

/-- Natural three-dimensional permutation matrix representation `ρ(σ)_{i, j} = δ_{i, σ(j)}` of
`Equiv.Perm (Fin 3)` on `ℝ³`. -/
def permThreeMatrixRep : Equiv.Perm (Fin 3) →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun σ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' σ τ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Finset.sum_eq_single (τ j)]
    · by_cases hi : i = σ (τ j) <;> simp [hi]
    · intro k _ hk; simp [hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

@[simp, grind =] theorem permThreeMatrixRep_apply (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    permThreeMatrixRep σ i j = if i = σ j then 1 else 0 := rfl

/-- Every permutation matrix `permThreeMatrixRep σ` is invertible with inverse
`permThreeMatrixRep σ⁻¹`. -/
theorem isUnit_permThreeMatrixRep (σ : Equiv.Perm (Fin 3)) :
    IsUnit (permThreeMatrixRep σ) :=
  ⟨⟨permThreeMatrixRep σ, permThreeMatrixRep σ⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩

end RepresentationExamples

/-! ### 3. Generalized Fourier transform, Fourier inversion, and convolution theorem -/

section GeneralizedFourierTransform

/-- Scalar generalized Fourier transform `û(ρ) = ∑_{g ∈ G} u(g) • ρ(g)` of `u : G → ℂ` at a
matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ`
(`\eqref{eq:generalized-fourier-transform}`). -/
def gftScalar {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, u g • ρ g

theorem gftScalar_def {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → ℂ) :
    gftScalar ρ u = ∑ g : G, u g • ρ g := rfl

@[simp, grind =] theorem gftScalar_apply {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → ℂ) (i j : Fin d) :
    gftScalar ρ u i j = ∑ g : G, u g * ρ g i j := by
  simp [gftScalar_def, Matrix.sum_apply]

@[simp] theorem gftScalar_zero {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : gftScalar ρ 0 = 0 := by simp [gftScalar_def]

@[simp] theorem gftScalar_add {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : G → ℂ) :
    gftScalar ρ (u + v) = gftScalar ρ u + gftScalar ρ v := by
  simp [gftScalar_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem gftScalar_sub {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : G → ℂ) :
    gftScalar ρ (u - v) = gftScalar ρ u - gftScalar ρ v := by
  simp [gftScalar_def, sub_smul, Finset.sum_sub_distrib]

@[simp] theorem gftScalar_smul {G : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (u : G → ℂ) :
    gftScalar ρ (c • u) = c • gftScalar ρ u := by
  simp [gftScalar_def, Finset.smul_sum, mul_smul]

/-- Bridge between `gftScalar ρ u` and the operator-valued
`TauCeti.fourierTransform u (toLinRep ρ)`. -/
theorem toMatrix_fourierTransform_toLinRep {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
      (TauCeti.fourierTransform u (toLinRep ρ)) = gftScalar ρ u := by
  ext i j
  simp only [TauCeti.fourierTransform_def, gftScalar_apply, LinearMap.toMatrix_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, toLinRep_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [Matrix.mulVec_single]

/-- Inverse generalized Fourier transform on scalar functions over a complete family `F`
(`\eqref{eq:generalized-inv-fourier-transform}`). -/
noncomputable def igftScalar {G : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)
    (uHat : ∀ i : F.ι, Matrix (Fin (F.d i)) (Fin (F.d i)) ℂ) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ *
    ∑ i : F.ι, (F.d i : ℂ) * Matrix.trace (F.ρ i g⁻¹ * uHat i)

theorem igftScalar_def {G : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)
    (uHat : ∀ i : F.ι, Matrix (Fin (F.d i)) (Fin (F.d i)) ℂ) (g : G) :
    igftScalar F uHat g = (Fintype.card G : ℂ)⁻¹ *
      ∑ i : F.ι, (F.d i : ℂ) * Matrix.trace (F.ρ i g⁻¹ * uHat i) := rfl

/-- **Generalized Fourier Inversion Theorem** (`\eqref{eq:generalized-inv-fourier-transform}`):
`igftScalar F (fun i ↦ gftScalar (F.ρ i) u) = u` for every `u : G → ℂ`. -/
theorem igftScalar_gftScalar {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (u : G → ℂ) :
    igftScalar F (fun i ↦ gftScalar (F.ρ i) u) = u := by
  have : ∀ i : F.ι, (toLinRep (F.ρ i)).IsIrreducible := F.isIrreducible
  ext g
  have hinv := TauCeti.fourier_inversion (fun i ↦ toLinRep (F.ρ i))
    F.pairwise_inequiv F.card_eq_card_conjClasses u g
  rw [igftScalar_def, hinv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b := Pi.basisFun ℂ (Fin (F.d i))
  rw [Module.finrank_fin_fun, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b), toMatrix_toLinRep,
    toMatrix_fourierTransform_toLinRep]

/-- **Scalar Convolution Theorem**:
`gftScalar ρ (TauCeti.groupConv u v) = gftScalar ρ u * gftScalar ρ v`. -/
theorem gftScalar_groupConv {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : G → ℂ) :
    gftScalar ρ (TauCeti.groupConv u v) = gftScalar ρ u * gftScalar ρ v := by
  let b := Pi.basisFun ℂ (Fin d)
  have hconv := congrArg (LinearMap.toMatrix b b)
    (TauCeti.fourierTransform_groupConv u v (toLinRep ρ))
  rwa [toMatrix_fourierTransform_toLinRep, LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
    toMatrix_fourierTransform_toLinRep, toMatrix_fourierTransform_toLinRep] at hconv

/-- Matrix-valued generalized Fourier transform `Â(ρ) ∈ ℂ^{(S × D_ρ) × (S × D_ρ)}` of a
convolution kernel `A : G → Matrix S S ℂ` (`\eqref{eq:convolution-theorem}`). -/
def gftKernel {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A : G → Matrix S S ℂ) :
    Matrix (S × Fin d) (S × Fin d) ℂ :=
  Matrix.of fun p q ↦ gftScalar ρ (fun g ↦ A g p.1 q.1) p.2 q.2

theorem gftKernel_def {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A : G → Matrix S S ℂ) :
    gftKernel ρ A = Matrix.of fun p q ↦ gftScalar ρ (fun g ↦ A g p.1 q.1) p.2 q.2 := rfl

@[simp, grind =] theorem gftKernel_apply {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A : G → Matrix S S ℂ) (p q : S × Fin d) :
    gftKernel ρ A p q = gftScalar ρ (fun g ↦ A g p.1 q.1) p.2 q.2 := rfl

@[simp] theorem gftKernel_zero {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : gftKernel ρ (0 : G → Matrix S S ℂ) = 0 := by
  ext p q; simp

@[simp] theorem gftKernel_add {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A B : G → Matrix S S ℂ) :
    gftKernel ρ (A + B) = gftKernel ρ A + gftKernel ρ B := by
  ext p q
  simp only [gftKernel_apply, gftScalar_apply, Pi.add_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

@[simp] theorem gftKernel_sub {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A B : G → Matrix S S ℂ) :
    gftKernel ρ (A - B) = gftKernel ρ A - gftKernel ρ B := by
  ext p q
  simp only [gftKernel_apply, gftScalar_apply, Pi.sub_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

@[simp] theorem gftKernel_smul {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (A : G → Matrix S S ℂ) :
    gftKernel ρ (c • A) = c • gftKernel ρ A := by
  ext p q
  simp only [gftKernel_apply, gftScalar_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- Vector-valued generalized Fourier transform `û(ρ) ∈ ℂ^{(S × D_ρ) × D_ρ}` of an orbit-indexed
signal `u : G → S → ℂ` (`\eqref{eq:convolution-theorem}`). -/
def gftVec {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → S → ℂ) :
    Matrix (S × Fin d) (Fin d) ℂ :=
  Matrix.of fun p k ↦ gftScalar ρ (fun g ↦ u g p.1) p.2 k

theorem gftVec_def {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → S → ℂ) :
    gftVec ρ u = Matrix.of fun p k ↦ gftScalar ρ (fun g ↦ u g p.1) p.2 k := rfl

@[simp, grind =] theorem gftVec_apply {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u : G → S → ℂ) (p : S × Fin d) (k : Fin d) :
    gftVec ρ u p k = gftScalar ρ (fun g ↦ u g p.1) p.2 k := rfl

@[simp] theorem gftVec_zero {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : gftVec ρ (0 : G → S → ℂ) = 0 := by
  ext p k; simp

@[simp] theorem gftVec_add {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : G → S → ℂ) :
    gftVec ρ (u + v) = gftVec ρ u + gftVec ρ v := by
  ext p k
  simp only [gftVec_apply, gftScalar_apply, Pi.add_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

@[simp] theorem gftVec_sub {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u v : G → S → ℂ) :
    gftVec ρ (u - v) = gftVec ρ u - gftVec ρ v := by
  ext p k
  simp only [gftVec_apply, gftScalar_apply, Pi.sub_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

@[simp] theorem gftVec_smul {G S : Type*} [Monoid G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (u : G → S → ℂ) :
    gftVec ρ (c • u) = c • gftVec ρ u := by
  ext p k
  simp only [gftVec_apply, gftScalar_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- **Matrix-Vector Convolution Theorem** (`\eqref{eq:convolution-theorem}`): for any kernel
`A : G → Matrix S S ℂ` and signal `u : G → S → ℂ`,
`gftVec ρ (convKernelAct A u) = gftKernel ρ A * gftVec ρ u`. -/
theorem gftVec_convKernelAct {G S : Type*} [Group G] [Fintype G] [Fintype S] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A : G → Matrix S S ℂ) (u : G → S → ℂ) :
    gftVec ρ (convKernelAct A u) = gftKernel ρ A * gftVec ρ u := by
  ext ⟨s, i⟩ k
  have hcoord : (fun g ↦ convKernelAct A u g s) =
      ∑ s' : S, TauCeti.groupConv (fun g ↦ A g s s') (fun g ↦ u g s') := by
    ext g
    simp only [convKernelAct_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      TauCeti.groupConv_apply]
    exact Finset.sum_comm
  rw [gftVec_apply, hcoord, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : gftScalar ρ (∑ s' : S, TauCeti.groupConv (fun g ↦ A g s s') (fun g ↦ u g s')) i k =
      ∑ s' : S, (gftScalar ρ (fun g ↦ A g s s') * gftScalar ρ (fun g ↦ u g s')) i k := by
    simp only [gftScalar_def, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hsc := congrFun (congrFun (gftScalar_groupConv ρ (fun g ↦ A g s s') (fun g ↦ u g s')) i) k
    simpa [gftScalar_def] using hsc
  rw [hsum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp [Matrix.mul_apply]

/-- Composition `(A * B)(g) = ∑ h, A(h) * B(h⁻¹ * g)` of two matrix-valued convolution kernels. -/
def convKernelComp {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (A B : G → Matrix S S ℂ) : G → Matrix S S ℂ :=
  fun g ↦ ∑ h : G, A h * B (h⁻¹ * g)

theorem convKernelComp_def {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (A B : G → Matrix S S ℂ) :
    convKernelComp A B = fun g ↦ ∑ h : G, A h * B (h⁻¹ * g) := rfl

@[simp, grind =] theorem convKernelComp_apply {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (A B : G → Matrix S S ℂ) (g : G) :
    convKernelComp A B g = ∑ h : G, A h * B (h⁻¹ * g) := rfl

/-- **Matrix-Matrix Convolution Theorem**:
`gftKernel ρ (convKernelComp A B) = gftKernel ρ A * gftKernel ρ B`. -/
theorem gftKernel_convKernelComp {G S : Type*} [Group G] [Fintype G] [Fintype S] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (A B : G → Matrix S S ℂ) :
    gftKernel ρ (convKernelComp A B) = gftKernel ρ A * gftKernel ρ B := by
  ext ⟨s, i⟩ ⟨s', j⟩
  have hcoord : (fun g ↦ convKernelComp A B g s s') =
      ∑ m : S, TauCeti.groupConv (fun g ↦ A g s m) (fun g ↦ B g m s') := by
    ext g
    simp only [convKernelComp_apply, Matrix.sum_apply, Matrix.mul_apply, TauCeti.groupConv_apply,
      Finset.sum_apply]
    exact Finset.sum_comm
  rw [gftKernel_apply, hcoord, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : gftScalar ρ (∑ m : S, TauCeti.groupConv (fun g ↦ A g s m) (fun g ↦ B g m s')) i j =
      ∑ m : S, (gftScalar ρ (fun g ↦ A g s m) * gftScalar ρ (fun g ↦ B g m s')) i j := by
    simp only [gftScalar_def, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsc := congrFun (congrFun (gftScalar_groupConv ρ (fun g ↦ A g s m) (fun g ↦ B g m s')) i) j
    simpa [gftScalar_def] using hsc
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Matrix.mul_apply]

end GeneralizedFourierTransform

/-! ### 4. Plancherel's identity (`\label{thr:plancherel}`) and non-unitary counterexample -/

section Plancherel

/-- Squared Frobenius norm `‖M‖_F² = ∑ a, ∑ b, ‖M a b‖²` of a complex matrix `M`. -/
noncomputable def frobeniusNormSq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) : ℝ :=
  ∑ a : α, ∑ b : β, ‖M a b‖ ^ 2

theorem frobeniusNormSq_def {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    frobeniusNormSq M = ∑ a : α, ∑ b : β, ‖M a b‖ ^ 2 := rfl

theorem frobeniusNormSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun a b ↦ h a b, fun h a b ↦ by simp [h]⟩

/-- Frobenius norm squared expressed as `(Matrix.trace (M * Mᴴ)).re`. -/
theorem frobeniusNormSq_eq_trace_mul_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) :
    frobeniusNormSq M = (Matrix.trace (M * Mᴴ)).re := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hmul : M a b * star (M a b) = ((‖M a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]

/-- **Scalar Plancherel identity**: for a unitary complete family `F : CompleteIrrepFamily G` and
`u : G → ℂ`, `∑ g, ‖u g‖² = |G|⁻¹ ∑ i, d_i ‖û(ρ_i)‖_F²`. -/
theorem plancherel_scalar {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (hunit : F.IsUnitary) (u : G → ℂ) :
    ∑ g : G, ‖u g‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ *
      ∑ i : F.ι, (F.d i : ℝ) * frobeniusNormSq (gftScalar (F.ρ i) u) := by
  classical
  have : ∀ i : F.ι, (toLinRep (F.ρ i)).IsIrreducible := F.isIrreducible
  let W : F.ι → Type := fun i ↦ EuclideanSpace ℂ (Fin (F.d i))
  let ρE : ∀ i : F.ι, Representation ℂ G (W i) := fun i ↦
    { toFun g :=
        { toFun v := WithLp.toLp 2 (F.ρ i g *ᵥ v.ofLp)
          map_add' v w := WithLp.ofLp_injective 2 (Matrix.mulVec_add (F.ρ i g) v.ofLp w.ofLp)
          map_smul' c v := WithLp.ofLp_injective 2 (Matrix.mulVec_smul (F.ρ i g) c v.ofLp) }
      map_one' := LinearMap.ext fun v ↦ WithLp.ofLp_injective 2 (by simp)
      map_mul' g h := LinearMap.ext fun v ↦
        WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec]) }
  have heqE : ∀ i : F.ι, (ρE i).Equiv (toLinRep (F.ρ i)) := fun i ↦
    Representation.Equiv.mk (WithLp.linearEquiv 2 ℂ (Fin (F.d i) → ℂ)) fun _ ↦ rfl
  have hirrE : ∀ i : F.ι, (ρE i).IsIrreducible := fun i ↦
    Representation.isIrreducible_of_linearEquiv
      (WithLp.linearEquiv 2 ℂ (Fin (F.d i) → ℂ)).symm (fun _ _ ↦ rfl) (F.isIrreducible i)
  have hindE : Pairwise fun i j ↦ IsEmpty ((ρE i).Equiv (ρE j)) := fun i j hij ↦
    ⟨fun e ↦ (F.pairwise_inequiv hij).elim ((heqE i).symm.trans (e.trans (heqE j)))⟩
  have hunitE : ∀ i g (v w : W i), ⟪ρE i g v, ρE i g w⟫_ℂ = ⟪v, w⟫_ℂ := fun i g v w ↦
    isUnitaryMatrixRep_inner (hunit i) g v w
  have hpl := TauCeti.plancherel_unitary ρE hindE F.card_eq_card_conjClasses hunitE u
  rw [hpl]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdim : Module.finrank ℂ (W i) = F.d i := finrank_euclideanSpace_fin
  rw [hdim]
  congr 1
  let b := EuclideanSpace.basisFun (Fin (F.d i)) ℂ
  have hmatF : LinearMap.toMatrix b.toBasis b.toBasis (TauCeti.fourierTransform u (ρE i)) =
      gftScalar (F.ρ i) u := by
    ext a c
    simp [TauCeti.fourierTransform_def, LinearMap.toMatrix_apply, b, ρE, gftScalar_apply]
  have hmatAdj : LinearMap.toMatrix b.toBasis b.toBasis
      ((TauCeti.fourierTransform u (ρE i)).adjoint) = (gftScalar (F.ρ i) u)ᴴ := by
    rw [LinearMap.toMatrix_adjoint b b, hmatF]
  rw [frobeniusNormSq_eq_trace_mul_conjTranspose,
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis,
    LinearMap.toMatrix_comp (v₁ := b.toBasis) (v₂ := b.toBasis) (v₃ := b.toBasis),
    hmatF, hmatAdj]

/-- **Vector-Valued Plancherel Identity** (`\label{thr:plancherel}`, Lemma 2): for a unitary
complete family `F : CompleteIrrepFamily G` and `u : G → S → ℂ`,
`∑ g, ∑ s, ‖u g s‖² = |G|⁻¹ ∑ i, d_i ‖û(ρ_i)‖_F²`. -/
theorem plancherel_vec {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (F : CompleteIrrepFamily G) (hunit : F.IsUnitary) (u : G → S → ℂ) :
    ∑ g : G, ∑ s : S, ‖u g s‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ *
      ∑ i : F.ι, (F.d i : ℝ) * frobeniusNormSq (gftVec (F.ρ i) u) := by
  calc
    ∑ g : G, ∑ s : S, ‖u g s‖ ^ 2
        = ∑ s : S, ∑ g : G, ‖u g s‖ ^ 2 := Finset.sum_comm
    _ = ∑ s : S, (Fintype.card G : ℝ)⁻¹ *
          ∑ i : F.ι, (F.d i : ℝ) * frobeniusNormSq (gftScalar (F.ρ i) (fun g ↦ u g s)) :=
        Finset.sum_congr rfl fun s _ ↦ plancherel_scalar F hunit (fun g ↦ u g s)
    _ = (Fintype.card G : ℝ)⁻¹ *
          ∑ i : F.ι, (F.d i : ℝ) *
            ∑ s : S, frobeniusNormSq (gftScalar (F.ρ i) (fun g ↦ u g s)) := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card G : ℝ)⁻¹ *
          ∑ i : F.ι, (F.d i : ℝ) * frobeniusNormSq (gftVec (F.ρ i) u) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [frobeniusNormSq_def, gftVec_apply, Fintype.sum_prod_type]

end Plancherel

/-! ### 5. Non-unitary Plancherel counterexample on `Equiv.Perm (Fin 3)` -/

section NonUnitaryCounterexample

private def s3MatInt (x00 x01 x10 x11 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => x00 | 0, 1 => x01 | 1, 0 => x10 | _, _ => x11

private def s3StdInt (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  if σ = 1 then s3MatInt 1 0 0 1
  else if σ = Equiv.swap 0 1 then s3MatInt 0 1 1 0
  else if σ = Equiv.swap 1 2 then s3MatInt (-1) (-1) 0 1
  else if σ = Equiv.swap 0 2 then s3MatInt 1 0 (-1) (-1)
  else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then s3MatInt 0 1 (-1) (-1)
  else s3MatInt (-1) (-1) 1 0

private lemma s3StdInt_one : s3StdInt 1 = 1 := by decide

private lemma s3StdInt_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3StdInt (σ * τ) = s3StdInt σ * s3StdInt τ := by
  revert σ τ; decide

private def s3StdRaw (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (s3StdInt σ).map Int.cast

private def s3DiagTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 2 | 1, 1 => 1 | _, _ => 0

private noncomputable def s3DiagHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 / 2 | 1, 1 => 1 | _, _ => 0

private lemma s3DiagTwo_mul_s3DiagHalf : s3DiagTwo * s3DiagHalf = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s3DiagTwo, s3DiagHalf, Matrix.mul_apply]

private noncomputable def s3NonUnitaryRaw (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  s3DiagHalf * s3StdRaw σ * s3DiagTwo

private lemma s3NonUnitaryRaw_one : s3NonUnitaryRaw 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s3NonUnitaryRaw, s3StdRaw, s3StdInt_one, s3DiagHalf, s3DiagTwo, Matrix.mul_apply]

private lemma s3NonUnitaryRaw_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3NonUnitaryRaw (σ * τ) = s3NonUnitaryRaw σ * s3NonUnitaryRaw τ := by
  have hcast : s3StdRaw (σ * τ) = s3StdRaw σ * s3StdRaw τ := by
    ext i j
    have h := congrFun (congrFun (s3StdInt_mul σ τ) i) j
    simp only [s3StdRaw, Matrix.map_apply, h, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  calc
    s3NonUnitaryRaw (σ * τ) = s3DiagHalf * (s3StdRaw σ * s3StdRaw τ) * s3DiagTwo := by
      simp [s3NonUnitaryRaw, hcast]
    _ = (s3DiagHalf * s3StdRaw σ * 1) * (s3StdRaw τ * s3DiagTwo) := by
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (s3DiagHalf * s3StdRaw σ * (s3DiagTwo * s3DiagHalf)) * (s3StdRaw τ * s3DiagTwo) := by
      rw [s3DiagTwo_mul_s3DiagHalf]
    _ = s3NonUnitaryRaw σ * s3NonUnitaryRaw τ := by
      simp only [s3NonUnitaryRaw, Matrix.mul_assoc]

private noncomputable def s3NonUnitaryRep : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := s3NonUnitaryRaw
  map_one' := s3NonUnitaryRaw_one
  map_mul' := s3NonUnitaryRaw_mul

private def s3TrivRep : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (Matrix.one_mul 1).symm

private def s3SignRep : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun σ := Matrix.of fun _ _ ↦ (Equiv.Perm.sign σ : ℂ)
  map_one' := by ext i j; fin_cases i; fin_cases j; simp
  map_mul' σ τ := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, map_mul]

private lemma s3StdInt_swap01 : s3StdInt (Equiv.swap 0 1) = s3MatInt 0 1 1 0 := by decide

private lemma s3StdInt_swap12 : s3StdInt (Equiv.swap 1 2) = s3MatInt (-1) (-1) 0 1 := by decide

private lemma s3NonUnitaryRep_swap01 :
    s3NonUnitaryRep (Equiv.swap 0 1) =
      Matrix.of fun i j ↦ match i.val, j.val with | 0, 1 => 1 / 2 | 1, 0 => 2 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s3NonUnitaryRep, s3NonUnitaryRaw, s3StdRaw, s3StdInt_swap01, s3MatInt,
      s3DiagHalf, s3DiagTwo, Matrix.mul_apply]

private lemma s3NonUnitaryRep_swap12 :
    s3NonUnitaryRep (Equiv.swap 1 2) =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => -1 | 0, 1 => -(1 / 2) | 1, 1 => 1 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s3NonUnitaryRep, s3NonUnitaryRaw, s3StdRaw, s3StdInt_swap12, s3MatInt,
      s3DiagHalf, s3DiagTwo, Matrix.mul_apply]

private lemma isIrreducible_s3NonUnitaryRep :
    (toLinRep s3NonUnitaryRep).IsIrreducible := by
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  have hlin : LinearIndependent ℂ ![ (1 : Representation.IntertwiningMap
      (toLinRep s3NonUnitaryRep) (toLinRep s3NonUnitaryRep)) ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h0 := LinearMap.congr_fun
      (congrArg Representation.IntertwiningMap.toLinearMap hc) ![1, 0]
    simpa using congrFun h0 0
  have hspan : Submodule.span ℂ (Set.range
      ![ (1 : Representation.IntertwiningMap
        (toLinRep s3NonUnitaryRep) (toLinRep s3NonUnitaryRep)) ]) = ⊤ := by
    rw [eq_top_iff]; intro f _
    let b2 := Pi.basisFun ℂ (Fin 2)
    let M : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix b2 b2 f.toLinearMap
    have hcomm : ∀ σ : Equiv.Perm (Fin 3), M * s3NonUnitaryRep σ = s3NonUnitaryRep σ * M := by
      intro σ
      have hinter : f.toLinearMap.comp (toLinRep s3NonUnitaryRep σ) =
          (toLinRep s3NonUnitaryRep σ).comp f.toLinearMap :=
        LinearMap.ext fun v ↦
          Representation.IntertwiningMap.isIntertwining _ _ f σ v
      have hmat := congrArg (LinearMap.toMatrix b2 b2) hinter
      rwa [LinearMap.toMatrix_comp (v₁ := b2) (v₂ := b2) (v₃ := b2),
        LinearMap.toMatrix_comp (v₁ := b2) (v₂ := b2) (v₃ := b2),
        toMatrix_toLinRep] at hmat
    have hc1 := congrFun (congrFun (hcomm (Equiv.swap 0 1)) 0) 0
    have hc2 := congrFun (congrFun (hcomm (Equiv.swap 0 1)) 0) 1
    have hc3 := congrFun (congrFun (hcomm (Equiv.swap 1 2)) 0) 1
    rw [s3NonUnitaryRep_swap01] at hc1 hc2
    rw [s3NonUnitaryRep_swap12] at hc3
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one] at hc1 hc2 hc3
    have h00_11 : M 0 0 = M 1 1 := by linear_combination 2 * hc2
    have h01 : M 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * hc3 + (1 / 2 : ℂ) * hc2
    have h10 : M 1 0 = 0 := by linear_combination -2 * hc1 + 4 * h01
    have hfeq : f = M 0 0 • (1 : Representation.IntertwiningMap
        (toLinRep s3NonUnitaryRep) (toLinRep s3NonUnitaryRep)) := by
      apply Representation.IntertwiningMap.ext
      refine LinearMap.ext fun v ↦ ?_
      have hv : f.toLinearMap v = M *ᵥ v := by
        have h1 := LinearMap.toMatrix_mulVec_repr b2 b2 f.toLinearMap v
        change M *ᵥ v = f.toLinearMap v at h1
        exact h1.symm
      rw [hv]; ext idx; fin_cases idx
      · dsimp [Matrix.mulVec, dotProduct]
        simp only [Fin.sum_univ_two]
        linear_combination v 1 * h01
      · dsimp [Matrix.mulVec, dotProduct]
        simp only [Fin.sum_univ_two]
        linear_combination v 0 * h10 - v 1 * h00_11
    rw [hfeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let b := Module.Basis.mk hlin (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private def s3Deg : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2

private noncomputable def s3RepFam :
    ∀ i : Fin 3, Equiv.Perm (Fin 3) →* Matrix (Fin (s3Deg i)) (Fin (s3Deg i)) ℂ
  | 0 => s3TrivRep
  | 1 => s3SignRep
  | 2 => s3NonUnitaryRep

/-- Counterexample showing that Plancherel's identity (`\label{thr:plancherel}`) fails if `Ĝ` is
only assumed to be a complete family of invertible irreducible matrix representations without
unitarity: on `Equiv.Perm (Fin 3)`, conjugating the 2D irreducible representation by `diag(2, 1)`
preserves irreducibility, pairwise inequivalence, and `∑ d_ρ² = 6 = |S₃|`, yet Plancherel's
identity fails for `u = Pi.single (Equiv.swap 0 1) 1`. -/
theorem plancherel_not_hold_nonunitary_perm_fin3 :
    ∃ (F : CompleteIrrepFamily (Equiv.Perm (Fin 3))) (u : Equiv.Perm (Fin 3) → ℂ),
      ∑ g : Equiv.Perm (Fin 3), ‖u g‖ ^ 2 ≠
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)⁻¹ *
          ∑ i : F.ι, (F.d i : ℝ) * frobeniusNormSq (gftScalar (F.ρ i) u) := by
  have hirr : ∀ i : Fin 3, (toLinRep (s3RepFam i)).IsIrreducible := fun i ↦ by
    fin_cases i
    · exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℂ)
    · exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℂ)
    · exact isIrreducible_s3NonUnitaryRep
  have h01 : IsEmpty ((toLinRep (s3RepFam 0)).Equiv (toLinRep (s3RepFam 1))) := ⟨fun e ↦ by
    have hc := congrFun (Representation.char_iso e) (Equiv.swap 0 1)
    change (toLinRep s3TrivRep).character (Equiv.swap 0 1) =
      (toLinRep s3SignRep).character (Equiv.swap 0 1) at hc
    let b1 := Pi.basisFun ℂ (Fin 1)
    unfold Representation.character at hc
    rw [LinearMap.trace_eq_matrix_trace ℂ b1, LinearMap.trace_eq_matrix_trace ℂ b1,
      toMatrix_toLinRep, toMatrix_toLinRep] at hc
    simp [s3TrivRep, s3SignRep, Matrix.trace] at hc
    norm_num at hc⟩
  have h02 : IsEmpty ((toLinRep (s3RepFam 0)).Equiv (toLinRep (s3RepFam 2))) := ⟨fun e ↦ by
    have hf := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hf
    simp [s3Deg] at hf⟩
  have h12 : IsEmpty ((toLinRep (s3RepFam 1)).Equiv (toLinRep (s3RepFam 2))) := ⟨fun e ↦ by
    have hf := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hf
    simp [s3Deg] at hf⟩
  have hind : Pairwise fun i j : Fin 3 ↦
      IsEmpty ((toLinRep (s3RepFam i)).Equiv (toLinRep (s3RepFam j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact ⟨fun e ↦ h01.elim e.symm⟩
    · exact (hij rfl).elim
    · exact h12
    · exact ⟨fun e ↦ h02.elim e.symm⟩
    · exact ⟨fun e ↦ h12.elim e.symm⟩
    · exact (hij rfl).elim
  have hsum : ∑ i : Fin 3, s3Deg i ^ 2 = Fintype.card (Equiv.Perm (Fin 3)) := by decide
  let F : CompleteIrrepFamily (Equiv.Perm (Fin 3)) :=
    ⟨Fin 3, s3Deg, s3RepFam, hirr, hind, hsum⟩
  let u : Equiv.Perm (Fin 3) → ℂ := Pi.single (Equiv.swap 0 1) 1
  refine ⟨F, u, fun hEq ↦ ?_⟩
  have hlhs : ∑ g : Equiv.Perm (Fin 3), ‖u g‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Equiv.swap 0 1)]
    · simp [u]
    · intro g _ hg; simp [u, Pi.single_eq_of_ne hg]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hgft : ∀ i : Fin 3, gftScalar (F.ρ i) u = F.ρ i (Equiv.swap 0 1) := fun i ↦ by
    rw [gftScalar_def, Finset.sum_eq_single (Equiv.swap 0 1)]
    · simp [u]
    · intro g _ hg; simp [u, Pi.single_eq_of_ne hg]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
    norm_num [Fintype.card_perm]
  rw [hlhs, hcard, Fin.sum_univ_three] at hEq
  rw [hgft 0, hgft 1, hgft 2] at hEq
  have h0 : frobeniusNormSq (F.ρ 0 (Equiv.swap 0 1)) = 1 := by
    change frobeniusNormSq (s3TrivRep (Equiv.swap 0 1)) = 1; simp [s3TrivRep, frobeniusNormSq_def]
  have h1 : frobeniusNormSq (F.ρ 1 (Equiv.swap 0 1)) = 1 := by
    change frobeniusNormSq (s3SignRep (Equiv.swap 0 1)) = 1; simp [s3SignRep, frobeniusNormSq_def]
  have h2 : frobeniusNormSq (F.ρ 2 (Equiv.swap 0 1)) = 17 / 4 := by
    change frobeniusNormSq (s3NonUnitaryRep (Equiv.swap 0 1)) = 17 / 4
    rw [s3NonUnitaryRep_swap01]
    simp only [frobeniusNormSq_def, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  have hd0 : (F.d 0 : ℝ) = 1 := by norm_num [F, s3Deg]
  have hd1 : (F.d 1 : ℝ) = 1 := by norm_num [F, s3Deg]
  have hd2 : (F.d 2 : ℝ) = 2 := by norm_num [F, s3Deg]
  rw [hd0, hd1, hd2, h0, h1, h2] at hEq
  norm_num at hEq

end NonUnitaryCounterexample

/-! ### 6. Abelian groups and multi-dimensional discrete Fourier transform -/

section AbelianGroups

/-- One-dimensional irreducible character `ρ_g(h) = exp(-2π i ∑_n g_n h_n / p_n)` on the finite
abelian grid group `Multiplicative (∀ n : Fin m, ZMod (p n))` (`[∀ n, NeZero (p n)]`). -/
noncomputable def abelianGridChar {m : ℕ} {p : Fin m → ℕ} [∀ n : Fin m, NeZero (p n)]
    (g : ∀ n : Fin m, ZMod (p n)) :
    Multiplicative (∀ n : Fin m, ZMod (p n)) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun h := Matrix.of fun _ _ ↦
    Complex.exp (-2 * Real.pi * Complex.I *
      ∑ n : Fin m, ((g n).val : ℂ) * ((h.toAdd n).val : ℂ) / (p n : ℂ))
  map_one' := by
    ext i j; fin_cases i; fin_cases j; simp
  map_mul' h₁ h₂ := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, toAdd_mul, Pi.add_apply, ← Complex.exp_add]
    have hsplit : (∑ n : Fin m, ((g n).val : ℂ) * (((h₁.toAdd n + h₂.toAdd n).val : ℕ) : ℂ) /
        (p n : ℂ)) =
        (∑ n : Fin m, ((g n).val : ℂ) * ((h₁.toAdd n).val : ℂ) / (p n : ℂ)) +
          (∑ n : Fin m, ((g n).val : ℂ) * ((h₂.toAdd n).val : ℂ) / (p n : ℂ)) -
          (((∑ n : Fin m, (g n).val * (((h₁.toAdd n).val + (h₂.toAdd n).val) / p n) : ℕ)) : ℂ) := by
      rw [Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hp : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p n))
      have hnat := Nat.mod_add_div ((h₁.toAdd n).val + (h₂.toAdd n).val) (p n)
      have hcast : (((h₁.toAdd n + h₂.toAdd n).val : ℕ) : ℂ) +
          (p n : ℂ) * ((((h₁.toAdd n).val + (h₂.toAdd n).val) / p n : ℕ) : ℂ) =
          ((h₁.toAdd n).val : ℂ) + ((h₂.toAdd n).val : ℂ) := by
        exact_mod_cast (by simpa [ZMod.val_add] using hnat)
      rw [Nat.cast_mul]
      field_simp [hp]
      linear_combination ((g n).val : ℂ) * hcast
    rw [hsplit]
    have hexp_eq :
        -2 * (Real.pi : ℂ) * Complex.I *
            ((∑ n : Fin m, ((g n).val : ℂ) * ((h₁.toAdd n).val : ℂ) / (p n : ℂ)) +
              (∑ n : Fin m, ((g n).val : ℂ) * ((h₂.toAdd n).val : ℂ) / (p n : ℂ)) -
              (((∑ n : Fin m, (g n).val * (((h₁.toAdd n).val + (h₂.toAdd n).val) / p n) : ℕ)) :
                ℂ)) =
          (-2 * (Real.pi : ℂ) * Complex.I *
              ∑ n : Fin m, ((g n).val : ℂ) * ((h₁.toAdd n).val : ℂ) / (p n : ℂ)) +
            (-2 * (Real.pi : ℂ) * Complex.I *
              ∑ n : Fin m, ((g n).val : ℂ) * ((h₂.toAdd n).val : ℂ) / (p n : ℂ)) +
            ((∑ n : Fin m, (g n).val * (((h₁.toAdd n).val + (h₂.toAdd n).val) / p n) : ℕ) : ℂ) *
              (2 * Real.pi * Complex.I) := by
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- On `Multiplicative (∀ n : Fin m, ZMod (p n))`, `gftScalar (abelianGridChar g) u` evaluates to
the multi-dimensional discrete Fourier transform `∑ h, u(h) exp(-2π i ∑_n g_n h_n / p_n)`. -/
theorem gftScalar_abelianGridChar_eq_dft {m : ℕ} {p : Fin m → ℕ} [∀ n : Fin m, NeZero (p n)]
    (g : ∀ n : Fin m, ZMod (p n)) (u : Multiplicative (∀ n : Fin m, ZMod (p n)) → ℂ) :
    gftScalar (abelianGridChar g) u (0 : Fin 1) (0 : Fin 1) =
      ∑ h : Multiplicative (∀ n : Fin m, ZMod (p n)),
        u h * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ n : Fin m, ((g n).val : ℂ) * ((h.toAdd n).val : ℂ) / (p n : ℂ)) := by
  simp [gftScalar_apply, abelianGridChar]

/-- Matrix-valued GFT at `abelianGridChar g` reduces to a `|S| × |S|` DFT matrix. -/
theorem gftKernel_abelianGridChar_apply {m : ℕ} {p : Fin m → ℕ} [∀ n : Fin m, NeZero (p n)]
    {S : Type*} (g : ∀ n : Fin m, ZMod (p n))
    (A : Multiplicative (∀ n : Fin m, ZMod (p n)) → Matrix S S ℂ) (s s' : S) :
    gftKernel (abelianGridChar g) A (s, (0 : Fin 1)) (s', (0 : Fin 1)) =
      ∑ h : Multiplicative (∀ n : Fin m, ZMod (p n)),
        A h s s' * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ n : Fin m, ((g n).val : ℂ) * ((h.toAdd n).val : ℂ) / (p n : ℂ)) :=
  gftScalar_abelianGridChar_eq_dft g fun h ↦ A h s s'

/-- Vector-valued GFT at `abelianGridChar g` reduces to a `|S|`-dimensional DFT vector. -/
theorem gftVec_abelianGridChar_apply {m : ℕ} {p : Fin m → ℕ} [∀ n : Fin m, NeZero (p n)]
    {S : Type*} (g : ∀ n : Fin m, ZMod (p n))
    (u : Multiplicative (∀ n : Fin m, ZMod (p n)) → S → ℂ) (s : S) :
    gftVec (abelianGridChar g) u (s, (0 : Fin 1)) (0 : Fin 1) =
      ∑ h : Multiplicative (∀ n : Fin m, ZMod (p n)),
        u h s * Complex.exp (-2 * Real.pi * Complex.I *
          ∑ n : Fin m, ((g n).val : ℂ) * ((h.toAdd n).val : ℂ) / (p n : ℂ)) :=
  gftScalar_abelianGridChar_eq_dft g fun h ↦ u h s

end AbelianGroups

end Papers.arxiv_2411_00905

end
