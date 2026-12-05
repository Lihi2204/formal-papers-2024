module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2410_11678.PolyharmonicCriterion
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Identities

/-!
# $\mathrm{SO}(d)$ Subrepresentations, Harmonic Equivariance, and Intrinsic Kernels

This module bridges the $\mathrm{SO}(d)$ representation theory of Section 1.1 and the general
Gauss-law framework of Section 2 of Erica Bertolini and Hyungrok Kim, *"Strings as
Hyper-Fractons"* (`arXiv:2410.11678v1`), proved under standard Lean axioms:

* `Papers.arxiv_2410_11678.tensorRep`, `tracelessSymRep`, `harmonicRep`, and
  `tracelessSymHarmonicRepEquiv`: $\mathrm{SO}(d)$ representations on rank-$k$ tensors, totally
  traceless symmetric tensors $\square^{\vee k}$, and homogeneous harmonic polynomials
  $\mathcal{H}_k(\mathbb{R}^d)$, together with the $\mathrm{SO}(d)$-equivariant isomorphism
  `tracelessSymHarmonicRepEquiv`.
* `Papers.arxiv_2410_11678.subrepCoordEquiv`, `dualCoordVec`,
  `sum_dualCoordVec_mul_subrepCoordEquiv`, and `exists_dualCoordVec_ne_zero`: intrinsic basis
  coordinates on finite-dimensional tensor subrepresentations $R$ and $S$ ($\dim R$, $\dim S$),
  ensuring Gauss-law kernels carry zero ambient orthogonal-complement slack.
* `Papers.arxiv_2410_11678.polyToField_eq_zero_iff`,
  `chargeMoment_eq_univ_of_tsupport_subset`, and `isConservedMomentProjector_of_lt`: injectivity of
  polynomial-to-field evaluation on $\mathbb{R}^d$, bounded-domain multipole conservation for fields
  supported inside $U \subseteq \mathbb{R}^d$, and low-degree projector conservation ($l < k$).

## Source correspondence

* Section 1.1 (`forme-frattoniche2.tex`, lines 84–99): $\mathrm{SO}(d)$ subrepresentations
  $\square^{\odot k}$, $\square^{\wedge k}$, and $\square^{\vee k}$.
* Section 2 (`forme-frattoniche2.tex`, lines 103–155): intrinsic component indices
  $A \in \{1,\dots,\dim R\}$, $a \in \{1,\dots,\dim S\}$, and regional multipole integrals on
  $U \subseteq \mathbb{R}^d$.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. $\mathrm{SO}(d)$ action on tensors and equivariance of `tracelessSymHarmonicEquiv` -/

/-- Orthogonal matrix entry $g_{ij} = \langle e_i, g e_j \rangle$ of $g \in \mathrm{SO}(d)$ in the
standard Euclidean basis of $\mathbb{R}^d$. -/
noncomputable def soMatrixEntry {d : ℕ} (g : SO d) (i j : Fin d) : ℝ :=
  @inner ℝ (Space d) _ (EuclideanSpace.single i 1)
    ((g.1 : Space d →L[ℝ] Space d) (EuclideanSpace.single j 1))

theorem soMatrixEntry_apply {d : ℕ} (g : SO d) (i j : Fin d) :
    soMatrixEntry g i j =
      @inner ℝ (Space d) _ (EuclideanSpace.single i 1)
        ((g.1 : Space d →L[ℝ] Space d) (EuclideanSpace.single j 1)) := by
  unfold soMatrixEntry; rfl

private lemma ofLp_eq_inner_single {d : ℕ} (w : Space d) (i : Fin d) :
    w.ofLp i = @inner ℝ (Space d) _ (EuclideanSpace.single i 1) w := by
  simp [EuclideanSpace.inner_single_left]

private lemma sum_ofLp_smul_single {d : ℕ} (w : Space d) :
    (∑ m : Fin d, (w.ofLp m) • EuclideanSpace.single m (1 : ℝ)) = w := by
  ext k
  suffices ∑ m : Fin d, w.ofLp m * (Pi.single m (1 : ℝ) : Fin d → ℝ) k = w.ofLp k by
    simpa [EuclideanSpace.single]
  rw [Fintype.sum_eq_single k (fun m hm ↦ by rw [Pi.single_eq_of_ne hm.symm, mul_zero])]
  simp

@[simp]
theorem soMatrixEntry_one {d : ℕ} (i j : Fin d) :
    soMatrixEntry (1 : SO d) i j = if i = j then 1 else 0 := by
  simp [soMatrixEntry_apply, EuclideanSpace.inner_single_left, EuclideanSpace.single,
    PiLp.single_apply]

theorem soMatrixEntry_mul {d : ℕ} (g₁ g₂ : SO d) (i j : Fin d) :
    soMatrixEntry (g₁ * g₂) i j =
      ∑ m : Fin d, soMatrixEntry g₁ i m * soMatrixEntry g₂ m j := by
  let U₁ : Space d →L[ℝ] Space d := (g₁.1 : Space d →L[ℝ] Space d)
  let U₂ : Space d →L[ℝ] Space d := (g₂.1 : Space d →L[ℝ] Space d)
  have hexp : U₂ (EuclideanSpace.single j 1) =
      ∑ m : Fin d, soMatrixEntry g₂ m j • EuclideanSpace.single m (1 : ℝ) := by
    conv_lhs => rw [← sum_ofLp_smul_single (U₂ (EuclideanSpace.single j 1))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ofLp_eq_inner_single]
    rfl
  change @inner ℝ (Space d) _ (EuclideanSpace.single i 1) (U₁ (U₂ (EuclideanSpace.single j 1))) = _
  rw [hexp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, inner_smul_right, mul_comm]
  rfl

theorem sum_soMatrixEntry_mul_self {d : ℕ} (g : SO d) (j₁ j₂ : Fin d) :
    (∑ a : Fin d, soMatrixEntry g a j₁ * soMatrixEntry g a j₂) =
      if j₁ = j₂ then 1 else 0 := by
  let U : Space d →L[ℝ] Space d := (g.1 : Space d →L[ℝ] Space d)
  have h1 : ∀ a : Fin d, soMatrixEntry g a j₁ = (U (EuclideanSpace.single j₁ 1)).ofLp a :=
    fun a ↦ (ofLp_eq_inner_single _ a).symm
  have h2 : ∀ a : Fin d, soMatrixEntry g a j₂ = (U (EuclideanSpace.single j₂ 1)).ofLp a :=
    fun a ↦ (ofLp_eq_inner_single _ a).symm
  simp_rw [h1, h2]
  have hinner_eq :
      (∑ a : Fin d,
          (U (EuclideanSpace.single j₁ 1)).ofLp a * (U (EuclideanSpace.single j₂ 1)).ofLp a) =
        @inner ℝ (Space d) _ (U (EuclideanSpace.single j₁ 1)) (U (EuclideanSpace.single j₂ 1)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_comm]
  rw [hinner_eq, ← ContinuousLinearMap.adjoint_inner_right]
  have hadj : ContinuousLinearMap.adjoint U (U (EuclideanSpace.single j₂ 1)) =
      EuclideanSpace.single j₂ 1 := by
    have hstar : (star g.1 : unitary (Space d →L[ℝ] Space d)).1.comp U =
        ContinuousLinearMap.id ℝ (Space d) :=
      Subtype.ext_iff.1 (Unitary.star_mul_self g.1)
    have hpt := ContinuousLinearMap.ext_iff.1 hstar (EuclideanSpace.single j₂ 1)
    simpa [ContinuousLinearMap.star_eq_adjoint] using hpt
  rw [hadj]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]

/-- Contravariant $\mathrm{SO}(d)$-representation $\square^{\otimes k}$ on rank-$k$ coordinate
tensors `Tensor d k`. -/
noncomputable def tensorRep (d k : ℕ) : Representation ℝ (SO d) (Tensor d k) where
  toFun g :=
    { toFun := fun T idx ↦
        ∑ j : Fin k → Fin d, (∏ r : Fin k, soMatrixEntry g (idx r) (j r)) * T j
      map_add' := fun T₁ T₂ ↦ by
        ext idx
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by
        ext idx
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_one' := by
    refine LinearMap.ext fun T ↦ funext fun idx ↦ ?_
    change (∑ j : Fin k → Fin d, (∏ r : Fin k, soMatrixEntry (1 : SO d) (idx r) (j r)) * T j) =
      T idx
    simp only [soMatrixEntry_one]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro j _ hj
      have hnot : ¬ ∀ r : Fin k, idx r = j r := fun hall ↦ hj (funext hall).symm
      rcases Classical.not_forall.1 hnot with ⟨r₀, hr₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ idx) hm
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun T ↦ funext fun idx ↦ ?_
    change (∑ u : Fin k → Fin d, (∏ r : Fin k, soMatrixEntry (g₁ * g₂) (idx r) (u r)) * T u) =
      ∑ m : Fin k → Fin d,
        (∏ r : Fin k, soMatrixEntry g₁ (idx r) (m r)) *
          (∑ u : Fin k → Fin d, (∏ r : Fin k, soMatrixEntry g₂ (m r) (u r)) * T u)
    simp only [soMatrixEntry_mul]
    have hprod_expand : ∀ u : Fin k → Fin d,
        (∏ r : Fin k, ∑ m : Fin d, soMatrixEntry g₁ (idx r) m * soMatrixEntry g₂ m (u r)) * T u =
          ∑ m : Fin k → Fin d,
            (∏ r : Fin k, soMatrixEntry g₁ (idx r) (m r)) *
              ((∏ r : Fin k, soMatrixEntry g₂ (m r) (u r)) * T u) := by
      intro u
      rw [Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hprod_expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]

@[simp]
theorem tensorRep_apply (d k : ℕ) (g : SO d) (T : Tensor d k) (idx : Fin k → Fin d) :
    tensorRep d k g T idx =
      ∑ j : Fin k → Fin d, (∏ r : Fin k, soMatrixEntry g (idx r) (j r)) * T j := by
  unfold tensorRep; rfl

/-- `symTensor d k` is invariant under `tensorRep d k`. -/
theorem tensorRep_mem_symTensor {d k : ℕ} (g : SO d) {T : Tensor d k} (hT : T ∈ symTensor d k) :
    tensorRep d k g T ∈ symTensor d k := by
  intro σ idx
  simp only [tensorRep_apply, Function.comp_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin d))) _ _ fun j ↦ ?_
  have harg : (Equiv.arrowCongr σ (Equiv.refl (Fin d))) j = j ∘ σ.symm := by ext r; rfl
  have hprod :
      (∏ r : Fin k, soMatrixEntry g (idx (σ r)) (j r)) =
        ∏ r : Fin k, soMatrixEntry g (idx r) (j (σ.symm r)) :=
    Fintype.prod_equiv σ _ _ fun r ↦ by simp
  rw [harg, hprod, hT σ.symm j]
  rfl

/-- `altTensor d k` is invariant under `tensorRep d k`. -/
theorem tensorRep_mem_altTensor {d k : ℕ} (g : SO d) {T : Tensor d k} (hT : T ∈ altTensor d k) :
    tensorRep d k g T ∈ altTensor d k := by
  intro σ idx
  simp only [tensorRep_apply, Function.comp_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin d))) _ _ fun j ↦ ?_
  have harg : (Equiv.arrowCongr σ (Equiv.refl (Fin d))) j = j ∘ σ.symm := by ext r; rfl
  have hprod :
      (∏ r : Fin k, soMatrixEntry g (idx (σ r)) (j r)) =
        ∏ r : Fin k, soMatrixEntry g (idx r) (j (σ.symm r)) :=
    Fintype.prod_equiv σ _ _ fun r ↦ by simp
  have hsgn : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    have h1 : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rw [← sq]
      exact congrArg Units.val (Int.units_sq (Equiv.Perm.sign σ))
    exact_mod_cast h1
  rw [harg, hprod, hT σ.symm j, hsgn]
  dsimp only [Function.comp_apply]
  calc
    (∏ r : Fin k, soMatrixEntry g (idx r) (j (σ.symm r))) * T j
      = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
          ((∏ r : Fin k, soMatrixEntry g (idx r) (j (σ.symm r))) * T j) := by
          rw [hsq, one_mul]
    _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ r : Fin k, soMatrixEntry g (idx r) (j (σ.symm r))) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * T j)) := by ring

/-- Metric trace contraction `traceContract` is $\mathrm{SO}(d)$-equivariant. -/
theorem traceContract_tensorRep {d m : ℕ} (g : SO d) (T : Tensor d (m + 2)) :
    traceContract (tensorRep d (m + 2) g T) = tensorRep d m g (traceContract T) := by
  ext idx'
  simp only [traceContract_apply, tensorRep_apply]
  let split2 : (Fin (m + 2) → Fin d) ≃ Fin d × Fin d × (Fin m → Fin d) :=
    { toFun := fun j ↦ (j 0, j 1, fun s : Fin m ↦ j s.succ.succ)
      invFun := fun ⟨u, v, tail⟩ ↦ Fin.cons u (Fin.cons v tail)
      left_inv := fun j ↦ by ext x; refine Fin.cases rfl (fun y ↦ Fin.cases rfl (fun _ ↦ rfl) y) x
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hinner : ∀ a : Fin d,
      (∑ j : Fin (m + 2) → Fin d,
          (∏ r : Fin (m + 2),
              soMatrixEntry g
                ((Fin.cons a (Fin.cons a idx') : Fin (m + 2) → Fin d) r) (j r)) * T j) =
        ∑ u : Fin d, ∑ v : Fin d, ∑ tail : Fin m → Fin d,
          (soMatrixEntry g a u * soMatrixEntry g a v) *
            ((∏ s : Fin m, soMatrixEntry g (idx' s) (tail s)) *
              T (Fin.cons u (Fin.cons v tail))) := by
    intro a
    rw [← split2.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun tail _ ↦ ?_
    simp only [split2, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap1 :
      (∑ u : Fin d, ∑ a : Fin d, ∑ v : Fin d, ∑ tail : Fin m → Fin d,
          (soMatrixEntry g a u * soMatrixEntry g a v) *
            ((∏ s : Fin m, soMatrixEntry g (idx' s) (tail s)) *
              T (Fin.cons u (Fin.cons v tail)))) =
        ∑ u : Fin d, ∑ v : Fin d, ∑ tail : Fin m → Fin d,
          (∑ a : Fin d, soMatrixEntry g a u * soMatrixEntry g a v) *
            ((∏ s : Fin m, soMatrixEntry g (idx' s) (tail s)) *
              T (Fin.cons u (Fin.cons v tail))) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [hswap1]
  simp_rw [sum_soMatrixEntry_mul_self]
  have hcollapse : ∀ u : Fin d,
      (∑ v : Fin d, ∑ tail : Fin m → Fin d,
          (if u = v then (1 : ℝ) else 0) *
            ((∏ s : Fin m, soMatrixEntry g (idx' s) (tail s)) *
              T (Fin.cons u (Fin.cons v tail)))) =
        ∑ tail : Fin m → Fin d,
          (∏ s : Fin m, soMatrixEntry g (idx' s) (tail s)) *
            T (Fin.cons u (Fin.cons u tail)) := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [hvu.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tail _ ↦ ?_
  rw [← Finset.mul_sum]

/-- `tracelessSymTensor d k` ($\square^{\vee k}$) is invariant under `tensorRep d k`. -/
theorem tensorRep_mem_tracelessSymTensor {d : ℕ} (g : SO d) :
    ∀ {k : ℕ} {T : Tensor d k}, T ∈ tracelessSymTensor d k →
      tensorRep d k g T ∈ tracelessSymTensor d k
  | 0, _, hT => tensorRep_mem_symTensor g hT
  | 1, _, hT => tensorRep_mem_symTensor g hT
  | _ + 2, _, hT => by
    rw [mem_tracelessSymTensor_add_two_iff] at hT ⊢
    refine ⟨tensorRep_mem_symTensor g hT.1, ?_⟩
    rw [traceContract_tensorRep, hT.2, map_zero]

/-- The irreducible $\mathrm{SO}(d)$-representation $\square^{\vee k}$ on totally traceless totally
symmetric rank-$k$ tensors (`tracelessSymTensor d k`). -/
noncomputable def tracelessSymRep (d k : ℕ) :
    Representation ℝ (SO d) (tracelessSymTensor d k) where
  toFun g :=
    { toFun := fun T ↦ ⟨tensorRep d k g T.1, tensorRep_mem_tracelessSymTensor g T.2⟩
      map_add' := fun T₁ T₂ ↦ Subtype.ext (map_add (tensorRep d k g) T₁.1 T₂.1)
      map_smul' := fun c T ↦ Subtype.ext (map_smul (tensorRep d k g) c T.1) }
  map_one' := LinearMap.ext fun T ↦ Subtype.ext (by simp)
  map_mul' g₁ g₂ := LinearMap.ext fun T ↦ Subtype.ext (by
    change tensorRep d k (g₁ * g₂) T.1 = tensorRep d k g₁ (tensorRep d k g₂ T.1)
    rw [map_mul]; rfl)

@[simp]
theorem tracelessSymRep_coe_apply (d k : ℕ) (g : SO d) (T : tracelessSymTensor d k) :
    (tracelessSymRep d k g T).1 = tensorRep d k g T.1 := by
  unfold tracelessSymRep; rfl

/-- Covariant $\mathrm{SO}(d)$ algebra action on multivariate polynomials induced by standard-basis
rotation $X_j \mapsto \sum_a g_{aj} X_a$. -/
noncomputable def polyActionAlgHom (d : ℕ) (g : SO d) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (fun j : Fin d ↦ ∑ a : Fin d, soMatrixEntry g a j • MvPolynomial.X (R := ℝ) a)

@[simp]
theorem polyActionAlgHom_X (d : ℕ) (g : SO d) (j : Fin d) :
    polyActionAlgHom d g (MvPolynomial.X j) =
      ∑ a : Fin d, soMatrixEntry g a j • MvPolynomial.X (R := ℝ) a := by
  unfold polyActionAlgHom; simp

theorem polyActionAlgHom_one (d : ℕ) :
    polyActionAlgHom d (1 : SO d) = AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [polyActionAlgHom_X, AlgHom.id_apply]
  simp only [soMatrixEntry_one]
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ haj; simp [haj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem polyActionAlgHom_mul (d : ℕ) (g₁ g₂ : SO d) :
    polyActionAlgHom d (g₁ * g₂) = (polyActionAlgHom d g₁).comp (polyActionAlgHom d g₂) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, polyActionAlgHom_X, polyActionAlgHom_X, map_sum]
  simp_rw [map_smul, polyActionAlgHom_X, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [soMatrixEntry_mul, ← Finset.sum_smul]
  exact congrArg (· • MvPolynomial.X (R := ℝ) a)
    (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)

/-- `tensorToPoly` intertwines `tensorRep` and `polyActionAlgHom`. -/
theorem tensorToPoly_tensorRep {d k : ℕ} (g : SO d) (T : Tensor d k) :
    tensorToPoly (tensorRep d k g T) = polyActionAlgHom d g (tensorToPoly T) := by
  rw [tensorToPoly_apply, tensorToPoly_apply, map_sum]
  have hterm : ∀ j : Fin k → Fin d,
      polyActionAlgHom d g (T j • ∏ r : Fin k, MvPolynomial.X (R := ℝ) (j r)) =
        ∑ idx : Fin k → Fin d,
          ((∏ r : Fin k, soMatrixEntry g (idx r) (j r)) * T j) •
            ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r) := by
    intro j
    rw [map_smul, map_prod]
    simp_rw [polyActionAlgHom_X]
    rw [Fintype.prod_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hprod_smul :
        (∏ r : Fin k, soMatrixEntry g (idx r) (j r) • MvPolynomial.X (R := ℝ) (idx r)) =
          (∏ r : Fin k, soMatrixEntry g (idx r) (j r)) •
            ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r) := by
      simp_rw [MvPolynomial.smul_eq_C_mul]
      rw [Finset.prod_mul_distrib, ← map_prod]
    rw [hprod_smul, smul_smul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [tensorRep_apply, Finset.sum_smul]

/-- `MvPolynomial.harmonicSubmodule (Fin d) ℝ k` is invariant under `polyActionAlgHom d g`. -/
theorem polyActionAlgHom_mem_harmonicSubmodule {d k : ℕ} (g : SO d)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ k) :
    polyActionAlgHom d g p ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ k := by
  let T := (tracelessSymHarmonicEquiv d k).symm ⟨p, hp⟩
  have hTp : tensorToPoly T.1 = p :=
    congrArg Subtype.val ((tracelessSymHarmonicEquiv d k).apply_symm_apply ⟨p, hp⟩)
  rw [← hTp, ← tensorToPoly_tensorRep]
  exact (tracelessSymHarmonicEquiv d k ⟨tensorRep d k g T.1,
    tensorRep_mem_tracelessSymTensor g T.2⟩).2

/-- The $\mathrm{SO}(d)$-representation on degree-$k$ homogeneous harmonic polynomials
$\mathcal{H}_k(\mathbb{R}^d)$. -/
noncomputable def harmonicRep (d k : ℕ) :
    Representation ℝ (SO d) (MvPolynomial.harmonicSubmodule (Fin d) ℝ k) where
  toFun g :=
    { toFun := fun p ↦ ⟨polyActionAlgHom d g p.1, polyActionAlgHom_mem_harmonicSubmodule g p.2⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext (map_add (polyActionAlgHom d g) p₁.1 p₂.1)
      map_smul' := fun c p ↦ Subtype.ext (AlgHom.map_smul_of_tower (polyActionAlgHom d g) c p.1) }
  map_one' := LinearMap.ext fun p ↦ Subtype.ext (by
    change polyActionAlgHom d 1 p.1 = p.1
    rw [polyActionAlgHom_one]; rfl)
  map_mul' g₁ g₂ := LinearMap.ext fun p ↦ Subtype.ext (by
    change polyActionAlgHom d (g₁ * g₂) p.1 = polyActionAlgHom d g₁ (polyActionAlgHom d g₂ p.1)
    rw [polyActionAlgHom_mul]; rfl)

@[simp]
theorem harmonicRep_coe_apply (d k : ℕ) (g : SO d)
    (p : MvPolynomial.harmonicSubmodule (Fin d) ℝ k) :
    (harmonicRep d k g p).1 = polyActionAlgHom d g p.1 := by
  unfold harmonicRep; rfl

/-- Bundled $\mathrm{SO}(d)$-equivariant isomorphism (`Representation.Equiv`) between
$\square^{\vee k}$ (`tracelessSymRep d k`) and $\mathcal{H}_k(\mathbb{R}^d)$ (`harmonicRep d k`). -/
noncomputable def tracelessSymHarmonicRepEquiv (d k : ℕ) :
    (tracelessSymRep d k).Equiv (harmonicRep d k) :=
  Representation.Equiv.mk (tracelessSymHarmonicEquiv d k) fun g ↦
    LinearMap.ext fun T ↦ Subtype.ext (tensorToPoly_tensorRep g T.1)

@[simp]
theorem tracelessSymHarmonicRepEquiv_apply (d k : ℕ) (T : tracelessSymTensor d k) :
    tracelessSymHarmonicRepEquiv d k T = tracelessSymHarmonicEquiv d k T := by
  unfold tracelessSymHarmonicRepEquiv; rfl

/-! ### 2. Intrinsic basis coordinates for finite-dimensional subrepresentations -/

/-- Canonical coordinate equivalence `W ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ)` on any
finite-dimensional submodule `W ≤ V` via `Module.finBasis ℝ W`. -/
noncomputable def subrepCoordEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) :
    W ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
  (Module.finBasis ℝ W).equivFun

theorem subrepCoordEquiv_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (w : W) (a : Fin (Module.finrank ℝ W)) :
    subrepCoordEquiv W w a = (Module.finBasis ℝ W).equivFun w a := by
  unfold subrepCoordEquiv; rfl

/-- Coordinate vector in `Fin (Module.finrank ℝ W) → ℝ` representing the restriction of an ambient
linear functional `ℓ : V →ₗ[ℝ] ℝ` to `W`. -/
noncomputable def dualCoordVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (ℓ : V →ₗ[ℝ] ℝ) :
    Fin (Module.finrank ℝ W) → ℝ :=
  fun a ↦ ℓ ((Module.finBasis ℝ W) a).1

theorem dualCoordVec_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (ℓ : V →ₗ[ℝ] ℝ)
    (a : Fin (Module.finrank ℝ W)) :
    dualCoordVec W ℓ a = ℓ ((Module.finBasis ℝ W) a).1 := by
  unfold dualCoordVec; rfl

/-- Contracting `dualCoordVec W ℓ` with `subrepCoordEquiv W u` recovers `ℓ u.1`. -/
@[simp]
theorem sum_dualCoordVec_mul_subrepCoordEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (ℓ : V →ₗ[ℝ] ℝ) (u : W) :
    (∑ a : Fin (Module.finrank ℝ W), dualCoordVec W ℓ a * subrepCoordEquiv W u a) = ℓ u.1 := by
  have hexp : u = ∑ a : Fin (Module.finrank ℝ W),
      (Module.finBasis ℝ W).equivFun u a • (Module.finBasis ℝ W) a :=
    ((Module.finBasis ℝ W).sum_equivFun u).symm
  have hval : u.1 = ∑ a : Fin (Module.finrank ℝ W),
      (Module.finBasis ℝ W).equivFun u a • ((Module.finBasis ℝ W) a).1 := by
    conv_lhs => rw [hexp]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [hval, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- If `ℓ` does not vanish identically on `W`, then `dualCoordVec W ℓ` has a nonzero entry. -/
theorem exists_dualCoordVec_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) (ℓ : V →ₗ[ℝ] ℝ)
    (hu : ∃ u ∈ W, ℓ u ≠ 0) :
    ∃ a : Fin (Module.finrank ℝ W), dualCoordVec W ℓ a ≠ 0 := by
  rcases hu with ⟨u, huW, hne⟩
  by_contra hall
  push Not at hall
  have hsum := sum_dualCoordVec_mul_subrepCoordEquiv W ℓ ⟨u, huW⟩
  simp only [hall, zero_mul, Finset.sum_const_zero] at hsum
  exact hne hsum.symm

/-! ### 3. Polynomial evaluation injectivity and bounded-region multipole corollaries -/

private lemma iteratedPartial_zero_scalar {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d), iteratedPartial d idx (0 : Space d → ℝ) = 0
  | 0, _ => by simp [iteratedPartial_zero]
  | _ + 1, idx => by
    rw [iteratedPartial_succ, iteratedPartial_zero_scalar]
    ext x; simp [partialDeriv_apply]

/-- A multivariate polynomial over $\mathbb{R}$ induces the zero field on $\mathbb{R}^d$ if and
only if it is the zero polynomial. -/
@[simp]
theorem polyToField_eq_zero_iff {d : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    polyToField p = 0 ↔ p = 0 := by
  refine ⟨fun hp0 ↦ ?_, fun h ↦ by subst h; exact polyToField_zero⟩
  have hhom_zero : ∀ {n : ℕ} {q : MvPolynomial (Fin d) ℝ},
      q.IsHomogeneous n → polyToField q = 0 → q = 0 := by
    intro n q hq hq0
    have hT0 : polyToSymTensor (k := n) q = 0 := by
      ext idx
      have h0 := congrFun (congrArg (iteratedPartial d idx) hq0) 0
      rw [iteratedPartial_polyToField, iteratedPartial_zero_scalar] at h0
      simp only [polyToField_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0
      have h0' : MvPolynomial.eval 0
          (List.foldr (fun i q ↦ (MvPolynomial.pderiv i) q) q (List.ofFn idx)) = 0 := h0
      rw [polyToSymTensor_apply, h0', mul_zero]
      rfl
    rw [← tensorToPoly_polyToSymTensor hq, hT0, map_zero]
  have hcomp_zero : ∀ n ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent n p = 0 := by
    intro n hn
    refine hhom_zero (MvPolynomial.homogeneousComponent_isHomogeneous n p) ?_
    ext x
    let P : Polynomial ℝ :=
      ∑ m ∈ Finset.range (p.totalDegree + 1),
        Polynomial.monomial m (polyToField (MvPolynomial.homogeneousComponent m p) x)
    have hP_eval : ∀ t : ℝ, Polynomial.eval t P = 0 := by
      intro t
      change Polynomial.evalRingHom t P = 0
      dsimp only [P]
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have hsmul : ∀ m : ℕ,
          Polynomial.eval t
            (Polynomial.monomial m (polyToField (MvPolynomial.homogeneousComponent m p) x)) =
          polyToField (MvPolynomial.homogeneousComponent m p) (t • x) := by
        intro m
        have hhom_m := MvPolynomial.homogeneousComponent_isHomogeneous m p
        let T := polyToSymTensor (k := m) (MvPolynomial.homogeneousComponent m p)
        have hqT : MvPolynomial.homogeneousComponent m p = tensorToPoly T :=
          (tensorToPoly_polyToSymTensor hhom_m).symm
        rw [Polynomial.eval_monomial, hqT, polyToField_apply, polyToField_apply,
          tensorToPoly_apply]
        simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_prod,
          MvPolynomial.eval_X, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
      simp_rw [hsmul]
      have hsum :
          (∑ m ∈ Finset.range (p.totalDegree + 1),
              polyToField (MvPolynomial.homogeneousComponent m p) (t • x)) =
            polyToField
              (∑ m ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent m p)
              (t • x) := by
        simp [polyToField_apply]
      rw [hsum, MvPolynomial.sum_homogeneousComponent, hp0, Pi.zero_apply]
    have hP0 : P = 0 := Polynomial.funext fun t ↦ by simp [hP_eval t]
    have hcoeff := congrArg (Polynomial.lcoeff ℝ n) hP0
    dsimp only [P] at hcoeff
    rw [map_sum, map_zero] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single n
      (fun m _ hmn ↦ by simp [hmn])
      (fun hnot ↦ absurd hn hnot)] at hcoeff
    simpa using hcoeff
  rw [← MvPolynomial.sum_homogeneousComponent p]
  exact Finset.sum_eq_zero hcomp_zero

private lemma tsupport_partialDeriv_subset {d : ℕ} (i : Fin d) (F : Space d → ℝ) :
    tsupport (partialDeriv d i F) ⊆ tsupport F := by
  refine Set.Subset.trans (closure_mono ?_) (tsupport_fderiv_subset ℝ)
  intro w hw
  rw [Function.mem_support] at hw ⊢
  intro h0
  exact hw (by simp [partialDeriv_apply, h0])

private lemma tsupport_iteratedPartial_subset {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) (F : Space d → ℝ),
      tsupport (iteratedPartial d idx F) ⊆ tsupport F
  | 0, _, F => by simp [iteratedPartial_zero]
  | _ + 1, idx, F => by
    rw [iteratedPartial_succ]
    exact (tsupport_partialDeriv_subset _ _).trans
      (tsupport_iteratedPartial_subset (fun s ↦ idx s.succ) F)

private lemma iteratedPartial_eq_zero_of_notMem_tsupport {d k : ℕ}
    (idx : Fin k → Fin d) {F : Space d → ℝ} {x : Space d} (hx : x ∉ tsupport F) :
    iteratedPartial d idx F x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (tsupport_iteratedPartial_subset idx F hmem)

/-- **Regional multipole conservation (`Section 2`, `eqs. (6)–(9)`)**: when the electric field $E$
is supported inside a spatial region $U \subseteq \mathbb{R}^d$ (so the boundary flux through
$\partial U$ vanishes), the regional multipole moment `chargeMoment U P (gaussLawOp Y E)` equals
the full-space moment `chargeMoment Set.univ P (gaussLawOp Y E)`. -/
theorem chargeMoment_eq_univ_of_tsupport_subset {d k l nR nS : ℕ}
    {U : Set (Space d)} (hU : MeasurableSet U) (Y : GaussKernel d k nR nS)
    (P : (Fin l → Fin d) → Fin nS → ℝ)
    (E : Space d → Fin nR → ℝ)
    (hsupp_U : ∀ A : Fin nR, tsupport (fun x ↦ E x A) ⊆ U) :
    chargeMoment U P (gaussLawOp Y E) = chargeMoment Set.univ P (gaussLawOp Y E) := by
  simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← MeasureTheory.integral_indicator hU]
  congr 1
  ext x
  by_cases hxU : x ∈ U
  · simp [Set.indicator_of_mem hxU]
  · rw [Set.indicator_of_notMem hxU]
    have hgauss0 : gaussLawOp Y E x a = 0 := by
      rw [gaussLawOp_apply]
      refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [iteratedPartial_eq_zero_of_notMem_tsupport idx (fun hm ↦ hxU (hsupp_U A hm)), mul_zero]
    rw [hgauss0, mul_zero]

/-- **Low-degree multipole conservation (`Proposition 1` / `Section 2`, $l < k$)**: for a Gauss law
of derivative order $k$, every nonzero degree-$l$ symmetric projector $P$ with $l < k$ defines a
conserved multipole moment (`IsConservedMomentProjector Y P`). -/
theorem isConservedMomentProjector_of_lt {d k l nR nS : ℕ} (hlk : l < k)
    (Y : GaussKernel d k nR nS) (P : (Fin l → Fin d) → Fin nS → ℝ)
    (hsym : ∀ a : Fin nS, (fun j ↦ P j a) ∈ symTensor d l)
    (hne : ∃ j a, P j a ≠ 0) :
    IsConservedMomentProjector Y P := by
  rw [isConservedMomentProjector_iff]
  refine ⟨hsym, hne, fun E hE_smooth hE_supp ↦ ?_⟩
  rw [chargeMoment_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hraw := prop_type_B_criterion_lt hlk Y E hE_smooth hE_supp j a
  rw [rawChargeMoment_apply] at hraw
  rw [hraw, mul_zero]

end Papers.arxiv_2410_11678

