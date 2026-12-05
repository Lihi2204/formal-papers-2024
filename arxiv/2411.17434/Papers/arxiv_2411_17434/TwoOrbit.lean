module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17434.GramGraph

/-!
# Complexification and Two-Orbit Theorem

Formalization of the canonical Hermitian complexification and the Two-Orbit Theorem
(`\label{thm:two-orbit}`) from Section 2 (`\label{sec.abstract recovery}`) of
*Recovering a group from few orbits* (`arXiv:2411.17434`) by Dustin G. Mixon and Brantley Vose:

1. **Canonical Hermitian complexification**: `Complexification V`, the coordinate homeomorphism
   `Complexification.prodHomeomorph : (V × V) ≃ₜ Complexification V`, and lifting real linear
   isometric equivalences and subgroups to unitary equivalences and subgroups
   (`Complexification.complexifyLinearIsometryEquiv`, `complexifyMulHom`, `complexifySubgroup`,
   `complexifySubgroupMulEquiv`).
2. **Two-orbit compatibility**: `IsTwoOrbitCompatible G v w` ensuring every subset automorphism
   `σ ∈ subsetAut ℝ (multiOrbitUnion G ![v, w])` acts on `g • v` and `g • w` by a common group
   element `h ∈ G`, established generically via distinct orbit norms `‖v‖ ≠ ‖w‖` and distinct
   cross inner products `⟪v, w⟫_ℝ ≠ ⟪v, h • w⟫_ℝ` for `h ≠ 1`
   (`isTwoOrbitCompatible_of_nondegenerate`, `generic_isTwoOrbitCompatible`).
3. **Two-orbit theorem (`\label{thm:two-orbit}`)**: the injective homomorphism
   `twoOrbitToComplexOrbitAut`, bijectivity of `multiOrbitToSubsetAut G ![v, w]` for generic
   `(v, w) ∈ V × V` (`generic_twoOrbitToSubsetAut_bijective`,
   `generic_twoOrbitToSubsetAut_mulEquiv`), and abstract group recovery from two generic real orbits
   (`two_orbit_determines_group`).

## Main declarations

- Complexification: `Papers.arxiv_2411_17434.Complexification`,
  `Papers.arxiv_2411_17434.Complexification.prodHomeomorph`,
  `Papers.arxiv_2411_17434.Complexification.complexifyLinearIsometryEquiv`,
  `Papers.arxiv_2411_17434.complexifyMulHom`, `Papers.arxiv_2411_17434.complexifySubgroup`,
  `Papers.arxiv_2411_17434.complexifySubgroupMulEquiv`.
- Two-orbit theorem: `Papers.arxiv_2411_17434.IsTwoOrbitCompatible`,
  `Papers.arxiv_2411_17434.isTwoOrbitCompatible_of_nondegenerate`,
  `Papers.arxiv_2411_17434.generic_isTwoOrbitCompatible`,
  `Papers.arxiv_2411_17434.twoOrbitToComplexOrbitAut`,
  `Papers.arxiv_2411_17434.twoOrbitToComplexOrbitAut_injective`,
  `Papers.arxiv_2411_17434.generic_twoOrbitToSubsetAut_bijective`,
  `Papers.arxiv_2411_17434.generic_twoOrbitToSubsetAut_mulEquiv`,
  `Papers.arxiv_2411_17434.two_orbit_determines_group`,
  `Papers.arxiv_2411_17434.twoOrbit_proof_hypotheses_insufficient`.

## Source correspondence

- Section 2 (`\label{thm:two-orbit}`): `Complexification`,
  `Complexification.complexifyLinearIsometryEquiv`, `complexifySubgroup`,
  `twoOrbitToComplexOrbitAut`, `generic_twoOrbitToSubsetAut_bijective`,
  `generic_twoOrbitToSubsetAut_mulEquiv`, `two_orbit_determines_group`.

## Formalization notes

- Proof of Theorem 2.12 (`\label{thm:two-orbit}`, `arXiv:2411.17434v1`, Section 2): the source
  proof assumes only `G ≅ \mathrm{Aut}(G(v + iw))` and `|Gv| = |Gw| = |G|` when asserting that
  `α(σ)(x + iy) := σ(x) + iσ(y)` maps `G(v + iw)` into itself for every `σ ∈ \mathrm{Aut}(Gv ∪ Gw)`.
  Without the additional generic non-degeneracy conditions `‖v‖ ≠ ‖w‖` (in nontrivial spaces) and
  `⟪v, w⟫ ≠ ⟪v, hw⟫` for `h ≠ 1` (`twoOrbit_proof_hypotheses_insufficient`),
  `α(σ)` need not preserve `G(v + iw)`. Including these generic conditions repairs the proof.
-/

@[expose] public section

open Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2411_17434

/-! ### 1. Canonical Hermitian Complexification -/

/-- The canonical Hermitian complexification $V_{\mathbb{C}} = V \oplus iV$ of a real inner
product space `V`, represented by pairs `(re, im)` with `(a + bi) • (x, y) = (ax - by, ay + bx)`
and `⟪(x₁, y₁), (x₂, y₂)⟫_ℂ = (⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ) + (⟪x₁, y₂⟫_ℝ - ⟪y₁, x₂⟫_ℝ) * I`. -/
@[ext]
structure Complexification (V : Type*) where
  /-- The real component `x` of `x + iy`. -/
  re : V
  /-- The imaginary component `y` of `x + iy`. -/
  im : V

namespace Complexification

section Algebraic

variable {V : Type*}

instance [Zero V] : Zero (Complexification V) := ⟨⟨0, 0⟩⟩

@[simp, grind =] theorem zero_re [Zero V] : (0 : Complexification V).re = 0 := rfl
@[simp, grind =] theorem zero_im [Zero V] : (0 : Complexification V).im = 0 := rfl

instance [Add V] : Add (Complexification V) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.re + z₂.re, z₁.im + z₂.im⟩⟩

@[simp, grind =] theorem add_re [Add V] (z₁ z₂ : Complexification V) :
    (z₁ + z₂).re = z₁.re + z₂.re := rfl
@[simp, grind =] theorem add_im [Add V] (z₁ z₂ : Complexification V) :
    (z₁ + z₂).im = z₁.im + z₂.im := rfl

instance [Neg V] : Neg (Complexification V) :=
  ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

@[simp, grind =] theorem neg_re [Neg V] (z : Complexification V) : (-z).re = -z.re := rfl
@[simp, grind =] theorem neg_im [Neg V] (z : Complexification V) : (-z).im = -z.im := rfl

instance [Sub V] : Sub (Complexification V) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.re - z₂.re, z₁.im - z₂.im⟩⟩

@[simp, grind =] theorem sub_re [Sub V] (z₁ z₂ : Complexification V) :
    (z₁ - z₂).re = z₁.re - z₂.re := rfl
@[simp, grind =] theorem sub_im [Sub V] (z₁ z₂ : Complexification V) :
    (z₁ - z₂).im = z₁.im - z₂.im := rfl

instance [AddCommGroup V] : AddCommGroup (Complexification V) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul n z := ⟨n • z.re, n • z.im⟩
  nsmul_zero z := by ext <;> exact zero_nsmul _
  nsmul_succ n z := by ext <;> exact succ_nsmul _ _
  zsmul n z := ⟨n • z.re, n • z.im⟩
  zsmul_zero' z := by ext <;> exact zero_zsmul _
  zsmul_succ' n z := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n z := by ext <;> exact SubNegMonoid.zsmul_neg' n _

instance [AddCommGroup V] [Module ℝ V] : SMul ℂ (Complexification V) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩

@[simp, grind =] theorem smul_re [AddCommGroup V] [Module ℝ V] (c : ℂ) (z : Complexification V) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl

@[simp, grind =] theorem smul_im [AddCommGroup V] [Module ℝ V] (c : ℂ) (z : Complexification V) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl

instance [AddCommGroup V] [Module ℝ V] : Module ℂ (Complexification V) where
  one_smul z := by ext <;> simp
  mul_smul c₁ c₂ z := by
    ext <;> simp only [Complex.mul_re, Complex.mul_im, smul_re, smul_im, sub_smul, add_smul,
      smul_sub, smul_add, mul_smul] <;> abel
  smul_zero c := by ext <;> simp
  smul_add c z₁ z₂ := by
    ext <;> simp only [add_re, add_im, smul_re, smul_im, smul_add] <;> abel
  add_smul c₁ c₂ z := by
    ext <;> simp only [add_re, add_im, Complex.add_re, Complex.add_im, smul_re, smul_im,
      add_smul] <;> abel
  zero_smul z := by ext <;> simp

end Algebraic

section InnerProduct

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Hermitian `InnerProductSpace.Core` on `Complexification V`. -/
@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℂ (Complexification V) where
  inner z₁ z₂ :=
    ((⟪z₁.re, z₂.re⟫_ℝ + ⟪z₁.im, z₂.im⟫_ℝ : ℝ) : ℂ) +
      ((⟪z₁.re, z₂.im⟫_ℝ - ⟪z₁.im, z₂.re⟫_ℝ : ℝ) : ℂ) * Complex.I
  conj_inner_symm z₁ z₂ := by
    apply Complex.ext
    · simp [real_inner_comm]
    · simp [real_inner_comm]
  re_inner_nonneg z := by
    have hre : ((⟪z.re, z.re⟫_ℝ + ⟪z.im, z.im⟫_ℝ : ℝ) : ℂ).re +
        (((⟪z.re, z.im⟫_ℝ - ⟪z.im, z.re⟫_ℝ : ℝ) : ℂ) * Complex.I).re =
        ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := by
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, real_inner_self_eq_norm_sq]
      ring
    change 0 ≤ ((⟪z.re, z.re⟫_ℝ + ⟪z.im, z.im⟫_ℝ : ℝ) : ℂ).re +
        (((⟪z.re, z.im⟫_ℝ - ⟪z.im, z.re⟫_ℝ : ℝ) : ℂ) * Complex.I).re
    rw [hre]
    positivity
  add_left z₁ z₂ w := by
    apply Complex.ext <;> simp [inner_add_left] <;> ring
  smul_left z₁ z₂ c := by
    apply Complex.ext <;>
      simp [smul_re, smul_im, inner_sub_left, inner_add_left, inner_smul_left] <;>
      ring
  definite z hz := by
    have hre : ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 = 0 := by
      have h := congrArg Complex.re hz
      change ((⟪z.re, z.re⟫_ℝ + ⟪z.im, z.im⟫_ℝ : ℝ) : ℂ).re +
        (((⟪z.re, z.im⟫_ℝ - ⟪z.im, z.re⟫_ℝ : ℝ) : ℂ) * Complex.I).re = (0 : ℂ).re at h
      simpa [← Complex.ofReal_pow] using h
    have h1 : ‖z.re‖ = 0 := by
      nlinarith [norm_nonneg z.re, norm_nonneg z.im]
    have h2 : ‖z.im‖ = 0 := by
      nlinarith [norm_nonneg z.re, norm_nonneg z.im]
    ext
    · exact norm_eq_zero.1 h1
    · exact norm_eq_zero.1 h2

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Complexification V) :=
  (core V).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (Complexification V) :=
  InnerProductSpace.ofCore (core V).toCore

variable {V}

/-- Formula for the complex inner product on `Complexification V`. -/
@[simp, grind =]
theorem inner_eq (z₁ z₂ : Complexification V) :
    ⟪z₁, z₂⟫_ℂ = ((⟪z₁.re, z₂.re⟫_ℝ + ⟪z₁.im, z₂.im⟫_ℝ : ℝ) : ℂ) +
      ((⟪z₁.re, z₂.im⟫_ℝ - ⟪z₁.im, z₂.re⟫_ℝ : ℝ) : ℂ) * Complex.I := rfl

/-- Squared norm on `Complexification V`: `‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2`. -/
theorem norm_sq_eq (z : Complexification V) :
    ‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z]
  change (⟪z, z⟫_ℂ).re = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2
  rw [inner_eq]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.sub_im, Complex.ofReal_im, sub_self,
    Complex.I_im, mul_one, add_zero]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]

/-- Norm on `Complexification V`: `‖z‖ = √(‖z.re‖ ^ 2 + ‖z.im‖ ^ 2)`. -/
theorem norm_eq (z : Complexification V) :
    ‖z‖ = √(‖z.re‖ ^ 2 + ‖z.im‖ ^ 2) := by
  have hsq : ‖z‖ ^ 2 = √(‖z.re‖ ^ 2 + ‖z.im‖ ^ 2) ^ 2 := by
    rw [norm_sq_eq, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _)).1 hsq

/-- If `V` is finite-dimensional over `ℝ`, then `Complexification V` is finite-dimensional over `ℂ`.
-/
instance instFiniteDimensional [FiniteDimensional ℝ V] :
    FiniteDimensional ℂ (Complexification V) := by
  classical
  let b := Module.finBasis ℝ V
  let emb : V → Complexification V := fun x ↦ ⟨x, 0⟩
  let s : Finset (Complexification V) := Finset.univ.image (fun i ↦ emb (b i))
  have hemb_mem : ∀ x : V, emb x ∈ Submodule.span ℂ (s : Set (Complexification V)) := by
    intro x
    have hdecomp : emb x = ∑ i, (b.repr x i : ℂ) • emb (b i) := by
      ext
      · have hsum : (∑ i, ((b.repr x i : ℂ) • emb (b i))).re = ∑ i, b.repr x i • b i := by
          induction (Finset.univ : Finset (Fin (Module.finrank ℝ V))) using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, add_re, ih, Finset.sum_insert ha, smul_re]
            simp [emb]
        rw [hsum, b.sum_repr x]
      · have hsum : (∑ i, ((b.repr x i : ℂ) • emb (b i))).im = 0 := by
          induction (Finset.univ : Finset (Fin (Module.finrank ℝ V))) using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, add_im, ih, smul_im]
            simp [emb]
        simpa [emb] using hsum.symm
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have htop : Submodule.span ℂ (s : Set (Complexification V)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z = emb z.re + Complex.I • emb z.im := by
      ext <;> simp [emb]
    rw [hz]
    exact Submodule.add_mem _ (hemb_mem z.re) (Submodule.smul_mem _ _ (hemb_mem z.im))
  exact Module.Finite.of_fg_top ⟨s, htop⟩

variable (V) in
/-- The canonical homeomorphism `(V × V) ≃ₜ Complexification V` identifying `(x, y)` with `x + iy`.
-/
noncomputable def prodHomeomorph : (V × V) ≃ₜ Complexification V where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re, z.im)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Metric.continuous_iff.2 fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
    rw [dist_eq_norm]
    have hdiff : (⟨q.1, q.2⟩ : Complexification V) - ⟨p.1, p.2⟩ = ⟨q.1 - p.1, q.2 - p.2⟩ := rfl
    rw [hdiff]
    have hsq : ‖(⟨q.1 - p.1, q.2 - p.2⟩ : Complexification V)‖ ^ 2 ≤
        (‖q.1 - p.1‖ + ‖q.2 - p.2‖) ^ 2 := by
      rw [norm_sq_eq]
      nlinarith [norm_nonneg (q.1 - p.1), norm_nonneg (q.2 - p.2)]
    have hle : ‖(⟨q.1 - p.1, q.2 - p.2⟩ : Complexification V)‖ ≤ ‖q.1 - p.1‖ + ‖q.2 - p.2‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    linarith
  continuous_invFun := by
    refine Metric.continuous_iff.2 fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
    have hsq_eq := norm_sq_eq (w - z)
    rw [sub_re, sub_im] at hsq_eq
    have hre_le : ‖w.re - z.re‖ ≤ ‖w - z‖ := by
      have hsq : ‖w.re - z.re‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        nlinarith [sq_nonneg ‖w.im - z.im‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have him_le : ‖w.im - z.im‖ ≤ ‖w - z‖ := by
      have hsq : ‖w.im - z.im‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        nlinarith [sq_nonneg ‖w.re - z.re‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    exact ⟨hre_le.trans_lt hw, him_le.trans_lt hw⟩

@[simp, grind =]
theorem prodHomeomorph_apply (p : V × V) : prodHomeomorph V p = ⟨p.1, p.2⟩ := rfl

@[simp, grind =]
theorem prodHomeomorph_symm_apply (z : Complexification V) :
    (prodHomeomorph V).symm z = (z.re, z.im) := rfl

/-- Lifts a real linear isometric equivalence `M : V ≃ₗᵢ[ℝ] V` to the unitary equivalence
`complexifyLinearIsometryEquiv M : Complexification V ≃ₗᵢ[ℂ] Complexification V` acting by
`x + iy ↦ Mx + iMy`. -/
noncomputable def complexifyLinearIsometryEquiv (M : V ≃ₗᵢ[ℝ] V) :
    Complexification V ≃ₗᵢ[ℂ] Complexification V where
  toFun z := ⟨M z.re, M z.im⟩
  invFun z := ⟨M.symm z.re, M.symm z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z₁ z₂ := by ext <;> simp
  map_smul' c z := by
    ext
    · simp [map_sub, map_smul]
    · simp [map_add, map_smul]
  norm_map' z := by
    have hsq : ‖(⟨M z.re, M z.im⟩ : Complexification V)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq, M.norm_map, M.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

@[simp, grind =]
theorem complexifyLinearIsometryEquiv_apply_re (M : V ≃ₗᵢ[ℝ] V) (z : Complexification V) :
    (complexifyLinearIsometryEquiv M z).re = M z.re := rfl

@[simp, grind =]
theorem complexifyLinearIsometryEquiv_apply_im (M : V ≃ₗᵢ[ℝ] V) (z : Complexification V) :
    (complexifyLinearIsometryEquiv M z).im = M z.im := rfl

@[simp]
theorem complexifyLinearIsometryEquiv_one :
    complexifyLinearIsometryEquiv (1 : V ≃ₗᵢ[ℝ] V) =
      (1 : Complexification V ≃ₗᵢ[ℂ] Complexification V) := by
  ext z <;> rfl

@[simp]
theorem complexifyLinearIsometryEquiv_mul (M N : V ≃ₗᵢ[ℝ] V) :
    complexifyLinearIsometryEquiv (M * N) =
      complexifyLinearIsometryEquiv M * complexifyLinearIsometryEquiv N := by
  ext z <;> rfl

theorem complexifyLinearIsometryEquiv_injective :
    Function.Injective (complexifyLinearIsometryEquiv (V := V)) := by
  intro M N hMN
  ext x
  exact congrArg (fun f : Complexification V ≃ₗᵢ[ℂ] Complexification V ↦ (f ⟨x, 0⟩).re) hMN

end InnerProduct

end Complexification

/-! ### 2. Lifted Subgroups and the Two-Orbit Theorem -/

section ComplexificationSubgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The injective group homomorphism lifting `V ≃ₗᵢ[ℝ] V` into
`Complexification V ≃ₗᵢ[ℂ] Complexification V`. -/
noncomputable def complexifyMulHom :
    (V ≃ₗᵢ[ℝ] V) →* (Complexification V ≃ₗᵢ[ℂ] Complexification V) where
  toFun := Complexification.complexifyLinearIsometryEquiv
  map_one' := Complexification.complexifyLinearIsometryEquiv_one
  map_mul' := Complexification.complexifyLinearIsometryEquiv_mul

@[simp, grind =]
theorem complexifyMulHom_apply (M : V ≃ₗᵢ[ℝ] V) :
    complexifyMulHom V M = Complexification.complexifyLinearIsometryEquiv M := rfl

theorem complexifyMulHom_injective : Function.Injective (complexifyMulHom V) :=
  Complexification.complexifyLinearIsometryEquiv_injective

/-- The lifted subgroup `complexifySubgroup G ≤ (Complexification V ≃ₗᵢ[ℂ] Complexification V)`
corresponding to `G ≤ (V ≃ₗᵢ[ℝ] V)`. -/
noncomputable def complexifySubgroup (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    Subgroup (Complexification V ≃ₗᵢ[ℂ] Complexification V) :=
  G.map (complexifyMulHom V)

theorem complexifySubgroup_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    complexifySubgroup G = G.map (complexifyMulHom V) := rfl

/-- The canonical group isomorphism `G ≃* complexifySubgroup G`. -/
noncomputable def complexifySubgroupMulEquiv (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    G ≃* complexifySubgroup G :=
  let e := G.equivMapOfInjective (complexifyMulHom V) complexifyMulHom_injective
  { toFun := fun g ↦
      ⟨Complexification.complexifyLinearIsometryEquiv g.1,
        Subgroup.mem_map_of_mem (complexifyMulHom V) g.2⟩
    invFun := e.symm
    left_inv := fun g ↦ e.left_inv g
    right_inv := fun g' ↦ e.right_inv g'
    map_mul' := fun g h ↦
      Subtype.ext (Complexification.complexifyLinearIsometryEquiv_mul g.1 h.1) }

@[simp, grind =]
theorem complexifySubgroupMulEquiv_apply_coe_re (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : G)
    (z : Complexification V) :
    ((complexifySubgroupMulEquiv G g).1 z).re = g.1 z.re := rfl

@[simp, grind =]
theorem complexifySubgroupMulEquiv_apply_coe_im (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : G)
    (z : Complexification V) :
    ((complexifySubgroupMulEquiv G g).1 z).im = g.1 z.im := rfl

instance instFiniteComplexifySubgroup (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    Finite (complexifySubgroup G) :=
  Finite.of_equiv G (complexifySubgroupMulEquiv G).toEquiv

end ComplexificationSubgroup

section TwoOrbitTheorem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Compatibility condition on `(v, w) : V × V` ensuring that every subset automorphism
`σ ∈ subsetAut ℝ (multiOrbitUnion G ![v, w])` acts on `g • v` and `g • w` via a common element
`h ∈ G` for each `g ∈ G`. -/
def IsTwoOrbitCompatible (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V) : Prop :=
  ∀ σ : subsetAut ℝ (multiOrbitUnion G ![v, w]), ∀ g : G, ∃ h : G,
    (σ.1 ⟨g • v, orbit_subset_multiOrbitUnion G ![v, w] 0 ⟨g, rfl⟩⟩).1 = h • v ∧
    (σ.1 ⟨g • w, orbit_subset_multiOrbitUnion G ![v, w] 1 ⟨g, rfl⟩⟩).1 = h • w

theorem isTwoOrbitCompatible_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V) :
    IsTwoOrbitCompatible G v w =
      ∀ σ : subsetAut ℝ (multiOrbitUnion G ![v, w]), ∀ g : G, ∃ h : G,
        (σ.1 ⟨g • v, orbit_subset_multiOrbitUnion G ![v, w] 0 ⟨g, rfl⟩⟩).1 = h • v ∧
        (σ.1 ⟨g • w, orbit_subset_multiOrbitUnion G ![v, w] 1 ⟨g, rfl⟩⟩).1 = h • w := rfl

/-- Sufficient non-degeneracy conditions for `IsTwoOrbitCompatible G v w`: distinct orbit norms
`‖v‖ ≠ ‖w‖` and distinct cross inner products `⟪v, w⟫_ℝ ≠ ⟪v, h • w⟫_ℝ` for `h ≠ 1`. -/
theorem isTwoOrbitCompatible_of_nondegenerate (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {v w : V}
    (hnorm : ‖v‖ ≠ ‖w‖) (hinner : ∀ h : G, h ≠ 1 → ⟪v, w⟫_ℝ ≠ ⟪v, h • w⟫_ℝ) :
    IsTwoOrbitCompatible G v w := by
  intro σ g
  let xv : multiOrbitUnion G ![v, w] :=
    ⟨g • v, orbit_subset_multiOrbitUnion G ![v, w] 0 ⟨g, rfl⟩⟩
  let xw : multiOrbitUnion G ![v, w] :=
    ⟨g • w, orbit_subset_multiOrbitUnion G ![v, w] 1 ⟨g, rfl⟩⟩
  have hmem_v := (σ.1 xv).2
  rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hmem_v
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : G, (σ.1 xv).1 = h₁ • v := by
    rcases hmem_v with ⟨h₁, hh₁⟩ | ⟨h', hh'⟩
    · exact ⟨h₁, hh₁.symm⟩
    · exfalso
      apply hnorm
      have hn₁ : ‖(σ.1 xv).1‖ = ‖v‖ := by
        rw [subsetAut_norm_eq]
        exact g.1.norm_map v
      have hn₂ : ‖(σ.1 xv).1‖ = ‖w‖ := by
        rw [← hh']
        exact h'.1.norm_map w
      exact hn₁.symm.trans hn₂
  have hmem_w := (σ.1 xw).2
  rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hmem_w
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : G, (σ.1 xw).1 = h₂ • w := by
    rcases hmem_w with ⟨h', hh'⟩ | ⟨h₂, hh₂⟩
    · exfalso
      apply hnorm
      have hn₁ : ‖(σ.1 xw).1‖ = ‖w‖ := by
        rw [subsetAut_norm_eq]
        exact g.1.norm_map w
      have hn₂ : ‖(σ.1 xw).1‖ = ‖v‖ := by
        rw [← hh']
        exact h'.1.norm_map v
      exact hn₂.symm.trans hn₁
    · exact ⟨h₂, hh₂.symm⟩
  have hip : ⟪v, w⟫_ℝ = ⟪v, (h₁⁻¹ * h₂) • w⟫_ℝ := by
    have h1 : ⟪xv.1, xw.1⟫_ℝ = ⟪v, w⟫_ℝ := g.1.inner_map_map v w
    have h2 : ⟪(σ.1 xv).1, (σ.1 xw).1⟫_ℝ = ⟪xv.1, xw.1⟫_ℝ := subsetAut_inner_eq σ xv xw
    have h3 : ⟪h₁ • v, h₂ • w⟫_ℝ = ⟪v, (h₁⁻¹ * h₂) • w⟫_ℝ := by
      have h3a : ⟪h₁.1 v, h₁.1 ((h₁⁻¹ * h₂).1 w)⟫_ℝ = ⟪v, (h₁⁻¹ * h₂).1 w⟫_ℝ :=
        h₁.1.inner_map_map v ((h₁⁻¹ * h₂).1 w)
      have h3b : h₁.1 ((h₁⁻¹ * h₂).1 w) = h₂.1 w := by
        change (h₁ * (h₁⁻¹ * h₂)).1 w = h₂.1 w
        simp
      rw [h3b] at h3a
      exact h3a
    rw [← h1, ← h2, hh₁, hh₂, h3]
  have heq_h : h₁ = h₂ := by
    by_contra hne
    have hne1 : h₁⁻¹ * h₂ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.1 h1)
    exact hinner (h₁⁻¹ * h₂) hne1 hip
  exact ⟨h₁, hh₁, heq_h ▸ hh₂⟩

/-- For any finite subgroup `G ≤ \mathrm{O}(V)` of a finite-dimensional real inner product space
`V`, `IsTwoOrbitCompatible G v w` holds for generic `(v, w) ∈ V × V`. -/
theorem generic_isTwoOrbitCompatible [FiniteDimensional ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    IsGenericCond fun p : V × V ↦ IsTwoOrbitCompatible G p.1 p.2 := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine isGenericCond_true.mono fun p _ σ g ↦ ⟨1, ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  · have hpair : ∀ h : {h : G // h ≠ 1},
        IsGenericCond (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ ≠ ⟪p.1, h.1 • p.2⟫_ℝ) := by
      intro h
      let T : V →ₗ[ℝ] V := (1 : V →ₗ[ℝ] V) - h.1.1.toLinearMap
      have hT : T ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        apply h.2
        ext x
        exact congrArg (fun f : V →ₗ[ℝ] V ↦ f x) heq.symm
      refine (isGeneric_inner_prod_ne_zero hT).isGenericCond.mono fun p hp heq ↦ ?_
      apply hp
      have hsub : ⟪p.1, T p.2⟫_ℝ = ⟪p.1, p.2⟫_ℝ - ⟪p.1, h.1 • p.2⟫_ℝ := by
        simp [T, inner_sub_right, Subgroup.smul_def]
      rw [hsub, heq, sub_self]
    refine ((isGeneric_norm_ne_norm (𝕜 := ℝ) (V := V)).isGenericCond.and
      (isGenericCond_forall_finite hpair)).mono fun p ⟨hnorm, hinner⟩ ↦
        isTwoOrbitCompatible_of_nondegenerate G hnorm fun h hh ↦ hinner ⟨h, hh⟩

/-- Every element `z` in the complexified orbit `MulAction.orbit (complexifySubgroup G) (⟨v, w⟩)`
has real part `z.re` in `multiOrbitUnion G ![v, w]`. -/
theorem orbit_complexify_re_mem (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V)
    (z : MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)) :
    z.1.re ∈ multiOrbitUnion G ![v, w] := by
  obtain ⟨g', hg'⟩ := z.2
  obtain ⟨g, rfl⟩ := (complexifySubgroupMulEquiv G).surjective g'
  rw [← hg']
  exact orbit_subset_multiOrbitUnion G ![v, w] 0 ⟨g, rfl⟩

/-- Every element `z` in the complexified orbit `MulAction.orbit (complexifySubgroup G) (⟨v, w⟩)`
has imaginary part `z.im` in `multiOrbitUnion G ![v, w]`. -/
theorem orbit_complexify_im_mem (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V)
    (z : MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)) :
    z.1.im ∈ multiOrbitUnion G ![v, w] := by
  obtain ⟨g', hg'⟩ := z.2
  obtain ⟨g, rfl⟩ := (complexifySubgroupMulEquiv G).surjective g'
  rw [← hg']
  exact orbit_subset_multiOrbitUnion G ![v, w] 1 ⟨g, rfl⟩

/-- The canonical group homomorphism sending `σ ∈ subsetAut ℝ (multiOrbitUnion G ![v, w])` to
`x + iy ↦ σ(x) + iσ(y)` in
`subsetAut ℂ (MulAction.orbit (complexifySubgroup G) (Complexification.mk v w))` on any two-orbit
compatible pair `(v, w)`. -/
noncomputable def twoOrbitToComplexOrbitAut (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V)
    (hcompat : IsTwoOrbitCompatible G v w) :
    subsetAut ℝ (multiOrbitUnion G ![v, w]) →*
      subsetAut ℂ (MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)) := by
  let Sℝ := multiOrbitUnion G ![v, w]
  let Sℂ := MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)
  let fwd : subsetAut ℝ Sℝ → Sℂ → Sℂ := fun σ z ↦
    ⟨⟨(σ.1 ⟨z.1.re, orbit_complexify_re_mem G v w z⟩).1,
      (σ.1 ⟨z.1.im, orbit_complexify_im_mem G v w z⟩).1⟩, by
      obtain ⟨g', hg'⟩ := z.2
      obtain ⟨g, rfl⟩ := (complexifySubgroupMulEquiv G).surjective g'
      obtain ⟨h, hh_re, hh_im⟩ := hcompat σ g
      refine ⟨complexifySubgroupMulEquiv G h, ?_⟩
      ext
      · have hre : z.1.re = g • v := by rw [← hg']; rfl
        have hsub : (⟨z.1.re, orbit_complexify_re_mem G v w z⟩ : Sℝ) =
            ⟨g • v, orbit_subset_multiOrbitUnion G ![v, w] 0 ⟨g, rfl⟩⟩ := Subtype.ext hre
        change (h • v) = (σ.1 ⟨z.1.re, orbit_complexify_re_mem G v w z⟩).1
        rw [hsub]
        exact hh_re.symm
      · have him : z.1.im = g • w := by rw [← hg']; rfl
        have hsub : (⟨z.1.im, orbit_complexify_im_mem G v w z⟩ : Sℝ) =
            ⟨g • w, orbit_subset_multiOrbitUnion G ![v, w] 1 ⟨g, rfl⟩⟩ := Subtype.ext him
        change (h • w) = (σ.1 ⟨z.1.im, orbit_complexify_im_mem G v w z⟩).1
        rw [hsub]
        exact hh_im.symm⟩
  have hfwd_one : ∀ z : Sℂ, fwd 1 z = z := fun z ↦ by
    ext <;> rfl
  have hfwd_mul : ∀ (σ τ : subsetAut ℝ Sℝ) (z : Sℂ), fwd (σ * τ) z = fwd σ (fwd τ z) :=
    fun σ τ z ↦ by ext <;> rfl
  refine
    { toFun := fun σ ↦
        ⟨{ toFun := fwd σ
           invFun := fwd σ⁻¹
           left_inv := fun z ↦ by rw [← hfwd_mul, inv_mul_cancel, hfwd_one]
           right_inv := fun z ↦ by rw [← hfwd_mul, mul_inv_cancel, hfwd_one] }, by
          obtain ⟨M, hM⟩ := σ.2
          refine ⟨Complexification.complexifyLinearIsometryEquiv M, fun z ↦ ?_⟩
          ext
          · exact hM ⟨z.1.re, orbit_complexify_re_mem G v w z⟩
          · exact hM ⟨z.1.im, orbit_complexify_im_mem G v w z⟩⟩
      map_one' := by
        ext z : 3
        exact congrArg Subtype.val (hfwd_one z)
      map_mul' := fun σ τ ↦ by
        ext z : 3
        exact congrArg Subtype.val (hfwd_mul σ τ z) }

@[simp, grind =]
theorem twoOrbitToComplexOrbitAut_apply_coe_re (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V)
    (hcompat : IsTwoOrbitCompatible G v w) (σ : subsetAut ℝ (multiOrbitUnion G ![v, w]))
    (z : MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)) :
    ((twoOrbitToComplexOrbitAut G v w hcompat σ).1 z).1.re =
      (σ.1 ⟨z.1.re, orbit_complexify_re_mem G v w z⟩).1 := rfl

@[simp, grind =]
theorem twoOrbitToComplexOrbitAut_apply_coe_im (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V)
    (hcompat : IsTwoOrbitCompatible G v w) (σ : subsetAut ℝ (multiOrbitUnion G ![v, w]))
    (z : MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)) :
    ((twoOrbitToComplexOrbitAut G v w hcompat σ).1 z).1.im =
      (σ.1 ⟨z.1.im, orbit_complexify_im_mem G v w z⟩).1 := rfl

/-- The homomorphism `twoOrbitToComplexOrbitAut G v w hcompat` is injective. -/
theorem twoOrbitToComplexOrbitAut_injective (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (v w : V)
    (hcompat : IsTwoOrbitCompatible G v w) :
    Function.Injective (twoOrbitToComplexOrbitAut G v w hcompat) := by
  intro σ τ hστ
  ext x
  have hx := x.2
  rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hx
  rcases hx with ⟨g, hg⟩ | ⟨g, hg⟩
  · let z : MulAction.orbit (complexifySubgroup G) (Complexification.mk v w) :=
      ⟨(complexifySubgroupMulEquiv G g) • Complexification.mk v w, MulAction.mem_orbit _ _⟩
    have hz_eq := congrArg (fun ρ ↦ (ρ.1 z).1.re) hστ
    simp only [twoOrbitToComplexOrbitAut_apply_coe_re] at hz_eq
    have hsub : (⟨z.1.re, orbit_complexify_re_mem G v w z⟩ : multiOrbitUnion G ![v, w]) = x :=
      Subtype.ext hg
    simpa [hsub] using hz_eq
  · let z : MulAction.orbit (complexifySubgroup G) (Complexification.mk v w) :=
      ⟨(complexifySubgroupMulEquiv G g) • Complexification.mk v w, MulAction.mem_orbit _ _⟩
    have hz_eq := congrArg (fun ρ ↦ (ρ.1 z).1.im) hστ
    simp only [twoOrbitToComplexOrbitAut_apply_coe_im] at hz_eq
    have hsub : (⟨z.1.im, orbit_complexify_im_mem G v w z⟩ : multiOrbitUnion G ![v, w]) = x :=
      Subtype.ext hg
    simpa [hsub] using hz_eq

/-- **Two-orbit theorem (bijectivity form)** (`\label{thm:two-orbit}`): for a finite subgroup
`G ≤ \mathrm{O}(V)` of a finite-dimensional real inner product space `V`, for generic
`(v, w) ∈ V × V`, the canonical action homomorphism
`multiOrbitToSubsetAut G ![v, w] : G →* subsetAut ℝ (multiOrbitUnion G ![v, w])` is bijective. -/
theorem generic_twoOrbitToSubsetAut_bijective [FiniteDimensional ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    IsGenericCond fun p : V × V ↦ Function.Bijective (multiOrbitToSubsetAut G ![p.1, p.2]) := by
  have hcomplex : IsGenericCond fun p : V × V ↦
      Function.Bijective (orbitToSubsetAut (complexifySubgroup G)
        (Complexification.mk p.1 p.2)) :=
    (isGenericCond_comp_homeomorph (Complexification.prodHomeomorph V)).2
      (generic_orbitToSubsetAut_bijective (complexifySubgroup G))
  refine (((generic_isTwoOrbitCompatible G).and
    (generic_natCard_orbit_eq G).fst).and hcomplex).mono
    fun p ⟨⟨hcompat, hcard⟩, hbijℂ⟩ ↦ ?_
  have hinj₁ : Function.Injective (multiOrbitToSubsetAut G ![p.1, p.2]) :=
    multiOrbitToSubsetAut_injective_of_natCard_eq G ⟨0, hcard⟩
  have hinj₂ : Function.Injective (twoOrbitToComplexOrbitAut G p.1 p.2 hcompat) :=
    twoOrbitToComplexOrbitAut_injective G p.1 p.2 hcompat
  let eℂ := (MulEquiv.ofBijective _ hbijℂ).symm.trans (complexifySubgroupMulEquiv G).symm
  let compMap : G → G := fun g ↦
    eℂ (twoOrbitToComplexOrbitAut G p.1 p.2 hcompat (multiOrbitToSubsetAut G ![p.1, p.2] g))
  have hcomp_inj : Function.Injective compMap :=
    eℂ.injective.comp (hinj₂.comp hinj₁)
  have hcomp_surj : Function.Surjective compMap :=
    (Finite.injective_iff_bijective.1 hcomp_inj).2
  refine ⟨hinj₁, fun σ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcomp_surj (eℂ (twoOrbitToComplexOrbitAut G p.1 p.2 hcompat σ))
  exact ⟨g, hinj₂ (eℂ.injective hg)⟩

/-- **Two-orbit theorem (isomorphism form)** (`\label{thm:two-orbit}`): for a finite subgroup
`G ≤ \mathrm{O}(V)` of a finite-dimensional real inner product space `V`, for generic
`(v, w) ∈ V × V`, `G` is isomorphic to `subsetAut ℝ (multiOrbitUnion G ![v, w])`. -/
theorem generic_twoOrbitToSubsetAut_mulEquiv [FiniteDimensional ℝ V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    IsGenericCond fun p : V × V ↦ Nonempty (G ≃* subsetAut ℝ (multiOrbitUnion G ![p.1, p.2])) :=
  (generic_twoOrbitToSubsetAut_bijective G).mono fun p hbij ↦
    ⟨MulEquiv.ofBijective (multiOrbitToSubsetAut G ![p.1, p.2]) hbij⟩

/-- **Two-orbit group recovery** (`\label{thm:two-orbit}`): for finite subgroups
`G₁ ≤ \mathrm{O}(V₁)` and `G₂ ≤ \mathrm{O}(V₂)` of finite-dimensional real inner product spaces,
for generic `((v₁, w₁), (v₂, w₂)) ∈ (V₁ × V₁) × (V₂ × V₂)`, an isomorphism between the subset
automorphism groups of `G₁ v₁ ∪ G₁ w₁` and `G₂ v₂ ∪ G₂ w₂` implies `G₁ ≃* G₂`. -/
theorem two_orbit_determines_group {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (G₁ : Subgroup (V₁ ≃ₗᵢ[ℝ] V₁)) [Finite G₁]
    (G₂ : Subgroup (V₂ ≃ₗᵢ[ℝ] V₂)) [Finite G₂] :
    IsGenericCond fun q : (V₁ × V₁) × (V₂ × V₂) ↦
      Nonempty (subsetAut ℝ (multiOrbitUnion G₁ ![q.1.1, q.1.2]) ≃*
        subsetAut ℝ (multiOrbitUnion G₂ ![q.2.1, q.2.2])) → Nonempty (G₁ ≃* G₂) :=
  ((generic_twoOrbitToSubsetAut_mulEquiv G₁).prod
    (generic_twoOrbitToSubsetAut_mulEquiv G₂)).mono
    fun _ ⟨⟨e₁⟩, ⟨e₂⟩⟩ ⟨φ⟩ ↦ ⟨e₁.trans (φ.trans e₂.symm)⟩

/-- **Counterexample to the intermediate preservation step in the proof of Theorem 2.12
(`\label{thm:two-orbit}`)**: on the two-dimensional real Hilbert space `ℂ ≅ ℝ²` with
`G = {±1} ≤ \mathrm{O}(ℂ)`, `v = 1`, and `w = i`, the conditions
`|Gv| = |Gw| = |G(v + iw)| = |G| = 2` and `G ≅ \mathrm{Aut}(G(v + iw))` all hold, yet complex
conjugation defines an element `σ ∈ subsetAut ℝ (multiOrbitUnion G ![v, w])` whose coordinatewise
complexification `(σ(v), σ(w)) = (1, -i)` does not belong to
`MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)`. -/
theorem twoOrbit_proof_hypotheses_insufficient :
    ∃ (G : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ)) (_ : Finite G) (v w : ℂ),
      Nat.card (MulAction.orbit G v) = Nat.card G ∧
      Nat.card (MulAction.orbit G w) = Nat.card G ∧
      Nat.card (MulAction.orbit (complexifySubgroup G) (Complexification.mk v w)) = Nat.card G ∧
      Nonempty (G ≃* subsetAut ℂ
        (MulAction.orbit (complexifySubgroup G) (Complexification.mk v w))) ∧
      ∃ σ : subsetAut ℝ (multiOrbitUnion G ![v, w]),
        Complexification.mk
            (σ.1 ⟨v, self_mem_multiOrbitUnion G ![v, w] 0⟩).1
            (σ.1 ⟨w, self_mem_multiOrbitUnion G ![v, w] 1⟩).1 ∉
          MulAction.orbit (complexifySubgroup G) (Complexification.mk v w) := by
  classical
  let negIso : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  have hnegIso (z : ℂ) : negIso z = -z := rfl
  have hneg_sq : negIso * negIso = 1 := by
    ext z
    simp [hnegIso]
  have hneg_ne_one : negIso ≠ 1 := by
    intro h
    have h1 : negIso 1 = (1 : ℂ ≃ₗᵢ[ℝ] ℂ) 1 := congrArg (fun f ↦ f 1) h
    simp [hnegIso] at h1
    norm_num at h1
  let G : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ) :=
    { carrier := {1, negIso}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hneg_sq]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · refine Or.inr (inv_eq_of_mul_eq_one_right hneg_sq) }
  have hG_cases : ∀ g : G, g = 1 ∨ g = ⟨negIso, Or.inr rfl⟩ := by
    rintro ⟨g, hg | hg⟩
    · exact Or.inl (Subtype.ext hg)
    · exact Or.inr (Subtype.ext hg)
  let gNeg : G := ⟨negIso, Or.inr rfl⟩
  have hgNeg_ne : gNeg ≠ 1 := fun h ↦ hneg_ne_one (congrArg Subtype.val h)
  have hcard_bool : Nat.card Bool = 2 := by simp
  have hG_equiv : G ≃ Bool :=
    { toFun := fun g ↦ decide (g = gNeg)
      invFun := fun b ↦ bif b then gNeg else 1
      left_inv := fun g ↦ by
        rcases hG_cases g with rfl | rfl
        · dsimp only
          rw [decide_eq_false hgNeg_ne.symm]
          rfl
        · dsimp only
          rw [decide_eq_true rfl]
          rfl
      right_inv := fun b ↦ by
        cases b
        · exact decide_eq_false hgNeg_ne.symm
        · exact decide_eq_true rfl }
  have hG_card : Nat.card G = 2 := by
    rw [Nat.card_congr hG_equiv, hcard_bool]
  let _ : Finite G := Finite.of_equiv Bool hG_equiv.symm
  have hsmulℝ (g : G) (x : ℂ) : g • x = g.1 x := rfl
  have hsmulℂ (g : G) (z : Complexification ℂ) :
      (complexifySubgroupMulEquiv G g) • z =
        Complexification.complexifyLinearIsometryEquiv g.1 z := rfl
  have hG_smul (g : G) (z : ℂ) : g • z = z ∨ g • z = -z := by
    rcases hG_cases g with rfl | rfl
    · exact Or.inl (one_smul G z)
    · exact Or.inr rfl
  have horb_card (z : ℂ) (hz : -z ≠ z) : Nat.card (MulAction.orbit G z) = 2 := by
    let e : Bool ≃ MulAction.orbit G z :=
      { toFun := fun b ↦ bif b then ⟨-z, ⟨gNeg, rfl⟩⟩ else ⟨z, ⟨1, one_smul G z⟩⟩
        invFun := fun x ↦ decide (x.1 = -z)
        left_inv := fun b ↦ by
          cases b
          · simp [hz.symm]
          · simp
        right_inv := fun x ↦ by
          obtain ⟨g, hg⟩ := x.2
          apply Subtype.ext
          dsimp only
          rw [← hg]
          rcases hG_cases g with rfl | rfl
          · simp [hz.symm]
          · simp [hsmulℝ, hnegIso] }
    rw [Nat.card_congr e.symm, hcard_bool]
  have h1_ne : -(1 : ℂ) ≠ 1 := by norm_num
  have hI_ne : -Complex.I ≠ Complex.I := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    norm_num at him
  let z₀ := Complexification.mk (1 : ℂ) Complex.I
  have horbℂ_mem : ∀ w : MulAction.orbit (complexifySubgroup G) z₀, w.1 = z₀ ∨ w.1 = -z₀ := by
    rintro ⟨_, g', rfl⟩
    obtain ⟨g, rfl⟩ := (complexifySubgroupMulEquiv G).surjective g'
    rcases hG_cases g with rfl | rfl
    · left
      ext <;> simp [z₀]
    · right
      ext <;> simp [hsmulℂ, z₀, hnegIso]
  let eℂ_orb : Bool ≃ MulAction.orbit (complexifySubgroup G) z₀ :=
    { toFun := fun b ↦ bif b then ⟨-z₀, ⟨complexifySubgroupMulEquiv G gNeg, by
          ext <;> simp [hsmulℂ, z₀, gNeg, hnegIso]⟩⟩
        else ⟨z₀, ⟨1, one_smul _ z₀⟩⟩
      invFun := fun w ↦ decide (w.1.re = -1)
      left_inv := fun b ↦ by
        cases b
        · simp only [Bool.cond_false, decide_eq_false_iff_not, z₀]
          norm_num
        · simp [z₀]
      right_inv := fun w ↦ by
        rcases horbℂ_mem w with hw | hw
        · apply Subtype.ext
          simp only [hw, z₀]
          have hfalse : decide ((1 : ℂ) = -1) = false := decide_eq_false (by norm_num)
          rw [hfalse]
          rfl
        · apply Subtype.ext
          simp [hw, z₀] }
  have horbℂ_card : Nat.card (MulAction.orbit (complexifySubgroup G) z₀) = 2 := by
    rw [Nat.card_congr eℂ_orb.symm, hcard_bool]
  have hbijℂ : Function.Bijective (orbitToSubsetAut (complexifySubgroup G) z₀) := by
    refine ⟨fun g₁' g₂' heq ↦ ?_, fun τ ↦ ?_⟩
    · obtain ⟨g₁, rfl⟩ := (complexifySubgroupMulEquiv G).surjective g₁'
      obtain ⟨g₂, rfl⟩ := (complexifySubgroupMulEquiv G).surjective g₂'
      have hz1 := congrArg (fun ρ : subsetAut ℂ (MulAction.orbit (complexifySubgroup G) z₀) ↦
        (ρ.1 ⟨z₀, ⟨1, one_smul _ z₀⟩⟩).1.re) heq
      rcases hG_cases g₁ with rfl | rfl <;> rcases hG_cases g₂ with rfl | rfl
      · rfl
      · simp [hsmulℂ, z₀, hnegIso] at hz1
        norm_num at hz1
      · simp [hsmulℂ, z₀, hnegIso] at hz1
        norm_num at hz1
      · rfl
    · rcases horbℂ_mem (τ.1 ⟨z₀, ⟨1, one_smul _ z₀⟩⟩) with hτ | hτ
      · refine ⟨1, ?_⟩
        refine Subtype.ext (Equiv.ext fun w ↦ Subtype.ext ?_)
        obtain ⟨U, hU⟩ := τ.2
        have h1U : U z₀ = z₀ := (hU ⟨z₀, ⟨1, one_smul _ z₀⟩⟩).trans hτ
        rcases horbℂ_mem w with hw | hw
        · have h2U := hU w
          rw [hw, h1U] at h2U
          calc ((orbitToSubsetAut (complexifySubgroup G) z₀ 1).1 w).1
              = (1 : complexifySubgroup G) • w.1 := rfl
            _ = w.1 := one_smul _ w.1
            _ = z₀ := hw
            _ = (τ.1 w).1 := h2U
        · have h2U := hU w
          rw [hw, map_neg, h1U] at h2U
          calc ((orbitToSubsetAut (complexifySubgroup G) z₀ 1).1 w).1
              = (1 : complexifySubgroup G) • w.1 := rfl
            _ = w.1 := one_smul _ w.1
            _ = -z₀ := hw
            _ = (τ.1 w).1 := h2U
      · refine ⟨complexifySubgroupMulEquiv G gNeg, ?_⟩
        refine Subtype.ext (Equiv.ext fun w ↦ Subtype.ext ?_)
        obtain ⟨U, hU⟩ := τ.2
        have h1U : U z₀ = -z₀ := (hU ⟨z₀, ⟨1, one_smul _ z₀⟩⟩).trans hτ
        rcases horbℂ_mem w with hw | hw
        · have h2U := hU w
          rw [hw, h1U] at h2U
          have hact : ((orbitToSubsetAut (complexifySubgroup G) z₀
              (complexifySubgroupMulEquiv G gNeg)).1 w).1 = -z₀ := by
            ext <;> simp [hsmulℂ, hw, z₀, gNeg, hnegIso]
          exact hact.trans h2U
        · have h2U := hU w
          rw [hw, map_neg, h1U, neg_neg] at h2U
          have hact : ((orbitToSubsetAut (complexifySubgroup G) z₀
              (complexifySubgroupMulEquiv G gNeg)).1 w).1 = z₀ := by
            ext <;> simp [hsmulℂ, hw, z₀, gNeg, hnegIso]
          exact hact.trans h2U
  let conjIso : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE
  have hconj_mem : ∀ x : multiOrbitUnion G ![1, Complex.I],
      conjIso x.1 ∈ multiOrbitUnion G ![1, Complex.I] := by
    intro x
    have hx := x.2
    rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hx ⊢
    rcases hx with ⟨g, hg⟩ | ⟨g, hg⟩
    · left
      simp only [Matrix.cons_val_zero] at hg ⊢
      rcases hG_smul g 1 with hg1 | hg1
      · refine ⟨1, ?_⟩
        rw [← hg, hg1]
        simp [hsmulℝ, conjIso]
      · refine ⟨gNeg, ?_⟩
        rw [← hg, hg1]
        simp [hsmulℝ, conjIso, gNeg, hnegIso]
    · right
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hg ⊢
      rcases hG_smul g Complex.I with hgI | hgI
      · refine ⟨gNeg, ?_⟩
        rw [← hg, hgI]
        simp [hsmulℝ, conjIso, gNeg, hnegIso]
      · refine ⟨1, ?_⟩
        rw [← hg, hgI]
        simp [hsmulℝ, conjIso]
  let σ : subsetAut ℝ (multiOrbitUnion G ![1, Complex.I]) :=
    ⟨{ toFun := fun x ↦ ⟨conjIso x.1, hconj_mem x⟩
       invFun := fun x ↦ ⟨conjIso x.1, hconj_mem x⟩
       left_inv := fun x ↦ Subtype.ext (Complex.conj_conj x.1)
       right_inv := fun x ↦ Subtype.ext (Complex.conj_conj x.1) },
     ⟨conjIso, fun _ ↦ rfl⟩⟩
  refine ⟨G, inferInstance, 1, Complex.I, horb_card 1 h1_ne |>.trans hG_card.symm,
    horb_card Complex.I hI_ne |>.trans hG_card.symm, horbℂ_card.trans hG_card.symm,
    ⟨(complexifySubgroupMulEquiv G).trans (MulEquiv.ofBijective _ hbijℂ)⟩, σ, ?_⟩
  intro hmem
  rcases horbℂ_mem ⟨_, hmem⟩ with heq | heq
  · have him := congrArg Complexification.im heq
    have him' : -Complex.I = Complex.I := by simpa [σ, conjIso, z₀] using him
    exact hI_ne him'
  · have hre := congrArg Complexification.re heq
    have hre' : (1 : ℂ) = -1 := by simpa [σ, conjIso, z₀] using hre
    exact h1_ne hre'.symm

end TwoOrbitTheorem

end Papers.arxiv_2411_17434
