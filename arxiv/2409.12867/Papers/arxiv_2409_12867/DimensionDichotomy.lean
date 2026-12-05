module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import Papers.arxiv_2409_12867.ZariskiDensity
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Bases
import Mathlib.Topology.NoetherianSpace
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Dimension Dichotomy and Real-vs-Complex Dimension (`arXiv:2409.12867v1`)

This module establishes the dimension-theoretic results from Sections 1 and 2.3 of Vahagn
Aslanyan, *Complex solutions of polynomial equations on the unit circle* (`arXiv:2409.12867v1`,
CC BY 4.0):

1. **Universal torus-intersection upper bound (`realDim_unitTorus_inter_le_complexDim`)**: for any
   algebraic variety `V ⊆ ℂ^n`, `realDim (complexToReal n '' (V ∩ 𝕊₁^n)) ≤ complexDim V`.
2. **Corollary 1.4 (`corollary_1_4`, `tori.tex:246-249`)**: for any algebraic variety `V ⊆ ℂ^n`
   (empty or nonempty, irreducible or reducible) such that `V ∩ 𝕊₁^n` is Zariski dense in `V`,
   `realDim (complexToReal n '' (V ∩ 𝕊₁^n)) = complexDim V`.
3. **Complex vs real dimension (`realDim_complexToReal_eq_two_mul_complexDim`, `tori.tex:349`)**:
   for any algebraic variety `V ⊆ ℂ^n` of complex dimension `d : ℕ`, its Euclidean image in
   `ℝ^{2n}` has real dimension `2 * d`.
4. **Dominant projection characterization (`complexDim_eq_iSup_dominantProj`)** and the §2.3
   unit-circle example (`realDim_unitTorus_one_eq_one`, `not_isAlgebraicVariety_unitTorus_one`).
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry Filter MeasureTheory Metric Set Topology

/-! ### 1. Noetherianity and Irredundant Irreducible Decomposition of Affine Varieties -/

section NoetherianZariski

private lemma noetherianSpace_affineZariski_fin (n : ℕ) :
    @TopologicalSpace.NoetherianSpace (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  let φ : TopologicalSpace.Opens (Fin n → ℂ) → Ideal (MvPolynomial (Fin n) ℂ) :=
    fun U ↦ MvPolynomial.vanishingIdeal ℂ (U : Set (Fin n → ℂ))ᶜ
  have hstrict : StrictMono φ := by
    intro U₁ U₂ hlt
    have hsub : (U₂ : Set (Fin n → ℂ))ᶜ ⊆ (U₁ : Set (Fin n → ℂ))ᶜ :=
      Set.compl_subset_compl.2 hlt.le
    have hle : φ U₁ ≤ φ U₂ := MvPolynomial.vanishingIdeal_anti_mono hsub
    refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
    have hc1 : MvPolynomial.zariskiClosure ℂ (U₁ : Set (Fin n → ℂ))ᶜ = (U₁ : Set (Fin n → ℂ))ᶜ :=
      isClosed_affineZariski_iff_zariskiClosure.1 U₁.isOpen.isClosed_compl
    have hc2 : MvPolynomial.zariskiClosure ℂ (U₂ : Set (Fin n → ℂ))ᶜ = (U₂ : Set (Fin n → ℂ))ᶜ :=
      isClosed_affineZariski_iff_zariskiClosure.1 U₂.isOpen.isClosed_compl
    have hcompl_eq : (U₁ : Set (Fin n → ℂ))ᶜ = (U₂ : Set (Fin n → ℂ))ᶜ := by
      rw [← hc1, ← hc2, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply]
      exact congrArg (MvPolynomial.zeroLocus ℂ) heq
    exact SetLike.ext' (compl_injective hcompl_eq)
  exact (InvImage.wf φ (wellFounded_gt (α := Ideal (MvPolynomial (Fin n) ℂ)))).mono
    fun U₁ U₂ hgt ↦ hstrict hgt

/-- Every algebraic variety `V ⊆ ℂ^n` admits a finite irredundant decomposition into irreducible
algebraic subvarieties. -/
theorem exists_irreducible_decomposition_of_variety {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) :
    ∃ S : Set (Set (Fin n → ℂ)),
      S.Finite ∧ (∀ W ∈ S, IsAlgebraicVariety W) ∧ (∀ W ∈ S, IsIrreducibleVariety W) ∧
      IsAntichain (· ⊆ ·) S ∧ V = ⋃₀ S := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  have _ : TopologicalSpace.NoetherianSpace (Fin n → ℂ) := noetherianSpace_affineZariski_fin n
  obtain ⟨S, hSf, hSc, hSi, hSa, hV_eq⟩ :=
    TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace
      (isAlgebraicVariety_def V ▸ hV)
  exact ⟨S, hSf, fun W hW ↦ (isAlgebraicVariety_def W).symm ▸ hSc W hW,
    fun W hW ↦ (isIrreducibleVariety_def W).symm ▸ hSi W hW, hSa, hV_eq⟩

private lemma exists_mem_finset_subset_of_isIrreducible {X : Type*} [TopologicalSpace X]
    {W : Set X} (hW : IsIrreducible W) (F : Finset (Set X)) (hclosed : ∀ T ∈ F, IsClosed T)
    (hcov : W ⊆ ⋃ T ∈ F, T) : ∃ T ∈ F, W ⊆ T := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hW.nonempty
    exact False.elim (by simpa using hcov hx)
  | @insert T₀ F' hnot ih =>
    have hcl₀ : IsClosed T₀ := hclosed T₀ (Finset.mem_insert_self T₀ F')
    have hcl_rest : IsClosed (⋃ T ∈ F', T) :=
      F'.finite_toSet.isClosed_biUnion fun T hT ↦
        hclosed T (Finset.mem_insert_of_mem (Finset.mem_coe.1 hT))
    have hcov' : W ⊆ T₀ ∪ ⋃ T ∈ F', T := by
      simpa [Finset.set_biUnion_insert] using hcov
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hW.isPreirreducible)
      T₀ (⋃ T ∈ F', T) hcl₀ hcl_rest hcov' with hsub₀ | hsub_rest
    · exact ⟨T₀, Finset.mem_insert_self T₀ F', hsub₀⟩
    · obtain ⟨T, hTF', hWT⟩ := ih (fun T hT ↦ hclosed T (Finset.mem_insert_of_mem hT)) hsub_rest
      exact ⟨T, Finset.mem_insert_of_mem hTF', hWT⟩

/-- If `V = ⋃₀ S` is an irredundant decomposition of `V` into irreducible algebraic subvarieties and
`V ∩ 𝕊₁^n` is Zariski dense in `V`, then `W ∩ 𝕊₁^n` is Zariski dense in every component `W ∈ S`. -/
theorem zariskiDenseIn_components_of_antichain {n : ℕ} {V : Set (Fin n → ℂ)}
    {S : Set (Set (Fin n → ℂ))} (hSf : S.Finite)
    (hSc : ∀ W ∈ S, IsAlgebraicVariety W) (hSi : ∀ W ∈ S, IsIrreducibleVariety W)
    (hSa : IsAntichain (· ⊆ ·) S) (hV_eq : V = ⋃₀ S)
    (hd : ZariskiDenseIn (V ∩ unitTorus n) V) :
    ∀ W ∈ S, ZariskiDenseIn (W ∩ unitTorus n) W := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  intro W hWS
  rw [zariskiDenseIn_def]
  refine ⟨Set.inter_subset_left, ?_⟩
  let Z := MvPolynomial.zariskiClosure ℂ (W ∩ unitTorus n)
  have hZ_closed : IsClosed Z := by
    dsimp only [Z]
    rw [MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_zeroLocus _
  let F : Finset (Set (Fin n → ℂ)) := (hSf.sdiff (t := {W})).toFinset
  have hR_closed : IsClosed (⋃ T ∈ F, T) :=
    F.finite_toSet.isClosed_biUnion fun T hT ↦ by
      have hTS : T ∈ S \ {W} := (Set.Finite.mem_toFinset _).1 hT
      exact isAlgebraicVariety_def T ▸ hSc T hTS.1
  have hsub_ut : V ∩ unitTorus n ⊆ Z ∪ ⋃ T ∈ F, T := by
    rintro x ⟨hxV, hxT⟩
    rw [hV_eq, Set.mem_sUnion] at hxV
    obtain ⟨T, hTS, hx_mem⟩ := hxV
    by_cases hTW : T = W
    · subst hTW
      exact Or.inl ((MvPolynomial.zariskiClosure ℂ).le_closure _ ⟨hx_mem, hxT⟩)
    · exact Or.inr (Set.mem_biUnion
        (Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 ⟨hTS, hTW⟩)) hx_mem)
  have hZR_closed : IsClosed (Z ∪ ⋃ T ∈ F, T) := hZ_closed.union hR_closed
  have hcl_ZR : MvPolynomial.zariskiClosure ℂ (Z ∪ ⋃ T ∈ F, T) = Z ∪ ⋃ T ∈ F, T :=
    isClosed_affineZariski_iff_zariskiClosure.1 hZR_closed
  have hV_sub : V ⊆ Z ∪ ⋃ T ∈ F, T := by
    calc V ⊆ MvPolynomial.zariskiClosure ℂ (V ∩ unitTorus n) :=
          (zariskiDenseIn_def (V ∩ unitTorus n) V ▸ hd).2
      _ ⊆ MvPolynomial.zariskiClosure ℂ (Z ∪ ⋃ T ∈ F, T) :=
          (MvPolynomial.zariskiClosure ℂ).monotone hsub_ut
      _ = Z ∪ ⋃ T ∈ F, T := hcl_ZR
  have hW_sub : W ⊆ Z ∪ ⋃ T ∈ F, T := (hV_eq ▸ Set.subset_sUnion_of_mem hWS).trans hV_sub
  have hW_irr : IsIrreducible W := isIrreducibleVariety_def W ▸ hSi W hWS
  rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hW_irr.isPreirreducible)
    Z (⋃ T ∈ F, T) hZ_closed hR_closed hW_sub with hWZ | hWR
  · exact hWZ
  · exfalso
    obtain ⟨T, hTF, hWT⟩ := exists_mem_finset_subset_of_isIrreducible hW_irr F
      (fun T hT ↦ isAlgebraicVariety_def T ▸ hSc T (((Set.Finite.mem_toFinset _).1 hT).1)) hWR
    have hTS : T ∈ S \ {W} := (Set.Finite.mem_toFinset _).1 hTF
    exact hSa hWS hTS.1 (Ne.symm hTS.2) hWT

end NoetherianZariski

/-! ### 2. Coordinate Permutations on Affine Varieties -/

section PermTuple

private def permTuple {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ x (σ i)

@[simp]
private lemma permTuple_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    permTuple σ.symm (permTuple σ x) = x := by
  ext i; simp [permTuple]

@[simp]
private lemma permTuple_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    permTuple σ (permTuple σ.symm x) = x := by
  ext i; simp [permTuple]

private lemma permTuple_zariskiHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    IsHomeomorph (permTuple σ) := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  have hcont : ∀ τ : Equiv.Perm (Fin n), Continuous (permTuple τ) := fun τ ↦ by
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hS
    refine isClosed_affineZariski_iff.2
      ⟨Ideal.span ((MvPolynomial.rename τ) '' (I : Set (MvPolynomial (Fin n) ℂ))), ?_⟩
    ext x
    rw [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff,
      Ideal.span]
    constructor
    · intro hx p hp
      have h := hx (MvPolynomial.rename τ p) (Submodule.subset_span ⟨p, hp, rfl⟩)
      change MvPolynomial.eval (fun i ↦ x (τ i)) p = 0
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, Function.comp_def] using h
    · intro hx p hp
      refine Submodule.span_induction (p := fun p _ ↦ MvPolynomial.aeval x p = 0) ?_
        (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
      rintro _ ⟨q, hq, rfl⟩
      have h := hx q hq
      change MvPolynomial.eval x (MvPolynomial.rename τ q) = 0
      rw [MvPolynomial.eval_rename, Function.comp_def]
      rw [MvPolynomial.aeval_def] at h
      exact h
  let h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) :=
    { toFun := permTuple σ
      invFun := permTuple σ.symm
      left_inv := permTuple_symm_apply σ
      right_inv := permTuple_apply_symm σ
      continuous_toFun := hcont σ
      continuous_invFun := hcont σ.symm }
  exact h.isHomeomorph

private lemma exists_perm_extending_inj {n d : ℕ} (hd : d ≤ n) {κ : Fin d → Fin n}
    (hκ : Function.Injective κ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin d, σ (Fin.castLE hd i) = κ i := by
  classical
  let e₁ : Fin d ≃ {j : Fin n // j.1 < d} :=
    { toFun := fun i ↦ ⟨Fin.castLE hd i, i.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e₂ : Fin d ≃ {j : Fin n // j ∈ Set.range κ} := Equiv.ofInjective κ hκ
  let e : {j : Fin n // j.1 < d} ≃ {j : Fin n // j ∈ Set.range κ} := e₁.symm.trans e₂
  refine ⟨Equiv.extendSubtype e, fun i ↦ ?_⟩
  have hmem : (Fin.castLE hd i).1 < d := i.2
  rw [Equiv.extendSubtype_apply_of_mem e (Fin.castLE hd i) hmem]
  rfl

private lemma zariskiClosure_image_permTuple {n : ℕ} (σ : Equiv.Perm (Fin n))
    (S : Set (Fin n → ℂ)) :
    MvPolynomial.zariskiClosure ℂ (permTuple σ '' S) =
      permTuple σ '' MvPolynomial.zariskiClosure ℂ S := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  rw [← closure_affineZariski_eq_zariskiClosure, ← closure_affineZariski_eq_zariskiClosure]
  exact ((permTuple_zariskiHomeomorph σ).homeomorph.image_closure S).symm

end PermTuple

/-! ### 3. Measure-Zero Upper Bounds and Lower Bounds on `realDim` -/

section DimensionBounds

private lemma complexDim_eq_bot_iff_empty {n : ℕ} {V : Set (Fin n → ℂ)} :
    complexDim V = ⊥ ↔ V = ∅ := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  have _ : T1Space (Fin n → ℂ) := t1Space_affineZariski
  constructor
  · intro hbot
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
    let C₀ : TopologicalSpace.IrreducibleCloseds {y // y ∈ V} :=
      ⟨{⟨x, hx⟩}, isIrreducible_singleton, isClosed_singleton⟩
    have hge : (0 : WithBot ℕ∞) ≤ complexDim V := by
      rw [complexDim_def, topologicalKrullDim]
      exact Order.le_krullDim_iff.2 ⟨⟨0, ![C₀], fun i ↦ i.elim0⟩, rfl⟩
    rw [hbot] at hge
    exact not_le_of_gt (WithBot.bot_lt_coe 0) hge
  · rintro rfl
    have _ : IsEmpty {y // y ∈ (∅ : Set (Fin n → ℂ))} := ⟨fun y ↦ y.2⟩
    have _ : IsEmpty (TopologicalSpace.IrreducibleCloseds {y // y ∈ (∅ : Set (Fin n → ℂ))}) :=
      ⟨fun C ↦ let ⟨y, _⟩ := C.isIrreducible.nonempty; IsEmpty.false y⟩
    rw [complexDim_def, topologicalKrullDim]
    exact Order.krullDim_eq_bot

private lemma complexDim_le_ambient {n : ℕ} (V : Set (Fin n → ℂ)) :
    complexDim V ≤ (n : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  have hmono : @topologicalKrullDim {x // x ∈ V} _ ≤
      @topologicalKrullDim {x // x ∈ (Set.univ : Set (Fin n → ℂ))} _ :=
    topologicalKrullDim_subspace_mono (Set.subset_univ V)
  have huniv : @topologicalKrullDim {x // x ∈ (Set.univ : Set (Fin n → ℂ))} _ =
      (n : WithBot ℕ∞) := by
    rw [(Homeomorph.Set.univ (Fin n → ℂ)).isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_affineZariski_eq]
    simp
  exact (complexDim_def V ▸ hmono).trans_eq huniv

private lemma exists_nat_eq_complexDim_of_nonempty {n : ℕ} {V : Set (Fin n → ℂ)}
    (hne : V.Nonempty) :
    ∃ d : ℕ, d ≤ n ∧ complexDim V = (d : WithBot ℕ∞) := by
  have hnbot : complexDim V ≠ ⊥ := mt complexDim_eq_bot_iff_empty.1 hne.ne_empty
  have hle : complexDim V ≤ (n : WithBot ℕ∞) := complexDim_le_ambient V
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hnbot
  rw [← ha] at hle
  have hatop : a ≠ ⊤ := by
    rintro rfl
    exact not_lt_of_ge hle (WithBot.coe_lt_coe.2 (ENat.natCast_lt_top n))
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 hatop
  rw [← hd] at hle
  have hdn : d ≤ n := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hle)
  exact ⟨d, hdn, by rw [← ha, ← hd]; rfl⟩

private lemma isOpen_zariskiCompl_euclidean {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW : @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W) :
    IsOpen Wᶜ := by
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hW
  have heq : MvPolynomial.zeroLocus ℂ I =
      ⋂ p ∈ I, {z : Fin d → ℂ | MvPolynomial.eval z p = 0} := by
    ext z
    simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_def]
  rw [heq, isOpen_compl_iff]
  exact isClosed_biInter fun p _ ↦ isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

private lemma complexDim_inter_preimage_lt {n d : ℕ} {V : Set (Fin n → ℂ)} {κ : Fin d → Fin n}
    {W : Set (Fin d → ℂ)} (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) (hdom : IsDominantProj V κ)
    (hW_closed : @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W)
    (hW_dim : complexDim W < (d : WithBot ℕ∞)) :
    IsAlgebraicVariety (V ∩ coordProj κ ⁻¹' W) ∧
      complexDim (V ∩ coordProj κ ⁻¹' W) < (d : WithBot ℕ∞) := by
  let V_bad := V ∩ coordProj κ ⁻¹' W
  obtain ⟨J, rfl⟩ := isClosed_affineZariski_iff.1 hW_closed
  have hpre_eq : coordProj κ ⁻¹' MvPolynomial.zeroLocus ℂ J =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span ((MvPolynomial.rename κ) '' (J : Set (MvPolynomial (Fin d) ℂ)))) := by
    ext x
    rw [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff,
      Ideal.span]
    constructor
    · intro hx p hp
      refine Submodule.span_induction (p := fun p _ ↦ MvPolynomial.aeval x p = 0) ?_
        (map_zero _) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
      rintro _ ⟨q, hq, rfl⟩
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, coordProj_def,
        Function.comp_def] using hx q hq
    · intro hx q hq
      have h := hx (MvPolynomial.rename κ q) (Submodule.subset_span ⟨q, hq, rfl⟩)
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, coordProj_def,
        Function.comp_def] using h
  have hbad_closed : IsAlgebraicVariety V_bad := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    rw [isAlgebraicVariety_def]
    exact (isAlgebraicVariety_def V ▸ hV_closed).inter
      (hpre_eq ▸ isClosed_affineZariski_zeroLocus _)
  refine ⟨hbad_closed, ?_⟩
  by_cases hemp : V_bad = ∅
  · rw [show V ∩ coordProj κ ⁻¹' MvPolynomial.zeroLocus ℂ J = ∅ from hemp,
      complexDim_eq_bot_iff_empty.2 rfl]
    exact WithBot.bot_lt_coe (d : ℕ∞)
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hemp
    have hW_ne_univ : MvPolynomial.zeroLocus ℂ J ≠ Set.univ := by
      intro hu
      have hdim_u : complexDim (Set.univ : Set (Fin d → ℂ)) = (d : WithBot ℕ∞) := by
        let _ : TopologicalSpace (Fin d → ℂ) := affineZariskiTopology ℂ (Fin d)
        rw [complexDim_def, (Homeomorph.Set.univ (Fin d → ℂ)).isHomeomorph.topologicalKrullDim_eq,
          topologicalKrullDim_affineZariski_eq]
        simp
      rw [hu, hdim_u] at hW_dim
      exact lt_irrefl _ hW_dim
    have hvan_ne : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) ≠ ⊥ := by
      intro hbot
      apply hW_ne_univ
      rw [← isClosed_affineZariski_iff_zariskiClosure.1 (isClosed_affineZariski_zeroLocus J),
        MvPolynomial.zariskiClosure_apply, hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
    obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvan_ne
    have hdom' : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (κ i)) '' V) = Set.univ := by
      simpa [isDominantProj_def, coordProj_def] using hdom
    have hinj : Function.Injective (affineProjPullback V κ) :=
      affineProjPullback_injective_iff.2 hdom'
    have hq_not_V : MvPolynomial.rename κ q ∉ MvPolynomial.vanishingIdeal ℂ V := by
      intro hmem
      have h0 : affineProjPullback V κ q = 0 := by
        rw [affineProjPullback_def, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hmem
      exact hq_ne (hinj (h0.trans (map_zero _).symm))
    have hq_in_bad : MvPolynomial.rename κ q ∈ MvPolynomial.vanishingIdeal ℂ V_bad := by
      rintro x ⟨_, hxW⟩
      have hqx := hq_mem (coordProj κ x) hxW
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, coordProj_def,
        Function.comp_def] using hqx
    let I_V := MvPolynomial.vanishingIdeal ℂ V
    let I_bad := MvPolynomial.vanishingIdeal ℂ V_bad
    have hI_prime : I_V.IsPrime :=
      isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
        (isIrreducibleVariety_def V ▸ hV_irr)
    have hlt_ideal : I_V < I_bad :=
      lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono Set.inter_subset_left)
        fun heq ↦ hq_not_V (by change MvPolynomial.rename κ q ∈ I_V; rw [heq]; exact hq_in_bad)
    have hI_bad_ne_top : I_bad ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ I_bad := htop ▸ Submodule.mem_top
      simpa using h1 x₀ hx₀
    have hring_le := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt_ideal
    have hring_V : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I_V) = (d : WithBot ℕ∞) := by
      rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient
        (isAlgebraicVariety_def V ▸ hV_closed), ← complexDim_def, hV_dim]
    have hring_bad : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I_bad) = complexDim V_bad := by
      rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient
        (isAlgebraicVariety_def V_bad ▸ hbad_closed), ← complexDim_def]
    rw [hring_V, hring_bad] at hring_le
    obtain ⟨m, _, hm⟩ := exists_nat_eq_complexDim_of_nonempty ⟨x₀, hx₀⟩
    rw [hm] at hring_le ⊢
    have hmlt : m + 1 ≤ d := by exact_mod_cast hring_le
    exact_mod_cast (by omega : m < d)

private noncomputable def complexToRealCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin (2 * n) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if i.1 % 2 = 0 then
      Complex.reCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ)
          ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩)
    else
      Complex.imCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ)
          ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩)

private lemma coe_complexToRealCLM (n : ℕ) :
    (complexToRealCLM n : (Fin n → ℂ) → (Fin (2 * n) → ℝ)) = complexToReal n := by
  ext z i
  simp only [complexToRealCLM, ContinuousLinearMap.pi_apply]
  let k : Fin n := ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
  by_cases h : i.1 % 2 = 0
  · have hi : i = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ite_eq_left h]
    conv_rhs => rw [hi, complexToReal_even z k]
    rfl
  · have hi : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ite_eq_right h]
    conv_rhs => rw [hi, complexToReal_odd z k]
    rfl

private lemma volume_proj_unitTorus_eq_zero_of_complexDim_le {n : ℕ} :
    ∀ (d : ℕ) {V : Set (Fin n → ℂ)},
      IsAlgebraicVariety V → complexDim V ≤ (d : WithBot ℕ∞) →
      ∀ {k : ℕ}, d < k → ∀ (ι : Fin k → Fin (2 * n)),
        MeasureTheory.volume
          ((fun x i ↦ x (ι i)) '' (complexToReal n '' (V ∩ unitTorus n))) = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V hV_closed hV_le k hdk ι
    obtain ⟨S, hSf, hSc, hSi, _, hV_eq⟩ := exists_irreducible_decomposition_of_variety hV_closed
    let projR : (Fin n → ℂ) → (Fin k → ℝ) :=
      fun z i ↦ complexToReal n z (ι i)
    have hprojR_diff : Differentiable ℝ projR := by
      have heq : projR = ((ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) (ι i)).comp
          (complexToRealCLM n)) := by
        ext z i
        simp [projR, ← coe_complexToRealCLM]
      rw [heq]
      exact ContinuousLinearMap.differentiable _
    have hcomp_eq : (fun x i ↦ x (ι i)) '' (complexToReal n '' (V ∩ unitTorus n)) =
        ⋃ W ∈ S, projR '' (W ∩ unitTorus n) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iUnion, exists_exists_and_eq_and]
      constructor
      · rintro ⟨z, ⟨hzV, hzT⟩, rfl⟩
        rw [hV_eq, Set.mem_sUnion] at hzV
        obtain ⟨W, hWS, hzW⟩ := hzV
        exact ⟨W, hWS, z, ⟨hzW, hzT⟩, rfl⟩
      · rintro ⟨W, hWS, z, ⟨hzW, hzT⟩, rfl⟩
        exact ⟨z, ⟨hV_eq ▸ Set.mem_sUnion_of_mem hzW hWS, hzT⟩, rfl⟩
    rw [hcomp_eq]
    refine (MeasureTheory.measure_biUnion_null_iff hSf.countable).2 fun W hWS ↦ ?_
    have hW_cl : IsAlgebraicVariety W := hSc W hWS
    have hW_irr : IsIrreducibleVariety W := hSi W hWS
    have hW_sub : W ⊆ V := hV_eq ▸ Set.subset_sUnion_of_mem hWS
    have hW_le : complexDim W ≤ (d : WithBot ℕ∞) := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      exact (complexDim_def W ▸ complexDim_def V ▸
        topologicalKrullDim_subspace_mono hW_sub).trans hV_le
    obtain ⟨d', _, hd'_eq⟩ :=
      exists_nat_eq_complexDim_of_nonempty
        (@IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
          (isIrreducibleVariety_def W ▸ hW_irr))
    have hd'd : d' ≤ d := by
      have h := hW_le; rw [hd'_eq] at h
      exact ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h)
    obtain ⟨κ, _, hdom_raw⟩ := exists_injective_zariskiClosure_image_proj_eq_univ
      (isAlgebraicVariety_def W ▸ hW_cl) (isIrreducibleVariety_def W ▸ hW_irr)
      (complexDim_def W ▸ hd'_eq)
    have hdom : IsDominantProj W κ := by
      simpa [isDominantProj_def, coordProj_def] using hdom_raw
    obtain ⟨Z_br, hZ_cl, hZ_dim, hbr⟩ := fact_algMaps hW_cl hW_irr hd'_eq hdom
    let W_bad := W ∩ coordProj κ ⁻¹' Z_br
    let W_good := {x ∈ W | coordProj κ x ∈ Z_brᶜ}
    have hsplit : W ∩ unitTorus n ⊆ (W_bad ∩ unitTorus n) ∪ (W_good ∩ unitTorus n) := by
      rintro x ⟨hxW, hxT⟩
      by_cases hxZ : coordProj κ x ∈ Z_br
      · exact Or.inl ⟨⟨hxW, hxZ⟩, hxT⟩
      · exact Or.inr ⟨⟨hxW, hxZ⟩, hxT⟩
    refine measure_mono_null (Set.image_mono hsplit) ?_
    rw [Set.image_union]
    refine measure_union_null ?_ ?_
    · obtain ⟨hbad_cl, hbad_lt⟩ :=
        complexDim_inter_preimage_lt hW_cl hW_irr hd'_eq hdom hZ_cl hZ_dim
      by_cases hbad_emp : W_bad = ∅
      · simp [hbad_emp]
      · obtain ⟨m, _, hm_eq⟩ :=
          exists_nat_eq_complexDim_of_nonempty (Set.nonempty_iff_ne_empty.2 hbad_emp)
        rw [hm_eq] at hbad_lt
        have hmd' : m < d' := by exact_mod_cast hbad_lt
        have hmd : m < d := lt_of_lt_of_le hmd' hd'd
        have h0 := ih m hmd hbad_cl (by rw [hm_eq]) (lt_trans hmd hdk) ι
        simpa [projR, Set.image_image] using h0
    · let Ω : Set (Fin d' → ℂ) := Z_brᶜ
      have hΩ_open : IsOpen Ω := isOpen_zariskiCompl_euclidean hZ_cl
      let rad : Ω → ℝ := fun z ↦ Classical.choose (Metric.isOpen_iff.1 hΩ_open z.1 z.2)
      have hrad : ∀ z : Ω, 0 < rad z ∧ Metric.ball z.1 (rad z) ⊆ Ω :=
        fun z ↦ Classical.choose_spec (Metric.isOpen_iff.1 hΩ_open z.1 z.2)
      have hcov_Ω : (⋃ z : Ω, Metric.ball z.1 (rad z)) = Z_brᶜ := by
        ext y
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨z, hz⟩ ↦ (hrad z).2 hz,
          fun hy ↦ ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad ⟨y, hy⟩).1⟩⟩
      obtain ⟨T, hTc, hT_eq⟩ :=
        TopologicalSpace.isOpen_iUnion_countable (fun z : Ω ↦ Metric.ball z.1 (rad z))
          (fun _ ↦ Metric.isOpen_ball)
      have hT_cov : Z_brᶜ = ⋃ z ∈ T, Metric.ball z.1 (rad z) := hcov_Ω.symm.trans hT_eq.symm
      have hgood_sub : W_good ∩ unitTorus n ⊆
          ⋃ z ∈ T, {x ∈ W ∩ unitTorus n | coordProj κ x ∈ Metric.ball z.1 (rad z)} := by
        rintro x ⟨⟨hxW, hxZ⟩, hxT⟩
        rw [hT_cov, Set.mem_iUnion₂] at hxZ
        obtain ⟨z, hzT, hxb⟩ := hxZ
        exact Set.mem_iUnion₂.2 ⟨z, hzT, ⟨hxW, hxT⟩, hxb⟩
      refine measure_mono_null (Set.image_mono hgood_sub) ?_
      rw [Set.image_iUnion₂]
      refine (MeasureTheory.measure_biUnion_null_iff hTc).2 fun z _ ↦ ?_
      let B := Metric.ball z.1 (rad z)
      have hB_sc : SimplyConnectedSpace B :=
        ((convex_ball z.1 (rad z)).isSimplyConnected
          ⟨z.1, Metric.mem_ball_self (hrad z).1⟩).simplyConnectedSpace
      have hB_disj : Disjoint B Z_br := Set.disjoint_left.2 fun y hyB hyZ ↦ (hrad z).2 hyB hyZ
      obtain ⟨G, hG_an, -, -, hG_fib⟩ := hbr B Metric.isOpen_ball hB_sc hB_disj
      let expMap : (Fin d' → ℝ) → (Fin d' → ℂ) :=
        fun θ i ↦ Complex.exp ((θ i : ℂ) * Complex.I)
      have hexp_surj : ∀ w ∈ unitTorus d', ∃ θ : Fin d' → ℝ, expMap θ = w := by
        intro w hw
        refine ⟨fun i ↦ Complex.arg (w i), funext fun i ↦ ?_⟩
        have hnorm : ‖w i‖ = 1 := mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hw) i)
        have hid := Complex.norm_mul_exp_arg_mul_I (w i)
        rw [hnorm, Complex.ofReal_one, one_mul] at hid
        exact hid
      have hexp_diff : Differentiable ℝ expMap :=
        differentiable_pi.2 fun i ↦ Complex.differentiable_exp.comp
          ((Complex.ofRealCLM.differentiable.comp (differentiable_apply i)).mul_const Complex.I)
      let U_θ : Set (Fin d' → ℝ) := expMap ⁻¹' B
      have hball_sub : {x ∈ W ∩ unitTorus n | coordProj κ x ∈ B} ⊆
          ⋃ j : Fin (projDegree W κ), (fun θ ↦ G j (expMap θ)) '' U_θ := by
        rintro x ⟨⟨hxW, hxT⟩, hxB⟩
        have hproj_T : coordProj κ x ∈ unitTorus d' :=
          mem_unitTorus_iff.2 fun i ↦ by
            rw [coordProj_apply]; exact (mem_unitTorus_iff.1 hxT) (κ i)
        obtain ⟨θ, hθ⟩ := hexp_surj (coordProj κ x) hproj_T
        have hθB : θ ∈ U_θ := by change expMap θ ∈ B; rwa [hθ]
        obtain ⟨j, hj⟩ := (hG_fib (expMap θ) hθB x).1 ⟨hxW, hθ.symm⟩
        exact Set.mem_iUnion.2 ⟨j, θ, hθB, hj⟩
      refine measure_mono_null (Set.image_mono hball_sub) ?_
      rw [Set.image_iUnion]
      refine measure_iUnion_null fun j ↦ ?_
      rw [← Set.image_comp]
      have hcomp_diff : DifferentiableOn ℝ (projR ∘ fun θ ↦ G j (expMap θ)) U_θ := by
        have hGj_diff : DifferentiableOn ℝ (G j) B :=
          (hG_an j).differentiableOn.restrictScalars ℝ
        exact hprojR_diff.differentiableOn.comp
          (hGj_diff.comp hexp_diff.differentiableOn fun _ h ↦ h) (fun _ _ ↦ Set.mem_univ _)
      have hfinrank : Module.finrank ℝ (Fin d' → ℝ) < Module.finrank ℝ (Fin k → ℝ) := by
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        omega
      exact hcomp_diff.addHaar_image_eq_zero_of_finrank_lt_finrank MeasureTheory.volume hfinrank

private lemma volume_proj_variety_eq_zero_of_complexDim_le {n : ℕ} :
    ∀ (d : ℕ) {V : Set (Fin n → ℂ)},
      IsAlgebraicVariety V → complexDim V ≤ (d : WithBot ℕ∞) →
      ∀ {k : ℕ}, 2 * d < k → ∀ (ι : Fin k → Fin (2 * n)),
        MeasureTheory.volume ((fun x i ↦ x (ι i)) '' (complexToReal n '' V)) = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    classical
    intro V hV_closed hV_le k hdk ι
    obtain ⟨S, hSf, hSc, hSi, _, hV_eq⟩ := exists_irreducible_decomposition_of_variety hV_closed
    let projR : (Fin n → ℂ) → (Fin k → ℝ) := fun z i ↦ complexToReal n z (ι i)
    have hprojR_diff : Differentiable ℝ projR := by
      have heq : projR = ((ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) (ι i)).comp
          (complexToRealCLM n)) := by
        ext z i
        simp [projR, ← coe_complexToRealCLM]
      rw [heq]
      exact ContinuousLinearMap.differentiable _
    have hcomp_eq : (fun x i ↦ x (ι i)) '' (complexToReal n '' V) =
        ⋃ W ∈ S, projR '' W := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, exists_exists_and_eq_and]
      constructor
      · rintro ⟨z, hzV, rfl⟩
        rw [hV_eq, Set.mem_sUnion] at hzV
        obtain ⟨W, hWS, hzW⟩ := hzV
        exact ⟨W, hWS, z, hzW, rfl⟩
      · rintro ⟨W, hWS, z, hzW, rfl⟩
        exact ⟨z, hV_eq ▸ Set.mem_sUnion_of_mem hzW hWS, rfl⟩
    rw [hcomp_eq]
    refine (MeasureTheory.measure_biUnion_null_iff hSf.countable).2 fun W hWS ↦ ?_
    have hW_cl : IsAlgebraicVariety W := hSc W hWS
    have hW_irr : IsIrreducibleVariety W := hSi W hWS
    have hW_sub : W ⊆ V := hV_eq ▸ Set.subset_sUnion_of_mem hWS
    have hW_le : complexDim W ≤ (d : WithBot ℕ∞) := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      exact (complexDim_def W ▸ complexDim_def V ▸
        topologicalKrullDim_subspace_mono hW_sub).trans hV_le
    obtain ⟨d', _, hd'_eq⟩ :=
      exists_nat_eq_complexDim_of_nonempty
        (@IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
          (isIrreducibleVariety_def W ▸ hW_irr))
    have hd'd : d' ≤ d := by
      have h := hW_le; rw [hd'_eq] at h
      exact ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h)
    obtain ⟨κ, _, hdom_raw⟩ := exists_injective_zariskiClosure_image_proj_eq_univ
      (isAlgebraicVariety_def W ▸ hW_cl) (isIrreducibleVariety_def W ▸ hW_irr)
      (complexDim_def W ▸ hd'_eq)
    have hdom : IsDominantProj W κ := by
      simpa [isDominantProj_def, coordProj_def] using hdom_raw
    obtain ⟨Z_br, hZ_cl, hZ_dim, hbr⟩ := fact_algMaps hW_cl hW_irr hd'_eq hdom
    let W_bad := W ∩ coordProj κ ⁻¹' Z_br
    let W_good := {x ∈ W | coordProj κ x ∈ Z_brᶜ}
    have hsplit : W ⊆ W_bad ∪ W_good := fun x hxW ↦
      if hxZ : coordProj κ x ∈ Z_br then Or.inl ⟨hxW, hxZ⟩ else Or.inr ⟨hxW, hxZ⟩
    refine measure_mono_null (Set.image_mono hsplit) ?_
    rw [Set.image_union]
    refine measure_union_null ?_ ?_
    · obtain ⟨hbad_cl, hbad_lt⟩ :=
        complexDim_inter_preimage_lt hW_cl hW_irr hd'_eq hdom hZ_cl hZ_dim
      by_cases hbad_emp : W_bad = ∅
      · simp [hbad_emp]
      · obtain ⟨m, _, hm_eq⟩ :=
          exists_nat_eq_complexDim_of_nonempty (Set.nonempty_iff_ne_empty.2 hbad_emp)
        rw [hm_eq] at hbad_lt
        have hmd' : m < d' := by exact_mod_cast hbad_lt
        have hmd : m < d := lt_of_lt_of_le hmd' hd'd
        have h0 := ih m hmd hbad_cl (by rw [hm_eq]) (by omega) ι
        simpa [projR, Set.image_image] using h0
    · let Ω : Set (Fin d' → ℂ) := Z_brᶜ
      have hΩ_open : IsOpen Ω := isOpen_zariskiCompl_euclidean hZ_cl
      let rad : Ω → ℝ := fun z ↦ Classical.choose (Metric.isOpen_iff.1 hΩ_open z.1 z.2)
      have hrad : ∀ z : Ω, 0 < rad z ∧ Metric.ball z.1 (rad z) ⊆ Ω :=
        fun z ↦ Classical.choose_spec (Metric.isOpen_iff.1 hΩ_open z.1 z.2)
      have hcov_Ω : (⋃ z : Ω, Metric.ball z.1 (rad z)) = Z_brᶜ := by
        ext y
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨z, hz⟩ ↦ (hrad z).2 hz,
          fun hy ↦ ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad ⟨y, hy⟩).1⟩⟩
      obtain ⟨T, hTc, hT_eq⟩ :=
        TopologicalSpace.isOpen_iUnion_countable (fun z : Ω ↦ Metric.ball z.1 (rad z))
          (fun _ ↦ Metric.isOpen_ball)
      have hT_cov : Z_brᶜ = ⋃ z ∈ T, Metric.ball z.1 (rad z) := hcov_Ω.symm.trans hT_eq.symm
      have hgood_sub : W_good ⊆ ⋃ z ∈ T, {x ∈ W | coordProj κ x ∈ Metric.ball z.1 (rad z)} := by
        rintro x ⟨hxW, hxZ⟩
        rw [hT_cov, Set.mem_iUnion₂] at hxZ
        obtain ⟨z, hzT, hxb⟩ := hxZ
        exact Set.mem_iUnion₂.2 ⟨z, hzT, hxW, hxb⟩
      refine measure_mono_null (Set.image_mono hgood_sub) ?_
      rw [Set.image_iUnion₂]
      refine (MeasureTheory.measure_biUnion_null_iff hTc).2 fun z _ ↦ ?_
      let B := Metric.ball z.1 (rad z)
      have hB_sc : SimplyConnectedSpace B :=
        ((convex_ball z.1 (rad z)).isSimplyConnected
          ⟨z.1, Metric.mem_ball_self (hrad z).1⟩).simplyConnectedSpace
      have hB_disj : Disjoint B Z_br := Set.disjoint_left.2 fun y hyB hyZ ↦ (hrad z).2 hyB hyZ
      obtain ⟨G, hG_an, -, -, hG_fib⟩ := hbr B Metric.isOpen_ball hB_sc hB_disj
      let realToC : (Fin (2 * d') → ℝ) →L[ℝ] (Fin d' → ℂ) :=
        ContinuousLinearMap.pi fun i ↦
          (Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * d') ↦ ℝ)
              ⟨2 * i.1, by omega⟩)) +
          ((ContinuousLinearMap.smulRight
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * d') ↦ ℝ)
                ⟨2 * i.1 + 1, by omega⟩) Complex.I))
      have hcoe_r2c : (realToC : (Fin (2 * d') → ℝ) → (Fin d' → ℂ)) = (complexToReal d').symm := by
        ext u : 1
        apply (complexToReal d').injective
        ext j
        rw [(complexToReal d').apply_symm_apply]
        let k : Fin d' := ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩
        by_cases hj : j.1 % 2 = 0
        · have hj_eq : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj_eq, complexToReal_even]
          simp [realToC]
        · have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj_eq, complexToReal_odd]
          simp [realToC]
      let U_R : Set (Fin (2 * d') → ℝ) := realToC ⁻¹' B
      have hball_sub : {x ∈ W | coordProj κ x ∈ B} ⊆
          ⋃ j : Fin (projDegree W κ), (fun u ↦ G j (realToC u)) '' U_R := by
        rintro x ⟨hxW, hxB⟩
        let u := complexToReal d' (coordProj κ x)
        have hu : realToC u = coordProj κ x := by
          rw [hcoe_r2c]
          exact (complexToReal d').left_inv _
        have huB : u ∈ U_R := by change realToC u ∈ B; rwa [hu]
        obtain ⟨j, hj⟩ := (hG_fib (realToC u) huB x).1 ⟨hxW, hu.symm⟩
        exact Set.mem_iUnion.2 ⟨j, u, huB, hj⟩
      refine measure_mono_null (Set.image_mono hball_sub) ?_
      rw [Set.image_iUnion]
      refine measure_iUnion_null fun j ↦ ?_
      rw [← Set.image_comp]
      have hcomp_diff : DifferentiableOn ℝ (projR ∘ fun u ↦ G j (realToC u)) U_R := by
        have hGj_diff : DifferentiableOn ℝ (G j) B :=
          (hG_an j).differentiableOn.restrictScalars ℝ
        exact hprojR_diff.differentiableOn.comp
          (hGj_diff.comp realToC.differentiable.differentiableOn fun _ h ↦ h)
          (fun _ _ ↦ Set.mem_univ _)
      have hfinrank : Module.finrank ℝ (Fin (2 * d') → ℝ) < Module.finrank ℝ (Fin k → ℝ) := by
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        omega
      exact hcomp_diff.addHaar_image_eq_zero_of_finrank_lt_finrank MeasureTheory.volume hfinrank

/-- Universal upper bound on the real dimension of `V ∩ 𝕊₁^n`: for any algebraic variety
`V ⊆ ℂ^n`, the real dimension of `complexToReal n '' (V ∩ unitTorus n)` is bounded above by the
complex dimension of `V`. -/
theorem realDim_unitTorus_inter_le_complexDim {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) :
    realDim (complexToReal n '' (V ∩ unitTorus n)) ≤ complexDim V := by
  by_cases hemp : V = ∅
  · subst hemp
    simp [realDim_empty, complexDim_eq_bot_iff_empty.2 rfl]
  · obtain ⟨d, _, hd⟩ := exists_nat_eq_complexDim_of_nonempty (Set.nonempty_iff_ne_empty.2 hemp)
    rw [hd]
    refine realDim_le_of_forall_empty fun k _ hdk κ ↦ ?_
    by_contra hne
    have hpos := isOpen_interior.measure_pos MeasureTheory.volume (Set.nonempty_iff_ne_empty.2 hne)
    have h0 := volume_proj_unitTorus_eq_zero_of_complexDim_le d hV (by rw [hd]) hdk κ
    exact lt_irrefl (0 : ENNReal) (hpos.trans_le ((measure_mono interior_subset).trans h0.le))

private lemma le_realDim_unitTorus_of_irreducible_dense {n d : ℕ} {V : Set (Fin n → ℂ)}
    (hV_cl : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdense : ZariskiDenseIn (V ∩ unitTorus n) V) :
    (d : WithBot ℕ∞) ≤ realDim (complexToReal n '' (V ∩ unitTorus n)) := by
  have hdn : d ≤ n := by
    have h := complexDim_le_ambient V; rw [hV_dim] at h
    exact ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h)
  obtain ⟨κ, hκ_inj, hdom_raw⟩ := exists_injective_zariskiClosure_image_proj_eq_univ
    (isAlgebraicVariety_def V ▸ hV_cl) (isIrreducibleVariety_def V ▸ hV_irr)
    (complexDim_def V ▸ hV_dim)
  obtain ⟨σ, hσ_κ⟩ := exists_perm_extending_inj hdn hκ_inj
  let V' : Set (Fin n → ℂ) := permTuple σ '' V
  have hzar_homeo := permTuple_zariskiHomeomorph σ
  have hzar_symm := permTuple_zariskiHomeomorph σ.symm
  have hV'_cl : IsAlgebraicVariety V' := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    rw [isAlgebraicVariety_def]
    exact hzar_homeo.isClosedMap V (isAlgebraicVariety_def V ▸ hV_cl)
  have hV'_irr : IsIrreducibleVariety V' := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    rw [isIrreducibleVariety_def]
    exact (isIrreducibleVariety_def V ▸ hV_irr).image _ hzar_homeo.continuous.continuousOn
  have hV'_dim : complexDim V' = (d : WithBot ℕ∞) := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    let e : {x // x ∈ V} ≃ₜ {y // y ∈ V'} :=
      { toFun := fun x ↦ ⟨permTuple σ x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨permTuple σ.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2; rw [← hxy, permTuple_symm_apply]; exact hx⟩
        left_inv := fun x ↦ Subtype.ext (permTuple_symm_apply σ x.1)
        right_inv := fun y ↦ Subtype.ext (permTuple_apply_symm σ y.1)
        continuous_toFun := (hzar_homeo.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ ⟨x.1, x.2, rfl⟩
        continuous_invFun := (hzar_symm.continuous.comp continuous_subtype_val).subtype_mk
          fun y ↦ by
            dsimp only [Function.comp_apply]
            obtain ⟨x, hx, hxy⟩ := y.2
            rw [← hxy, permTuple_symm_apply]
            exact hx }
    rw [complexDim_def, ← e.isHomeomorph.topologicalKrullDim_eq, ← complexDim_def, hV_dim]
  have hdom' : IsDominantProj V' (Fin.castLE hdn) := by
    rw [isDominantProj_def]
    have himg : coordProj (Fin.castLE hdn) '' V' = (fun x i ↦ x (κ i)) '' V := by
      ext z
      simp only [V', Set.mem_image, exists_exists_and_eq_and]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      constructor
      · intro h; ext i; have hi := congrFun h i
        simpa [coordProj_apply, permTuple, hσ_κ i] using hi
      · intro h; ext i; have hi := congrFun h i
        simpa [coordProj_apply, permTuple, hσ_κ i] using hi
    rw [himg, hdom_raw]
  have hV'_ut : V' ∩ unitTorus n = permTuple σ '' (V ∩ unitTorus n) := by
    ext y
    simp only [V', Set.mem_inter_iff, Set.mem_image, mem_unitTorus_iff]
    constructor
    · rintro ⟨⟨x, hxV, rfl⟩, hyT⟩
      refine ⟨x, ⟨hxV, fun j ↦ ?_⟩, rfl⟩
      have h := hyT (σ.symm j)
      simpa [permTuple] using h
    · rintro ⟨x, ⟨hxV, hxT⟩, rfl⟩
      exact ⟨⟨x, hxV, rfl⟩, fun j ↦ hxT (σ j)⟩
  have hdense' : ZariskiDenseIn (V' ∩ unitTorus n) V' := by
    rw [zariskiDenseIn_def, hV'_ut, zariskiClosure_image_permTuple]
    exact ⟨Set.image_mono Set.inter_subset_left,
      Set.image_mono (zariskiDenseIn_def (V ∩ unitTorus n) V ▸ hdense).2⟩
  obtain ⟨U, F, hU_open, _, ⟨u₀, hu₀U, hu₀T⟩, _, hF_graph, hF_eq⟩ :=
    (theorem_1_3_star hdn hV'_cl hV'_irr hV'_dim hdom').1 hdense'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU_open u₀ hu₀U
  -- Construct local coordinate arc lifts around each `u₀ i ∈ unitCircle`.
  have harc (i : Fin d) :
      ∃ (b : Bool) (c₀ ε : ℝ) (lift : ℝ → ℂ),
        0 < ε ∧
        (∀ t, |t - c₀| < ε → lift t ∈ unitCircle ∧ ‖lift t - u₀ i‖ < r ∧
          (if b then (lift t).re else (lift t).im) = t) := by
    have hu_mem : u₀ i ∈ unitCircle := (mem_unitTorus_iff.1 hu₀T) i
    have hsq : (u₀ i).re ^ 2 + (u₀ i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (u₀ i)
      rw [mem_unitCircle_iff.1 hu_mem, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      exact h
    by_cases him_big : (1 / 2 : ℝ) ≤ |(u₀ i).im|
    · let sgn : ℝ := if 0 ≤ (u₀ i).im then 1 else -1
      have hsgn_im : sgn * √(1 - (u₀ i).re ^ 2) = (u₀ i).im := by
        have h1 : 1 - (u₀ i).re ^ 2 = (u₀ i).im ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
        by_cases h0 : 0 ≤ (u₀ i).im
        · simp [sgn, h0, abs_of_nonneg h0]
        · have hneg : (u₀ i).im < 0 := not_le.1 h0
          simp [sgn, h0, abs_of_neg hneg]
      let lift : ℝ → ℂ := fun t ↦ (t : ℂ) + ((sgn * √(1 - t ^ 2) : ℝ) : ℂ) * Complex.I
      have hcont : Continuous lift :=
        Complex.continuous_ofReal.add
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_sqrt.comp
              (continuous_const.sub (continuous_pow 2))))).mul continuous_const)
      have hlift_c0 : lift (u₀ i).re = u₀ i := by
        apply Complex.ext <;> simp [lift, hsgn_im]
      have hre_lt : |(u₀ i).re| < 1 := by
        have him_sq : (1 / 4 : ℝ) ≤ (u₀ i).im ^ 2 := by
          rw [← sq_abs]
          nlinarith [him_big]
        have hlt1 : (u₀ i).re ^ 2 < 1 := by linarith
        exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1
        (hcont.continuousAt.preimage_mem_nhds (by
          rw [hlift_c0]; exact Metric.ball_mem_nhds (u₀ i) hr_pos))
      let ε : ℝ := min δ₁ ((1 - |(u₀ i).re|) / 2)
      have hε : 0 < ε := lt_min hδ₁ (by linarith)
      refine ⟨true, (u₀ i).re, ε, lift, hε, fun t ht ↦ ?_⟩
      have ht_abs : |t| < 1 := by
        have htri : |t| ≤ |(u₀ i).re| + |t - (u₀ i).re| := by
          calc |t| = |(u₀ i).re + (t - (u₀ i).re)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have h2 : ε ≤ (1 - |(u₀ i).re|) / 2 := min_le_right _ _
        linarith
      have h1t : 0 ≤ 1 - t ^ 2 := by
        have := abs_lt.1 ht_abs
        nlinarith
      have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      refine ⟨?_, ?_, by simp [lift]⟩
      · rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply]
        have hre : (lift t).re = t := by simp [lift]
        have him : (lift t).im = sgn * √(1 - t ^ 2) := by simp [lift]
        rw [hre, him, ← sq, ← sq, mul_pow, hsgn2, one_mul, Real.sq_sqrt h1t]
        norm_num
      · simpa [dist_eq_norm] using hball₁ (lt_of_lt_of_le ht (min_le_left _ _))
    · push Not at him_big
      let sgn : ℝ := if 0 ≤ (u₀ i).re then 1 else -1
      have hsgn_re : sgn * √(1 - (u₀ i).im ^ 2) = (u₀ i).re := by
        have h1 : 1 - (u₀ i).im ^ 2 = (u₀ i).re ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
        by_cases h0 : 0 ≤ (u₀ i).re
        · simp [sgn, h0, abs_of_nonneg h0]
        · have hneg : (u₀ i).re < 0 := not_le.1 h0
          simp [sgn, h0, abs_of_neg hneg]
      let lift : ℝ → ℂ := fun t ↦ ((sgn * √(1 - t ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hcont : Continuous lift :=
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_sqrt.comp
            (continuous_const.sub (continuous_pow 2))))).add
          (Complex.continuous_ofReal.mul continuous_const)
      have hlift_c0 : lift (u₀ i).im = u₀ i := by
        apply Complex.ext <;> simp [lift, hsgn_re]
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1
        (hcont.continuousAt.preimage_mem_nhds (by
          rw [hlift_c0]; exact Metric.ball_mem_nhds (u₀ i) hr_pos))
      let ε : ℝ := min δ₁ (1 / 4)
      have hε : 0 < ε := lt_min hδ₁ (by norm_num)
      refine ⟨false, (u₀ i).im, ε, lift, hε, fun t ht ↦ ?_⟩
      have ht_abs : |t| < 1 := by
        have htri : |t| ≤ |(u₀ i).im| + |t - (u₀ i).im| := by
          calc |t| = |(u₀ i).im + (t - (u₀ i).im)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have h2 : ε ≤ 1 / 4 := min_le_right _ _
        linarith
      have h1t : 0 ≤ 1 - t ^ 2 := by
        have := abs_lt.1 ht_abs
        nlinarith
      have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      refine ⟨?_, ?_, by simp [lift]⟩
      · rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply]
        have hre : (lift t).re = sgn * √(1 - t ^ 2) := by simp [lift]
        have him : (lift t).im = t := by simp [lift]
        rw [hre, him, ← sq, ← sq, mul_pow, hsgn2, one_mul, Real.sq_sqrt h1t]
        norm_num
      · simpa [dist_eq_norm] using hball₁ (lt_of_lt_of_le ht (min_le_left _ _))
  choose b_sel c₀ ε_coord lift_coord hε_pos hlift_spec using harc
  let sel : Fin d ↪ Fin (2 * n) :=
    { toFun := fun i ↦
        if b_sel i then ⟨2 * (κ i).1, by omega⟩ else ⟨2 * (κ i).1 + 1, by omega⟩
      inj' := fun i₁ i₂ heq ↦ by
        have hdiv := congrArg (fun j : Fin (2 * n) ↦ j.1 / 2) heq
        have hval : (if b_sel i₁ then (⟨2 * (κ i₁).1, by omega⟩ : Fin (2 * n))
            else ⟨2 * (κ i₁).1 + 1, by omega⟩).1 / 2 = (κ i₁).1 := by
          cases b_sel i₁ <;> dsimp <;> omega
        have hval2 : (if b_sel i₂ then (⟨2 * (κ i₂).1, by omega⟩ : Fin (2 * n))
            else ⟨2 * (κ i₂).1 + 1, by omega⟩).1 / 2 = (κ i₂).1 := by
          cases b_sel i₂ <;> dsimp <;> omega
        exact hκ_inj (Fin.ext (hval.symm.trans (hdiv.trans hval2))) }
  refine le_realDim_of_interior_nonempty (κ := sel) (by omega) ?_
  let box : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Metric.ball (c₀ i) (ε_coord i)
  have hbox_open : IsOpen box := isOpen_set_pi Set.finite_univ fun i _ ↦ Metric.isOpen_ball
  have hbox_sub : box ⊆ (fun x i ↦ x (sel i)) '' (complexToReal n '' (V ∩ unitTorus n)) := by
    intro y hy
    let z : Fin d → ℂ := fun i ↦ lift_coord i (y i)
    have hz_spec : ∀ i : Fin d, z i ∈ unitCircle ∧ ‖z i - u₀ i‖ < r ∧
        (if b_sel i then (z i).re else (z i).im) = y i := fun i ↦ by
      have hyi : |y i - c₀ i| < ε_coord i := by
        simpa [Real.dist_eq] using hy i (Set.mem_univ i)
      exact hlift_spec i (y i) hyi
    have hz_ball : z ∈ Metric.ball u₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro i
      simpa [Complex.dist_eq] using (hz_spec i).2.1
    have hzU : z ∈ U := hr_sub hz_ball
    have hzT : z ∈ unitTorus d := mem_unitTorus_iff.2 fun i ↦ (hz_spec i).1
    have hz_star : z ∈ U ∩ starSet U := by
      refine ⟨hzU, ?_⟩
      rw [mem_starSet_iff, starTuple_eq_self_of_mem_unitTorus hzT]
      exact ⟨unitTorus_subset_nonzeroTorus d hzT, hzU⟩
    have hFzT : F z ∈ unitTorus (n - d) := by
      rw [mem_unitTorus_iff]
      intro l
      rw [mem_unitCircle_iff_mul_star_eq_one]
      have hl := hF_eq z hz_star l
      rw [starTuple_eq_self_of_mem_unitTorus hzT] at hl
      simpa [mul_comm] using hl
    let x' : Fin n → ℂ := fun j ↦ (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hdn).symm)
    have hx'V' : x' ∈ V' := hF_graph z hzU
    have hx'T : x' ∈ unitTorus n := by
      rw [mem_unitTorus_iff]
      intro j
      by_cases hj : j.1 < d
      · have hcast : (j.cast (Nat.add_sub_of_le hdn).symm) =
            Fin.castAdd (n - d) ⟨j.1, hj⟩ := Fin.ext rfl
        rw [show x' j = (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hdn).symm) from rfl,
          hcast, Fin.append_left]
        exact (mem_unitTorus_iff.1 hzT) ⟨j.1, hj⟩
      · have hcast : (j.cast (Nat.add_sub_of_le hdn).symm) =
            Fin.natAdd d ⟨j.1 - d, by omega⟩ := by ext; dsimp; omega
        rw [show x' j = (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hdn).symm) from rfl,
          hcast, Fin.append_right]
        exact (mem_unitTorus_iff.1 hFzT) ⟨j.1 - d, by omega⟩
    let x : Fin n → ℂ := permTuple σ.symm x'
    have hx_mem : x ∈ V ∩ unitTorus n := by
      have hx'mem : x' ∈ V' ∩ unitTorus n := ⟨hx'V', hx'T⟩
      rw [hV'_ut] at hx'mem
      obtain ⟨x₀, hx₀, heq⟩ := hx'mem
      have hx_eq : x = x₀ := by dsimp [x]; rw [← heq, permTuple_symm_apply]
      rwa [hx_eq]
    have hx_κ : ∀ i : Fin d, x (κ i) = z i := fun i ↦ by
      dsimp [x, permTuple, x']
      rw [← hσ_κ i]
      simp only [Equiv.symm_apply_apply]
      have hcast : ((Fin.castLE hdn i).cast (Nat.add_sub_of_le hdn).symm) =
          Fin.castAdd (n - d) i := Fin.ext rfl
      rw [hcast, Fin.append_left]
    refine ⟨complexToReal n x, ⟨x, hx_mem, rfl⟩, funext fun i ↦ ?_⟩
    have hsel_eq : sel i =
        if b_sel i = true then ⟨2 * (κ i).1, by omega⟩ else ⟨2 * (κ i).1 + 1, by omega⟩ := rfl
    change complexToReal n x (sel i) = y i
    rw [hsel_eq]
    by_cases hb : b_sel i = true
    · rw [ite_eq_left hb, complexToReal_even x (κ i), hx_κ i]
      have h := (hz_spec i).2.2
      rwa [ite_eq_left hb] at h
    · rw [ite_eq_right hb, complexToReal_odd x (κ i), hx_κ i]
      have h := (hz_spec i).2.2
      rwa [ite_eq_right hb] at h
  exact ⟨c₀, mem_interior.2 ⟨box, hbox_sub, hbox_open,
    fun i _ ↦ Metric.mem_ball_self (hε_pos i)⟩⟩

/-- **Corollary 1.4** (`tori.tex`, `cor: intersection is large`): for any algebraic variety
`V ⊆ ℂ^n` (empty or nonempty, irreducible or reducible) such that `V ∩ 𝕊₁^n` is Zariski dense in
`V`, the real dimension of `V ∩ 𝕊₁^n` equals the complex dimension of `V`. -/
theorem corollary_1_4 {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) (hdense : ZariskiDenseIn (V ∩ unitTorus n) V) :
    realDim (complexToReal n '' (V ∩ unitTorus n)) = complexDim V := by
  refine le_antisymm (realDim_unitTorus_inter_le_complexDim hV) ?_
  by_cases hemp : V = ∅
  · subst hemp
    simp [realDim_empty, complexDim_eq_bot_iff_empty.2 rfl]
  · obtain ⟨S, hSf, hSc, hSi, hSa, hV_eq⟩ := exists_irreducible_decomposition_of_variety hV
    have hcomp_dense := zariskiDenseIn_components_of_antichain hSf hSc hSi hSa hV_eq hdense
    let _ : Fintype S := hSf.fintype
    have hV_iUnion : V = ⋃ w : S, w.1 := by rw [hV_eq, Set.sUnion_eq_iUnion]
    have hdim_le : complexDim V ≤ ⨆ w : S, complexDim w.1 := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      rw [complexDim_def]
      exact (topologicalKrullDim_iUnion_le
        (fun w : S ↦ isAlgebraicVariety_def w.1 ▸ hSc w.1 w.2) hV_iUnion.subset).trans_eq
        (iSup_congr fun w ↦ (complexDim_def w.1).symm)
    refine hdim_le.trans (iSup_le fun w ↦ ?_)
    obtain ⟨d', _, hd'⟩ :=
      exists_nat_eq_complexDim_of_nonempty
        (@IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
          (isIrreducibleVariety_def w.1 ▸ hSi w.1 w.2))
    rw [hd']
    have hle_w := le_realDim_unitTorus_of_irreducible_dense
      (hSc w.1 w.2) (hSi w.1 w.2) hd' (hcomp_dense w.1 w.2)
    have hsub_w : w.1 ∩ unitTorus n ⊆ V ∩ unitTorus n :=
      Set.inter_subset_inter_left _ (hV_eq ▸ Set.subset_sUnion_of_mem w.2)
    have hmono_real : realDim (complexToReal n '' (w.1 ∩ unitTorus n)) ≤
        realDim (complexToReal n '' (V ∩ unitTorus n)) := by
      rw [realDim_def, realDim_def]
      refine iSup₂_mono fun k _ ↦ iSup_le fun ⟨κ, hκ⟩ ↦ ?_
      have hκ' : (interior ((fun x i ↦ x (κ i)) ''
          (complexToReal n '' (V ∩ unitTorus n)))).Nonempty :=
        hκ.mono (interior_mono (Set.image_mono (Set.image_mono hsub_w)))
      exact le_iSup_of_le ⟨κ, hκ'⟩ le_rfl
    exact hle_w.trans hmono_real

/-- Real vs complex dimension of an algebraic variety (`tori.tex`, §2.3): for every algebraic
variety `V ⊆ ℂ^n` of complex dimension `d : ℕ`, its Euclidean image in `ℝ^{2n}` has real
dimension `2 * d`. -/
theorem realDim_complexToReal_eq_two_mul_complexDim {n d : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) (hdim : complexDim V = (d : WithBot ℕ∞)) :
    realDim (complexToReal n '' V) = ((2 * d : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine realDim_le_of_forall_empty fun k _ h2dk κ ↦ ?_
    by_contra hne
    have hpos := isOpen_interior.measure_pos MeasureTheory.volume (Set.nonempty_iff_ne_empty.2 hne)
    have h0 := volume_proj_variety_eq_zero_of_complexDim_le d hV (by rw [hdim]) h2dk κ
    exact lt_irrefl (0 : ENNReal) (hpos.trans_le ((measure_mono interior_subset).trans h0.le))
  · obtain ⟨S, hSf, hSc, hSi, _, hV_eq⟩ := exists_irreducible_decomposition_of_variety hV
    have hV_ne : V.Nonempty := by
      refine Set.nonempty_iff_ne_empty.2 fun h0 ↦ ?_
      rw [complexDim_eq_bot_iff_empty.2 h0] at hdim
      exact WithBot.bot_ne_coe hdim
    let _ : Fintype S := hSf.fintype
    have hS_ne : Nonempty S := by
      obtain ⟨x, hx⟩ := hV_ne
      rw [hV_eq, Set.mem_sUnion] at hx
      obtain ⟨W, hWS, _⟩ := hx
      exact ⟨⟨W, hWS⟩⟩
    have hV_iUnion : V = ⋃ w : S, w.1 := by rw [hV_eq, Set.sUnion_eq_iUnion]
    have hdim_sup : (d : WithBot ℕ∞) ≤ ⨆ w : S, complexDim w.1 := by
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      rw [← hdim, complexDim_def]
      exact (topologicalKrullDim_iUnion_le
        (fun w : S ↦ isAlgebraicVariety_def w.1 ▸ hSc w.1 w.2) hV_iUnion.subset).trans_eq
        (iSup_congr fun w ↦ (complexDim_def w.1).symm)
    have hex_w : ∃ w : S, complexDim w.1 = (d : WithBot ℕ∞) := by
      by_contra hnone
      push Not at hnone
      have hlt_all : ∀ w : S, complexDim w.1 < (d : WithBot ℕ∞) := fun w ↦ by
        have hle : complexDim w.1 ≤ complexDim V := by
          let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
          exact complexDim_def w.1 ▸ complexDim_def V ▸
            topologicalKrullDim_subspace_mono (hV_eq ▸ Set.subset_sUnion_of_mem w.2)
        rw [hdim] at hle
        exact lt_of_le_of_ne hle (hnone w)
      have hd_pos : 0 < d := by
        by_contra hd0
        have hd_zero : d = 0 := by omega
        obtain ⟨w₁⟩ := hS_ne
        obtain ⟨m₁, _, hm₁⟩ := exists_nat_eq_complexDim_of_nonempty
          (@IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
            (isIrreducibleVariety_def w₁.1 ▸ hSi w₁.1 w₁.2))
        have hlt1 := hlt_all w₁
        rw [hm₁, hd_zero] at hlt1
        exact not_lt_of_ge (Nat.zero_le m₁) (ENat.natCast_lt_natCast.1 (WithBot.coe_lt_coe.1 hlt1))
      have hle_pred : (⨆ w : S, complexDim w.1) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
        refine iSup_le fun w ↦ ?_
        obtain ⟨m, _, hm⟩ := exists_nat_eq_complexDim_of_nonempty
          (@IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
            (isIrreducibleVariety_def w.1 ▸ hSi w.1 w.2))
        have hlt := hlt_all w
        rw [hm] at hlt ⊢
        have hmd : m < d := ENat.natCast_lt_natCast.1 (WithBot.coe_lt_coe.1 hlt)
        exact WithBot.coe_le_coe.2 (ENat.natCast_le_natCast.2 (by omega))
      have hbad := hdim_sup.trans hle_pred
      have hbad_nat : d ≤ d - 1 := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hbad)
      omega
    obtain ⟨w, hw_dim⟩ := hex_w
    have hdn : d ≤ n := by
      have h := complexDim_le_ambient V; rw [hdim] at h
      exact ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h)
    obtain ⟨κ, hκ_inj, hdom_raw⟩ := exists_injective_zariskiClosure_image_proj_eq_univ
      (isAlgebraicVariety_def w.1 ▸ hSc w.1 w.2) (isIrreducibleVariety_def w.1 ▸ hSi w.1 w.2)
      (complexDim_def w.1 ▸ hw_dim)
    have hdom : IsDominantProj w.1 κ := by
      simpa [isDominantProj_def, coordProj_def] using hdom_raw
    obtain ⟨Z_br, hZ_cl, hZ_dim, hbr⟩ :=
      fact_algMaps (hSc w.1 w.2) (hSi w.1 w.2) hw_dim hdom
    have hZ_ne_univ : Z_br ≠ Set.univ := by
      intro hu
      have hdu : complexDim (Set.univ : Set (Fin d → ℂ)) = (d : WithBot ℕ∞) := by
        let _ : TopologicalSpace (Fin d → ℂ) := affineZariskiTopology ℂ (Fin d)
        rw [complexDim_def, (Homeomorph.Set.univ (Fin d → ℂ)).isHomeomorph.topologicalKrullDim_eq,
          topologicalKrullDim_affineZariski_eq]
        simp
      rw [hu, hdu] at hZ_dim
      exact lt_irrefl _ hZ_dim
    obtain ⟨z₀, hz₀⟩ := Set.nonempty_compl.2 hZ_ne_univ
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.1 (isOpen_zariskiCompl_euclidean hZ_cl) z₀ hz₀
    let B := Metric.ball z₀ r
    have hB_sc : SimplyConnectedSpace B :=
      ((convex_ball z₀ r).isSimplyConnected ⟨z₀, Metric.mem_ball_self hr_pos⟩).simplyConnectedSpace
    have hB_disj : Disjoint B Z_br := Set.disjoint_left.2 fun y hyB hyZ ↦ hr_sub hyB hyZ
    obtain ⟨G, -, -, -, hG_fib⟩ := hbr B Metric.isOpen_ball hB_sc hB_disj
    have hdeg_pos : 0 < projDegree w.1 κ :=
      projDegree_def w.1 κ ▸ affineProjDegree_pos (isAlgebraicVariety_def w.1 ▸ hSc w.1 w.2)
        (isIrreducibleVariety_def w.1 ▸ hSi w.1 w.2) (complexDim_def w.1 ▸ hw_dim) hdom_raw
    let k₀ : Fin (projDegree w.1 κ) := ⟨0, hdeg_pos⟩
    let sel2 : Fin (2 * d) ↪ Fin (2 * n) :=
      { toFun := fun j ↦
          if j.1 % 2 = 0 then
            ⟨2 * (κ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).1, by omega⟩
          else
            ⟨2 * (κ ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).1 + 1, by omega⟩
        inj' := fun j₁ j₂ heq ↦ by
          by_cases h1 : j₁.1 % 2 = 0 <;> by_cases h2 : j₂.1 % 2 = 0
          · simp only [h1, h2, ↓reduceIte, Fin.mk.injEq] at heq
            have hκ_eq : κ ⟨j₁.1 / 2, Nat.div_lt_of_lt_mul j₁.2⟩ =
                κ ⟨j₂.1 / 2, Nat.div_lt_of_lt_mul j₂.2⟩ := Fin.ext (by omega)
            have hhalf := congrArg Fin.val (hκ_inj hκ_eq)
            dsimp at hhalf
            exact Fin.ext (by omega)
          · simp only [h1, h2, ↓reduceIte, Fin.mk.injEq] at heq; omega
          · simp only [h1, h2, ↓reduceIte, Fin.mk.injEq] at heq; omega
          · simp only [h1, h2, ↓reduceIte, Fin.mk.injEq] at heq
            have hκ_eq : κ ⟨j₁.1 / 2, Nat.div_lt_of_lt_mul j₁.2⟩ =
                κ ⟨j₂.1 / 2, Nat.div_lt_of_lt_mul j₂.2⟩ := Fin.ext (by omega)
            have hhalf := congrArg Fin.val (hκ_inj hκ_eq)
            dsimp at hhalf
            exact Fin.ext (by omega) }
    refine le_realDim_of_interior_nonempty (κ := sel2) (by omega) ?_
    let openSet : Set (Fin (2 * d) → ℝ) := complexToReal d '' B
    have hopen : IsOpen openSet := (complexToReal d).isOpenMap B Metric.isOpen_ball
    have hsub_open : openSet ⊆ (fun x j ↦ x (sel2 j)) '' (complexToReal n '' V) := by
      rintro u ⟨z, hzB, rfl⟩
      obtain ⟨hxW, hxκ⟩ := (hG_fib z hzB (G k₀ z)).2 ⟨k₀, rfl⟩
      have hxV : G k₀ z ∈ V := hV_eq ▸ Set.mem_sUnion_of_mem hxW w.2
      refine ⟨complexToReal n (G k₀ z), ⟨G k₀ z, hxV, rfl⟩, funext fun j ↦ ?_⟩
      let k : Fin d := ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩
      have hsel2_eq : sel2 j =
          if j.1 % 2 = 0 then ⟨2 * (κ k).1, by omega⟩ else ⟨2 * (κ k).1 + 1, by omega⟩ := rfl
      change complexToReal n (G k₀ z) (sel2 j) = complexToReal d z j
      rw [hsel2_eq]
      by_cases hj : j.1 % 2 = 0
      · have hj_eq : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [ite_eq_left hj, complexToReal_even (G k₀ z) (κ k)]
        conv_rhs => rw [hj_eq, complexToReal_even z k]
        exact congrArg Complex.re (by simpa [coordProj_apply] using congrFun hxκ k)
      · have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [ite_eq_right hj, complexToReal_odd (G k₀ z) (κ k)]
        conv_rhs => rw [hj_eq, complexToReal_odd z k]
        exact congrArg Complex.im (by simpa [coordProj_apply] using congrFun hxκ k)
    exact ⟨complexToReal d z₀, mem_interior.2 ⟨openSet, hsub_open, hopen,
      ⟨z₀, Metric.mem_ball_self hr_pos, rfl⟩⟩⟩

/-- Complex dimension characterization via dominant coordinate projections (`tori.tex`, §2.3 &
§2.4): for any algebraic variety `V ⊆ ℂ^n`, `complexDim V` equals the supremum of `d ≤ n` over
injective `d`-coordinate projections `κ : Fin d ↪ Fin n` whose image `coordProj κ '' V` is Zariski
dense in `ℂ^d` (and equals `⊥` iff `V = ∅`). -/
theorem complexDim_eq_iSup_dominantProj {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsAlgebraicVariety V) :
    complexDim V =
      ⨆ (d : ℕ) (_ : d ≤ n) (_ : ∃ κ : Fin d ↪ Fin n, IsDominantProj V κ),
        (d : WithBot ℕ∞) := by
  by_cases hemp : V = ∅
  · subst hemp
    rw [complexDim_eq_bot_iff_empty.2 rfl]
    refine (eq_bot_iff.2 (iSup₂_le fun d _ ↦ iSup_le fun ⟨κ, hdom⟩ ↦ ?_)).symm
    exfalso
    rw [isDominantProj_def, Set.image_empty, MvPolynomial.zariskiClosure_empty] at hdom
    exact Set.empty_ne_univ hdom
  · obtain ⟨d₀, hd₀n, hd₀⟩ :=
      exists_nat_eq_complexDim_of_nonempty (Set.nonempty_iff_ne_empty.2 hemp)
    rw [hd₀]
    refine le_antisymm ?_ ?_
    · let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      have _ : TopologicalSpace.NoetherianSpace (Fin n → ℂ) := noetherianSpace_affineZariski_fin n
      obtain ⟨S, hSf, hSc, hSi, _, hV_eq⟩ :=
        TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace
          (isAlgebraicVariety_def V ▸ hV)
      let _ : Fintype S := hSf.fintype
      have hS_ne : Nonempty S := by
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hemp
        rw [hV_eq, Set.mem_sUnion] at hx
        obtain ⟨W, hWS, _⟩ := hx
        exact ⟨⟨W, hWS⟩⟩
      have hV_iUnion : V = ⋃ w : S, w.1 := by rw [hV_eq, Set.sUnion_eq_iUnion]
      have hdim_sup : (d₀ : WithBot ℕ∞) ≤ ⨆ w : S, complexDim w.1 := by
        rw [← hd₀, complexDim_def]
        exact (topologicalKrullDim_iUnion_le (fun w : S ↦ hSc w.1 w.2) hV_iUnion.subset).trans_eq
          (iSup_congr fun w ↦ (complexDim_def w.1).symm)
      have hex_w : ∃ w : S, complexDim w.1 = (d₀ : WithBot ℕ∞) := by
        by_contra hnone
        push Not at hnone
        have hlt_all : ∀ w : S, complexDim w.1 < (d₀ : WithBot ℕ∞) := fun w ↦ by
          have hle : complexDim w.1 ≤ complexDim V :=
            complexDim_def w.1 ▸ complexDim_def V ▸
              topologicalKrullDim_subspace_mono (hV_eq ▸ Set.subset_sUnion_of_mem w.2)
          rw [hd₀] at hle
          exact lt_of_le_of_ne hle (hnone w)
        have hd_pos : 0 < d₀ := by
          by_contra hd0
          have hd_zero : d₀ = 0 := by omega
          obtain ⟨w₁⟩ := hS_ne
          obtain ⟨m₁, _, hm₁⟩ := exists_nat_eq_complexDim_of_nonempty (hSi w₁.1 w₁.2).nonempty
          have hlt1 := hlt_all w₁
          rw [hm₁, hd_zero] at hlt1
          exact not_lt_of_ge (Nat.zero_le m₁)
            (ENat.natCast_lt_natCast.1 (WithBot.coe_lt_coe.1 hlt1))
        have hle_pred : (⨆ w : S, complexDim w.1) ≤ ((d₀ - 1 : ℕ) : WithBot ℕ∞) := by
          refine iSup_le fun w ↦ ?_
          obtain ⟨m, _, hm⟩ := exists_nat_eq_complexDim_of_nonempty (hSi w.1 w.2).nonempty
          have hlt := hlt_all w
          rw [hm] at hlt ⊢
          have hmd : m < d₀ := ENat.natCast_lt_natCast.1 (WithBot.coe_lt_coe.1 hlt)
          exact WithBot.coe_le_coe.2 (ENat.natCast_le_natCast.2 (by omega))
        have hbad := hdim_sup.trans hle_pred
        have hbad_nat : d₀ ≤ d₀ - 1 := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hbad)
        omega
      obtain ⟨w, hw_dim⟩ := hex_w
      obtain ⟨κ, hκ_inj, hdom_w⟩ := exists_injective_zariskiClosure_image_proj_eq_univ
        (hSc w.1 w.2) (hSi w.1 w.2) (complexDim_def w.1 ▸ hw_dim)
      let κ_emb : Fin d₀ ↪ Fin n := ⟨κ, hκ_inj⟩
      have hdom_V : IsDominantProj V κ_emb := by
        rw [isDominantProj_def]
        refine Set.eq_univ_of_univ_subset ?_
        have hsub : coordProj κ_emb '' w.1 ⊆ coordProj κ_emb '' V :=
          Set.image_mono (hV_eq ▸ Set.subset_sUnion_of_mem w.2)
        have hcl_w : MvPolynomial.zariskiClosure ℂ (coordProj κ_emb '' w.1) = Set.univ := by
          simpa [coordProj_def, κ_emb] using hdom_w
        rw [← hcl_w]
        exact (MvPolynomial.zariskiClosure ℂ).monotone hsub
      exact le_iSup₂_of_le d₀ hd₀n (le_iSup_of_le ⟨κ_emb, hdom_V⟩ le_rfl)
    · refine iSup₂_le fun d _ ↦ iSup_le fun ⟨κ, hdom⟩ ↦ ?_
      let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
      let _ : TopologicalSpace (Fin d → ℂ) := affineZariskiTopology ℂ (Fin d)
      have _ : TopologicalSpace.NoetherianSpace (Fin n → ℂ) := noetherianSpace_affineZariski_fin n
      obtain ⟨S, hSf, hSc, hSi, _, hV_eq⟩ :=
        TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace
          (isAlgebraicVariety_def V ▸ hV)
      let F : Finset (Set (Fin d → ℂ)) :=
        hSf.toFinset.image fun W ↦ MvPolynomial.zariskiClosure ℂ (coordProj κ '' W)
      have hF_closed : ∀ T ∈ F, IsClosed T := by
        intro T hT
        obtain ⟨W, _, rfl⟩ := Finset.mem_image.1 hT
        rw [MvPolynomial.zariskiClosure_apply]
        exact isClosed_affineZariski_zeroLocus _
      have huniv_cov : (Set.univ : Set (Fin d → ℂ)) ⊆ ⋃ T ∈ F, T := by
        have himg_sub : coordProj κ '' V ⊆ ⋃ T ∈ F, T := by
          rintro _ ⟨x, hxV, rfl⟩
          rw [hV_eq, Set.mem_sUnion] at hxV
          obtain ⟨W, hWS, hxW⟩ := hxV
          refine Set.mem_biUnion (Finset.mem_image.2 ⟨W, hSf.mem_toFinset.2 hWS, rfl⟩) ?_
          exact (MvPolynomial.zariskiClosure ℂ).le_closure _ ⟨x, hxW, rfl⟩
        have hcl_big : IsClosed (⋃ T ∈ F, T) :=
          F.finite_toSet.isClosed_biUnion fun T hT ↦ hF_closed T (Finset.mem_coe.1 hT)
        have hdom_eq : MvPolynomial.zariskiClosure ℂ (coordProj κ '' V) = Set.univ :=
          isDominantProj_def V κ ▸ hdom
        rw [← hdom_eq, ← isClosed_affineZariski_iff_zariskiClosure.1 hcl_big]
        exact (MvPolynomial.zariskiClosure ℂ).monotone himg_sub
      have htop_d : ((⊤ : Submodule ℂ (Fin d → ℂ)) : Set (Fin d → ℂ)) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ trivial
      have huniv_irr : IsIrreducible (Set.univ : Set (Fin d → ℂ)) :=
        htop_d ▸ isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin d → ℂ))
      obtain ⟨T, hTF, hT_univ⟩ :=
        exists_mem_finset_subset_of_isIrreducible huniv_irr F hF_closed huniv_cov
      obtain ⟨W, hWS_fin, rfl⟩ := Finset.mem_image.1 hTF
      have hWS : W ∈ S := hSf.mem_toFinset.1 hWS_fin
      have hdom_W : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (κ i)) '' W) = Set.univ := by
        simpa [coordProj_def] using Set.eq_univ_of_univ_subset hT_univ
      let J := MvPolynomial.vanishingIdeal ℂ W
      have hJ_prime : J.IsPrime :=
        isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (hSi W hWS)
      let _ : IsDomain (MvPolynomial (Fin n) ℂ ⧸ J) :=
        (Ideal.Quotient.isDomain_iff_prime J).2 hJ_prime
      have hfg_A : Algebra.FiniteType ℂ (MvPolynomial (Fin d) ℂ) := inferInstance
      have hfg_B : Algebra.FiniteType ℂ (MvPolynomial (Fin n) ℂ ⧸ J) :=
        Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ J)
      have hinj : Function.Injective (affineProjPullback W κ) :=
        affineProjPullback_injective_iff.2 hdom_W
      have htrdeg := lift_trdeg_le_of_injective (affineProjPullback W κ) hinj
      have hfin_tr :
          Cardinal.lift (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ J)) < Cardinal.aleph0 := by
        rw [Cardinal.lift_lt_aleph0]
        exact trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := MvPolynomial (Fin n) ℂ ⧸ J)
      have hkrull_le : ringKrullDim (MvPolynomial (Fin d) ℂ) ≤
          ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) := by
        rw [TauCeti.ringKrullDim_eq_toNat_trdeg ℂ, TauCeti.ringKrullDim_eq_toNat_trdeg ℂ]
        have htoNat := Cardinal.toNat_le_toNat htrdeg hfin_tr
        simp only [Cardinal.toNat_lift] at htoNat
        exact_mod_cast htoNat
      have hkrull_d : ringKrullDim (MvPolynomial (Fin d) ℂ) = (d : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field ℂ, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hkrull_W : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = complexDim W := by
        rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient (hSc W hWS), ← complexDim_def]
      have hW_le_V : complexDim W ≤ (d₀ : WithBot ℕ∞) := by
        rw [← hd₀, complexDim_def, complexDim_def]
        exact topologicalKrullDim_subspace_mono (hV_eq ▸ Set.subset_sUnion_of_mem hWS)
      exact (hkrull_d ▸ hkrull_le).trans (hkrull_W.le.trans hW_le_V)

/-- Example in §2.3 (`tori.tex:349`): the unit circle `𝕊₁ = unitTorus 1 ⊆ ℂ^1 = ℝ^2` has real
dimension `1`. -/
theorem realDim_unitTorus_one_eq_one :
    realDim (complexToReal 1 '' unitTorus 1) = 1 := by
  have huniv_cl : IsAlgebraicVariety (Set.univ : Set (Fin 1 → ℂ)) :=
    (isAlgebraicVariety_def _).symm ▸ @isClosed_univ _ (affineZariskiTopology ℂ (Fin 1))
  have hdense : ZariskiDenseIn ((Set.univ : Set (Fin 1 → ℂ)) ∩ unitTorus 1) Set.univ := by
    rw [Set.univ_inter]
    exact unitTorus_zariskiDense_univ 1
  have hcor := corollary_1_4 huniv_cl hdense
  rw [Set.univ_inter] at hcor
  have hdim1 : complexDim (Set.univ : Set (Fin 1 → ℂ)) = 1 := by
    let _ : TopologicalSpace (Fin 1 → ℂ) := affineZariskiTopology ℂ (Fin 1)
    rw [complexDim_def, (Homeomorph.Set.univ (Fin 1 → ℂ)).isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_affineZariski_eq]
    simp
  exact hcor.trans hdim1

/-- Example in §2.3 (`tori.tex:349`): `𝕊₁ = unitTorus 1 ⊆ ℂ^1` is not a complex algebraic variety
because its real dimension is odd (`1 ≠ 2 * d`). -/
theorem not_isAlgebraicVariety_unitTorus_one :
    ¬ IsAlgebraicVariety (unitTorus 1) := by
  intro hV
  have hne : (unitTorus 1).Nonempty := ⟨fun _ ↦ 1, mem_unitTorus_iff.2 fun _ ↦ one_mem_unitCircle⟩
  obtain ⟨d, _, hd⟩ := exists_nat_eq_complexDim_of_nonempty hne
  have h2d := realDim_complexToReal_eq_two_mul_complexDim hV hd
  rw [realDim_unitTorus_one_eq_one] at h2d
  have hbad : 1 = 2 * d := by exact_mod_cast h2d
  omega

end DimensionBounds

end Papers.arxiv_2409_12867

end
