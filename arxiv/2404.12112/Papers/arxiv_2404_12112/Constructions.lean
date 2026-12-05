module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_12112.Witnesses
public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import PaperLib.Algebra.NonAssociative.Leibniz.Right

/-!
# Section 2 Constructions and Bridges for BiHom-Supertrialgebras

Constructions, equivalences, graph characterizations, Rota–Baxter tridendriform foldings,
involution twist-swapping, and Hom-Lie / right Hom-Leibniz structures from Section 2 of
`arXiv:2404.12112v1`, with non-vacuity and non-degeneracy witnesses.

## Main declarations

- `BiHomSuperTrialgebra.conj`, `conjEven`, `conjEquiv`, `conjEvenEquiv`, `conj_basis_repr_*`,
  `BiHomSuperTrialgebraEquiv.conjAut`, `conjEvenAut`: linear conjugation and automorphisms.
- `isLinearTrialgebraHom_iff_graph_isBiHomSubalgebra`,
  `isHomogeneous_zero_iff_isGradedSubmodule_graph`, `nonempty_hom_iff_graph`: direct-sum graphs.
- `BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform`,
  `BiHomSuperTridendriform.toTridendriformAlgebra`, `toRightBiHomSuperDendriform`,
  `toLeftBiHomSuperDendriform`, `toBiHomSuperAlgebra`: Rota–Baxter and tridendriform bridges.
- `BiHomSuperTrialgebra.gamma_eq_xi_of_invol_comp_eq_id`, `xi_comp_xi_of_invol_comp_eq_id`,
  `withSwappedTwists`, `swapTwistEquiv`: involution twist-swapping.
- `BiHomSuperTrialgebra.bihomStarOp`, `bihomBracketOp`, `bihomBracketOp_skew`,
  `bihomBracketOp_jacobi`, `bihomStarOp_hom_leibniz`, `bihomBracketOp_bihomStarOp_compat`,
  `HomSuperTrialgebra.rightLeibnizOp`, `homLieBracket`, `AssocSuperTrialgebra.toLieSuperalgebra`,
  `evenRightLeibnizRing`, `evenRightLeibnizAlgebra`: Hom-Lie and right Hom-Leibniz structures.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`), Section 2:
  Proposition 2.4 `\label{p1}` (L214–221), Proposition 2.5 (L270–273), Proposition 2.6 (L296–315),
  Proposition 2.8 (L372–375), Proposition 2.9 (L389–392), Proposition 2.10 (L404–407),
  Proposition 2.11 (L418–451), and Proposition 2.12 (L452–455).

## Formalization Notes

- Proposition 2.4 (`\label{p1}`, `L216`) writes `l\gamma\xi^{-1}` instead of `l\gamma l^{-1}`
  (used throughout the proof at `L226–260` and Proposition 2.5 at `L271`).
- Propositions 2.8 (`L372–375`), 2.10 (`L404–407`), and 2.12 (`L452–455`) yield/require
  `BiHomSuperTridendriform` and `BiHomSuperDendriform` structures (from `BiHomSuperAlgebra`)
  rather than `BiHomSuperTrialgebra`.
- Proposition 2.11 (`L418–450`) requires equal twists `γ = ξ` (not `BiHomSuperTrialgebra` with
  `γ ≠ ξ`) and yields Hom-Lie / right Hom-Leibniz compatibility with single twist `γ(r)` on the
  left and `γ(d), γ(v)` on the right (`L449`).
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra

/-! ### Linear conjugation of BiHom-supertrialgebras and automorphisms -/

section Conjugation

open TauCeti.LinearMap (IsHomogeneous)

private def cb {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (l : S ≃ₗ[R] S) (φ : S →ₗ[R] S →ₗ[R] S) : S →ₗ[R] S →ₗ[R] S :=
  LinearMap.mk₂ R (fun d q ↦ l (φ (l.symm d) (l.symm q)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add]) (fun _ _ _ ↦ by simp only [map_smul])

private lemma cb_apply {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (l : S ≃ₗ[R] S) (φ : S →ₗ[R] S →ₗ[R] S) (d q : S) :
    cb l φ d q = l (φ (l.symm d) (l.symm q)) := rfl

private lemma cb_comap {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (l : S ≃ₗ[R] S) {φ : S →ₗ[R] S →ₗ[R] S}
    (hφ : IsHomogeneousBilinearMap 𝒮 0 φ) :
    IsHomogeneousBilinearMap (comapGrading 𝒮 l.symm) 0 (cb l φ) := fun _ _ _ _ hx hy ↦ by
  rw [mem_comapGrading_iff, cb_apply, l.symm_apply_apply]
  exact hφ (mem_comapGrading_iff.mp hx) (mem_comapGrading_iff.mp hy)

private lemma comp_comap {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (l : S ≃ₗ[R] S) {f : S →ₗ[R] S} (hf : IsHomogeneous f 𝒮 𝒮 0) :
    IsHomogeneous (l.toLinearMap.comp (f.comp l.symm.toLinearMap))
      (comapGrading 𝒮 l.symm) (comapGrading 𝒮 l.symm) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [mem_comapGrading_iff, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, l.symm_apply_apply]
    exact hf.map_mem (mem_comapGrading_iff.mp hx)

private lemma cb_even {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (l : S ≃ₗ[R] S)
    (hl : IsHomogeneous l.toLinearMap 𝒮 𝒮 0) (hl' : IsHomogeneous l.symm.toLinearMap 𝒮 𝒮 0)
    {φ : S →ₗ[R] S →ₗ[R] S} (hφ : IsHomogeneousBilinearMap 𝒮 0 φ) :
    IsHomogeneousBilinearMap 𝒮 0 (cb l φ) := fun _ _ _ _ hx hy ↦ by
  have hx' := hl'.map_mem hx; have hy' := hl'.map_mem hy; rw [add_zero] at hx' hy'
  rw [cb_apply]; simpa only [add_zero, LinearEquiv.coe_coe] using hl.map_mem (hφ hx' hy')

private def conjOn {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 𝒮' : ZMod 2 → Submodule R S} (T : BiHomSuperTrialgebra R 𝒮) (l : S ≃ₗ[R] S)
    (hd : IsHomogeneousBilinearMap 𝒮' 0 (cb l T.dashv))
    (hv : IsHomogeneousBilinearMap 𝒮' 0 (cb l T.vdash))
    (hb : IsHomogeneousBilinearMap 𝒮' 0 (cb l T.botOp))
    (hγ : IsHomogeneous (l.toLinearMap.comp (T.gamma.comp l.symm.toLinearMap)) 𝒮' 𝒮' 0)
    (hξ : IsHomogeneous (l.toLinearMap.comp (T.xi.comp l.symm.toLinearMap)) 𝒮' 𝒮' 0) :
    BiHomSuperTrialgebra R 𝒮' where
  dashv := cb l T.dashv; vdash := cb l T.vdash; botOp := cb l T.botOp
  even_dashv := hd; even_vdash := hv; even_botOp := hb
  gamma := l.toLinearMap.comp (T.gamma.comp l.symm.toLinearMap)
  xi := l.toLinearMap.comp (T.xi.comp l.symm.toLinearMap)
  even_gamma := hγ; even_xi := hξ
  gamma_comp_xi := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, l.symm_apply_apply, T.gamma_xi_apply]
  dashv_dashv_eq_dashv_dashv _ _ _ := by simp [cb_apply, T.dashv_dashv_eq_dashv_dashv]
  dashv_dashv_eq_dashv_vdash _ _ _ := by simp [cb_apply, T.dashv_dashv_eq_dashv_vdash]
  dashv_dashv_eq_dashv_botOp _ _ _ := by simp [cb_apply, T.dashv_dashv_eq_dashv_botOp]
  vdash_dashv_eq_vdash_dashv _ _ _ := by simp [cb_apply, T.vdash_dashv_eq_vdash_dashv]
  botOp_dashv_eq_botOp_dashv _ _ _ := by simp [cb_apply, T.botOp_dashv_eq_botOp_dashv]
  dashv_vdash_eq_vdash_vdash _ _ _ := by simp [cb_apply, T.dashv_vdash_eq_vdash_vdash]
  vdash_vdash_eq_vdash_vdash _ _ _ := by simp [cb_apply, T.vdash_vdash_eq_vdash_vdash]
  botOp_vdash_eq_vdash_vdash _ _ _ := by simp [cb_apply, T.botOp_vdash_eq_vdash_vdash]
  dashv_botOp_eq_botOp_vdash _ _ _ := by simp [cb_apply, T.dashv_botOp_eq_botOp_vdash]
  vdash_botOp_eq_vdash_botOp _ _ _ := by simp [cb_apply, T.vdash_botOp_eq_vdash_botOp]
  botOp_botOp_eq_botOp_botOp _ _ _ := by simp [cb_apply, T.botOp_botOp_eq_botOp_botOp]

namespace BiHomSuperTrialgebra

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

section Conj
variable (T : BiHomSuperTrialgebra R 𝒮) (l : S ≃ₗ[R] S)

/-- Transport a `BiHomSuperTrialgebra` along `l : S ≃ₗ[R] S` onto `comapGrading 𝒮 l.symm`. -/
def conj : BiHomSuperTrialgebra R (comapGrading 𝒮 l.symm) :=
  conjOn T l (cb_comap l T.even_dashv) (cb_comap l T.even_vdash) (cb_comap l T.even_botOp)
    (comp_comap l T.even_gamma) (comp_comap l T.even_xi)

@[simp, grind =] theorem conj_dashv_apply (d q : S) :
    (T.conj l).dashv d q = l (T.dashv (l.symm d) (l.symm q)) := by rfl
@[simp, grind =] theorem conj_vdash_apply (d q : S) :
    (T.conj l).vdash d q = l (T.vdash (l.symm d) (l.symm q)) := by rfl
@[simp, grind =] theorem conj_botOp_apply (d q : S) :
    (T.conj l).botOp d q = l (T.botOp (l.symm d) (l.symm q)) := by rfl
@[simp, grind =] theorem conj_gamma_apply (x : S) :
    (T.conj l).gamma x = l (T.gamma (l.symm x)) := by rfl
@[simp, grind =] theorem conj_xi_apply (x : S) :
    (T.conj l).xi x = l (T.xi (l.symm x)) := by rfl

/-- Linear conjugation preserves multiplicativity of a `BiHomSuperTrialgebra`. -/
theorem isMultiplicative_conj (hT : T.IsMultiplicative) : (T.conj l).IsMultiplicative :=
  isMultiplicative_iff.mpr ⟨fun _ _ ↦ by simp [hT.gamma_dashv], fun _ _ ↦ by simp [hT.xi_dashv],
    fun _ _ ↦ by simp [hT.gamma_vdash], fun _ _ ↦ by simp [hT.xi_vdash],
    fun _ _ ↦ by simp [hT.gamma_botOp], fun _ _ ↦ by simp [hT.xi_botOp]⟩

/-- `l : S ≃ₗ[R] S` induces an equivalence of BiHom-associative supertrialgebras `T ≃ T.conj l`. -/
def conjEquiv : BiHomSuperTrialgebraEquiv T (T.conj l) where
  toLinearEquiv := l
  homogeneous_toFun' := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [mem_comapGrading_iff, LinearEquiv.coe_coe, l.symm_apply_apply, add_zero]; exact hx
  homogeneous_invFun' := isHomogeneous_comapGrading 𝒮 l.symm
  map_gamma' _ := by simp
  map_xi' _ := by simp
  map_dashv' _ _ := by simp
  map_vdash' _ _ := by simp
  map_botOp' _ _ := by simp

@[simp, grind =] theorem conjEquiv_apply (x : S) : T.conjEquiv l x = l x := by rfl
@[simp, grind =] theorem conjEquiv_symm_apply (x : S) : (T.conjEquiv l).symm x = l.symm x :=
  (BiHomSuperTrialgebraEquiv.symm_apply_eq (T.conjEquiv l)).mpr (by simp)

/-- Structure constants of `(T.conj l).dashv` with `b.map l` equal those of `T.dashv`. -/
theorem conj_basis_repr_dashv {ι : Type*} (b : Module.Basis ι R S) (i j k : ι) :
    (b.map l).repr ((T.conj l).dashv (b.map l i) (b.map l j)) k = b.repr (T.dashv (b i) (b j)) k :=
  by simp
/-- Structure constants of `(T.conj l).vdash` with `b.map l` equal those of `T.vdash`. -/
theorem conj_basis_repr_vdash {ι : Type*} (b : Module.Basis ι R S) (i j k : ι) :
    (b.map l).repr ((T.conj l).vdash (b.map l i) (b.map l j)) k = b.repr (T.vdash (b i) (b j)) k :=
  by simp
/-- Structure constants of `(T.conj l).botOp` with `b.map l` equal those of `T.botOp`. -/
theorem conj_basis_repr_botOp {ι : Type*} (b : Module.Basis ι R S) (i j k : ι) :
    (b.map l).repr ((T.conj l).botOp (b.map l i) (b.map l j)) k = b.repr (T.botOp (b i) (b j)) k :=
  by simp
end Conj

section ConjEven
variable (T : BiHomSuperTrialgebra R 𝒮) (l : S ≃ₗ[R] S)
  (hl : IsHomogeneous l.toLinearMap 𝒮 𝒮 0) (hl' : IsHomogeneous l.symm.toLinearMap 𝒮 𝒮 0)

/-- Transport a `BiHomSuperTrialgebra` along an even equivalence `l` with even inverse. -/
def conjEven : BiHomSuperTrialgebra R 𝒮 :=
  conjOn T l (cb_even l hl hl' T.even_dashv) (cb_even l hl hl' T.even_vdash)
    (cb_even l hl hl' T.even_botOp) (by simpa only [add_zero] using hl.comp (T.even_gamma.comp hl'))
    (by simpa only [add_zero] using hl.comp (T.even_xi.comp hl'))

@[simp, grind =] theorem conjEven_dashv_apply (d q : S) :
    (T.conjEven l hl hl').dashv d q = l (T.dashv (l.symm d) (l.symm q)) := by rfl
@[simp, grind =] theorem conjEven_vdash_apply (d q : S) :
    (T.conjEven l hl hl').vdash d q = l (T.vdash (l.symm d) (l.symm q)) := by rfl
@[simp, grind =] theorem conjEven_botOp_apply (d q : S) :
    (T.conjEven l hl hl').botOp d q = l (T.botOp (l.symm d) (l.symm q)) := by rfl
@[simp, grind =] theorem conjEven_gamma_apply (x : S) :
    (T.conjEven l hl hl').gamma x = l (T.gamma (l.symm x)) := by rfl
@[simp, grind =] theorem conjEven_xi_apply (x : S) :
    (T.conjEven l hl hl').xi x = l (T.xi (l.symm x)) := by rfl

/-- Even linear conjugation preserves multiplicativity of a `BiHomSuperTrialgebra`. -/
theorem isMultiplicative_conjEven (hT : T.IsMultiplicative) :
    (T.conjEven l hl hl').IsMultiplicative := by
  have hc := T.isMultiplicative_conj l hT; rw [isMultiplicative_iff] at hc ⊢; exact hc

/-- An even linear equivalence `l` induces an equivalence `T ≃ T.conjEven l hl hl'`. -/
def conjEvenEquiv : BiHomSuperTrialgebraEquiv T (T.conjEven l hl hl') where
  toLinearEquiv := l; homogeneous_toFun' := hl; homogeneous_invFun' := hl'
  map_gamma' _ := by simp
  map_xi' _ := by simp
  map_dashv' _ _ := by simp
  map_vdash' _ _ := by simp
  map_botOp' _ _ := by simp

@[simp, grind =] theorem conjEvenEquiv_apply (x : S) : T.conjEvenEquiv l hl hl' x = l x := by rfl
@[simp, grind =] theorem conjEvenEquiv_symm_apply (x : S) :
    (T.conjEvenEquiv l hl hl').symm x = l.symm x :=
  (BiHomSuperTrialgebraEquiv.symm_apply_eq (T.conjEvenEquiv l hl hl')).mpr (by simp)

/-- Even-conjugation structure constants of `dashv` with `b.map l` equal those of `T.dashv`. -/
theorem conjEven_basis_repr_dashv {ι : Type*} (b : Module.Basis ι R S) (i j k : ι) :
    (b.map l).repr ((T.conjEven l hl hl').dashv (b.map l i) (b.map l j)) k =
      b.repr (T.dashv (b i) (b j)) k := by simp
/-- Even-conjugation structure constants of `vdash` with `b.map l` equal those of `T.vdash`. -/
theorem conjEven_basis_repr_vdash {ι : Type*} (b : Module.Basis ι R S) (i j k : ι) :
    (b.map l).repr ((T.conjEven l hl hl').vdash (b.map l i) (b.map l j)) k =
      b.repr (T.vdash (b i) (b j)) k := by simp
/-- Even-conjugation structure constants of `botOp` with `b.map l` equal those of `T.botOp`. -/
theorem conjEven_basis_repr_botOp {ι : Type*} (b : Module.Basis ι R S) (i j k : ι) :
    (b.map l).repr ((T.conjEven l hl hl').botOp (b.map l i) (b.map l j)) k =
      b.repr (T.botOp (b i) (b j)) k := by simp
end ConjEven

end BiHomSuperTrialgebra

namespace BiHomSuperTrialgebraEquiv

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
  {T : BiHomSuperTrialgebra R 𝒮}

/-- Conjugating an automorphism `φ` of `T` by `l` produces an automorphism of `T.conj l`. -/
def conjAut (l : S ≃ₗ[R] S) (φ : BiHomSuperTrialgebraEquiv T T) :
    BiHomSuperTrialgebraEquiv (T.conj l) (T.conj l) :=
  (T.conjEquiv l).symm.trans (φ.trans (T.conjEquiv l))
@[simp, grind =] theorem conjAut_apply (l : S ≃ₗ[R] S) (φ : BiHomSuperTrialgebraEquiv T T)
    (x : S) : φ.conjAut l x = l (φ (l.symm x)) := by
  rw [conjAut, BiHomSuperTrialgebraEquiv.trans_apply, BiHomSuperTrialgebraEquiv.trans_apply,
    BiHomSuperTrialgebra.conjEquiv_apply, BiHomSuperTrialgebra.conjEquiv_symm_apply]
@[simp, grind =] theorem conjAut_symm_apply (l : S ≃ₗ[R] S) (φ : BiHomSuperTrialgebraEquiv T T)
    (x : S) : (φ.conjAut l).symm x = l (φ.symm (l.symm x)) :=
  (BiHomSuperTrialgebraEquiv.symm_apply_eq (φ.conjAut l)).mpr (by simp)

/-- Conjugating an automorphism `φ` of `T` by an even `l` gives an automorphism of `T.conjEven`. -/
def conjEvenAut (l : S ≃ₗ[R] S) (hl : IsHomogeneous l.toLinearMap 𝒮 𝒮 0)
    (hl' : IsHomogeneous l.symm.toLinearMap 𝒮 𝒮 0) (φ : BiHomSuperTrialgebraEquiv T T) :
    BiHomSuperTrialgebraEquiv (T.conjEven l hl hl') (T.conjEven l hl hl') :=
  (T.conjEvenEquiv l hl hl').symm.trans (φ.trans (T.conjEvenEquiv l hl hl'))
@[simp, grind =] theorem conjEvenAut_apply (l : S ≃ₗ[R] S)
    (hl : IsHomogeneous l.toLinearMap 𝒮 𝒮 0) (hl' : IsHomogeneous l.symm.toLinearMap 𝒮 𝒮 0)
    (φ : BiHomSuperTrialgebraEquiv T T) (x : S) :
    φ.conjEvenAut l hl hl' x = l (φ (l.symm x)) := by
  rw [conjEvenAut, BiHomSuperTrialgebraEquiv.trans_apply, BiHomSuperTrialgebraEquiv.trans_apply,
    BiHomSuperTrialgebra.conjEvenEquiv_apply, BiHomSuperTrialgebra.conjEvenEquiv_symm_apply]
@[simp, grind =] theorem conjEvenAut_symm_apply (l : S ≃ₗ[R] S)
    (hl : IsHomogeneous l.toLinearMap 𝒮 𝒮 0) (hl' : IsHomogeneous l.symm.toLinearMap 𝒮 𝒮 0)
    (φ : BiHomSuperTrialgebraEquiv T T) (x : S) :
    (φ.conjEvenAut l hl hl').symm x = l (φ.symm (l.symm x)) :=
  (BiHomSuperTrialgebraEquiv.symm_apply_eq (φ.conjEvenAut l hl hl')).mpr (by simp)

end BiHomSuperTrialgebraEquiv

/-- Conjugating an ungraded linear BiHom-trialgebra endomorphism `φ` of `T` by `l : S ≃ₗ[R] S`
gives a linear BiHom-trialgebra endomorphism of `T.conj l`. -/
theorem IsLinearTrialgebraHom.conj {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} {T : BiHomSuperTrialgebra R 𝒮} (l : S ≃ₗ[R] S)
    {φ : S →ₗ[R] S} (hφ : IsLinearTrialgebraHom T T φ) :
    IsLinearTrialgebraHom (T.conj l) (T.conj l)
      (l.toLinearMap.comp (φ.comp l.symm.toLinearMap)) := by
  rw [isLinearTrialgebraHom_iff] at hφ ⊢
  rcases hφ with ⟨hγ, hξ, h1, h2, h3⟩
  exact ⟨fun x ↦ by simp [hγ], fun x ↦ by simp [hξ], fun d q ↦ by simp [h1],
    fun d q ↦ by simp [h2], fun d q ↦ by simp [h3]⟩

end Conjugation

/-! ### Direct-sum graph characterization of homomorphisms -/

section DirectSumGraph

variable {R S₁ S₂ : Type*} [CommRing R] [AddCommGroup S₁] [Module R S₁]
  [AddCommGroup S₂] [Module R S₂]
  {𝒮₁ : ZMod 2 → Submodule R S₁} {𝒮₂ : ZMod 2 → Submodule R S₂}

/-- `f : S₁ →ₗ[R] S₂` intertwines `T₁` and `T₂` iff its graph is a BiHom-subalgebra of
`BiHomSuperTrialgebra.directSum T₁ T₂`. -/
theorem isLinearTrialgebraHom_iff_graph_isBiHomSubalgebra
    (T₁ : BiHomSuperTrialgebra R 𝒮₁) (T₂ : BiHomSuperTrialgebra R 𝒮₂) (f : S₁ →ₗ[R] S₂) :
    IsLinearTrialgebraHom T₁ T₂ f ↔
      (BiHomSuperTrialgebra.directSum T₁ T₂).IsBiHomSubalgebra f.graph := by
  rw [isLinearTrialgebraHom_iff, BiHomSuperTrialgebra.isBiHomSubalgebra_iff]
  refine ⟨fun ⟨hγ, hξ, h1, h2, h3⟩ ↦ ⟨fun _ hx _ hy ↦ ?_, fun _ hx _ hy ↦ ?_,
      fun _ hx _ hy ↦ ?_, fun _ hx ↦ ?_, fun _ hx ↦ ?_⟩, fun ⟨h1, h2, h3, hγ, hξ⟩ ↦ ?_⟩
  · rw [LinearMap.mem_graph_iff] at hx hy ⊢; simp [← hx, ← hy, h1]
  · rw [LinearMap.mem_graph_iff] at hx hy ⊢; simp [← hx, ← hy, h2]
  · rw [LinearMap.mem_graph_iff] at hx hy ⊢; simp [← hx, ← hy, h3]
  · rw [LinearMap.mem_graph_iff] at hx ⊢; simp [← hx, hγ]
  · rw [LinearMap.mem_graph_iff] at hx ⊢; simp [← hx, hξ]
  · have mg (x : S₁) : (x, f x) ∈ f.graph := (LinearMap.mem_graph_iff _ _).mpr rfl
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun d q ↦ ?_, fun d q ↦ ?_, fun d q ↦ ?_⟩
    · simpa only [LinearMap.mem_graph_iff, BiHomSuperTrialgebra.directSum_gamma_apply] using
        (hγ _ (mg x)).symm
    · simpa only [LinearMap.mem_graph_iff, BiHomSuperTrialgebra.directSum_xi_apply] using
        (hξ _ (mg x)).symm
    · simpa only [LinearMap.mem_graph_iff, BiHomSuperTrialgebra.directSum_dashv_apply] using
        (h1 _ (mg d) _ (mg q)).symm
    · simpa only [LinearMap.mem_graph_iff, BiHomSuperTrialgebra.directSum_vdash_apply] using
        (h2 _ (mg d) _ (mg q)).symm
    · simpa only [LinearMap.mem_graph_iff, BiHomSuperTrialgebra.directSum_botOp_apply] using
        (h3 _ (mg d) _ (mg q)).symm

/-- `f : S₁ →ₗ[R] S₂` is homogeneous of degree `0` iff its graph is graded for
`directProdGrading R 𝒮₁ 𝒮₂`. -/
theorem isHomogeneous_zero_iff_isGradedSubmodule_graph
    [DirectSum.Decomposition 𝒮₁] [DirectSum.Decomposition 𝒮₂] (f : S₁ →ₗ[R] S₂) :
    TauCeti.LinearMap.IsHomogeneous f 𝒮₁ 𝒮₂ 0 ↔
      IsGradedSubmodule (directProdGrading R 𝒮₁ 𝒮₂) f.graph := by
  rw [TauCeti.LinearMap.isHomogeneous_def, isGradedSubmodule_iff]
  refine ⟨fun hf i x hx ↦ ?_, fun hg i x hx ↦ ?_⟩
  · rw [LinearMap.mem_graph_iff] at hx ⊢; rw [proj_directProdGrading, hx]
    have h0 : f (proj 𝒮₁ 0 x.1) ∈ 𝒮₂ 0 := by simpa only [zero_add] using hf 0 _ (proj_mem 𝒮₁ 0 x.1)
    have h1 : f (proj 𝒮₁ 1 x.1) ∈ 𝒮₂ 1 := by simpa only [add_zero] using hf 1 _ (proj_mem 𝒮₁ 1 x.1)
    rw [show f x.1 = f (proj 𝒮₁ 0 x.1) + f (proj 𝒮₁ 1 x.1) by
      rw [← map_add, proj_zero_add_proj_one], map_add]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same 𝒮₂ h0, proj_of_mem_ne 𝒮₂ h1 (by decide), add_zero]
    · rw [proj_of_mem_ne 𝒮₂ h0 (by decide), proj_of_mem_same 𝒮₂ h1, zero_add]
  · have hmem := hg i (x, f x) ((LinearMap.mem_graph_iff _ _).mpr rfl)
    rw [LinearMap.mem_graph_iff, proj_directProdGrading, proj_of_mem_same 𝒮₁ hx] at hmem
    rw [add_zero, ← hmem]; exact proj_mem 𝒮₂ i (f x)

/-- `f : S₁ →ₗ[R] S₂` underlies a `BiHomSuperTrialgebraHom T₁ T₂` iff its graph is a graded
BiHom-subalgebra of `BiHomSuperTrialgebra.directSum T₁ T₂`. -/
theorem nonempty_hom_iff_graph [DirectSum.Decomposition 𝒮₁] [DirectSum.Decomposition 𝒮₂]
    (T₁ : BiHomSuperTrialgebra R 𝒮₁) (T₂ : BiHomSuperTrialgebra R 𝒮₂) (f : S₁ →ₗ[R] S₂) :
    (∃ φ : BiHomSuperTrialgebraHom T₁ T₂, φ.toLinearMap = f) ↔
      (BiHomSuperTrialgebra.directSum T₁ T₂).IsBiHomSubalgebra f.graph ∧
        IsGradedSubmodule (directProdGrading R 𝒮₁ 𝒮₂) f.graph := by
  rw [← isLinearTrialgebraHom_iff_graph_isBiHomSubalgebra,
    ← isHomogeneous_zero_iff_isGradedSubmodule_graph]
  refine ⟨?_, fun ⟨hlin, hhom⟩ ↦ ?_⟩
  · rintro ⟨φ, rfl⟩; exact ⟨φ.isLinearTrialgebraHom, φ.homogeneous⟩
  · rw [isLinearTrialgebraHom_iff] at hlin
    exact ⟨⟨f, hhom, hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2.1, hlin.2.2.2.2⟩, rfl⟩

end DirectSumGraph

/-! ### Rota–Baxter construction, foldings, and total BiHom-superalgebra -/

section RotaBaxterTridendriform

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

section IsRotaBaxterOp
variable {A : BiHomSuperAlgebra R 𝒮} {c : R} {lam : S →ₗ[R] S} (h : A.IsRotaBaxterOp c lam)

/-- A weight-`c` Rota–Baxter operator `lam` on `A : BiHomSuperAlgebra R 𝒮` induces a
`BiHomSuperTridendriform` with `d ⊣ v = d * lam v`, `d ⊢ v = lam d * v`, `d ⊥ v = c • (d * v)`. -/
def BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform : BiHomSuperTridendriform R 𝒮 where
  dashv := A.mul.compl₂ lam; vdash := A.mul.comp lam; botOp := c • A.mul
  even_dashv _ _ _ _ hx hy :=
    A.even_mul hx (by simpa only [add_zero] using h.isHomogeneous.map_mem hy)
  even_vdash _ _ _ _ hx hy :=
    A.even_mul (by simpa only [add_zero] using h.isHomogeneous.map_mem hx) hy
  even_botOp _ _ _ _ hx hy := Submodule.smul_mem _ c (A.even_mul hx hy)
  gamma := A.gamma; xi := A.xi
  even_gamma := A.even_gamma; even_xi := A.even_xi; gamma_comp_xi := A.gamma_comp_xi
  dashv_dashv_eq_dashv_add d q y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [← h.xi_comm y, A.mul_assoc_bihom, h.mul_eq q y, add_comm (A.mul (lam q) y), map_add,
      map_add, map_smul]
  vdash_dashv_eq_vdash_dashv d q y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [← h.xi_comm y, A.mul_assoc_bihom, ← h.gamma_comm d]
  add_vdash_eq_vdash_vdash d q y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [add_comm (A.mul d (lam q)), ← h.mul_eq d q, A.mul_assoc_bihom, ← h.gamma_comm d]
  dashv_botOp_eq_botOp_vdash d q y := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [A.mul_assoc_bihom]
  vdash_botOp_eq_vdash_botOp d q y := by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [A.mul_assoc_bihom, ← h.gamma_comm d, (A.mul _).map_smul]
  botOp_dashv_eq_botOp_dashv d q y := by
    simp only [LinearMap.compl₂_apply, LinearMap.smul_apply]
    rw [A.mul.map_smul₂, ← h.xi_comm y, A.mul_assoc_bihom]
  botOp_botOp_eq_botOp_botOp d q y := by
    simp only [LinearMap.smul_apply]; rw [A.mul.map_smul₂, (A.mul _).map_smul, A.mul_assoc_bihom]

@[simp, grind =] theorem BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform_dashv_apply
    (d v : S) : h.toBiHomSuperTridendriform.dashv d v = A.mul d (lam v) := by rfl
@[simp, grind =] theorem BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform_vdash_apply
    (d v : S) : h.toBiHomSuperTridendriform.vdash d v = A.mul (lam d) v := by rfl
@[simp, grind =] theorem BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform_botOp_apply
    (d v : S) : h.toBiHomSuperTridendriform.botOp d v = c • A.mul d v := by rfl
@[simp, grind =] theorem BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform_gamma :
    h.toBiHomSuperTridendriform.gamma = A.gamma := by rfl
@[simp, grind =] theorem BiHomSuperAlgebra.IsRotaBaxterOp.toBiHomSuperTridendriform_xi :
    h.toBiHomSuperTridendriform.xi = A.xi := by rfl
end IsRotaBaxterOp

namespace BiHomSuperTridendriform

section Untwisted
variable (T : BiHomSuperTridendriform R 𝒮) (hγ : T.gamma = LinearMap.id)
  (hξ : T.xi = LinearMap.id)

/-- Specialization of an untwisted `BiHomSuperTridendriform` (`γ = ξ = id`) to
`TridendriformAlgebra`. -/
def toTridendriformAlgebra : TridendriformAlgebra R S where
  prec := T.dashv; succ := T.vdash; dot := T.botOp
  prec_prec' x y z := by simpa [hγ, hξ] using T.dashv_dashv_eq_dashv_add x y z
  prec_succ' x y z := by simpa [hγ, hξ] using T.vdash_dashv_eq_vdash_dashv x y z
  succ_succ' x y z := by simpa [hγ, hξ] using (T.add_vdash_eq_vdash_vdash x y z).symm
  dot_succ' x y z := by simpa [hγ, hξ] using T.vdash_botOp_eq_vdash_botOp x y z
  dot_prec' x y z := by simpa [hγ, hξ] using T.dashv_botOp_eq_botOp_vdash x y z
  prec_dot' x y z := by simpa [hγ, hξ] using T.botOp_dashv_eq_botOp_dashv x y z
  dot_dot' x y z := by simpa [hγ, hξ] using T.botOp_botOp_eq_botOp_botOp x y z

@[simp, grind =] theorem toTridendriformAlgebra_prec_apply (x y : S) :
    (T.toTridendriformAlgebra hγ hξ).prec x y = T.dashv x y := by rfl
@[simp, grind =] theorem toTridendriformAlgebra_succ_apply (x y : S) :
    (T.toTridendriformAlgebra hγ hξ).succ x y = T.vdash x y := by rfl
@[simp, grind =] theorem toTridendriformAlgebra_dot_apply (x y : S) :
    (T.toTridendriformAlgebra hγ hξ).dot x y = T.botOp x y := by rfl
end Untwisted

section FoldAndTotal
variable (T : BiHomSuperTridendriform R 𝒮)

/-- Right dendriform folding (`d ⊣' v = d ⊣ v`, `d ⊢' v = d ⊢ v + d ⊥ v`). -/
def toRightBiHomSuperDendriform : BiHomSuperDendriform R 𝒮 where
  dashv := T.dashv; vdash := T.vdash + T.botOp
  even_dashv := T.even_dashv; even_vdash := T.even_vdash.add T.even_botOp
  gamma := T.gamma; xi := T.xi
  even_gamma := T.even_gamma; even_xi := T.even_xi; gamma_comp_xi := T.gamma_comp_xi
  dashv_dashv_eq_dashv_add d q y := by
    simp only [LinearMap.add_apply]; rw [T.dashv_dashv_eq_dashv_add, add_assoc]
  vdash_dashv_eq_vdash_dashv d q y := by
    simp only [LinearMap.add_apply]
    rw [T.dashv.map_add₂, T.vdash_dashv_eq_vdash_dashv, T.botOp_dashv_eq_botOp_dashv]
  add_vdash_eq_vdash_vdash d q y := by
    simp only [LinearMap.add_apply]
    rw [← add_assoc, T.add_vdash_eq_vdash_vdash, T.botOp.map_add₂, T.botOp.map_add₂,
      T.dashv_botOp_eq_botOp_vdash, T.vdash_botOp_eq_vdash_botOp, T.botOp_botOp_eq_botOp_botOp]
    simp only [map_add]; abel

@[simp, grind =] theorem toRightBiHomSuperDendriform_dashv_apply (d v : S) :
    T.toRightBiHomSuperDendriform.dashv d v = T.dashv d v := by rfl
@[simp, grind =] theorem toRightBiHomSuperDendriform_vdash_apply (d v : S) :
    T.toRightBiHomSuperDendriform.vdash d v = T.vdash d v + T.botOp d v := by rfl
@[simp, grind =] theorem toRightBiHomSuperDendriform_gamma :
    T.toRightBiHomSuperDendriform.gamma = T.gamma := by rfl
@[simp, grind =] theorem toRightBiHomSuperDendriform_xi :
    T.toRightBiHomSuperDendriform.xi = T.xi := by rfl

/-- Left dendriform folding (`d ⊣' v = d ⊣ v + d ⊥ v`, `d ⊢' v = d ⊢ v`). -/
def toLeftBiHomSuperDendriform : BiHomSuperDendriform R 𝒮 where
  dashv := T.dashv + T.botOp; vdash := T.vdash
  even_dashv := T.even_dashv.add T.even_botOp; even_vdash := T.even_vdash
  gamma := T.gamma; xi := T.xi
  even_gamma := T.even_gamma; even_xi := T.even_xi; gamma_comp_xi := T.gamma_comp_xi
  dashv_dashv_eq_dashv_add d q y := by
    simp only [LinearMap.add_apply]
    rw [T.dashv.map_add₂, T.botOp.map_add₂, T.dashv_dashv_eq_dashv_add,
      T.botOp_dashv_eq_botOp_dashv, T.dashv_botOp_eq_botOp_vdash, T.botOp_botOp_eq_botOp_botOp]
    simp only [map_add]; abel
  vdash_dashv_eq_vdash_dashv d q y := by
    simp only [LinearMap.add_apply]
    rw [T.vdash_dashv_eq_vdash_dashv, T.vdash_botOp_eq_vdash_botOp, map_add]
  add_vdash_eq_vdash_vdash d q y := by
    simp only [LinearMap.add_apply]
    rw [add_right_comm (T.dashv d q) (T.botOp d q) (T.vdash d q), T.add_vdash_eq_vdash_vdash]

@[simp, grind =] theorem toLeftBiHomSuperDendriform_dashv_apply (d v : S) :
    T.toLeftBiHomSuperDendriform.dashv d v = T.dashv d v + T.botOp d v := by rfl
@[simp, grind =] theorem toLeftBiHomSuperDendriform_vdash_apply (d v : S) :
    T.toLeftBiHomSuperDendriform.vdash d v = T.vdash d v := by rfl
@[simp, grind =] theorem toLeftBiHomSuperDendriform_gamma :
    T.toLeftBiHomSuperDendriform.gamma = T.gamma := by rfl
@[simp, grind =] theorem toLeftBiHomSuperDendriform_xi :
    T.toLeftBiHomSuperDendriform.xi = T.xi := by rfl

/-- Total BiHom-associative superalgebra with product `d * v = d ⊢ v + d ⊣ v + d ⊥ v`. -/
def toBiHomSuperAlgebra : BiHomSuperAlgebra R 𝒮 where
  mul := T.vdash + T.dashv + T.botOp
  even_mul := (T.even_vdash.add T.even_dashv).add T.even_botOp
  gamma := T.gamma; xi := T.xi
  even_gamma := T.even_gamma; even_xi := T.even_xi; gamma_comp_xi := T.gamma_comp_xi
  mul_assoc_bihom d q y := by
    simp only [LinearMap.add_apply]
    have h1 : T.vdash (T.vdash d q + T.dashv d q + T.botOp d q) (T.xi y) =
        T.vdash (T.gamma d) (T.vdash q y) := by
      rw [add_comm (T.vdash d q) (T.dashv d q), T.add_vdash_eq_vdash_vdash]
    rw [T.vdash.map_add₂, T.vdash.map_add₂] at h1
    rw [T.vdash.map_add₂, T.vdash.map_add₂, T.dashv.map_add₂, T.dashv.map_add₂,
      T.botOp.map_add₂, T.botOp.map_add₂, h1, T.dashv_dashv_eq_dashv_add,
      T.vdash_dashv_eq_vdash_dashv, T.botOp_dashv_eq_botOp_dashv, T.dashv_botOp_eq_botOp_vdash,
      T.vdash_botOp_eq_vdash_botOp, T.botOp_botOp_eq_botOp_botOp]
    simp only [map_add]; abel

@[simp, grind =] theorem toBiHomSuperAlgebra_mul_apply (d v : S) :
    T.toBiHomSuperAlgebra.mul d v = T.vdash d v + T.dashv d v + T.botOp d v := by rfl
@[simp, grind =] theorem toBiHomSuperAlgebra_gamma :
    T.toBiHomSuperAlgebra.gamma = T.gamma := by rfl
@[simp, grind =] theorem toBiHomSuperAlgebra_xi :
    T.toBiHomSuperAlgebra.xi = T.xi := by rfl
end FoldAndTotal

end BiHomSuperTridendriform

end RotaBaxterTridendriform

/-! ### Involution twist-swapping isomorphism -/

section InvolutionSwap

namespace BiHomSuperTrialgebra

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}

/-- If `γ ∘ γ = id` and `γ ∘ ξ = id`, then `γ = ξ`. -/
theorem gamma_eq_xi_of_invol_comp_eq_id {T : BiHomSuperTrialgebra R 𝒮}
    (hγγ : T.gamma.comp T.gamma = LinearMap.id)
    (hγξ : T.gamma.comp T.xi = LinearMap.id) : T.gamma = T.xi := by
  ext x
  have h1 := LinearMap.congr_fun hγγ (T.xi x); have h2 := LinearMap.congr_fun hγξ x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2; rw [← h1, h2]

/-- If `γ ∘ γ = id` and `γ ∘ ξ = id`, then also `ξ ∘ ξ = id`. -/
theorem xi_comp_xi_of_invol_comp_eq_id {T : BiHomSuperTrialgebra R 𝒮}
    (hγγ : T.gamma.comp T.gamma = LinearMap.id)
    (hγξ : T.gamma.comp T.xi = LinearMap.id) : T.xi.comp T.xi = LinearMap.id := by
  rw [← gamma_eq_xi_of_invol_comp_eq_id hγγ hγξ, hγγ]

section Swap
variable (T : BiHomSuperTrialgebra R 𝒮) (h : T.gamma = T.xi)

/-- Swap the twists `gamma` and `xi` of a `BiHomSuperTrialgebra` given `T.gamma = T.xi`. -/
def withSwappedTwists : BiHomSuperTrialgebra R 𝒮 where
  dashv := T.dashv; vdash := T.vdash; botOp := T.botOp
  even_dashv := T.even_dashv; even_vdash := T.even_vdash; even_botOp := T.even_botOp
  gamma := T.xi; xi := T.gamma; even_gamma := T.even_xi; even_xi := T.even_gamma
  gamma_comp_xi := T.gamma_comp_xi.symm
  dashv_dashv_eq_dashv_dashv d q y := by simpa only [← h] using T.dashv_dashv_eq_dashv_dashv d q y
  dashv_dashv_eq_dashv_vdash d q y := by simpa only [← h] using T.dashv_dashv_eq_dashv_vdash d q y
  dashv_dashv_eq_dashv_botOp d q y := by simpa only [← h] using T.dashv_dashv_eq_dashv_botOp d q y
  vdash_dashv_eq_vdash_dashv d q y := by simpa only [← h] using T.vdash_dashv_eq_vdash_dashv d q y
  botOp_dashv_eq_botOp_dashv d q y := by simpa only [← h] using T.botOp_dashv_eq_botOp_dashv d q y
  dashv_vdash_eq_vdash_vdash d q y := by simpa only [← h] using T.dashv_vdash_eq_vdash_vdash d q y
  vdash_vdash_eq_vdash_vdash d q y := by simpa only [← h] using T.vdash_vdash_eq_vdash_vdash d q y
  botOp_vdash_eq_vdash_vdash d q y := by simpa only [← h] using T.botOp_vdash_eq_vdash_vdash d q y
  dashv_botOp_eq_botOp_vdash d q y := by simpa only [← h] using T.dashv_botOp_eq_botOp_vdash d q y
  vdash_botOp_eq_vdash_botOp d q y := by simpa only [← h] using T.vdash_botOp_eq_vdash_botOp d q y
  botOp_botOp_eq_botOp_botOp d q y := by simpa only [← h] using T.botOp_botOp_eq_botOp_botOp d q y

@[simp, grind =] theorem withSwappedTwists_dashv : (T.withSwappedTwists h).dashv = T.dashv := by rfl
@[simp, grind =] theorem withSwappedTwists_vdash : (T.withSwappedTwists h).vdash = T.vdash := by rfl
@[simp, grind =] theorem withSwappedTwists_botOp : (T.withSwappedTwists h).botOp = T.botOp := by rfl
@[simp, grind =] theorem withSwappedTwists_gamma : (T.withSwappedTwists h).gamma = T.xi := by rfl
@[simp, grind =] theorem withSwappedTwists_xi : (T.withSwappedTwists h).xi = T.gamma := by rfl
end Swap

section SwapEquiv
variable (T : BiHomSuperTrialgebra R 𝒮)
  (hγγ : T.gamma.comp T.gamma = LinearMap.id) (hγξ : T.gamma.comp T.xi = LinearMap.id)

/-- Isomorphism `T ≃ T.withSwappedTwists` when `γ ∘ γ = id` and `γ ∘ ξ = id`. -/
def swapTwistEquiv : BiHomSuperTrialgebraEquiv T
    (T.withSwappedTwists (T.gamma_eq_xi_of_invol_comp_eq_id hγγ hγξ)) where
  toLinearEquiv := LinearEquiv.refl R S
  homogeneous_toFun' := TauCeti.LinearMap.isHomogeneous_id 𝒮
  homogeneous_invFun' := TauCeti.LinearMap.isHomogeneous_id 𝒮
  map_gamma' x := by
    simpa only [LinearEquiv.refl_apply, withSwappedTwists_gamma] using
      LinearMap.congr_fun (T.gamma_eq_xi_of_invol_comp_eq_id hγγ hγξ) x
  map_xi' x := by
    simpa only [LinearEquiv.refl_apply, withSwappedTwists_xi] using
      (LinearMap.congr_fun (T.gamma_eq_xi_of_invol_comp_eq_id hγγ hγξ) x).symm
  map_dashv' _ _ := rfl; map_vdash' _ _ := rfl; map_botOp' _ _ := rfl

@[simp, grind =] theorem swapTwistEquiv_apply (x : S) : T.swapTwistEquiv hγγ hγξ x = x := by rfl
@[simp, grind =] theorem swapTwistEquiv_symm_apply (x : S) :
    (T.swapTwistEquiv hγγ hγξ).symm x = x :=
  (BiHomSuperTrialgebraEquiv.symm_apply_eq (T.swapTwistEquiv hγγ hγξ)).mpr (by simp)
end SwapEquiv

end BiHomSuperTrialgebra

end InvolutionSwap

/-! ### Hom-supertrialgebra Lie / right Hom-Leibniz brackets and specializations -/

section HomLieAndRightLeibniz

private lemma units_smul_l {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (φ : S →ₗ[R] S →ₗ[R] S) (u : ℤˣ) (x y : S) : φ (u • x) y = u • φ x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_r {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (φ : S →ₗ[R] S →ₗ[R] S) (u : ℤˣ) (x y : S) : φ x (u • y) = u • φ x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_lin {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (f : S →ₗ[R] S) (u : ℤˣ) (x : S) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma koszul_swap_l (i j k : ZMod 2) :
    koszulSign i j * (koszulSign j i * koszulSign j k) = koszulSign j k := by
  rw [← mul_assoc, koszulSign_comm j i, koszulSign_mul_self, one_mul]
private lemma koszul_swap_r (i j k : ZMod 2) :
    koszulSign j k * (koszulSign i j * koszulSign k j) = koszulSign i j := by
  rw [mul_left_comm, koszulSign_comm k j, koszulSign_mul_self, mul_one]

private lemma even_op_mem {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} {φ : S →ₗ[R] S →ₗ[R] S}
    (hφ : IsHomogeneousBilinearMap 𝒮 0 φ) {i j : ZMod 2} {x y : S}
    (hx : x ∈ 𝒮 i) (hy : y ∈ 𝒮 j) : φ x y ∈ 𝒮 (i + j) := by
  simpa only [add_zero] using hφ hx hy

private def superSkew {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]
    (φ ψ : S →ₗ[R] S →ₗ[R] S) : S →ₗ[R] S →ₗ[R] S :=
  LinearMap.mk₂ R (fun d v ↦ φ d v - ψ v (proj 𝒮 0 d) - ψ (parityTwist 𝒮 1 v) (proj 𝒮 1 d))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])

private lemma superSkew_mem {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮] (φ ψ : S →ₗ[R] S →ₗ[R] S)
    {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    superSkew 𝒮 φ ψ d v = φ d v - koszulSign i j • ψ v d := by
  change φ d v - ψ v (proj 𝒮 0 d) - ψ (parityTwist 𝒮 1 v) (proj 𝒮 1 d) = _
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒮 hd, proj_of_mem_ne 𝒮 hd (by decide : (0 : ZMod 2) ≠ 1),
      map_zero, sub_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne 𝒮 hd (by decide : (1 : ZMod 2) ≠ 0), proj_of_mem_same 𝒮 hd,
      map_zero, sub_zero, parityTwist_apply_of_mem 𝒮 1 hv, koszulSign_comm 1 j, units_smul_l]

private lemma superSkew_even {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} [DirectSum.Decomposition 𝒮] {φ ψ : S →ₗ[R] S →ₗ[R] S}
    (hφ : IsHomogeneousBilinearMap 𝒮 0 φ) (hψ : IsHomogeneousBilinearMap 𝒮 0 ψ) :
    IsHomogeneousBilinearMap 𝒮 0 (superSkew 𝒮 φ ψ) := fun i j d v hd hv ↦ by
  rw [superSkew_mem 𝒮 φ ψ hd hv]
  have h2 : ψ v d ∈ 𝒮 (i + j + 0) := by simpa only [add_comm j i] using hψ hv hd
  refine sub_mem (hφ hd hv) ?_
  rcases Int.units_eq_one_or (koszulSign i j) with h | h
  · simpa only [h, one_smul] using h2
  · simpa only [h, Units.neg_smul, one_smul] using neg_mem h2

private lemma superSkew_gamma {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} [DirectSum.Decomposition 𝒮] (γ : S →ₗ[R] S)
    (hγ : TauCeti.LinearMap.IsHomogeneous γ 𝒮 𝒮 0) (φ ψ : S →ₗ[R] S →ₗ[R] S)
    (hφ : ∀ a b, γ (φ a b) = φ (γ a) (γ b)) (hψ : ∀ a b, γ (ψ a b) = ψ (γ a) (γ b))
    (d v : S) : γ (superSkew 𝒮 φ ψ d v) = superSkew 𝒮 φ ψ (γ d) (γ v) := by
  have hhom : ∀ (i j : ZMod 2) (a b : S), a ∈ 𝒮 i → b ∈ 𝒮 j →
      γ (superSkew 𝒮 φ ψ a b) = superSkew 𝒮 φ ψ (γ a) (γ b) := fun i j a b ha hb ↦ by
    have ha' : γ a ∈ 𝒮 i := by simpa only [add_zero] using hγ.map_mem ha
    have hb' : γ b ∈ 𝒮 j := by simpa only [add_zero] using hγ.map_mem hb
    rw [superSkew_mem 𝒮 φ ψ ha hb, superSkew_mem 𝒮 φ ψ ha' hb', map_sub, units_smul_lin, hφ, hψ]
  rw [← proj_zero_add_proj_one 𝒮 d, ← proj_zero_add_proj_one 𝒮 v]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom 0 0 _ _ (proj_mem 𝒮 0 d) (proj_mem 𝒮 0 v),
    hhom 0 1 _ _ (proj_mem 𝒮 0 d) (proj_mem 𝒮 1 v),
    hhom 1 0 _ _ (proj_mem 𝒮 1 d) (proj_mem 𝒮 0 v),
    hhom 1 1 _ _ (proj_mem 𝒮 1 d) (proj_mem 𝒮 1 v)]

private lemma gamma_mem_bihom {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (T : BiHomSuperTrialgebra R 𝒮) {i : ZMod 2} {x : S}
    (hx : x ∈ 𝒮 i) : T.gamma x ∈ 𝒮 i := by simpa only [add_zero] using T.even_gamma.map_mem hx

namespace HomSuperTrialgebra

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
  (H : HomSuperTrialgebra R 𝒮)

/-- View a `HomSuperTrialgebra` as a `BiHomSuperTrialgebra` with `xi = gamma`. -/
def toBiHomSuperTrialgebra : BiHomSuperTrialgebra R 𝒮 where
  dashv := H.dashv; vdash := H.vdash; botOp := H.botOp
  even_dashv := H.even_dashv; even_vdash := H.even_vdash; even_botOp := H.even_botOp
  gamma := H.gamma; xi := H.gamma; even_gamma := H.even_gamma; even_xi := H.even_gamma
  gamma_comp_xi := rfl
  dashv_dashv_eq_dashv_dashv := H.dashv_dashv_eq_dashv_dashv
  dashv_dashv_eq_dashv_vdash := H.dashv_dashv_eq_dashv_vdash
  dashv_dashv_eq_dashv_botOp := H.dashv_dashv_eq_dashv_botOp
  vdash_dashv_eq_vdash_dashv := H.vdash_dashv_eq_vdash_dashv
  botOp_dashv_eq_botOp_dashv := H.botOp_dashv_eq_botOp_dashv
  dashv_vdash_eq_vdash_vdash := H.dashv_vdash_eq_vdash_vdash
  vdash_vdash_eq_vdash_vdash := H.vdash_vdash_eq_vdash_vdash
  botOp_vdash_eq_vdash_vdash := H.botOp_vdash_eq_vdash_vdash
  dashv_botOp_eq_botOp_vdash := H.dashv_botOp_eq_botOp_vdash
  vdash_botOp_eq_vdash_botOp := H.vdash_botOp_eq_vdash_botOp
  botOp_botOp_eq_botOp_botOp := H.botOp_botOp_eq_botOp_botOp

@[simp, grind =] theorem toBiHomSuperTrialgebra_dashv :
    H.toBiHomSuperTrialgebra.dashv = H.dashv := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_vdash :
    H.toBiHomSuperTrialgebra.vdash = H.vdash := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_botOp :
    H.toBiHomSuperTrialgebra.botOp = H.botOp := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_gamma :
    H.toBiHomSuperTrialgebra.gamma = H.gamma := by rfl
@[simp, grind =] theorem toBiHomSuperTrialgebra_xi :
    H.toBiHomSuperTrialgebra.xi = H.gamma := by rfl

end HomSuperTrialgebra

namespace BiHomSuperTrialgebra

section ToHom
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
  (T : BiHomSuperTrialgebra R 𝒮) (hT : T.IsMultiplicative) (hγξ : T.gamma = T.xi)

/-- Any multiplicative `BiHomSuperTrialgebra` with `T.gamma = T.xi` induces a
`HomSuperTrialgebra`. -/
def toHomSuperTrialgebraOfEq : HomSuperTrialgebra R 𝒮 where
  dashv := T.dashv; vdash := T.vdash; botOp := T.botOp
  even_dashv := T.even_dashv; even_vdash := T.even_vdash; even_botOp := T.even_botOp
  gamma := T.gamma; even_gamma := T.even_gamma
  gamma_dashv := hT.gamma_dashv; gamma_vdash := hT.gamma_vdash; gamma_botOp := hT.gamma_botOp
  dashv_dashv_eq_dashv_dashv d q y := by simpa only [← hγξ] using T.dashv_dashv_eq_dashv_dashv d q y
  dashv_dashv_eq_dashv_vdash d q y := by simpa only [← hγξ] using T.dashv_dashv_eq_dashv_vdash d q y
  dashv_dashv_eq_dashv_botOp d q y := by simpa only [← hγξ] using T.dashv_dashv_eq_dashv_botOp d q y
  vdash_dashv_eq_vdash_dashv d q y := by simpa only [← hγξ] using T.vdash_dashv_eq_vdash_dashv d q y
  botOp_dashv_eq_botOp_dashv d q y := by simpa only [← hγξ] using T.botOp_dashv_eq_botOp_dashv d q y
  dashv_vdash_eq_vdash_vdash d q y := by simpa only [← hγξ] using T.dashv_vdash_eq_vdash_vdash d q y
  vdash_vdash_eq_vdash_vdash d q y := by simpa only [← hγξ] using T.vdash_vdash_eq_vdash_vdash d q y
  botOp_vdash_eq_vdash_vdash d q y := by simpa only [← hγξ] using T.botOp_vdash_eq_vdash_vdash d q y
  dashv_botOp_eq_botOp_vdash d q y := by simpa only [← hγξ] using T.dashv_botOp_eq_botOp_vdash d q y
  vdash_botOp_eq_vdash_botOp d q y := by simpa only [← hγξ] using T.vdash_botOp_eq_vdash_botOp d q y
  botOp_botOp_eq_botOp_botOp d q y := by simpa only [← hγξ] using T.botOp_botOp_eq_botOp_botOp d q y

@[simp, grind =] theorem toHomSuperTrialgebraOfEq_dashv :
    (T.toHomSuperTrialgebraOfEq hT hγξ).dashv = T.dashv := by rfl
@[simp, grind =] theorem toHomSuperTrialgebraOfEq_vdash :
    (T.toHomSuperTrialgebraOfEq hT hγξ).vdash = T.vdash := by rfl
@[simp, grind =] theorem toHomSuperTrialgebraOfEq_botOp :
    (T.toHomSuperTrialgebraOfEq hT hγξ).botOp = T.botOp := by rfl
@[simp, grind =] theorem toHomSuperTrialgebraOfEq_gamma :
    (T.toHomSuperTrialgebraOfEq hT hγξ).gamma = T.gamma := by rfl
end ToHom

section StarAndBracket
variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
  [DirectSum.Decomposition 𝒮] (T : BiHomSuperTrialgebra R 𝒮)

/-- Graded binary product `d * v = d ⊣ v - (-1)^{|d||v|} v ⊢ d` on a `BiHomSuperTrialgebra`. -/
def bihomStarOp : S →ₗ[R] S →ₗ[R] S := superSkew 𝒮 T.dashv T.vdash
/-- Definitional unfolding of `BiHomSuperTrialgebra.bihomStarOp`. -/
theorem bihomStarOp_def (d v : S) :
    T.bihomStarOp d v =
      T.dashv d v - T.vdash v (proj 𝒮 0 d) - T.vdash (parityTwist 𝒮 1 v) (proj 𝒮 1 d) := by rfl
/-- Evaluation of `BiHomSuperTrialgebra.bihomStarOp` on homogeneous elements. -/
theorem bihomStarOp_apply_of_mem {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    T.bihomStarOp d v = T.dashv d v - koszulSign i j • T.vdash v d :=
  superSkew_mem 𝒮 T.dashv T.vdash hd hv
/-- `T.bihomStarOp` is homogeneous of even parity `0`. -/
theorem even_bihomStarOp : IsHomogeneousBilinearMap 𝒮 0 T.bihomStarOp :=
  superSkew_even T.even_dashv T.even_vdash

/-- Graded supercommutator `[d, v] = d ⊥ v - (-1)^{|d||v|} v ⊥ d` on a `BiHomSuperTrialgebra`. -/
def bihomBracketOp : S →ₗ[R] S →ₗ[R] S := superSkew 𝒮 T.botOp T.botOp
/-- Definitional unfolding of `BiHomSuperTrialgebra.bihomBracketOp`. -/
theorem bihomBracketOp_def (d v : S) :
    T.bihomBracketOp d v =
      T.botOp d v - T.botOp v (proj 𝒮 0 d) - T.botOp (parityTwist 𝒮 1 v) (proj 𝒮 1 d) := by rfl
/-- Evaluation of `BiHomSuperTrialgebra.bihomBracketOp` on homogeneous elements. -/
theorem bihomBracketOp_apply_of_mem {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    T.bihomBracketOp d v = T.botOp d v - koszulSign i j • T.botOp v d :=
  superSkew_mem 𝒮 T.botOp T.botOp hd hv
/-- `T.bihomBracketOp` is homogeneous of even parity `0`. -/
theorem even_bihomBracketOp : IsHomogeneousBilinearMap 𝒮 0 T.bihomBracketOp :=
  superSkew_even T.even_botOp T.even_botOp

/-- Graded skew-symmetry of `T.bihomBracketOp`. -/
theorem bihomBracketOp_skew {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    T.bihomBracketOp d v = -(koszulSign i j • T.bihomBracketOp v d) := by
  rw [bihomBracketOp_apply_of_mem T hd hv, bihomBracketOp_apply_of_mem T hv hd,
    smul_sub, smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul, neg_sub]

/-- Graded Hom-Jacobi identity for `T.bihomBracketOp` when `T.gamma = T.xi`. -/
theorem bihomBracketOp_jacobi (hγξ : T.gamma = T.xi) {i j : ZMod 2} {d q : S} (y : S)
    (hd : d ∈ 𝒮 i) (hq : q ∈ 𝒮 j) :
    T.bihomBracketOp (T.gamma d) (T.bihomBracketOp q y) =
      T.bihomBracketOp (T.bihomBracketOp d q) (T.gamma y) +
        koszulSign i j • T.bihomBracketOp (T.gamma q) (T.bihomBracketOp d y) := by
  have hb : ∀ a b c : S, T.botOp (T.botOp a b) (T.gamma c) = T.botOp (T.gamma a) (T.botOp b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.botOp_botOp_eq_botOp_botOp a b c
  have hmem : ∀ {k : ZMod 2} {w : S}, w ∈ 𝒮 k →
      T.bihomBracketOp (T.gamma d) (T.bihomBracketOp q w) =
        T.bihomBracketOp (T.bihomBracketOp d q) (T.gamma w) +
          koszulSign i j • T.bihomBracketOp (T.gamma q) (T.bihomBracketOp d w) := fun {k w} hw ↦ by
    rw [bihomBracketOp_apply_of_mem T (gamma_mem_bihom T hd)
        (even_op_mem T.even_bihomBracketOp hq hw),
      bihomBracketOp_apply_of_mem T hq hw,
      bihomBracketOp_apply_of_mem T (even_op_mem T.even_bihomBracketOp hd hq)
        (gamma_mem_bihom T hw),
      bihomBracketOp_apply_of_mem T hd hq,
      bihomBracketOp_apply_of_mem T (gamma_mem_bihom T hq)
        (even_op_mem T.even_bihomBracketOp hd hw),
      bihomBracketOp_apply_of_mem T hd hw]
    simp only [map_sub, LinearMap.sub_apply, units_smul_r, units_smul_l, smul_sub, smul_smul,
      koszulSign_add_right, koszulSign_add_left, hb]
    rw [koszul_swap_l i j k, ← mul_assoc _ _ (koszulSign i k), koszul_swap_l i j k,
      show koszulSign i j * koszulSign i k * koszulSign j k =
        koszulSign i k * koszulSign j k * koszulSign i j by ac_rfl,
      mul_comm (koszulSign j k) (koszulSign i k)]
    abel
  rw [← proj_zero_add_proj_one 𝒮 y]; simp only [map_add, smul_add]
  rw [hmem (proj_mem 𝒮 0 y), hmem (proj_mem 𝒮 1 y)]; abel

/-- Graded right Hom-Leibniz identity for `T.bihomStarOp` when `T.gamma = T.xi`. -/
theorem bihomStarOp_hom_leibniz (hγξ : T.gamma = T.xi) (d : S) {j k : ZMod 2} {q y : S}
    (hq : q ∈ 𝒮 j) (hy : y ∈ 𝒮 k) :
    T.bihomStarOp (T.bihomStarOp d q) (T.gamma y) =
      T.bihomStarOp (T.gamma d) (T.bihomStarOp q y) +
        koszulSign j k • T.bihomStarOp (T.bihomStarOp d y) (T.gamma q) := by
  have hdd : ∀ a b c, T.dashv (T.dashv a b) (T.gamma c) = T.dashv (T.gamma a) (T.dashv b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.dashv_dashv_eq_dashv_dashv a b c
  have hdv : ∀ a b c, T.dashv (T.dashv a b) (T.gamma c) = T.dashv (T.gamma a) (T.vdash b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.dashv_dashv_eq_dashv_vdash a b c
  have hvd : ∀ a b c, T.dashv (T.vdash a b) (T.gamma c) = T.vdash (T.gamma a) (T.dashv b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.vdash_dashv_eq_vdash_dashv a b c
  have hdvv : ∀ a b c, T.vdash (T.dashv a b) (T.gamma c) = T.vdash (T.gamma a) (T.vdash b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.dashv_vdash_eq_vdash_vdash a b c
  have hvv : ∀ a b c, T.vdash (T.vdash a b) (T.gamma c) = T.vdash (T.gamma a) (T.vdash b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.vdash_vdash_eq_vdash_vdash a b c
  have hmem : ∀ {i : ZMod 2} {a : S}, a ∈ 𝒮 i →
      T.bihomStarOp (T.bihomStarOp a q) (T.gamma y) =
        T.bihomStarOp (T.gamma a) (T.bihomStarOp q y) +
          koszulSign j k • T.bihomStarOp (T.bihomStarOp a y) (T.gamma q) := fun {i a} ha ↦ by
    rw [bihomStarOp_apply_of_mem T (even_op_mem T.even_bihomStarOp ha hq) (gamma_mem_bihom T hy),
      bihomStarOp_apply_of_mem T ha hq,
      bihomStarOp_apply_of_mem T (gamma_mem_bihom T ha) (even_op_mem T.even_bihomStarOp hq hy),
      bihomStarOp_apply_of_mem T hq hy,
      bihomStarOp_apply_of_mem T (even_op_mem T.even_bihomStarOp ha hy) (gamma_mem_bihom T hq),
      bihomStarOp_apply_of_mem T ha hy]
    simp only [map_sub, LinearMap.sub_apply, units_smul_r, units_smul_l, smul_sub, smul_smul,
      koszulSign_add_left, koszulSign_add_right]
    rw [hdd a q y, hvd q a y, hdv a y q, hvd y a q, hdvv q y a, hvv y q a,
      koszul_swap_r i j k, ← mul_assoc _ _ (koszulSign i k), koszul_swap_r i j k,
      show koszulSign i k * koszulSign j k * koszulSign i j =
        koszulSign i j * koszulSign i k * koszulSign j k by ac_rfl,
      mul_comm (koszulSign j k) (koszulSign i k)]
    abel
  rw [← proj_zero_add_proj_one 𝒮 d]; simp only [map_add, LinearMap.add_apply, smul_add]
  rw [hmem (proj_mem 𝒮 0 d), hmem (proj_mem 𝒮 1 d)]; abel

/-- Compatibility between `T.bihomBracketOp` and `T.bihomStarOp` when `T.gamma = T.xi`. -/
theorem bihomBracketOp_bihomStarOp_compat (hγξ : T.gamma = T.xi) (d : S) {j k : ZMod 2}
    {v r : S} (hv : v ∈ 𝒮 j) (hr : r ∈ 𝒮 k) :
    T.bihomStarOp (T.bihomBracketOp d v) (T.gamma r) =
      T.bihomBracketOp (T.gamma d) (T.bihomStarOp v r) +
        koszulSign j k • T.bihomBracketOp (T.bihomStarOp d r) (T.gamma v) := by
  have hbd : ∀ a b c, T.dashv (T.botOp a b) (T.gamma c) = T.botOp (T.gamma a) (T.dashv b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.botOp_dashv_eq_botOp_dashv a b c
  have hdb : ∀ a b c, T.botOp (T.dashv a b) (T.gamma c) = T.botOp (T.gamma a) (T.vdash b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.dashv_botOp_eq_botOp_vdash a b c
  have hvb : ∀ a b c, T.botOp (T.vdash a b) (T.gamma c) = T.vdash (T.gamma a) (T.botOp b c) :=
    fun a b c ↦ by simpa only [← hγξ] using T.vdash_botOp_eq_vdash_botOp a b c
  have hmem : ∀ {i : ZMod 2} {a : S}, a ∈ 𝒮 i →
      T.bihomStarOp (T.bihomBracketOp a v) (T.gamma r) =
        T.bihomBracketOp (T.gamma a) (T.bihomStarOp v r) +
          koszulSign j k • T.bihomBracketOp (T.bihomStarOp a r) (T.gamma v) := fun {i a} ha ↦ by
    rw [bihomStarOp_apply_of_mem T (even_op_mem T.even_bihomBracketOp ha hv)
        (gamma_mem_bihom T hr),
      bihomBracketOp_apply_of_mem T ha hv,
      bihomBracketOp_apply_of_mem T (gamma_mem_bihom T ha) (even_op_mem T.even_bihomStarOp hv hr),
      bihomStarOp_apply_of_mem T hv hr,
      bihomBracketOp_apply_of_mem T (even_op_mem T.even_bihomStarOp ha hr) (gamma_mem_bihom T hv),
      bihomStarOp_apply_of_mem T ha hr]
    simp only [map_sub, LinearMap.sub_apply, units_smul_r, units_smul_l, smul_sub, smul_smul,
      koszulSign_add_left, koszulSign_add_right]
    rw [hbd a v r, hbd v a r, hdb a r v, hdb v r a, ← hvb r a v, ← hvb r v a,
      koszul_swap_r i j k, ← mul_assoc _ _ (koszulSign i k), koszul_swap_r i j k,
      show koszulSign i k * koszulSign j k * koszulSign i j =
        koszulSign i j * koszulSign i k * koszulSign j k by ac_rfl,
      mul_comm (koszulSign j k) (koszulSign i k)]
    abel
  rw [← proj_zero_add_proj_one 𝒮 d]; simp only [map_add, LinearMap.add_apply, smul_add]
  rw [hmem (proj_mem 𝒮 0 d), hmem (proj_mem 𝒮 1 d)]; abel

end StarAndBracket
end BiHomSuperTrialgebra

namespace HomSuperTrialgebra

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
  [DirectSum.Decomposition 𝒮] (H : HomSuperTrialgebra R 𝒮)

/-- Graded right Hom-Leibniz product `d * v = d ⊣ v - (-1)^{|d||v|} v ⊢ d`. -/
def rightLeibnizOp : S →ₗ[R] S →ₗ[R] S := H.toBiHomSuperTrialgebra.bihomStarOp
/-- Graded Hom-Lie superbracket `[d, v] = d ⊥ v - (-1)^{|d||v|} v ⊥ d`. -/
def homLieBracket : S →ₗ[R] S →ₗ[R] S := H.toBiHomSuperTrialgebra.bihomBracketOp
/-- Pointwise evaluation of `H.rightLeibnizOp` on homogeneous elements. -/
theorem rightLeibnizOp_apply_of_mem {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    H.rightLeibnizOp d v = H.dashv d v - koszulSign i j • H.vdash v d :=
  H.toBiHomSuperTrialgebra.bihomStarOp_apply_of_mem hd hv
/-- Pointwise evaluation of `H.homLieBracket` on homogeneous elements. -/
theorem homLieBracket_apply_of_mem {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    H.homLieBracket d v = H.botOp d v - koszulSign i j • H.botOp v d :=
  H.toBiHomSuperTrialgebra.bihomBracketOp_apply_of_mem hd hv
/-- `H.rightLeibnizOp` is homogeneous of even parity `0`. -/
theorem even_rightLeibnizOp : IsHomogeneousBilinearMap 𝒮 0 H.rightLeibnizOp :=
  H.toBiHomSuperTrialgebra.even_bihomStarOp
/-- `H.homLieBracket` is homogeneous of even parity `0`. -/
theorem even_homLieBracket : IsHomogeneousBilinearMap 𝒮 0 H.homLieBracket :=
  H.toBiHomSuperTrialgebra.even_bihomBracketOp
/-- `H.gamma` preserves `H.rightLeibnizOp`. -/
theorem gamma_rightLeibnizOp (d v : S) :
    H.gamma (H.rightLeibnizOp d v) = H.rightLeibnizOp (H.gamma d) (H.gamma v) :=
  superSkew_gamma H.gamma H.even_gamma H.dashv H.vdash H.gamma_dashv H.gamma_vdash d v
/-- `H.gamma` preserves `H.homLieBracket`. -/
theorem gamma_homLieBracket (d v : S) :
    H.gamma (H.homLieBracket d v) = H.homLieBracket (H.gamma d) (H.gamma v) :=
  superSkew_gamma H.gamma H.even_gamma H.botOp H.botOp H.gamma_botOp H.gamma_botOp d v
/-- Graded skew-symmetry of `H.homLieBracket`. -/
theorem homLieBracket_skew {i j : ZMod 2} {d v : S} (hd : d ∈ 𝒮 i) (hv : v ∈ 𝒮 j) :
    H.homLieBracket d v = -(koszulSign i j • H.homLieBracket v d) :=
  H.toBiHomSuperTrialgebra.bihomBracketOp_skew hd hv
/-- Graded Hom-Jacobi identity for `H.homLieBracket`. -/
theorem homLieBracket_jacobi {i j : ZMod 2} {d q : S} (y : S) (hd : d ∈ 𝒮 i) (hq : q ∈ 𝒮 j) :
    H.homLieBracket (H.gamma d) (H.homLieBracket q y) =
      H.homLieBracket (H.homLieBracket d q) (H.gamma y) +
        koszulSign i j • H.homLieBracket (H.gamma q) (H.homLieBracket d y) :=
  H.toBiHomSuperTrialgebra.bihomBracketOp_jacobi rfl y hd hq
/-- Graded right Hom-Leibniz identity for `H.rightLeibnizOp`. -/
theorem rightLeibnizOp_hom_leibniz (d : S) {j k : ZMod 2} {q y : S} (hq : q ∈ 𝒮 j)
    (hy : y ∈ 𝒮 k) :
    H.rightLeibnizOp (H.rightLeibnizOp d q) (H.gamma y) =
      H.rightLeibnizOp (H.gamma d) (H.rightLeibnizOp q y) +
        koszulSign j k • H.rightLeibnizOp (H.rightLeibnizOp d y) (H.gamma q) :=
  H.toBiHomSuperTrialgebra.bihomStarOp_hom_leibniz rfl d hq hy
/-- Compatibility between `H.homLieBracket` and `H.rightLeibnizOp`. -/
theorem homLieBracket_rightLeibnizOp_compat (d : S) {j k : ZMod 2} {v r : S} (hv : v ∈ 𝒮 j)
    (hr : r ∈ 𝒮 k) :
    H.rightLeibnizOp (H.homLieBracket d v) (H.gamma r) =
      H.homLieBracket (H.gamma d) (H.rightLeibnizOp v r) +
        koszulSign j k • H.homLieBracket (H.rightLeibnizOp d r) (H.gamma v) :=
  H.toBiHomSuperTrialgebra.bihomBracketOp_bihomStarOp_compat rfl d hv hr

end HomSuperTrialgebra

namespace AssocSuperTrialgebra

variable {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S] {𝒮 : ZMod 2 → Submodule R S}
  [DirectSum.Decomposition 𝒮] (A : AssocSuperTrialgebra R 𝒮)

/-- Every associative supertrialgebra `A` carries a `LieSuperalgebra` structure under
`[d, v] = d ⊥ v - (-1)^{|d||v|} v ⊥ d`. -/
@[instance_reducible]
def toLieSuperalgebra : LieSuperalgebra R 𝒮 where
  bracket := A.toHomSuperTrialgebra.homLieBracket
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦
    even_op_mem A.toHomSuperTrialgebra.even_homLieBracket hx hy
  bracket_skew := fun {_ _ _ _} hx hy ↦ A.toHomSuperTrialgebra.homLieBracket_skew hx hy
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ by
    simpa only [toHomSuperTrialgebra_gamma, LinearMap.id_apply] using
      A.toHomSuperTrialgebra.homLieBracket_jacobi z hx hy

/-- Pointwise bracket of `A.toLieSuperalgebra` equals `A.toHomSuperTrialgebra.homLieBracket`. -/
theorem toLieSuperalgebra_bracket_apply (d v : S) :
    A.toLieSuperalgebra.bracket d v = A.toHomSuperTrialgebra.homLieBracket d v := by rfl

/-- The even subspace `↥(𝒮 0)` of `A` carries a `RightLeibnizRing` structure via
`A.toHomSuperTrialgebra.rightLeibnizOp`. -/
@[instance_reducible]
def evenRightLeibnizRing : RightLeibnizRing ↥(𝒮 0) where
  bracket x y := ⟨A.toHomSuperTrialgebra.rightLeibnizOp x y,
    even_op_mem A.toHomSuperTrialgebra.even_rightLeibnizOp x.2 y.2⟩
  add_lie _ _ _ := Subtype.ext (by simp)
  lie_add _ _ _ := Subtype.ext (by simp)
  lie_leibniz x y z := Subtype.ext <| by
    have h := A.toHomSuperTrialgebra.rightLeibnizOp_hom_leibniz (x : S) y.2 z.2
    simp only [toHomSuperTrialgebra_gamma, LinearMap.id_apply, koszulSign_zero_left,
      one_smul] at h
    exact eq_sub_of_add_eq h.symm

/-- Coercion of the bracket on `↥(𝒮 0)` for `A.evenRightLeibnizRing`. -/
theorem coe_evenRightLeibniz_bracket (x y : ↥(𝒮 0)) :
    let _ := A.evenRightLeibnizRing
    ((⁅x, y⁆ : ↥(𝒮 0)) : S) = A.toHomSuperTrialgebra.rightLeibnizOp x y := by rfl

/-- On `↥(𝒮 0)`, the right Leibniz bracket reduces to `A.dashv x y - A.vdash y x`. -/
theorem evenRightLeibniz_bracket_eq_sub (x y : ↥(𝒮 0)) :
    let _ := A.evenRightLeibnizRing
    ((⁅x, y⁆ : ↥(𝒮 0)) : S) = A.dashv x y - A.vdash y x := by
  have hcoe := A.coe_evenRightLeibniz_bracket x y; dsimp only at hcoe ⊢
  rw [hcoe, HomSuperTrialgebra.rightLeibnizOp_apply_of_mem _ x.2 y.2,
    koszulSign_zero_left, one_smul, toHomSuperTrialgebra_dashv, toHomSuperTrialgebra_vdash]

/-- The even subspace `↥(𝒮 0)` of `A` carries a `RightLeibnizAlgebra R ↥(𝒮 0)` structure
directly with `A.toHomSuperTrialgebra`. -/
@[instance_reducible]
def evenRightLeibnizAlgebra :
    let _ := A.evenRightLeibnizRing
    RightLeibnizAlgebra R ↥(𝒮 0) :=
  let _ := A.evenRightLeibnizRing
  { smul_lie := fun r x y ↦ Subtype.ext (by simp [A.coe_evenRightLeibniz_bracket]),
    lie_smul := fun r x y ↦ Subtype.ext (by simp [A.coe_evenRightLeibniz_bracket]) }

/-- Whenever `d ∈ 𝒮 0` satisfies `A.dashv d d ≠ A.vdash d d`, `evenRightLeibnizAlgebra` is
genuinely non-Lie (`⁅x, x⁆ ≠ 0`). -/
theorem exists_lie_self_ne_zero_evenRightLeibnizAlgebra {d : S} (hd : d ∈ 𝒮 0)
    (hne : A.dashv d d ≠ A.vdash d d) :
    let _ := A.evenRightLeibnizRing
    ∃ x : ↥(𝒮 0), ⁅x, x⁆ ≠ 0 := by
  refine ⟨⟨d, hd⟩, fun h ↦ hne ?_⟩
  have hsub := A.evenRightLeibniz_bracket_eq_sub ⟨d, hd⟩ ⟨d, hd⟩; dsimp only at hsub
  exact sub_eq_zero.mp (hsub.symm.trans (congrArg Subtype.val h))

end AssocSuperTrialgebra

end HomLieAndRightLeibniz

/-! ### Non-vacuity and non-degeneracy witnesses -/

section Witnesses

private def ncatLeft (R : Type*) [CommRing R] :
    ((R × R) × R) →ₗ[R] ((R × R) × R) →ₗ[R] ((R × R) × R) :=
  LinearMap.mk₂ R (fun x y ↦ ((x.1.1 * y.1.1, x.1.2 * y.1.1), x.2 * y.1.1))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp <;> ring)

private lemma ncatLeft_even (R : Type*) [CommRing R] :
    IsHomogeneousBilinearMap (prodGrading R (R × R) R) 0 (ncatLeft R) := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [mem_prodGrading_zero_iff] at hx; simp [ncatLeft, hx]
  · rw [mem_prodGrading_one_iff] at hy; have h1 : y.1 = (0, 0) := hy; simp [ncatLeft, h1]
  · rw [mem_prodGrading_one_iff] at hx; have h1 : x.1 = (0, 0) := hx; simp [ncatLeft, h1]
  · rw [mem_prodGrading_one_iff] at hx hy; have h1 : x.1 = (0, 0) := hx
    have h2 : y.1 = (0, 0) := hy
    rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, mem_prodGrading_zero_iff]
    simp [ncatLeft, h1, h2]

/-- Non-commutative `AssocSuperTrialgebra` on `((R × R) × R, prodGrading R (R × R) R)`. -/
def nonCommAssocTrialgebra (R : Type*) [CommRing R] :
    AssocSuperTrialgebra R (prodGrading R (R × R) R) where
  dashv := ncatLeft R
  vdash := LinearMap.mk₂ R (fun x y ↦ ((x.1.1 * y.1.1, 0), 0))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
  botOp := ncatLeft R
  even_dashv := ncatLeft_even R
  even_vdash i j x y hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp
    · rw [mem_prodGrading_one_iff] at hy; have h1 : y.1 = (0, 0) := hy; simp [h1]
    · rw [mem_prodGrading_one_iff] at hx; have h1 : x.1 = (0, 0) := hx; simp [h1]
    · rw [mem_prodGrading_one_iff] at hx; have h1 : x.1 = (0, 0) := hx
      rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, mem_prodGrading_zero_iff]; simp [h1]
  even_botOp := ncatLeft_even R
  dashv_dashv_eq_dashv_dashv _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  dashv_dashv_eq_dashv_vdash _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  dashv_dashv_eq_dashv_botOp _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  vdash_dashv_eq_vdash_dashv _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  botOp_dashv_eq_botOp_dashv _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  dashv_vdash_eq_vdash_vdash _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  vdash_vdash_eq_vdash_vdash _ _ _ := by ext <;> simp [mul_assoc]
  botOp_vdash_eq_vdash_vdash _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  dashv_botOp_eq_botOp_vdash _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  vdash_botOp_eq_vdash_botOp _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]
  botOp_botOp_eq_botOp_botOp _ _ _ := by ext <;> simp [ncatLeft, mul_assoc]

@[simp, grind =] theorem nonCommAssocTrialgebra_dashv_apply {R : Type*} [CommRing R]
    (x y : (R × R) × R) :
    (nonCommAssocTrialgebra R).dashv x y = ((x.1.1 * y.1.1, x.1.2 * y.1.1), x.2 * y.1.1) := by rfl
@[simp, grind =] theorem nonCommAssocTrialgebra_vdash_apply {R : Type*} [CommRing R]
    (x y : (R × R) × R) :
    (nonCommAssocTrialgebra R).vdash x y = ((x.1.1 * y.1.1, 0), 0) := by rfl
@[simp, grind =] theorem nonCommAssocTrialgebra_botOp_apply {R : Type*} [CommRing R]
    (x y : (R × R) × R) :
    (nonCommAssocTrialgebra R).botOp x y = ((x.1.1 * y.1.1, x.1.2 * y.1.1), x.2 * y.1.1) := by rfl

/-- Over `ℚ`, the Rota–Baxter construction on `prodBiHomSuperAlgebra ℚ` and
`RotaBaxter.fstProjProd ℚ` yields a nontrivial `BiHomSuperTridendriform` and `TridendriformAlgebra`
with distinct dendriform foldings and nontrivial total multiplication. -/
theorem witness_prodFstProj_tridendriform :
    let T := (isRotaBaxterOp_fstProjProd ℚ).toBiHomSuperTridendriform
    let A := T.toTridendriformAlgebra
      ((isRotaBaxterOp_fstProjProd ℚ).toBiHomSuperTridendriform_gamma.trans
        (prodBiHomSuperAlgebra_gamma ℚ))
      ((isRotaBaxterOp_fstProjProd ℚ).toBiHomSuperTridendriform_xi.trans
        (prodBiHomSuperAlgebra_xi ℚ))
    T.dashv ≠ 0 ∧ T.botOp ≠ 0 ∧ T.botOp ≠ T.dashv ∧ A.prec (1, 1) (1, 1) = (1, 0) ∧
      T.toRightBiHomSuperDendriform.dashv ≠ T.toRightBiHomSuperDendriform.vdash ∧
      T.toLeftBiHomSuperDendriform.dashv ≠ T.toLeftBiHomSuperDendriform.vdash ∧
      T.toBiHomSuperAlgebra.mul (1, 1) (1, 1) = (1, -1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h1 := congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (1, 1)) (1, 1))
    simp [RotaBaxter.fstProjProd_apply] at h1
  · have h1 := congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (1, 1)) (1, 1))
    simp at h1
  · have h1 := congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (1, 1)) (1, 1))
    simp [RotaBaxter.fstProjProd_apply] at h1; norm_num at h1
  · simp [RotaBaxter.fstProjProd_apply]
  · have h1 := congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (0, 1)) (1, 1))
    simp [RotaBaxter.fstProjProd_apply] at h1
  · have h1 := congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (1, 1)) (0, 1))
    simp [RotaBaxter.fstProjProd_apply] at h1
  · ext <;> simp [RotaBaxter.fstProjProd_apply]

/-- `twistDualNumTrialgebra ℚ (-1) (-1)` satisfies `γ ∘ γ = id`, `γ ∘ ξ = id`, and `γ ≠ id`,
witnessing a nontrivial involution twist-swap isomorphism. -/
theorem witness_swapTwistEquiv_rat :
    let T := twistDualNumTrialgebra ℚ (-1) (-1)
    T.gamma.comp T.gamma = LinearMap.id ∧ T.gamma.comp T.xi = LinearMap.id ∧
      T.gamma ≠ LinearMap.id := by
  refine ⟨LinearMap.ext fun _ ↦ by ext <;> simp, LinearMap.ext fun _ ↦ by ext <;> simp, ?_⟩
  intro h
  have h1 := congrArg (fun z ↦ z.1.2) (LinearMap.congr_fun h (((0 : ℚ), 1), (0, 0)))
  norm_num at h1

/-- On `stdDualNumTrialgebra ℚ`, `dashv ≠ -vdash.flip` holds; on `nonCommAssocTrialgebra ℚ`,
both `homLieBracket` and `rightLeibnizOp` are nonzero and `evenRightLeibnizAlgebra` is non-Lie. -/
theorem witness_homLie_and_nonLie_evenRightLeibniz :
    (stdDualNumTrialgebra ℚ).dashv ≠ -(stdDualNumTrialgebra ℚ).vdash.flip ∧
      (nonCommAssocTrialgebra ℚ).toHomSuperTrialgebra.homLieBracket ≠ 0 ∧
      (nonCommAssocTrialgebra ℚ).toHomSuperTrialgebra.rightLeibnizOp ≠ 0 ∧
      (let _ := (nonCommAssocTrialgebra ℚ).evenRightLeibnizRing
       ∃ x : ↥(prodGrading ℚ (ℚ × ℚ) ℚ 0), ⁅x, x⁆ ≠ 0) := by
  let A := nonCommAssocTrialgebra ℚ
  let u : (ℚ × ℚ) × ℚ := ((1, 0), 0)
  let v : (ℚ × ℚ) × ℚ := ((0, 0), 1)
  let w : (ℚ × ℚ) × ℚ := ((1, 1), 0)
  have hu : u ∈ prodGrading ℚ (ℚ × ℚ) ℚ 0 := by simp [u]
  have hv : v ∈ prodGrading ℚ (ℚ × ℚ) ℚ 1 := by simp [v]
  have hw : w ∈ prodGrading ℚ (ℚ × ℚ) ℚ 0 := by simp [w]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have hval := congrArg (fun z ↦ z.1.1)
      (LinearMap.congr_fun (LinearMap.congr_fun h ((1, 0), (0, 0))) ((1, 0), (0, 0)))
    simp at hval; norm_num at hval
  · have hbr := LinearMap.congr_fun (LinearMap.congr_fun h u) v
    rw [HomSuperTrialgebra.homLieBracket_apply_of_mem _ hu hv, LinearMap.zero_apply,
      LinearMap.zero_apply, koszulSign_zero_left, one_smul] at hbr
    have h1 := congrArg Prod.snd hbr; simp [u, v] at h1
  · have hop := LinearMap.congr_fun (LinearMap.congr_fun h v) u
    rw [HomSuperTrialgebra.rightLeibnizOp_apply_of_mem _ hv hu, LinearMap.zero_apply,
      LinearMap.zero_apply] at hop
    have h1 := congrArg Prod.snd hop; simp [u, v] at h1
  · refine A.exists_lie_self_ne_zero_evenRightLeibnizAlgebra hw fun h ↦ ?_
    have h1 := congrArg (fun z ↦ z.1.2) h; simp [A, w] at h1

end Witnesses

end Papers.arxiv_2404_12112
