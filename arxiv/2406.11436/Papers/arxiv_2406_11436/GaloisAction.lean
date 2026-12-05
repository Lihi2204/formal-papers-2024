module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.Galois.Abelian
public import Papers.arxiv_2406_11436.SplitWedderburn

import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Cyclotomic Extensions, Galois Actions, and Residue Degrees

This module formalizes the cyclotomic intermediate field
$k_{\vec{m}} = k(\mu_{m_0}, \dots, \mu_{m_{n-1}}) \subseteq \overline{k}$, its finite
abelian Galois structure over $k$, the classical, algebraic, and geometric actions of
$\mathrm{Gal}(k_{\vec{m}}/k)$, Galois equivariance of evaluation, $k$-rationality of orbit
products, the split Wedderburn isomorphism over $k_{\vec{m}}$, and the residue field degree
identity $[k(\mathbf{x}) : k] = \#\mathrm{Orb}(\mathbf{x})$.

## Main declarations

- `Papers.arxiv_2406_11436.CirculantRing.cyclotomicExt`,
  `Papers.arxiv_2406_11436.CirculantRing.isAbelianGalois_cyclotomicExt`,
  `Papers.arxiv_2406_11436.CirculantRing.galois_mul_comm`: the cyclotomic intermediate field
  $k_{\vec{m}}$ and its finite abelian Galois structure over $k$.
- `Papers.arxiv_2406_11436.CirculantRing.instMulSemiringActionGalCirculantRing`,
  `Papers.arxiv_2406_11436.CirculantRing.toCyclotomicExt`,
  `Papers.arxiv_2406_11436.CirculantRing.range_toCyclotomicExt_eq_fixedPoints`: the algebraic
  Galois action on $\mathcal{C}_{\vec{m}/k_{\vec{m}}}$ and Galois descent to
  $\mathcal{C}_{\vec{m}/k}$.
- `Papers.arxiv_2406_11436.CirculantRing.vanishingCoord`,
  `Papers.arxiv_2406_11436.CirculantRing.instMulActionGalVanishingSet`,
  `Papers.arxiv_2406_11436.CirculantRing.evalExt`,
  `Papers.arxiv_2406_11436.CirculantRing.evalAlgClosure`,
  `Papers.arxiv_2406_11436.CirculantRing.galois_evalExt`,
  `Papers.arxiv_2406_11436.CirculantRing.prod_orbit_evalExt_mem_range`,
  `Papers.arxiv_2406_11436.CirculantRing.cyclotomicExtWedderburnEquiv`: the geometric Galois
  action on $\mathcal{V}(\mathfrak{a}_{\vec{m}})$, equivariant evaluation, orbit products, and
  the split Wedderburn isomorphism over $k_{\vec{m}}$.
- `Papers.arxiv_2406_11436.CirculantRing.pointField`,
  `Papers.arxiv_2406_11436.CirculantRing.finrank_pointField_eq_natCard_orbit`: the residue
  field $k(\mathbf{x})$ and $[k(\mathbf{x}) : k] = \#\mathrm{Orb}(\mathbf{x})$.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 525–644):
  - Section 3.2, Definitions 3.5–3.7, Remark 3.8 (`\label{DEF:k_m}`,
    lines 530–566): `CirculantRing.cyclotomicExt`, `CirculantRing.cyclotomicExt_def`,
    `CirculantRing.subset_cyclotomicExt`, `CirculantRing.finiteDimensional_cyclotomicExt`,
    `CirculantRing.isAbelianGalois_cyclotomicExt`, `CirculantRing.isGalois_cyclotomicExt`,
    `CirculantRing.galois_mul_comm`, `CirculantRing.classical_smul_apply`,
    `CirculantRing.instMulSemiringActionGalCirculantRing`, `CirculantRing.smul_mk`,
    `CirculantRing.toCyclotomicExt`, `CirculantRing.toCyclotomicExt_def`,
    `CirculantRing.toCyclotomicExt_mk`, `CirculantRing.smul_toCyclotomicExt`,
    `CirculantRing.toCyclotomicExt_injective`,
    `CirculantRing.range_toCyclotomicExt_eq_fixedPoints`,
    `CirculantRing.cyclotomicExtWedderburnEquiv`,
    `CirculantRing.cyclotomicExtWedderburnEquiv_apply`.
  - Section 3.2, Definition 3.9, Lemma 3.10, Corollary 3.11, Lemmas 3.12–3.13
    (`\label{DEF:geom_alpha}`, lines 572–644):
    `CirculantRing.vanishingCoord`, `CirculantRing.vanishingCoord_def`,
    `CirculantRing.coe_vanishingCoord`, `CirculantRing.vanishingCoord_pow`,
    `CirculantRing.instMulActionGalVanishingSet`, `CirculantRing.smul_vanishingSet_coe_apply`,
    `CirculantRing.vanishingCoord_smul`, `CirculantRing.evalExt`, `CirculantRing.evalExt_def`,
    `CirculantRing.evalExt_mk`, `CirculantRing.evalAlgClosure`, `CirculantRing.evalAlgClosure_def`,
    `CirculantRing.evalAlgClosure_mk`, `CirculantRing.evalAlgClosure_zero`,
    `CirculantRing.evalAlgClosure_one`, `CirculantRing.evalAlgClosure_add`,
    `CirculantRing.evalAlgClosure_mul`, `CirculantRing.coe_evalExt_toCyclotomicExt`,
    `CirculantRing.galois_evalExt`, `CirculantRing.galois_evalExt_toCyclotomicExt`,
    `CirculantRing.galois_evalExt_of_mem_range`, `CirculantRing.prod_orbit_evalExt_mem_range`,
    `CirculantRing.pointField`, `CirculantRing.pointField_def`,
    `CirculantRing.evalAlgClosure_mem_pointField`, `CirculantRing.finiteDimensional_pointField`,
    `CirculantRing.isGalois_pointField`, `CirculantRing.finrank_pointField_eq_natCard_orbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11436

namespace CirculantRing

open Polynomial

/-! ### Cyclotomic intermediate field $k_{\vec{m}}$ and Galois properties -/

/-- The cyclotomic intermediate field $k_{\vec{m}} = k(\mu_{m_0}, \dots, \mu_{m_{n-1}})$ inside
`AlgebraicClosure k` generated over `k` by $\bigcup_i \mu_{m_i}$. -/
noncomputable def cyclotomicExt (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    IntermediateField k (AlgebraicClosure k) :=
  IntermediateField.adjoin k (⋃ i : Fin n, muSet k (m i))

/-- Definitional unfolding of `CirculantRing.cyclotomicExt`. -/
theorem cyclotomicExt_def (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    cyclotomicExt k m = IntermediateField.adjoin k (⋃ i : Fin n, muSet k (m i)) := by rfl

/-- Every $m_i$-th root of unity in `AlgebraicClosure k` belongs to `cyclotomicExt k m`. -/
theorem subset_cyclotomicExt {k : Type*} [Field k] {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    muSet k (m i) ⊆ (cyclotomicExt k m : Set (AlgebraicClosure k)) := by
  rw [cyclotomicExt_def]
  exact Set.Subset.trans (Set.subset_iUnion (fun j ↦ muSet k (m j)) i)
    (IntermediateField.subset_adjoin k _)

private lemma exists_pos_natCast_ne_zero_muSet_eq {k : Type*} [Field k] :
    ∀ m : ℕ, 0 < m → ∃ d : ℕ, 0 < d ∧ (d : k) ≠ 0 ∧ muSet k m = muSet k d := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hmk : (m : k) ≠ 0
    · exact ⟨m, hm, hmk, rfl⟩
    · push Not at hmk
      let p := ringChar k
      have hp_dvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp hmk
      have hp_ne_zero : p ≠ 0 := fun hp0 ↦ by rw [hp0, zero_dvd_iff] at hp_dvd; omega
      have hp_prime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp_ne_zero
      obtain ⟨q, hmq⟩ := hp_dvd
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hmq; omega
        · exact hpos
      have hq_lt : q < m := hmq ▸ lt_mul_of_one_lt_left hq_pos hp_prime.one_lt
      obtain ⟨d, hd_pos, hdk, hd_eq⟩ := ih q hq_lt hq_pos
      refine ⟨d, hd_pos, hdk, ?_⟩
      have : CharP (AlgebraicClosure k) p :=
        charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
      have : ExpChar (AlgebraicClosure k) p := ExpChar.prime hp_prime
      rw [← hd_eq]; ext z
      rw [mem_muSet_iff, mem_muSet_iff, hmq, ← pow_one p, ExpChar.pow_prime_pow_mul_eq_one_iff]

private lemma lcm_pos_and_natCast_ne_zero {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd_pos : ∀ i : Fin n, 0 < d i) (hdk : ∀ i : Fin n, (d i : k) ≠ 0) :
    0 < Finset.univ.lcm d ∧ ((Finset.univ.lcm d : ℕ) : k) ≠ 0 := by
  have hdvd_prod : Finset.univ.lcm d ∣ ∏ i : Fin n, d i :=
    Finset.lcm_dvd fun i _ ↦ Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hpos : 0 < Finset.univ.lcm d :=
    Nat.pos_of_dvd_of_pos hdvd_prod (Finset.prod_pos fun i _ ↦ hd_pos i)
  refine ⟨hpos, ?_⟩
  let p := ringChar k
  rw [ne_eq, CharP.cast_eq_zero_iff k p]
  by_cases hp0 : p = 0
  · rw [hp0, zero_dvd_iff]; exact hpos.ne'
  · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    intro hp_lcm
    obtain ⟨i, -, hpi⟩ := Prime.exists_mem_finset_dvd hp_prime.prime (dvd_trans hp_lcm hdvd_prod)
    exact hdk i ((CharP.cast_eq_zero_iff k p (d i)).mpr hpi)

private def algEquivEqField {k L : Type*} [Field k] [Field L] [Algebra k L]
    (f g : L ≃ₐ[k] L) : IntermediateField k L :=
  { f.toAlgHom.equalizer g.toAlgHom with
    inv_mem' := fun x hx ↦ by
      change f x⁻¹ = g x⁻¹; change f x = g x at hx; rw [map_inv₀, map_inv₀, hx] }

private lemma single_cyclotomic_galois {k : Type*} [Field k] {D : ℕ} (hD : 0 < D)
    (hDk : (D : k) ≠ 0) :
    FiniteDimensional k (IntermediateField.adjoin k (muSet k D)) ∧
      IsAbelianGalois k (IntermediateField.adjoin k (muSet k D)) := by
  let p : k[X] := X ^ D - 1
  let K_D := IntermediateField.adjoin k (muSet k D)
  have hsplit : p.IsSplittingField k K_D := by
    change p.IsSplittingField k (IntermediateField.adjoin k (muSet k D))
    rw [muSet_eq_rootSet hD]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfd : FiniteDimensional k K_D := IsSplittingField.finiteDimensional K_D p
  have hgal : IsGalois k K_D :=
    IsGalois.of_separable_splitting_field (p := p) (X_pow_sub_one_separable_iff.mpr hDk)
  have : NeZero D := ⟨hD.ne'⟩
  have hcomm : IsMulCommutative (K_D ≃ₐ[k] K_D) := by
    refine ⟨⟨fun σ τ ↦ ?_⟩⟩
    let E : IntermediateField k K_D := algEquivEqField (σ * τ) (τ * σ)
    have hsub : muSet k D ⊆ ((E.map K_D.val) : Set (AlgebraicClosure k)) := by
      intro z hz
      have hzK : z ∈ K_D := IntermediateField.subset_adjoin k (muSet k D) hz
      refine ⟨⟨z, hzK⟩, ?_, rfl⟩
      change (σ * τ) ⟨z, hzK⟩ = (τ * σ) ⟨z, hzK⟩
      let ζ : rootsOfUnity D K_D :=
        rootsOfUnity.mkOfPowEq ⟨z, hzK⟩ (Subtype.ext (mem_muSet_iff.mp hz))
      obtain ⟨a, ha⟩ := map_rootsOfUnity_eq_pow_self σ.toRingHom ζ
      obtain ⟨b, hb⟩ := map_rootsOfUnity_eq_pow_self τ.toRingHom ζ
      have ha' : σ ⟨z, hzK⟩ = (⟨z, hzK⟩ : K_D) ^ a := ha
      have hb' : τ ⟨z, hzK⟩ = (⟨z, hzK⟩ : K_D) ^ b := hb
      simp only [AlgEquiv.mul_apply]
      rw [hb', map_pow, ha', ← pow_mul, mul_comm a b, pow_mul, ← hb', ← map_pow, ← ha']
    have hadj : K_D ≤ E.map K_D.val := IntermediateField.adjoin_le_iff.mpr hsub
    ext ⟨x, hx⟩
    obtain ⟨y, hyE, hyval⟩ := hadj hx
    exact congrArg Subtype.val ((Subtype.ext hyval : y = ⟨x, hx⟩) ▸ hyE)
  exact ⟨hfd, { to_isSeparable := hgal.1, to_normal := hgal.2, is_comm := hcomm.1 }⟩

section CyclotomicGalois

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

private lemma exists_ambient_abelianGalois (hm : ∀ i : Fin n, 0 < m i) :
    ∃ K_D : IntermediateField k (AlgebraicClosure k),
      cyclotomicExt k m ≤ K_D ∧ FiniteDimensional k K_D ∧ IsAbelianGalois k K_D := by
  choose d hd_pos hdk hd_eq using
    fun i : Fin n ↦ exists_pos_natCast_ne_zero_muSet_eq (k := k) (m i) (hm i)
  obtain ⟨hD_pos, hDk⟩ := lcm_pos_and_natCast_ne_zero hd_pos hdk
  obtain ⟨hfd, hab⟩ := single_cyclotomic_galois hD_pos hDk
  refine ⟨IntermediateField.adjoin k (muSet k (Finset.univ.lcm d)), ?_, hfd, hab⟩
  rw [cyclotomicExt_def, IntermediateField.adjoin_le_iff]
  rintro z ⟨_, ⟨i, rfl⟩, hz⟩
  dsimp only at hz; rw [hd_eq i] at hz
  apply IntermediateField.subset_adjoin k (muSet k (Finset.univ.lcm d))
  obtain ⟨c, hc⟩ := Finset.dvd_lcm (f := d) (Finset.mem_univ i)
  rw [mem_muSet_iff, hc, pow_mul, mem_muSet_iff.mp hz, one_pow]

/-- For positive parameters $m_i$, `CirculantRing.cyclotomicExt k m` is finite-dimensional over
`k`. -/
theorem finiteDimensional_cyclotomicExt (hm : ∀ i : Fin n, 0 < m i) :
    FiniteDimensional k (cyclotomicExt k m) := by
  obtain ⟨K_D, hle, hfd, -⟩ := exists_ambient_abelianGalois (k := k) hm
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- For positive parameters $m_i$, `CirculantRing.cyclotomicExt k m` is an abelian Galois extension
of `k`. -/
theorem isAbelianGalois_cyclotomicExt (hm : ∀ i : Fin n, 0 < m i) :
    IsAbelianGalois k (cyclotomicExt k m) := by
  obtain ⟨K_D, hle, -, hab⟩ := exists_ambient_abelianGalois (k := k) hm
  exact IsAbelianGalois.of_algHom (IntermediateField.inclusion hle)

/-- For positive parameters $m_i$, `CirculantRing.cyclotomicExt k m` is Galois over `k`. -/
theorem isGalois_cyclotomicExt (hm : ∀ i : Fin n, 0 < m i) :
    IsGalois k (cyclotomicExt k m) :=
  (isAbelianGalois_cyclotomicExt (k := k) hm).toIsGalois

/-- For positive parameters $m_i$, `cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m` is commutative. -/
theorem galois_mul_comm (hm : ∀ i : Fin n, 0 < m i)
    (σ τ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) : σ * τ = τ * σ := by
  have : IsAbelianGalois k (cyclotomicExt k m) := isAbelianGalois_cyclotomicExt hm
  exact mul_comm' σ τ

end CyclotomicGalois

/-- Typeclass instance witnessing that `CirculantRing.cyclotomicExt k m` is finite-dimensional over
`k` when every `m i` is nonzero. -/
instance instFiniteDimensionalCyclotomicExt (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] : FiniteDimensional k (cyclotomicExt k m) :=
  finiteDimensional_cyclotomicExt fun i ↦ NeZero.pos (m i)

/-- Typeclass instance witnessing that `CirculantRing.cyclotomicExt k m` is an abelian Galois
extension of `k` when every `m i` is nonzero. -/
instance instIsAbelianGaloisCyclotomicExt (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] : IsAbelianGalois k (cyclotomicExt k m) :=
  isAbelianGalois_cyclotomicExt fun i ↦ NeZero.pos (m i)

/-- Typeclass instance witnessing that `CirculantRing.cyclotomicExt k m` is Galois over `k` when
every `m i` is nonzero. -/
instance instIsGaloisCyclotomicExt (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] : IsGalois k (cyclotomicExt k m) :=
  isGalois_cyclotomicExt fun i ↦ NeZero.pos (m i)

/-! ### Classical, algebraic, and geometric Galois actions -/

/-- The classical Galois action of `cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m` on
`cyclotomicExt k m` evaluates an automorphism at a field element. -/
@[simp]
theorem classical_smul_apply {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (x : cyclotomicExt k m) :
    σ • x = σ x :=
  rfl

/-- The **algebraic Galois action** of $\mathrm{Gal}(k_{\vec{m}}/k)$ on
$\mathcal{C}_{\vec{m}/k_{\vec{m}}}$ acting coefficientwise on polynomial representatives. -/
noncomputable instance instMulSemiringActionGalCirculantRing (k : Type*) [Field k] {n : ℕ}
    (m : Fin n → ℕ) :
    MulSemiringAction (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
      (CirculantRing (cyclotomicExt k m) m) :=
  MulSemiringAction.compHom (CirculantRing (cyclotomicExt k m) m)
    { toFun := fun σ ↦ Ideal.Quotient.lift (cyclotomicIdeal (cyclotomicExt k m) m)
        ((mk (cyclotomicExt k m) m).toRingHom.comp (MvPolynomial.map σ.toRingHom))
        (fun f hf ↦ by
          change mk (cyclotomicExt k m) m (MvPolynomial.map σ.toRingHom f) = 0
          rw [mk_eq_zero_iff, ← map_cyclotomicIdeal σ.toRingHom m]
          exact Ideal.mem_map_of_mem _ hf)
      map_one' := RingHom.ext fun x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Ideal.Quotient.lift_mk]
        change mk (cyclotomicExt k m) m
          (MvPolynomial.map (1 : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m).toRingHom f) =
          Ideal.Quotient.mk (cyclotomicIdeal (cyclotomicExt k m) m) f
        have hf : MvPolynomial.map (1 : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m).toRingHom f =
            f := by
          ext d
          rw [MvPolynomial.coeff_map]
          rfl
        rw [hf, mk_eq_quotientMk]
      map_mul' := fun σ τ ↦ RingHom.ext fun x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        dsimp only [HMul.hMul, Mul.mul]
        simp [mk_eq_quotientMk, MvPolynomial.map_map] }

/-- Base-change $k$-algebra homomorphism $\mathcal{C}_{\vec{m}/k} \to_{\mathrm{Alg}[k]}
\mathcal{C}_{\vec{m}/k_{\vec{m}}}$ induced by $k \hookrightarrow k_{\vec{m}}$. -/
noncomputable def toCyclotomicExt (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    CirculantRing k m →ₐ[k] CirculantRing (cyclotomicExt k m) m :=
  Ideal.Quotient.liftₐ (cyclotomicIdeal k m)
    (((mk (cyclotomicExt k m) m).restrictScalars k).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId k (cyclotomicExt k m))))
    (fun f hf ↦ by
      rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
        mk_eq_zero_iff, ← map_cyclotomicIdeal (algebraMap k (cyclotomicExt k m)) m]
      exact Ideal.mem_map_of_mem _ hf)

/-- Definitional unfolding of `CirculantRing.toCyclotomicExt`. -/
theorem toCyclotomicExt_def (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    toCyclotomicExt k m =
      Ideal.Quotient.liftₐ (cyclotomicIdeal k m)
        (((mk (cyclotomicExt k m) m).restrictScalars k).comp
          (MvPolynomial.mapAlgHom (Algebra.ofId k (cyclotomicExt k m))))
        (fun f hf ↦ by
          rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.mapAlgHom_apply,
            mk_eq_zero_iff, ← map_cyclotomicIdeal (algebraMap k (cyclotomicExt k m)) m]
          exact Ideal.mem_map_of_mem _ hf) := by rfl

section AlgebraicAndGeometricActions

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- Action of `σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m` on a polynomial representative. -/
@[simp]
theorem smul_mk (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (f : MvPolynomial (Fin n) (cyclotomicExt k m)) :
    σ • mk (cyclotomicExt k m) m f =
      mk (cyclotomicExt k m) m (MvPolynomial.map σ.toRingHom f) := by
  rw [mk_eq_quotientMk]; rfl

private lemma smul_scalar_circulant (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (c : cyclotomicExt k m) (x : CirculantRing (cyclotomicExt k m) m) :
    σ • (c • x) = σ c • (σ • x) := by
  rw [Algebra.smul_def, smul_mul', Algebra.smul_def]
  congr 1
  have hc : ∀ a : cyclotomicExt k m,
      algebraMap (cyclotomicExt k m) (CirculantRing (cyclotomicExt k m) m) a =
        mk (cyclotomicExt k m) m (MvPolynomial.C a) := fun a ↦ by rw [mk_eq_quotientMk]; rfl
  rw [hc c, hc (σ c), smul_mk, MvPolynomial.map_C]; rfl

/-- Evaluation of `CirculantRing.toCyclotomicExt` on a quotient class `mk k m f`. -/
@[simp]
theorem toCyclotomicExt_mk (f : MvPolynomial (Fin n) k) :
    toCyclotomicExt k m (mk k m f) =
      mk (cyclotomicExt k m) m (MvPolynomial.map (algebraMap k (cyclotomicExt k m)) f) := by
  rw [mk_eq_quotientMk]; rfl

/-- Every element in the image of `CirculantRing.toCyclotomicExt` is invariant under
$\mathrm{Gal}(k_{\vec{m}}/k)$. -/
@[simp]
theorem smul_toCyclotomicExt (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (f : CirculantRing k m) :
    σ • toCyclotomicExt k m f = toCyclotomicExt k m f := by
  obtain ⟨P, rfl⟩ := mk_surjective k m f
  rw [toCyclotomicExt_mk, smul_mk, MvPolynomial.map_map]
  exact congrArg (mk (cyclotomicExt k m) m)
    (congrArg (fun φ ↦ MvPolynomial.map φ P) (RingHom.ext fun c ↦ σ.commutes c))

private lemma toCyclotomicExt_monomialBasis (hm : ∀ i : Fin n, 0 < m i)
    (g : ∀ i : Fin n, ZMod (m i)) :
    toCyclotomicExt k m (monomialBasis k m hm g) =
      monomialBasis (cyclotomicExt k m) m hm g := by
  rw [monomialBasis_apply, toCyclotomicExt_mk, monomialBasis_apply]; congr 1; simp [map_prod]

private lemma monomialBasis_repr_sum {K : Type*} [CommRing K] [∀ i : Fin n, NeZero (m i)]
    (hm : ∀ i : Fin n, 0 < m i) (c : (∀ i : Fin n, ZMod (m i)) → K)
    (g : ∀ i : Fin n, ZMod (m i)) :
    (monomialBasis K m hm).repr
        (∑ g' : ∀ i : Fin n, ZMod (m i), c g' • monomialBasis K m hm g') g = c g := by
  classical
  simp only [map_sum, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  simp [Finsupp.single_apply]

private lemma repr_toCyclotomicExt (hm : ∀ i : Fin n, 0 < m i) (x : CirculantRing k m)
    (g : ∀ i : Fin n, ZMod (m i)) :
    (monomialBasis (cyclotomicExt k m) m hm).repr (toCyclotomicExt k m x) g =
      algebraMap k (cyclotomicExt k m) ((monomialBasis k m hm).repr x g) := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  conv_lhs => rw [← (monomialBasis k m hm).sum_repr x]
  rw [map_sum]
  have hsum : (∑ g' : ∀ i : Fin n, ZMod (m i),
        toCyclotomicExt k m (((monomialBasis k m hm).repr x g') • monomialBasis k m hm g')) =
      ∑ g' : ∀ i : Fin n, ZMod (m i),
        algebraMap k (cyclotomicExt k m) ((monomialBasis k m hm).repr x g') •
          monomialBasis (cyclotomicExt k m) m hm g' :=
    Finset.sum_congr rfl fun g' _ ↦ by
      rw [AlgHom.map_smul_of_tower, ← IsScalarTower.algebraMap_smul (cyclotomicExt k m),
        toCyclotomicExt_monomialBasis]
  rw [hsum, monomialBasis_repr_sum]

private lemma repr_smul_ext (hm : ∀ i : Fin n, 0 < m i)
    (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (z : CirculantRing (cyclotomicExt k m) m) (g : ∀ i : Fin n, ZMod (m i)) :
    (monomialBasis (cyclotomicExt k m) m hm).repr (σ • z) g =
      σ ((monomialBasis (cyclotomicExt k m) m hm).repr z g) := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  let B := monomialBasis (cyclotomicExt k m) m hm
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.smul_sum]
  have hsum : (∑ g' : ∀ i : Fin n, ZMod (m i), σ • (B.repr z g' • B g')) =
      ∑ g' : ∀ i : Fin n, ZMod (m i), σ (B.repr z g') • B g' :=
    Finset.sum_congr rfl fun g' _ ↦ by
      rw [smul_scalar_circulant, ← toCyclotomicExt_monomialBasis hm g', smul_toCyclotomicExt]
  rw [hsum, monomialBasis_repr_sum]

/-- For positive parameters $m_i$, `CirculantRing.toCyclotomicExt k m` is injective. -/
theorem toCyclotomicExt_injective (hm : ∀ i : Fin n, 0 < m i) :
    Function.Injective (toCyclotomicExt k m) := by
  intro x y hxy
  apply (monomialBasis k m hm).repr.injective
  refine Finsupp.ext fun g ↦ (algebraMap k (cyclotomicExt k m)).injective ?_
  rw [← repr_toCyclotomicExt hm x g, ← repr_toCyclotomicExt hm y g, hxy]

/-- For positive parameters $m_i$, the image of $\mathcal{C}_{\vec{m}/k}$ in
$\mathcal{C}_{\vec{m}/k_{\vec{m}}}$ under `CirculantRing.toCyclotomicExt` equals the set of
$\mathrm{Gal}(k_{\vec{m}}/k)$-fixed points. -/
theorem range_toCyclotomicExt_eq_fixedPoints (hm : ∀ i : Fin n, 0 < m i) :
    Set.range (toCyclotomicExt k m) =
      MulAction.fixedPoints (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
        (CirculantRing (cyclotomicExt k m) m) := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  have : FiniteDimensional k (cyclotomicExt k m) := finiteDimensional_cyclotomicExt hm
  have : IsGalois k (cyclotomicExt k m) := isGalois_cyclotomicExt hm
  ext z
  simp only [Set.mem_range, MulAction.mem_fixedPoints]
  refine ⟨fun ⟨f, hf⟩ σ ↦ hf ▸ smul_toCyclotomicExt σ f, fun hfix ↦ ?_⟩
  have hcoeff : ∀ g : ∀ i : Fin n, ZMod (m i),
      (monomialBasis (cyclotomicExt k m) m hm).repr z g ∈
        Set.range (algebraMap k (cyclotomicExt k m)) := fun g ↦ by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    exact fun σ ↦ by rw [← repr_smul_ext hm σ z g, hfix σ]
  choose c hc using hcoeff
  refine ⟨∑ g : ∀ i : Fin n, ZMod (m i), c g • monomialBasis k m hm g, ?_⟩
  apply (monomialBasis (cyclotomicExt k m) m hm).repr.injective
  refine Finsupp.ext fun g ↦ ?_
  rw [repr_toCyclotomicExt hm, monomialBasis_repr_sum, hc g]

/-- The $i$-th coordinate of `x : vanishingSet k m`, viewed inside
`CirculantRing.cyclotomicExt k m`. -/
noncomputable def vanishingCoord (x : vanishingSet k m) (i : Fin n) : cyclotomicExt k m :=
  ⟨x.1 i, subset_cyclotomicExt m i (coord_mem_muSet x i)⟩

/-- Definitional unfolding of `CirculantRing.vanishingCoord`. -/
theorem vanishingCoord_def (x : vanishingSet k m) (i : Fin n) :
    vanishingCoord x i = ⟨x.1 i, subset_cyclotomicExt m i (coord_mem_muSet x i)⟩ := by rfl

/-- Coercion of `CirculantRing.vanishingCoord` to `AlgebraicClosure k`. -/
@[simp, grind =]
theorem coe_vanishingCoord (x : vanishingSet k m) (i : Fin n) :
    (vanishingCoord x i : AlgebraicClosure k) = x.1 i := by rfl

/-- Every coordinate `vanishingCoord x i` is an $m_i$-th root of unity in `cyclotomicExt k m`. -/
@[simp]
theorem vanishingCoord_pow (x : vanishingSet k m) (i : Fin n) :
    vanishingCoord x i ^ m i = 1 := by ext; exact vanishingSet_apply_pow x i

end AlgebraicAndGeometricActions

/-- The **geometric Galois action** $\alpha_{\vec{m}/k}$ of $\mathrm{Gal}(k_{\vec{m}}/k)$ on
$\mathcal{V}(\mathfrak{a}_{\vec{m}})$, acting coordinatewise via $\sigma(\mathbf{x})_i =
\sigma(x_i)$. -/
noncomputable instance instMulActionGalVanishingSet (k : Type*) [Field k] {n : ℕ}
    (m : Fin n → ℕ) :
    MulAction (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (vanishingSet k m) where
  smul σ x := ⟨fun i ↦ (σ (vanishingCoord x i) : AlgebraicClosure k), by
    rw [vanishingSet_eq_pi_muSet]
    intro i; rw [mem_muSet_iff]
    change ((σ (vanishingCoord x i) ^ m i : cyclotomicExt k m) : AlgebraicClosure k) = 1
    rw [← map_pow, vanishingCoord_pow, map_one, OneMemClass.coe_one]⟩
  one_smul x := by ext i; rfl
  mul_smul σ τ x := by ext i; rfl

/-! ### Evaluations, Galois equivariance, orbit products, and residue degrees -/

section EvaluationsAndOrbits

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- Coordinate formula for the geometric Galois action on `vanishingSet k m`. -/
@[simp]
theorem smul_vanishingSet_coe_apply (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (x : vanishingSet k m) (i : Fin n) :
    (σ • x).1 i = (σ (vanishingCoord x i) : AlgebraicClosure k) := by rfl

/-- Equivariance of `CirculantRing.vanishingCoord` under the geometric Galois action. -/
@[simp]
theorem vanishingCoord_smul (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (x : vanishingSet k m) (i : Fin n) :
    vanishingCoord (σ • x) i = σ (vanishingCoord x i) := by rfl

/-- Evaluation $f(\mathbf{x}) \in k_{\vec{m}}$ of $f \in \mathcal{C}_{\vec{m}/k_{\vec{m}}}$ at
$\mathbf{x} \in \mathcal{V}(\mathfrak{a}_{\vec{m}})$. -/
noncomputable def evalExt (f : CirculantRing (cyclotomicExt k m) m)
    (x : vanishingSet k m) : cyclotomicExt k m :=
  Ideal.Quotient.liftₐ (cyclotomicIdeal (cyclotomicExt k m) m)
    (MvPolynomial.aeval (vanishingCoord x))
    (fun g hg ↦ RingHom.mem_ker.mp ((by
      rw [cyclotomicIdeal_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker] :
        cyclotomicIdeal (cyclotomicExt k m) m ≤
          RingHom.ker (MvPolynomial.aeval (vanishingCoord x)).toRingHom) hg)) f

/-- Definitional unfolding of `CirculantRing.evalExt`. -/
theorem evalExt_def (f : CirculantRing (cyclotomicExt k m) m)
    (x : vanishingSet k m) :
    evalExt f x =
      Ideal.Quotient.liftₐ (cyclotomicIdeal (cyclotomicExt k m) m)
        (MvPolynomial.aeval (vanishingCoord x))
        (fun g hg ↦ RingHom.mem_ker.mp ((by
          rw [cyclotomicIdeal_def, Ideal.span_le]
          rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker] :
            cyclotomicIdeal (cyclotomicExt k m) m ≤
              RingHom.ker (MvPolynomial.aeval (vanishingCoord x)).toRingHom) hg)) f := by rfl

/-- Evaluation of `CirculantRing.evalExt` on a quotient class `mk (cyclotomicExt k m) m f`. -/
@[simp]
theorem evalExt_mk (f : MvPolynomial (Fin n) (cyclotomicExt k m)) (x : vanishingSet k m) :
    evalExt (mk (cyclotomicExt k m) m f) x = MvPolynomial.aeval (vanishingCoord x) f := by
  rw [evalExt_def, mk_eq_quotientMk]; rfl

private noncomputable def evalAlgClosureAlgHom (x : vanishingSet k m) :
    CirculantRing k m →ₐ[k] AlgebraicClosure k :=
  Ideal.Quotient.liftₐ (cyclotomicIdeal k m)
    (MvPolynomial.aeval x.1) (fun f hf ↦ mem_vanishingSet_iff.mp x.2 f hf)

/-- Evaluation $f(\mathbf{x}) \in \overline{k}$ of $f \in \mathcal{C}_{\vec{m}/k}$ at
$\mathbf{x} \in \mathcal{V}(\mathfrak{a}_{\vec{m}})$. -/
noncomputable def evalAlgClosure (f : CirculantRing k m)
    (x : vanishingSet k m) : AlgebraicClosure k :=
  Ideal.Quotient.liftₐ (cyclotomicIdeal k m)
    (MvPolynomial.aeval x.1) (fun g hg ↦ mem_vanishingSet_iff.mp x.2 g hg) f

/-- Definitional unfolding of `CirculantRing.evalAlgClosure`. -/
theorem evalAlgClosure_def (f : CirculantRing k m) (x : vanishingSet k m) :
    evalAlgClosure f x =
      Ideal.Quotient.liftₐ (cyclotomicIdeal k m)
        (MvPolynomial.aeval x.1) (fun g hg ↦ mem_vanishingSet_iff.mp x.2 g hg) f := by rfl

/-- Evaluation of `CirculantRing.evalAlgClosure` on a quotient class `mk k m f`. -/
@[simp]
theorem evalAlgClosure_mk (f : MvPolynomial (Fin n) k) (x : vanishingSet k m) :
    evalAlgClosure (mk k m f) x = MvPolynomial.aeval x.1 f := by
  rw [evalAlgClosure_def, mk_eq_quotientMk]; rfl

/-- Evaluation of $0$ under `CirculantRing.evalAlgClosure`. -/
@[simp]
theorem evalAlgClosure_zero (x : vanishingSet k m) :
    evalAlgClosure (0 : CirculantRing k m) x = 0 :=
  map_zero (evalAlgClosureAlgHom x)

/-- Evaluation of $1$ under `CirculantRing.evalAlgClosure`. -/
@[simp]
theorem evalAlgClosure_one (x : vanishingSet k m) :
    evalAlgClosure (1 : CirculantRing k m) x = 1 :=
  map_one (evalAlgClosureAlgHom x)

/-- Additivity of `CirculantRing.evalAlgClosure`. -/
@[simp]
theorem evalAlgClosure_add (f g : CirculantRing k m) (x : vanishingSet k m) :
    evalAlgClosure (f + g) x = evalAlgClosure f x + evalAlgClosure g x :=
  map_add (evalAlgClosureAlgHom x) f g

/-- Multiplicativity of `CirculantRing.evalAlgClosure`. -/
@[simp]
theorem evalAlgClosure_mul (f g : CirculantRing k m) (x : vanishingSet k m) :
    evalAlgClosure (f * g) x = evalAlgClosure f x * evalAlgClosure g x :=
  map_mul (evalAlgClosureAlgHom x) f g

/-- Compatibility of `CirculantRing.evalAlgClosure` with `algebraMap k (CirculantRing k m)`. -/
@[simp]
theorem evalAlgClosure_algebraMap (c : k) (x : vanishingSet k m) :
    evalAlgClosure (algebraMap k (CirculantRing k m) c) x =
      algebraMap k (AlgebraicClosure k) c :=
  (evalAlgClosureAlgHom x).commutes c

/-- Linearity of `CirculantRing.evalAlgClosure` over finite sums. -/
theorem evalAlgClosure_sum {ι : Type*} (s : Finset ι) (f : ι → CirculantRing k m)
    (x : vanishingSet k m) :
    evalAlgClosure (∑ i ∈ s, f i) x = ∑ i ∈ s, evalAlgClosure (f i) x :=
  map_sum (evalAlgClosureAlgHom x) f s

/-- Agreement between `evalExt (toCyclotomicExt k m f) x` and `evalAlgClosure f x` inside
`AlgebraicClosure k`. -/
@[simp]
theorem coe_evalExt_toCyclotomicExt (f : CirculantRing k m) (x : vanishingSet k m) :
    (evalExt (toCyclotomicExt k m f) x : AlgebraicClosure k) = evalAlgClosure f x := by
  obtain ⟨P, rfl⟩ := mk_surjective k m f
  rw [toCyclotomicExt_mk, evalExt_mk, evalAlgClosure_mk]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add]; push_cast; rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    push_cast
    rw [hp]
    rfl

/-- Compatibility of the classical, algebraic, and geometric Galois actions:
$\sigma(f(\mathbf{x})) = (\sigma \cdot f)(\sigma \cdot \mathbf{x})$. -/
theorem galois_evalExt (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (f : CirculantRing (cyclotomicExt k m) m) (x : vanishingSet k m) :
    σ (evalExt f x) = evalExt (σ • f) (σ • x) := by
  obtain ⟨P, rfl⟩ := mk_surjective (cyclotomicExt k m) m f
  rw [smul_mk, evalExt_mk, evalExt_mk]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp,
      vanishingCoord_smul]

/-- For any $f \in \mathcal{C}_{\vec{m}/k}$ and $\sigma \in \mathrm{Gal}(k_{\vec{m}}/k)$,
$\sigma(f(\mathbf{x})) = f(\sigma \cdot \mathbf{x})$. -/
theorem galois_evalExt_toCyclotomicExt (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    (f : CirculantRing k m) (x : vanishingSet k m) :
    σ (evalExt (toCyclotomicExt k m f) x) = evalExt (toCyclotomicExt k m f) (σ • x) := by
  rw [galois_evalExt, smul_toCyclotomicExt]

/-- Range form of `CirculantRing.galois_evalExt_toCyclotomicExt` for
$g \in \mathrm{range}(\mathrm{toCyclotomicExt})$. -/
theorem galois_evalExt_of_mem_range (σ : cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
    {g : CirculantRing (cyclotomicExt k m) m} (hg : g ∈ Set.range (toCyclotomicExt k m))
    (x : vanishingSet k m) :
    σ (evalExt g x) = evalExt g (σ • x) := by
  obtain ⟨f, rfl⟩ := hg; exact galois_evalExt_toCyclotomicExt σ f x

/-- For positive parameters $m_i$, the product $\prod_{\mathbf{x} \in \mathrm{Orb}(\mathbf{y})}
f(\mathbf{x})$ over any Galois orbit in $\mathcal{V}(\mathfrak{a}_{\vec{m}})$ lies in `k`. -/
theorem prod_orbit_evalExt_mem_range (hm : ∀ i : Fin n, 0 < m i) (y : vanishingSet k m)
    (f : CirculantRing k m) :
    (∏ᶠ x ∈ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y,
        evalExt (toCyclotomicExt k m f) x) ∈
      Set.range (algebraMap k (cyclotomicExt k m)) := by
  let G := cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m
  have : FiniteDimensional k (cyclotomicExt k m) := finiteDimensional_cyclotomicExt hm
  have : IsGalois k (cyclotomicExt k m) := isGalois_cyclotomicExt hm
  have : Finite (vanishingSet k m) := (finite_vanishingSet (k := k) hm).to_subtype
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  have hmap := σ.toRingHom.toMonoidHom.map_finprod_mem
    (fun x ↦ evalExt (toCyclotomicExt k m f) x) (Set.toFinite (MulAction.orbit G y))
  change σ (∏ᶠ x ∈ MulAction.orbit G y, evalExt (toCyclotomicExt k m f) x) = _
  rw [show (σ : cyclotomicExt k m → cyclotomicExt k m) = σ.toRingHom.toMonoidHom from rfl, hmap]
  refine finprod_mem_eq_of_bijOn (fun x ↦ σ • x) ⟨?_, (MulAction.injective σ).injOn, ?_⟩
    fun x _ ↦ galois_evalExt_toCyclotomicExt σ f x
  · rintro _ ⟨τ, rfl⟩; exact ⟨σ * τ, mul_smul σ τ y⟩
  · rintro z ⟨τ, rfl⟩; exact ⟨(σ⁻¹ * τ) • y, ⟨σ⁻¹ * τ, rfl⟩, by simp [mul_smul]⟩

/-- Split Wedderburn $k_{\vec{m}}$-algebra isomorphism
$\mathcal{C}_{\vec{m}/k_{\vec{m}}} \simeq_{\mathrm{Alg}[k_{\vec{m}}]}
(\mathcal{V}(\mathfrak{a}_{\vec{m}}) \to k_{\vec{m}})$ for semisimple `CirculantRing k m` with
positive parameters $m_i$. -/
noncomputable def cyclotomicExtWedderburnEquiv (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] :
    CirculantRing (cyclotomicExt k m) m ≃ₐ[cyclotomicExt k m]
      (vanishingSet k m → cyclotomicExt k m) :=
  generalSplitWedderburnEquiv hm
    (fun i h0 ↦ (isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_› i
      ((algebraMap k (cyclotomicExt k m)).injective (by rw [map_natCast, h0, map_zero])))
    (fun i z hz ↦ ⟨⟨z, subset_cyclotomicExt m i hz⟩, rfl⟩)

/-- Definitional unfolding of `CirculantRing.cyclotomicExtWedderburnEquiv`. -/
theorem cyclotomicExtWedderburnEquiv_def (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] :
    cyclotomicExtWedderburnEquiv (k := k) hm =
      generalSplitWedderburnEquiv hm
        (fun i h0 ↦ (isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_› i
          ((algebraMap k (cyclotomicExt k m)).injective (by rw [map_natCast, h0, map_zero])))
        (fun i z hz ↦ ⟨⟨z, subset_cyclotomicExt m i hz⟩, rfl⟩) := by rfl

/-- Coordinatewise evaluation of `CirculantRing.cyclotomicExtWedderburnEquiv` equals
`CirculantRing.evalExt`. -/
@[simp]
theorem cyclotomicExtWedderburnEquiv_apply (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)]
    (f : CirculantRing (cyclotomicExt k m) m) (x : vanishingSet k m) :
    cyclotomicExtWedderburnEquiv hm f x = evalExt f x := by
  obtain ⟨P, rfl⟩ := mk_surjective (cyclotomicExt k m) m f
  apply (algebraMap (cyclotomicExt k m) (AlgebraicClosure k)).injective
  rw [evalExt_mk]
  refine (algebraMap_generalSplitWedderburnEquiv_mk hm
    (fun i h0 ↦ (isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_› i
      ((algebraMap k (cyclotomicExt k m)).injective (by rw [map_natCast, h0, map_zero])))
    (fun i z hz ↦ ⟨⟨z, subset_cyclotomicExt m i hz⟩, rfl⟩) P x).trans ?_
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

end EvaluationsAndOrbits

/-- The residue intermediate field $k(\mathbf{x}) \subseteq \overline{k}$ generated over `k` by
the coordinates of $\mathbf{x} \in \mathcal{V}(\mathfrak{a}_{\vec{m}})$. -/
noncomputable def pointField (k : Type*) [Field k] {n : ℕ} {m : Fin n → ℕ}
    (x : vanishingSet k m) : IntermediateField k (AlgebraicClosure k) :=
  IntermediateField.adjoin k (Set.range x.1)

/-- Definitional unfolding of `CirculantRing.pointField`. -/
theorem pointField_def (k : Type*) [Field k] {n : ℕ} {m : Fin n → ℕ}
    (x : vanishingSet k m) :
    pointField k x = IntermediateField.adjoin k (Set.range x.1) := by rfl

section PointField

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- Every evaluation `evalAlgClosure f x` lies in `pointField k x`. -/
theorem evalAlgClosure_mem_pointField (f : CirculantRing k m) (x : vanishingSet k m) :
    evalAlgClosure f x ∈ pointField k x := by
  obtain ⟨P, rfl⟩ := mk_surjective k m f
  rw [evalAlgClosure_mk, pointField_def]
  have hsub : Algebra.adjoin k (Set.range x.1) ≤
      (IntermediateField.adjoin k (Set.range x.1)).toSubalgebra :=
    Algebra.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k (Set.range x.1))
  exact hsub (by rw [← MvPolynomial.aeval_range]; exact ⟨P, rfl⟩)

/-- For positive parameters $m_i$, the underlying subalgebra of `pointField k x` equals
`Algebra.adjoin k (Set.range x.1)`. -/
theorem toSubalgebra_pointField_eq_adjoin (hm : ∀ i : Fin n, 0 < m i) (x : vanishingSet k m) :
    (pointField k x).toSubalgebra = Algebra.adjoin k (Set.range x.1) := by
  rw [pointField_def]
  refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
  rintro _ ⟨i, rfl⟩
  have hne : (X ^ m i - 1 : k[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero (hm i) (1 : k)
  exact ⟨X ^ m i - 1, hne, by simp [vanishingSet_apply_pow]⟩

private lemma pointField_le_cyclotomicExt (x : vanishingSet k m) :
    pointField k x ≤ cyclotomicExt k m := by
  rw [pointField_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩; exact subset_cyclotomicExt m i (coord_mem_muSet x i)

/-- For positive parameters $m_i$, `CirculantRing.pointField k x` is finite-dimensional over
`k`. -/
theorem finiteDimensional_pointField (hm : ∀ i : Fin n, 0 < m i) (x : vanishingSet k m) :
    FiniteDimensional k (pointField k x) := by
  have : FiniteDimensional k (cyclotomicExt k m) := finiteDimensional_cyclotomicExt hm
  exact Module.Finite.of_injective
    (IntermediateField.inclusion (pointField_le_cyclotomicExt x)).toLinearMap
    (IntermediateField.inclusion (pointField_le_cyclotomicExt x)).injective

/-- For positive parameters $m_i$, `CirculantRing.pointField k x` is Galois over `k`. -/
theorem isGalois_pointField (hm : ∀ i : Fin n, 0 < m i) (x : vanishingSet k m) :
    IsGalois k (pointField k x) := by
  have : IsAbelianGalois k (cyclotomicExt k m) := isAbelianGalois_cyclotomicExt hm
  exact (IsAbelianGalois.of_algHom
    (IntermediateField.inclusion (pointField_le_cyclotomicExt x))).toIsGalois

/-- For positive parameters $m_i$ and $\mathbf{x} \in \mathcal{V}(\mathfrak{a}_{\vec{m}})$,
$[k(\mathbf{x}) : k] = \#\mathrm{Orb}(\mathbf{x})$. -/
theorem finrank_pointField_eq_natCard_orbit (hm : ∀ i : Fin n, 0 < m i) (x : vanishingSet k m) :
    Module.finrank k (pointField k x) =
      Nat.card (MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) x) := by
  let L := cyclotomicExt k m
  let G := L ≃ₐ[k] L
  have : FiniteDimensional k L := finiteDimensional_cyclotomicExt hm
  have : IsGalois k L := isGalois_cyclotomicExt hm
  let K_x : IntermediateField k L := IntermediateField.adjoin k (Set.range (vanishingCoord x))
  have hmap : K_x.map L.val = pointField k x := by
    rw [IntermediateField.adjoin_map, pointField_def]; congr 1; rw [← Set.range_comp]; rfl
  have hfinrank_eq : Module.finrank k (pointField k x) = Module.finrank k K_x := by
    rw [← hmap]; exact (IntermediateField.equivMap K_x L.val).toLinearEquiv.finrank_eq.symm
  have hstab : MulAction.stabilizer G x = K_x.fixingSubgroup := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun hσx z hz ↦ ?_, fun hfix ↦ ?_⟩
    · have hadj : K_x ≤ (algEquivEqField σ 1) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        change σ (vanishingCoord x i) = vanishingCoord x i
        rw [← vanishingCoord_smul, hσx]
      exact hadj hz
    · ext i
      rw [smul_vanishingSet_coe_apply,
        hfix _ (IntermediateField.subset_adjoin k _ (Set.mem_range_self i)), coe_vanishingCoord]
  have horb_card : Nat.card G = Nat.card (MulAction.orbit G x) * Nat.card K_x.fixingSubgroup := by
    rw [← hstab, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)
  have hgal_card : Nat.card G = Module.finrank k K_x * Nat.card K_x.fixingSubgroup := by
    rw [IsGalois.card_aut_eq_finrank k L, ← Module.finrank_mul_finrank k K_x L,
      IsGalois.card_fixingSubgroup_eq_finrank K_x]
  rw [hfinrank_eq]
  exact Nat.mul_right_cancel Nat.card_pos (hgal_card.symm.trans horb_card)

end PointField

end CirculantRing

end Papers.arxiv_2406_11436
