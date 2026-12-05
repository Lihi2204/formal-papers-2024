module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.RingTheory.Etale.Field
public import Papers.arxiv_2406_11436.GaloisAction

/-!
# Wedderburn Decomposition of Semisimple Circulant Rings

This module formalizes Galois orbit indicator elements in $\mathcal{C}_{\vec{m}/k}$, polynomial
interpolation over a transversal $S \subseteq \mathcal{V}(\mathfrak{a}_{\vec{m}})$ of the
geometric Galois orbits, the general Wedderburn decomposition
$\mathcal{C}_{\vec{m}/k} \simeq_{\mathrm{Alg}[k]} \prod_{\mathbf{x} \in S} k(\mathbf{x})$ with
$[k(\mathbf{x}) : k] = \#\mathrm{Orb}(\mathbf{x})$, and the resulting étale and separable
$k$-algebra structure on semisimple circulant rings.

## Main declarations

- `Papers.arxiv_2406_11436.CirculantRing.exists_orbitIndicator`,
  `Papers.arxiv_2406_11436.CirculantRing.orbitIndicator`,
  `Papers.arxiv_2406_11436.CirculantRing.evalAlgClosure_orbitIndicator`: existence and
  properties of Galois orbit indicator elements in $\mathcal{C}_{\vec{m}/k}$.
- `Papers.arxiv_2406_11436.CirculantRing.exists_evalAlgClosure_eq`,
  `Papers.arxiv_2406_11436.CirculantRing.IsOrbitTransversal`,
  `Papers.arxiv_2406_11436.CirculantRing.exists_isOrbitTransversal`,
  `Papers.arxiv_2406_11436.CirculantRing.exists_mvPolynomial_aeval_eq`: orbit transversals and
  simultaneous polynomial interpolation over orbit representatives.
- `Papers.arxiv_2406_11436.CirculantRing.wedderburnEquiv`,
  `Papers.arxiv_2406_11436.CirculantRing.wedderburn_decomposition`: explicit Wedderburn
  isomorphism $\mathcal{C}_{\vec{m}/k} \simeq_{\mathrm{Alg}[k]}
  \prod_{\mathbf{x} \in S} k(\mathbf{x})$ with residue degree formula.
- `Papers.arxiv_2406_11436.CirculantRing.etale_of_isSemisimpleRing`,
  `Papers.arxiv_2406_11436.CirculantRing.isSeparable_of_isSemisimpleRing`: étale and
  separable $k$-algebra structure of semisimple circulant rings.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 649–786):
  - Section 3.3, Theorem 3.14 (`\label{THM:delta}`, lines 654–696):
    `CirculantRing.exists_orbitIndicator`, `CirculantRing.orbitIndicator`,
    `CirculantRing.orbitIndicator_def`, `CirculantRing.evalAlgClosure_orbitIndicator`.
  - Section 3.3, Lemma 3.15 (`\label{LEM:exist_poly}`, lines 699–730):
    `CirculantRing.exists_evalAlgClosure_eq`.
  - Section 3.3, Theorem 3.16 (`\label{THM:polyconstruct}`, lines 733–756):
    `CirculantRing.IsOrbitTransversal`, `CirculantRing.isOrbitTransversal_def`,
    `CirculantRing.exists_isOrbitTransversal`, `CirculantRing.isOrbitTransversal_iff`,
    `CirculantRing.exists_mvPolynomial_aeval_eq`.
  - Section 3.3, Theorem 3.17 (`\label{THM:GenDec}`, lines 759–781):
    `CirculantRing.wedderburnEquiv`, `CirculantRing.wedderburnEquiv_def`,
    `CirculantRing.coe_wedderburnEquiv_apply`, `CirculantRing.coe_wedderburnEquiv_mk`,
    `CirculantRing.wedderburn_decomposition`.
  - Section 3.3, Remark 3.18 (lines 783–786):
    `CirculantRing.etale_of_isSemisimpleRing`, `CirculantRing.isSeparable_of_isSemisimpleRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11436

namespace CirculantRing

open Polynomial

/-! ### Orbit indicators and polynomial interpolation -/

section IndicatorsAndInterpolation

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- For a semisimple circulant ring with positive parameters $m_i$ and any
$\mathbf{y} \in \mathcal{V}(\mathfrak{a}_{\vec{m}})$, there exists an orbit indicator element
$\delta_{\mathrm{Orb}(\mathbf{y})} \in \mathcal{C}_{\vec{m}/k}$ evaluating to $1$ on
$\mathrm{Orb}(\mathbf{y})$ and to $0$ outside $\mathrm{Orb}(\mathbf{y})$. -/
theorem exists_orbitIndicator (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] (y : vanishingSet k m) :
    ∃ δ : CirculantRing k m,
      (∀ x ∈ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y,
        evalAlgClosure δ x = 1) ∧
      (∀ x ∉ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y,
        evalAlgClosure δ x = 0) := by
  classical
  let orb := MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y
  let indFun : vanishingSet k m → cyclotomicExt k m := fun x ↦ if x ∈ orb then 1 else 0
  let g : CirculantRing (cyclotomicExt k m) m := (cyclotomicExtWedderburnEquiv hm).symm indFun
  have hg_eval : ∀ x : vanishingSet k m, evalExt g x = indFun x := fun x ↦ by
    rw [← cyclotomicExtWedderburnEquiv_apply hm g x,
      AlgEquiv.apply_symm_apply (cyclotomicExtWedderburnEquiv hm) indFun]
  have hg_fix : g ∈ MulAction.fixedPoints (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m)
      (CirculantRing (cyclotomicExt k m) m) := by
    intro σ
    apply (cyclotomicExtWedderburnEquiv hm).injective
    ext x
    rw [cyclotomicExtWedderburnEquiv_apply, cyclotomicExtWedderburnEquiv_apply]
    have hsmul_x : x = σ • (σ⁻¹ • x) := by simp
    conv_lhs => rw [hsmul_x]
    rw [← galois_evalExt σ g (σ⁻¹ • x), hg_eval, hg_eval]
    have horb_iff : σ⁻¹ • x ∈ orb ↔ x ∈ orb := by
      simp only [orb, MulAction.mem_orbit_iff]
      exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨σ * τ, by rw [mul_smul, hτ, smul_inv_smul]⟩,
        fun ⟨τ, hτ⟩ ↦ ⟨σ⁻¹ * τ, by rw [mul_smul, hτ]⟩⟩
    by_cases hx : x ∈ orb
    · have hx' : σ⁻¹ • x ∈ orb := horb_iff.mpr hx
      simp [indFun, hx, hx']
    · have hx' : σ⁻¹ • x ∉ orb := mt horb_iff.mp hx
      simp [indFun, hx, hx']
  rw [← range_toCyclotomicExt_eq_fixedPoints hm] at hg_fix
  obtain ⟨δ, hδ⟩ := hg_fix
  refine ⟨δ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← coe_evalExt_toCyclotomicExt, hδ, hg_eval]
    have hx' : x ∈ orb := hx; simp [indFun, hx']
  · rw [← coe_evalExt_toCyclotomicExt, hδ, hg_eval]
    have hx' : x ∉ orb := hx; simp [indFun, hx']

/-- Chosen Galois orbit indicator element $\delta_{\mathrm{Orb}(\mathbf{y})} \in
\mathcal{C}_{\vec{m}/k}$ associated with $\mathbf{y} \in \mathcal{V}(\mathfrak{a}_{\vec{m}})$. -/
noncomputable def orbitIndicator (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] (y : vanishingSet k m) : CirculantRing k m :=
  (exists_orbitIndicator hm y).choose

/-- Definitional unfolding of `CirculantRing.orbitIndicator`. -/
theorem orbitIndicator_def (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] (y : vanishingSet k m) :
    orbitIndicator hm y = (exists_orbitIndicator hm y).choose := by rfl

/-- Evaluation of `CirculantRing.orbitIndicator` on and off the Galois orbit of `y`. -/
theorem evalAlgClosure_orbitIndicator (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] (y : vanishingSet k m) :
    (∀ x ∈ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y,
      evalAlgClosure (orbitIndicator hm y) x = 1) ∧
    (∀ x ∉ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y,
      evalAlgClosure (orbitIndicator hm y) x = 0) :=
  (exists_orbitIndicator hm y).choose_spec

/-- For positive parameters $m_i$, every $a \in k(\mathbf{x})$ is realized as $p(\mathbf{x})$ for
some $p \in \mathcal{C}_{\vec{m}/k}$. -/
theorem exists_evalAlgClosure_eq (hm : ∀ i : Fin n, 0 < m i) (x : vanishingSet k m)
    {a : AlgebraicClosure k} (ha : a ∈ pointField k x) :
    ∃ p : CirculantRing k m, evalAlgClosure p x = a := by
  have ha' : a ∈ (MvPolynomial.aeval (R := k) x.1).range := by
    rw [MvPolynomial.aeval_range, ← toSubalgebra_pointField_eq_adjoin hm x]; exact ha
  obtain ⟨P, rfl⟩ := ha'
  exact ⟨mk k m P, evalAlgClosure_mk P x⟩

end IndicatorsAndInterpolation

/-! ### Orbit transversals and Wedderburn decomposition -/

/-- Predicate asserting that $S \subseteq \mathcal{V}(\mathfrak{a}_{\vec{m}})$ is a complete set
of representatives for the orbits of the geometric Galois action $\alpha_{\vec{m}/k}$. -/
def IsOrbitTransversal (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ)
    (S : Set (vanishingSet k m)) : Prop :=
  Set.BijOn
    (Quotient.mk
      (MulAction.orbitRel (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (vanishingSet k m)))
    S Set.univ

/-- Definitional unfolding of `CirculantRing.IsOrbitTransversal`. -/
theorem isOrbitTransversal_def (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ)
    (S : Set (vanishingSet k m)) :
    IsOrbitTransversal k m S =
      Set.BijOn
        (Quotient.mk
          (MulAction.orbitRel (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (vanishingSet k m)))
        S Set.univ := by rfl

/-- Every vanishing set `CirculantRing.vanishingSet k m` admits an orbit transversal under the
geometric Galois action. -/
theorem exists_isOrbitTransversal (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    ∃ S : Set (vanishingSet k m), IsOrbitTransversal k m S := by
  let s := MulAction.orbitRel (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) (vanishingSet k m)
  refine ⟨Set.range (Quotient.out (s := s)), ?_⟩
  rw [isOrbitTransversal_def]
  refine ⟨Set.mapsTo_univ _ _, ?_, fun q _ ↦
    ⟨Quotient.out q, Set.mem_range_self q, Quotient.out_eq q⟩⟩
  rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hq
  rw [Quotient.out_eq, Quotient.out_eq] at hq; rw [hq]

section WedderburnTheorem

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- Equivalent orbit-disjointness and orbit-covering characterization of
`CirculantRing.IsOrbitTransversal`. -/
@[simp, grind =]
theorem isOrbitTransversal_iff {S : Set (vanishingSet k m)} :
    IsOrbitTransversal k m S ↔
      (∀ x ∈ S, ∀ y ∈ S,
        x ∈ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y → x = y) ∧
      (∀ z : vanishingSet k m,
        ∃ y ∈ S, z ∈ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y) := by
  rw [isOrbitTransversal_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hinj, hsurj⟩
    refine ⟨fun x hx y hy hxy ↦ hinj hx hy (Quotient.sound hxy), fun z ↦ ?_⟩
    obtain ⟨y, hyS, hyz⟩ := hsurj (Set.mem_univ (Quotient.mk _ z))
    exact ⟨y, hyS, Quotient.exact hyz.symm⟩
  · rintro ⟨hdisj, hcov⟩
    refine ⟨Set.mapsTo_univ _ _, fun x hx y hy hq ↦ hdisj x hx y hy (Quotient.exact hq), ?_⟩
    intro q _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨y, hyS, hzy⟩ := hcov z
    exact ⟨y, hyS, (Quotient.sound hzy).symm⟩

/-- **Interpolation over Galois Orbit Representatives**: for a semisimple circulant ring with
positive parameters $m_i$, an orbit transversal $S \subseteq \mathcal{V}(\mathfrak{a}_{\vec{m}})$,
and any family $F(\mathbf{x}) \in k(\mathbf{x})$ ($\mathbf{x} \in S$), there exists a polynomial
$f \in k[X_0, \dots, X_{n-1}]$ satisfying $f(\mathbf{x}) = F(\mathbf{x})$ for every
$\mathbf{x} \in S$. -/
theorem exists_mvPolynomial_aeval_eq (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] {S : Set (vanishingSet k m)}
    (hS : IsOrbitTransversal k m S) (F : S → AlgebraicClosure k)
    (hF : ∀ x : S, F x ∈ pointField k x.1) :
    ∃ f : MvPolynomial (Fin n) k, ∀ x : S, MvPolynomial.aeval x.1.1 f = F x := by
  classical
  have : Finite (vanishingSet k m) := (finite_vanishingSet (k := k) hm).to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  choose p hp using fun y : S ↦ exists_evalAlgClosure_eq hm y.1 (hF y)
  obtain ⟨f, hf⟩ := mk_surjective k m (∑ y : S, p y * orbitIndicator hm y.1)
  refine ⟨f, fun x ↦ ?_⟩
  rw [← evalAlgClosure_mk, hf, evalAlgClosure_sum, Finset.sum_eq_single x]
  · rw [evalAlgClosure_mul, hp x,
      (evalAlgClosure_orbitIndicator hm x.1).1 x.1 (MulAction.mem_orbit_self x.1), mul_one]
  · intro y _ hyx
    have hnot : x.1 ∉ MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) y.1 := fun hmem ↦
      hyx (Subtype.ext ((isOrbitTransversal_iff.mp hS).1 x.1 x.2 y.1 y.2 hmem).symm)
    rw [evalAlgClosure_mul, (evalAlgClosure_orbitIndicator hm y.1).2 x.1 hnot, mul_zero]
  · exact fun hx ↦ False.elim (hx (Finset.mem_univ x))

/-- **Wedderburn Decomposition Isomorphism**: for a semisimple circulant ring `CirculantRing k m`
with positive parameters $m_i$ and any orbit transversal $S \subseteq
\mathcal{V}(\mathfrak{a}_{\vec{m}})$ under $\mathrm{Gal}(k_{\vec{m}}/k)$, evaluation at $S$ gives
an explicit $k$-algebra isomorphism
$\mathcal{C}_{\vec{m}/k} \simeq_{\mathrm{Alg}[k]} \prod_{\mathbf{x} \in S} k(\mathbf{x})$. -/
noncomputable def wedderburnEquiv (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] {S : Set (vanishingSet k m)}
    (hS : IsOrbitTransversal k m S) :
    CirculantRing k m ≃ₐ[k] (∀ x : S, pointField k x.1) :=
  AlgEquiv.ofBijective
    (AlgHom.pi fun x : S ↦
      AlgHom.codRestrict
        { toFun := fun f ↦ evalAlgClosure f x.1
          map_one' := evalAlgClosure_one x.1
          map_mul' := fun f g ↦ evalAlgClosure_mul f g x.1
          map_zero' := evalAlgClosure_zero x.1
          map_add' := fun f g ↦ evalAlgClosure_add f g x.1
          commutes' := fun c ↦ evalAlgClosure_algebraMap c x.1 }
        (pointField k x.1).toSubalgebra
        fun f ↦ evalAlgClosure_mem_pointField f x.1)
    ⟨(injective_iff_map_eq_zero _).mpr fun f hf ↦ by
      apply toCyclotomicExt_injective hm
      rw [map_zero]
      apply (cyclotomicExtWedderburnEquiv hm).injective
      rw [map_zero]
      ext z
      rw [Pi.zero_apply, cyclotomicExtWedderburnEquiv_apply]
      obtain ⟨y, hyS, σ, rfl⟩ := (isOrbitTransversal_iff.mp hS).2 z
      rw [← galois_evalExt_toCyclotomicExt σ f y]
      have hy0 : evalAlgClosure f y = 0 := congrArg Subtype.val (congrFun hf ⟨y, hyS⟩)
      have hy_ext : evalExt (toCyclotomicExt k m f) y = 0 :=
        (cyclotomicExt k m).val.injective
          (by rw [map_zero]; exact (coe_evalExt_toCyclotomicExt f y).trans hy0)
      rw [hy_ext, map_zero],
    fun g ↦ by
      obtain ⟨P, hP⟩ := exists_mvPolynomial_aeval_eq hm hS
        (fun x ↦ (g x : AlgebraicClosure k)) (fun x ↦ (g x).2)
      refine ⟨mk k m P, funext fun x ↦ Subtype.ext ?_⟩
      change evalAlgClosure (mk k m P) x.1 = (g x : AlgebraicClosure k)
      rw [evalAlgClosure_mk]; exact hP x⟩

/-- Definitional unfolding of `CirculantRing.wedderburnEquiv`. -/
theorem wedderburnEquiv_def (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] {S : Set (vanishingSet k m)}
    (hS : IsOrbitTransversal k m S) :
    wedderburnEquiv hm hS =
      AlgEquiv.ofBijective
        (AlgHom.pi fun x : S ↦
          AlgHom.codRestrict
            { toFun := fun f ↦ evalAlgClosure f x.1
              map_one' := evalAlgClosure_one x.1
              map_mul' := fun f g ↦ evalAlgClosure_mul f g x.1
              map_zero' := evalAlgClosure_zero x.1
              map_add' := fun f g ↦ evalAlgClosure_add f g x.1
              commutes' := fun c ↦ evalAlgClosure_algebraMap c x.1 }
            (pointField k x.1).toSubalgebra
            fun f ↦ evalAlgClosure_mem_pointField f x.1)
        ⟨(injective_iff_map_eq_zero _).mpr fun f hf ↦ by
          apply toCyclotomicExt_injective hm
          rw [map_zero]
          apply (cyclotomicExtWedderburnEquiv hm).injective
          rw [map_zero]
          ext z
          rw [Pi.zero_apply, cyclotomicExtWedderburnEquiv_apply]
          obtain ⟨y, hyS, σ, rfl⟩ := (isOrbitTransversal_iff.mp hS).2 z
          rw [← galois_evalExt_toCyclotomicExt σ f y]
          have hy0 : evalAlgClosure f y = 0 := congrArg Subtype.val (congrFun hf ⟨y, hyS⟩)
          have hy_ext : evalExt (toCyclotomicExt k m f) y = 0 :=
            (cyclotomicExt k m).val.injective
              (by rw [map_zero]; exact (coe_evalExt_toCyclotomicExt f y).trans hy0)
          rw [hy_ext, map_zero],
        fun g ↦ by
          obtain ⟨P, hP⟩ := exists_mvPolynomial_aeval_eq hm hS
            (fun x ↦ (g x : AlgebraicClosure k)) (fun x ↦ (g x).2)
          refine ⟨mk k m P, funext fun x ↦ Subtype.ext ?_⟩
          change evalAlgClosure (mk k m P) x.1 = (g x : AlgebraicClosure k)
          rw [evalAlgClosure_mk]; exact hP x⟩ := by rfl

/-- Evaluation of `CirculantRing.wedderburnEquiv` on an arbitrary element `f` at `x ∈ S`, coerced
to `AlgebraicClosure k`. -/
@[simp]
theorem coe_wedderburnEquiv_apply (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] {S : Set (vanishingSet k m)}
    (hS : IsOrbitTransversal k m S) (f : CirculantRing k m) (x : S) :
    ((wedderburnEquiv hm hS f x : pointField k x.1) : AlgebraicClosure k) =
      evalAlgClosure f x.1 := by rfl

/-- Evaluation of `CirculantRing.wedderburnEquiv` on the quotient class of a polynomial `P` at an
orbit representative `x ∈ S`. -/
theorem coe_wedderburnEquiv_mk (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] {S : Set (vanishingSet k m)}
    (hS : IsOrbitTransversal k m S) (P : MvPolynomial (Fin n) k) (x : S) :
    ((wedderburnEquiv hm hS (mk k m P) x : pointField k x.1) : AlgebraicClosure k) =
      MvPolynomial.aeval x.1.1 P := by
  rw [coe_wedderburnEquiv_apply, evalAlgClosure_mk]

/-- **Wedderburn Decomposition Theorem for Semisimple Circulant Rings**: for any field `k`,
semisimple circulant ring `CirculantRing k m` with positive parameters $m_i$, and orbit transversal
$S \subseteq \mathcal{V}(\mathfrak{a}_{\vec{m}})$, evaluation at $S$ yields a $k$-algebra
isomorphism $\mathcal{C}_{\vec{m}/k} \simeq_{\mathrm{Alg}[k]} \prod_{\mathbf{x} \in S}
k(\mathbf{x})$ where each simple field factor has degree $[k(\mathbf{x}) : k] =
\#\mathrm{Orb}(\mathbf{x})$. -/
theorem wedderburn_decomposition (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] {S : Set (vanishingSet k m)}
    (hS : IsOrbitTransversal k m S) :
    (∃ e : CirculantRing k m ≃ₐ[k] (∀ x : S, pointField k x.1),
      ∀ (f : CirculantRing k m) (x : S),
        ((e f x : pointField k x.1) : AlgebraicClosure k) = evalAlgClosure f x.1) ∧
    (∀ x : S,
      Module.finrank k (pointField k x.1) =
        Nat.card (MulAction.orbit (cyclotomicExt k m ≃ₐ[k] cyclotomicExt k m) x.1)) :=
  ⟨⟨wedderburnEquiv hm hS, coe_wedderburnEquiv_apply hm hS⟩,
    fun x ↦ finrank_pointField_eq_natCard_orbit hm x.1⟩

/-! ### Étale and separable structure of semisimple circulant rings -/

/-- Every semisimple circulant ring `CirculantRing k m` with positive parameters $m_i$ over a field
`k` is an étale $k$-algebra. -/
theorem etale_of_isSemisimpleRing (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] :
    Algebra.Etale k (CirculantRing k m) := by
  obtain ⟨S, hS⟩ := exists_isOrbitTransversal k m
  have : Finite (vanishingSet k m) := (finite_vanishingSet (k := k) hm).to_subtype
  have : ∀ x : S, Algebra.Etale k (pointField k x.1) := fun x ↦ by
    have : FiniteDimensional k (pointField k x.1) := finiteDimensional_pointField hm x.1
    have : Algebra.IsSeparable k (pointField k x.1) := (isGalois_pointField hm x.1).1
    have : Algebra.FormallyEtale k (pointField k x.1) :=
      Algebra.FormallyEtale.of_isSeparable k (pointField k x.1)
    have : Algebra.FinitePresentation k (pointField k x.1) :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact ⟨inferInstance, inferInstance⟩
  exact Algebra.Etale.of_equiv (wedderburnEquiv hm hS).symm

/-- Every semisimple circulant ring `CirculantRing k m` with positive parameters $m_i$ over a field
`k` is a separable $k$-algebra. -/
theorem isSeparable_of_isSemisimpleRing (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] :
    Algebra.IsSeparable k (CirculantRing k m) := by
  classical
  obtain ⟨S, hS⟩ := exists_isOrbitTransversal k m
  have : Finite (vanishingSet k m) := (finite_vanishingSet (k := k) hm).to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  have hpi : Algebra.IsSeparable k (∀ x : S, pointField k x.1) := by
    refine ⟨fun g ↦ ?_⟩
    let M : Finset k[X] := Finset.univ.image fun x : S ↦ minpoly k (g x)
    have hM_prop : ∀ p ∈ M, p.Monic ∧ Irreducible p ∧ p.Separable := by
      intro p hp
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
      have : IsGalois k (pointField k x.1) := isGalois_pointField hm x.1
      exact ⟨minpoly.monic (IsGalois.integral k (g x)),
        minpoly.irreducible (IsGalois.integral k (g x)), IsGalois.separable k (g x)⟩
    have hQ_sep : (∏ p ∈ M, p).Separable := by
      refine Polynomial.separable_prod' ?_ fun p hp ↦ (hM_prop p hp).2.2
      intro p hp q hq hpq
      obtain ⟨hp_mon, hp_irr, -⟩ := hM_prop p hp
      obtain ⟨hq_mon, hq_irr, -⟩ := hM_prop q hq
      rw [hp_irr.coprime_iff_not_dvd]
      exact fun hdvd ↦ hpq (eq_of_monic_of_associated hp_mon hq_mon
        (hp_irr.associated_of_dvd hq_irr hdvd))
    have hQ_aeval : Polynomial.aeval g (∏ p ∈ M, p) = 0 := by
      ext x
      have hproj : (Pi.evalAlgHom k (fun y : S ↦ pointField k y.1) x).comp
          (Polynomial.aeval g) = Polynomial.aeval (g x) := by
        apply Polynomial.algHom_ext; simp
      have hx_eval : (Polynomial.aeval g (∏ p ∈ M, p)) x = Polynomial.aeval (g x) (∏ p ∈ M, p) :=
        AlgHom.congr_fun hproj (∏ p ∈ M, p)
      rw [hx_eval, map_prod, Finset.prod_eq_zero
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)) (minpoly.aeval k (g x)), Pi.zero_apply]
    exact hQ_sep.of_dvd (minpoly.dvd k g hQ_aeval)
  exact AlgEquiv.Algebra.isSeparable (wedderburnEquiv hm hS).symm

end WedderburnTheorem

end CirculantRing

end Papers.arxiv_2406_11436
