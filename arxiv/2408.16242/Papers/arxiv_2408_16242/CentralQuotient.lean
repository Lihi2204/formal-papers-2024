module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16242.CentralBasis
public import Papers.arxiv_2408_16242.CentralInvariance
public import Papers.arxiv_2408_16242.GramianCriterion

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Conj

/-!
# Quotient Reduction for Non-Faithful Central Characters and Prime-Order Centers

This module formalizes Section 3.3 of Toshiyuki Abe, *Harada's conjecture II and Gramian
determinants* (`arXiv:2408.16242v1`). For a finite group $G$, a central subgroup $Z \le Z(G)$, and
a central character $\phi \in \mathrm{Irr}(Z)$ with kernel $N = \ker\phi$ and induced faithful
character $\overline{\phi} \in \mathrm{Irr}(Z/N)$, we construct the quotient reduction
$F_\phi : e_\phi Z(\mathbb{C}[G]) \xrightarrow{\sim} e_{\overline{\phi}} Z(\mathbb{C}[G/N])$
preserving the trace Hermitian form, establish the scaling identities for $\gamma_\phi$, $c_\phi$,
and $\mu_\phi$, specialize to $\phi = 1_Z$, prove the exact subgroup-grouped Harada-number
factorization, establish inversion symmetry $\mu_{\phi^{-1}}(G) = \mu_\phi(G)$, and derive the
prime-order center formulas and integrality criterion.

## Main declarations

* `Papers.«arxiv-2408.16242».centerQuotAlgHom`, `mapDomainAlgHom_centralIdempotent`,
  `mapDomainAlgHom_centralIdempotent_mul`, `phiIdealEquiv`,
  `natCard_conjClass_eq_mul_map_quotientGroup_mk'`, `centerQuotAlgHom_classSumCenter`,
  `gammaPhi_eq_kappa_sq_mul_quotient`: quotient projection on group-algebra centers, the trace-form
  preserving isomorphism on $e_\phi Z(\mathbb{C}[G])$, class-size and class-sum scaling, and the
  Gramian reduction identity (`\label{lemma3-6}`).
* `Papers.«arxiv-2408.16242».cPhi_eq_quotient`, `muPhi_eq_kappa_sq_mul_quotient`: invariance of
  $c_\phi$ and quotient reduction for $\mu_\phi$ (`\label{prop4-12}`, `\label{gram3-18}`).
* `Papers.«arxiv-2408.16242».muPhi_one_eq_kappa_sq_mul_muVal_quot`, `muPhi_one`: specialization to
  the trivial character $\phi = 1_Z$ (`\label{coro4-13}`, `\label{gram3-19}`).
* `Papers.«arxiv-2408.16242».haradaNumber_sq_eq_prod_kappa_mul_prod_muPhi_quot`,
  `haradaNumber_sq_eq_prod_subgroup_kappa_mul_prod_muPhi_quot`: exact Harada-number factorization
  with kernel-fiber exponents (repaired `\label{thm4-12}`, `\label{gram3-20}`).
* `Papers.«arxiv-2408.16242».gammaPhi_inv`, `cPhi_inv`, `muPhi_inv`: inversion symmetry under
  $\phi \mapsto \phi^{-1}$.
* `Papers.«arxiv-2408.16242».muVal_eq_prime_pow_mul_prod`,
  `muVal_eq_prime_pow_mul_prod_Ico`, `haradaNumber_eq_prime_pow_mul_prod_of_two_lt`,
  `haradaNumber_int_of_prime_center`: prime-order center formulas and integrality implication
  (`\label{Prime}`, `\label{eqn3-22}`, Remark 3.10).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 3.3 (lines 866–1122):
  * Lemma 3.5 (`\label{lemma3-6}`, lines 877–925): `mapDomainAlgHom_centralIdempotent_mul`,
    `phiIdealEquiv`, `natCard_conjClass_eq_mul_map_quotientGroup_mk'`,
    `centerQuotAlgHom_classSumCenter`, `gammaPhi_eq_kappa_sq_mul_quotient`.
  * Proposition 3.6 (`\label{prop4-12}`, `\label{gram3-18}`, lines 927–958): `cPhi_eq_quotient`,
    `muPhi_eq_kappa_sq_mul_quotient`.
  * Corollary 3.7 (`\label{coro4-13}`, `\label{gram3-19}`, lines 961–967):
    `muPhi_one_eq_kappa_sq_mul_muVal_quot`, `muPhi_one`.
  * Theorem 3.8 (`\label{thm4-12}`, `\label{gram3-20}`, lines 970–976, repaired):
    `haradaNumber_sq_eq_prod_kappa_mul_prod_muPhi_quot`,
    `haradaNumber_sq_eq_prod_subgroup_kappa_mul_prod_muPhi_quot`.
  * Corollary 3.9 (`\label{Prime}`, `\label{eqn3-22}`, lines 1104–1118): `gammaPhi_inv`,
    `cPhi_inv`, `muPhi_inv`, `muVal_eq_prime_pow_mul_prod`, `muVal_eq_prime_pow_mul_prod_Ico`,
    `haradaNumber_eq_prime_pow_mul_prod_of_two_lt`.
  * Remark 3.10 (lines 1119–1122): `haradaNumber_int_of_prime_center`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

universe u

/-! ### 1. Quotient projection on `ℂ[G]` and `Z(ℂ[G])`, and Lemma 3.5 -/

section QuotientReduction

variable {G : Type u} [Group G] {Z : Subgroup G}

private theorem mapDomainAlgHom_surjective (N : Subgroup G) [N.Normal] :
    Function.Surjective (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N)) := by
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add b₁ b₂ hb₁ hb₂ =>
    obtain ⟨a₁, rfl⟩ := hb₁
    obtain ⟨a₂, rfl⟩ := hb₂
    exact ⟨a₁ + a₂, map_add _ a₁ a₂⟩
  | single u c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N u
    exact ⟨MonoidAlgebra.single g c, by simp [MonoidAlgebra.mapDomainAlgHom_apply]⟩

private theorem mapDomainAlgHom_groupAlgConj {H : Type*} [Group H] (f : G →* H)
    (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ f (groupAlgConj G x) =
      groupAlgConj H (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single g c =>
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, map_inv]

/-- The surjective `ℂ`-algebra homomorphism `Z(ℂ[G]) →ₐ[ℂ] Z(ℂ[G ⧸ N])` induced by the canonical
quotient projection `π_N : G →* G ⧸ N`. -/
noncomputable def centerQuotAlgHom (N : Subgroup G) [N.Normal] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) →ₐ[ℂ]
      Subalgebra.center ℂ (MonoidAlgebra ℂ (G ⧸ N)) where
  toFun z :=
    ⟨MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N) z.1, by
      rw [Subalgebra.mem_center_iff]
      intro b
      obtain ⟨a, rfl⟩ := mapDomainAlgHom_surjective N b
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.2 a]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z w := Subtype.ext (map_mul _ z.1 w.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' z w := Subtype.ext (map_add _ z.1 w.1)
  commutes' r := Subtype.ext ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N)).commutes r)

/-- Coercion rule for `centerQuotAlgHom`. -/
@[simp]
theorem centerQuotAlgHom_coe (N : Subgroup G) [N.Normal]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    (centerQuotAlgHom N z : MonoidAlgebra ℂ (G ⧸ N)) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N) z.1 :=
  (rfl)

/-- `centerQuotAlgHom N` intertwines the center skew-linear involutions `centerConj`. -/
theorem centerQuotAlgHom_conj (N : Subgroup G) [N.Normal]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centerQuotAlgHom N (centerConj G z) = centerConj (G ⧸ N) (centerQuotAlgHom N z) := by
  apply Subtype.ext
  rw [centerQuotAlgHom_coe, centerConj_coe, centerConj_coe, centerQuotAlgHom_coe]
  exact mapDomainAlgHom_groupAlgConj (QuotientGroup.mk' N) z.1

/-- The kernel of the induced faithful character `φ̄` on `Z / ker φ` is trivial as a subgroup of
`G ⧸ ker φ`. -/
@[simp]
theorem centralKer_inducedChar (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralKer (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) = ⊥ := by
  ext u
  rw [mem_centralKer_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨hu, hφ⟩
    have hmem : (⟨u, hu⟩ : quotCentralSubgroup hZ φ) ∈ (inducedChar hZ φ).ker := hφ
    rw [inducedChar_ker_eq_bot, Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · rintro rfl
    exact ⟨(quotCentralSubgroup hZ φ).one_mem, map_one _⟩

private theorem natCard_Z_eq_quotCentralSubgroup_mul_centralKer
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Nat.card Z = Nat.card (quotCentralSubgroup hZ φ) * Nat.card (centralKer hZ φ) := by
  let N := centralKer hZ φ
  let f : Z →* quotCentralSubgroup hZ φ :=
    { toFun := fun z ↦ ⟨QuotientGroup.mk' N z.1, mem_quotCentralSubgroup_of_mem hZ φ z.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1) }
  have hsurj : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨z, hz, rfl⟩ := (mem_quotCentralSubgroup_iff hZ φ).mp hu
    exact ⟨⟨z, hz⟩, rfl⟩
  have hker : f.ker = N.subgroupOf Z := by
    ext z
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, f, MonoidHom.coe_mk,
      OneHom.coe_mk, OneMemClass.coe_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hq : Nat.card (Z ⧸ f.ker) = Nat.card (quotCentralSubgroup hZ φ) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  have hk : Nat.card f.ker = Nat.card N := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (centralKer_le hZ φ)).toEquiv
  rw [← hq, ← hk]
  exact (Subgroup.index_mul_card f.ker).symm

/-- The quotient projection `π_N : ℂ[G] →ₐ[ℂ] ℂ[G ⧸ N]` maps the central idempotent `e_φ` to
`e_{φ̄}`. -/
theorem mapDomainAlgHom_centralIdempotent [Finite G] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' (centralKer hZ φ))
        (centralIdempotent hZ φ : MonoidAlgebra ℂ G) =
      (centralIdempotent (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) :
        MonoidAlgebra ℂ (G ⧸ centralKer hZ φ)) := by
  classical
  let N := centralKer hZ φ
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype (quotCentralSubgroup hZ φ) := Fintype.ofFinite _
  let _ : Fintype N := Fintype.ofFinite N
  let f : Z → quotCentralSubgroup hZ φ :=
    fun z ↦ ⟨QuotientGroup.mk' N z.1, mem_quotCentralSubgroup_of_mem hZ φ z.2⟩
  rw [centralIdempotent_coe_eq_sum, centralIdempotent_coe_eq_sum, map_smul, map_sum]
  have hterm : ∀ z : Z,
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' (centralKer hZ φ))
          (star (φ z : ℂ) • MonoidAlgebra.of ℂ G (z : G)) =
        star (inducedChar hZ φ (f z) : ℂ) •
          MonoidAlgebra.of ℂ (G ⧸ N) ((f z : quotCentralSubgroup hZ φ) : G ⧸ N) := fun z ↦ by
    rw [map_smul, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
    congr 2
    exact congrArg Units.val (inducedChar_apply hZ φ z).symm
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  set g : quotCentralSubgroup hZ φ → MonoidAlgebra ℂ (G ⧸ N) :=
    fun u ↦ star (inducedChar hZ φ u : ℂ) • MonoidAlgebra.of ℂ (G ⧸ N) (u : G ⧸ N)
  have hfiber : ∑ z : Z, g (f z) = (Nat.card N : ℂ) • ∑ u : quotCentralSubgroup hZ φ, g u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    obtain ⟨z₀, hz₀, hu₀⟩ := (mem_quotCentralSubgroup_iff hZ φ).mp u.2
    have hfz₀ : f ⟨z₀, hz₀⟩ = u := Subtype.ext hu₀
    rw [Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2],
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1; norm_cast
    rw [← Fintype.card_eq_nat_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun z hz ↦ ⟨z₀⁻¹ * z.1, by
        have hEq : QuotientGroup.mk' N z.1 = QuotientGroup.mk' N z₀ := by
          have h1 : f z = f ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp hz).2.trans hfz₀.symm
          exact congrArg Subtype.val h1
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' N (z₀⁻¹ * z.1) = 1
        rw [map_mul, map_inv, hEq, inv_mul_cancel]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun z₁ _ z₂ _ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
      fun n _ ↦ ⟨⟨z₀ * n.1, Z.mul_mem hz₀ (centralKer_le hZ φ n.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
          change QuotientGroup.mk' N (z₀ * n.1) = u.1
          rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff n.1).mpr n.2, mul_one, ← hu₀]⟩,
        Subtype.ext (inv_mul_cancel_left z₀ n.1)⟩
  change (Nat.card Z : ℂ)⁻¹ • ∑ z : Z, g (f z) = _
  rw [hfiber, smul_smul]
  have hcard : (Nat.card Z : ℂ) =
      (Nat.card (quotCentralSubgroup hZ φ) : ℂ) * (Nat.card N : ℂ) := by
    exact_mod_cast natCard_Z_eq_quotCentralSubgroup_mul_centralKer hZ φ
  have hN_ne : (Nat.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsc : (Nat.card Z : ℂ)⁻¹ * (Nat.card N : ℂ) =
      (Nat.card (quotCentralSubgroup hZ φ) : ℂ)⁻¹ := by
    rw [hcard, mul_inv_rev, mul_comm (Nat.card N : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hN_ne, mul_one]
  rw [hsc]

/-- Quotient projection of `e_φ * u` equals `e_{φ̄} * π_N(u)`. -/
theorem mapDomainAlgHom_centralIdempotent_mul [Finite G] (hZ : Z ≤ Subgroup.center G)
    (φ : Z →* ℂˣ) (u : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' (centralKer hZ φ))
        ((centralIdempotent hZ φ : MonoidAlgebra ℂ G) * u) =
      (centralIdempotent (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) :
          MonoidAlgebra ℂ (G ⧸ centralKer hZ φ)) *
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' (centralKer hZ φ)) u := by
  rw [map_mul, mapDomainAlgHom_centralIdempotent hZ φ]

/-- `centerQuotAlgHom (centralKer hZ φ)` maps `e_φ` to `e_{φ̄}`. -/
@[simp]
theorem centerQuotAlgHom_centralIdempotent [Finite G] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centerQuotAlgHom (centralKer hZ φ) (centralIdempotent hZ φ) =
      centralIdempotent (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) :=
  Subtype.ext (mapDomainAlgHom_centralIdempotent hZ φ)

/-- `centerQuotAlgHom (centralKer hZ φ)` maps `phiIdeal hZ φ` into the corresponding central ideal
over the quotient group. -/
theorem centerQuotAlgHom_mem_phiIdeal [Finite G] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {x : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hx : x ∈ phiIdeal hZ φ) :
    centerQuotAlgHom (centralKer hZ φ) x ∈
      phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) := by
  rw [mem_phiIdeal_iff] at hx ⊢
  rw [← centerQuotAlgHom_centralIdempotent hZ φ, ← map_mul, hx]

/-! #### Class-size and class-sum projection formulas -/

private theorem exists_rep_of_mk_eq_map_mk (N : Subgroup G) [N.Normal] (C : ConjClasses G)
    {y : G ⧸ N} (hy : ConjClasses.mk y = ConjClasses.map (QuotientGroup.mk' N) C) :
    ∃ x₀ : G, ConjClasses.mk x₀ = C ∧ QuotientGroup.mk' N x₀ = y := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj] at hy
  obtain ⟨v, hv⟩ := isConj_iff.mp hy.symm
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N v
  refine ⟨u * g * u⁻¹, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, rfl⟩).symm, ?_⟩
  simpa [map_mul, map_inv] using hv

private noncomputable def conjClassFiberEquiv (hZ : Z ≤ Subgroup.center G) (N : Subgroup G)
    [N.Normal] (hNZ : N ≤ Z) (C : ConjClasses G) (hCN : annZ hZ C ≤ N)
    {y : G ⧸ N} (hy : ConjClasses.mk y = ConjClasses.map (QuotientGroup.mk' N) C) :
    {x : G // ConjClasses.mk x = C ∧ QuotientGroup.mk' N x = y} ≃ annZ hZ C :=
  let hrep := exists_rep_of_mk_eq_map_mk N C hy
  let x₀ := hrep.choose
  have hx₀C : ConjClasses.mk x₀ = C := hrep.choose_spec.1
  have hx₀y : QuotientGroup.mk' N x₀ = y := hrep.choose_spec.2
  { toFun := fun x ↦ ⟨x.1 * x₀⁻¹, by
      have hn : x.1 * x₀⁻¹ ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' N (x.1 * x₀⁻¹) = 1
        rw [map_mul, map_inv, x.2.2, hx₀y, mul_inv_cancel]
      refine (mem_annZ_iff hZ C).mpr ⟨hNZ hn, ?_⟩
      calc
        zMulClass hZ ⟨x.1 * x₀⁻¹, hNZ hn⟩ C
            = zMulClass hZ ⟨x.1 * x₀⁻¹, hNZ hn⟩ (ConjClasses.mk x₀) :=
              congrArg (zMulClass hZ ⟨x.1 * x₀⁻¹, hNZ hn⟩) hx₀C.symm
        _ = ConjClasses.mk (x.1 * x₀⁻¹ * x₀) := zMulClass_mk hZ ⟨x.1 * x₀⁻¹, hNZ hn⟩ x₀
        _ = ConjClasses.mk x.1 := by rw [inv_mul_cancel_right]
        _ = C := x.2.1⟩
    invFun := fun a ↦ ⟨a.1 * x₀, by
      refine ⟨?_, ?_⟩
      · have haC : zMulClass hZ ⟨a.1, annZ_le hZ C a.2⟩ C = C :=
          ((mem_annZ_iff hZ C).mp a.2).2
        calc
          ConjClasses.mk (a.1 * x₀)
              = zMulClass hZ ⟨a.1, annZ_le hZ C a.2⟩ (ConjClasses.mk x₀) :=
                (zMulClass_mk hZ ⟨a.1, annZ_le hZ C a.2⟩ x₀).symm
          _ = zMulClass hZ ⟨a.1, annZ_le hZ C a.2⟩ C :=
                congrArg (zMulClass hZ ⟨a.1, annZ_le hZ C a.2⟩) hx₀C
          _ = C := haC
      · rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a.1).mpr (hCN a.2),
          one_mul, hx₀y]⟩
    left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_right x.1 x₀)
    right_inv := fun a ↦ Subtype.ext (mul_inv_cancel_right a.1 x₀) }

/-- For `N ≤ Z` and a conjugacy class `C` of `G` with `Ann_Z(C) ≤ N`, the cardinality of `C`
satisfies `|C| = |Ann_Z(C)| · |π_N(C)|`. -/
theorem natCard_conjClass_eq_mul_map_quotientGroup_mk' [Finite G] (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z) (C : ConjClasses G) (hCN : annZ hZ C ≤ N) :
    Nat.card C.carrier =
      Nat.card (annZ hZ C) * Nat.card (ConjClasses.map (QuotientGroup.mk' N) C).carrier := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype C.carrier := Fintype.ofFinite _
  let _ : Fintype (ConjClasses.map (QuotientGroup.mk' N) C).carrier := Fintype.ofFinite _
  let _ : Fintype (annZ hZ C) := Fintype.ofFinite _
  let f : C.carrier → (ConjClasses.map (QuotientGroup.mk' N) C).carrier := fun x ↦
    ⟨QuotientGroup.mk' N x.1, ConjClasses.mem_carrier_iff_mk_eq.mpr <| by
      rw [← ConjClasses.map_mk, ConjClasses.mem_carrier_iff_mk_eq.mp x.2]⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ y : (ConjClasses.map (QuotientGroup.mk' N) C).carrier,
      (Finset.univ.filter fun x : C.carrier ↦ f x = y).card = Fintype.card (annZ hZ C) := fun y ↦ by
    have hy : ConjClasses.mk y.1 = ConjClasses.map (QuotientGroup.mk' N) C :=
      ConjClasses.mem_carrier_iff_mk_eq.mp y.2
    let e := conjClassFiberEquiv hZ N hNZ C hCN hy
    let _ : Fintype {x : G // ConjClasses.mk x = C ∧ QuotientGroup.mk' N x = y.1} :=
      Fintype.ofFinite _
    rw [← Fintype.card_congr e, ← Finset.card_univ]
    refine Finset.card_bij
      (fun x hx ↦ ⟨x.1, ConjClasses.mem_carrier_iff_mk_eq.mp x.2,
        congrArg Subtype.val (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      fun x _ ↦ ⟨⟨x.1, ConjClasses.mem_carrier_iff_mk_eq.mpr x.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext x.2.2⟩, rfl⟩
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

omit [Group G] in
private theorem mapDomain_coeff_eq_sum {H : Type*} [Fintype G] [DecidableEq H]
    (f : G → H) (a : MonoidAlgebra ℂ G) (y : H) :
    (MonoidAlgebra.mapDomain f a).coeff y = ∑ g : G, if f g = y then a.coeff g else 0 := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha₁, ha₂,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> simp
  | single g c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · simp

/-- For `N ≤ Z` and a conjugacy class `C` of `G` with `Ann_Z(C) ≤ N`, the quotient projection maps
the class sum `[C]` to `|Ann_Z(C)| • [π_N(C)]`. -/
theorem centerQuotAlgHom_classSumCenter [Fintype G] [DecidableEq G]
    (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z)
    [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)] (C : ConjClasses G) (hCN : annZ hZ C ≤ N) :
    centerQuotAlgHom N (TauCeti.classSumCenter (k := ℂ) C) =
      (Nat.card (annZ hZ C) : ℂ) •
        TauCeti.classSumCenter (k := ℂ) (ConjClasses.map (QuotientGroup.mk' N) C) := by
  classical
  apply Subtype.ext
  ext y
  rw [centerQuotAlgHom_coe, SetLike.val_smul, TauCeti.classSumCenter_coe,
    TauCeti.classSumCenter_coe, MonoidAlgebra.mapDomainAlgHom_apply, mapDomain_coeff_eq_sum,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, TauCeti.classSum_coeff]
  simp_rw [TauCeti.classSum_coeff]
  by_cases hy : ConjClasses.mk y = ConjClasses.map (QuotientGroup.mk' N) C
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), mul_one]
    have hsum :
        (∑ g : G, if QuotientGroup.mk' N g = y then (if ConjClasses.mk g = C then (1 : ℂ) else 0)
            else 0) =
          ((Finset.univ.filter fun g : G ↦ ConjClasses.mk g = C ∧ QuotientGroup.mk' N g = y).card
            : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases h1 : QuotientGroup.mk' N g = y <;> by_cases h2 : ConjClasses.mk g = C <;>
        simp [h1, h2]
    rw [hsum]
    congr 1
    let e := conjClassFiberEquiv hZ N hNZ C hCN hy
    let _ : Fintype {x : G // ConjClasses.mk x = C ∧ QuotientGroup.mk' N x = y} :=
      Fintype.ofFinite _
    let _ : Fintype (annZ hZ C) := Fintype.ofFinite _
    rw [← Fintype.card_eq_nat_card, ← Fintype.card_congr e, ← Finset.card_univ]
    exact Finset.card_bij
      (fun g hg ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    split_ifs with h1 h2
    · exfalso
      apply hy
      rw [← h1, ← ConjClasses.map_mk, h2]
    · rfl
    · rfl

/-! #### Orbit-index equivalence between `G ⧸ Z` and `(G ⧸ ker φ) ⧸ (Z ⧸ ker φ)` -/

/-- Canonical group isomorphism `(G ⧸ ker φ) ⧸ (Z ⧸ ker φ) ≃* G ⧸ Z`. -/
noncomputable def quotQuotEquivKer [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    (G ⧸ centralKer hZ φ) ⧸ quotCentralSubgroup hZ φ ≃* G ⧸ Z :=
  (QuotientGroup.quotientMulEquivOfEq (quotCentralSubgroup_def hZ φ)).trans
    (QuotientGroup.quotientQuotientEquivQuotient (centralKer hZ φ) Z (centralKer_le hZ φ))

private theorem quotQuotEquivKer_mk [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (g : G) :
    quotQuotEquivKer hZ φ
        (QuotientGroup.mk' (quotCentralSubgroup hZ φ) (QuotientGroup.mk' (centralKer hZ φ) g)) =
      QuotientGroup.mk' Z g := by
  let eQ := QuotientGroup.quotientQuotientEquivQuotient (centralKer hZ φ) Z (centralKer_le hZ φ)
  have h1 :
      QuotientGroup.quotientMulEquivOfEq (quotCentralSubgroup_def hZ φ)
          (QuotientGroup.mk' (quotCentralSubgroup hZ φ) (QuotientGroup.mk' (centralKer hZ φ) g)) =
        QuotientGroup.mk' (Z.map (QuotientGroup.mk' (centralKer hZ φ)))
          (QuotientGroup.mk' (centralKer hZ φ) g) := rfl
  change eQ (QuotientGroup.quotientMulEquivOfEq (quotCentralSubgroup_def hZ φ)
      (QuotientGroup.mk' (quotCentralSubgroup hZ φ) (QuotientGroup.mk' (centralKer hZ φ) g))) =
    QuotientGroup.mk' Z g
  rw [h1]
  have h2 : eQ.symm (QuotientGroup.mk' Z g) =
      QuotientGroup.mk' (Z.map (QuotientGroup.mk' (centralKer hZ φ)))
        (QuotientGroup.mk' (centralKer hZ φ) g) :=
    QuotientGroup.quotientQuotientEquivQuotient_symm_mk (centralKer hZ φ) Z (centralKer_le hZ φ) g
  exact (congrArg eQ h2).symm.trans (eQ.apply_symm_apply (QuotientGroup.mk' Z g))

private theorem quotQuotEquivKer_symm_mk [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (g : G) :
    (quotQuotEquivKer hZ φ).symm (QuotientGroup.mk' Z g) =
      QuotientGroup.mk' (quotCentralSubgroup hZ φ) (QuotientGroup.mk' (centralKer hZ φ) g) :=
  (quotQuotEquivKer hZ φ).injective <| by
    rw [MulEquiv.apply_symm_apply, quotQuotEquivKer_mk]

private theorem annZ_eq_of_subgroup_eq {H : Type*} [Group H] {Z₁ Z₂ : Subgroup H}
    (h₁ : Z₁ ≤ Subgroup.center H) (h₂ : Z₂ ≤ Subgroup.center H) (hZeq : Z₁ = Z₂)
    (C : ConjClasses H) :
    annZ h₁ C = annZ h₂ C := by
  subst hZeq
  rfl

private theorem quotQuotEquivKer_symm_orbitAnnZ_eq_bot_iff [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (q : ConjClasses (G ⧸ Z)) :
    orbitAnnZ (quotCentralSubgroup_le_center hZ φ)
        ((quotQuotEquivKer hZ φ).symm.conjClassesEquiv q) = ⊥ ↔
      orbitAnnZ hZ q ≤ centralKer hZ φ := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  have hsymm :
      (quotQuotEquivKer hZ φ).symm.conjClassesEquiv (ConjClasses.mk (QuotientGroup.mk' Z g)) =
        ConjClasses.map (QuotientGroup.mk' (quotCentralSubgroup hZ φ))
          (ConjClasses.map (QuotientGroup.mk' (centralKer hZ φ)) (ConjClasses.mk g)) := by
    rw [MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk, ConjClasses.map_mk,
      quotQuotEquivKer_symm_mk]
  rw [hsymm, orbitAnnZ_map_mk, ← ConjClasses.map_mk (QuotientGroup.mk' Z) g, orbitAnnZ_map_mk,
    annZ_eq_of_subgroup_eq (quotCentralSubgroup_le_center hZ φ)
      (quotSubgroup_le_center hZ (centralKer hZ φ))
      ((quotCentralSubgroup_def hZ φ).trans (quotSubgroup_def hZ (centralKer hZ φ)).symm)]
  exact annZ_map_quotientGroup_mk'_eq_bot_iff hZ (centralKer hZ φ) (centralKer_le hZ φ)
    (ConjClasses.mk g)

private noncomputable def quotOrbitIndexEquiv [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (φ : Z →* ℂˣ) :
    {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} ≃
      {r : ConjClasses ((G ⧸ centralKer hZ φ) ⧸ quotCentralSubgroup hZ φ) //
        orbitAnnZ (quotCentralSubgroup_le_center hZ φ) r ≤
          centralKer (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ)} :=
  let eC := (quotQuotEquivKer hZ φ).conjClassesEquiv
  { toFun := fun q ↦ ⟨eC.symm q.1, by
      rw [centralKer_inducedChar, le_bot_iff, ← MulEquiv.conjClassesEquiv_symm]
      exact (quotQuotEquivKer_symm_orbitAnnZ_eq_bot_iff hZ φ q.1).mpr q.2⟩
    invFun := fun r ↦ ⟨eC r.1, by
      have hr : orbitAnnZ (quotCentralSubgroup_le_center hZ φ) r.1 = ⊥ :=
        le_bot_iff.mp (r.2.trans (centralKer_inducedChar hZ φ).le)
      have h1 : (quotQuotEquivKer hZ φ).symm.conjClassesEquiv (eC r.1) = r.1 := by
        rw [MulEquiv.conjClassesEquiv_symm]
        exact eC.symm_apply_apply r.1
      rw [← h1] at hr
      exact (quotQuotEquivKer_symm_orbitAnnZ_eq_bot_iff hZ φ _).mp hr⟩
    left_inv := fun q ↦ Subtype.ext (eC.apply_symm_apply q.1)
    right_inv := fun r ↦ Subtype.ext (eC.symm_apply_apply r.1) }

private noncomputable def quotOrbitRep [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    ConjClasses ((G ⧸ centralKer hZ φ) ⧸ quotCentralSubgroup hZ φ) →
      ConjClasses (G ⧸ centralKer hZ φ) :=
  fun r ↦ ConjClasses.map (QuotientGroup.mk' (centralKer hZ φ))
    (orbitRep hZ ((quotQuotEquivKer hZ φ).conjClassesEquiv r))

private theorem map_mk_quotOrbitRep [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (r : ConjClasses ((G ⧸ centralKer hZ φ) ⧸ quotCentralSubgroup hZ φ)) :
    ConjClasses.map (QuotientGroup.mk' (quotCentralSubgroup hZ φ)) (quotOrbitRep hZ φ r) = r := by
  set q := (quotQuotEquivKer hZ φ).conjClassesEquiv r
  have hmap := map_mk_orbitRep hZ q
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep (orbitRep hZ q)
  dsimp only [quotOrbitRep]
  rw [← hg, ConjClasses.map_mk, ConjClasses.map_mk]
  have hqg : q = ConjClasses.mk (QuotientGroup.mk' Z g) := by
    rw [← hmap, ← hg, ConjClasses.map_mk]
  have hr : r = (quotQuotEquivKer hZ φ).symm.conjClassesEquiv q := by
    rw [MulEquiv.conjClassesEquiv_symm]
    exact ((quotQuotEquivKer hZ φ).conjClassesEquiv.symm_apply_apply r).symm
  rw [hr, hqg, MulEquiv.conjClassesEquiv_mk, quotQuotEquivKer_symm_mk]

private theorem centerQuotAlgHom_phiBasisVec [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    [Fintype (G ⧸ centralKer hZ φ)] [DecidableEq (G ⧸ centralKer hZ φ)]
    (q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) :
    centerQuotAlgHom (centralKer hZ φ) (phiBasisVec hZ φ (orbitRep hZ) q) =
      (Nat.card (orbitAnnZ hZ q.1) : ℂ) •
        phiBasisVec (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) (quotOrbitRep hZ φ)
          (quotOrbitIndexEquiv hZ φ q) := by
  have hCN : annZ hZ (orbitRep hZ q.1) ≤ centralKer hZ φ := by
    rw [← orbitAnnZ_def]
    exact q.2
  rw [phiBasisVec_apply, phiBasisVec_apply, map_mul, centerQuotAlgHom_centralIdempotent hZ φ,
    centerQuotAlgHom_classSumCenter hZ (centralKer hZ φ) (centralKer_le hZ φ) (orbitRep hZ q.1) hCN,
    Algebra.mul_smul_comm, ← orbitAnnZ_def]
  congr 3
  dsimp only [quotOrbitRep, quotOrbitIndexEquiv, Equiv.coe_fn_mk]
  rw [(quotQuotEquivKer hZ φ).conjClassesEquiv.apply_symm_apply q.1]

/-- The restriction `F_φ : e_φ Z(ℂ[G]) ≃ₗ[ℂ] e_{φ̄} Z(ℂ[G ⧸ ker φ])` of the quotient projection
`centerQuotAlgHom (centralKer hZ φ)`. -/
noncomputable def phiIdealEquiv [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    phiIdeal hZ φ ≃ₗ[ℂ] phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) :=
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype (G ⧸ centralKer hZ φ) := Fintype.ofFinite _
  let _ : DecidableEq (G ⧸ centralKer hZ φ) := Classical.decEq _
  let b₁ := phiBasis hZ φ
  let b₂ := phiBasis (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ)
  let eI := quotOrbitIndexEquiv hZ φ
  let F : phiIdeal hZ φ →ₗ[ℂ]
      phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) :=
    { toFun := fun x ↦ ⟨centerQuotAlgHom (centralKer hZ φ) x.1,
        centerQuotAlgHom_mem_phiIdeal hZ φ x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  let zf : ConjClasses ((G ⧸ centralKer hZ φ) ⧸ quotCentralSubgroup hZ φ) →
      quotCentralSubgroup hZ φ := fun r ↦
    ((map_mk_eq_iff_exists_zMulClass (quotCentralSubgroup_le_center hZ φ)
      (orbitRep (quotCentralSubgroup_le_center hZ φ) r) (quotOrbitRep hZ φ r)).mp
      ((map_mk_orbitRep (quotCentralSubgroup_le_center hZ φ) r).trans
        (map_mk_quotOrbitRep hZ φ r).symm)).choose
  let hzf : ∀ r, zMulClass (quotCentralSubgroup_le_center hZ φ) (zf r)
      (orbitRep (quotCentralSubgroup_le_center hZ φ) r) = quotOrbitRep hZ φ r := fun r ↦
    ((map_mk_eq_iff_exists_zMulClass (quotCentralSubgroup_le_center hZ φ)
      (orbitRep (quotCentralSubgroup_le_center hZ φ) r) (quotOrbitRep hZ φ r)).mp
      ((map_mk_orbitRep (quotCentralSubgroup_le_center hZ φ) r).trans
        (map_mk_quotOrbitRep hZ φ r).symm)).choose_spec
  let scale : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} → ℂ := fun q ↦
    (Nat.card (orbitAnnZ hZ q.1) : ℂ) * ((inducedChar hZ φ (zf (eI q).1) : ℂˣ) : ℂ)
  have hscale_ne : ∀ q, scale q ≠ 0 := fun q ↦
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (inducedChar hZ φ _).ne_zero
  have hF_basis : ∀ q, F (b₁ q) = scale q • b₂ (eI q) := fun q ↦ by
    apply Subtype.ext
    change centerQuotAlgHom (centralKer hZ φ) (b₁ q).1 = _
    rw [phiBasis_apply, centerQuotAlgHom_phiBasisVec hZ φ q, SetLike.val_smul, phiBasis_apply,
      phiBasisVec_apply, phiBasisVec_apply, ← hzf (eI q).1,
      centralIdempotent_mul_classSumCenter_zMulClass, smul_smul]
  let invMap : phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) →ₗ[ℂ]
      phiIdeal hZ φ :=
    b₂.constr ℂ fun r ↦ (scale (eI.symm r))⁻¹ • b₁ (eI.symm r)
  { toLinearMap := F
    invFun := invMap
    left_inv := fun x ↦ by
      have hcomp : invMap.comp F = LinearMap.id := b₁.ext fun q ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, hF_basis q, map_smul,
          Module.Basis.constr_basis, Equiv.symm_apply_apply, smul_smul,
          mul_inv_cancel₀ (hscale_ne q), one_smul]
      exact LinearMap.congr_fun hcomp x
    right_inv := fun y ↦ by
      have hcomp : F.comp invMap = LinearMap.id := b₂.ext fun r ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_smul,
          hF_basis (eI.symm r), Equiv.apply_symm_apply, smul_smul,
          inv_mul_cancel₀ (hscale_ne (eI.symm r)), one_smul]
      exact LinearMap.congr_fun hcomp y }

/-- Coercion rule for `phiIdealEquiv`. -/
@[simp]
theorem phiIdealEquiv_coe [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (x : phiIdeal hZ φ) :
    ((phiIdealEquiv hZ φ x : phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ)) :
      Subalgebra.center ℂ (MonoidAlgebra ℂ (G ⧸ centralKer hZ φ))) =
      centerQuotAlgHom (centralKer hZ φ) x.1 :=
  (rfl)

/-- `centerQuotAlgHom (centralKer hZ φ)` preserves `centerInner` on `phiIdeal hZ φ`. -/
theorem centerInner_centerQuotAlgHom_phiIdeal [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {u v : Subalgebra.center ℂ (MonoidAlgebra ℂ G)}
    (hu : u ∈ phiIdeal hZ φ) :
    centerInner (centerQuotAlgHom (centralKer hZ φ) u) (centerQuotAlgHom (centralKer hZ φ) v) =
      centerInner u v := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let b := phiBasis hZ φ
  let e := phiIdealEquiv hZ φ
  rw [centerInner_eq_trace_phiIdeal hZ φ b hu,
    centerInner_eq_trace_phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) (b.map e)
      (centerQuotAlgHom_mem_phiIdeal hZ φ hu)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hvec :
      (⟨centerConj (G ⧸ centralKer hZ φ) (centerQuotAlgHom (centralKer hZ φ) u) *
            centerQuotAlgHom (centralKer hZ φ) v * ((b.map e) q).1,
          mul_mem_phiIdeal_left _ _
            (mul_mem_phiIdeal_left _ _
              (centerConj_mem_phiIdeal _ _ (centerQuotAlgHom_mem_phiIdeal hZ φ hu))
              (centerQuotAlgHom (centralKer hZ φ) v))
            ((b.map e) q).1⟩ :
          phiIdeal (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ)) =
        e ⟨centerConj G u * v * (b q).1,
          mul_mem_phiIdeal_left hZ φ
            (mul_mem_phiIdeal_left hZ φ (centerConj_mem_phiIdeal hZ φ hu) v) (b q).1⟩ := by
    apply Subtype.ext
    rw [phiIdealEquiv_coe, map_mul, map_mul, centerQuotAlgHom_conj, Module.Basis.map_apply,
      phiIdealEquiv_coe]
  rw [hvec, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private theorem prod_orbitAnnZ_eq_kappa [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G)
    [Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N}] :
    ∏ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N}, (Nat.card (orbitAnnZ hZ q.1) : ℝ) =
      (kappa hZ N : ℝ) := by
  classical
  let _ : Fintype {X : Subgroup G // X ≤ N} := Fintype.ofFinite _
  rw [kappa_eq_prod, Nat.cast_prod]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} ↦
      (⟨orbitAnnZ hZ q.1, q.2⟩ : {X : Subgroup G // X ≤ N}))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun X _ ↦ ?_
  have hconst :
      ∏ q ∈ Finset.univ.filter (fun q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} ↦
          (⟨orbitAnnZ hZ q.1, q.2⟩ : {X : Subgroup G // X ≤ N}) = X),
          (Nat.card (orbitAnnZ hZ q.1) : ℝ) =
        ∏ _q ∈ Finset.univ.filter (fun q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} ↦
          orbitAnnZ hZ q.1 = X.1), (Nat.card X.1 : ℝ) :=
    Finset.prod_congr (by ext q; simp [Subtype.ext_iff]) fun q hq ↦ by
      rw [(Finset.mem_filter.mp hq).2]
  rw [hconst, Finset.prod_const, Nat.cast_pow]
  congr 1
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = X.1} := Fintype.ofFinite _
  rw [orbitIndexCard_def, ← Fintype.card_eq_nat_card, ← Finset.card_univ]
  exact Finset.card_bij
    (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    fun q _ ↦ ⟨⟨q.1, q.2.symm ▸ X.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩

/-- **Quotient reduction for `γ_φ`**:
`γ_φ(G) = κ_{ker φ}(G)² · γ_{φ̄}(G / ker φ)`. -/
theorem gammaPhi_eq_kappa_sq_mul_quotient [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (φ : Z →* ℂˣ) :
    gammaPhi hZ φ =
      (kappa hZ (centralKer hZ φ) : ℝ) ^ 2 *
        gammaPhi (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) := by
  classical
  let N := centralKer hZ φ
  let hZbar := quotCentralSubgroup_le_center hZ φ
  let φbar := inducedChar hZ φ
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} := Fintype.ofFinite _
  let _ : Fintype {r : ConjClasses ((G ⧸ N) ⧸ quotCentralSubgroup hZ φ) //
      orbitAnnZ hZbar r ≤ centralKer hZbar φbar} := Fintype.ofFinite _
  rw [gammaPhi_eq_gramDet_of_reps hZ φ (orbitRep hZ) (map_mk_orbitRep hZ),
    gammaPhi_eq_gramDet_of_reps hZbar φbar (quotOrbitRep hZ φ) (map_mk_quotOrbitRep hZ φ)]
  have hgram_eq :
      gramDet (centerConj G) (phiBasisVec hZ φ (orbitRep hZ)) =
        gramDet (centerConj (G ⧸ N))
          (fun q ↦ (Nat.card (orbitAnnZ hZ q.1) : ℂ) •
            phiBasisVec hZbar φbar (quotOrbitRep hZ φ) (quotOrbitIndexEquiv hZ φ q)) := by
    rw [gramDet_def, gramDet_def]
    congr 2
    ext q₁ q₂
    rw [gramMatrix_apply, gramMatrix_apply, ← centerInner_def, ← centerInner_def,
      ← centerQuotAlgHom_phiBasisVec hZ φ q₁, ← centerQuotAlgHom_phiBasisVec hZ φ q₂]
    exact (centerInner_centerQuotAlgHom_phiIdeal hZ φ
      (phiBasisVec_mem_phiIdeal hZ φ (orbitRep hZ) q₁)).symm
  rw [hgram_eq]
  let c : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} → ℂ :=
    fun q ↦ (Nat.card (orbitAnnZ hZ q.1) : ℂ)
  have hT : ∀ q,
      c q • phiBasisVec hZbar φbar (quotOrbitRep hZ φ) (quotOrbitIndexEquiv hZ φ q) =
        ∑ q', Matrix.diagonal c q' q •
          phiBasisVec hZbar φbar (quotOrbitRep hZ φ) (quotOrbitIndexEquiv hZ φ q') := fun q ↦ by
    simp [Matrix.diagonal]
  rw [gramDet_of_linearComb (centerConj (G ⧸ N))
      (phiBasisVec hZbar φbar (quotOrbitRep hZ φ) ∘ quotOrbitIndexEquiv hZ φ)
      (fun q ↦ c q • phiBasisVec hZbar φbar (quotOrbitRep hZ φ) (quotOrbitIndexEquiv hZ φ q))
      (Matrix.diagonal c) hT,
    Matrix.det_diagonal, norm_prod,
    gramDet_reindex (centerConj (G ⧸ N)) (phiBasisVec hZbar φbar (quotOrbitRep hZ φ))
      (quotOrbitIndexEquiv hZ φ)]
  congr 1
  have hnorm : ∏ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N}, ‖c q‖ =
      (kappa hZ N : ℝ) := by
    simp_rw [c, Complex.norm_natCast]
    exact prod_orbitAnnZ_eq_kappa hZ N
  rw [hnorm]

/-! ### 2. Centralizer invariance and Proposition 3.6 -/

/-- For `q ∈ Conj(G/Z)` with `Ann_Z(q) ≤ ker φ`,
`|C_G(g_q)| = |ker φ / Ann_Z(q)| · |C_{G/ker φ}(π(g_q))|`. -/
theorem orbitCentralizerCard_eq_mul_quotient [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (q : ConjClasses (G ⧸ Z)) (hq : orbitAnnZ hZ q ≤ centralKer hZ φ) :
    orbitCentralizerCard hZ q =
      (Nat.card (centralKer hZ φ) / Nat.card (orbitAnnZ hZ q)) *
        orbitCentralizerCard (quotCentralSubgroup_le_center hZ φ)
          ((quotQuotEquivKer hZ φ).symm.conjClassesEquiv q) := by
  let N := centralKer hZ φ
  let hZbar := quotCentralSubgroup_le_center hZ φ
  let C := orbitRep hZ q
  let Cbar := ConjClasses.map (QuotientGroup.mk' N) C
  have hCbar_map :
      ConjClasses.map (QuotientGroup.mk' (quotCentralSubgroup hZ φ)) Cbar =
        (quotQuotEquivKer hZ φ).symm.conjClassesEquiv q := by
    have hq_eq : q = (quotQuotEquivKer hZ φ).conjClassesEquiv
        ((quotQuotEquivKer hZ φ).symm.conjClassesEquiv q) := by
      rw [MulEquiv.conjClassesEquiv_symm]
      exact ((quotQuotEquivKer hZ φ).conjClassesEquiv.apply_symm_apply q).symm
    have hCbar_eq : Cbar = quotOrbitRep hZ φ ((quotQuotEquivKer hZ φ).symm.conjClassesEquiv q) := by
      dsimp only [Cbar, C, quotOrbitRep]
      rw [← hq_eq]
    rw [hCbar_eq, map_mk_quotOrbitRep]
  have horbBar : orbitCentralizerCard hZbar ((quotQuotEquivKer hZ φ).symm.conjClassesEquiv q) =
      Nat.card (G ⧸ N) / Nat.card Cbar.carrier := by
    rw [← hCbar_map, orbitCentralizerCard_map_mk]
  rw [horbBar, orbitCentralizerCard_def]
  have hCN : annZ hZ C ≤ N := by rw [← orbitAnnZ_def]; exact hq
  have hC_card : Nat.card C.carrier = Nat.card (orbitAnnZ hZ q) * Nat.card Cbar.carrier := by
    rw [orbitAnnZ_def]
    exact natCard_conjClass_eq_mul_map_quotientGroup_mk' hZ N (centralKer_le hZ φ) C hCN
  have hC_pos : 0 < Nat.card C.carrier := by
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C
    have : Nonempty C.carrier := ⟨⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr hg⟩⟩
    exact Nat.card_pos
  have hG_mul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := Subgroup.index_mul_card N
  have hdvd_C : Nat.card C.carrier ∣ Nat.card G := ConjClasses.card_carrier_dvd_card C
  have hdvd_Cbar : Nat.card Cbar.carrier ∣ Nat.card (G ⧸ N) :=
    ConjClasses.card_carrier_dvd_card Cbar
  have hdvd_XN : Nat.card (orbitAnnZ hZ q) ∣ Nat.card N := Subgroup.card_dvd_of_le hq
  apply Nat.eq_of_mul_eq_mul_right hC_pos
  rw [Nat.div_mul_cancel hdvd_C]
  calc
    Nat.card G = Nat.card (G ⧸ N) * Nat.card N := hG_mul.symm
    _ = ((Nat.card (G ⧸ N) / Nat.card Cbar.carrier) * Nat.card Cbar.carrier) *
          ((Nat.card N / Nat.card (orbitAnnZ hZ q)) * Nat.card (orbitAnnZ hZ q)) := by
        rw [Nat.div_mul_cancel hdvd_Cbar, Nat.div_mul_cancel hdvd_XN]
    _ = (Nat.card N / Nat.card (orbitAnnZ hZ q)) * (Nat.card (G ⧸ N) / Nat.card Cbar.carrier) *
          (Nat.card (orbitAnnZ hZ q) * Nat.card Cbar.carrier) := by ring
    _ = (Nat.card N / Nat.card (orbitAnnZ hZ q)) * (Nat.card (G ⧸ N) / Nat.card Cbar.carrier) *
          Nat.card C.carrier := by rw [← hC_card]

/-- **Invariance of `c_φ` under quotienting by `ker φ`**:
`c_φ(G) = c_{φ̄}(G / ker φ)`. -/
theorem cPhi_eq_quotient [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    cPhi hZ φ = cPhi (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) := by
  let N := centralKer hZ φ
  let hZbar := quotCentralSubgroup_le_center hZ φ
  let φbar := inducedChar hZ φ
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} := Fintype.ofFinite _
  let _ : Fintype {r : ConjClasses ((G ⧸ N) ⧸ quotCentralSubgroup hZ φ) //
      orbitAnnZ hZbar r ≤ centralKer hZbar φbar} := Fintype.ofFinite _
  rw [cPhi_eq_prod, cPhi_eq_prod]
  refine Fintype.prod_equiv (quotOrbitIndexEquiv hZ φ) _ _ fun q ↦ ?_
  let r := (quotOrbitIndexEquiv hZ φ q).1
  have hr_eq : r = (quotQuotEquivKer hZ φ).symm.conjClassesEquiv q.1 := by
    change (quotQuotEquivKer hZ φ).conjClassesEquiv.symm q.1 = _
    rw [MulEquiv.conjClassesEquiv_symm]
  have hann_r : orbitAnnZ hZbar r = ⊥ := by
    rw [hr_eq]
    exact (quotQuotEquivKer_symm_orbitAnnZ_eq_bot_iff hZ φ q.1).mpr q.2
  change orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1)) =
    orbitCentralizerCard hZbar r /
      (Nat.card (quotCentralSubgroup hZ φ) / Nat.card (orbitAnnZ hZbar r))
  rw [hann_r, Subgroup.card_bot, Nat.div_one]
  have hZcard : Nat.card Z = Nat.card (quotCentralSubgroup hZ φ) * Nat.card N :=
    natCard_Z_eq_quotCentralSubgroup_mul_centralKer hZ φ
  have hdvd_XN : Nat.card (orbitAnnZ hZ q.1) ∣ Nat.card N := Subgroup.card_dvd_of_le q.2
  have hdvd_XZ : Nat.card (orbitAnnZ hZ q.1) ∣ Nat.card Z :=
    Subgroup.card_dvd_of_le (orbitAnnZ_le hZ q.1)
  have hden_eq : Nat.card Z / Nat.card (orbitAnnZ hZ q.1) =
      (Nat.card N / Nat.card (orbitAnnZ hZ q.1)) * Nat.card (quotCentralSubgroup hZ φ) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := orbitAnnZ hZ q.1))
    rw [Nat.div_mul_cancel hdvd_XZ, mul_assoc, mul_comm (Nat.card (quotCentralSubgroup hZ φ)),
      ← mul_assoc, Nat.div_mul_cancel hdvd_XN, mul_comm, hZcard]
  have hNX_pos : 0 < Nat.card N / Nat.card (orbitAnnZ hZ q.1) :=
    Nat.div_pos (Subgroup.card_le_of_le q.2) Nat.card_pos
  rw [orbitCentralizerCard_eq_mul_quotient hZ φ q.1 q.2, ← hr_eq, hden_eq,
    Nat.mul_div_mul_left _ _ hNX_pos]

/-- **Quotient reduction for `μ_φ`**:
`μ_φ(G) = κ_{ker φ}(G)² · μ_{φ̄}(G / ker φ)`. -/
theorem muPhi_eq_kappa_sq_mul_quotient [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (φ : Z →* ℂˣ) :
    muPhi hZ φ =
      (kappa hZ (centralKer hZ φ) : ℝ) ^ 2 *
        muPhi (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) := by
  rw [muPhi_def, muPhi_def, gammaPhi_eq_kappa_sq_mul_quotient hZ φ, cPhi_eq_quotient hZ φ,
    mul_div_assoc]

/-! ### 3. Trivial central character and Harada-number factorization -/

private theorem muPhi_eq_of_subgroup_eq {H : Type*} [Group H] [Finite H]
    {Z₁ Z₂ : Subgroup H} [n₁ : Z₁.Normal] [n₂ : Z₂.Normal]
    (h₁ : Z₁ ≤ Subgroup.center H) (h₂ : Z₂ ≤ Subgroup.center H)
    (hZeq : Z₁ = Z₂) (φ₁ : Z₁ →* ℂˣ) (φ₂ : Z₂ →* ℂˣ)
    (hφ : ∀ z : Z₁, φ₁ z = φ₂ ⟨z.1, hZeq ▸ z.2⟩) :
    muPhi h₁ φ₁ = muPhi h₂ φ₂ := by
  subst hZeq
  obtain rfl : n₁ = n₂ := Subsingleton.elim _ _
  have hφeq : φ₁ = φ₂ := MonoidHom.ext hφ
  subst hφeq
  rfl

/-- For the trivial central character `1 : Z →* ℂˣ`, `μ_1(G) = κ_Z(G)² · μ(G / Z)`. -/
theorem muPhi_one_eq_kappa_sq_mul_muVal_quot [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    muPhi hZ 1 = (kappa hZ Z : ℝ) ^ 2 * muVal (G ⧸ Z) := by
  rw [muPhi_eq_kappa_sq_mul_quotient hZ 1]
  have hkap : kappa hZ (centralKer hZ (1 : Z →* ℂˣ)) = kappa hZ Z := by
    rw [centralKer_one hZ]
  rw [hkap]
  congr 1
  let e : G ⧸ centralKer hZ (1 : Z →* ℂˣ) ≃* G ⧸ Z :=
    QuotientGroup.quotientMulEquivOfEq (centralKer_one hZ)
  have hbot_src : quotCentralSubgroup hZ (1 : Z →* ℂˣ) = ⊥ := by
    rw [eq_bot_iff]
    rintro u hu
    obtain ⟨z, hz, rfl⟩ := (mem_quotCentralSubgroup_iff hZ 1).mp hu
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff z).mpr ((centralKer_one hZ).symm ▸ hz))
  have hbot_img : (quotCentralSubgroup hZ (1 : Z →* ℂˣ)).map e.toMonoidHom = ⊥ := by
    rw [hbot_src, Subgroup.map_bot]
  have hnorm_img : ((quotCentralSubgroup hZ (1 : Z →* ℂˣ)).map e.toMonoidHom).Normal :=
    normal_map_mulEquiv e
  rw [← muPhi_congr (quotCentralSubgroup_le_center hZ 1) e (inducedChar hZ 1)]
  rw [muPhi_eq_of_subgroup_eq (map_subgroup_le_center (quotCentralSubgroup_le_center hZ 1) e)
      (bot_le : (⊥ : Subgroup (G ⧸ Z)) ≤ Subgroup.center (G ⧸ Z)) hbot_img
      (mapCentralChar _ e (inducedChar hZ 1)) 1 (fun z ↦ by
        have hz1 : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (hbot_img ▸ z.2))
        rw [hz1, map_one, MonoidHom.one_apply])]
  exact muPhi_bot

/-- **Trivial-character Harada formula**:
`μ_1(G) = (κ_Z(G) · h(G / Z))²`. -/
theorem muPhi_one [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    muPhi hZ 1 = ((kappa hZ Z : ℝ) * (Group.haradaNumber (G ⧸ Z) : ℝ)) ^ 2 := by
  rw [muPhi_one_eq_kappa_sq_mul_muVal_quot hZ, muVal_eq_haradaNumber_sq, mul_pow]

/-- **Harada-number factorization over `Irr(Z)`**:
`h(G)² = (∏_{φ ∈ Irr(Z)} κ_{ker φ}(G))² · ∏_{φ ∈ Irr(Z)} μ_{φ̄}(G / ker φ)`. -/
theorem haradaNumber_sq_eq_prod_kappa_mul_prod_muPhi_quot [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) :
    (Group.haradaNumber G : ℝ) ^ 2 =
      (∏ φ : Z →* ℂˣ, (kappa hZ (centralKer hZ φ) : ℝ)) ^ 2 *
        ∏ φ : Z →* ℂˣ, muPhi (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) := by
  rw [← muVal_eq_haradaNumber_sq, muVal_eq_prod_muPhi hZ]
  simp_rw [muPhi_eq_kappa_sq_mul_quotient hZ]
  rw [Finset.prod_mul_distrib, Finset.prod_pow]

/-- **Harada-number factorization grouped by kernel subgroups `N ≤ Z`**:
`h(G)² = (∏_{N ≤ Z} κ_N(G)^{|{φ ∈ Irr(Z) | ker φ = N}|})² · ∏_{φ ∈ Irr(Z)} μ_{φ̄}(G / ker φ)`. -/
theorem haradaNumber_sq_eq_prod_subgroup_kappa_mul_prod_muPhi_quot [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) [Fintype {N : Subgroup G // N ≤ Z}] :
    (Group.haradaNumber G : ℝ) ^ 2 =
      (∏ N : {N : Subgroup G // N ≤ Z},
          (kappa hZ N.1 : ℝ) ^ Nat.card {φ : Z →* ℂˣ // centralKer hZ φ = N.1}) ^ 2 *
        ∏ φ : Z →* ℂˣ, muPhi (quotCentralSubgroup_le_center hZ φ) (inducedChar hZ φ) := by
  classical
  rw [haradaNumber_sq_eq_prod_kappa_mul_prod_muPhi_quot hZ]
  congr 2
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun φ : Z →* ℂˣ ↦ (⟨centralKer hZ φ, centralKer_le hZ φ⟩ : {N : Subgroup G // N ≤ Z}))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun N _ ↦ ?_
  have hconst :
      ∏ φ ∈ Finset.univ.filter (fun φ : Z →* ℂˣ ↦
          (⟨centralKer hZ φ, centralKer_le hZ φ⟩ : {N : Subgroup G // N ≤ Z}) = N),
          (kappa hZ (centralKer hZ φ) : ℝ) =
        ∏ _φ ∈ Finset.univ.filter (fun φ : Z →* ℂˣ ↦ centralKer hZ φ = N.1),
          (kappa hZ N.1 : ℝ) :=
    Finset.prod_congr (by ext φ; simp [Subtype.ext_iff]) fun φ hφ ↦ by
      rw [(Finset.mem_filter.mp hφ).2]
  rw [hconst, Finset.prod_const]
  congr 1
  let _ : Fintype {φ : Z →* ℂˣ // centralKer hZ φ = N.1} := Fintype.ofFinite _
  rw [← Fintype.card_eq_nat_card, ← Finset.card_univ]
  exact Finset.card_bij
    (fun φ hφ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    fun φ _ ↦ ⟨φ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2⟩, rfl⟩

end QuotientReduction

/-! ### 4. Inversion symmetry (`φ ↦ φ⁻¹`) and prime-order central subgroups -/

section InversionAndPrimeCenter

variable {G : Type u} [Group G] {Z : Subgroup G}

private theorem centralIdempotent_mul_classSumCenter_eq_sum [Fintype G] [DecidableEq G]
    [Fintype Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (C : ConjClasses G) :
    centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) C =
      (Nat.card Z : ℂ)⁻¹ •
        ∑ z : Z, star (φ z : ℂ) • TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z C) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, centralIdempotent_coe_eq_sum, TauCeti.classSumCenter_coe,
    SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [SetLike.val_smul, TauCeti.classSumCenter_coe, Algebra.smul_mul_assoc,
    of_mem_mul_classSum hZ z C]

private theorem centerInner_centralIdempotent_mul_classSumCenter_inv [Fintype G] [DecidableEq G]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (C₁ C₂ : ConjClasses G) :
    centerInner (centralIdempotent hZ φ⁻¹ * TauCeti.classSumCenter (k := ℂ) C₁)
        (centralIdempotent hZ φ⁻¹ * TauCeti.classSumCenter (k := ℂ) C₂) =
      star (centerInner (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) C₁)
        (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) C₂)) := by
  let _ : Fintype Z := Fintype.ofFinite Z
  have hexpand : ∀ ψ : Z →* ℂˣ,
      centerInner (centralIdempotent hZ ψ * TauCeti.classSumCenter (k := ℂ) C₁)
          (centralIdempotent hZ ψ * TauCeti.classSumCenter (k := ℂ) C₂) =
        (Nat.card Z : ℂ)⁻¹ * ((Nat.card Z : ℂ)⁻¹ *
          ∑ z₁ : Z, ∑ z₂ : Z, (ψ z₁ : ℂ) * (star (ψ z₂ : ℂ) *
            centerInner (TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z₁ C₁))
              (TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z₂ C₂)))) := fun ψ ↦ by
    rw [centralIdempotent_mul_classSumCenter_eq_sum hZ ψ C₁,
      centralIdempotent_mul_classSumCenter_eq_sum hZ ψ C₂,
      centerInner_def, traceForm_smul_left, traceForm_smul_right, star_inv₀, star_natCast,
      traceForm_sum_left]
    congr 2
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [traceForm_sum_right]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    rw [traceForm_smul_left, traceForm_smul_right, star_star, ← centerInner_def]
  rw [hexpand φ⁻¹, hexpand φ, star_mul', star_mul', star_inv₀, star_natCast, star_sum]
  congr 2
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  have hreal :
      star (centerInner (TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z₁ C₁))
          (TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z₂ C₂))) =
        centerInner (TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z₁ C₁))
          (TauCeti.classSumCenter (k := ℂ) (zMulClass hZ z₂ C₂)) := by
    rw [centerInner_classSumCenter_eq_structureConstants, star_natCast]
  have hφ1 : ((φ⁻¹ z₁ : ℂˣ) : ℂ) = star (φ z₁ : ℂ) := by
    rw [MonoidHom.inv_apply, ← star_char_eq_inv]
  have hφ2 : star ((φ⁻¹ z₂ : ℂˣ) : ℂ) = (φ z₂ : ℂ) := by
    rw [MonoidHom.inv_apply, ← star_char_eq_inv, star_star]
  rw [star_mul', star_mul', star_star, hreal, hφ1, hφ2]

/-- **Inversion symmetry for `γ_φ`**: `γ_{φ⁻¹}(G) = γ_φ(G)`. -/
theorem gammaPhi_inv [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    gammaPhi hZ φ⁻¹ = gammaPhi hZ φ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ⁻¹} :=
    Fintype.ofFinite _
  let e : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} ≃
      {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ⁻¹} :=
    Equiv.subtypeEquivRight fun q ↦ by rw [centralKer_inv hZ φ]
  rw [gammaPhi_eq_gramDet_of_reps hZ φ⁻¹ (orbitRep hZ) (map_mk_orbitRep hZ),
    gammaPhi_eq_gramDet_of_reps hZ φ (orbitRep hZ) (map_mk_orbitRep hZ),
    ← gramDet_reindex (centerConj G) (phiBasisVec hZ φ⁻¹ (orbitRep hZ)) e,
    gramDet_def, gramDet_def]
  have hmat :
      gramMatrix (centerConj G) (phiBasisVec hZ φ⁻¹ (orbitRep hZ) ∘ e) =
        (starRingEnd ℂ).mapMatrix (gramMatrix (centerConj G) (phiBasisVec hZ φ (orbitRep hZ))) := by
    ext q₁ q₂
    simp only [gramMatrix_apply, Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      phiBasisVec_apply, ← centerInner_def]
    exact centerInner_centralIdempotent_mul_classSumCenter_inv hZ φ
      (orbitRep hZ q₁.1) (orbitRep hZ q₂.1)
  rw [hmat, ← RingHom.map_det (starRingEnd ℂ), Complex.norm_conj]

/-- **Inversion symmetry for `c_φ`**: `c_{φ⁻¹}(G) = c_φ(G)`. -/
theorem cPhi_inv [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    cPhi hZ φ⁻¹ = cPhi hZ φ := by
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ⁻¹} :=
    Fintype.ofFinite _
  let e : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} ≃
      {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ⁻¹} :=
    Equiv.subtypeEquivRight fun q ↦ by rw [centralKer_inv hZ φ]
  rw [cPhi_eq_prod, cPhi_eq_prod]
  exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm

/-- **Inversion symmetry for `μ_φ`**: `μ_{φ⁻¹}(G) = μ_φ(G)`. -/
theorem muPhi_inv [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    muPhi hZ φ⁻¹ = muPhi hZ φ := by
  rw [muPhi_def, muPhi_def, gammaPhi_inv hZ φ, cPhi_inv hZ φ]

/-! #### Prime-order central subgroups (Corollary 3.9 and Remark 3.10) -/

private theorem orderOf_char_eq_prime [Finite Z] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card Z = p) (φ : Z →* ℂˣ) (hφ : φ ≠ 1) :
    orderOf φ = p := by
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1)⟩⟩
  have hcard_hom : Nat.card (Z →* ℂˣ) = p := by
    rw [natCard_monoidHom_units_eq Z, hcard]
  have hdvd : orderOf φ ∣ p := hcard_hom ▸ orderOf_dvd_natCard φ
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ hφ (orderOf_eq_one_iff.mp h1)

private theorem char_pow_mul_pow (φ : Z →* ℂˣ) (m n : ℕ) :
    φ ^ m * φ ^ n = φ ^ (m + n) := by
  ext z
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    pow_add]

private theorem prod_erase_one_eq_prod_Ico [Finite Z] [DecidableEq (Z →* ℂˣ)]
    (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hcard : Nat.card Z = p)
    (φ : Z →* ℂˣ) (hφ : φ ≠ 1) {α : Type*} [CommMonoid α] (f : (Z →* ℂˣ) → α) :
    ∏ ψ ∈ (Finset.univ : Finset (Z →* ℂˣ)).erase 1, f ψ =
      ∏ a ∈ Finset.Ico 1 p, f (φ ^ a) := by
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1)⟩⟩
  have hord : orderOf φ = p := orderOf_char_eq_prime hZ hp hcard φ hφ
  have hcard_hom : Fintype.card (Z →* ℂˣ) = p := by
    rw [Fintype.card_eq_nat_card, natCard_monoidHom_units_eq Z, hcard]
  have hinj : Set.InjOn (fun a : ℕ ↦ φ ^ a) (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_, hap⟩ := Finset.mem_Ico.mp ha
    obtain ⟨_, hbp⟩ := Finset.mem_Ico.mp hb
    have hpow_eq : ∀ {x y : ℕ}, x ≤ y → y < p → φ ^ x = φ ^ y → x = y := by
      intro x y hxy hyp heq
      have hdiff : φ ^ (y - x) = 1 := by
        apply MonoidHom.ext
        intro z
        have heqz : (φ z) ^ x = (φ z) ^ y := by
          simpa only [MonoidHom.pow_apply] using congrArg (fun ψ : Z →* ℂˣ ↦ ψ z) heq
        simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
        apply mul_left_cancel (a := (φ z) ^ x)
        rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, heqz]
      have hdvd : p ∣ y - x := hord ▸ orderOf_dvd_of_pow_eq_one hdiff
      by_cases h0 : y - x = 0
      · omega
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) (by omega)
    rcases le_total a b with hab_le | hba_le
    · exact hpow_eq hab_le hbp hab
    · exact (hpow_eq hba_le hap hab.symm).symm
  have hbij :
      (Finset.Ico 1 p).image (fun a ↦ φ ^ a) = (Finset.univ : Finset (Z →* ℂˣ)).erase 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro ψ hψ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hψ
      obtain ⟨ha1, hap⟩ := Finset.mem_Ico.mp ha
      refine Finset.mem_erase.mpr ⟨fun h1 ↦ ?_, Finset.mem_univ _⟩
      have hdvd : p ∣ a := hord ▸ orderOf_dvd_of_pow_eq_one h1
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcard_hom, Nat.card_Ico]
  rw [← hbij, Finset.prod_image hinj]

private theorem prod_zmod_units_eq_prod_Ico {p : ℕ} [NeZero p] (hp : p.Prime)
    {α : Type*} [CommMonoid α] (g : ℕ → α) :
    ∏ a : (ZMod p)ˣ, g a.val.val = ∏ a ∈ Finset.Ico 1 p, g a := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine Finset.prod_bij (fun a _ ↦ a.val.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    refine Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt a.val⟩
    have hne : a.val.val ≠ 0 := fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero a.val).mp h0)
    omega
  · intro a₁ _ a₂ _ h
    apply Units.ext
    exact ZMod.val_injective p h
  · intro b hb
    obtain ⟨hb1, hbp⟩ := Finset.mem_Ico.mp hb
    have hcop : Nat.Coprime b p := by
      rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right b p) with h1 | hp'
      · exact h1
      · have hdvd : p ∣ b := by rw [← hp']; exact Nat.gcd_dvd_left b p
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b p).mpr hcop
    refine ⟨u, Finset.mem_univ _, ?_⟩
    rw [show u.val = (b : ZMod p) from hu, ZMod.val_natCast, Nat.mod_eq_of_lt hbp]

/-- **Prime-order center factorization of `μ(G)`** (indexed over `Finset.Ico 1 p`):
for a central subgroup `Z ≤ Z(G)` of prime order `p` and any nontrivial character `φ : Z →* ℂˣ`,
`μ(G) = p^{2 |I(G : Z)_Z|} · μ(G / Z) · ∏_{a = 1}^{p - 1} μ_{φ^a}(G)`. -/
theorem muVal_eq_prime_pow_mul_prod_Ico [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card Z = p) (φ : Z →* ℂˣ) (hφ : φ ≠ 1) :
    muVal G =
      (p : ℝ) ^ (2 * orbitIndexCard hZ Z) * muVal (G ⧸ Z) *
        ∏ a ∈ Finset.Ico 1 p, muPhi hZ (φ ^ a) := by
  classical
  rw [muVal_eq_prod_muPhi hZ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Z →* ℂˣ)),
    muPhi_one_eq_kappa_sq_mul_muVal_quot hZ, kappa_of_prime_card hZ hp hcard,
    prod_erase_one_eq_prod_Ico hZ hp hcard φ hφ]
  push_cast
  rw [← pow_mul, mul_comm (orbitIndexCard hZ Z) 2]

/-- **Prime-order center factorization of `μ(G)`** (indexed over `(ZMod p)ˣ`):
for a central subgroup `Z ≤ Z(G)` of prime order `p` and any nontrivial character `φ : Z →* ℂˣ`,
`μ(G) = p^{2 |I(G : Z)_Z|} · μ(G / Z) · ∏_{a ∈ (ℤ / p ℤ)ˣ} μ_{φ^a}(G)`. -/
theorem muVal_eq_prime_pow_mul_prod [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} [NeZero p] (hp : p.Prime) (hcard : Nat.card Z = p) (φ : Z →* ℂˣ) (hφ : φ ≠ 1) :
    muVal G =
      (p : ℝ) ^ (2 * orbitIndexCard hZ Z) * muVal (G ⧸ Z) *
        ∏ a : (ZMod p)ˣ, muPhi hZ (φ ^ a.val.val) := by
  rw [muVal_eq_prime_pow_mul_prod_Ico hZ hp hcard φ hφ,
    prod_zmod_units_eq_prod_Ico hp (fun a ↦ muPhi hZ (φ ^ a))]

/-- **Odd-prime center factorization of Harada's number**:
for a central subgroup `Z ≤ Z(G)` of odd prime order `p > 2` and any nontrivial character
`φ : Z →* ℂˣ`,
`h(G) = p^{|I(G : Z)_Z|} · h(G / Z) · ∏_{a = 1}^{(p - 1) / 2} μ_{φ^a}(G)`. -/
theorem haradaNumber_eq_prime_pow_mul_prod_of_two_lt [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hcard : Nat.card Z = p) (φ : Z →* ℂˣ) (hφ : φ ≠ 1) :
    (Group.haradaNumber G : ℝ) =
      (p : ℝ) ^ orbitIndexCard hZ Z * (Group.haradaNumber (G ⧸ Z) : ℝ) *
        ∏ a ∈ Finset.Icc 1 ((p - 1) / 2), muPhi hZ (φ ^ a) := by
  have hord : orderOf φ = p := orderOf_char_eq_prime hZ hp hcard φ hφ
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  set m := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hsplit : Finset.Ico 1 p = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_Icc] at ha₁ ha₂
    omega
  have hpair :
      ∏ b ∈ Finset.Icc (m + 1) (2 * m), muPhi hZ (φ ^ b) =
        ∏ a ∈ Finset.Icc 1 m, muPhi hZ (φ ^ a) := by
    symm
    refine Finset.prod_bij (fun a _ ↦ p - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨p - b, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hpow_inv : φ ^ (p - a) = (φ ^ a)⁻¹ := by
        have hmul : φ ^ (p - a) * φ ^ a = 1 := by
          rw [char_pow_mul_pow, Nat.sub_add_cancel (by omega), ← hord, pow_orderOf_eq_one]
        apply MonoidHom.ext
        intro z
        have hmul_z := congrArg (fun ψ : Z →* ℂˣ ↦ ψ z) hmul
        simp only [MonoidHom.mul_apply, MonoidHom.one_apply, MonoidHom.inv_apply] at hmul_z ⊢
        exact eq_inv_of_mul_eq_one_left hmul_z
      rw [hpow_inv, muPhi_inv hZ (φ ^ a)]
  have hprod_sq :
      ∏ a ∈ Finset.Ico 1 p, muPhi hZ (φ ^ a) =
        (∏ a ∈ Finset.Icc 1 m, muPhi hZ (φ ^ a)) ^ 2 := by
    rw [hsplit, Finset.prod_union hdisj, hpair, sq]
  have hsq :
      (Group.haradaNumber G : ℝ) ^ 2 =
        ((p : ℝ) ^ orbitIndexCard hZ Z * (Group.haradaNumber (G ⧸ Z) : ℝ) *
          ∏ a ∈ Finset.Icc 1 m, muPhi hZ (φ ^ a)) ^ 2 := by
    rw [← muVal_eq_haradaNumber_sq, muVal_eq_prime_pow_mul_prod_Ico hZ hp hcard φ hφ,
      muVal_eq_haradaNumber_sq, hprod_sq, mul_pow, mul_pow, ← pow_mul, mul_comm _ 2]
  have hnn_lhs : (0 : ℝ) ≤ (Group.haradaNumber G : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos G).le
  have hnn_rhs :
      (0 : ℝ) ≤ (p : ℝ) ^ orbitIndexCard hZ Z * (Group.haradaNumber (G ⧸ Z) : ℝ) *
        ∏ a ∈ Finset.Icc 1 m, muPhi hZ (φ ^ a) :=
    mul_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _)
        (by exact_mod_cast (Group.haradaNumber_pos (G ⧸ Z)).le))
      (Finset.prod_nonneg fun a _ ↦ muPhi_nonneg hZ (φ ^ a))
  nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]

/-- **Integrality criterion for odd-prime central subgroups**:
if `Z ≤ Z(G)` has odd prime order `p > 2`, every nontrivial `μ_ψ(G)` is an integer, and
`h(G / Z)` is an integer, then `h(G)` is an integer. -/
theorem haradaNumber_int_of_prime_center [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hcard : Nat.card Z = p)
    (hmu : ∀ ψ : Z →* ℂˣ, ψ ≠ 1 → ∃ m : ℤ, muPhi hZ ψ = m)
    (hq : ∃ k : ℤ, Group.haradaNumber (G ⧸ Z) = k) :
    ∃ n : ℤ, Group.haradaNumber G = n := by
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1)⟩⟩
  have hcard_hom : 1 < Nat.card (Z →* ℂˣ) := by
    rw [natCard_monoidHom_units_eq Z, hcard]
    omega
  have _ : Nontrivial (Z →* ℂˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard_hom
  obtain ⟨φ, hφ⟩ := exists_ne (1 : Z →* ℂˣ)
  have hord : orderOf φ = p := orderOf_char_eq_prime hZ hp hcard φ hφ
  obtain ⟨k, hk⟩ := hq
  have hterm : ∀ a ∈ Finset.Icc 1 ((p - 1) / 2), ∃ m : ℤ, muPhi hZ (φ ^ a) = m := fun a ha ↦ by
    apply hmu (φ ^ a)
    intro h1
    have hdvd : p ∣ a := hord ▸ orderOf_dvd_of_pow_eq_one h1
    simp only [Finset.mem_Icc] at ha
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  choose m hm using hterm
  refine ⟨(p : ℤ) ^ orbitIndexCard hZ Z * k *
      ∏ a ∈ (Finset.Icc 1 ((p - 1) / 2)).attach, m a.1 a.2, ?_⟩
  have hreal :
      (Group.haradaNumber G : ℝ) =
        (((p : ℤ) ^ orbitIndexCard hZ Z * k *
          ∏ a ∈ (Finset.Icc 1 ((p - 1) / 2)).attach, m a.1 a.2 : ℤ) : ℝ) := by
    rw [haradaNumber_eq_prime_pow_mul_prod_of_two_lt hZ hp hp2 hcard φ hφ, hk]
    push_cast
    congr 1
    rw [← Finset.prod_attach (s := Finset.Icc 1 ((p - 1) / 2))]
    exact Finset.prod_congr rfl fun a _ ↦ hm a.1 a.2
  exact_mod_cast hreal

end InversionAndPrimeCenter

end Papers.arxiv_2408_16242
