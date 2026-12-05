module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2402_11915.IndecIrred

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Indecomposability Criterion and Finite-Field Base Change (`arXiv:2402.11915` §2)

This module finishes Section 2.1 of `arXiv:2402.11915`:

* `lem_indec2irred` (`lem:indec2irred`, `main.tex:253-256`): $f$ is indecomposable over
  $\overline{\mathbb{F}}$ iff $f - t$ is irreducible over $\overline{\mathbb{F}(t)}$.
* `lem_base_change` (`lem:base-change`, `main.tex:238-240`): if $f \in \mathbb{F}_q[\mathbf{x}]$
  is indecomposable over $\mathbb{F}_q$, it remains indecomposable over $\overline{\mathbb{F}}_q$.
-/

public section

namespace Papers.arxiv_2402_11915

/-- Lemma 2.5 (`lem:indec2irred`, `main.tex:253-256`): for any field $\mathbb{F}$ and non-constant
$f \in \mathbb{F}[\mathbf{x}]$, $f$ is indecomposable over $\overline{\mathbb{F}}$ if and only if
$f(\mathbf{x}) - t$ is irreducible over $\overline{\mathbb{F}(t)}$. -/
theorem lem_indec2irred {F : Type*} [Field F] {n : ℕ} {f : MvPolynomial (Fin n) F}
    (hf : 1 ≤ f.totalDegree) :
    IsIndecomposable (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ↔
      Irreducible (subTransc f) := by
  classical
  set K := AlgebraicClosure F
  set fK := MvPolynomial.map (algebraMap F K) f
  have hfK_deg : fK.totalDegree = f.totalDegree := by
    have hsupp : fK.support = f.support := by
      ext m
      simp [fK, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    unfold MvPolynomial.totalDegree
    rw [hsupp]
  rw [lem_indec2irred_algClosed (hfK_deg.symm ▸ hf)]
  -- Construct a field isomorphism `AlgebraicClosure (RatFunc K) ≃+* AlgebraicClosure (RatFunc F)`
  -- sending `subTransc fK` to `subTransc f`!
  set E₁ := AlgebraicClosure (RatFunc F)
  set E₂ := AlgebraicClosure (RatFunc K)
  let t : E₁ := algebraMap (RatFunc F) E₁ RatFunc.X
  let embPoly : Polynomial K →+* E₁ :=
    Polynomial.eval₂RingHom (algClosureToRatFuncAlgClosure F) t
  have hembPoly_inj : Function.Injective embPoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    -- Every coeff of `p` is algebraic over `F`, so `t` would be algebraic over `F`!
    let _ : Algebra F K := inferInstance
    let algK : K →ₐ[F] E₁ :=
      { algClosureToRatFuncAlgClosure F with
        commutes' := fun c ↦ by
          change algClosureToRatFuncAlgClosure F (algebraMap F K c) = algebraMap F E₁ c
          rw [IsScalarTower.algebraMap_apply F (RatFunc F) E₁]
          exact congr_fun (congr_arg DFunLike.coe
            (algClosureToRatFuncAlgClosure_comp_algebraMap F)) c }
    have : Algebra.IsAlgebraic F algK.fieldRange := by
      refine ⟨fun x ↦ ?_⟩
      rcases x.2 with ⟨k, hk⟩
      obtain ⟨q, hq_ne, hq_root⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) k
      refine ⟨q, hq_ne, Subtype.ext ?_⟩
      change algK.fieldRange.val (Polynomial.aeval x q) = 0
      rw [← Polynomial.aeval_algHom_apply algK.fieldRange.val x q]
      change Polynomial.aeval x.1 q = 0
      rw [← hk, show algK.toRingHom k = algK k from rfl,
        Polynomial.aeval_algHom_apply algK k q, hq_root, map_zero]
    have ht_alg_algK : IsAlgebraic algK.fieldRange t := by
      let q : Polynomial algK.fieldRange :=
        p.map (RingHom.codRestrict algK.toRingHom algK.fieldRange.toSubring fun k ↦ ⟨k, rfl⟩)
      have hq_ne : q ≠ 0 := by
        intro h0
        apply hp_ne
        ext i
        have := congr_arg (fun r : Polynomial algK.fieldRange ↦ (r.coeff i).1) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact algK.toRingHom.injective (by simpa [algK] using this)
      refine ⟨q, hq_ne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
    have : Algebra.IsIntegral F algK.fieldRange := Algebra.IsAlgebraic.isIntegral
    have ht_alg_F : IsAlgebraic F t :=
      isAlgebraic_iff_isIntegral.mpr (isIntegral_trans _ ht_alg_algK.isIntegral)
    rcases ht_alg_F with ⟨q, hq_ne, hq_root⟩
    have hq0 : algebraMap (Polynomial F) (RatFunc F) q = 0 := by
      apply (algebraMap (RatFunc F) E₁).injective
      rw [map_zero]
      have hX_eq : ∀ q' : Polynomial F, Polynomial.aeval (RatFunc.X : RatFunc F) q' =
          algebraMap (Polynomial F) (RatFunc F) q' := fun q' ↦ by
        induction q' using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          rfl
      have heq : Polynomial.aeval t q =
          algebraMap (RatFunc F) E₁ (algebraMap (Polynomial F) (RatFunc F) q) := by
        rw [← hX_eq q]
        exact Polynomial.aeval_algHom_apply
          (IsScalarTower.toAlgHom F (RatFunc F) E₁) (RatFunc.X : RatFunc F) q
      rw [← heq, hq_root]
    exact hq_ne (RatFunc.algebraMap_injective F (hq0.trans (map_zero _).symm))
  let embRat : RatFunc K →+* E₁ :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (S := RatFunc K)
      (g := embPoly) (fun y ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦
        nonZeroDivisors.ne_zero y.2 (hembPoly_inj (by simpa using h0))))
  let _ : Algebra (RatFunc K) E₁ := embRat.toAlgebra
  have hE₁_alg : Algebra.IsAlgebraic (RatFunc K) E₁ := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨q, hq_ne, hq_root⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc F) x
    -- `RatFunc F` embeds into `RatFunc K` compatibly with `embRat`!
    let inclRat : RatFunc F →+* RatFunc K :=
      IsLocalization.lift (M := nonZeroDivisors (Polynomial F)) (S := RatFunc F)
        (g := (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap F K)))
        (fun y ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ nonZeroDivisors.ne_zero y.2
          (Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
            (RatFunc.algebraMap_injective K (by
              change algebraMap (Polynomial K) (RatFunc K) (y.1.map (algebraMap F K)) = 0 at h0
              rw [h0, Polynomial.map_zero, map_zero])))))
    have hemb_comp : embRat.comp inclRat = algebraMap (RatFunc F) E₁ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
      apply Polynomial.ringHom_ext
      · intro c
        change embRat (inclRat (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))) =
          algebraMap (RatFunc F) E₁ (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
        rw [IsLocalization.lift_eq, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.map_C, IsLocalization.lift_eq]
        simp only [embPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have h1 := congr_fun (congr_arg DFunLike.coe
          (algClosureToRatFuncAlgClosure_comp_algebraMap F)) c
        simpa [toRatFuncAlgClosure_apply, RatFunc.algebraMap_C] using h1
      · change embRat (inclRat (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)) =
          algebraMap (RatFunc F) E₁ (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)
        rw [IsLocalization.lift_eq, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.map_X, IsLocalization.lift_eq]
        simp [embPoly, t, RatFunc.algebraMap_X]
    refine ⟨q.map inclRat, (Polynomial.map_ne_zero_iff inclRat.injective).mpr hq_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap (RatFunc K) E₁).comp inclRat = algebraMap (RatFunc F) E₁ from hemb_comp]
    exact hq_root
  let eqvHom : E₂ →ₐ[RatFunc K] E₁ := IsAlgClosed.lift (R := RatFunc K) (S := E₂) (M := E₁)
  have heqv_surj : Function.Surjective eqvHom := by
    intro y
    have hy_int : IsIntegral (RatFunc K) y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    let m := minpoly (RatFunc K) y
    have hm_ne : m ≠ 0 := minpoly.ne_zero hy_int
    have hspl : (m.map (algebraMap (RatFunc K) E₂)).Splits := IsAlgClosed.splits _
    have hfac := hspl.eq_prod_roots
    have hmap_eq : (m.map (algebraMap (RatFunc K) E₂)).map eqvHom.toRingHom =
        m.map (algebraMap (RatFunc K) E₁) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact eqvHom.commutes z
    have hy_root : (m.map (algebraMap (RatFunc K) E₁)).eval y = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact minpoly.aeval (RatFunc K) y
    rw [← hmap_eq, hfac, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map] at hy_root
    have hlc_ne : eqvHom (m.map (algebraMap (RatFunc K) E₂)).leadingCoeff ≠ 0 :=
      (map_ne_zero eqvHom).mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hm_ne))
    have hprod0 := (mul_eq_zero.mp hy_root).resolve_left hlc_ne
    rw [Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hprod0
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
    exact ⟨r, (sub_eq_zero.mp hr).symm⟩
  let eqv : E₂ ≃ₐ[RatFunc K] E₁ := AlgEquiv.ofBijective eqvHom ⟨eqvHom.injective, heqv_surj⟩
  have heqv_sub : MvPolynomial.map eqv.toRingHom (subTransc fK) = subTransc f := by
    have hcomp : eqv.toRingHom.comp (toRatFuncAlgClosure K) = algClosureToRatFuncAlgClosure F := by
      ext k
      have hcomm := eqv.commutes (algebraMap K (RatFunc K) k)
      change eqv (algebraMap (RatFunc K) E₂ (algebraMap K (RatFunc K) k)) =
        algClosureToRatFuncAlgClosure F k
      rw [hcomm]
      change embRat (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C k)) = _
      rw [IsLocalization.lift_eq]
      simp [embPoly]
    have ht_eq : eqv (algebraMap (RatFunc K) E₂ RatFunc.X) = t := by
      have hcomm := eqv.commutes (RatFunc.X : RatFunc K)
      rw [hcomm]
      change embRat (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = t
      rw [IsLocalization.lift_eq]
      simp [embPoly]
    rw [subTransc_eq_map_sub_C, subTransc_eq_map_sub_C]
    dsimp only [fK]
    rw [map_sub, MvPolynomial.map_map, MvPolynomial.map_map, MvPolynomial.map_C]
    have ht_eq' : eqv.toRingHom (algebraMap (RatFunc K) E₂ RatFunc.X) = t := ht_eq
    change MvPolynomial.map _ f -
        MvPolynomial.C (eqv.toRingHom (algebraMap (RatFunc K) E₂ RatFunc.X)) =
      MvPolynomial.map (toRatFuncAlgClosure F) f - MvPolynomial.C t
    rw [ht_eq']
    have hcompF : (eqv.toRingHom.comp (toRatFuncAlgClosure K)).comp (algebraMap F K) =
        toRatFuncAlgClosure F := by
      rw [hcomp]; exact algClosureToRatFuncAlgClosure_comp_algebraMap F
    rw [hcompF]
  let polyEqv : MvPolynomial (Fin n) E₂ ≃+* MvPolynomial (Fin n) E₁ :=
    MvPolynomial.mapEquiv (Fin n) eqv.toRingEquiv
  have hpolyEqv_apply : polyEqv (subTransc fK) = subTransc f := heqv_sub
  rw [← hpolyEqv_apply]
  exact (MulEquiv.irreducible_iff polyEqv.toMulEquiv).symm

/-! ### 5. Base Change for Indecomposability Over Finite Fields (`lem:base-change`) -/

/-- Lemma 2.3 (`lem:base-change`, `main.tex:238-240`): if $f \in \mathbb{F}_q[\mathbf{x}]$ is
indecomposable over the finite field $\mathbb{F}_q$, then $f$ remains indecomposable over
$\overline{\mathbb{F}}_q$. -/
theorem lem_base_change {F : Type*} [Field F] [Finite F] {n : ℕ} {f : MvPolynomial (Fin n) F}
    (hf : IsIndecomposable f) :
    IsIndecomposable (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set K := AlgebraicClosure F
  set ιF := algebraMap F K
  set fK := MvPolynomial.map ιF f
  have hfK_deg : fK.totalDegree = f.totalDegree := by
    have hsupp : fK.support = f.support := by
      ext m; simp [fK, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    unfold MvPolynomial.totalDegree; rw [hsupp]
  refine ⟨hfK_deg.symm ▸ hf.1, ?_⟩
  intro hdecK
  -- Factor `fK = g(h)` with `h ∈ K[x]` indecomposable over `K` and `2 ≤ g.natDegree`.
  obtain ⟨h₁, g₁, hg₁, hfK_eq⟩ := hdecK
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by simp [h0] at hg₁
  have hh₁_deg : 1 ≤ h₁.totalDegree := by
    by_contra h0
    have hdeg0 : h₁.totalDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    have haeval_C : ∀ q : Polynomial K,
        Polynomial.aeval (MvPolynomial.C (h₁.coeff 0) : MvPolynomial (Fin n) K) q =
          MvPolynomial.C (Polynomial.eval (h₁.coeff 0) q) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, MvPolynomial.algebraMap_eq, map_mul, map_pow]
    have : fK.totalDegree = 0 := by
      rw [hfK_eq, hdeg0, haeval_C g₁, MvPolynomial.totalDegree_C]
    have := hf.1; omega
  obtain ⟨h₂, g₂, hh₂_ind, hg₂, hh₁_eq⟩ := exists_indecomposable_factor hh₁_deg
  set g₃ : Polynomial K := g₁.comp g₂
  have hg₃_deg : 2 ≤ g₃.natDegree := by
    rw [Polynomial.natDegree_comp]
    calc 2 = 2 * 1 := (mul_one 2).symm
      _ ≤ g₁.natDegree * g₂.natDegree := Nat.mul_le_mul hg₁ hg₂
  have hfK_eq3 : fK = Polynomial.aeval h₂ g₃ := by rw [hfK_eq, hh₁_eq, Polynomial.aeval_comp]
  -- Normalize `h₂`: pick a non-constant monomial `m₀ ≠ 0` in `h₂.support`, set
  -- `h = c⁻¹ * (h₂ - C (h₂.coeff 0))` so `h.coeff 0 = 0` and `h.coeff m₀ = 1`!
  obtain ⟨m₀, hm₀_supp, hm₀_ne⟩ : ∃ m₀ ∈ h₂.support, m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : h₂.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by rw [hall m hm]; simp)
    have := hh₂_ind.1; omega
  set c : K := h₂.coeff m₀
  have hc_ne : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_supp
  set a₀ : K := h₂.coeff 0
  let h : MvPolynomial (Fin n) K := MvPolynomial.C c⁻¹ * (h₂ - MvPolynomial.C a₀)
  let g : Polynomial K := g₃.comp (Polynomial.C c * Polynomial.X + Polynomial.C a₀)
  have hg_deg : 2 ≤ g.natDegree := by
    rw [Polynomial.natDegree_comp]
    have hlin : (Polynomial.C c * Polynomial.X + Polynomial.C a₀).natDegree = 1 := by
      rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_X]
    rw [hlin, mul_one]; exact hg₃_deg
  have hfK_gh : fK = Polynomial.aeval h g := by
    dsimp only [g]
    rw [hfK_eq3]
    conv_rhs => rw [Polynomial.aeval_comp]
    refine congr_arg (fun p : MvPolynomial (Fin n) K ↦ Polynomial.aeval p g₃) ?_
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, h]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul, sub_add_cancel]
  have hh_ind : IsIndecomposable h := by
    have hh_deg : h.totalDegree = h₂.totalDegree := by
      have hsupp : h.support = (h₂ - MvPolynomial.C a₀).support := by
        ext m
        simp [h, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, inv_ne_zero hc_ne]
      have h1 : h.totalDegree = (h₂ - MvPolynomial.C a₀).totalDegree := by
        unfold MvPolynomial.totalDegree; rw [hsupp]
      rw [h1, sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
      rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; exact hh₂_ind.1
    refine ⟨hh_deg.symm ▸ hh₂_ind.1, ?_⟩
    rintro ⟨h', g', hg', hh_eq⟩
    apply hh₂_ind.2
    refine ⟨h', (Polynomial.C c * Polynomial.X + Polynomial.C a₀).comp g', ?_, ?_⟩
    · rw [Polynomial.natDegree_comp]
      have hlin : (Polynomial.C c * Polynomial.X + Polynomial.C a₀).natDegree = 1 := by
        rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_X]
      rw [hlin, one_mul]; exact hg'
    · rw [Polynomial.aeval_comp, ← hh_eq]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, h]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul, sub_add_cancel]
  have hh_c0 : h.coeff 0 = 0 := by
    simp [h, MvPolynomial.coeff_C_mul, a₀]
  have hh_cm₀ : h.coeff m₀ = 1 := by
    simp [h, MvPolynomial.coeff_C_mul, hm₀_ne.symm, c, inv_mul_cancel₀ hc_ne]
  -- Apply the `q`-Frobenius endomorphism `σ(x) = x ^ q` on `K` (where `q = Fintype.card F`)!
  set q := Fintype.card F
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp_ne0 : p ≠ 0 := by
    intro h0; subst h0
    have : CharZero F := CharP.charP_to_charZero F
    have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact not_finite F
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨e, _, hq_eq⟩ := FiniteField.card F p
  have : CharP K p := charP_of_injective_ringHom ιF.injective p
  let σ : K →+* K := iterateFrobenius K p e
  have hσ_apply : ∀ x : K, σ x = x ^ q := fun x ↦ by
    change x ^ (p ^ (e : ℕ)) = x ^ Fintype.card F; rw [hq_eq]
  have hσ_fix_F : ∀ a : F, σ (ιF a) = ιF a := fun a ↦ by
    rw [hσ_apply, ← map_pow, FiniteField.pow_card]
  have hσ_fix_iff : ∀ x : K, σ x = x ↔ x ∈ Set.range ιF := fun x ↦ by
    constructor
    · intro hfix
      -- Roots of `X ^ q - X` in `K` have cardinality `≤ q`, and `ιF '' F` already gives `q` roots!
      let poly : Polynomial K := Polynomial.X ^ q - Polynomial.X
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have h1 := congr_arg (fun r : Polynomial K ↦ r.coeff q) h0
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Polynomial.coeff_X,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Nat.ne_of_gt Fintype.one_lt_card)),
          sub_zero, Polynomial.coeff_zero] at h1
        exact one_ne_zero h1
      have hpoly_deg : poly.natDegree = q := by
        dsimp [poly]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow q
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact Fintype.one_lt_card
      let rootFin : Finset K := poly.roots.toFinset
      let imgFin : Finset K := Finset.univ.image ιF
      have himg_sub : imgFin ⊆ rootFin := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
        dsimp [poly]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
          FiniteField.pow_card, sub_self]
      have hcard_img : imgFin.card = q := by
        rw [Finset.card_image_of_injective _ ιF.injective, Finset.card_univ]
      have hcard_root : rootFin.card ≤ q := by
        calc rootFin.card ≤ poly.roots.card := Multiset.toFinset_card_le _
          _ ≤ poly.natDegree := Polynomial.card_roots' _
          _ = q := hpoly_deg
      have heq_fin : imgFin = rootFin := Finset.eq_of_subset_of_card_le himg_sub (by omega)
      have hx_root : x ∈ rootFin := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
        simp [poly, ← hσ_apply, hfix]
      rw [← heq_fin] at hx_root
      rcases Finset.mem_image.mp hx_root with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩; exact hσ_fix_F a
  -- `σ(fK) = fK`, so `σ(h)` is algebraic over `K(fK) ⊆ K(h)`!
  set hσ := MvPolynomial.map σ h
  set gσ := g.map σ
  have hfK_σ : fK = Polynomial.aeval hσ gσ := by
    have h1 : MvPolynomial.map σ fK = fK := by
      ext m
      rw [MvPolynomial.coeff_map]
      simp [fK, MvPolynomial.coeff_map, hσ_fix_F]
    rw [← h1, hfK_gh, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.hom_eval₂]
    congr 1; ext a; simp [MvPolynomial.algebraMap_eq]
  set L := FractionRing (MvPolynomial (Fin n) K)
  set ιL := algebraMap (MvPolynomial (Fin n) K) L
  have hhσ_alg_Kh : IsAlgebraic (IntermediateField.adjoin K {ιL h}) (ιL hσ) := by
    -- `gσ(hσ) - fK = 0` where `fK ∈ K(h)` and `gσ` has degree `≥ 2`!
    let P : Polynomial (IntermediateField.adjoin K {ιL h}) :=
      gσ.map (algebraMap K _) - Polynomial.C ⟨ιL fK, by
        rw [hfK_gh, IntermediateField.mem_adjoin_simple_iff]
        refine ⟨g, 1, ?_⟩
        rw [map_one, div_one]
        exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K _ L) h g).symm⟩
    have hP_ne : P ≠ 0 := by
      have hgσ_deg : gσ.natDegree = g.natDegree :=
        Polynomial.natDegree_map_eq_of_injective σ.injective g
      have hP_deg : P.natDegree = g.natDegree := by
        dsimp [P]
        rw [Polynomial.natDegree_sub_C,
          Polynomial.natDegree_map_eq_of_injective (algebraMap K _).injective, hgσ_deg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    refine ⟨P, hP_ne, ?_⟩
    dsimp [P]
    rw [map_sub, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval (ιL hσ) gσ - ιL fK = 0
    rw [show Polynomial.aeval (ιL hσ) gσ = ιL (Polynomial.aeval hσ gσ) from
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K _ L) hσ gσ, ← hfK_σ]
    exact sub_self _
  have hhσ_in_Kh : ιL hσ ∈ IntermediateField.adjoin K {ιL h} := by
    by_contra hnot
    exact hh_ind.2 (isDecomposable_of_exists_algebraic_not_mem hh_ind.1 hhσ_alg_Kh hnot)
  -- By Bézout (`K(h) ∩ K[x] = K[h]`), `hσ = r(h)` for some `r ∈ K[Y]`.
  obtain ⟨r, hr⟩ := exists_polynomial_eq_of_mem_adjoin_single hh_ind.1 hhσ_in_Kh
  have hhσ_deg : hσ.totalDegree = h.totalDegree := by
    have hsupp : hσ.support = h.support := by
      ext m; simp [hσ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    unfold MvPolynomial.totalDegree; rw [hsupp]
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr
    have : hσ.totalDegree = 0 := by rw [hr, MvPolynomial.totalDegree_zero]
    have := hh_ind.1; omega
  have hr_deg1 : r.natDegree = 1 := by
    have hmul := totalDegree_aeval_polynomial hr_ne hh_ind.1
    rw [← hr, hhσ_deg] at hmul
    have hh_pos : 0 < h.totalDegree := hh_ind.1
    nlinarith
  have hr_lin : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  rw [hr_lin, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq] at hr
  -- Normalization `h.coeff 0 = 0`, `h.coeff m₀ = 1` forces `r.coeff 0 = 0` and `r.coeff 1 = 1`!
  have hr0 : r.coeff 0 = 0 := by
    have h0 := congr_arg (fun q : MvPolynomial (Fin n) K ↦ q.coeff 0) hr
    simp only [hσ, MvPolynomial.coeff_map, hh_c0, map_zero, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C, ite_true, mul_zero,
      zero_add] at h0
    exact h0.symm
  have hr1 : r.coeff 1 = 1 := by
    have h1 := congr_arg (fun q : MvPolynomial (Fin n) K ↦ q.coeff m₀) hr
    simp only [hσ, MvPolynomial.coeff_map, hh_cm₀, map_one, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hm₀_ne.symm), mul_one, add_zero] at h1
    exact h1.symm
  have hh_fix : hσ = h := by rw [hr, hr0, hr1]; simp
  -- Every coeff of `h` is fixed by `σ`, so `h = map ιF hF` for `hF ∈ F[x]`!
  have hh_in_F : ∀ m, ∃ a : F, ιF a = h.coeff m := fun m ↦ (hσ_fix_iff (h.coeff m)).mp (by
    have := congr_arg (fun q : MvPolynomial (Fin n) K ↦ q.coeff m) hh_fix
    simpa [hσ, MvPolynomial.coeff_map] using this)
  choose hF_c hhF_c using hh_in_F
  let hF : MvPolynomial (Fin n) F := ∑ m ∈ h.support, MvPolynomial.monomial m (hF_c m)
  have hhF_map : MvPolynomial.map ιF hF = h := by
    ext m
    rw [MvPolynomial.coeff_map]
    dsimp [hF]
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ h.support
    · rw [Finset.sum_eq_single m]
      · simp [hhF_c m]
      · intro s _ hsm
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hsm
      · intro hnot; exact absurd hm hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      have : ∑ s ∈ h.support, (MvPolynomial.monomial s (hF_c s)).coeff m = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [MvPolynomial.coeff_monomial]
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hs) hm
      rw [this, map_zero]
  -- Since `gσ(h) = fK = g(h)` and `h` is transcendental over `K`, `gσ = g`, so `g = map ιF gF`!
  have hg_fix : gσ = g := by
    apply aeval_injective_of_one_le_totalDegree hh_ind.1
    calc Polynomial.aeval h gσ = Polynomial.aeval hσ gσ := by rw [hh_fix]
      _ = fK := hfK_σ.symm
      _ = Polynomial.aeval h g := hfK_gh
  have hg_in_F : ∀ i, ∃ a : F, ιF a = g.coeff i := fun i ↦ (hσ_fix_iff (g.coeff i)).mp (by
    have := congr_arg (fun q : Polynomial K ↦ q.coeff i) hg_fix
    simpa [gσ, Polynomial.coeff_map] using this)
  choose gF_c hgF_c using hg_in_F
  let gF : Polynomial F := ∑ i ∈ g.support, Polynomial.monomial i (gF_c i)
  have hgF_map : gF.map ιF = g := by
    ext i
    rw [Polynomial.coeff_map]
    have hsum : gF.coeff i = ∑ j ∈ g.support, (Polynomial.monomial j (gF_c j)).coeff i :=
      map_sum (Polynomial.lcoeff F i) _ _
    rw [hsum]
    by_cases hi : i ∈ g.support
    · rw [Finset.sum_eq_single i]
      · simp [hgF_c i]
      · intro j _ hji; rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hji.symm
      · intro hnot; exact absurd hi hnot
    · rw [Polynomial.notMem_support_iff.mp hi]
      have : ∑ j ∈ g.support, (Polynomial.monomial j (gF_c j)).coeff i = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun heq ↦ hi (heq.symm ▸ hj)
      rw [this, map_zero]
  -- Conclude `f = gF(hF)` with `2 ≤ gF.natDegree`, contradicting `hf : IsIndecomposable f`!
  apply hf.2
  refine ⟨hF, gF, ?_, ?_⟩
  · have := Polynomial.natDegree_map_eq_of_injective ιF.injective (p := gF)
    rw [hgF_map] at this
    omega
  · apply MvPolynomial.map_injective ιF ιF.injective
    have hmap : MvPolynomial.map ιF (Polynomial.aeval hF gF) = Polynomial.aeval h g := by
      rw [← hhF_map, ← hgF_map, Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1; ext a; simp [MvPolynomial.algebraMap_eq]
    rw [hmap, ← hfK_gh]

/-- Combined corollary of Lemmas 2.3 and 2.5 (`lem:base-change` + `lem:indec2irred`):
if $f \in \mathbb{F}_q[\mathbf{x}]$ is indecomposable over $\mathbb{F}_q$, then
$f(\mathbf{x}) - t$ is irreducible over $\overline{\mathbb{F}_q(t)}$. -/
theorem irreducible_subTransc_of_isIndecomposable {F : Type*} [Field F] [Finite F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : IsIndecomposable f) :
    Irreducible (subTransc f) :=
  (lem_indec2irred hf.1).mp (lem_base_change hf)

end Papers.arxiv_2402_11915
