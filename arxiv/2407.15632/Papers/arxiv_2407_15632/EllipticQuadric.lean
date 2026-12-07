module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjun Bao, Qing Xiang, Meng Zhao,
   "Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups",
   arXiv:2407.15632, https://arxiv.org/abs/2407.15632. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import PaperLib.FieldTheory.Finite.SubfieldLattice
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Canonical Additive Characters and Elliptic Trace-Norm Quadratic Forms

This module formalizes Section 2 (`arXiv:2407.15632v1`, lines 135–152 and 180–199) of Bao, Xiang,
and Zhao, *Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups*,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonical complex additive characters** (`canonicalAddChar`, `mulAddChar`,
   `primitiveRootAddChar`, `mulAddCharEquiv`, `stdAddChar_eq_stdAddChar_trace`): the
   trace-induced canonical character $\psi_{\mathbb{F}_{q^m}}$, its multiplicative shifts
   $\psi_a(x) = \psi_{\mathbb{F}_{q^m}}(ax)$, the primitive-$p$-th-root formula
   $\xi_p^{\mathrm{Tr}(x)}$, the additive group isomorphism $F \simeq+ \widehat{F}$, and trace
   transitivity $\psi_E(y) = \psi_K(\mathrm{Tr}_{E/K}(y))$.
2. **Nonsingular quadratic forms in odd and even characteristic** (`IsNonsingularQuadraticForm`):
   Definition 2.1, proving equivalence with nondegeneracy of the polar bilinear form both in odd
   characteristic and in even dimension over perfect (in particular, finite) fields of even
   characteristic, together with the $2$-dimensional imperfect characteristic-$2$ counterexample
   $Q(x, y) = x^2 + X y^2$ on $\mathbb{F}_2(X)^2$.
3. **Trace-norm elliptic quadratic form** (`ellipticTraceNormForm`, Lemma 2.3,
   parts 1–2): for a finite field tower $K \subset F \subset E$ with $[F:K] = m$ and $[E:F] = 2$,
   $Q(x) = \mathrm{Tr}_{F/K}(\mathrm{N}_{E/F}(x)) = \mathrm{Tr}_{q^m/q}(x^{q^m+1})$ is a
   nonsingular quadratic form on $E$ with $(q^m + 1)(q^{m-1} - 1)$ nonzero zeros.

## Main declarations

* `canonicalAddChar`, `mulAddChar`, `primitiveRootAddChar`, `mulAddCharEquiv`,
  `stdAddChar_eq_stdAddChar_trace`: canonical additive characters on finite fields, trace
  compatibility, and isomorphism with the dual character group.
* `IsNonsingularQuadraticForm`, `isNonsingular_iff_polar_nondegenerate_of_ringChar_ne_two`,
  `isNonsingular_iff_polar_nondegenerate_of_even_finrank`,
  `ratFuncCharTwoCounterexampleForm`: Definition 2.1 and its odd/even characteristic criteria.
* `ellipticTraceNormForm`, `isNonsingular_ellipticTraceNormForm`,
  `card_zeros_ellipticTraceNormForm`: Lemma 2.3 (parts 1–2).

## Source correspondence

* `main.tex` lines 135–152: `canonicalAddChar`, `mulAddChar`,
  `primitiveRootAddChar`, `mulAddCharEquiv`, `stdAddChar_eq_stdAddChar_trace`.
* `main.tex` lines 180–192 (Definition 2.1):
  `IsNonsingularQuadraticForm`, `isNonsingular_iff_polar_nondegenerate_of_ringChar_ne_two`,
  `isNonsingular_iff_polar_nondegenerate_of_even_finrank`,
  `ratFuncCharTwoCounterexampleForm`.
* `main.tex` lines 195–199 (Lemma 2.3):
  `ellipticTraceNormForm`, `isNonsingular_ellipticTraceNormForm`,
  `card_zeros_ellipticTraceNormForm`.
-/

public section

namespace Papers.arxiv_2407_15632

open Finset QuadraticMap

/-! ### 1. Canonical Additive Characters of Finite Fields -/

section AdditiveCharacters

/-- The canonical complex-valued additive character `ψ_F` on a finite field `F`, defined via
`AddChar.FiniteField.stdAddChar F` (`x ↦ exp(2πi · Tr_{F/𝔽_p}(x) / p)`). -/
noncomputable def canonicalAddChar (F : Type*) [Field F] [Finite F] : AddChar F ℂ :=
  AddChar.FiniteField.stdAddChar F

/-- Defining equation of `canonicalAddChar`. -/
theorem canonicalAddChar_def (F : Type*) [Field F] [Finite F] :
    canonicalAddChar F = AddChar.FiniteField.stdAddChar F := by rfl

/-- Evaluation of `canonicalAddChar F` at `x`. -/
@[simp, grind =]
theorem canonicalAddChar_apply (F : Type*) [Field F] [Finite F] (x : F) :
    canonicalAddChar F x = AddChar.FiniteField.stdAddChar F x := by rfl

/-- The multiplicative-shift additive character `ψ_a(x) = ψ_F(a * x)` on a finite field `F`. -/
noncomputable def mulAddChar (F : Type*) [Field F] [Finite F] (a : F) : AddChar F ℂ :=
  (canonicalAddChar F).mulShift a

/-- Evaluation of `mulAddChar F a` at `x`. -/
@[simp, grind =]
theorem mulAddChar_apply (F : Type*) [Field F] [Finite F] (a x : F) :
    mulAddChar F a x = canonicalAddChar F (a * x) := by rfl

/-- `mulAddChar F 0` is the principal character `1`. -/
@[simp]
theorem mulAddChar_zero (F : Type*) [Field F] [Finite F] : mulAddChar F 0 = 1 :=
  AddChar.mulShift_zero _

/-- Multiplicative shifts add in the shift parameter. -/
theorem mulAddChar_add (F : Type*) [Field F] [Finite F] (a b : F) :
    mulAddChar F (a + b) = mulAddChar F a * mulAddChar F b :=
  (AddChar.mulShift_mul _ a b).symm

/-- `mulAddChar F a` is trivial if and only if `a = 0`. -/
@[simp]
theorem mulAddChar_eq_one_iff (F : Type*) [Field F] [Finite F] (a : F) :
    mulAddChar F a = 1 ↔ a = 0 :=
  ⟨fun h ↦ by by_contra ha; exact AddChar.FiniteField.isPrimitive_stdAddChar F ha h,
   fun h ↦ h ▸ mulAddChar_zero F⟩

/-- The additive character `x ↦ ξ ^ (Tr_{F/𝔽_p}(x)).val` induced by any complex primitive
`p`-th root of unity `ξ` (`p = ringChar F`). -/
noncomputable def primitiveRootAddChar (F : Type*) [Field F]
    [NeZero (ringChar F)] [Algebra (ZMod (ringChar F)) F]
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (ringChar F)) : AddChar F ℂ :=
  let hpow : ξ ^ ringChar F = 1 := ((IsPrimitiveRoot.iff_def ξ (ringChar F)).mp hξ).left
  (AddChar.zmodChar (ringChar F) hpow).compAddMonoidHom
    (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

/-- Evaluation formula for `primitiveRootAddChar`. -/
@[simp, grind =]
theorem primitiveRootAddChar_apply (F : Type*) [Field F]
    [NeZero (ringChar F)] [Algebra (ZMod (ringChar F)) F]
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (ringChar F)) (x : F) :
    primitiveRootAddChar F hξ x = ξ ^ (Algebra.trace (ZMod (ringChar F)) F x).val := by rfl

/-- The additive character induced by any complex primitive `p`-th root of unity is primitive. -/
theorem isPrimitive_primitiveRootAddChar (F : Type*) [Field F] [Finite F]
    [NeZero (ringChar F)] [Algebra (ZMod (ringChar F)) F]
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (ringChar F)) :
    (primitiveRootAddChar F hξ).IsPrimitive := by
  refine AddChar.IsPrimitive.of_ne_one ?_
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  refine AddChar.ne_one_iff.mpr ⟨a, fun h1 ↦ ha ?_⟩
  rw [primitiveRootAddChar_apply, ← pow_zero ξ] at h1
  exact (ZMod.val_eq_zero _).mp (IsPrimitiveRoot.pow_inj hξ (ZMod.val_lt _) (NeZero.pos _) h1)

/-- Every complex additive character of a finite field `F` is a multiplicative shift
`mulAddChar F a`. -/
theorem exists_mulAddChar_eq (F : Type*) [Field F] [Finite F] (χ : AddChar F ℂ) :
    ∃ a : F, mulAddChar F a = χ := by
  classical
  let _ := Fintype.ofFinite F
  have htot : ∑ a : F, ∑ x : F, χ x * star (mulAddChar F a x) = (Fintype.card F : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : F,
        (∑ a : F, χ x * star (mulAddChar F a x)) =
          if x = 0 then (Fintype.card F : ℂ) else 0 := by
      intro x; rw [← Finset.mul_sum]; split_ifs with hx
      · subst hx; simp
      · have hsum : (∑ a : F, (canonicalAddChar F).mulShift x a) = 0 :=
          AddChar.sum_eq_zero_of_ne_one (AddChar.FiniteField.isPrimitive_stdAddChar F hx)
        have hstar : (∑ a : F, star (mulAddChar F a x)) =
            starRingEnd ℂ (∑ a : F, (canonicalAddChar F).mulShift x a) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by
            simp [mulAddChar, RCLike.star_def, mul_comm a x]
        rw [hstar, hsum, map_zero, mul_zero]
    simp_rw [hinner]; simp
  by_contra hne; push Not at hne
  have hzero : ∑ a : F, ∑ x : F, χ x * star (mulAddChar F a x) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [AddChar.sum_mul_star_eq_ite (CharP.char_is_prime F _).pos χ (mulAddChar F a),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hne a))]
  rw [hzero] at htot; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero htot.symm

/-- Every complex additive character of a finite field `F` is uniquely of the form `mulAddChar F a`,
yielding an additive isomorphism `F ≃+ AddChar F ℂ`. -/
noncomputable def mulAddCharEquiv (F : Type*) [Field F] [Finite F] : F ≃+ AddChar F ℂ where
  toFun := mulAddChar F
  invFun χ := Classical.choose (exists_mulAddChar_eq F χ)
  left_inv a := AddChar.to_mulShift_inj_of_isPrimitive
    (AddChar.FiniteField.isPrimitive_stdAddChar F)
    (Classical.choose_spec (exists_mulAddChar_eq F (mulAddChar F a)))
  right_inv χ := Classical.choose_spec (exists_mulAddChar_eq F χ)
  map_add' := mulAddChar_add F

/-- Transitivity of the canonical finite-field additive character with field trace:
`stdAddChar E y = stdAddChar K (Algebra.trace K E y)`. -/
theorem stdAddChar_eq_stdAddChar_trace {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] (y : E) :
    AddChar.FiniteField.stdAddChar E y =
      AddChar.FiniteField.stdAddChar K (Algebra.trace K E y) := by
  let _ := Fintype.ofFinite K; let _ := Fintype.ofFinite E
  have _ : Module.Finite K E := ⟨⟨Finset.univ, by simp⟩⟩
  have hp : ringChar E = ringChar K := by
    have hchar : CharP E (ringChar K) :=
      CharP.of_ringHom_of_ne_zero (algebraMap K E) (ringChar K) (CharP.char_is_prime K _).ne_zero
    exact ringChar.eq_iff.mpr hchar
  have _ : CharP K (ringChar K) := ringChar.charP K
  have _ : CharP E (ringChar E) := ringChar.charP E
  have _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have _ : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let _ : Algebra (ZMod (ringChar E)) E := ZMod.algebra E (ringChar E)
  rw [AddChar.FiniteField.stdAddChar_apply, AddChar.FiniteField.stdAddChar_apply]
  have hcharEK : CharP E (ringChar K) := hp ▸ ringChar.charP E
  let _ : Algebra (ZMod (ringChar K)) E := ZMod.algebra E (ringChar K)
  have _ : IsScalarTower (ZMod (ringChar K)) K E :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [Algebra.trace_trace (R := ZMod (ringChar K)) (S := K) (T := E) y]
  have htr_eq : ∀ (inst : Algebra (ZMod (ringChar K)) E),
      ZMod.stdAddChar (@Algebra.trace (ZMod (ringChar K)) E _ _ inst y) =
      ZMod.stdAddChar
        (@Algebra.trace (ZMod (ringChar K)) E _ _ (ZMod.algebra E (ringChar K)) y) := by
    intro inst
    congr!
    all_goals exact Algebra.algebra_ext _ _ fun r ↦
      (by rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast])
  have htr_cast : ∀ (p : ℕ) [NeZero p] (h : p = ringChar K) (inst : Algebra (ZMod p) E),
      ZMod.stdAddChar (@Algebra.trace (ZMod p) E _ _ inst y) =
      ZMod.stdAddChar (@Algebra.trace (ZMod (ringChar K)) E _ _ (h ▸ inst) y) := by
    rintro _ _ rfl _; rfl
  rw [htr_cast (ringChar E) hp _, htr_eq]

end AdditiveCharacters

/-! ### 2. Nonsingular Quadratic Forms in Odd and Even Characteristic (Definition 2.1) -/

section NonsingularQuadraticForms

/-- Definition 2.1: A quadratic form `Q : QuadraticForm F V` is *nonsingular* if the subspace of
vectors `w` with `Q w = 0` and `B(w, v) = 0` for all `v` is `{0}`. -/
@[expose] def IsNonsingularQuadraticForm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : Prop :=
  ∀ w : V, Q w = 0 → (∀ v : V, QuadraticMap.polar Q w v = 0) → w = 0

/-- Nonsingularity of `Q` is equivalent to triviality of `Q.radical`. -/
theorem isNonsingularQuadraticForm_iff_radical_eq_bot {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (Q : QuadraticForm F V) :
    IsNonsingularQuadraticForm Q ↔ Q.radical = ⊥ :=
  ⟨fun h ↦ (Submodule.eq_bot_iff Q.radical).mpr fun w hw ↦
     h w hw.1 fun v ↦ by simpa using LinearMap.congr_fun hw.2 v,
   fun h w hQw hpol ↦ by
     rw [← Submodule.mem_bot (R := F), ← h]; exact ⟨hQw, LinearMap.ext fun v ↦ hpol v⟩⟩

/-- Nondegeneracy of the polar bilinear form always implies nonsingularity of `Q`. -/
theorem isNonsingular_of_polar_nondegenerate {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {Q : QuadraticForm F V} (hB : (QuadraticMap.polarBilin Q).Nondegenerate) :
    IsNonsingularQuadraticForm Q :=
  fun w _ hpol ↦ hB.1 w hpol

/-- Definition 2.1 (odd characteristic): when `ringChar F ≠ 2`, `Q` is nonsingular if and only if
its polar bilinear form is nondegenerate. -/
theorem isNonsingular_iff_polar_nondegenerate_of_ringChar_ne_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V) (h2 : ringChar F ≠ 2) :
    IsNonsingularQuadraticForm Q ↔ (QuadraticMap.polarBilin Q).Nondegenerate := by
  have hne2 : (2 : F) ≠ 0 := fun h0 ↦
    h2 (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h0))
  let _ : Invertible (2 : F) := invertibleOfNonzero hne2
  rw [isNonsingularQuadraticForm_iff_radical_eq_bot,
    ← QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.nondegenerate_polar_iff]

private theorem even_finrank_of_alternating_nondegenerate {F W : Type*} [Field F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (B : LinearMap.BilinForm F W) (hB : B.Nondegenerate) (halt : ∀ w : W, B w w = 0) :
    Even (Module.finrank F W) := by
  suffices h : ∀ n : ℕ, ∀ (U : Type _) [AddCommGroup U] [Module F U] [FiniteDimensional F U],
      Module.finrank F U = n → ∀ (B' : LinearMap.BilinForm F U),
        B'.Nondegenerate → (∀ u : U, B' u u = 0) → Even n from
    h (Module.finrank F W) W rfl B hB halt
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U _ _ _ hn B' hB' halt'
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Even.zero
    · have _ : Nontrivial U := Module.nontrivial_of_finrank_pos (hn ▸ Nat.pos_of_ne_zero hn0)
      obtain ⟨e, he0⟩ := exists_ne (0 : U)
      have hex : ∃ f' : U, B' e f' ≠ 0 := by
        by_contra hall; push Not at hall; exact he0 (hB'.1 e hall)
      obtain ⟨f', hf'⟩ := hex
      let f : U := (B' e f')⁻¹ • f'
      have hef : B' e f = 1 := by simp [f, map_smul, inv_mul_cancel₀ hf']
      have hsymm : ∀ x y : U, B' y x = -B' x y := fun x y ↦ by
        have h0 := halt' (x + y)
        simp only [map_add, LinearMap.add_apply, halt', zero_add, add_zero,
          add_eq_zero_iff_eq_neg] at h0; exact h0
      have hfe : B' f e = -1 := by rw [hsymm, hef]
      have hlin : ∀ (a b : F) (z : U), B' (a • e + b • f) z = a * B' e z + b * B' f z :=
        fun a b z ↦ by
          rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            map_smul, LinearMap.smul_apply, smul_eq_mul]
      let P : Submodule F U := Submodule.span F ({e, f} : Set U)
      let R : Submodule F U := LinearMap.BilinForm.orthogonal B' P
      have hPR_inf : P ⊓ R = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x ⟨hxP, hxR⟩
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxP
        have hxe := hxR e (Submodule.subset_span (by simp))
        have hxf := hxR f (Submodule.subset_span (by simp))
        rw [hsymm, neg_eq_zero, hlin, halt' e, hfe] at hxe
        rw [hsymm, neg_eq_zero, hlin, hef, halt' f] at hxf
        have hb0 : b = 0 := by linear_combination -hxe
        have ha0 : a = 0 := by linear_combination hxf
        simp [ha0, hb0]
      have hPR_sup : P ⊔ R = ⊤ := by
        rw [eq_top_iff]; intro v _
        let p : U := B' v f • e - B' v e • f
        have hp : p ∈ P := Submodule.sub_mem P
          (Submodule.smul_mem P _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem P _ (Submodule.subset_span (by simp)))
        have hv_sub : v - p ∈ R := by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
          have hsmul_l : ∀ (c : F) (x z : U), B' (c • x) z = c * B' x z := fun c x z ↦ by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [map_sub, hsymm v (a • e + b • f), hsymm p (a • e + b • f)]
          dsimp only [p]
          rw [map_sub, LinearMap.sub_apply, hsmul_l, hsmul_l, hsymm (a • e + b • f) e,
            hsymm (a • e + b • f) f, hsymm (a • e + b • f) v, hlin, hlin, hlin,
            hsymm e v, hsymm f v, halt' f, halt', hef, hfe]; ring
        rw [← add_sub_cancel p v]; exact Submodule.add_mem_sup hp hv_sub
      have hP_dim : Module.finrank F P = 2 := by
        have hli : LinearIndependent F ![e, f] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          rw [Fin.sum_univ_two] at hc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
          have hce := congrArg (fun x ↦ B' x e) hc; have hcf := congrArg (fun x ↦ B' x f) hc
          rw [hlin, halt' e, hfe, map_zero, LinearMap.zero_apply] at hce
          rw [hlin, hef, halt' f, map_zero, LinearMap.zero_apply] at hcf
          intro i; fin_cases i <;> dsimp
          · linear_combination hcf
          · linear_combination -hce
        have hsp : Submodule.span F (Set.range ![e, f]) = P := by
          have hr : Set.range ![e, f] = ({e, f} : Set U) := by ext x; simp [or_comm]
          rw [hr]
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
      have hR_nd : (B'.domRestrict₁₂ R R).Nondegenerate := by
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · have hr0 : (r : U) = 0 := by
            apply hB'.1 r; intro v
            obtain ⟨p, hp, r', hr', hv⟩ :=
              Submodule.mem_sup.mp (hPR_sup ▸ Submodule.mem_top (x := v))
            have hrr' : B' r r' = 0 := hr ⟨r', hr'⟩
            rw [← hv, map_add, hsymm p r, r.2 p hp, hrr']; simp
          have hrP : (r : U) ∈ P ⊓ R := ⟨hr0 ▸ Submodule.zero_mem P, r.2⟩
          rw [hPR_inf, Submodule.mem_bot] at hrP; exact Subtype.ext hrP
        · have hr0 : (r : U) = 0 := by
            apply hB'.1 r; intro v
            obtain ⟨p, hp, r', hr', hv⟩ :=
              Submodule.mem_sup.mp (hPR_sup ▸ Submodule.mem_top (x := v))
            have hr'r : B' r' r = 0 := hr ⟨r', hr'⟩
            rw [← hv, map_add, hsymm p r, r.2 p hp, hsymm r' r, hr'r]; simp
          exact Subtype.ext hr0
      have hsum := Submodule.finrank_add_eq_of_isCompl
        ⟨disjoint_iff.mpr hPR_inf, codisjoint_iff.mpr hPR_sup⟩
      obtain ⟨k, hk⟩ := ih _ (by omega : Module.finrank F R < n) R rfl _ hR_nd fun r ↦ halt' r
      exact ⟨k + 1, by omega⟩

/-- Definition 2.1 (even dimension over a perfect field, including finite fields of even
characteristic): `Q` is nonsingular if and only if its polar bilinear form is nondegenerate. -/
theorem isNonsingular_iff_polar_nondegenerate_of_even_finrank {F V : Type*} [Field F]
    [PerfectField F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (heven : Even (Module.finrank F V)) :
    IsNonsingularQuadraticForm Q ↔ (QuadraticMap.polarBilin Q).Nondegenerate := by
  refine ⟨fun hQ ↦ ?_, isNonsingular_of_polar_nondegenerate⟩
  by_cases h2 : ringChar F ≠ 2
  · exact (isNonsingular_iff_polar_nondegenerate_of_ringChar_ne_two Q h2).mp hQ
  · push Not at h2
    have hchar2 : CharP F 2 := by have hp := ringChar.charP F; rwa [h2] at hp
    let K : Submodule F V := (QuadraticMap.polarBilin Q).ker
    obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
    have halt : ∀ v : V, QuadraticMap.polarBilin Q v v = 0 := fun v ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
        ← Nat.cast_two, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    have hC_nd : ((QuadraticMap.polarBilin Q).domRestrict₁₂ C C).Nondegenerate := by
      have hsep : ((QuadraticMap.polarBilin Q).domRestrict₁₂ C C).SeparatingLeft := by
        intro c hc
        have hcK : (c : V) ∈ K := by
          rw [LinearMap.mem_ker]; ext v
          obtain ⟨k, hk, c', hc', hv⟩ :=
            Submodule.mem_sup.mp (hKC.sup_eq_top ▸ Submodule.mem_top (x := v))
          rw [← hv, map_add, LinearMap.zero_apply]
          have hck : (QuadraticMap.polarBilin Q) c k = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
              ← QuadraticMap.polarBilin_apply_apply,
              LinearMap.congr_fun (LinearMap.mem_ker.mp hk) c, LinearMap.zero_apply]
          have hcc' : (QuadraticMap.polarBilin Q) c c' = 0 := hc ⟨c', hc'⟩
          rw [hck, hcc', add_zero]
        have hmem : (c : V) ∈ K ⊓ C := ⟨hcK, c.2⟩
        rw [hKC.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
      exact ⟨hsep, fun c hc ↦ hsep c fun c' ↦ by
        simp only [LinearMap.domRestrict₁₂_apply, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polar_comm] at hc ⊢; exact hc c'⟩
    have hC_even := even_finrank_of_alternating_nondegenerate _ hC_nd fun c ↦ halt c
    have hsum_dim := Submodule.finrank_add_eq_of_isCompl hKC
    have hK_even : Even (Module.finrank F K) := by
      obtain ⟨a, _⟩ := heven; obtain ⟨b, _⟩ := hC_even; exact ⟨a - b, by omega⟩
    let frob := frobeniusEquiv F 2
    let φ : K →ₗ[F] F :=
      { toFun := fun w ↦ frob.symm (Q w)
        map_add' := fun w₁ w₂ ↦ by
          have hp : Q ((w₁ : V) + w₂) - Q w₁ - Q w₂ = 0 :=
            LinearMap.congr_fun (LinearMap.mem_ker.mp w₁.2) w₂
          have hadd : Q ((w₁ : V) + w₂) = Q w₁ + Q w₂ := by linear_combination hp
          simp [Submodule.coe_add, hadd, map_add]
        map_smul' := fun a w ↦ by
          simp only [Submodule.coe_smul_of_tower, Q.map_smul, smul_eq_mul, RingHom.id_apply]
          have ha : a * a = frob a := by rw [← _root_.sq]; rfl
          rw [ha, map_mul, frob.symm_apply_apply] }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
      exact Subtype.ext (hQ w (frob.symm.injective (hw.trans (map_zero _).symm))
        fun v ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp w.2) v)
    have hK_le : Module.finrank F K ≤ 1 := by
      simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hφ_inj
    have hK_zero : Module.finrank F K = 0 := by obtain ⟨k, _⟩ := hK_even; omega
    exact (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mpr
      (Submodule.finrank_eq_zero.mp hK_zero)

/-- Definition 2.1 corollary for finite fields of even dimension. -/
theorem isNonsingular_iff_polar_nondegenerate_of_even_finrank_of_finite {F V : Type*} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Q : QuadraticForm F V) (heven : Even (Module.finrank F V)) :
    IsNonsingularQuadraticForm Q ↔ (QuadraticMap.polarBilin Q).Nondegenerate :=
  isNonsingular_iff_polar_nondegenerate_of_even_finrank Q heven

/-- Concrete `2`-dimensional characteristic-`2` counterexample on
`RatFunc (ZMod 2) × RatFunc (ZMod 2)`: `Q(x, y) = x ^ 2 + X * y ^ 2` is nonsingular
(`IsNonsingularQuadraticForm Q`) on an even-dimensional (`finrank = 2`) vector space over an
imperfect field of characteristic `2`, while its polar bilinear form vanishes identically and is
therefore degenerate. -/
noncomputable def ratFuncCharTwoCounterexampleForm :
    QuadraticForm (RatFunc (ZMod 2)) (RatFunc (ZMod 2) × RatFunc (ZMod 2)) where
  toFun p := p.1 ^ 2 + RatFunc.X * p.2 ^ 2
  toFun_smul a p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  exists_companion' := ⟨0, fun p q ↦ by
    have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    simp only [LinearMap.zero_apply, add_zero, Prod.fst_add, Prod.snd_add]
    linear_combination (p.1 * q.1 + RatFunc.X * p.2 * q.2) * h2⟩

/-- The ambient space `RatFunc (ZMod 2) × RatFunc (ZMod 2)` has even dimension `2` over
`RatFunc (ZMod 2)`, which has characteristic `2`. -/
theorem even_finrank_ratFuncCharTwoCounterexample :
    Even (Module.finrank (RatFunc (ZMod 2)) (RatFunc (ZMod 2) × RatFunc (ZMod 2))) ∧
      ringChar (RatFunc (ZMod 2)) = 2 := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · simp [Module.finrank_prod]
  · exact ringChar.eq_iff.mpr (inferInstance : CharP (RatFunc (ZMod 2)) 2)

private theorem ratFunc_sq_ne_X (z : RatFunc (ZMod 2)) : z ^ 2 ≠ RatFunc.X := by
  intro hsq
  have hz : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) z.num /
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) z.denom = z := RatFunc.num_div_denom z
  have hden0 : (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) z.denom) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (RatFunc.denom_ne_zero z))
  have halg : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (z.num ^ 2) =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Polynomial.X * z.denom ^ 2) := by
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [← hz, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hsq
    linear_combination hsq
  have hpoly : z.num ^ 2 = Polynomial.X * z.denom ^ 2 :=
    IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) halg
  have hnum0 : z.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hpoly
    exact absurd hpoly.symm
      (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 (RatFunc.denom_ne_zero z)))
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow,
    Polynomial.natDegree_X_mul (pow_ne_zero 2 (RatFunc.denom_ne_zero z)),
    Polynomial.natDegree_pow] at hdeg
  omega

/-- `Q(x, y) = x ^ 2 + X * y ^ 2` on `RatFunc (ZMod 2) × RatFunc (ZMod 2)` is nonsingular. -/
theorem isNonsingular_ratFuncCharTwoCounterexampleForm :
    IsNonsingularQuadraticForm ratFuncCharTwoCounterexampleForm := by
  intro w hQw _
  change w.1 ^ 2 + RatFunc.X * w.2 ^ 2 = 0 at hQw
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  have hw2 : w.2 = 0 := by
    by_contra hy
    have hsq : (w.1 / w.2) ^ 2 = RatFunc.X := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
      linear_combination hQw - (RatFunc.X * w.2 ^ 2) * h2
    exact ratFunc_sq_ne_X (w.1 / w.2) hsq
  have hw1 : w.1 = 0 := by
    rw [hw2, zero_pow two_ne_zero, mul_zero, add_zero, sq_eq_zero_iff] at hQw
    exact hQw
  exact Prod.ext hw1 hw2

/-- The polar bilinear form of `Q(x, y) = x ^ 2 + X * y ^ 2` on
`RatFunc (ZMod 2) × RatFunc (ZMod 2)` is degenerate. -/
theorem not_polar_nondegenerate_ratFuncCharTwoCounterexampleForm :
    ¬ (QuadraticMap.polarBilin ratFuncCharTwoCounterexampleForm).Nondegenerate := by
  intro hnd
  have h1 : ((1, 0) : RatFunc (ZMod 2) × RatFunc (ZMod 2)) = 0 := by
    apply hnd.1 (1, 0); intro y
    change ((1 + y.1) ^ 2 + RatFunc.X * (0 + y.2) ^ 2) -
      (1 ^ 2 + RatFunc.X * 0 ^ 2) - (y.1 ^ 2 + RatFunc.X * y.2 ^ 2) = 0
    have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    linear_combination y.1 * h2
  exact one_ne_zero (congrArg Prod.fst h1)

end NonsingularQuadraticForms

/-! ### 3. The Elliptic Trace-Norm Quadratic Form (Lemma 2.3) -/

section EllipticTraceNormForm

private theorem algebraMap_norm_eq_mul_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * x ^ Fintype.card F := by
  let _ := Fintype.ofFinite E
  rw [FiniteField.algebraMap_norm_eq_prod_pow F E x, hEF, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.card_eq_fintype_card,
    pow_zero, pow_one, pow_one, one_mul]

private theorem algebraMap_trace_eq_add_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F := by
  let _ := Fintype.ofFinite E
  rw [FiniteField.algebraMap_trace_eq_sum_pow F E x, hEF, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.card_eq_fintype_card,
    pow_zero, pow_one, pow_one, zero_add]

private theorem pow_card_pow_card_eq_self {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    (x ^ Fintype.card F) ^ Fintype.card F = x := by
  let _ := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hEF]
  rw [← pow_mul, ← _root_.sq, ← hcard, FiniteField.pow_card]

private theorem add_pow_card_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x y : E) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  let _ := Fintype.ofFinite E; exact map_add (FiniteField.frobeniusAlgHom F E) x y

private theorem norm_polar_eq_trace_mul_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x y : E) :
    Algebra.norm F (x + y) - Algebra.norm F x - Algebra.norm F y =
      Algebra.trace F E (x * y ^ Fintype.card F) := by
  apply (algebraMap F E).injective
  rw [map_sub, map_sub, algebraMap_norm_eq_mul_pow hEF, algebraMap_norm_eq_mul_pow hEF,
    algebraMap_norm_eq_mul_pow hEF, algebraMap_trace_eq_add_pow hEF, add_pow_card_eq,
    mul_pow, pow_card_pow_card_eq_self hEF]; ring

/-- The trace-norm elliptic quadratic form `Q(x) = Tr_{F/K}(N_{E/F}(x))` on a quadratic extension
`E / F` over a finite field `K`. -/
noncomputable def ellipticTraceNormForm (K F E : Type*) [Field K] [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) : QuadraticForm K E where
  toFun x := Algebra.trace K F (Algebra.norm F x)
  toFun_smul a x := by
    have hsmul : a • x = algebraMap F E (algebraMap K F a) * x := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K F E a]
    rw [hsmul, map_mul, Algebra.norm_algebraMap, hEF, _root_.sq, ← map_mul,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  exists_companion' := by
    let B : E →ₗ[K] E →ₗ[K] K :=
      { toFun := fun x ↦
          { toFun := fun y ↦ Algebra.trace K E (x * y ^ Fintype.card F)
            map_add' := fun y₁ y₂ ↦ by rw [add_pow_card_eq, mul_add, map_add]
            map_smul' := fun c y ↦ by
              have hcy : c • y = algebraMap F E (algebraMap K F c) * y := by
                rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K F E c]
              have hcpow : (algebraMap F E (algebraMap K F c)) ^ Fintype.card F =
                  algebraMap F E (algebraMap K F c) := by rw [← map_pow, FiniteField.pow_card]
              rw [hcy, mul_pow, hcpow, ← mul_assoc, mul_comm x, mul_assoc,
                ← IsScalarTower.algebraMap_apply K F E c, ← Algebra.smul_def,
                map_smul, RingHom.id_apply] }
        map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul, map_add]
        map_smul' := fun c x ↦ by ext y; simp [map_smul] }
    refine ⟨B, fun x y ↦ ?_⟩
    change Algebra.trace K F (Algebra.norm F (x + y)) =
      Algebra.trace K F (Algebra.norm F x) + Algebra.trace K F (Algebra.norm F y) +
        Algebra.trace K E (x * y ^ Fintype.card F)
    have htr := congrArg (Algebra.trace K F) (norm_polar_eq_trace_mul_pow hEF x y)
    rw [map_sub, map_sub, Algebra.trace_trace (R := K) (S := F) (T := E)] at htr
    linear_combination htr

/-- Definitional formula for `ellipticTraceNormForm`. -/
theorem ellipticTraceNormForm_def (K F E : Type*) [Field K] [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) (x : E) :
    ellipticTraceNormForm K F E hEF x = Algebra.trace K F (Algebra.norm F x) := by rfl

/-- Frobenius-power norm identity: `algebraMap F E (Algebra.norm F x) = x ^ (q ^ m + 1)`. -/
theorem algebraMap_norm_eq_pow_card_pow_add_one {K F E : Type*} [Field K] [Fintype K]
    [Field F] [Finite F] [Field E] [Finite E] [Algebra K F] [Algebra F E]
    (hEF : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x ^ (Fintype.card K ^ Module.finrank K F + 1) := by
  let _ := Fintype.ofFinite F
  have hF : Fintype.card F = Fintype.card K ^ Module.finrank K F := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := F)]
  rw [algebraMap_norm_eq_mul_pow hEF, hF, pow_add, pow_one, mul_comm]

/-- Polar form formula for `ellipticTraceNormForm`: `polar Q x y = Tr_{E/K}(x * y ^ |F|)`. -/
theorem polar_ellipticTraceNormForm (K F E : Type*) [Field K] [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) (x y : E) :
    QuadraticMap.polar (ellipticTraceNormForm K F E hEF) x y =
      Algebra.trace K E (x * y ^ Fintype.card F) := by
  rw [QuadraticMap.polar, ellipticTraceNormForm_def, ellipticTraceNormForm_def,
    ellipticTraceNormForm_def, ← map_sub, ← map_sub, norm_polar_eq_trace_mul_pow hEF,
    Algebra.trace_trace (R := K) (S := F) (T := E)]

/-- Lemma 2.3 (part 1): `ellipticTraceNormForm K F E hEF` is nonsingular in both
odd and even characteristic. -/
theorem isNonsingular_ellipticTraceNormForm (K F E : Type*) [Field K]
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra K F] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] (hEF : Module.finrank F E = 2) :
    IsNonsingularQuadraticForm (ellipticTraceNormForm K F E hEF) := by
  intro w _ hpol; by_contra hw0
  obtain ⟨u, hu⟩ := FiniteField.trace_surjective (K := K) (L := E) (1 : K)
  have hfrob_bij : Function.Bijective (FiniteField.frobeniusAlgHom F E) :=
    (Finite.injective_iff_bijective).mp (FiniteField.frobeniusAlgHom F E).injective
  obtain ⟨y, hy⟩ := hfrob_bij.2 (w⁻¹ * u)
  have hypow : y ^ Fintype.card F = w⁻¹ * u := hy; have h0 := hpol y
  rw [polar_ellipticTraceNormForm, hypow, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul, hu] at h0
  exact one_ne_zero h0

/-- Lemma 2.3 (part 2): the nonzero zero-locus of `ellipticTraceNormForm` in `E`
has cardinality `(q ^ m + 1) * (q ^ (m - 1) - 1)`. -/
theorem card_zeros_ellipticTraceNormForm (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) :
    (Finset.univ.filter fun x : E ↦ x ≠ 0 ∧ ellipticTraceNormForm K F E hEF x = 0).card =
      (Fintype.card K ^ Module.finrank K F + 1) *
        (Fintype.card K ^ (Module.finrank K F - 1) - 1) := by
  classical
  let q := Fintype.card K; let m := Module.finrank K F
  let X : Finset E := Finset.univ.filter fun x : E ↦ x ≠ 0 ∧ ellipticTraceNormForm K F E hEF x = 0
  let Z : Finset F := Finset.univ.filter fun c : F ↦ c ≠ 0 ∧ Algebra.trace K F c = 0
  have hmaps : ∀ x ∈ X, Algebra.norm F x ∈ Z := by
    intro x hx; rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_, hx.2.2⟩
    rw [ne_eq, Algebra.norm_eq_zero_iff]; exact hx.2.1
  have hZ_card : Z.card = q ^ (m - 1) - 1 := by
    have hker : (Finset.univ.filter fun c : F ↦ Algebra.trace K F c = 0).card = q ^ (m - 1) := by
      have h1 : (Finset.univ.filter fun c : F ↦ Algebra.trace K F c = 0).card =
          Nat.card (LinearMap.ker (Algebra.trace K F)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c; simp
      rw [h1, FiniteField.natCard_ker_trace, Nat.card_eq_fintype_card]
    have hZ_eq : Z = (Finset.univ.filter fun c : F ↦ Algebra.trace K F c = 0).erase 0 := by
      ext c; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    rw [hZ_eq, Finset.card_erase_of_mem (by simp), hker]
  have hfib : ∀ c ∈ Z, (X.filter fun x ↦ Algebra.norm F x = c).card = q ^ m + 1 := by
    intro c hc; rw [Finset.mem_filter] at hc
    have hfeq : (X.filter fun x ↦ Algebra.norm F x = c).card =
        Nat.card {x : E // Algebra.norm F x = c} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun x _ ↦ x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ h)
        (fun x hx ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun hx0 ↦ hc.2.1 (by simp [← (Finset.mem_filter.mp hx).2, hx0]),
           by rw [ellipticTraceNormForm_def, (Finset.mem_filter.mp hx).2, hc.2.2]⟩,
          (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [hfeq, FiniteField.natCard_norm_fiber_of_ne_zero hc.2.1]
    have hcardE : Nat.card E = (q ^ m) ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hEF,
        Module.natCard_eq_pow_finrank (K := K) (V := F), Nat.card_eq_fintype_card]
    have hcardF : Nat.card F = q ^ m := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := F), Nat.card_eq_fintype_card]
    rw [hcardE, hcardF]
    have hqm : 1 < q ^ m := Nat.one_lt_pow Module.finrank_pos.ne' Fintype.one_lt_card
    have hfac : (q ^ m) ^ 2 - 1 = (q ^ m + 1) * (q ^ m - 1) := by
      zify [show 1 ≤ q ^ m by omega, show 1 ≤ (q ^ m) ^ 2 by nlinarith]; ring
    rw [hfac, Nat.mul_div_cancel _ (by omega)]
  rw [Finset.card_eq_sum_card_fiberwise (f := Algebra.norm F) (t := Z) hmaps,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hZ_card, mul_comm]

end EllipticTraceNormForm

end Papers.arxiv_2407_15632
