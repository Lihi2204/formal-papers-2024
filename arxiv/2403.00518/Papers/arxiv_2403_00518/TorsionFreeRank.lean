module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2403_00518.MultiAdditive

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Torsion-Free Rank and the Translate Variety Characterization of Polynomials

This module formalizes the translate-variety characterization of normal polynomials among
generalized polynomials and Székelyhidi's theorem relating finiteness of the torsion-free rank of a
commutative group to the coincidence of generalized polynomials and normal polynomials, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.torsionFreeRank`,
  `Papers.arxiv_2403_00518.torsionFreeRank_def`,
  `Papers.arxiv_2403_00518.torsionFreeRank_lt_aleph0_iff_finiteDimensional`:
  cardinal-valued torsion-free rank `Module.rank ℚ (ℚ ⊗[ℤ] G)` and its equivalence with
  finite-dimensionality of `ℚ ⊗[ℤ] G` over `ℚ`.
- `Papers.arxiv_2403_00518.translateVariety`,
  `Papers.arxiv_2403_00518.translateVariety_def`,
  `Papers.arxiv_2403_00518.IsNormalPoly.finiteDimensional_translateVariety`,
  `Papers.arxiv_2403_00518.IsGenPoly.isNormalPoly_of_finiteDimensional_translateVariety`,
  `Papers.arxiv_2403_00518.isNormalPoly_iff_finiteDimensional_translateVariety`,
  `Papers.arxiv_2403_00518.isNormalPoly_iff_finiteDimensional_translateVariety_complex`:
  the linear span of translates of a function and the characterization that a generalized
  polynomial is a normal polynomial if and only if its variety is finite-dimensional.
- `Papers.arxiv_2403_00518.IsGenPoly.isNormalPoly_of_torsionFreeRank_lt_aleph0`,
  `Papers.arxiv_2403_00518.exists_isQuadraticFun_not_isNormalPoly_of_aleph0_le_torsionFreeRank`,
  `Papers.arxiv_2403_00518.torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly`,
  `Papers.arxiv_2403_00518.torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly_complex`:
  Székelyhidi's criterion that the torsion-free rank of a commutative group is finite if and only
  if every generalized polynomial on the group is a normal polynomial.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 384–390):
- Variety characterization (`main.tex:384`):
  `translateVariety`, `isNormalPoly_iff_finiteDimensional_translateVariety`,
  `isNormalPoly_iff_finiteDimensional_translateVariety_complex`.
- Theorem 3 (`\label{thm_torsion}`, `main.tex:387–389`):
  `torsionFreeRank`, `torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly`,
  `torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly_complex`.

## Formalization Notes

None in the scope of this module (`main.tex:384–390`).
-/

public section

open scoped Cardinal TensorProduct

namespace Papers.arxiv_2403_00518

/-! ### 1. Torsion-free rank of an additive commutative group -/

/-- The torsion-free rank of an additive commutative group `G`, defined as the cardinal-valued
`ℚ`-vector space dimension `Module.rank ℚ (ℚ ⊗[ℤ] G)`. Using `Cardinal` avoids the totalization
of infinite rank to `0` that occurs with `ℕ`-valued `Module.finrank`. -/
noncomputable def torsionFreeRank (G : Type*) [AddCommGroup G] : Cardinal :=
  Module.rank ℚ (ℚ ⊗[ℤ] G)

theorem torsionFreeRank_def (G : Type*) [AddCommGroup G] :
    torsionFreeRank G = Module.rank ℚ (ℚ ⊗[ℤ] G) := by
  rfl

/-- The torsion-free rank of `G` is finite (`< ℵ₀`) if and only if `ℚ ⊗[ℤ] G` is
finite-dimensional over `ℚ`. -/
theorem torsionFreeRank_lt_aleph0_iff_finiteDimensional {G : Type*} [AddCommGroup G] :
    torsionFreeRank G < Cardinal.aleph0 ↔ FiniteDimensional ℚ (ℚ ⊗[ℤ] G) := by
  rw [torsionFreeRank_def, Module.rank_lt_aleph0_iff]

/-! ### 2. Translate variety of a function and characterization of normal polynomials -/

/-- The variety (translate space) of a function `p : G → K`, defined as the `K`-linear span of all
translates `x ↦ p (x + y)` in `G → K`. -/
def translateVariety (K : Type*) {G : Type*} [AddCommGroup G] [Field K] (p : G → K) :
    Submodule K (G → K) :=
  Submodule.span K (Set.range fun y : G ↦ fun x : G ↦ p (x + y))

theorem translateVariety_def (K : Type*) {G : Type*} [AddCommGroup G] [Field K] (p : G → K) :
    translateVariety K p = Submodule.span K (Set.range fun y : G ↦ fun x : G ↦ p (x + y)) := by
  rfl

theorem translate_mem_translateVariety {G K : Type*} [AddCommGroup G] [Field K] (p : G → K)
    (y : G) : (fun x : G ↦ p (x + y)) ∈ translateVariety K p := by
  rw [translateVariety_def]
  exact Submodule.subset_span ⟨y, rfl⟩

theorem self_mem_translateVariety {G K : Type*} [AddCommGroup G] [Field K] (p : G → K) :
    p ∈ translateVariety K p := by
  simpa using translate_mem_translateVariety (K := K) p 0

private theorem translateVariety_add_le {G K : Type*} [AddCommGroup G] [Field K] (p q : G → K) :
    translateVariety K (p + q) ≤ translateVariety K p ⊔ translateVariety K q := by
  rw [translateVariety_def, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  dsimp only
  have hmem : (fun x : G ↦ (p + q) (x + y)) =
      (fun x : G ↦ p (x + y)) + (fun x : G ↦ q (x + y)) := rfl
  rw [hmem]
  exact Submodule.add_mem_sup (translate_mem_translateVariety p y)
    (translate_mem_translateVariety q y)

private theorem translateVariety_sub_le {G K : Type*} [AddCommGroup G] [Field K] (p q : G → K) :
    translateVariety K (p - q) ≤ translateVariety K p ⊔ translateVariety K q := by
  rw [translateVariety_def, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  dsimp only
  have hmem : (fun x : G ↦ (p - q) (x + y)) =
      (fun x : G ↦ p (x + y)) - (fun x : G ↦ q (x + y)) := rfl
  rw [hmem, sub_eq_add_neg]
  exact Submodule.add_mem_sup (translate_mem_translateVariety p y)
    (Submodule.neg_mem _ (translate_mem_translateVariety q y))

private theorem translateVariety_const_le {G K : Type*} [AddCommGroup G] [Field K] (c : K) :
    translateVariety K (fun _ : G ↦ c) ≤ Submodule.span K {fun _ : G ↦ (1 : K)} := by
  rw [translateVariety_def, Submodule.span_le]
  rintro _ ⟨_, rfl⟩
  dsimp only
  have hc : (fun _ : G ↦ c) = c • (fun _ : G ↦ (1 : K)) := by ext; simp
  rw [hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

private def mulByLinearMap {G K : Type*} [Field K] (a : G → K) : (G → K) →ₗ[K] (G → K) where
  toFun f x := a x * f x
  map_add' f g := by ext x; exact mul_add (a x) (f x) (g x)
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem translateVariety_mul_addMonoidHom_le {G K : Type*} [AddCommGroup G] [Field K]
    (p : G → K) (a : G →+ K) :
    translateVariety K (fun x : G ↦ p x * a x) ≤
      (translateVariety K p).map (mulByLinearMap a) ⊔ translateVariety K p := by
  rw [translateVariety_def, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  dsimp only
  have heq : (fun x : G ↦ p (x + y) * a (x + y)) =
      mulByLinearMap a (fun x : G ↦ p (x + y)) + a y • (fun x : G ↦ p (x + y)) := by
    ext x
    simp only [Pi.add_apply, mulByLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, map_add]
    ring
  rw [heq]
  exact Submodule.add_mem_sup
    (Submodule.mem_map_of_mem (translate_mem_translateVariety p y))
    (Submodule.smul_mem _ (a y) (translate_mem_translateVariety p y))

/-- Every normal polynomial `p : G → K` has a finite-dimensional translate variety over `K`. -/
theorem IsNormalPoly.finiteDimensional_translateVariety {G K : Type*} [AddCommGroup G] [Field K]
    {p : G → K} (hp : IsNormalPoly p) : FiniteDimensional K (translateVariety K p) := by
  rcases hp with ⟨n, P, a, hp_eq⟩
  have hp' : p = fun x ↦ MvPolynomial.eval (fun i ↦ a i x) P := funext hp_eq
  rw [hp']
  refine MvPolynomial.induction_on
    (motive := fun Q ↦
      FiniteDimensional K (translateVariety K fun x ↦ MvPolynomial.eval (fun i ↦ a i x) Q))
    P ?_ ?_ ?_
  · intro c
    have h1 : FiniteDimensional K (Submodule.span K ({fun _ : G ↦ (1 : K)} : Set (G → K))) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton _)
    have hle : translateVariety K (fun x : G ↦ MvPolynomial.eval (fun i ↦ a i x) (MvPolynomial.C c))
        ≤ Submodule.span K {fun _ : G ↦ (1 : K)} := by
      simpa [MvPolynomial.eval_C] using translateVariety_const_le (G := G) c
    exact Submodule.finiteDimensional_of_le hle
  · intro Q R hQ hR
    have hadd : (fun x : G ↦ MvPolynomial.eval (fun i ↦ a i x) (Q + R)) =
        (fun x : G ↦ MvPolynomial.eval (fun i ↦ a i x) Q) +
          (fun x : G ↦ MvPolynomial.eval (fun i ↦ a i x) R) :=
      funext fun _ ↦ map_add _ _ _
    rw [hadd]
    exact Submodule.finiteDimensional_of_le (translateVariety_add_le _ _)
  · intro Q i hQ
    have hle : translateVariety K
          (fun x : G ↦ MvPolynomial.eval (fun i ↦ a i x) (Q * MvPolynomial.X i)) ≤
        (translateVariety K (fun x : G ↦ MvPolynomial.eval (fun j ↦ a j x) Q)).map
            (mulByLinearMap (a i)) ⊔
          translateVariety K (fun x : G ↦ MvPolynomial.eval (fun j ↦ a j x) Q) := by
      simpa [map_mul, MvPolynomial.eval_X] using translateVariety_mul_addMonoidHom_le
        (fun x : G ↦ MvPolynomial.eval (fun j ↦ a j x) Q) (a i)
    exact Submodule.finiteDimensional_of_le hle

private theorem iterDiffOp_mem_translateVariety {G K : Type*} [AddCommGroup G] [Field K]
    {m : ℕ} (y : Fin m → G) (p : G → K) :
    iterDiffOp y p ∈ translateVariety K p := by
  have heq : iterDiffOp y p =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((-1 : ℤ) ^ (m - s.card) : K) • (fun x : G ↦ p (x + ∑ i ∈ s, y i)) := by
    ext x
    rw [iterDiffOp_eq_sum_powerset, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [heq]
  exact Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (translate_mem_translateVariety p (∑ i ∈ s, y i))

private theorem exists_finsupp_coord_eq_sum_eval {G K : Type*} [Field K]
    {W : Submodule K (G → K)} [FiniteDimensional K W] {d : ℕ} (b : Module.Basis (Fin d) K W)
    (j : Fin d) :
    ∃ c : G →₀ K, ∀ f : W, b.repr f j = ∑ g ∈ c.support, c g * f.1 g := by
  let ev : G → Module.Dual K W := fun g ↦
    { toFun := fun f ↦ f.1 g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E : Submodule K (Module.Dual K W) := Submodule.span K (Set.range ev)
  have hE : E = ⊤ := by
    by_contra hne
    have hlt : E < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨Φ, hΦ_ne, hE_ker⟩ := Submodule.exists_le_ker_of_lt_top E hlt
    let v : W := (Module.evalEquiv K W).symm Φ
    have hv_zero : v = 0 := by
      apply Subtype.ext
      ext g
      have hmem : ev g ∈ E := Submodule.subset_span ⟨g, rfl⟩
      have hker : Φ (ev g) = 0 := hE_ker hmem
      have heval : Φ (ev g) = v.1 g := by
        have h1 : Module.evalEquiv K W v = Φ := (Module.evalEquiv K W).apply_symm_apply Φ
        rw [← h1]
        rfl
      exact heval.symm.trans hker
    apply hΦ_ne
    have h1 : Module.evalEquiv K W v = Φ := (Module.evalEquiv K W).apply_symm_apply Φ
    rw [← h1, hv_zero, map_zero]
  have hcoord : b.coord j ∈ E := by rw [hE]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hcoord
  obtain ⟨c, hc⟩ := hcoord
  refine ⟨c, fun f ↦ ?_⟩
  have hval : (c.sum fun g a ↦ a • ev g) f = b.coord j f := congr_arg (fun φ ↦ φ f) hc
  rw [← Module.Basis.coord_apply, ← hval]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ev,
    LinearMap.coe_mk, AddHom.coe_mk]

private theorem isMultiAdditive_eq_sum_prod_of_slices_mem {G K : Type*} [AddCommGroup G] [Field K]
    {W : Submodule K (G → K)} [FiniteDimensional K W] {d : ℕ} (b : Module.Basis (Fin d) K W) :
    ∀ {k : ℕ} {A : (Fin k → G) → K}, IsMultiAdditive k A →
      (∀ (i : Fin k) (v : Fin k → G), (fun x : G ↦ A (Function.update v i x)) ∈ W) →
      ∃ coeff : (Fin k → Fin d) → K,
        ∀ v : Fin k → G, A v = ∑ ι : Fin k → Fin d, coeff ι * ∏ r : Fin k, (b (ι r)).1 (v r)
  | 0, A, _, _ => by
    refine ⟨fun _ ↦ A Fin.elim0, fun v ↦ ?_⟩
    have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
    subst hv
    simp [Finset.univ_unique]
  | k + 1, A, hA, hmem => by
    have hslice_mem : ∀ w : Fin k → G, (fun x : G ↦ A (Fin.cons x w)) ∈ W := by
      intro w
      have hupd : (fun x : G ↦ A (Fin.cons x w)) =
          (fun x : G ↦ A (Function.update (Fin.cons 0 w) 0 x)) := by
        ext x; congr 1; ext i; refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp
      rw [hupd]
      exact hmem 0 (Fin.cons 0 w)
    let slice : (Fin k → G) → W := fun w ↦ ⟨fun x ↦ A (Fin.cons x w), hslice_mem w⟩
    have hdual : ∀ j : Fin d, ∃ c : G →₀ K, ∀ f : W, b.repr f j = ∑ g ∈ c.support, c g * f.1 g :=
      fun j ↦ exists_finsupp_coord_eq_sum_eval b j
    choose c hc using hdual
    have hC_ih : ∀ j : Fin d, ∃ coeff_j : (Fin k → Fin d) → K,
        ∀ w : Fin k → G, b.repr (slice w) j =
          ∑ τ : Fin k → Fin d, coeff_j τ * ∏ r : Fin k, (b (τ r)).1 (w r) := by
      intro j
      let C : (Fin k → G) → K := fun w ↦ b.repr (slice w) j
      have hC_eq : ∀ w : Fin k → G, C w = ∑ g ∈ (c j).support, c j g * A (Fin.cons g w) :=
        fun w ↦ hc j (slice w)
      have hC_add : IsMultiAdditive k C := by
        intro w r u₁ u₂
        rw [hC_eq, hC_eq, hC_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hcons : ∀ z : G, (Fin.cons g (Function.update w r z) : Fin (k + 1) → G) =
            Function.update (Fin.cons g w : Fin (k + 1) → G) r.succ z := by
          intro z; ext i
          refine Fin.cases ?_ (fun l ↦ ?_) i
          · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · by_cases hl : l = r
            · subst hl; simp
            · simp [Function.update_of_ne hl, Function.update_of_ne (Fin.succ_injective _ |>.ne hl)]
        rw [hcons (u₁ + u₂), hcons u₁, hcons u₂, hA (Fin.cons g w) r.succ u₁ u₂, mul_add]
      have hC_mem : ∀ (r : Fin k) (w : Fin k → G), (fun x : G ↦ C (Function.update w r x)) ∈ W := by
        intro r w
        have hfun : (fun x : G ↦ C (Function.update w r x)) =
            ∑ g ∈ (c j).support, c j g •
              (fun x : G ↦ A (Function.update (Fin.cons g w : Fin (k + 1) → G) r.succ x)) := by
          ext x
          rw [hC_eq, Finset.sum_apply]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hcons : (Fin.cons g (Function.update w r x) : Fin (k + 1) → G) =
              Function.update (Fin.cons g w : Fin (k + 1) → G) r.succ x := by
            ext i
            refine Fin.cases ?_ (fun l ↦ ?_) i
            · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
            · by_cases hl : l = r
              · subst hl; simp
              · simp [Function.update_of_ne hl,
                  Function.update_of_ne (Fin.succ_injective _ |>.ne hl)]
          rw [hcons]; rfl
        rw [hfun]
        exact Submodule.sum_mem _ fun g _ ↦
          Submodule.smul_mem _ (c j g) (hmem r.succ (Fin.cons g w))
      exact isMultiAdditive_eq_sum_prod_of_slices_mem b hC_add hC_mem
    choose coeff_j hcoeff_j using hC_ih
    refine ⟨fun ι ↦ coeff_j (ι 0) (Fin.tail ι), fun v ↦ ?_⟩
    have hv_cons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    have hrepr : slice (Fin.tail v) = ∑ j : Fin d, b.repr (slice (Fin.tail v)) j • b j :=
      (b.sum_repr (slice (Fin.tail v))).symm
    have hAv : A v = ∑ j : Fin d, b.repr (slice (Fin.tail v)) j * (b j).1 (v 0) := by
      have h1 : (slice (Fin.tail v)).1 (v 0) = A v := by
        change A (Fin.cons (v 0) (Fin.tail v)) = A v
        rw [hv_cons]
      conv_lhs => rw [← h1, hrepr]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hAv]
    simp_rw [hcoeff_j, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let e : Fin d × (Fin k → Fin d) ≃ (Fin (k + 1) → Fin d) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ι ↦ (ι 0, Fin.tail ι)
        left_inv := fun ⟨j, τ⟩ ↦ by
          apply Prod.ext
          · simp
          · ext r; simp [Fin.tail]
        right_inv := fun ι ↦ Fin.cons_self_tail ι }
    refine Fintype.sum_equiv e _ _ fun ⟨j, τ⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ,
      Fin.tail]
    ring

private theorem isNormalPoly_diag_of_slices_mem_add {G K : Type*} [AddCommGroup G] [Field K]
    {W : Submodule K (G → K)} [FiniteDimensional K W] {k : ℕ} {A : (Fin k → G) → K}
    (hA : IsMultiAdditive k A)
    (hmem : ∀ (i : Fin k) (v : Fin k → G), (fun x : G ↦ A (Function.update v i x)) ∈ W) :
    IsNormalPoly (diag A) := by
  let W_add : Submodule K (G → K) :=
    { carrier := {g : G → K | g ∈ W ∧ ∀ x y : G, g (x + y) = g x + g y}
      zero_mem' := ⟨W.zero_mem, fun _ _ ↦ (add_zero 0).symm⟩
      add_mem' := fun {f g} hf hg ↦ ⟨W.add_mem hf.1 hg.1, fun x y ↦ by
        simp only [Pi.add_apply, hf.2 x y, hg.2 x y]; ring⟩
      smul_mem' := fun c {f} hf ↦ ⟨W.smul_mem c hf.1, fun x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hf.2 x y, mul_add]⟩ }
  have hle : W_add ≤ W := fun _ hg ↦ hg.1
  have : FiniteDimensional K W_add := Submodule.finiteDimensional_of_le hle
  let d : ℕ := Module.finrank K W_add
  let b : Module.Basis (Fin d) K W_add := Module.finBasis K W_add
  have hmem_add : ∀ (i : Fin k) (v : Fin k → G),
      (fun x : G ↦ A (Function.update v i x)) ∈ W_add :=
    fun i v ↦ ⟨hmem i v, fun x y ↦ hA v i x y⟩
  obtain ⟨coeff, hcoeff⟩ := isMultiAdditive_eq_sum_prod_of_slices_mem b hA hmem_add
  let a : Fin d → (G →+ K) := fun j ↦
    { toFun := (b j).1
      map_zero' := add_left_cancel (a := (b j).1 0)
        (by rw [← (b j).2.2 0 0, add_zero, add_zero])
      map_add' := (b j).2.2 }
  let P : MvPolynomial (Fin d) K :=
    ∑ ι : Fin k → Fin d, MvPolynomial.C (coeff ι) * ∏ r : Fin k, MvPolynomial.X (ι r)
  refine ⟨d, P, a, fun x ↦ ?_⟩
  rw [diag_apply, hcoeff (fun _ ↦ x)]
  simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, a,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]

private theorem isGenPolyAtMost_isNormalPoly_of_finiteDimensional_translateVariety {G K : Type*}
    [AddCommGroup G] [Field K] [CharZero K] :
    ∀ {n : ℕ} {p : G → K}, IsGenPolyAtMost n p → FiniteDimensional K (translateVariety K p) →
      IsNormalPoly p
  | 0, p, hp, _ => by
    rcases hp with ⟨f, hf, rfl⟩
    have hf0 : IsGenMonomial 0 (f 0) := hf 0
    obtain ⟨c, hc⟩ := isGenMonomial_zero_iff.mp hf0
    have hsum : (∑ k : Fin 1, f k) = fun _ ↦ c := by
      ext x; simp [hc x]
    rw [hsum]
    exact IsNormalPoly.const c
  | m + 1, p, hp, hfin => by
    rcases hp with ⟨f, hf, hp_eq⟩
    obtain ⟨A, hS, hA, hf_last⟩ := hf (Fin.last (m + 1))
    let p_lo : G → K := ∑ k : Fin (m + 1), f k.castSucc
    have hp_split : p = p_lo + diag A := by
      rw [hp_eq, Fin.sum_univ_castSucc, hf_last]
    have hp_lo_deg : IsGenPolyAtMost m p_lo := ⟨fun k ↦ f k.castSucc, fun k ↦ hf k.castSucc, rfl⟩
    let W : Submodule K (G → K) :=
      translateVariety K p ⊔ Submodule.span K {fun _ : G ↦ (1 : K)}
    have h1_fin : FiniteDimensional K (Submodule.span K ({fun _ : G ↦ (1 : K)} : Set (G → K))) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton _)
    have hW_fin : FiniteDimensional K W := inferInstance
    have hslice_W : ∀ (i : Fin (m + 1)) (v : Fin (m + 1) → G),
        (fun x : G ↦ A (Function.update v i x)) ∈ W := by
      intro i v
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
      let y : Fin m → G := Fin.tail (v ∘ σ)
      have hsymm_eq : ∀ x : G, A (Function.update v i x) = A (Fin.cons x y) := by
        intro x
        rw [← hS σ (Function.update v i x)]
        congr 1; ext j
        refine Fin.cases ?_ (fun r ↦ ?_) j
        · simp [Function.comp_apply, σ]
        · have hne : σ r.succ ≠ i := by
            intro h
            have h0 : σ r.succ = σ 0 := by simp [σ, h]
            exact Fin.succ_ne_zero r (σ.injective h0)
          simp [Function.comp_apply, Function.update_of_ne hne, y, Fin.tail]
      have hfac : ((m + 1).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (m + 1)).ne'
      have hiter_eq : ∀ x : G,
          ((m + 1).factorial : K) * A (Fin.cons x y) = iterDiffOp y p x - iterDiffOp y p 0 := by
        intro x
        have hstep : iterDiffOp (Fin.cons x y) p 0 = iterDiffOp y p x - iterDiffOp y p 0 := by
          rw [iterDiffOp_succ, diffOp_apply, Fin.cons_zero, Fin.tail_cons, zero_add]
        have hadd : iterDiffOp (Fin.cons x y) p 0 =
            iterDiffOp (Fin.cons x y) p_lo 0 + iterDiffOp (Fin.cons x y) (diag A) 0 := by
          have hpair : p = fun z ↦ ∑ j : Fin 2, (![p_lo, diag A] j) z := by
            ext z; rw [hp_split]; simp [Fin.sum_univ_two]
          rw [hpair, iterDiffOp_sum, Fin.sum_univ_two]
          rfl
        have hlo0 : iterDiffOp (Fin.cons x y) p_lo 0 = 0 :=
          hp_lo_deg.iterDiffOp_eq_zero_of_gt (Nat.lt_succ_self m) (Fin.cons x y) 0
        have hhi : iterDiffOp (Fin.cons x y) (diag A) 0 =
            ((m + 1).factorial : K) * A (Fin.cons x y) := by
          rw [iterDiffOp_diag_eq_factorial_smul hS hA, nsmul_eq_mul]
          rfl
        rw [← hstep, hadd, hlo0, zero_add, hhi]
      have hfun_eq : (fun x : G ↦ A (Function.update v i x)) =
          ((m + 1).factorial : K)⁻¹ •
            (iterDiffOp y p - iterDiffOp y p 0 • (fun _ : G ↦ (1 : K))) := by
        ext x
        rw [hsymm_eq x]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
        rw [← hiter_eq x, inv_mul_cancel_left₀ hfac]
      rw [hfun_eq]
      exact Submodule.smul_mem _ _ <| Submodule.sub_mem _
        (Submodule.mem_sup_left (iterDiffOp_mem_translateVariety y p))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    have hdiag_norm : IsNormalPoly (diag A) :=
      isNormalPoly_diag_of_slices_mem_add hA hslice_W
    have hdiag_fin : FiniteDimensional K (translateVariety K (diag A)) :=
      hdiag_norm.finiteDimensional_translateVariety
    have hp_lo_eq : p_lo = p - diag A := eq_sub_of_add_eq hp_split.symm
    have hp_lo_fin : FiniteDimensional K (translateVariety K p_lo) := by
      rw [hp_lo_eq]
      exact Submodule.finiteDimensional_of_le (translateVariety_sub_le p (diag A))
    have hp_lo_norm : IsNormalPoly p_lo :=
      isGenPolyAtMost_isNormalPoly_of_finiteDimensional_translateVariety hp_lo_deg hp_lo_fin
    rw [hp_split]
    exact hp_lo_norm.add hdiag_norm

/-- A generalized polynomial `p : G → K` over a characteristic-zero field `K` whose translate
variety is finite-dimensional is a normal polynomial. -/
theorem IsGenPoly.isNormalPoly_of_finiteDimensional_translateVariety {G K : Type*}
    [AddCommGroup G] [Field K] [CharZero K] {p : G → K} (hp : IsGenPoly p)
    (hfin : FiniteDimensional K (translateVariety K p)) : IsNormalPoly p := by
  obtain ⟨n, hpn⟩ := hp
  exact isGenPolyAtMost_isNormalPoly_of_finiteDimensional_translateVariety hpn hfin

/-- A generalized polynomial `p : G → K` over a characteristic-zero field `K` is a normal
polynomial if and only if its translate variety is finite-dimensional over `K`. -/
theorem isNormalPoly_iff_finiteDimensional_translateVariety {G K : Type*} [AddCommGroup G]
    [Field K] [CharZero K] {p : G → K} (hp : IsGenPoly p) :
    IsNormalPoly p ↔ FiniteDimensional K (translateVariety K p) :=
  ⟨IsNormalPoly.finiteDimensional_translateVariety,
    hp.isNormalPoly_of_finiteDimensional_translateVariety⟩

/-- Complex-valued translate-variety characterization: a complex-valued generalized polynomial
`p : G → ℂ` on a commutative group `G` is a normal polynomial if and only if its translate
variety has finite complex dimension. -/
theorem isNormalPoly_iff_finiteDimensional_translateVariety_complex {G : Type*} [AddCommGroup G]
    {p : G → ℂ} (hp : IsGenPoly p) :
    IsNormalPoly p ↔ FiniteDimensional ℂ (translateVariety ℂ p) :=
  isNormalPoly_iff_finiteDimensional_translateVariety hp

/-! ### 3. Pure-tensor rational bases and Székelyhidi's theorem (Theorem 3) -/

private theorem exists_pure_tensor_basis.{u} (G : Type u) [AddCommGroup G] :
    ∃ (ι : Type u) (b : Module.Basis ι ℚ (ℚ ⊗[ℤ] G)) (gen : ι → G),
      ∀ i : ι, (1 : ℚ) ⊗ₜ[ℤ] gen i = b i := by
  let S : Set (ℚ ⊗[ℤ] G) := Set.range fun g : G ↦ (1 : ℚ) ⊗ₜ[ℤ] g
  have hspanS : Submodule.span ℚ S = ⊤ := by
    refine eq_top_iff.mpr fun t _ ↦ TensorProduct.inductionOn t ?_ ?_
    · intro q g
      have hq : q ⊗ₜ[ℤ] g = q • ((1 : ℚ) ⊗ₜ[ℤ] g) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hq]
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨g, rfl⟩)
    · intro _ _ hx hy
      exact add_mem hx hy
  obtain ⟨s, hsS, hspan_s, hli⟩ := exists_linearIndependent ℚ S
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : s → ℚ ⊗[ℤ] G)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s, hspanS]
  let b : Module.Basis s ℚ (ℚ ⊗[ℤ] G) := Module.Basis.mk hli htop
  have hmem : ∀ i : s, ∃ g : G, (1 : ℚ) ⊗ₜ[ℤ] g = b i := fun i ↦ by
    obtain ⟨g, hg⟩ := hsS i.2
    exact ⟨g, hg.trans (Module.Basis.mk_apply hli htop i).symm⟩
  exact ⟨s, b, fun i ↦ Classical.choose (hmem i), fun i ↦ Classical.choose_spec (hmem i)⟩

private theorem addMonoidHom_eq_sum_pure_basis {G K : Type*} [AddCommGroup G] [Field K]
    [CharZero K] {d : ℕ} (b : Module.Basis (Fin d) ℚ (ℚ ⊗[ℤ] G)) (gen : Fin d → G)
    (hgen : ∀ i : Fin d, (1 : ℚ) ⊗ₜ[ℤ] gen i = b i) (φ : G →+ K) (x : G) :
    φ x = ∑ i : Fin d, algebraMap ℚ K (b.repr ((1 : ℚ) ⊗ₜ[ℤ] x) i) * φ (gen i) := by
  let bilin : ℚ →ₗ[ℤ] G →ₗ[ℤ] K :=
    { toFun := fun q ↦
        { toFun := fun g ↦ algebraMap ℚ K q * φ g
          map_add' := fun g₁ g₂ ↦ by rw [map_add, mul_add]
          map_smul' := fun n g ↦ by
            simp only [RingHom.id_apply, map_zsmul, zsmul_eq_mul]; ring }
      map_add' := fun q₁ q₂ ↦ by
        ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
      map_smul' := fun n q ↦ by
        ext g
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          zsmul_eq_mul, map_mul, map_intCast]
        ring }
  let L : (ℚ ⊗[ℤ] G) →ₗ[ℤ] K := TensorProduct.lift bilin
  have hL_tmul : ∀ (q : ℚ) (g : G), L (q ⊗ₜ[ℤ] g) = algebraMap ℚ K q * φ g :=
    fun q g ↦ TensorProduct.lift.tmul q g
  have hL_smul : ∀ (r : ℚ) (t : ℚ ⊗[ℤ] G), L (r • t) = algebraMap ℚ K r * L t := by
    intro r t
    refine TensorProduct.inductionOn t ?_ ?_
    · intro q g
      rw [TensorProduct.smul_tmul', smul_eq_mul, hL_tmul, hL_tmul, map_mul, mul_assoc]
    · intro t₁ t₂ ih₁ ih₂
      rw [smul_add, map_add, map_add, mul_add, ih₁, ih₂]
  have hx : (1 : ℚ) ⊗ₜ[ℤ] x = ∑ i : Fin d, (b.repr ((1 : ℚ) ⊗ₜ[ℤ] x) i) • b i :=
    (b.sum_repr ((1 : ℚ) ⊗ₜ[ℤ] x)).symm
  have hLx : L ((1 : ℚ) ⊗ₜ[ℤ] x) = φ x := by rw [hL_tmul, map_one, one_mul]
  conv_lhs => rw [← hLx, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hL_smul, ← hgen i, hL_tmul, map_one, one_mul]

private theorem isMultiAdditive_eq_sum_prod_pure_basis {G K : Type*} [AddCommGroup G] [Field K]
    [CharZero K] {d : ℕ} (b : Module.Basis (Fin d) ℚ (ℚ ⊗[ℤ] G)) (gen : Fin d → G)
    (hgen : ∀ i : Fin d, (1 : ℚ) ⊗ₜ[ℤ] gen i = b i) :
    ∀ {k : ℕ} {A : (Fin k → G) → K}, IsMultiAdditive k A → ∀ v : Fin k → G,
      A v = ∑ f : Fin k → Fin d,
        A (fun j ↦ gen (f j)) * ∏ j : Fin k, algebraMap ℚ K (b.repr ((1 : ℚ) ⊗ₜ[ℤ] v j) (f j))
  | 0, A, _, v => by
    have hv : v = Fin.elim0 := funext fun j ↦ j.elim0
    subst hv
    simp only [Finset.univ_unique, Finset.univ_eq_empty, eq_ratCast, Finset.prod_empty, mul_one,
      Finset.sum_singleton]
    congr 1; ext j; exact j.elim0
  | k + 1, A, hA, v => by
    have h1 : A v = ∑ i : Fin d,
        algebraMap ℚ K (b.repr ((1 : ℚ) ⊗ₜ[ℤ] v 0) i) * A (Function.update v 0 (gen i)) := by
      have h := addMonoidHom_eq_sum_pure_basis b gen hgen (hA.coordAddMonoidHom v 0) (v 0)
      simpa using h
    rw [h1]
    have hstep : ∀ i : Fin d, A (Function.update v 0 (gen i)) =
        ∑ τ : Fin k → Fin d,
          A (fun j : Fin (k + 1) ↦ gen ((Fin.cons i τ : Fin (k + 1) → Fin d) j)) *
            ∏ r : Fin k, algebraMap ℚ K (b.repr ((1 : ℚ) ⊗ₜ[ℤ] v r.succ) (τ r)) := by
      intro i
      let A_i : (Fin k → G) → K := fun w ↦ A (Fin.cons (gen i) w)
      have hA_i : IsMultiAdditive k A_i := by
        intro w r u₁ u₂
        have hcons : ∀ z : G, (Fin.cons (gen i) (Function.update w r z) : Fin (k + 1) → G) =
            Function.update (Fin.cons (gen i) w : Fin (k + 1) → G) r.succ z := by
          intro z; ext j
          refine Fin.cases ?_ (fun l ↦ ?_) j
          · simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · by_cases hl : l = r
            · subst hl; simp
            · simp [Function.update_of_ne hl, Function.update_of_ne (Fin.succ_injective _ |>.ne hl)]
        change A (Fin.cons (gen i) (Function.update w r (u₁ + u₂))) =
          A (Fin.cons (gen i) (Function.update w r u₁)) +
          A (Fin.cons (gen i) (Function.update w r u₂))
        rw [hcons (u₁ + u₂), hcons u₁, hcons u₂]
        exact hA (Fin.cons (gen i) w) r.succ u₁ u₂
      have hupd : Function.update v 0 (gen i) = Fin.cons (gen i) (Fin.tail v) := by
        ext j; refine Fin.cases ?_ (fun r ↦ ?_) j <;> simp [Fin.tail]
      rw [hupd]
      have hih := isMultiAdditive_eq_sum_prod_pure_basis b gen hgen hA_i (Fin.tail v)
      change A_i (Fin.tail v) = _
      rw [hih]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hcomp : Fin.cons (gen i) (fun r ↦ gen (τ r)) =
          fun j : Fin (k + 1) ↦ gen ((Fin.cons i τ : Fin (k + 1) → Fin d) j) := by
        ext j; refine Fin.cases ?_ (fun r ↦ ?_) j <;> simp
      simp only [A_i, hcomp, Fin.tail]
    simp_rw [hstep, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : Fin d × (Fin k → Fin d) ≃ (Fin (k + 1) → Fin d) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨i, τ⟩ ↦ by
          apply Prod.ext
          · simp
          · ext r; simp [Fin.tail]
        right_inv := fun f ↦ Fin.cons_self_tail f }
    refine Fintype.sum_equiv e _ _ fun ⟨i, τ⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

/-- If an additive commutative group `G` has finite torsion-free rank, then every generalized
polynomial `p : G → K` into a characteristic-zero field `K` is a normal polynomial. -/
theorem IsGenPoly.isNormalPoly_of_torsionFreeRank_lt_aleph0 {G K : Type*} [AddCommGroup G]
    [Field K] [CharZero K] (hrank : torsionFreeRank G < Cardinal.aleph0) {p : G → K}
    (hp : IsGenPoly p) : IsNormalPoly p := by
  obtain ⟨ι, b₀, gen₀, hgen₀⟩ := exists_pure_tensor_basis G
  have hι_fin : Finite ι := by
    have hcard : #ι < Cardinal.aleph0 := by
      rw [b₀.mk_eq_rank'', ← torsionFreeRank_def]
      exact hrank
    exact Cardinal.lt_aleph0_iff_finite.mp hcard
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let b : Module.Basis (Fin (Fintype.card ι)) ℚ (ℚ ⊗[ℤ] G) := b₀.reindex e.symm
  let gen : Fin (Fintype.card ι) → G := gen₀ ∘ e
  have hgen : ∀ i : Fin (Fintype.card ι), (1 : ℚ) ⊗ₜ[ℤ] gen i = b i := by
    intro i
    simp [b, gen, hgen₀ (e i)]
  let coord : Fin (Fintype.card ι) → (G →+ K) := fun i ↦
    { toFun := fun x ↦ algebraMap ℚ K (b.repr ((1 : ℚ) ⊗ₜ[ℤ] x) i)
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add, Finsupp.add_apply, map_add] }
  have hmono : ∀ {k : ℕ} {q : G → K}, IsGenMonomial k q → IsNormalPoly q := by
    rintro k q ⟨A, _, hA, rfl⟩
    let P : MvPolynomial (Fin (Fintype.card ι)) K :=
      ∑ f : Fin k → Fin (Fintype.card ι),
        MvPolynomial.C (A (fun j ↦ gen (f j))) * ∏ j : Fin k, MvPolynomial.X (f j)
    refine ⟨Fintype.card ι, P, coord, fun x ↦ ?_⟩
    rw [diag_apply, isMultiAdditive_eq_sum_prod_pure_basis b gen hgen hA (fun _ ↦ x)]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, coord,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  obtain ⟨n, f, hf, rfl⟩ := hp
  have hsum : ∀ s : Finset (Fin (n + 1)), IsNormalPoly (∑ k ∈ s, f k) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using IsNormalPoly.const (G := G) (0 : K)
    | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact (hmono (hf a)).add ih
  exact hsum Finset.univ

private theorem exists_isQuadraticFun_not_isNormalPoly_of_aleph0_le_rank.{u, v}
    {G : Type u} {K : Type v} [AddCommGroup G] [Field K] [CharZero K]
    (hrank : Cardinal.aleph0 ≤ torsionFreeRank G) :
    ∃ q : G → K, IsQuadraticFun q ∧ ¬ IsNormalPoly q := by
  classical
  obtain ⟨ι, b, gen, hgen⟩ := exists_pure_tensor_basis G
  let B : G → G → K := fun x y ↦
    (b.repr ((1 : ℚ) ⊗ₜ[ℤ] x)).sum fun i r ↦
      algebraMap ℚ K (r * b.repr ((1 : ℚ) ⊗ₜ[ℤ] y) i)
  have hB_symm : ∀ x y : G, B x y = B y x := by
    intro x y
    let fx := b.repr ((1 : ℚ) ⊗ₜ[ℤ] x)
    let fy := b.repr ((1 : ℚ) ⊗ₜ[ℤ] y)
    have h1 : B x y = ∑ i ∈ fx.support ∪ fy.support, algebraMap ℚ K (fx i * fy i) := by
      change ∑ i ∈ fx.support, algebraMap ℚ K (fx i * fy i) = _
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul, map_zero]
    have h2 : B y x = ∑ i ∈ fx.support ∪ fy.support, algebraMap ℚ K (fy i * fx i) := by
      change ∑ i ∈ fy.support, algebraMap ℚ K (fy i * fx i) = _
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul, map_zero]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hB_add_left : ∀ x₁ x₂ y : G, B (x₁ + x₂) y = B x₁ y + B x₂ y := by
    intro x₁ x₂ y
    simp only [B, TensorProduct.tmul_add, map_add]
    exact Finsupp.sum_add_index'
      (fun i ↦ by rw [zero_mul, map_zero])
      (fun i r₁ r₂ ↦ by rw [add_mul, map_add])
  have hB_add_right : ∀ x y₁ y₂ : G, B x (y₁ + y₂) = B x y₁ + B x y₂ := by
    intro x y₁ y₂
    rw [hB_symm x (y₁ + y₂), hB_add_left y₁ y₂ x, hB_symm y₁ x, hB_symm y₂ x]
  let q : G → K := fun x ↦ B x x
  have hq : IsQuadraticFun q :=
    isQuadraticFun_iff_exists_biadditive.mpr ⟨B, hB_symm, hB_add_left, hB_add_right, fun _ ↦ rfl⟩
  refine ⟨q, hq, fun hnorm ↦ ?_⟩
  have hfin_var : FiniteDimensional K (translateVariety K q) :=
    hnorm.finiteDimensional_translateVariety
  let W : Submodule K (G → K) :=
    translateVariety K q ⊔ Submodule.span K {fun _ : G ↦ (1 : K)}
  have h1_fin : FiniteDimensional K (Submodule.span K ({fun _ : G ↦ (1 : K)} : Set (G → K))) :=
    FiniteDimensional.span_of_finite K (Set.finite_singleton _)
  have hW_fin : FiniteDimensional K W := inferInstance
  have hB_gen : ∀ i j : ι, B (gen i) (gen j) = if i = j then 1 else 0 := by
    intro i j
    simp only [B, hgen i, hgen j, Module.Basis.repr_self]
    rw [Finsupp.sum_single_index (by rw [zero_mul, map_zero]), one_mul, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  have hψ_mem : ∀ i : ι, (fun x : G ↦ B x (gen i)) ∈ W := by
    intro i
    have heq : (fun x : G ↦ B x (gen i)) =
        (2 : K)⁻¹ • ((fun x : G ↦ q (x + gen i)) - q - q (gen i) • (fun _ : G ↦ (1 : K))) := by
      ext x
      have hpol := polarForm_eq_of_biadditive hB_symm hB_add_left hB_add_right (fun _ ↦ rfl)
        x (gen i)
      rw [← hpol, polarForm_apply, div_eq_inv_mul]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
      rfl
    rw [heq]
    exact Submodule.smul_mem _ _ <| Submodule.sub_mem _
      (Submodule.sub_mem _ (Submodule.mem_sup_left (translate_mem_translateVariety q (gen i)))
        (Submodule.mem_sup_left (self_mem_translateVariety q)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  let ψ : ι → W := fun i ↦ ⟨fun x ↦ B x (gen i), hψ_mem i⟩
  have hli : LinearIndependent K ψ := by
    rw [linearIndependent_iff']
    intro s c hsum j hj
    have hval : (∑ i ∈ s, c i • ψ i).1 (gen j) = 0 := by rw [hsum]; rfl
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ψ, hB_gen] at hval
    have hpick : ∑ i ∈ s, c i * (if j = i then (1 : K) else 0) = c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hnot; exact absurd hj hnot
    exact hpick.symm.trans hval
  have hle_rank : Cardinal.lift.{max u v, u} #ι ≤
      Cardinal.lift.{u, max u v} (Module.rank K W) :=
    hli.cardinal_lift_le_rank
  have hrank_lt : Module.rank K W < Cardinal.aleph0.{max u v} :=
    Module.rank_lt_aleph0_iff.mpr hW_fin
  have hlift_lt : Cardinal.lift.{u, max u v} (Module.rank K W) < Cardinal.aleph0.{max u v} := by
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_lt.{max u v, u}.mpr hrank_lt
  have hι_ge : Cardinal.aleph0.{u} ≤ #ι := by
    rw [b.mk_eq_rank'', ← torsionFreeRank_def]
    exact hrank
  have hlift_ge : Cardinal.aleph0.{max u v} ≤ Cardinal.lift.{max u v, u} #ι := by
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_le.{max u v, u}.mpr hι_ge
  exact lt_irrefl _ (lt_of_le_of_lt (hle_rank.trans' hlift_ge) hlift_lt)

/-- If an additive commutative group `G` has infinite torsion-free rank, then for every
characteristic-zero field `K` there exists a quadratic function `q : G → K` that is not a normal
polynomial. -/
theorem exists_isQuadraticFun_not_isNormalPoly_of_aleph0_le_torsionFreeRank {G K : Type*}
    [AddCommGroup G] [Field K] [CharZero K] (hrank : Cardinal.aleph0 ≤ torsionFreeRank G) :
    ∃ q : G → K, IsQuadraticFun q ∧ ¬ IsNormalPoly q :=
  exists_isQuadraticFun_not_isNormalPoly_of_aleph0_le_rank hrank

/-- **Székelyhidi's theorem** (general characteristic-zero field version): the torsion-free rank of
a commutative group `G` is finite if and only if every generalized polynomial `p : G → K` is a
normal polynomial. -/
theorem torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly {G K : Type*} [AddCommGroup G]
    [Field K] [CharZero K] :
    torsionFreeRank G < Cardinal.aleph0 ↔ ∀ p : G → K, IsGenPoly p → IsNormalPoly p := by
  refine ⟨fun hrank p hp ↦ hp.isNormalPoly_of_torsionFreeRank_lt_aleph0 hrank, fun hall ↦ ?_⟩
  by_contra hnot
  have hge : Cardinal.aleph0 ≤ torsionFreeRank G := le_of_not_gt hnot
  obtain ⟨q, hq, hq_not⟩ :=
    exists_isQuadraticFun_not_isNormalPoly_of_aleph0_le_torsionFreeRank (K := K) hge
  exact hq_not (hall q hq.isGenPoly)

/-- **Székelyhidi's theorem** (complex-valued version): the torsion-free rank of a commutative
group `G` is finite if and only if every complex-valued generalized polynomial on `G` is a normal
polynomial. -/
theorem torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly_complex {G : Type*}
    [AddCommGroup G] :
    torsionFreeRank G < Cardinal.aleph0 ↔ ∀ p : G → ℂ, IsGenPoly p → IsNormalPoly p :=
  torsionFreeRank_lt_aleph0_iff_forall_isGenPoly_isNormalPoly

end Papers.arxiv_2403_00518
