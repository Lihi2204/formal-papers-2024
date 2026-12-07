module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v2,
   https://arxiv.org/abs/2412.11283v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Max

/-!
# Signature Polynomial Rings, Invariances, Restrictions, and `Inv^d_n(G)`

Formalization of the properties of the signature polynomial ring `S^d[x₁, ..., xₙ]` and the
pullback invariant algebra `Inv^d_n(G)` from Section 1 (`eq:face map`, L100–117) and Remark
L253–261 of Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated
integrals* (`arXiv:2412.11283v2`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `sigPolyHom_translation_invariant`, `sigPolyHom_aeval_add_const`:
  translation invariance `p(x₁ + y, ..., xₙ + y) = p(x₁, ..., xₙ)`.
- `sigPolyHom_collinear_invariant`, `sigPolyHom_faceMap_eq_remove`:
  collinear / face-map invariance (`eq:face map`) along `(1 - λ) • x_{i-1} + λ • x_{i+1}`.
- `incrementSubstAlgHom`, `sigPolyHom_mem_incrementSubst_range`:
  factorization of `H^d_n` through increment variables `a_i = x_{i+1} - x_i` (Remark L253).
- `polygonalSignature_comp_monotone_surjective`, `clampLeft`, `clampRight`,
  `sigPolyHom_rename_clampLeft`, `sigPolyHom_rename_clampRight`, `sigPolyRestrict`,
  `sigPolyRestrict_eq_clampRight`:
  well-defined restriction algebra homomorphism `S^d[x_J] →ₐ[ℝ] S^d[x_I]`.
- `permPts`, `permPolyEquiv`, `invariantPolySubalgebra`, `invWords`, `mem_invWords_iff`:
  `S_n` permutation action and the pullback algebra `Inv^d_n(G) ≤ ℝ⟨1, ..., d⟩_⊔`.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 100–117 (`eq:face map`)
and lines 253–261.

## Formalization Notes

None in Section 1. (See `README.md#formalization-notes` for later sections.)
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum

/-! ### 1. Translation, collinearity, and increment factorizations -/

section Invariances

/-- Translating all control points by a constant vector `y` leaves `polygonalSignature`
invariant. -/
theorem polygonalSignature_add_const {d m : ℕ} (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d))
    (w : TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    PathSignature.polygonalSignature (fun j ↦ x j + y) w =
      PathSignature.polygonalSignature x w := by
  have hconv : WithConv.toConv (PathSignature.polygonalSignature (fun j ↦ x j + y)) =
      WithConv.toConv (PathSignature.polygonalSignature x) := by
    rw [PathSignature.toConv_polygonalSignature_eq_listProd,
      PathSignature.toConv_polygonalSignature_eq_listProd]
    congr 2
    funext i
    refine congrArg WithConv.toConv (LinearMap.ext fun v ↦ ?_)
    have hline : (AffineMap.lineMap (x i.castSucc + y) (x i.succ + y) :
        ℝ → EuclideanSpace ℝ (Fin d)) =
        fun t ↦ AffineMap.lineMap (x i.castSucc) (x i.succ) t + y := by
      funext t
      simp only [AffineMap.lineMap_apply_module']
      module
    rw [hline]
    exact PathSignature.pathSignature_add_const _ y 0 1 v
  exact LinearMap.congr_fun (congrArg WithConv.ofConv hconv) w

/-- **Translation invariance (L100–103)**: evaluating `sigPolyHom d n w` at shifted points
`x i + y` equals evaluating at `x i`. -/
theorem sigPolyHom_translation_invariant (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ (x p.1 + y) p.2) (sigPolyHom d n w) =
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (sigPolyHom d n w) := by
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ x i + y
  change MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x' p.1 p.2) (sigPolyHom d n w) = _
  rw [aeval_sigPolyHom hn x', aeval_sigPolyHom hn x]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [plSig_def, plSig_def]
  exact polygonalSignature_add_const (fun j ↦ x (j.cast rfl)) y w.ofShuffle

/-- Polynomial form of translation invariance: substituting `X (i, r) ↦ X (i, r) + C (y r)`
fixes `sigPolyHom d n w`. -/
theorem sigPolyHom_aeval_add_const (d n : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦
        MvPolynomial.X p + MvPolynomial.C (y p.2)) (sigPolyHom d n w) =
      sigPolyHom d n w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [sigPolyHom_apply, sigPolyLin_zero, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  · refine MvPolynomial.funext fun z ↦ ?_
    let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun j ↦ z (i, j))
    have hz : (fun p : Fin n × Fin d ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
    have hcomp : MvPolynomial.aeval z (MvPolynomial.aeval (fun p : Fin n × Fin d ↦
        MvPolynomial.X p + MvPolynomial.C (y p.2)) (sigPolyHom d n w)) =
        MvPolynomial.aeval (fun p : Fin n × Fin d ↦ (x p.1 + y) p.2) (sigPolyHom d n w) := by
      rw [← AlgHom.comp_apply]
      congr 1
      refine MvPolynomial.algHom_ext fun p ↦ ?_
      simp only [AlgHom.comp_apply, map_add, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, PiLp.add_apply]
      rw [← hz]
    simp only [← MvPolynomial.aeval_eq_eval]
    rw [hcomp, sigPolyHom_translation_invariant d hn w x y, hz]

/-- **Collinear / face-map invariance (`eq:face map`, L104–110)**: replacing an interior vertex
`x_{i+1}` by `AffineMap.lineMap x_i x_{i+2} λ` equals omitting vertex `i + 1`, and is thus
independent of `λ : ℝ`. -/
theorem sigPolyHom_collinear_invariant (d : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (lam : ℝ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))
    (x : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.aeval
        (fun p : Fin (m + 2) × Fin d ↦
          (Function.update x i.succ.castSucc
            (AffineMap.lineMap (x i.castSucc.castSucc) (x i.succ.succ) lam) p.1) p.2)
        (sigPolyHom d (m + 2) w) =
      MvPolynomial.aeval
        (fun p : Fin (m + 1) × Fin d ↦ (i.succ.castSucc.removeNth x p.1) p.2)
        (sigPolyHom d (m + 1) w) := by
  rw [aeval_sigPolyHom (by omega : 1 ≤ m + 2), aeval_sigPolyHom (by omega : 1 ≤ m + 1)]
  let x' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := i.succ.castSucc.removeNth x
  have hcast_eq : (fun j : Fin (m + 1 - 1 + 1) ↦
      (i.succ.castSucc.removeNth x) (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ m + 1)))) =
      x' := by
    funext j
    exact congrArg x' (Fin.ext rfl)
  have hupd_eq : (fun j : Fin (m + 2 - 1 + 1) ↦
      Function.update x i.succ.castSucc
        (AffineMap.lineMap (x i.castSucc.castSucc) (x i.succ.succ) lam)
        (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ m + 2)))) =
      i.succ.castSucc.insertNth
        (AffineMap.lineMap (x' i.castSucc) (x' i.succ) lam) x' := by
    have hx0 : x' i.castSucc = x i.castSucc.castSucc := by
      simp [x', Fin.removeNth]
    have hx1 : x' i.succ = x i.succ.succ := by
      simp [x', Fin.removeNth]
    rw [hx0, hx1]
    ext j r
    have hcastj : j.cast (Nat.sub_add_cancel (by omega : 1 ≤ m + 2)) = j := Fin.ext rfl
    rw [hcastj]
    change (Function.update x i.succ.castSucc
      (AffineMap.lineMap (x i.castSucc.castSucc) (x i.succ.succ) lam) j) r =
      (i.succ.castSucc.insertNth
        (AffineMap.lineMap (x i.castSucc.castSucc) (x i.succ.succ) lam)
        (i.succ.castSucc.removeNth x) j) r
    rw [Fin.insertNth_removeNth]
  rw [plSig_def, plSig_def]
  change PathSignature.polygonalSignature _ w.ofShuffle =
    PathSignature.polygonalSignature _ w.ofShuffle
  rw [hupd_eq, hcast_eq]
  exact PathSignature.polygonalSignature_insert_lineMap x' i lam w.ofShuffle

/-- Polynomial form of `eq:face map`: substituting the collinear interpolation at interior
index `i.succ.castSucc` yields `sigPolyHom d (m + 1) w` embedded into the remaining variables,
independent of `λ : ℝ`. -/
theorem sigPolyHom_faceMap_eq_remove (d : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (lam : ℝ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    MvPolynomial.aeval
        (fun p : Fin (m + 2) × Fin d ↦
          if p.1 = i.succ.castSucc then
            MvPolynomial.C (1 - lam) * MvPolynomial.X (i.castSucc.castSucc, p.2) +
              MvPolynomial.C lam * MvPolynomial.X (i.succ.succ, p.2)
          else MvPolynomial.X p)
        (sigPolyHom d (m + 2) w) =
      MvPolynomial.rename (fun p : Fin (m + 1) × Fin d ↦ (i.succ.castSucc.succAbove p.1, p.2))
        (sigPolyHom d (m + 1) w) := by
  refine MvPolynomial.funext fun z ↦ ?_
  let x : Fin (m + 2) → EuclideanSpace ℝ (Fin d) := fun k ↦ WithLp.toLp 2 (fun r ↦ z (k, r))
  have hx : ∀ k r, x k r = z (k, r) := fun _ _ ↦ rfl
  have hlhs : MvPolynomial.eval z (MvPolynomial.aeval (fun p : Fin (m + 2) × Fin d ↦
      if p.1 = i.succ.castSucc then
        MvPolynomial.C (1 - lam) * MvPolynomial.X (i.castSucc.castSucc, p.2) +
          MvPolynomial.C lam * MvPolynomial.X (i.succ.succ, p.2)
      else MvPolynomial.X p) (sigPolyHom d (m + 2) w)) =
      MvPolynomial.aeval (fun p : Fin (m + 2) × Fin d ↦
        (Function.update x i.succ.castSucc
          (AffineMap.lineMap (x i.castSucc.castSucc) (x i.succ.succ) lam) p.1) p.2)
        (sigPolyHom d (m + 2) w) := by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    split_ifs with h
    · rw [h]
      simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx]
      ring
    · simp only [Function.update_of_ne h, hx, MvPolynomial.aeval_X]
  have hrhs : MvPolynomial.eval z (MvPolynomial.rename (fun p : Fin (m + 1) × Fin d ↦
        (i.succ.castSucc.succAbove p.1, p.2)) (sigPolyHom d (m + 1) w)) =
      MvPolynomial.aeval (fun p : Fin (m + 1) × Fin d ↦ (i.succ.castSucc.removeNth x p.1) p.2)
        (sigPolyHom d (m + 1) w) := by
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_rename]
    rfl
  rw [hlhs, hrhs]
  exact sigPolyHom_collinear_invariant d hm i lam w x

/-- Algebra homomorphism substituting increment variables `a_i ↦ x_{i+1} - x_i` (Remark L253). -/
noncomputable def incrementSubstAlgHom (d m : ℕ) :
    MvPolynomial (Fin m × Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin (m + 1) × Fin d) ℝ :=
  MvPolynomial.aeval fun p : Fin m × Fin d ↦
    MvPolynomial.X (p.1.succ, p.2) - MvPolynomial.X (p.1.castSucc, p.2)

/-- Evaluation of `incrementSubstAlgHom` on variables `X (i, r)`. -/
@[simp]
theorem incrementSubstAlgHom_X (d m : ℕ) (i : Fin m) (r : Fin d) :
    incrementSubstAlgHom d m (MvPolynomial.X (i, r)) =
      MvPolynomial.X (i.succ, r) - MvPolynomial.X (i.castSucc, r) :=
  MvPolynomial.aeval_X _ _

private lemma sigPolyHom_one_eq_counit (d : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    sigPolyHom d 1 w = MvPolynomial.C (TauCeti.TensorWords.counit ℝ _ w.ofShuffle) := by
  rw [sigPolyHom_apply]
  symm
  refine sigPolyLin_unique le_rfl fun x ↦ ?_
  simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, plSig_def]
  exact (PathSignature.polygonalSignature_zero_dim _ _).symm

private lemma rename_succ_comp_incrementSubstAlgHom (d m : ℕ) :
    (MvPolynomial.rename (fun p : Fin (m + 1) × Fin d ↦ (p.1.succ, p.2)) :
        MvPolynomial (Fin (m + 1) × Fin d) ℝ →ₐ[ℝ] _).comp (incrementSubstAlgHom d m) =
      (incrementSubstAlgHom d (m + 1)).comp
        (MvPolynomial.rename (fun p : Fin m × Fin d ↦ (p.1.succ, p.2))) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  simp [incrementSubstAlgHom]

private lemma sigPolyHom_shuffleWord_mem_incrementSubst (d : ℕ) :
    ∀ (m k : ℕ) (u : Fin k → Fin d),
      sigPolyHom d (m + 1) (shuffleWord d u) ∈ (incrementSubstAlgHom d m).range
  | 0, k, u => by
    rw [sigPolyHom_one_eq_counit]
    exact ⟨MvPolynomial.C _, MvPolynomial.aeval_C _ _⟩
  | m + 1, k, u => by
    rw [sigPolyHom_recursive d (by omega : 2 ≤ m + 2) k u]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · exact ⟨MvPolynomial.C _, MvPolynomial.aeval_C _ _⟩
    · have ih := sigPolyHom_shuffleWord_mem_incrementSubst d m (k - j.1)
        (fun r ↦ u ⟨j.1 + r.1, by omega⟩)
      obtain ⟨Q, hQ⟩ := ih
      have hQ' : (incrementSubstAlgHom d m) Q =
          (sigPolyHom d (m + 1))
            (shuffleWord d fun r : Fin (k - j.1) ↦ u ⟨j.1 + r.1, by omega⟩) := hQ
      refine ⟨MvPolynomial.rename (fun p : Fin m × Fin d ↦ (p.1.succ, p.2)) Q, ?_⟩
      change (incrementSubstAlgHom d (m + 1))
          (MvPolynomial.rename (fun p : Fin m × Fin d ↦ (p.1.succ, p.2)) Q) =
        (MvPolynomial.rename fun p : Fin (m + 1) × Fin d ↦ (p.1.succ, p.2))
          ((sigPolyHom d (m + 1))
            (shuffleWord d fun r : Fin (k - j.1) ↦ u ⟨j.1 + r.1, by omega⟩))
      rw [← hQ']
      exact (AlgHom.congr_fun (rename_succ_comp_incrementSubstAlgHom d m) Q).symm
    · refine Subalgebra.prod_mem _ fun r _ ↦ ?_
      refine ⟨MvPolynomial.X ((0 : Fin (m + 1)), u (Fin.castLE (by omega) r)), ?_⟩
      change (incrementSubstAlgHom d (m + 1))
          (MvPolynomial.X ((0 : Fin (m + 1)), u (Fin.castLE (by omega) r))) = _
      rw [incrementSubstAlgHom_X]
      rfl

/-- **Factorization through increments (Remark L253)**: every `sigPolyHom d (m + 1) w` lies in
the image of `incrementSubstAlgHom d m : ℝ[a₀, ..., a_{m-1}] →ₐ[ℝ] ℝ[x₀, ..., x_m]`. -/
theorem sigPolyHom_mem_incrementSubst_range (d m : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    sigPolyHom d (m + 1) w ∈ (incrementSubstAlgHom d m).range := by
  let S : Submodule ℝ (TauCeti.TensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :=
    ((incrementSubstAlgHom d m).range.toSubmodule).comap (sigPolyLin d (m + 1))
  have hker : S.mkQ = 0 := by
    refine TauCeti.TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hcomp : TauCeti.TensorWords.of ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) k
        (PiTensorProduct.tprod ℝ φ) =
        ∑ u : Fin k → Fin d,
          ((wordBasis d k).repr (PiTensorProduct.tprod ℝ φ) u) • tensorWord d u := by
      conv_lhs => rw [← (wordBasis d k).sum_repr (PiTensorProduct.tprod ℝ φ)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by
        rw [map_smul, wordBasis_apply, tensorWord_def]
    change sigPolyLin d (m + 1) _ ∈ (incrementSubstAlgHom d m).range
    rw [hcomp, map_sum]
    refine Subalgebra.sum_mem _ fun u _ ↦ ?_
    rw [map_smul]
    refine Subalgebra.smul_mem _ ?_ _
    have hsw := sigPolyHom_shuffleWord_mem_incrementSubst d m k u
    rwa [sigPolyHom_apply, ofShuffle_shuffleWord] at hsw
  have hmem : w.ofShuffle ∈ S := (Submodule.Quotient.mk_eq_zero S).mp (by
    simpa only [Submodule.mkQ_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hker w.ofShuffle)
  rw [sigPolyHom_apply]
  exact hmem

end Invariances

/-! ### 2. Monotone surjections, clamping, and restriction homomorphisms -/

section Restrictions

private lemma toConv_pathSignature_lineMap_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : E) :
    WithConv.toConv (PathSignature.pathSignature (AffineMap.lineMap z z) 0 1) = 1 := by
  refine WithConv.ext (TauCeti.TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_)
  rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    PathSignature.pathSignature_lineMap, TauCeti.TensorWords.counit_eq_counit]
  rcases k with _ | k
  · rw [Fin.prod_univ_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
    have h1 : TauCeti.TensorWords.of ℝ (StrongDual ℝ E) 0 (PiTensorProduct.tprod ℝ φ) = 1 := by
      rw [TauCeti.TensorWords.one_eq_of_zero]
      exact TauCeti.TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0
    rw [h1, TauCeti.TensorWords.counit_one]
  · simp only [sub_self, map_zero, Fin.prod_univ_succ, zero_mul, mul_zero]
    rw [TauCeti.TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]

private lemma listProd_ofFn_drop_one {M : Type*} [Monoid M] :
    ∀ (k : ℕ) (i : Fin (k + 1)) (f : Fin (k + 1) → M),
      f i = 1 → (List.ofFn f).prod = (List.ofFn (f ∘ i.succAbove)).prod
  | 0, i, f, hfi => by
    rw [Fin.eq_zero i] at hfi
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, hfi,
      List.ofFn_zero, List.prod_nil]
  | k + 1, i, f, hfi => by
    induction i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.prod_cons, hfi, one_mul]
      rfl
    | succ j =>
      conv_lhs => rw [List.ofFn_succ, List.prod_cons]
      conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      have h0 : f 0 = (f ∘ j.succ.succAbove) 0 := by
        simp [Function.comp_apply]
      rw [h0]
      congr 1
      refine (listProd_ofFn_drop_one k j (f ∘ Fin.succ) hfi).trans ?_
      congr 2
      funext r
      dsimp only [Function.comp_apply]
      congr 1
      rw [Fin.ext_iff]
      by_cases hr : r.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt j r hr,
          Fin.succAbove_of_castSucc_lt j.succ r.succ
            (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hr ⊢; omega)]
        simp
      · have hle : j ≤ r.castSucc := not_lt.mp hr
        rw [Fin.succAbove_of_le_castSucc j r hle,
          Fin.succAbove_of_le_castSucc j.succ r.succ
            (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hle ⊢; omega)]

/-- Composing a polygonal path with a monotone surjection `g : Fin (n + 1) → Fin (m + 1)`
leaves `polygonalSignature` unchanged. -/
theorem polygonalSignature_comp_monotone_surjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ (n m : ℕ) (y : Fin (m + 1) → E) (g : Fin (n + 1) → Fin (m + 1)),
      Monotone g → Function.Surjective g →
      ∀ w : TauCeti.TensorWords ℝ (StrongDual ℝ E),
        PathSignature.polygonalSignature (y ∘ g) w = PathSignature.polygonalSignature y w
  | n, m, y, g, hg_mono, hg_surj, w => by
    rcases eq_or_lt_of_le (Nat.le_of_not_lt fun hlt ↦ by
        have hle := Fintype.card_le_of_surjective g hg_surj
        simp only [Fintype.card_fin] at hle
        omega : m ≤ n) with rfl | hmn
    · have hinj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
      have hstrict : StrictMono g := hg_mono.strictMono_of_injective hinj
      let e := hstrict.orderIsoOfSurjective g hg_surj
      have he : g = id := funext fun j ↦ by
        simpa [e, StrictMono.coe_orderIsoOfSurjective] using
          DFunLike.congr_fun (Subsingleton.elim e (OrderIso.refl _)) j
      rw [he, Function.comp_id]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      subst hk
      have hnotinj : ¬ Function.Injective g := fun hinj ↦ by
        have hle := Fintype.card_le_of_injective g hinj
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      have ha_lt : a.1 < k + 1 := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp b.isLt)
      let i : Fin (k + 1) := ⟨a.1, ha_lt⟩
      have hi_eq : g i.castSucc = g i.succ := by
        refine le_antisymm (hg_mono i.castSucc_le_succ) ?_
        have hle1 : i.succ ≤ b := Fin.le_def.mpr (by simpa [i] using hlt)
        simpa [i, hab] using hg_mono hle1
      let g' : Fin (k + 1) → Fin (m + 1) := g ∘ i.succ.succAbove
      have hg'_mono : Monotone g' := hg_mono.comp (Fin.strictMono_succAbove i.succ).monotone
      have hg'_surj : Function.Surjective g' := fun z ↦ by
        obtain ⟨x, rfl⟩ := hg_surj z
        by_cases hx : x = i.succ
        · refine ⟨i, ?_⟩
          have hsub : i.succ.succAbove i = i.castSucc :=
            Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
          change g (i.succ.succAbove i) = g x
          rw [hsub, hx, hi_eq]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hx
          exact ⟨j, by simp [g', hj]⟩
      have ih := polygonalSignature_comp_monotone_surjective k m y g' hg'_mono hg'_surj w
      rw [← ih]
      have hconv : WithConv.toConv (PathSignature.polygonalSignature (y ∘ g)) =
          WithConv.toConv (PathSignature.polygonalSignature (y ∘ g')) := by
        rw [PathSignature.toConv_polygonalSignature_eq_listProd,
          PathSignature.toConv_polygonalSignature_eq_listProd]
        let F : Fin (k + 1) → WithConv (TauCeti.TensorWords ℝ (StrongDual ℝ E) →ₗ[ℝ] ℝ) :=
          fun j ↦ WithConv.toConv (PathSignature.pathSignature
            (AffineMap.lineMap ((y ∘ g) j.castSucc) ((y ∘ g) j.succ)) 0 1)
        have hFi : F i = 1 := by
          change WithConv.toConv (PathSignature.pathSignature
            (AffineMap.lineMap (y (g i.castSucc)) (y (g i.succ))) 0 1) = 1
          rw [hi_eq]
          exact toConv_pathSignature_lineMap_self _
        refine (listProd_ofFn_drop_one k i F hFi).trans ?_
        congr 2
        funext j
        dsimp [F, g']
        rcases lt_trichotomy j.1 i.1 with hj | hj | hj
        · have hi_lt : j.castSucc < i := Fin.lt_def.mpr hj
          have h1 : i.succ.succAbove j.castSucc = (i.succAbove j).castSucc := by
            rw [Fin.succAbove_of_castSucc_lt i j hi_lt,
              Fin.succAbove_of_castSucc_lt i.succ j.castSucc
                (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
          have h2 : i.succ.succAbove j.succ = (i.succAbove j).succ := by
            rw [Fin.succAbove_of_castSucc_lt i j hi_lt,
              Fin.succAbove_of_castSucc_lt i.succ j.succ
                (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
            exact Fin.ext (by simp)
          rw [h1, h2]
        · have hji : i.succAbove j = j.succ :=
            Fin.succAbove_of_le_castSucc i j
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
          have h1 : g (i.succAbove j).castSucc = g (i.succ.succAbove j.castSucc) := by
            rw [hji, Fin.succAbove_of_castSucc_lt i.succ j.castSucc
              (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
            have hj1 : j.succ.castSucc = i.succ := Fin.ext (by simp [hj])
            have hj2 : j.castSucc.castSucc = i.castSucc := Fin.ext (by simp [hj])
            rw [hj1, hj2, hi_eq]
          have h2 : (i.succAbove j).succ = i.succ.succAbove j.succ := by
            rw [hji, Fin.succAbove_of_le_castSucc i.succ j.succ
              (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
          simp only [h1, h2]
        · have hi_le : i ≤ j.castSucc :=
            Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
          have h1 : i.succ.succAbove j.castSucc = (i.succAbove j).castSucc := by
            rw [Fin.succAbove_of_le_castSucc i j hi_le,
              Fin.succAbove_of_le_castSucc i.succ j.castSucc
                (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
            exact Fin.ext (by simp)
          have h2 : i.succ.succAbove j.succ = (i.succAbove j).succ := by
            rw [Fin.succAbove_of_le_castSucc i j hi_le,
              Fin.succAbove_of_le_castSucc i.succ j.succ
                (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
          rw [h1, h2]
      exact LinearMap.congr_fun (congrArg WithConv.ofConv hconv) w
termination_by n => n

/-- Left-clamping retraction `Fin n → Fin m` associated to an order embedding
`f : Fin m ↪o Fin n` (`1 ≤ m`): sends `j` to the greatest `i` with `f i ≤ j`, or `0` if none. -/
noncomputable def clampLeft {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) (j : Fin n) : Fin m :=
  let s := Finset.univ.filter fun i : Fin m ↦ f i ≤ j
  if h : s.Nonempty then s.max' h else ⟨0, hm⟩

/-- Right-clamping retraction `Fin n → Fin m` associated to an order embedding
`f : Fin m ↪o Fin n` (`1 ≤ m`): sends `j` to the least `i` with `j ≤ f i`, or `m - 1` if none. -/
noncomputable def clampRight {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) (j : Fin n) : Fin m :=
  let s := Finset.univ.filter fun i : Fin m ↦ j ≤ f i
  if h : s.Nonempty then s.min' h else ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- `clampLeft` is a left inverse to `f : Fin m ↪o Fin n`. -/
@[simp]
theorem clampLeft_apply_embed {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) (i : Fin m) :
    clampLeft hm f (f i) = i := by
  dsimp only [clampLeft]
  have hi : i ∈ Finset.univ.filter fun k : Fin m ↦ f k ≤ f i := by simp
  split_ifs with h
  · refine le_antisymm ?_ (Finset.le_max' _ i hi)
    exact Finset.max'_le _ _ _ fun k hk ↦ f.le_iff_le.mp (Finset.mem_filter.mp hk).2
  · exact absurd ⟨i, hi⟩ h

/-- `clampRight` is a left inverse to `f : Fin m ↪o Fin n`. -/
@[simp]
theorem clampRight_apply_embed {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) (i : Fin m) :
    clampRight hm f (f i) = i := by
  dsimp only [clampRight]
  have hi : i ∈ Finset.univ.filter fun k : Fin m ↦ f i ≤ f k := by simp
  split_ifs with h
  · refine le_antisymm (Finset.min'_le _ i hi) ?_
    exact Finset.le_min' _ _ _ fun k hk ↦ f.le_iff_le.mp (Finset.mem_filter.mp hk).2
  · exact absurd ⟨i, hi⟩ h

/-- `clampLeft` is monotone. -/
theorem monotone_clampLeft {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) :
    Monotone (clampLeft hm f) := by
  intro j₁ j₂ hj
  dsimp only [clampLeft]
  split_ifs with h₁ h₂ h₂
  · refine Finset.max'_subset _ fun k hk ↦ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hj⟩
  · obtain ⟨i, hi⟩ := h₁
    exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2.trans hj⟩⟩ h₂
  · exact Fin.le_def.mpr (Nat.zero_le _)
  · exact le_rfl

/-- `clampRight` is monotone. -/
theorem monotone_clampRight {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) :
    Monotone (clampRight hm f) := by
  intro j₁ j₂ hj
  dsimp only [clampRight]
  split_ifs with h₁ h₂ h₂
  · refine Finset.min'_subset _ fun k hk ↦ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans (Finset.mem_filter.mp hk).2⟩
  · exact Fin.le_def.mpr (Nat.le_sub_one_of_lt (Finset.min' _ h₁).isLt)
  · obtain ⟨i, hi⟩ := h₂
    exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj.trans (Finset.mem_filter.mp hi).2⟩⟩ h₁
  · exact le_rfl

/-- `clampLeft` is surjective. -/
theorem surjective_clampLeft {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) :
    Function.Surjective (clampLeft hm f) :=
  fun i ↦ ⟨f i, clampLeft_apply_embed hm f i⟩

/-- `clampRight` is surjective. -/
theorem surjective_clampRight {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) :
    Function.Surjective (clampRight hm f) :=
  fun i ↦ ⟨f i, clampRight_apply_embed hm f i⟩

/-- Renaming `sigPolyHom d n w` along `clampLeft hm f` gives `sigPolyHom d m w` (L111). -/
theorem sigPolyHom_rename_clampLeft (d : ℕ) {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    MvPolynomial.rename (fun p : Fin n × Fin d ↦ (clampLeft hm f p.1, p.2))
        (sigPolyHom d n w) =
      sigPolyHom d m w := by
  have hn : 1 ≤ n := by
    calc 1 ≤ m := hm
      _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective f f.injective
      _ = n := Fintype.card_fin n
  rw [sigPolyHom_apply d m w]
  refine sigPolyLin_unique hm fun y ↦ ?_
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.aeval (fun p : Fin n × Fin d ↦ (y ∘ clampLeft hm f) p.1 p.2)
      (sigPolyHom d n w) = plSig hm y w.ofShuffle
  rw [aeval_sigPolyHom hn (y ∘ clampLeft hm f) w, plSig_def, plSig_def]
  change PathSignature.polygonalSignature (n := n - 1)
      ((fun i : Fin (m - 1 + 1) ↦ y (i.cast (Nat.sub_add_cancel hm))) ∘
        fun j : Fin (n - 1 + 1) ↦
          (clampLeft hm f (j.cast (Nat.sub_add_cancel hn))).cast (Nat.sub_add_cancel hm).symm)
      w.ofShuffle =
    PathSignature.polygonalSignature (n := m - 1)
      (fun i : Fin (m - 1 + 1) ↦ y (i.cast (Nat.sub_add_cancel hm))) w.ofShuffle
  exact polygonalSignature_comp_monotone_surjective (n - 1) (m - 1)
    (fun i : Fin (m - 1 + 1) ↦ y (i.cast (Nat.sub_add_cancel hm)))
    (fun j : Fin (n - 1 + 1) ↦
      (clampLeft hm f (j.cast (Nat.sub_add_cancel hn))).cast (Nat.sub_add_cancel hm).symm)
    (fun _ _ hij ↦ monotone_clampLeft hm f hij)
    (fun i ↦ by
      obtain ⟨j, hj⟩ := surjective_clampLeft hm f (i.cast (Nat.sub_add_cancel hm))
      exact ⟨j.cast (Nat.sub_add_cancel hn).symm, Fin.ext (by simp [hj])⟩)
    w.ofShuffle

/-- Renaming `sigPolyHom d n w` along `clampRight hm f` also gives `sigPolyHom d m w` (L111). -/
theorem sigPolyHom_rename_clampRight (d : ℕ) {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    MvPolynomial.rename (fun p : Fin n × Fin d ↦ (clampRight hm f p.1, p.2))
        (sigPolyHom d n w) =
      sigPolyHom d m w := by
  have hn : 1 ≤ n := by
    calc 1 ≤ m := hm
      _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective f f.injective
      _ = n := Fintype.card_fin n
  rw [sigPolyHom_apply d m w]
  refine sigPolyLin_unique hm fun y ↦ ?_
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.aeval (fun p : Fin n × Fin d ↦ (y ∘ clampRight hm f) p.1 p.2)
      (sigPolyHom d n w) = plSig hm y w.ofShuffle
  rw [aeval_sigPolyHom hn (y ∘ clampRight hm f) w, plSig_def, plSig_def]
  change PathSignature.polygonalSignature (n := n - 1)
      ((fun i : Fin (m - 1 + 1) ↦ y (i.cast (Nat.sub_add_cancel hm))) ∘
        fun j : Fin (n - 1 + 1) ↦
          (clampRight hm f (j.cast (Nat.sub_add_cancel hn))).cast (Nat.sub_add_cancel hm).symm)
      w.ofShuffle =
    PathSignature.polygonalSignature (n := m - 1)
      (fun i : Fin (m - 1 + 1) ↦ y (i.cast (Nat.sub_add_cancel hm))) w.ofShuffle
  exact polygonalSignature_comp_monotone_surjective (n - 1) (m - 1)
    (fun i : Fin (m - 1 + 1) ↦ y (i.cast (Nat.sub_add_cancel hm)))
    (fun j : Fin (n - 1 + 1) ↦
      (clampRight hm f (j.cast (Nat.sub_add_cancel hn))).cast (Nat.sub_add_cancel hm).symm)
    (fun _ _ hij ↦ monotone_clampRight hm f hij)
    (fun i ↦ by
      obtain ⟨j, hj⟩ := surjective_clampRight hm f (i.cast (Nat.sub_add_cancel hm))
      exact ⟨j.cast (Nat.sub_add_cancel hn).symm, Fin.ext (by simp [hj])⟩)
    w.ofShuffle

/-- **Restriction map `S^d[x_J] →ₐ[ℝ] S^d[x_I]` (L111)** induced by `f : Fin m ↪o Fin n`
for `1 ≤ m`. -/
noncomputable def sigPolyRestrict (d : ℕ) {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n) :
    sigPolyRing d n →ₐ[ℝ] sigPolyRing d m where
  toFun p :=
    ⟨MvPolynomial.rename (fun q : Fin n × Fin d ↦ (clampLeft hm f q.1, q.2)) p.1, by
      obtain ⟨w, hw⟩ := (mem_sigPolyRing_iff d n p.1).mp p.2
      exact (mem_sigPolyRing_iff d m _).mpr ⟨w, by rw [← hw, sigPolyHom_rename_clampLeft]⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [map_mul])
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp [map_add])
  commutes' _ := Subtype.ext (by simp)

/-- Evaluation of `sigPolyRestrict` on `sigPolyHom d n w` gives `sigPolyHom d m w`. -/
theorem sigPolyRestrict_sigPolyHom (d : ℕ) {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    (sigPolyRestrict d hm f ⟨sigPolyHom d n w, (mem_sigPolyRing_iff d n _).mpr ⟨w, rfl⟩⟩).1 =
      sigPolyHom d m w :=
  sigPolyHom_rename_clampLeft d hm f w

/-- `clampRight` defines the exact same restriction map on `sigPolyRing d n` as `clampLeft`. -/
theorem sigPolyRestrict_eq_clampRight (d : ℕ) {m n : ℕ} (hm : 1 ≤ m) (f : Fin m ↪o Fin n)
    (p : sigPolyRing d n) :
    (sigPolyRestrict d hm f p).1 =
      MvPolynomial.rename (fun q : Fin n × Fin d ↦ (clampRight hm f q.1, q.2)) p.1 := by
  obtain ⟨w, hw⟩ := (mem_sigPolyRing_iff d n p.1).mp p.2
  have hp : p = ⟨sigPolyHom d n w, (mem_sigPolyRing_iff d n _).mpr ⟨w, rfl⟩⟩ :=
    Subtype.ext hw.symm
  rw [hp, sigPolyRestrict_sigPolyHom]
  exact (sigPolyHom_rename_clampRight d hm f w).symm

end Restrictions

/-! ### 3. `S_n`-action and the invariant pullback `Inv^d_n(G)` -/

section PermutationInvariants

/-- Left permutation action of `σ : Equiv.Perm (Fin n)` on tuples `x : Fin n → E`, sending
`i ↦ x (σ⁻¹ i)` (matching L479's `(x_{σ⁻¹(1)}, ..., x_{σ⁻¹(n)})`). -/
def permPts {E : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E) : Fin n → E :=
  fun i ↦ x (σ⁻¹ i)

/-- Unfolding of `permPts`. -/
@[simp]
theorem permPts_apply {E : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E)
    (i : Fin n) : permPts σ x i = x (σ⁻¹ i) := by rfl

/-- `permPts 1 x = x`. -/
@[simp]
theorem permPts_one {E : Type*} {n : ℕ} (x : Fin n → E) : permPts 1 x = x := by rfl

/-- Left-action composition law `permPts (σ * τ) x = permPts σ (permPts τ x)`. -/
theorem permPts_mul {E : Type*} {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    permPts (σ * τ) x = permPts σ (permPts τ x) := by
  funext i
  simp [permPts, mul_inv_rev]

/-- `permPts σ⁻¹ (permPts σ x) = x`. -/
@[simp]
theorem permPts_inv_permPts {E : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    permPts σ⁻¹ (permPts σ x) = x := by
  rw [← permPts_mul, inv_mul_cancel, permPts_one]

/-- `permPts σ (permPts σ⁻¹ x) = x`. -/
@[simp]
theorem permPts_permPts_inv {E : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    permPts σ (permPts σ⁻¹ x) = x := by
  rw [← permPts_mul, mul_inv_cancel, permPts_one]

/-- Algebra equivalence on `ℝ[x₁, ..., xₙ]` permuting vertex indices by `σ : Equiv.Perm (Fin n)`.
Its evaluation at `x` equals evaluation of the original polynomial at `permPts σ⁻¹ x` (equivalently,
evaluating at `permPts σ x` recovers evaluation at `x`). -/
noncomputable def permPolyEquiv (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n × Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n × Fin d) ℝ :=
  MvPolynomial.renameEquiv ℝ (Equiv.prodCongr σ (Equiv.refl (Fin d)))

/-- `permPolyEquiv d n 1` is the identity equivalence. -/
@[simp]
theorem permPolyEquiv_one (d n : ℕ) :
    permPolyEquiv d n 1 = AlgEquiv.refl := by
  ext p
  simp [permPolyEquiv, MvPolynomial.renameEquiv_apply]

/-- Evaluating `permPolyEquiv d n σ P` at `x` equals evaluating `P` at `permPts σ⁻¹ x`. -/
theorem aeval_permPolyEquiv (d n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (permPolyEquiv d n σ P) =
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ permPts σ⁻¹ x p.1 p.2) P := by
  rw [permPolyEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename]
  rfl

/-- Evaluating `permPolyEquiv d n σ P` at `permPts σ x` recovers evaluating `P` at `x`. -/
theorem aeval_permPolyEquiv_permPts (d n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ permPts σ x p.1 p.2)
        (permPolyEquiv d n σ P) =
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) P := by
  rw [aeval_permPolyEquiv, permPts_inv_permPts]

/-- Evaluating `P` at `permPts σ x` equals evaluating `permPolyEquiv d n σ⁻¹ P` at `x`. -/
theorem aeval_permPts (d n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    MvPolynomial.aeval (fun p : Fin n × Fin d ↦ permPts σ x p.1 p.2) P =
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) (permPolyEquiv d n σ⁻¹ P) := by
  simpa only [inv_inv] using (aeval_permPolyEquiv d n σ⁻¹ x P).symm

/-- The subalgebra `ℝ[x₁, ..., xₙ]^G` of `G`-invariant polynomials (L114). -/
noncomputable def invariantPolySubalgebra (d n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Subalgebra ℝ (MvPolynomial (Fin n × Fin d) ℝ) where
  carrier := { P | ∀ σ ∈ G, permPolyEquiv d n σ P = P }
  mul_mem' hp hq σ hσ := by rw [map_mul, hp σ hσ, hq σ hσ]
  one_mem' _ _ := map_one _
  add_mem' hp hq σ hσ := by rw [map_add, hp σ hσ, hq σ hσ]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r σ _ := AlgHom.commutes (permPolyEquiv d n σ).toAlgHom r

/-- Membership in `invariantPolySubalgebra d n G`. -/
theorem mem_invariantPolySubalgebra_iff_permPolyEquiv (d n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) (P : MvPolynomial (Fin n × Fin d) ℝ) :
    P ∈ invariantPolySubalgebra d n G ↔
      ∀ σ ∈ G, permPolyEquiv d n σ P = P :=
  Iff.rfl

/-- Characterization of `P ∈ invariantPolySubalgebra d n G` via pointwise invariance
under `permPts σ`. -/
theorem mem_invariantPolySubalgebra_iff (d n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (P : MvPolynomial (Fin n × Fin d) ℝ) :
    P ∈ invariantPolySubalgebra d n G ↔
      ∀ σ ∈ G, ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        MvPolynomial.aeval (fun p : Fin n × Fin d ↦ permPts σ x p.1 p.2) P =
          MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) P := by
  rw [mem_invariantPolySubalgebra_iff_permPolyEquiv]
  constructor
  · intro hP σ hσ x
    rw [aeval_permPts, hP σ⁻¹ (G.inv_mem hσ)]
  · intro h σ hσ
    refine MvPolynomial.funext fun z ↦ ?_
    let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun j ↦ z (i, j))
    have hz : (fun p : Fin n × Fin d ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
    rw [← MvPolynomial.aeval_eq_eval, ← hz, aeval_permPolyEquiv, h σ⁻¹ (G.inv_mem hσ) x]

/-- **Invariant pullback algebra `Inv^d_n(G)` (L112–117)**: the pullback of
`ℝ[x₁, ..., xₙ]^G` along `H^d_n : ℝ⟨1, ..., d⟩_⊔ →ₐ[ℝ] ℝ[x₁, ..., xₙ]`. -/
noncomputable def invWords (d n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :=
  (invariantPolySubalgebra d n G).comap (sigPolyHom d n)

/-- Membership in `invWords d n G` in terms of `permPolyEquiv`. -/
theorem mem_invWords_iff_permPolyEquiv (d n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ invWords d n G ↔
      ∀ σ ∈ G, permPolyEquiv d n σ (sigPolyHom d n w) = sigPolyHom d n w :=
  Iff.rfl

/-- Membership in `invWords d n G` (`1 ≤ n`) in terms of `plSig` under vertex permutations
`permPts σ x`. -/
theorem mem_invWords_iff {d n : ℕ} (hn : 1 ≤ n) (G : Subgroup (Equiv.Perm (Fin n)))
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ invWords d n G ↔
      ∀ σ ∈ G, ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        plSig hn (permPts σ x) w.ofShuffle = plSig hn x w.ofShuffle := by
  rw [invWords, Subalgebra.mem_comap, mem_invariantPolySubalgebra_iff]
  simp_rw [aeval_sigPolyHom hn]

/-- `invWords d n` is antitone in the subgroup `G`. -/
theorem invWords_antitone (d n : ℕ) :
    Antitone (invWords d n : Subgroup (Equiv.Perm (Fin n)) → _) := by
  intro G₁ G₂ hle w hw
  rw [mem_invWords_iff_permPolyEquiv] at hw ⊢
  exact fun σ hσ ↦ hw σ (hle hσ)

/-- For the trivial group `⊥`, `invWords d n ⊥ = ⊤`. -/
@[simp]
theorem invWords_bot (d n : ℕ) : invWords d n ⊥ = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  rw [mem_invWords_iff_permPolyEquiv]
  intro σ hσ
  rw [Subgroup.mem_bot.mp hσ, permPolyEquiv_one]
  rfl

end PermutationInvariants

end Papers.arxiv_2412_11283
