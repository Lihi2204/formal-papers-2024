module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867,
   https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs
public import Papers.arxiv_2409_12867.LocalTorusDensity

import Papers.arxiv_2409_12867.DimensionDichotomy
import Papers.arxiv_2409_12867.ZariskiDensity
import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import PaperLib.AlgebraicGeometry.Variety.ComplexEuclideanDensity
import PaperLib.AlgebraicGeometry.Variety.Constructible
import PaperLib.AlgebraicGeometry.Variety.ProjectionDegree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Birational Hypersurface Parametrizations for Irreducible Complex Varieties

This module provides the algebraic-geometric bridge used in Proposition 3.3 (`Decidability.lean`)
to certify irreducible components and their dimensions without external decomposition inputs,
under standard Lean axioms:

1. `localTorusDensitySumSqCond_of_dominant`: for an irreducible `d`-variety `V ⊆ ℂ^n` with
   `V ∩ 𝕊₁^n` Zariski dense in `V`, formula `(3.1)` holds along every dominant `κ : Fin d ↪ Fin n`.
2. `exists_birational_hypersurface_of_irreducible`: every irreducible `d`-variety `W ⊆ ℂ^n` with
   dominant `κ : Fin d ↪ Fin n` is the Euclidean/Zariski closure of the graph of a rational
   parametrization `((g_j / h))_{j < n}` over an irreducible hypersurface `{F(T, U) = 0, h(T) ≠ 0}`.
3. `birational_hypersurface_irreducible_dim`: conversely, any irreducible polynomial
   `F(T, U)` of `U`-degree `m ≥ 1` with `h(T) ≠ 0`, `∀ T, h(T) ≠ 0 → a_m(T) ≠ 0`, and
   `g(κ i)(T, U) = h(T) * T_i` generates a constructible rational image `C` whose Euclidean closure
   `W = closure C` is a Zariski-closed irreducible variety of complex dimension `d`.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry Filter Metric Set Topology

section BirationalHypersurface

private def optionFinEquiv (d : ℕ) : Option (Fin d) ≃ Fin (d + 1) where
  toFun
    | none => Fin.last d
    | some i => i.castSucc
  invFun j := if h : j.1 < d then some ⟨j.1, h⟩ else none
  left_inv
    | none => by simp
    | some i => by simp [i.2]
  right_inv j := by
    by_cases h : j.1 < d
    · simp [h]
    · have hj : j = Fin.last d := by ext; simp [Fin.last]; omega
      simp [hj]

/-- Equivalence between `MvPolynomial (Fin (d + 1)) R` and `Polynomial (MvPolynomial (Fin d) R)`
treating the last coordinate `Fin.last d` as the univariate indeterminate `U`. -/
noncomputable def finLastEquiv (d : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin (d + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin d) R) :=
  (MvPolynomial.renameEquiv R (optionFinEquiv d).symm).trans
    (MvPolynomial.optionEquivLeft R (Fin d))

private lemma finLastEquiv_X_last (d : ℕ) (R : Type*) [CommSemiring R] :
    finLastEquiv d R (MvPolynomial.X (Fin.last d)) = Polynomial.X := by
  have hsymm : (optionFinEquiv d).symm (Fin.last d) = none := by dsimp [optionFinEquiv]; simp
  simp [finLastEquiv, hsymm]

private lemma finLastEquiv_X_castSucc (d : ℕ) (R : Type*) [CommSemiring R] (i : Fin d) :
    finLastEquiv d R (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have hsymm : (optionFinEquiv d).symm i.castSucc = some i := by dsimp [optionFinEquiv]; simp [i.2]
  simp [finLastEquiv, hsymm]

theorem finLastEquiv_symm_X (d : ℕ) (R : Type*) [CommSemiring R] :
    (finLastEquiv d R).symm Polynomial.X = MvPolynomial.X (Fin.last d) := by
  rw [← finLastEquiv_X_last d R, AlgEquiv.symm_apply_apply]

theorem finLastEquiv_symm_C (d : ℕ) (R : Type*) [CommSemiring R] (p : MvPolynomial (Fin d) R) :
    (finLastEquiv d R).symm (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.rename_C]; exact AlgEquiv.commutes (finLastEquiv d R).symm c
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [Polynomial.C_mul, map_mul, map_mul, hp, MvPolynomial.rename_X]
    congr 1; rw [← finLastEquiv_X_castSucc d R i, AlgEquiv.symm_apply_apply]

theorem eval_finLastEquiv_eq {d : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : MvPolynomial (Fin (d + 1)) R) (T : Fin d → S) (U : S) :
    Polynomial.eval₂ (MvPolynomial.aeval T).toRingHom U (finLastEquiv d R f) =
      MvPolynomial.aeval (Fin.snoc T U) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : finLastEquiv d R (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simpa using AlgEquiv.commutes (finLastEquiv d R) c
    rw [hc, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]; congr 1
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [finLastEquiv_X_last]
    · simp [finLastEquiv_X_castSucc, Fin.snoc_castSucc]

theorem eval_finLastEquiv_symm_complex {d : ℕ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (T : Fin d → ℂ) (U : ℂ) :
    MvPolynomial.eval (Fin.snoc T U) ((finLastEquiv d ℂ).symm P) =
      (P.map (MvPolynomial.eval T)).eval U := by
  have h := eval_finLastEquiv_eq (R := ℂ) ((finLastEquiv d ℂ).symm P) T U
  rw [AlgEquiv.apply_symm_apply] at h
  simpa [MvPolynomial.aeval_def, Polynomial.eval_map] using h.symm

/-- The rational-image set `C ⊆ ℂ^n` parametrized by `(T, U) ↦ (g_j(T, U) / h(T))_{j < n}`
on `{ (T, U) | F(T, U) = 0 ∧ h(T) ≠ 0 }`. -/
def rationalImage {n d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) :
    Set (Fin n → ℂ) :=
  {z | ∃ (T : Fin d → ℂ) (U : ℂ), MvPolynomial.eval (Fin.snoc T U) F = 0 ∧
    MvPolynomial.eval T h ≠ 0 ∧
    ∀ j : Fin n, MvPolynomial.eval T h * z j = MvPolynomial.eval (Fin.snoc T U) (g j)}

theorem mem_rationalImage_iff {n d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) (z : Fin n → ℂ) :
    z ∈ rationalImage F h g ↔ ∃ (T : Fin d → ℂ) (U : ℂ),
      MvPolynomial.eval (Fin.snoc T U) F = 0 ∧ MvPolynomial.eval T h ≠ 0 ∧
      ∀ j : Fin n, MvPolynomial.eval T h * z j = MvPolynomial.eval (Fin.snoc T U) (g j) :=
  Iff.rfl

private def liftedHypersurface {d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) : Set (Fin (d + 2) → ℂ) :=
  {x | MvPolynomial.eval (Fin.init x) F = 0 ∧
    MvPolynomial.eval (Fin.init (Fin.init x)) h * x (Fin.last (d + 1)) = 1}

private noncomputable def liftedMap {n d : ℕ} (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) :
    Fin n → MvPolynomial (Fin (d + 2)) ℂ :=
  fun j ↦ MvPolynomial.rename Fin.castSucc (g j) * MvPolynomial.X (Fin.last (d + 1))

private lemma isClosed_liftedHypersurface {d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) :
    @IsClosed (Fin (d + 2) → ℂ) (affineZariskiTopology ℂ (Fin (d + 2)))
      (liftedHypersurface F h) := by
  refine isClosed_affineZariski_iff.2
    ⟨Ideal.span {MvPolynomial.rename Fin.castSucc F,
      MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) h *
        MvPolynomial.X (Fin.last (d + 1)) - 1}, ?_⟩
  symm
  ext x
  simp only [liftedHypersurface, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff,
    Ideal.mem_span_pair]
  constructor
  · rintro ⟨h1, h2⟩ p ⟨a, b, rfl⟩
    simp only [MvPolynomial.aeval_def]
    change MvPolynomial.eval x _ = 0
    simp [MvPolynomial.eval_rename, Function.comp_def,
      show (fun i : Fin (d + 1) ↦ x i.castSucc) = Fin.init x from rfl,
      show (fun i : Fin d ↦ x i.castSucc.castSucc) = Fin.init (Fin.init x) from rfl, h1, h2]
  · intro hx
    constructor
    · have h0 := hx (MvPolynomial.rename Fin.castSucc F) ⟨1, 0, by simp⟩
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, Function.comp_def,
        show (fun i : Fin (d + 1) ↦ x i.castSucc) = Fin.init x from rfl] using h0
    · have h0 := hx (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) h *
          MvPolynomial.X (Fin.last (d + 1)) - 1) ⟨0, 1, by simp⟩
      have h' : MvPolynomial.eval (Fin.init (Fin.init x)) h * x (Fin.last (d + 1)) - 1 = 0 := by
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_rename, Function.comp_def,
          show (fun i : Fin d ↦ x i.castSucc.castSucc) = Fin.init (Fin.init x) from rfl] using h0
      exact sub_eq_zero.1 h'

private lemma rationalImage_eq_polyImage {n d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) :
    rationalImage F h g =
      (fun x j ↦ MvPolynomial.aeval x (liftedMap g j)) '' liftedHypersurface F h := by
  ext y
  constructor
  · rintro ⟨T, U, hFU, hhT, hyg⟩
    refine ⟨Fin.snoc (Fin.snoc T U) (MvPolynomial.eval T h)⁻¹, ?_, ?_⟩
    · simp only [liftedHypersurface, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hFU, mul_inv_cancel₀ hhT⟩
    · ext j
      change MvPolynomial.eval (Fin.snoc (Fin.snoc T U) (MvPolynomial.eval T h)⁻¹)
        (liftedMap g j) = y j
      simp only [liftedMap, map_mul, MvPolynomial.eval_rename, Function.comp_def,
        MvPolynomial.eval_X, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hyg j]
      field_simp [hhT]
  · rintro ⟨x, ⟨hxF, hxY⟩, rfl⟩
    refine ⟨Fin.init (Fin.init x), x (Fin.last d).castSucc, ?_, ?_, ?_⟩
    · have hx_eq : Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last d).castSucc) = Fin.init x := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [Fin.init_def]
        · simp [Fin.snoc_castSucc, Fin.init_def]
      rwa [hx_eq]
    · intro h0; rw [h0, zero_mul] at hxY; exact one_ne_zero hxY.symm
    · intro j
      have hx_eq : Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last d).castSucc) = Fin.init x := by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [Fin.init_def]
        · simp [Fin.snoc_castSucc, Fin.init_def]
      rw [hx_eq]
      change MvPolynomial.eval (Fin.init (Fin.init x)) h *
        MvPolynomial.eval x (liftedMap g j) = MvPolynomial.eval (Fin.init x) (g j)
      simp only [liftedMap, map_mul, MvPolynomial.eval_rename, Function.comp_def,
        MvPolynomial.eval_X]
      rw [show (fun i : Fin (d + 1) ↦ x i.castSucc) = Fin.init x from rfl]
      calc MvPolynomial.eval (Fin.init (Fin.init x)) h *
            (MvPolynomial.eval (Fin.init x) (g j) * x (Fin.last (d + 1)))
          = MvPolynomial.eval (Fin.init x) (g j) *
              (MvPolynomial.eval (Fin.init (Fin.init x)) h * x (Fin.last (d + 1))) := by ring
        _ = MvPolynomial.eval (Fin.init x) (g j) := by rw [hxY, mul_one]

private lemma isConstructible_rationalImage {n d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) :
    @Topology.IsConstructible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n))
      (rationalImage F h g) := by
  rw [rationalImage_eq_polyImage]
  exact isConstructible_affineZariski_image_polynomialMap (liftedMap g)
    (isConstructible_affineZariski_of_isClosed (isClosed_liftedHypersurface F h))

private lemma zariskiHomeomorph_perm_bw {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    IsHomeomorph (fun x : Fin n → ℂ ↦ fun i ↦ x (σ i)) := by
  let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
  let pMap : Equiv.Perm (Fin n) → (Fin n → ℂ) → (Fin n → ℂ) := fun τ x i ↦ x (τ i)
  have hcont : ∀ τ : Equiv.Perm (Fin n), Continuous (pMap τ) := fun τ ↦ by
    rw [continuous_iff_isClosed]
    intro S hS
    obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hS
    refine isClosed_affineZariski_iff.2
      ⟨Ideal.span ((MvPolynomial.rename τ) '' (I : Set (MvPolynomial (Fin n) ℂ))), ?_⟩
    ext x
    rw [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff,
      Ideal.span]
    constructor
    · intro hx q hq
      have h := hx (MvPolynomial.rename τ q) (Submodule.subset_span ⟨q, hq, rfl⟩)
      change MvPolynomial.eval (fun i ↦ x (τ i)) q = 0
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
    { toFun := pMap σ
      invFun := pMap σ.symm
      left_inv := fun x ↦ by ext i; simp [pMap]
      right_inv := fun x ↦ by ext i; simp [pMap]
      continuous_toFun := hcont σ
      continuous_invFun := hcont σ.symm }
  exact h.isHomeomorph

/-- If `V ⊆ ℂ^n` is an irreducible `d`-variety with `V ∩ 𝕊₁^n` Zariski dense in `V`, then
`localTorusDensitySumSqCond κ V` holds for *every* dominant injective `κ : Fin d ↪ Fin n`. -/
theorem localTorusDensitySumSqCond_of_dominant {n d : ℕ} {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (κ : Fin d ↪ Fin n) (hdom : IsDominantProj V κ)
    (hzd : ZariskiDenseIn (V ∩ unitTorus n) V) :
    localTorusDensitySumSqCond κ V := by
  have hd : d ≤ n := by
    have hc := Fintype.card_le_of_injective κ κ.injective
    simpa using hc
  classical
  let e₁ : Fin d ≃ {j : Fin n // j.1 < d} :=
    { toFun := fun i ↦ ⟨Fin.castLE hd i, i.2⟩
      invFun := fun j ↦ ⟨j.1.1, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e₂ : Fin d ≃ {j : Fin n // j ∈ Set.range κ} := Equiv.ofInjective κ κ.injective
  let σ : Equiv.Perm (Fin n) := Equiv.extendSubtype (e₁.symm.trans e₂)
  have hσ_cast : ∀ i : Fin d, σ (Fin.castLE hd i) = κ i := fun i ↦ by
    have hm : (Fin.castLE hd i).1 < d := i.2
    dsimp [σ]
    rw [Equiv.extendSubtype_apply_of_mem _ (Fin.castLE hd i) hm]
    rfl
  let pMap : (Fin n → ℂ) → (Fin n → ℂ) := fun x j ↦ x (σ j)
  let pInv : (Fin n → ℂ) → (Fin n → ℂ) := fun y j ↦ y (σ.symm j)
  have hp_left : ∀ x, pInv (pMap x) = x := fun x ↦ by ext j; simp [pMap, pInv]
  have hp_right : ∀ y, pMap (pInv y) = y := fun y ↦ by ext j; simp [pMap, pInv]
  let V' : Set (Fin n → ℂ) := pMap '' V
  have hhomeo := zariskiHomeomorph_perm_bw σ
  have hcl_img : ∀ S : Set (Fin n → ℂ),
      MvPolynomial.zariskiClosure ℂ (pMap '' S) = pMap '' MvPolynomial.zariskiClosure ℂ S := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    intro S
    rw [← closure_affineZariski_eq_zariskiClosure, ← closure_affineZariski_eq_zariskiClosure]
    exact (hhomeo.homeomorph.image_closure S).symm
  have hV'_cl : IsAlgebraicVariety V' := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    rw [isAlgebraicVariety_def]
    exact hhomeo.isClosedMap V (isAlgebraicVariety_def V ▸ hV_closed)
  have hV'_irr : IsIrreducibleVariety V' := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    rw [isIrreducibleVariety_def]
    exact (isIrreducibleVariety_def V ▸ hV_irr).image pMap hhomeo.continuous.continuousOn
  have hV'_dim : complexDim V' = (d : WithBot ℕ∞) := by
    let _ : TopologicalSpace (Fin n → ℂ) := affineZariskiTopology ℂ (Fin n)
    let eSub : {x // x ∈ V} ≃ₜ {y // y ∈ V'} :=
      { toFun := fun x ↦ ⟨pMap x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨pInv y.1, by
          obtain ⟨x, hx, hyx⟩ := y.2; rw [← hyx, hp_left]; exact hx⟩
        left_inv := fun x ↦ Subtype.ext (hp_left x.1)
        right_inv := fun y ↦ Subtype.ext (hp_right y.1)
        continuous_toFun := (hhomeo.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ ⟨x.1, x.2, rfl⟩
        continuous_invFun :=
          ((zariskiHomeomorph_perm_bw σ.symm).continuous.comp continuous_subtype_val).subtype_mk
            fun y ↦ by
              dsimp only [Function.comp_apply]
              obtain ⟨x, hx, hyx⟩ := y.2
              rw [← hyx]
              change pInv (pMap x) ∈ V
              rw [hp_left]
              exact hx }
    rw [complexDim_def, ← eSub.isHomeomorph.topologicalKrullDim_eq, ← complexDim_def, hV_dim]
  have hdom' : IsDominantProj V' (Fin.castLE hd) := by
    rw [isDominantProj_def]
    have himg : coordProj (Fin.castLE hd) '' V' = coordProj κ '' V := by
      ext z; simp only [V', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
        exact ⟨x, hxV, funext fun i ↦ by simp [coordProj_apply, pMap, hσ_cast]⟩
      · rintro ⟨x, hxV, rfl⟩
        exact ⟨pMap x, ⟨x, hxV, rfl⟩, funext fun i ↦ by simp [coordProj_apply, pMap, hσ_cast]⟩
    rw [himg]
    exact isDominantProj_def V κ ▸ hdom
  have hut_img : V' ∩ unitTorus n = pMap '' (V ∩ unitTorus n) := by
    ext y; simp only [V', Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hxV, rfl⟩, hyT⟩
      refine ⟨x, ⟨hxV, mem_unitTorus_iff.2 fun j ↦ ?_⟩, rfl⟩
      simpa [pMap] using (mem_unitTorus_iff.1 hyT) (σ.symm j)
    · rintro ⟨x, ⟨hxV, hxT⟩, rfl⟩
      exact ⟨⟨x, hxV, rfl⟩, mem_unitTorus_iff.2 fun j ↦ (mem_unitTorus_iff.1 hxT) (σ j)⟩
  have hzd' : ZariskiDenseIn (V' ∩ unitTorus n) V' := by
    rw [zariskiDenseIn_def, hut_img, hcl_img]
    exact ⟨Set.image_mono Set.inter_subset_left,
      Set.image_mono (zariskiDenseIn_def (V ∩ unitTorus n) V ▸ hzd).2⟩
  obtain ⟨y₀, hy₀, ε, hε, hlift⟩ := (localTorusDensitySumSqCond_def _ _).1
    ((proposition_3_5_castLE_sumSq hd hV'_cl hV'_irr hV'_dim hdom').1 hzd')
  rw [hut_img] at hy₀
  obtain ⟨x₀, hx₀, rfl⟩ := hy₀
  rw [localTorusDensitySumSqCond_def]
  refine ⟨x₀, hx₀, ε, hε, fun z hz hsum ↦ ?_⟩
  have hsum' : (∑ i : Fin d, Complex.normSq (z i - pMap x₀ (Fin.castLE hd i))) < ε := by
    simpa [pMap, hσ_cast] using hsum
  obtain ⟨y, hy, hyz⟩ := hlift z hz hsum'
  rw [hut_img] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, hx, ?_⟩
  ext i
  have hi := congrFun hyz i
  simpa [coordProj_apply, pMap, hσ_cast] using hi

private lemma finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma exists_poly_clear_denom {R K₀ : Type*} [CommRing R] [IsDomain R]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀] (P : Polynomial K₀) :
    ∃ (d : R) (Q : Polynomial R),
      d ≠ 0 ∧ Q.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ d) * P := by
  classical
  have hex : ∀ k : ℕ, ∃ (n d : R), d ≠ 0 ∧
      algebraMap R K₀ d * P.coeff k = algebraMap R K₀ n := fun k ↦ by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (P.coeff k)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨a, b, hb0, ?_⟩
    rw [← hab, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
  choose n_fn d_fn hd_ne hnd using hex
  let s := Finset.range (P.natDegree + 1)
  let D : R := ∏ i ∈ s, d_fn i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hd_ne i
  let coeffQ : ℕ → R := fun k ↦
    if hk : k ∈ s then n_fn k * ∏ i ∈ s.erase k, d_fn i else 0
  let Q : Polynomial R := ∑ k ∈ s, Polynomial.monomial k (coeffQ k)
  refine ⟨D, Q, hD0, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ s
  · have hcoeff : Q.coeff k = coeffQ k := by
      dsimp only [Q]
      rw [finset_sum_coeff, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk.symm]
      · intro hnk; exact absurd hk hnk
    rw [hcoeff]
    simp only [coeffQ, hk, ↓reduceDIte, map_mul, map_prod]
    have hD_split : algebraMap R K₀ D =
        algebraMap R K₀ (d_fn k) * ∏ i ∈ s.erase k, algebraMap R K₀ (d_fn i) := by
      simp only [D, map_prod, ← Finset.mul_prod_erase s (fun i ↦ algebraMap R K₀ (d_fn i)) hk]
    rw [hD_split, mul_assoc, mul_left_comm, hnd k, mul_comm (algebraMap R K₀ (n_fn k))]
  · have hk_gt : P.natDegree < k := by
      simp only [s, Finset.mem_range, not_lt] at hk; omega
    have hcoeff : Q.coeff k = 0 := by
      dsimp only [Q]
      rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [Polynomial.coeff_monomial, hbk.symm]
    rw [hcoeff, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero]

private lemma polynomial_primitive_of_irreducible_natDegree_pos {R : Type*} [CommRing R]
    [IsDomain R] {f : Polynomial R} (hf_irr : Irreducible f) (hf_deg : 1 ≤ f.natDegree) :
    f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨g, hg⟩
  rcases hf_irr.isUnit_or_isUnit hg with hu | hu
  · exact Polynomial.isUnit_C.1 hu
  · exfalso
    have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hle : f.natDegree ≤ g.natDegree := by
      rw [hg]; exact Polynomial.natDegree_C_mul_le r g
    omega

private lemma exists_irreducible_factor_associated_of_map {R K₀ : Type*} [CommRing R]
    [Field K₀] [Algebra R K₀] [IsFractionRing R K₀] [WfDvdMonoid (Polynomial R)]
    {P : Polynomial K₀} (hP_irr : Irreducible P) {D₀ : R} (hD₀ : D₀ ≠ 0)
    {F₀ : Polynomial R} (hF₀ : F₀.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ D₀) * P) :
    ∃ F : Polynomial R, Irreducible F ∧ Associated (F.map (algebraMap R K₀)) P := by
  have hD_map : algebraMap R K₀ D₀ ≠ 0 :=
    fun h ↦ hD₀ ((IsFractionRing.injective R K₀) (h.trans (map_zero _).symm))
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hF₀
    exact absurd hF₀.symm (mul_ne_zero (Polynomial.C_ne_zero.2 hD_map) hP_irr.ne_zero)
  obtain ⟨S, hS_irr, hS_assoc⟩ := WfDvdMonoid.exists_factors F₀ hF₀_ne
  let φ : Polynomial R →+* Polynomial K₀ := Polynomial.mapRingHom (algebraMap R K₀)
  have hS_prod_assoc : Associated (S.map φ).prod P := by
    have h1 : Associated (φ S.prod) (φ F₀) := hS_assoc.map φ
    rw [map_multiset_prod] at h1
    change Associated (S.map φ).prod (F₀.map (algebraMap R K₀)) at h1
    rw [hF₀] at h1
    have hunit : IsUnit (Polynomial.C (algebraMap R K₀ D₀)) :=
      Polynomial.isUnit_C.2 (IsUnit.mk0 _ hD_map)
    exact h1.trans (associated_unit_mul_left _ _ hunit)
  have haux : ∀ (T : Multiset (Polynomial R)),
      (∀ f ∈ T, Irreducible f) → Associated (T.map φ).prod P →
        ∃ f ∈ T, Associated (φ f) P := by
    intro T
    induction T using Multiset.induction_on with
    | empty =>
      intro _ hassoc
      exact absurd (hassoc.isUnit_iff.1 isUnit_one) hP_irr.not_isUnit
    | @cons a T ih =>
      intro hT hassoc
      rw [Multiset.map_cons, Multiset.prod_cons] at hassoc
      by_cases ha_unit : IsUnit (φ a)
      · have hT' : Associated (T.map φ).prod P :=
          ((associated_unit_mul_left (T.map φ).prod (φ a) ha_unit).symm).trans hassoc
        obtain ⟨f, hfT, hf⟩ := ih (fun g hg ↦ hT g (Multiset.mem_cons_of_mem hg)) hT'
        exact ⟨f, Multiset.mem_cons_of_mem hfT, hf⟩
      · have hdvd : φ a ∣ P := dvd_trans (dvd_mul_right _ _) hassoc.dvd
        rcases hP_irr.dvd_iff.1 hdvd with ha | ha
        · exact absurd ha ha_unit
        · exact ⟨a, Multiset.mem_cons_self a T, ha.symm⟩
  obtain ⟨F, hFS, hF_assoc⟩ := haux S hS_irr hS_prod_assoc
  exact ⟨F, hS_irr F hFS, hF_assoc⟩

private lemma polynomial_dvd_of_map_fractionRing_dvd {R K₀ : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    {F N : Polynomial R} (hF_prim : F.IsPrimitive)
    (hdvd : F.map (algebraMap R K₀) ∣ N.map (algebraMap R K₀)) :
    F ∣ N := by
  classical
  rcases hdvd with ⟨Q_K, hQ_K⟩
  obtain ⟨d, Q_R, hd0, hQ_R⟩ := exists_poly_clear_denom (R := R) (K₀ := K₀) Q_K
  have hEq : Polynomial.C d * N = F * Q_R := by
    apply Polynomial.map_injective (algebraMap R K₀) (IsFractionRing.injective R K₀)
    simp only [Polynomial.map_mul, Polynomial.map_C, hQ_R]
    rw [hQ_K]
    ring
  have hstep : ∀ (S : Multiset R) (d' : R) (Q' : Polynomial R),
      (∀ p ∈ S, Prime p) → Associated S.prod d' →
      Polynomial.C d' * N = F * Q' → F ∣ N := by
    intro S
    induction S using Multiset.induction_on with
    | empty =>
      intro d' Q' _ hassoc hEq'
      rw [Multiset.prod_zero] at hassoc
      obtain ⟨u, hu⟩ := hassoc.symm
      have hdu : IsUnit d' := isUnit_iff_exists_inv.2 ⟨u, hu⟩
      let uinv : R := ((hdu.unit⁻¹ : Rˣ) : R)
      refine ⟨Polynomial.C uinv * Q', ?_⟩
      calc N = Polynomial.C (uinv * d') * N := by
            have : uinv * d' = 1 := by
              change ((hdu.unit⁻¹ : Rˣ) : R) * (hdu.unit : R) = 1
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [this, map_one, one_mul]
        _ = Polynomial.C uinv * (Polynomial.C d' * N) := by
            rw [map_mul, mul_assoc]
        _ = F * (Polynomial.C uinv * Q') := by rw [hEq']; ring
    | @cons p S ih =>
      intro d' Q' hS hassoc hEq'
      have hp_prime : Prime p := hS p (Multiset.mem_cons_self p S)
      have hp_ne : p ≠ 0 := hp_prime.ne_zero
      have hp_mem : p ∣ (p ::ₘ S).prod := by
        rw [Multiset.prod_cons]; exact dvd_mul_right p S.prod
      have hpdvd : p ∣ d' := hp_mem.trans hassoc.dvd
      rcases hpdvd with ⟨d'', rfl⟩
      let I : Ideal R := Ideal.span {p}
      have hI_prime : I.IsPrime := (Ideal.span_singleton_prime hp_ne).2 hp_prime
      let _ : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
      let π := Ideal.Quotient.mk I
      have hF_mod_ne : F.map π ≠ 0 := by
        intro h0
        have hc : ∀ k, p ∣ F.coeff k := fun k ↦ by
          have hk : π (F.coeff k) = 0 := by
            rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
          exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
        have hCp : Polynomial.C p ∣ F := by
          refine ⟨∑ k ∈ Finset.range (F.natDegree + 1),
            Polynomial.monomial k (Classical.choose (hc k)), ?_⟩
          ext k
          rw [Polynomial.coeff_C_mul, finset_sum_coeff]
          simp_rw [Polynomial.coeff_monomial]
          by_cases hk : k < F.natDegree + 1
          · rw [Finset.sum_eq_single k]
            · simp [← Classical.choose_spec (hc k)]
            · intro b _ hbk; simp [hbk]
            · intro hnk; exact absurd (Finset.mem_range.2 hk) hnk
          · have hgt : F.natDegree < k := by omega
            rw [Finset.sum_eq_zero, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            intro b hb
            have hbk : b ≠ k := fun h ↦ hk (h ▸ Finset.mem_range.1 hb)
            simp [hbk]
        exact hp_prime.not_isUnit (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.1 hF_prim p hCp)
      have hprod_mod : F.map π * Q'.map π = 0 := by
        rw [← Polynomial.map_mul, ← hEq', Polynomial.map_mul, Polynomial.map_C]
        have hp0 : π (p * d'') = 0 := by
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl), zero_mul]
        simp [hp0]
      have hQ_mod0 : Q'.map π = 0 := (mul_eq_zero.1 hprod_mod).resolve_left hF_mod_ne
      have hCpQ : Polynomial.C p ∣ Q' := by
        have hc : ∀ k, p ∣ Q'.coeff k := fun k ↦ by
          have hk : π (Q'.coeff k) = 0 := by
            rw [← Polynomial.coeff_map, hQ_mod0, Polynomial.coeff_zero]
          exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
        refine ⟨∑ k ∈ Finset.range (Q'.natDegree + 1),
          Polynomial.monomial k (Classical.choose (hc k)), ?_⟩
        ext k
        rw [Polynomial.coeff_C_mul, finset_sum_coeff]
        simp_rw [Polynomial.coeff_monomial]
        by_cases hk : k < Q'.natDegree + 1
        · rw [Finset.sum_eq_single k]
          · simp [← Classical.choose_spec (hc k)]
          · intro b _ hbk; simp [hbk]
          · intro hnk; exact absurd (Finset.mem_range.2 hk) hnk
        · have hgt : Q'.natDegree < k := by omega
          rw [Finset.sum_eq_zero, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          intro b hb
          have hbk : b ≠ k := fun h ↦ hk (h ▸ Finset.mem_range.1 hb)
          simp [hbk]
      rcases hCpQ with ⟨Q'', rfl⟩
      have hEq'' : Polynomial.C d'' * N = F * Q'' := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.2 hp_ne)
        calc Polynomial.C p * (Polynomial.C d'' * N) = Polynomial.C (p * d'') * N := by
              rw [map_mul, mul_assoc]
          _ = F * (Polynomial.C p * Q'') := hEq'
          _ = Polynomial.C p * (F * Q'') := by ring
      have hassoc'' : Associated S.prod d'' := by
        rw [Multiset.prod_cons] at hassoc
        obtain ⟨u, hu⟩ := hassoc
        refine ⟨u, ?_⟩
        exact mul_left_cancel₀ hp_ne (by calc p * (S.prod * (u : R)) = (p * S.prod) * u := by ring
          _ = p * d'' := hu)
      exact ih d'' Q'' (fun q hq ↦ hS q (Multiset.mem_cons_of_mem hq)) hassoc'' hEq''
  obtain ⟨S, hS_irr, hS_assoc⟩ := WfDvdMonoid.exists_factors d hd0
  exact hstep S d Q_R (fun p hp ↦ (UniqueFactorizationMonoid.irreducible_iff_prime).1 (hS_irr p hp))
    hS_assoc hEq

private lemma eval_clearNum {n d : ℕ} (h : MvPolynomial (Fin d) ℂ)
    (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) (q : MvPolynomial (Fin n) ℂ) :
    let M := q.totalDegree
    let Nq : MvPolynomial (Fin (d + 1)) ℂ :=
      ∑ s ∈ q.support, MvPolynomial.C (q.coeff s) *
        (MvPolynomial.rename Fin.castSucc h) ^ (M - s.sum fun _ e ↦ e) *
        ∏ j : Fin n, g j ^ (s j)
    ∀ (T : Fin d → ℂ) (U : ℂ) (z : Fin n → ℂ),
      (∀ j, MvPolynomial.eval T h * z j = MvPolynomial.eval (Fin.snoc T U) (g j)) →
      MvPolynomial.eval (Fin.snoc T U) Nq =
        (MvPolynomial.eval T h) ^ M * MvPolynomial.eval z q := by
  intro M Nq T U z hz
  have hsum : MvPolynomial.eval (Fin.snoc T U) Nq =
      ∑ s ∈ q.support, q.coeff s * (MvPolynomial.eval T h) ^ (M - s.sum fun _ e ↦ e) *
        ∏ j : Fin n, (MvPolynomial.eval (Fin.snoc T U) (g j)) ^ (s j) := by
    simp only [Nq, map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval_C,
      MvPolynomial.eval_rename, Function.comp_def, Fin.snoc_castSucc]
  rw [hsum]
  conv_rhs => rhs; rw [MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hprod : ∏ j : Fin n, (MvPolynomial.eval (Fin.snoc T U) (g j)) ^ (s j) =
      (MvPolynomial.eval T h) ^ (s.sum fun _ e ↦ e) * ∏ j : Fin n, (z j) ^ (s j) := by
    have h1 : ∏ j : Fin n, (MvPolynomial.eval (Fin.snoc T U) (g j)) ^ (s j) =
        ∏ j : Fin n, ((MvPolynomial.eval T h) ^ (s j) * (z j) ^ (s j)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [← hz j, mul_pow]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [Finsupp.sum_fintype]
  have hle : (s.sum fun _ e ↦ e) ≤ M := MvPolynomial.le_totalDegree hs
  rw [hprod]
  have hpow : (MvPolynomial.eval T h) ^ (M - s.sum fun _ e ↦ e) *
      (MvPolynomial.eval T h) ^ (s.sum fun _ e ↦ e) = (MvPolynomial.eval T h) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc q.coeff s * (MvPolynomial.eval T h) ^ (M - s.sum fun _ e ↦ e) *
        ((MvPolynomial.eval T h) ^ (s.sum fun _ e ↦ e) * ∏ j : Fin n, z j ^ s j)
      = q.coeff s * ((MvPolynomial.eval T h) ^ (M - s.sum fun _ e ↦ e) *
          (MvPolynomial.eval T h) ^ (s.sum fun _ e ↦ e)) * ∏ j : Fin n, z j ^ s j := by ring
    _ = (MvPolynomial.eval T h) ^ M * (q.coeff s * ∏ j : Fin n, z j ^ s j) := by
          rw [hpow]; ring

/-- **Forward Birational Hypersurface Parametrization**: every irreducible variety `W ⊆ ℂ^n` of
complex dimension `d` with dominant `κ : Fin d ↪ Fin n` admits an irreducible hypersurface
`F(T, U) = 0` (`U`-degree `m ≥ 1`, leading `U`-coeff `a_m`) and rational functions `g_j / h` such
that `h ≠ 0`, `∀ T, h(T) ≠ 0 → a_m(T) ≠ 0`, `g(κ i) = h * T_i`, and
`W = closure (rationalImage F h g)`. -/
theorem exists_birational_hypersurface_of_irreducible {n d : ℕ} {W : Set (Fin n → ℂ)}
    (hW_closed : IsAlgebraicVariety W) (hW_irr : IsIrreducibleVariety W)
    (hW_dim : complexDim W = (d : WithBot ℕ∞))
    (κ : Fin d ↪ Fin n) (hdom : IsDominantProj W κ) :
    ∃ (F : MvPolynomial (Fin (d + 1)) ℂ) (h : MvPolynomial (Fin d) ℂ)
      (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) (m : ℕ),
      1 ≤ m ∧
      Irreducible F ∧
      (finLastEquiv d ℂ F).natDegree = m ∧
      h ≠ 0 ∧
      (∀ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 →
        MvPolynomial.eval T (finLastEquiv d ℂ F).leadingCoeff ≠ 0) ∧
      (∀ j : Fin n, (finLastEquiv d ℂ (g j)).natDegree ≤ m) ∧
      (∀ i : Fin d, ∀ (T : Fin d → ℂ) (U : ℂ),
        MvPolynomial.eval (Fin.snoc T U) (g (κ i)) = MvPolynomial.eval T h * T i) ∧
      rationalImage F h g ⊆ W ∧
      W ⊆ closure (rationalImage F h g) := by
  classical
  let I : Ideal (MvPolynomial (Fin n) ℂ) := MvPolynomial.vanishingIdeal ℂ W
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducibleVariety_def W ▸ hW_irr)
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let R := MvPolynomial (Fin d) ℂ
  let K₀ := FractionRing R
  let L := FractionRing A
  have hinj : Function.Injective (affineProjPullback W κ) := by
    refine affineProjPullback_injective_iff.2 ?_
    have himg : ((fun x i ↦ x (κ i)) '' W) = coordProj κ '' W := by
      ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;>
        exact ⟨x, hx, funext fun i ↦ by rw [coordProj_apply]⟩
    rwa [himg, ← isDominantProj_def]
  let mapKL : K₀ →+* L :=
    IsFractionRing.map (K := K₀) (L := L) (j := (affineProjPullback W κ).toRingHom) hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have _ : FiniteDimensional K₀ L :=
    finiteDimensional_fractionRing_of_dominant (isAlgebraicVariety_def W ▸ hW_closed)
      (isIrreducibleVariety_def W ▸ hW_irr) (complexDim_def W ▸ hW_dim) hinj
  have hchar0 : CharZero K₀ := by
    refine ⟨fun a b hab ↦ ?_⟩
    have h0 : algebraMap ℂ K₀ (a : ℂ) = algebraMap ℂ K₀ (b : ℂ) := by
      simpa [map_natCast] using hab
    have hinjC : Function.Injective (algebraMap ℂ K₀) := RingHom.injective (algebraMap ℂ K₀)
    exact Nat.cast_injective (hinjC h0)
  have _ : Algebra.IsAlgebraic K₀ L := Algebra.IsAlgebraic.of_finite K₀ L
  obtain ⟨u, hu⟩ := Field.exists_primitive_element K₀ L
  let P_u : Polynomial K₀ := minpoly K₀ u
  have hu_int : IsIntegral K₀ u := (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  have hP_irr : Irreducible P_u := minpoly.irreducible hu_int
  have hP_deg : 1 ≤ P_u.natDegree := minpoly.natDegree_pos hu_int
  obtain ⟨D₀, F₀, hD₀, hF₀⟩ := exists_poly_clear_denom (R := R) P_u
  obtain ⟨F_poly, hF_poly_irr, hF_poly_assoc⟩ :=
    exists_irreducible_factor_associated_of_map (R := R) (K₀ := K₀) hP_irr hD₀ hF₀
  have hF_natDeg_eq : F_poly.natDegree = P_u.natDegree := by
    have hdeg_eq : (F_poly.map (algebraMap R K₀)).natDegree = P_u.natDegree := by
      rcases hF_poly_assoc with ⟨v, hv⟩
      rw [← hv]
      have hv0 : (v : Polynomial K₀) ≠ 0 := v.ne_zero
      have hv_deg : (v : Polynomial K₀).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit v.isUnit
      have hne : F_poly.map (algebraMap R K₀) ≠ 0 := fun h0 ↦
        hF_poly_irr.ne_zero (Polynomial.map_injective _ (IsFractionRing.injective R K₀)
          (h0.trans (Polynomial.map_zero _).symm))
      rw [Polynomial.natDegree_mul hne hv0, hv_deg, add_zero]
    rw [← hdeg_eq, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K₀)]
  have hF_poly_deg : 1 ≤ F_poly.natDegree := hF_natDeg_eq ▸ hP_deg
  have hF_poly_prim : F_poly.IsPrimitive :=
    polynomial_primitive_of_irreducible_natDegree_pos hF_poly_irr hF_poly_deg
  let xbar : Fin n → L := fun j ↦ algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.X j))
  have hgen : ∀ j : Fin n, ∃ (d_j : R) (p_j : Polynomial R),
      d_j ≠ 0 ∧
      Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u p_j =
        mapKL (algebraMap R K₀ d_j) * xbar j ∧
      p_j.natDegree ≤ P_u.natDegree ∧
      (∀ i : Fin d, κ i = j → d_j = 1 ∧ p_j = Polynomial.C (MvPolynomial.X i)) := fun j ↦ by
    by_cases hj : ∃ i : Fin d, κ i = j
    · obtain ⟨i, hij⟩ := hj
      refine ⟨1, Polynomial.C (MvPolynomial.X i), one_ne_zero, ?_, ?_, fun i' hi' ↦ ?_⟩
      · simp only [Polynomial.eval₂_C, RingHom.comp_apply, map_one, one_mul]
        have hmap : mapKL (algebraMap R K₀ (MvPolynomial.X i)) = xbar (κ i) := by
          dsimp [mapKL, IsFractionRing.map, xbar]
          rw [IsLocalization.map_eq]
          have h0 : (affineProjPullback W ⇑κ : MvPolynomial (Fin d) ℂ →+* _) (MvPolynomial.X i) =
              Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ W) (MvPolynomial.X (κ i)) :=
            affineProjPullback_X W ⇑κ i
          rw [h0]
        rw [hmap, hij]
      · simp
      · have : i' = i := κ.injective (hi'.trans hij.symm)
        subst this
        exact ⟨rfl, rfl⟩
    · have hxmem : xbar j ∈ Algebra.adjoin K₀ ({u} : Set L) := by
        have hadj := (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic (R := K₀) u)).symm
        change xbar j ∈ (Algebra.adjoin K₀ ({u} : Set L) : Set L)
        rw [hadj, hu]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hxmem
      obtain ⟨q_j₀, hq_j₀⟩ := hxmem
      let q_j := q_j₀ % P_u
      have hq_j : Polynomial.aeval u q_j = xbar j := by
        have hdiv := congrArg (Polynomial.aeval u) (EuclideanDomain.div_add_mod q_j₀ P_u)
        have hPu0 : Polynomial.aeval u P_u = 0 := minpoly.aeval K₀ u
        rw [map_add, map_mul, hPu0, zero_mul, zero_add] at hdiv
        exact hdiv.trans hq_j₀
      have hq_deg : q_j.natDegree ≤ P_u.natDegree := by
        by_cases h0 : q_j = 0
        · simp [h0]
        · exact (Polynomial.natDegree_lt_natDegree h0
            (Polynomial.degree_mod_lt q_j₀ (minpoly.ne_zero hu_int))).le
      obtain ⟨d_j, p_j, hd_j0, hp_j⟩ := exists_poly_clear_denom (R := R) q_j
      have hp_deg : p_j.natDegree ≤ P_u.natDegree := by
        have h1 : p_j.natDegree ≤ q_j.natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K₀) p_j, hp_j]
          exact Polynomial.natDegree_C_mul_le _ _
        exact h1.trans hq_deg
      refine ⟨d_j, p_j, hd_j0, ?_, hp_deg, fun i hi ↦ absurd ⟨i, hi⟩ hj⟩
      have h1 : Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u p_j =
          Polynomial.aeval u (p_j.map (algebraMap R K₀)) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [h1, hp_j, map_mul, Polynomial.aeval_C]
      change mapKL (algebraMap R K₀ d_j) * Polynomial.aeval u q_j = _
      rw [hq_j]
  choose d_fn p_fn hd_fn hp_fn hp_deg hκ_fn using hgen
  let h : R := F_poly.leadingCoeff * ∏ j : Fin n, d_fn j
  have hF_ne0 : F_poly ≠ 0 := hF_poly_irr.ne_zero
  have hlead0 : F_poly.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF_ne0
  have hh0 : h ≠ 0 := mul_ne_zero hlead0 (Finset.prod_ne_zero_iff.2 fun j _ ↦ hd_fn j)
  let g_poly : Fin n → Polynomial R := fun j ↦
    Polynomial.C (F_poly.leadingCoeff * ∏ k ∈ Finset.univ.erase j, d_fn k) * p_fn j
  let F : MvPolynomial (Fin (d + 1)) ℂ := (finLastEquiv d ℂ).symm F_poly
  let g : Fin n → MvPolynomial (Fin (d + 1)) ℂ := fun j ↦ (finLastEquiv d ℂ).symm (g_poly j)
  refine ⟨F, h, g, F_poly.natDegree, hF_poly_deg, ?_, ?_, hh0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun hu ↦ hF_poly_irr.not_isUnit
        (by simpa [F] using hu.map (finLastEquiv d ℂ).toRingHom),
      fun {a b} hab ↦ ?_⟩
    have h1 : F_poly = finLastEquiv d ℂ a * finLastEquiv d ℂ b := by
      simpa [F, map_mul] using congrArg (finLastEquiv d ℂ) hab
    rcases hF_poly_irr.isUnit_or_isUnit h1 with ha | hb
    · exact Or.inl (by
        simpa [AlgEquiv.symm_apply_apply] using ha.map (finLastEquiv d ℂ).symm.toRingHom)
    · exact Or.inr (by
        simpa [AlgEquiv.symm_apply_apply] using hb.map (finLastEquiv d ℂ).symm.toRingHom)
  · simp [F]
  · intro T hT
    have hdvd : F_poly.leadingCoeff ∣ h := ⟨∏ j : Fin n, d_fn j, rfl⟩
    rcases hdvd with ⟨q, hq⟩
    have h1 : MvPolynomial.eval T h =
        MvPolynomial.eval T F_poly.leadingCoeff * MvPolynomial.eval T q := by
      rw [hq, map_mul]
    rw [finLastEquiv d ℂ |>.apply_symm_apply]
    intro h0
    rw [h0, zero_mul] at h1
    exact hT h1
  · intro j
    dsimp [g, g_poly]
    rw [AlgEquiv.apply_symm_apply]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hp_deg j).trans hF_natDeg_eq.symm.le)
  · intro i T U
    have hκi := hκ_fn (κ i) i rfl
    have hprod : F_poly.leadingCoeff * ∏ k ∈ Finset.univ.erase (κ i), d_fn k = h := by
      have hmul := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) d_fn (Finset.mem_univ (κ i))
      rw [hκi.1, one_mul] at hmul
      dsimp [h]
      rw [← hmul]
    have hgκ : g (κ i) = MvPolynomial.rename Fin.castSucc h * MvPolynomial.X (Fin.castSucc i) := by
      dsimp [g, g_poly]
      rw [hprod, hκi.2, ← Polynomial.C_mul, finLastEquiv_symm_C, map_mul, MvPolynomial.rename_X]
    rw [hgκ, map_mul, MvPolynomial.eval_rename, Function.comp_def, MvPolynomial.eval_X]
    simp [Fin.snoc_castSucc]
  · have hAlg : ∀ j : Fin n,
        Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u (g_poly j) =
          mapKL (algebraMap R K₀ h) * xbar j := fun j ↦ by
      dsimp [g_poly, h]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hp_fn j, RingHom.comp_apply]
      have hsplit : ∏ k : Fin n, d_fn k = d_fn j * ∏ k ∈ Finset.univ.erase j, d_fn k :=
        (Finset.mul_prod_erase Finset.univ d_fn (Finset.mem_univ j)).symm
      rw [hsplit]
      simp only [map_mul]
      ring
    have hNq_eval_L : ∀ q : MvPolynomial (Fin n) ℂ,
        let M := q.totalDegree
        let Nq : MvPolynomial (Fin (d + 1)) ℂ :=
          ∑ s ∈ q.support, MvPolynomial.C (q.coeff s) *
            (MvPolynomial.rename Fin.castSucc h) ^ (M - s.sum fun _ e ↦ e) *
            ∏ j : Fin n, g j ^ (s j)
        Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u (finLastEquiv d ℂ Nq) =
          (mapKL (algebraMap R K₀ h)) ^ M * algebraMap A L (Ideal.Quotient.mk I q) := by
      intro q M Nq
      let ψ : MvPolynomial (Fin (d + 1)) ℂ →+* L :=
        (Polynomial.eval₂RingHom (mapKL.comp (algebraMap R K₀)) u).comp (finLastEquiv d ℂ).toRingHom
      change ψ Nq = _
      have hC : ∀ c : ℂ, ψ (MvPolynomial.C c) = algebraMap ℂ L c := fun c ↦ by
        have hcc : finLastEquiv d ℂ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
          AlgEquiv.commutes (finLastEquiv d ℂ) c
        change Polynomial.eval₂ _ u (finLastEquiv d ℂ (MvPolynomial.C c)) = algebraMap ℂ L c
        rw [hcc, Polynomial.eval₂_C, RingHom.comp_apply]
        change mapKL (algebraMap R K₀ (algebraMap ℂ R c)) = algebraMap ℂ L c
        dsimp [mapKL, IsFractionRing.map]
        rw [IsLocalization.map_eq, RingHom.coe_coe, (affineProjPullback W ⇑κ).commutes c]
        exact (IsScalarTower.algebraMap_apply ℂ A L c).symm
      have hH : ψ (MvPolynomial.rename Fin.castSucc h) = mapKL (algebraMap R K₀ h) := by
        change Polynomial.eval₂ _ u (finLastEquiv d ℂ (MvPolynomial.rename Fin.castSucc h)) = _
        rw [← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply, Polynomial.eval₂_C,
          RingHom.comp_apply]
      have hG : ∀ j : Fin n, ψ (g j) = mapKL (algebraMap R K₀ h) * xbar j := fun j ↦ by
        dsimp [g]; change Polynomial.eval₂ _ u (finLastEquiv d ℂ ((finLastEquiv d ℂ).symm _)) = _
        rw [AlgEquiv.apply_symm_apply]; exact hAlg j
      dsimp [Nq]
      rw [map_sum]
      have hterm : ∀ s ∈ q.support,
          ψ (MvPolynomial.C (q.coeff s) *
            (MvPolynomial.rename Fin.castSucc h) ^ (M - s.sum fun _ e ↦ e) *
            ∏ j : Fin n, g j ^ (s j)) =
          (mapKL (algebraMap R K₀ h)) ^ M *
            (algebraMap ℂ L (q.coeff s) * ∏ j : Fin n, (xbar j) ^ (s j)) := fun s hs ↦ by
        simp only [map_mul, map_pow, map_prod, hC, hH, hG]
        have hp1 : ∏ j : Fin n, (mapKL (algebraMap R K₀ h) * xbar j) ^ (s j) =
            (mapKL (algebraMap R K₀ h)) ^ (s.sum fun _ e ↦ e) *
              ∏ j : Fin n, (xbar j) ^ (s j) := by
          have h1 : ∏ j : Fin n, (mapKL (algebraMap R K₀ h) * xbar j) ^ (s j) =
              ∏ j : Fin n, ((mapKL (algebraMap R K₀ h)) ^ (s j) * (xbar j) ^ (s j)) :=
            Finset.prod_congr rfl fun j _ ↦ mul_pow _ _ _
          rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          congr 1; simp [Finsupp.sum_fintype]
        have hpow : (mapKL (algebraMap R K₀ h)) ^ (M - s.sum fun _ e ↦ e) *
            (mapKL (algebraMap R K₀ h)) ^ (s.sum fun _ e ↦ e) =
            (mapKL (algebraMap R K₀ h)) ^ M := by
          rw [← pow_add, Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)]
        rw [hp1, mul_assoc (algebraMap ℂ L (q.coeff s)), ← mul_assoc _ _ (∏ j, xbar j ^ s j),
          hpow, ← mul_assoc, mul_comm (algebraMap ℂ L _), mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hq_eq : ∀ q' : MvPolynomial (Fin n) ℂ,
          algebraMap A L (Ideal.Quotient.mk I q') = MvPolynomial.aeval xbar q' := fun q' ↦ by
        rw [MvPolynomial.aeval_def, ← RingHom.comp_apply]
        induction q' using MvPolynomial.induction_on with
        | C c =>
          change algebraMap A L (algebraMap ℂ A c) = _
          simp [IsScalarTower.algebraMap_apply ℂ A L]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a j ha => simp [map_mul, ha, xbar]
      rw [hq_eq q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hNq_dvd : ∀ q : MvPolynomial (Fin n) ℂ, q ∈ I →
        F ∣ (∑ s ∈ q.support, MvPolynomial.C (q.coeff s) *
          (MvPolynomial.rename Fin.castSucc h) ^ (q.totalDegree - s.sum fun _ e ↦ e) *
          ∏ j : Fin n, g j ^ (s j)) := by
      intro q hqI
      let M := q.totalDegree
      let Nq : MvPolynomial (Fin (d + 1)) ℂ :=
        ∑ s ∈ q.support, MvPolynomial.C (q.coeff s) *
          (MvPolynomial.rename Fin.castSucc h) ^ (M - s.sum fun _ e ↦ e) *
          ∏ j : Fin n, g j ^ (s j)
      let Nq_poly : Polynomial R := finLastEquiv d ℂ Nq
      have hNq_L := hNq_eval_L q
      have hI_q : Ideal.Quotient.mk I q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hqI
      simp only [hI_q, map_zero, mul_zero] at hNq_L
      have hP_dvd : P_u ∣ Nq_poly.map (algebraMap R K₀) := by
        apply minpoly.dvd
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hNq_L
      have hF_dvd_K : F_poly.map (algebraMap R K₀) ∣ Nq_poly.map (algebraMap R K₀) :=
        hF_poly_assoc.dvd.trans hP_dvd
      have hF_dvd_R : F_poly ∣ Nq_poly :=
        polynomial_dvd_of_map_fractionRing_dvd hF_poly_prim hF_dvd_K
      rcases hF_dvd_R with ⟨Q, hQ⟩
      refine ⟨(finLastEquiv d ℂ).symm Q, (finLastEquiv d ℂ).injective ?_⟩
      change Nq_poly = (finLastEquiv d ℂ) (F * (finLastEquiv d ℂ).symm Q)
      rw [map_mul (finLastEquiv d ℂ)]; dsimp only [F]
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; exact hQ
    constructor
    · intro z hzC
      obtain ⟨T, U, hFU, hhT, hzg⟩ := hzC
      have hzero : ∀ q ∈ I, MvPolynomial.eval z q = 0 := fun q hqI ↦ by
        obtain ⟨Q, hQ⟩ := hNq_dvd q hqI
        have h1 := eval_clearNum h g q T U z hzg
        rw [hQ, map_mul, hFU, zero_mul] at h1
        have hpow : (MvPolynomial.eval T h) ^ q.totalDegree ≠ 0 := pow_ne_zero _ hhT
        exact (mul_eq_zero.1 h1.symm).resolve_left hpow
      obtain ⟨J, hJ⟩ := isClosed_affineZariski_iff.1 (isAlgebraicVariety_def W ▸ hW_closed)
      have hJ_le : J ≤ I := fun q hq x hx ↦ (hJ ▸ hx) q hq
      exact hJ ▸ fun q hq ↦ by simpa [MvPolynomial.aeval_def] using hzero q (hJ_le hq)
    · have hW_sub_zar : W ⊆ MvPolynomial.zariskiClosure ℂ (rationalImage F h g) := by
        intro z hzW
        rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
        intro q hqC
        change MvPolynomial.eval z q = 0
        let M := q.totalDegree
        let Nq : MvPolynomial (Fin (d + 1)) ℂ :=
          ∑ s ∈ q.support, MvPolynomial.C (q.coeff s) *
            (MvPolynomial.rename Fin.castSucc h) ^ (M - s.sum fun _ e ↦ e) *
            ∏ j : Fin n, g j ^ (s j)
        have hvan : ∀ x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span ({F} : Set _)),
            MvPolynomial.eval x ((MvPolynomial.rename Fin.castSucc h) * Nq) = 0 := by
          intro x hx
          have hxF : MvPolynomial.eval x F = 0 := by
            have := hx F (Ideal.subset_span rfl)
            simpa [MvPolynomial.aeval_def] using this
          let T : Fin d → ℂ := fun i ↦ x i.castSucc
          let U : ℂ := x (Fin.last d)
          have hx_snoc : Fin.snoc T U = x := by
            ext j
            refine Fin.lastCases (by simp [U]) (fun i ↦ by simp [T, Fin.snoc_castSucc]) j
          rw [← hx_snoc, map_mul, MvPolynomial.eval_rename, Function.comp_def]
          simp only [Fin.snoc_castSucc]
          by_cases hhT : MvPolynomial.eval T h = 0
          · rw [hhT, zero_mul]
          · let y : Fin n → ℂ :=
              fun j ↦ MvPolynomial.eval (Fin.snoc T U) (g j) / MvPolynomial.eval T h
            have hyC : y ∈ rationalImage F h g := ⟨T, U, hx_snoc ▸ hxF, hhT, fun j ↦
              mul_div_cancel₀ _ hhT⟩
            have hqy : MvPolynomial.eval y q = 0 := by
              have := hqC y hyC
              simpa [MvPolynomial.aeval_def] using this
            have hNq0 := eval_clearNum h g q T U y (fun j ↦ mul_div_cancel₀ _ hhT)
            rw [hqy, mul_zero] at hNq0
            rw [hNq0, mul_zero]
        have hrad : ((MvPolynomial.rename Fin.castSucc h) * Nq) ∈
            (Ideal.span ({F} : Set _)).radical := by
          have hsub : ((MvPolynomial.rename Fin.castSucc h) * Nq) ∈
              MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ (Ideal.span ({F} : Set _))) :=
            fun x hx ↦ hvan x hx
          rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hsub
        rcases hrad with ⟨r, hr⟩
        have hF_irred : Irreducible F :=
          (MulEquiv.irreducible_iff (finLastEquiv d ℂ).symm.toMulEquiv).2 hF_poly_irr
        have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.1 hF_irred
        have hSpan_prime : (Ideal.span ({F} : Set _)).IsPrime :=
          (Ideal.span_singleton_prime hF_irred.ne_zero).2 hF_prime
        have hmem_span : (MvPolynomial.rename Fin.castSucc h) * Nq ∈ Ideal.span ({F} : Set _) :=
          hSpan_prime.mem_of_pow_mem r hr
        have hF_dvd_prod : F ∣ (MvPolynomial.rename Fin.castSucc h) * Nq :=
          Ideal.mem_span_singleton.1 hmem_span
        have hF_not_dvd_h : ¬ (F ∣ MvPolynomial.rename Fin.castSucc h) := by
          intro hdvd
          have hdvd_poly : F_poly ∣ Polynomial.C h := by
            rcases hdvd with ⟨Q, hQ⟩
            refine ⟨finLastEquiv d ℂ Q, ?_⟩
            have h1 := congrArg (finLastEquiv d ℂ) hQ
            dsimp only [F] at h1
            rw [← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply, map_mul (finLastEquiv d ℂ),
              AlgEquiv.apply_symm_apply] at h1
            exact h1
          have hdeg_le : F_poly.natDegree ≤ (Polynomial.C h).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd_poly (Polynomial.C_ne_zero.2 hh0)
          rw [Polynomial.natDegree_C] at hdeg_le
          omega
        have hF_dvd_Nq : F ∣ Nq := (hF_prime.dvd_or_dvd hF_dvd_prod).resolve_left hF_not_dvd_h
        have hNq_poly_dvd : F_poly ∣ finLastEquiv d ℂ Nq := by
          rcases hF_dvd_Nq with ⟨Q, hQ⟩
          refine ⟨finLastEquiv d ℂ Q, ?_⟩
          have h1 := congrArg (finLastEquiv d ℂ) hQ
          dsimp only [F] at h1
          rw [map_mul (finLastEquiv d ℂ), AlgEquiv.apply_symm_apply] at h1
          exact h1
        have hNq_L0 :
            Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u (finLastEquiv d ℂ Nq) = 0 := by
          rcases hNq_poly_dvd with ⟨Q, hQ⟩
          rw [hQ, Polynomial.eval₂_mul]
          have hF_u0 : Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u F_poly = 0 := by
            have h1 : Polynomial.eval₂ (mapKL.comp (algebraMap R K₀)) u F_poly =
                Polynomial.aeval u (F_poly.map (algebraMap R K₀)) := by
              rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
            rw [h1]
            have hdvd : P_u ∣ F_poly.map (algebraMap R K₀) := hF_poly_assoc.symm.dvd
            rcases hdvd with ⟨Q', hQ'⟩
            rw [hQ', map_mul, minpoly.aeval, zero_mul]
          rw [hF_u0, zero_mul]
        rw [hNq_eval_L q] at hNq_L0
        have hh_L0 : mapKL (algebraMap R K₀ h) ≠ 0 := fun h0 ↦
          hh0 (IsFractionRing.injective R K₀ (mapKL.injective (by simpa using h0)))
        have hq_A0 : Ideal.Quotient.mk I q = 0 := IsFractionRing.injective A L <|
          ((mul_eq_zero.1 hNq_L0).resolve_left (pow_ne_zero _ hh_L0)).trans (map_zero _).symm
        exact (Ideal.Quotient.eq_zero_iff_mem.1 hq_A0) z hzW
      intro z hzW
      rw [closure_eq_zariskiClosure_of_isConstructible_complex
        (isConstructible_rationalImage F h g)]
      exact hW_sub_zar hzW

private lemma liftedHypersurface_irreducible {d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ) (m : ℕ) (hm : 1 ≤ m) (hF_irr : Irreducible F)
    (hF_deg : (finLastEquiv d ℂ F).natDegree = m) (hh0 : h ≠ 0)
    (hU'_ne : (liftedHypersurface F h).Nonempty) :
    @IsIrreducible (Fin (d + 2) → ℂ) (affineZariskiTopology ℂ (Fin (d + 2)))
      (liftedHypersurface F h) := by
  classical
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal]
  refine ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hU'_ne
    have h1 : (1 : MvPolynomial (Fin (d + 2)) ℂ) ∈
        MvPolynomial.vanishingIdeal ℂ (liftedHypersurface F h) := htop ▸ Submodule.mem_top
    simpa using h1 x₀ hx₀
  · let H : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.rename Fin.castSucc h
    let clearY : MvPolynomial (Fin (d + 2)) ℂ → MvPolynomial (Fin (d + 1)) ℂ := fun r ↦
      let R_poly := finLastEquiv (d + 1) ℂ r
      ∑ k ∈ Finset.range (R_poly.natDegree + 1), R_poly.coeff k * H ^ (R_poly.natDegree - k)
    have hclear_eval : ∀ (r : MvPolynomial (Fin (d + 2)) ℂ) (x : Fin (d + 2) → ℂ),
        x ∈ liftedHypersurface F h →
        MvPolynomial.eval (Fin.init x) (clearY r) =
          (MvPolynomial.eval (Fin.init x) H) ^ (finLastEquiv (d + 1) ℂ r).natDegree *
            MvPolynomial.eval x r := fun r x hx ↦ by
      let R_poly := finLastEquiv (d + 1) ℂ r
      let tu := Fin.init x
      let y := x (Fin.last (d + 1))
      have hx_snoc : Fin.snoc tu y = x := by
        ext j
        exact Fin.lastCases (by simp [y]) (fun i ↦ by simp [tu, Fin.snoc_castSucc, Fin.init_def]) j
      have hHY : MvPolynomial.eval tu H * y = 1 := by
        have hsub : tu ∘ Fin.castSucc = Fin.init (Fin.init x) := rfl
        simpa [H, MvPolynomial.eval_rename, hsub] using hx.2
      have hr_eval : MvPolynomial.eval x r =
          ∑ k ∈ Finset.range (R_poly.natDegree + 1),
            MvPolynomial.eval tu (R_poly.coeff k) * y ^ k := by
        rw [← hx_snoc]
        have h1 := eval_finLastEquiv_eq (R := ℂ) r tu y
        change Polynomial.eval₂ (MvPolynomial.aeval tu).toRingHom y R_poly =
          MvPolynomial.eval (Fin.snoc tu y) r at h1
        have heq_hom : (MvPolynomial.aeval tu).toRingHom = MvPolynomial.eval tu := by ext <;> simp
        rw [← h1, heq_hom, ← Polynomial.eval_map, Polynomial.eval_eq_sum_range'
          (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.coeff_map]
      rw [hr_eval, Finset.mul_sum]; simp only [clearY, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ R_poly.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hpow : (MvPolynomial.eval tu H) ^ k *
          (MvPolynomial.eval tu H) ^ (R_poly.natDegree - k) =
          (MvPolynomial.eval tu H) ^ R_poly.natDegree := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]
      calc MvPolynomial.eval tu (R_poly.coeff k) * (MvPolynomial.eval tu H) ^ (R_poly.natDegree - k)
          = MvPolynomial.eval tu (R_poly.coeff k) *
              (MvPolynomial.eval tu H) ^ (R_poly.natDegree - k) *
              (MvPolynomial.eval tu H * y) ^ k := by rw [hHY, one_pow, mul_one]
        _ = (MvPolynomial.eval tu H) ^ R_poly.natDegree *
              (MvPolynomial.eval tu (R_poly.coeff k) * y ^ k) := by rw [mul_pow, ← hpow]; ring
    have hvan_prod : ∀ tu ∈ MvPolynomial.zeroLocus ℂ (Ideal.span ({F} : Set _)),
        MvPolynomial.eval tu (H * clearY p * clearY q) = 0 := fun tu htu ↦ by
      have hFtu : MvPolynomial.eval tu F = 0 := by
        simpa [MvPolynomial.aeval_def] using htu F (Ideal.subset_span rfl)
      by_cases hHtu : MvPolynomial.eval tu H = 0
      · simp [hHtu]
      · let y : ℂ := (MvPolynomial.eval tu H)⁻¹
        let x : Fin (d + 2) → ℂ := Fin.snoc tu y
        have hx : x ∈ liftedHypersurface F h := by
          refine ⟨by simpa [x] using hFtu, ?_⟩
          have hsub : MvPolynomial.eval (Fin.init tu) h = MvPolynomial.eval tu H := by
            simp [H, MvPolynomial.eval_rename, Function.comp_def, Fin.init_def]
          simpa [x, y, hsub] using mul_inv_cancel₀ hHtu
        have hpqx : MvPolynomial.eval x p * MvPolynomial.eval x q = 0 := by
          simpa [MvPolynomial.aeval_def] using hpq x hx
        have hp' := hclear_eval p x hx
        have hq' := hclear_eval q x hx
        simp only [x, Fin.init_snoc] at hp' hq'
        rw [map_mul, map_mul, hp', hq']
        calc MvPolynomial.eval tu H *
              ((MvPolynomial.eval tu H) ^ (finLastEquiv (d + 1) ℂ p).natDegree *
                MvPolynomial.eval x p) *
              ((MvPolynomial.eval tu H) ^ (finLastEquiv (d + 1) ℂ q).natDegree *
                MvPolynomial.eval x q)
            = MvPolynomial.eval tu H *
                (MvPolynomial.eval tu H) ^ (finLastEquiv (d + 1) ℂ p).natDegree *
                (MvPolynomial.eval tu H) ^ (finLastEquiv (d + 1) ℂ q).natDegree *
                (MvPolynomial.eval x p * MvPolynomial.eval x q) := by ring
          _ = 0 := by rw [hpqx, mul_zero]
    have hrad : H * clearY p * clearY q ∈ (Ideal.span ({F} : Set _)).radical := by
      have hsub : H * clearY p * clearY q ∈
          MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ (Ideal.span ({F} : Set _))) :=
        fun tu htu ↦ hvan_prod tu htu
      rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hsub
    rcases hrad with ⟨r, hr⟩
    have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.1 hF_irr
    have hSpan_prime : (Ideal.span ({F} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime hF_irr.ne_zero).2 hF_prime
    have hF_dvd_prod : F ∣ H * clearY p * clearY q :=
      Ideal.mem_span_singleton.1 (hSpan_prime.mem_of_pow_mem r hr)
    have hF_not_dvd_H : ¬ (F ∣ H) := by
      rintro ⟨Q, hQ⟩
      have hdvd_poly : finLastEquiv d ℂ F ∣ Polynomial.C h := ⟨finLastEquiv d ℂ Q, by
        have h1 := congrArg (finLastEquiv d ℂ) hQ
        rw [map_mul] at h1
        have hH_eq : finLastEquiv d ℂ H = Polynomial.C h := by
          dsimp [H]; rw [← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply]
        rwa [hH_eq] at h1⟩
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_poly (Polynomial.C_ne_zero.2 hh0)
      rw [Polynomial.natDegree_C, hF_deg] at hdeg_le; omega
    have hF_dvd_pq : F ∣ clearY p * clearY q := by
      rw [mul_assoc] at hF_dvd_prod
      exact (hF_prime.dvd_or_dvd hF_dvd_prod).resolve_left hF_not_dvd_H
    have hmem_of_dvd : ∀ s : MvPolynomial (Fin (d + 2)) ℂ,
        F ∣ clearY s → s ∈ MvPolynomial.vanishingIdeal ℂ (liftedHypersurface F h) :=
      fun s ⟨Q, hQ⟩ x hx ↦ by
        change MvPolynomial.aeval x s = 0
        rw [MvPolynomial.aeval_def]
        have hev := hclear_eval s x hx
        have hF0 : MvPolynomial.eval (Fin.init x) F = 0 := hx.1
        rw [hQ, map_mul, hF0, zero_mul] at hev
        have hH0 : MvPolynomial.eval (Fin.init x) H ≠ 0 := by
          intro h0
          have h1 := hx.2
          have h2 : MvPolynomial.eval (Fin.init (Fin.init x)) h =
              MvPolynomial.eval (Fin.init x) H := by
            simp [H, MvPolynomial.eval_rename, Function.comp_def, Fin.init_def]
          rw [h2, h0, zero_mul] at h1
          exact one_ne_zero h1.symm
        exact (mul_eq_zero.1 hev.symm).resolve_left (pow_ne_zero _ hH0)
    rcases hF_prime.dvd_or_dvd hF_dvd_pq with hp_dvd | hq_dvd
    · exact Or.inl (hmem_of_dvd p hp_dvd)
    · exact Or.inr (hmem_of_dvd q hq_dvd)

private lemma isAlgebraic_top_of_adjoin_eq_top {E K : Type*} [Field E] [Field K] [Algebra E K]
    {α : K} (hα : IsIntegral E α) (htop : IntermediateField.adjoin E ({α} : Set K) = ⊤) :
    Algebra.IsAlgebraic E K := by
  let F_adj : IntermediateField E K := IntermediateField.adjoin E ({α} : Set K)
  have hK_alg : Algebra.IsAlgebraic E F_adj := IntermediateField.isAlgebraic_adjoin_simple hα
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ F_adj := by dsimp [F_adj]; rw [htop]; trivial
  obtain ⟨p, hp0, hp⟩ := hK_alg.isAlgebraic (⟨x, hx⟩ : F_adj)
  refine ⟨p, hp0, ?_⟩
  have hval := congrArg F_adj.val hp
  rw [map_zero] at hval
  rwa [← Polynomial.aeval_algHom_apply F_adj.val (⟨x, hx⟩ : F_adj) p] at hval

private lemma trdeg_le_of_adjoin_isAlgebraic {K_U : Type} [Field K_U] [Algebra ℂ K_U] {d : ℕ}
    (t : Fin d → K_U)
    (hE_K : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range t)) K_U) :
    Algebra.trdeg ℂ K_U ≤ (d : Cardinal) := by
  let R₀ : Subalgebra ℂ K_U := Algebra.adjoin ℂ (Set.range t)
  let E : IntermediateField ℂ K_U := IntermediateField.adjoin ℂ (Set.range t)
  have hR₀_le_E : R₀ ≤ E.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin ℂ (Set.range t)
  let _ : Algebra R₀ E := (Subalgebra.inclusion hR₀_le_E).toAlgebra
  have _ : IsScalarTower R₀ E K_U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hR₀_E : Algebra.IsAlgebraic R₀ E := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff ℂ t x.1).1 x.2
    have haev : ∀ q : MvPolynomial (Fin d) ℂ, MvPolynomial.aeval t q ∈ R₀ := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simpa only [map_add] using R₀.add_mem ha hb
      | mul_X a i ha =>
        simpa only [map_mul, MvPolynomial.aeval_X] using
          R₀.mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)
    let r₀ : R₀ := ⟨MvPolynomial.aeval t r, haev r⟩
    let s₀ : R₀ := ⟨MvPolynomial.aeval t s, haev s⟩
    by_cases hs0 : s₀ = 0
    · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ?_⟩
      have hs_eq : MvPolynomial.aeval t s = 0 := congrArg Subtype.val hs0
      have hx0 : (x : K_U) = 0 := by rw [hrs, hs_eq, div_zero]
      exact (algebraMap E K_U).injective (by simpa using hx0)
    · refine ⟨Polynomial.C s₀ * Polynomial.X - Polynomial.C r₀, fun h0 ↦ hs0 ?_, ?_⟩
      · simpa [Polynomial.coeff_C] using congrArg (fun p : Polynomial R₀ ↦ p.coeff 1) h0
      · apply (algebraMap E K_U).injective
        have hs_ne : (s₀ : K_U) ≠ 0 := fun h ↦ hs0 (Subtype.ext h)
        have hEq : (s₀ : K_U) * (x : K_U) - (r₀ : K_U) = 0 := by
          dsimp [r₀, s₀]; rw [hrs, mul_div_cancel₀ _ hs_ne, sub_self]
        simpa [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          ← IsScalarTower.algebraMap_apply R₀ E K_U] using hEq
  have _ : Algebra.IsAlgebraic R₀ K_U := Algebra.IsAlgebraic.trans R₀ E K_U
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range t)).trans
    (Cardinal.mk_range_le.trans_eq (by rw [Cardinal.mk_fintype, Fintype.card_fin]))

private lemma birational_hypersurface_dim_le {n d : ℕ}
    (F : MvPolynomial (Fin (d + 1)) ℂ) (h : MvPolynomial (Fin d) ℂ)
    (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) (m : ℕ) (hF_deg : (finLastEquiv d ℂ F).natDegree = m)
    (hlead : ∀ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 →
      MvPolynomial.eval T (finLastEquiv d ℂ F).leadingCoeff ≠ 0)
    (hU'_ne : (liftedHypersurface F h).Nonempty)
    (hU'_irr : @IsIrreducible (Fin (d + 2) → ℂ) (affineZariskiTopology ℂ (Fin (d + 2)))
      (liftedHypersurface F h))
    (W : Set (Fin n → ℂ)) (hW_zar : W = MvPolynomial.zariskiClosure ℂ (rationalImage F h g))
    (hW_cl : IsAlgebraicVariety W) (hW_irr : IsIrreducibleVariety W) :
    complexDim W ≤ (d : WithBot ℕ∞) := by
  classical
  let I_W := MvPolynomial.vanishingIdeal ℂ W
  let I_U := MvPolynomial.vanishingIdeal ℂ (liftedHypersurface F h)
  have hIW_prime : I_W.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (isIrreducibleVariety_def W ▸ hW_irr)
  have hIU_prime : I_U.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hU'_irr
  let A_W := MvPolynomial (Fin n) ℂ ⧸ I_W
  let A_U := MvPolynomial (Fin (d + 2)) ℂ ⧸ I_U
  let _ : IsDomain A_W := (Ideal.Quotient.isDomain_iff_prime I_W).2 hIW_prime
  let _ : IsDomain A_U := (Ideal.Quotient.isDomain_iff_prime I_U).2 hIU_prime
  let K_W := FractionRing A_W
  let K_U := FractionRing A_U
  have haeval_comp : ∀ (x : Fin (d + 2) → ℂ) (q : MvPolynomial (Fin n) ℂ),
      MvPolynomial.aeval x (MvPolynomial.aeval (liftedMap g) q) =
        MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval x (liftedMap g j)) q := fun x q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ha]
  have hvan_iff : ∀ q : MvPolynomial (Fin n) ℂ,
      q ∈ I_W ↔ MvPolynomial.aeval (liftedMap g) q ∈ I_U := fun q ↦ by
    have hW_eq : W = MvPolynomial.zariskiClosure ℂ
        ((fun x j ↦ MvPolynomial.aeval x (liftedMap g j)) '' liftedHypersurface F h) := by
      rw [hW_zar, ← rationalImage_eq_polyImage]
    dsimp [I_W, I_U]
    rw [hW_eq]
    constructor
    · intro hq x hx
      have hx_img : (fun j ↦ MvPolynomial.aeval x (liftedMap g j)) ∈
          (fun x j ↦ MvPolynomial.aeval x (liftedMap g j)) '' liftedHypersurface F h :=
        ⟨x, hx, rfl⟩
      have hmem := hq (fun j ↦ MvPolynomial.aeval x (liftedMap g j)) <| by
        rw [← closure_affineZariski_eq_zariskiClosure]
        exact @subset_closure (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) _ _ hx_img
      change MvPolynomial.aeval x (MvPolynomial.aeval (liftedMap g) q) = 0
      rw [haeval_comp]; exact hmem
    · intro hq z hz
      rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff] at hz
      exact hz q fun y ⟨x, hx, hy⟩ ↦ by
        subst hy
        have hmem := hq x hx
        change MvPolynomial.aeval x (MvPolynomial.aeval (liftedMap g) q) = 0 at hmem
        rwa [haeval_comp] at hmem
  let φ_hom : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A_U :=
    (Ideal.Quotient.mkₐ ℂ I_U).comp (MvPolynomial.aeval (liftedMap g))
  let φ : A_W →ₐ[ℂ] A_U := Ideal.Quotient.liftₐ I_W φ_hom fun q hq ↦
    Ideal.Quotient.eq_zero_iff_mem.2 ((hvan_iff q).1 hq)
  have hφ_inj : Function.Injective (φ : A_W →+* A_U) :=
    (injective_iff_map_eq_zero _).2 fun a ha ↦ by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2
        ((hvan_iff q).2 (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  let φK_ring : K_W →+* K_U :=
    IsFractionRing.map (K := K_W) (L := K_U) (j := (φ : A_W →+* A_U)) hφ_inj
  have hφK_comm : ∀ c : ℂ, φK_ring (algebraMap ℂ K_W c) = algebraMap ℂ K_U c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ A_W K_W c, IsScalarTower.algebraMap_apply ℂ A_U K_U c]
    dsimp [φK_ring, IsFractionRing.map]; rw [IsLocalization.map_eq, RingHom.coe_coe, φ.commutes]
  let φK : K_W →ₐ[ℂ] K_U := { φK_ring with commutes' := hφK_comm }
  have htr_le : Algebra.trdeg ℂ K_W ≤ Algebra.trdeg ℂ K_U :=
    _root_.trdeg_le_of_injective φK (RingHom.injective φK_ring)
  let xbarU : Fin (d + 2) → K_U := fun j ↦
    algebraMap A_U K_U (Ideal.Quotient.mk I_U (MvPolynomial.X j))
  let t : Fin d → K_U := fun i ↦ xbarU i.castSucc.castSucc
  let E : IntermediateField ℂ K_U := IntermediateField.adjoin ℂ (Set.range t)
  have hE_eval : ∀ p : MvPolynomial (Fin d) ℂ,
      algebraMap A_U K_U (Ideal.Quotient.mk I_U
        (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p)) ∈ E := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.rename_C]
      change algebraMap A_U K_U (algebraMap ℂ A_U c) ∈ E
      rw [← IsScalarTower.algebraMap_apply ℂ A_U K_U c]; exact E.algebraMap_mem c
    | add a b ha hb => simp only [map_add]; exact E.add_mem ha hb
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.rename_X, Function.comp_def]
      exact E.mul_mem ha (IntermediateField.subset_adjoin ℂ (Set.range t) ⟨i, rfl⟩)
  let H_pol : MvPolynomial (Fin (d + 2)) ℂ := MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) h
  have hY_mem_E : xbarU (Fin.last (d + 1)) ∈ E := by
    have hsub1 : Ideal.Quotient.mk I_U (H_pol * MvPolynomial.X (Fin.last (d + 1)) - 1) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.2; intro x hx
      change MvPolynomial.eval x (H_pol * MvPolynomial.X (Fin.last (d + 1)) - 1) = 0
      simp only [H_pol, map_sub, map_mul, map_one, MvPolynomial.eval_rename,
        Function.comp_def, MvPolynomial.eval_X]
      have hsub : (fun i : Fin d ↦ x (i.castSucc.castSucc)) = Fin.init (Fin.init x) := rfl
      rw [hsub, hx.2, sub_self]
    have hmul1 :
        algebraMap A_U K_U (Ideal.Quotient.mk I_U H_pol) * xbarU (Fin.last (d + 1)) = 1 := by
      have h2 : algebraMap A_U K_U (Ideal.Quotient.mk I_U
          (H_pol * MvPolynomial.X (Fin.last (d + 1)) - 1)) = 0 := by rw [hsub1, map_zero]
      simpa [xbarU, sub_eq_zero] using h2
    rw [eq_inv_of_mul_eq_one_right hmul1]; exact E.inv_mem (hE_eval h)
  have hU_alg_E : IsAlgebraic E (xbarU (Fin.last d).castSucc) := by
    let F_poly := finLastEquiv d ℂ F
    let φE : MvPolynomial (Fin d) ℂ →+* E :=
      { toFun := fun p ↦
          ⟨algebraMap A_U K_U (Ideal.Quotient.mk I_U
            (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p)), hE_eval p⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ ↦ by ext; simp [map_mul]
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp [map_add] }
    let Q_E : Polynomial E := F_poly.map φE
    have hQ_ne0 : Q_E ≠ 0 := by
      intro h0
      have hlead_eq : Q_E.coeff m = 0 := by rw [h0, Polynomial.coeff_zero]
      have hlead_φE : Q_E.coeff m = φE F_poly.leadingCoeff := by
        dsimp [Q_E]; rw [Polynomial.coeff_map, ← hF_deg]; rfl
      rw [hlead_φE] at hlead_eq
      have hlead_I : MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) F_poly.leadingCoeff ∈ I_U :=
        Ideal.Quotient.eq_zero_iff_mem.1 (IsFractionRing.injective A_U K_U
          ((congrArg Subtype.val hlead_eq).trans (map_zero _).symm))
      obtain ⟨x₀, hx₀⟩ := hU'_ne
      have hh_ne : MvPolynomial.eval (Fin.init (Fin.init x₀)) h ≠ 0 := fun h0' ↦ by
        have h1 := hx₀.2; rw [h0', zero_mul] at h1; exact one_ne_zero h1.symm
      have ha0 := hlead_I x₀ hx₀
      change MvPolynomial.eval x₀ _ = 0 at ha0
      simp only [MvPolynomial.eval_rename, Function.comp_def] at ha0
      exact hlead (Fin.init (Fin.init x₀)) hh_ne ha0
    refine ⟨Q_E, hQ_ne0, ?_⟩
    rw [Polynomial.aeval_def]
    have heval_eq : Polynomial.eval₂ (algebraMap E K_U) (xbarU (Fin.last d).castSucc) Q_E =
        algebraMap A_U K_U (Ideal.Quotient.mk I_U (MvPolynomial.rename Fin.castSucc F)) := by
      dsimp [Q_E, F_poly]; rw [Polynomial.eval₂_map]
      have heq := eval_finLastEquiv_eq (R := ℂ) (S := K_U) F t (xbarU (Fin.last d).castSucc)
      have hcomp : (algebraMap E K_U).comp φE = (MvPolynomial.aeval t).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change algebraMap A_U K_U (Ideal.Quotient.mk I_U
            (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) (MvPolynomial.C c))) =
            MvPolynomial.aeval t (MvPolynomial.C c)
          rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]
          change algebraMap A_U K_U (algebraMap ℂ A_U c) = algebraMap ℂ K_U c
          exact (IsScalarTower.algebraMap_apply ℂ A_U K_U c).symm
        · intro i; simp [RingHom.comp_apply, φE, t, xbarU]
      rw [hcomp, heq]
      have hsnoc : Fin.snoc t (xbarU (Fin.last d).castSucc) =
          fun j : Fin (d + 1) ↦ xbarU j.castSucc :=
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp [t, Fin.snoc_castSucc]) j
      rw [hsnoc]
      suffices hren : ∀ q : MvPolynomial (Fin (d + 1)) ℂ,
          algebraMap A_U K_U (Ideal.Quotient.mk I_U (MvPolynomial.rename Fin.castSucc q)) =
            MvPolynomial.aeval (fun j : Fin (d + 1) ↦ xbarU j.castSucc) q from (hren F).symm
      intro q; induction q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]
        change algebraMap A_U K_U (algebraMap ℂ A_U c) = algebraMap ℂ K_U c
        rw [← IsScalarTower.algebraMap_apply ℂ A_U K_U]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => simp [ha, xbarU]
    rw [heval_eq]
    have hF_I : MvPolynomial.rename Fin.castSucc F ∈ I_U := fun x hx ↦ by
      change MvPolynomial.eval x (MvPolynomial.rename Fin.castSucc F) = 0
      rw [MvPolynomial.eval_rename]; exact hx.1
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hF_I, map_zero]
  have hE_K_alg : Algebra.IsAlgebraic E K_U := by
    let F_top : IntermediateField E K_U :=
      IntermediateField.adjoin E ({xbarU (Fin.last d).castSucc} : Set K_U)
    have hF_top_eq : F_top = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A_U) z
      have ha_mem : ∀ u : A_U, algebraMap A_U K_U u ∈ F_top := fun u ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
        induction p using MvPolynomial.induction_on with
        | C c =>
          change algebraMap A_U K_U (algebraMap ℂ A_U c) ∈ F_top
          rw [← IsScalarTower.algebraMap_apply ℂ A_U K_U c]
          exact F_top.algebraMap_mem (algebraMap ℂ E c)
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add]; exact F_top.add_mem hp₁ hp₂
        | mul_X p₁ j hp₁ =>
          simp only [map_mul]
          refine F_top.mul_mem hp₁ ?_
          refine Fin.lastCases
            (F_top.algebraMap_mem ⟨xbarU (Fin.last (d + 1)), hY_mem_E⟩) (fun k ↦ ?_) j
          exact Fin.lastCases (IntermediateField.subset_adjoin E _ (Set.mem_singleton _))
            (fun i ↦ F_top.algebraMap_mem
              ⟨t i, IntermediateField.subset_adjoin ℂ (Set.range t) ⟨i, rfl⟩⟩) k
      exact F_top.div_mem (ha_mem a) (ha_mem b)
    exact isAlgebraic_top_of_adjoin_eq_top hU_alg_E.isIntegral hF_top_eq
  have htr_U_le : Algebra.trdeg ℂ K_U ≤ (d : Cardinal) :=
    trdeg_le_of_adjoin_isAlgebraic t hE_K_alg
  have hkrull_W : complexDim W = (Algebra.trdeg ℂ K_W).toNat := by
    rw [complexDim_def, topologicalKrullDim_subspace_eq_ringKrullDim_quotient
      (isAlgebraicVariety_def W ▸ hW_cl)]
    exact TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing ℂ A_W K_W
  have htoNat : (Algebra.trdeg ℂ K_W).toNat ≤ d :=
    (Cardinal.toNat_le_iff_of_lt_aleph0 d
      (lt_of_le_of_lt (htr_le.trans htr_U_le) Cardinal.natCast_lt_aleph0)).2
      (htr_le.trans htr_U_le)
  rw [hkrull_W]; exact_mod_cast htoNat

/-- **Converse Birational Hypersurface Theorem**: for any irreducible polynomial
`F(T, U)` of `U`-degree `m ≥ 1`, nonzero `h(T)` satisfying `∀ T, h(T) ≠ 0 → a_m(T) ≠ 0`, and
rational maps `g_j / h` with `g(κ i)(T, U) = h(T) * T_i` along `κ : Fin d ↪ Fin n`, the
Euclidean closure `W = closure (rationalImage F h g)` is an irreducible complex algebraic
variety of complex dimension `d`. -/
theorem birational_hypersurface_irreducible_dim {n d : ℕ}
    (F : MvPolynomial (Fin (d + 1)) ℂ) (h : MvPolynomial (Fin d) ℂ)
    (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hF_irr : Irreducible F) (hF_deg : (finLastEquiv d ℂ F).natDegree = m)
    (hh0 : h ≠ 0)
    (hlead : ∀ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 →
      MvPolynomial.eval T (finLastEquiv d ℂ F).leadingCoeff ≠ 0)
    (κ : Fin d ↪ Fin n)
    (hgκ : ∀ i : Fin d, ∀ (T : Fin d → ℂ) (U : ℂ),
      MvPolynomial.eval (Fin.snoc T U) (g (κ i)) = MvPolynomial.eval T h * T i) :
    let W := closure (rationalImage F h g)
    IsAlgebraicVariety W ∧ IsIrreducibleVariety W ∧ complexDim W = (d : WithBot ℕ∞) := by
  classical
  let C := rationalImage F h g; let W := closure C
  have hW_zar : W = MvPolynomial.zariskiClosure ℂ C :=
    closure_eq_zariskiClosure_of_isConstructible_complex (isConstructible_rationalImage F h g)
  have hW_cl : IsAlgebraicVariety W := by
    rw [isAlgebraicVariety_def, hW_zar, MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_zeroLocus _
  have hh_exists : ∃ T₀ : Fin d → ℂ, MvPolynomial.eval T₀ h ≠ 0 := by
    by_contra hall; push Not at hall
    exact hh0 (eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) h fun T _ ↦ hall T)
  have hex_root : ∀ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 →
      ∃ U : ℂ, MvPolynomial.eval (Fin.snoc T U) F = 0 := fun T hT ↦ by
    let qU : Polynomial ℂ := (finLastEquiv d ℂ F).map (MvPolynomial.eval T)
    have hq_ne : qU.coeff m ≠ 0 := by
      have hq_coeff : qU.coeff m = MvPolynomial.eval T (finLastEquiv d ℂ F).leadingCoeff := by
        rw [Polynomial.coeff_map, ← hF_deg]; rfl
      exact hq_coeff.symm ▸ hlead T hT
    obtain ⟨U, hU⟩ := IsAlgClosed.exists_root qU
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.1
        (lt_of_lt_of_le (by omega) (Polynomial.le_natDegree_of_ne_zero hq_ne))))
    have h1 := eval_finLastEquiv_symm_complex (finLastEquiv d ℂ F) T U
    rw [AlgEquiv.symm_apply_apply] at h1; exact ⟨U, h1.symm ▸ hU⟩
  have hU'_ne : (liftedHypersurface F h).Nonempty := by
    obtain ⟨T₀, hT₀⟩ := hh_exists; obtain ⟨U₀, hU₀⟩ := hex_root T₀ hT₀
    exact ⟨Fin.snoc (Fin.snoc T₀ U₀) (MvPolynomial.eval T₀ h)⁻¹, by
      simp only [liftedHypersurface, Set.mem_ofPred, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hU₀, mul_inv_cancel₀ hT₀⟩⟩
  have hU'_irr := liftedHypersurface_irreducible F h m hm hF_irr hF_deg hh0 hU'_ne
  have hC_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) C := by
    change @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) (rationalImage F h g)
    rw [rationalImage_eq_polyImage]
    exact @IsIrreducible.image _ _ (affineZariskiTopology ℂ (Fin (d + 2)))
      (affineZariskiTopology ℂ (Fin n)) (s := liftedHypersurface F h)
      (f := fun x j ↦ MvPolynomial.aeval x (liftedMap g j)) hU'_irr
      (@Continuous.continuousOn _ _ (affineZariskiTopology ℂ (Fin (d + 2)))
        (affineZariskiTopology ℂ (Fin n)) (fun x j ↦ MvPolynomial.aeval x (liftedMap g j))
        (liftedHypersurface F h) (continuous_polynomialMap_affineZariski (liftedMap g)))
  have hW_irr : IsIrreducibleVariety W := by
    rw [isIrreducibleVariety_def, hW_zar, ← closure_affineZariski_eq_zariskiClosure]
    exact @IsIrreducible.closure _ (affineZariskiTopology ℂ (Fin n)) C hC_irr
  have hdom : IsDominantProj W κ := by
    rw [isDominantProj_def, Set.eq_univ_iff_forall]
    have hsub : {T : Fin d → ℂ | MvPolynomial.eval T h ≠ 0} ⊆ coordProj κ '' W := fun T hT ↦ by
      obtain ⟨U, hFU⟩ := hex_root T hT
      let z : Fin n → ℂ := fun j ↦ MvPolynomial.eval (Fin.snoc T U) (g j) / MvPolynomial.eval T h
      refine ⟨z, subset_closure ⟨T, U, hFU, hT, fun j ↦ mul_div_cancel₀ _ hT⟩, funext fun i ↦ ?_⟩
      rw [coordProj_apply]; exact mul_left_cancel₀ hT ((mul_div_cancel₀ _ hT).trans (hgκ i T U))
    intro y; rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
    intro q hq; suffices h_zero : q = 0 by simp [h_zero]
    have hmul : h * q = 0 :=
      eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) (h * q) fun T _ ↦ by
        rw [map_mul]
        by_cases hT : MvPolynomial.eval T h = 0
        · rw [hT, zero_mul]
        · have hq0 : MvPolynomial.eval T q = 0 := by
            simpa [MvPolynomial.aeval_def] using hq T (hsub hT)
          rw [hq0, mul_zero]
    exact (mul_eq_zero.1 hmul).resolve_left hh0
  have hd_le_n : d ≤ n := by simpa using Fintype.card_le_of_injective κ κ.injective
  have hle_dim : (d : WithBot ℕ∞) ≤ complexDim W :=
    (complexDim_eq_iSup_dominantProj hW_cl).symm ▸
      le_iSup₂_of_le d hd_le_n (le_iSup_of_le ⟨κ, hdom⟩ le_rfl)
  exact ⟨hW_cl, hW_irr, le_antisymm
    (birational_hypersurface_dim_le F h g m hF_deg hlead hU'_ne hU'_irr W hW_zar hW_cl hW_irr)
    hle_dim⟩
end BirationalHypersurface
end Papers.arxiv_2409_12867
end
