module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06315.FiniteGeneration
public import PaperLib.GroupTheory.RightAngledArtin.BestvinaBrady
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Finite-Generator Presentation, Bestvina--Brady Specialization, and Discrepancy 2

Building on `Papers.arxiv_2409_06315.FiniteGeneration`, this module formalizes explicit Tietze
rewriting words and the finite-generator presentation of `φ.ker` at the exact paper bounds
`B = ℓ * r * N ^ 2` and `T = ℓ ^ 2 * r ^ 2 * N ^ 3`, the Dicks--Leary single-layer presentation and
finite-generation specialization to `bestvinaBradySubgroup Γ`, and the explicit `(K₂, (1, 2))`
proof-step counterexample for Discrepancy 2 under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2409_06315`.

## Main declarations

* `finGenIncl`, `finGenIncl_def`, `finGenIncl_of`, `genWord`, `genWord_of_lt`,
  `lift_genWord_eq_rsGen`, `genSubst`, `genSubst_comp_finGenIncl`, `finiteGenRelators`,
  `mem_finiteGenRelators_iff`, `reidemeisterRewriteFG_normalClosure_commutators`,
  `finiteGenPresentationEquiv`, `finiteGenPresentationPaperBoundsEquiv`:
  explicit Tietze rewriting words and canonical presentation
  `PresentedGroup (finiteGenRelators a r n hn ha hbez hconn hdom hB T) ≃* φ.ker` for every
  `B ≥ genBound ℓ (rMax r) (lcmWeight n)` (`= ℓ * rMax r * (lcmWeight n) ^ 2`) and `T ≥ B`,
  including the exact paper-bound specialization `B = ℓ * r * N ^ 2`, `T = ℓ ^ 2 * r ^ 2 * N ^ 3`.
* `bbGenWord`, `bbGenWord_zero`, `lift_bbGenWord_eq_rsGen`, `bestvinaBradyRSRelators`,
  `mem_bestvinaBradyRSRelators_iff`, `bestvinaBradyRSInfiniteEquiv`,
  `fg_bestvinaBradySubgroup_of_connected_via_char`:
  single-layer (`m = 0`) Reidemeister--Schreier presentation and finite generation of
  `bestvinaBradySubgroup Γ` via the `n ≡ 1` specialization.
* `k2OneTwoChar`, `paperTypeTwoEdgeWord`, `erratum2_type2_index_ge_paper_bound`,
  `k2OneTwoChar_ker_eq_closure_paperBound`:
  explicit `K₂` (`(1, 2)` weights, `w = a₀`) analysis showing that the paper's proof-step
  inequality `N ^ 2 < r * N ^ 2` and single-sided Type-(2) word `paperTypeTwoEdgeWord 3` reach
  generator index `4 ≥ 4`, while the theorem's exact bound `B = 4` still generates
  `k2OneTwoChar.ker`.

## Source correspondence

Anchors refer to `main.tex` (lines 645--794):

* Theorem 3.11 (lines 645--650): `finiteGenRelators`, `finiteGenPresentationEquiv`,
  `finiteGenPresentationPaperBoundsEquiv`.
* Remark 3.12 (lines 653--655): `genWord`, `genWord_of_lt`, `lift_genWord_eq_rsGen`, `genSubst`.
* Corollary 3.13 (lines 788--794): `bestvinaBradyRSRelators`, `bestvinaBradyRSInfiniteEquiv`,
  `fg_bestvinaBradySubgroup_of_connected_via_char`.

## Formalization Notes

* **Discrepancy 2 (proof-step gap, lines 717--726 & 748--751)**: The proof step at line 723 invokes
  `N ^ 2 < r * N ^ 2` (false whenever `r = 1`), and lines 748--751 expand the Type-(2) term
  `w_x e_{j₁, j₂}^N w_x⁻¹` upward from `x`. On `K₂` with weights `(1, 2)` and transversal
  `w = a₀` (`ℓ = 1`, `r = 1`, `N = 2`, paper bound `4`), at `m = 3`, `i = 1`, the proof-step index
  `x = d' + n₁ = 3` produces generator `x_{4, 0}` at index `4 ≥ 4`
  (`erratum2_type2_index_ge_paper_bound`). The theorem statement itself holds unconditionally at
  the exact bounds `|m| < ℓ * r * N ^ 2` and `|t| < ℓ ^ 2 * r ^ 2 * N ^ 3`
  (`finiteGenPresentationPaperBoundsEquiv`, `k2OneTwoChar_ker_eq_closure_paperBound`).
-/

public section

namespace Papers.arxiv_2409_06315

open TauCeti SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### 1. Explicit Rewriting Words and Finite-Generator Presentation of `φ.ker` -/

section FinitePresentation

variable {V : Type*}

/-- Inclusion of bounded generator indices `FinGenIdx B V` into `ℤ × V`. -/
def finGenIncl {B : ℕ} (V : Type*) : FreeGroup (FinGenIdx B V) →* FreeGroup (ℤ × V) :=
  FreeGroup.lift fun p ↦ FreeGroup.of (p.1.1, p.2)

/-- Definitional equation for `finGenIncl`. -/
theorem finGenIncl_def (B : ℕ) (V : Type*) :
    finGenIncl (B := B) V =
      FreeGroup.lift fun p : FinGenIdx B V ↦ FreeGroup.of (p.1.1, p.2) := by
  rw [finGenIncl]

/-- Evaluation of `finGenIncl` on a bounded generator. -/
@[simp, grind =] theorem finGenIncl_of {B : ℕ} (V : Type*) (p : FinGenIdx B V) :
    finGenIncl V (FreeGroup.of p) = FreeGroup.of (p.1.1, p.2) := by
  rw [finGenIncl_def, FreeGroup.lift_apply_of]

private lemma rsGen_mem_range_lift_bounded [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (p : ℤ × V) :
    rsGen Γ a r (fun w ↦ (n w : ℤ)) p ∈
      (FreeGroup.lift fun q : FinGenIdx B V ↦
        rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2)).range := by
  have hmem := rsGen_mem_closure_of_bound a r n hn ha hbez hconn hdom hB p.1 p.2
  rw [rsGenBounded_def, ← FreeGroup.range_lift_eq_closure] at hmem
  exact hmem

/-- Choice of rewriting word `u_{m, v}` in the bounded generators `FinGenIdx B V` representing
`x_{m, v}` in `φ.ker`, coinciding with `FreeGroup.of` when `m.natAbs < B`. -/
noncomputable def genWord [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (p : ℤ × V) :
    FreeGroup (FinGenIdx B V) := by
  classical
  exact if hp : p.1.natAbs < B then FreeGroup.of (⟨p.1, hp⟩, p.2)
    else (rsGen_mem_range_lift_bounded a r n hn ha hbez hconn hdom hB p).choose

/-- When `p.1.natAbs < B`, `genWord` reduces to the single generator `FreeGroup.of`. -/
@[simp] theorem genWord_of_lt [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B)
    {p : ℤ × V} (hp : p.1.natAbs < B) :
    genWord a r n hn ha hbez hconn hdom hB p = FreeGroup.of (⟨p.1, hp⟩, p.2) := by
  classical
  rw [genWord]
  split_ifs
  rfl

/-- Evaluating `genWord` in `Γ.RightAngledArtinGroup` recovers `rsGen`. -/
theorem lift_genWord_eq_rsGen [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (p : ℤ × V) :
    FreeGroup.lift (fun q : FinGenIdx B V ↦ rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2))
        (genWord a r n hn ha hbez hconn hdom hB p) =
      rsGen Γ a r (fun w ↦ (n w : ℤ)) p := by
  classical
  rw [genWord]
  split_ifs with hp
  · simp
  · exact (rsGen_mem_range_lift_bounded a r n hn ha hbez hconn hdom hB p).choose_spec

/-- The Tietze substitution homomorphism `FreeGroup (ℤ × V) →* FreeGroup (FinGenIdx B V)`
replacing each `x_{m, v}` with `genWord (m, v)`. -/
noncomputable def genSubst [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) :
    FreeGroup (ℤ × V) →* FreeGroup (FinGenIdx B V) :=
  FreeGroup.lift (genWord a r n hn ha hbez hconn hdom hB)

/-- `genSubst` is a left inverse to `finGenIncl`. -/
@[simp] theorem genSubst_comp_finGenIncl [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) :
    (genSubst a r n hn ha hbez hconn hdom hB).comp (finGenIncl V) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom; intro q
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, finGenIncl_of, genSubst,
    FreeGroup.lift_apply_of]
  exact genWord_of_lt a r n hn ha hbez hconn hdom hB q.1.2

/-- Relators of the finite-generator presentation of `φ.ker`: substituted rewriting relators
`subst (x_{t, v}⁻¹ * τ(w_t v w_{t + n_v}⁻¹))` for `t.natAbs < T`, together with substituted
commutator conjugate relators `subst (τ(w_M [u, v] w_M⁻¹))` for `M : ℤ` and `Γ.Adj u v`. -/
noncomputable def finiteGenRelators [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (T : ℕ) :
    Set (FreeGroup (FinGenIdx B V)) :=
  let subst := genSubst a r n hn ha hbez hconn hdom hB
  {x | (∃ (t : ℤ) (v : V), t.natAbs < T ∧
      x = subst ((FreeGroup.of (t, v))⁻¹ * reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
        (transversalFG a r t * FreeGroup.of v * (transversalFG a r (t + (n v : ℤ)))⁻¹))) ∨
    (∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
      x = subst (reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
        (transversalFG a r M *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG a r M)⁻¹)))}

/-- Membership characterization for `finiteGenRelators`. -/
@[simp] theorem mem_finiteGenRelators_iff [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (T : ℕ)
    {x : FreeGroup (FinGenIdx B V)} :
    x ∈ finiteGenRelators a r n hn ha hbez hconn hdom hB T ↔
      (∃ (t : ℤ) (v : V), t.natAbs < T ∧
        x = genSubst a r n hn ha hbez hconn hdom hB
          ((FreeGroup.of (t, v))⁻¹ * reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
            (transversalFG a r t * FreeGroup.of v * (transversalFG a r (t + (n v : ℤ)))⁻¹))) ∨
      (∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
        x = genSubst a r n hn ha hbez hconn hdom hB
          (reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
            (transversalFG a r M *
              (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
              (transversalFG a r M)⁻¹))) := Iff.rfl

private lemma rsGen_eq_lift_of_mem_ker [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (p : ℤ × V) :
    let blockLift : FreeGroup (FinGenIdx B V) →* FreeGroup V :=
      FreeGroup.lift fun q ↦ transversalFG a r q.1.1 * FreeGroup.of q.2 *
        (transversalFG a r (q.1.1 + (n q.2 : ℤ)))⁻¹
    (transversalFG a r p.1 * FreeGroup.of p.2 *
        (transversalFG a r (p.1 + (n p.2 : ℤ)))⁻¹)⁻¹ *
      blockLift (genWord a r n hn ha hbez hconn hdom hB p) ∈
        Subgroup.normalClosure (commutatorRelators Γ) := by
  intro blockLift
  let w₁ : FreeGroup V :=
    transversalFG a r p.1 * FreeGroup.of p.2 * (transversalFG a r (p.1 + (n p.2 : ℤ)))⁻¹
  let w₂ : FreeGroup V := blockLift (genWord a r n hn ha hbez hconn hdom hB p)
  have hlift_eq : FreeGroup.lift Γ.raagGen w₁ = FreeGroup.lift Γ.raagGen w₂ := by
    have hcomp : (FreeGroup.lift Γ.raagGen).comp blockLift =
        FreeGroup.lift fun q : FinGenIdx B V ↦
          rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2) := by
      apply FreeGroup.ext_hom; intro q; simp [blockLift, rsGen_def, transversalElem_def]
    have h1 : FreeGroup.lift Γ.raagGen w₁ = rsGen Γ a r (fun w ↦ (n w : ℤ)) p := by
      simp [w₁, rsGen_def, transversalElem_def]
    have h2 : FreeGroup.lift Γ.raagGen w₂ =
        (FreeGroup.lift fun q : FinGenIdx B V ↦ rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2))
          (genWord a r n hn ha hbez hconn hdom hB p) :=
      DFunLike.congr_fun hcomp (genWord a r n hn ha hbez hconn hdom hB p)
    rw [h1, h2, lift_genWord_eq_rsGen]
  have hmk : PresentedGroup.mk (commutatorRelators Γ) (w₁⁻¹ * w₂) = 1 := by
    apply (presentedGroupEquiv Γ).symm.injective
    have heq : ∀ x : FreeGroup V,
        (presentedGroupEquiv Γ).symm (PresentedGroup.mk (commutatorRelators Γ) x) =
          FreeGroup.lift Γ.raagGen x := fun x ↦ by
      have hcomp :
          (presentedGroupEquiv Γ).symm.toMonoidHom.comp
              (PresentedGroup.mk (commutatorRelators Γ)) =
            FreeGroup.lift Γ.raagGen := by
        apply FreeGroup.ext_hom; intro v
        simpa [PresentedGroup.of] using presentedGroupEquiv_symm_of Γ v
      exact DFunLike.congr_fun hcomp x
    rw [map_one, heq, map_mul, map_inv, hlift_eq, inv_mul_cancel]
  exact (QuotientGroup.eq_one_iff _).mp hmk

/-- The Reidemeister rewriting map `reidemeisterRewriteFG n` sends every element of
`Subgroup.normalClosure (commutatorRelators Γ)` into the normal closure of the transversal-shifted
commutator rewrites `τ(w_M [u, v] w_M⁻¹)`. -/
theorem reidemeisterRewriteFG_normalClosure_commutators {V : Type*} (Γ : SimpleGraph V)
    {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ)
    (hbez : ∑ i, r i * n (a i) = 1) {g : FreeGroup V}
    (hg : g ∈ Subgroup.normalClosure (commutatorRelators Γ)) :
    reidemeisterRewriteFG n g ∈ Subgroup.normalClosure
      {x : FreeGroup (ℤ × V) | ∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
        x = reidemeisterRewriteFG n (transversalFG a r M *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG a r M)⁻¹)} := by
  let C : Subgroup (FreeGroup (ℤ × V)) := Subgroup.normalClosure
    {x : FreeGroup (ℤ × V) | ∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
      x = reidemeisterRewriteFG n (transversalFG a r M *
        (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
        (transversalFG a r M)⁻¹)}
  have hker_nc : Subgroup.normalClosure (commutatorRelators Γ) ≤ (charLift n).ker := by
    apply Subgroup.normalClosure_le_normal; intro w hw
    rcases mem_commutatorRelators_iff.mp hw with ⟨u, v, _, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      charLift_of, charLift_of,
      mul_comm (Multiplicative.ofAdd (n u)) (Multiplicative.ofAdd (n v))]
    group
  have hconj_in : ∀ (x : FreeGroup V) (u v : V), Γ.Adj u v →
      reidemeisterRewriteFG n (x *
        (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) * x⁻¹) ∈
        C := by
    intro x u v hadj
    obtain ⟨M, hM⟩ := Multiplicative.ofAdd.surjective (charLift n x)
    rw [reidemeisterRewriteFG_conj_commutator n a r hbez hM.symm u v]
    exact (Subgroup.normalClosure_normal).conj_mem _
      (Subgroup.subset_normalClosure (⟨M, u, v, hadj, rfl⟩ : _)) _
  change g ∈ Subgroup.closure (Group.conjugatesOfSet (commutatorRelators Γ)) at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rw [Group.mem_conjugatesOfSet_iff] at hy
    rcases hy with ⟨c, hc, hconj⟩
    rw [isConj_iff] at hconj; rcases hconj with ⟨x, rfl⟩
    rcases mem_commutatorRelators_iff.mp hc with ⟨u, v, hadj, rfl⟩
    exact hconj_in x u v hadj
  | one => rw [reidemeisterRewriteFG_one]; exact C.one_mem
  | mul x y hx _ ihx ihy =>
    rw [reidemeisterRewriteFG_mul n (hker_nc hx) y]; exact C.mul_mem ihx ihy
  | inv x hx ihx => rw [reidemeisterRewriteFG_inv n (hker_nc hx)]; exact C.inv_mem ihx

/-- Finite-generator presentation of `φ.ker`: when `livingGraph Γ φ` is connected and
`livingVerts Γ φ` is `0`-dominating in `Γ`, `φ.ker` is canonically isomorphic to
`PresentedGroup (finiteGenRelators a r n hn ha hbez hconn hdom hB T)` for every
`B ≥ genBound ℓ (rMax r) (lcmWeight n)` and `T ≥ B`. -/
noncomputable def finiteGenPresentationEquiv [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ))
    {B T : ℕ} (hB : genBound ℓ (rMax r) (lcmWeight n) ≤ B) (hBT : B ≤ T) :
    PresentedGroup (finiteGenRelators a r n hn ha hbez hconn hdom hB T) ≃* φ.ker := by
  let R := rsRelators Γ a r (fun w ↦ (n w : ℤ))
  let R_fin := finiteGenRelators a r n hn ha hbez hconn hdom hB T
  let subst := genSubst a r n hn ha hbez hconn hdom hB
  let incl := finGenIncl (B := B) V
  let eRS := reidemeisterSchreierEquiv Γ φ a r (fun w ↦ (n w : ℤ))
    (fun w ↦ by simp [hn w]) (by simpa using hbez)
  have hcomp_eRS :
      eRS.toMonoidHom.comp ((PresentedGroup.mk R).comp incl) =
        FreeGroup.lift fun q : FinGenIdx B V ↦
          (⟨rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2),
            rsGen_mem_ker Γ φ a r (fun w ↦ (n w : ℤ)) (fun w ↦ by simp [hn w])
              (by simpa using hbez) (q.1.1, q.2)⟩ : φ.ker) := by
    apply FreeGroup.ext_hom; intro q
    change eRS (PresentedGroup.of (q.1.1, q.2)) = _
    simp [eRS]
  have hcomp_sub :
      φ.ker.subtype.comp (FreeGroup.lift fun q : FinGenIdx B V ↦
        (⟨rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2),
          rsGen_mem_ker Γ φ a r (fun w ↦ (n w : ℤ)) (fun w ↦ by simp [hn w])
            (by simpa using hbez) (q.1.1, q.2)⟩ : φ.ker)) =
        FreeGroup.lift fun q : FinGenIdx B V ↦
          rsGen Γ a r (fun w ↦ (n w : ℤ)) (q.1.1, q.2) := by
    apply FreeGroup.ext_hom; intro q; simp
  have hgen_eq : ∀ p : ℤ × V,
      PresentedGroup.mk R (incl (genWord a r n hn ha hbez hconn hdom hB p)) =
        PresentedGroup.of p := fun p ↦ by
    apply eRS.injective
    have h2 := DFunLike.congr_fun hcomp_eRS (genWord a r n hn ha hbez hconn hdom hB p)
    change eRS (PresentedGroup.mk R (incl (genWord a r n hn ha hbez hconn hdom hB p))) = _ at h2
    rw [h2]; simp only [eRS, reidemeisterSchreierEquiv_of]
    apply Subtype.ext
    simpa using (DFunLike.congr_fun hcomp_sub (genWord a r n hn ha hbez hconn hdom hB p)).trans
      (lift_genWord_eq_rsGen a r n hn ha hbez hconn hdom hB p)
  have hsound_incl : ∀ x ∈ R_fin,
      FreeGroup.lift (PresentedGroup.of (rels := R) ∘ fun q : FinGenIdx B V ↦ (q.1.1, q.2)) x =
        1 := by
    intro x hx
    have hcomp : FreeGroup.lift (PresentedGroup.of (rels := R) ∘
        fun q : FinGenIdx B V ↦ (q.1.1, q.2)) = (PresentedGroup.mk R).comp incl := by
      apply FreeGroup.ext_hom; intro q
      simp only [FreeGroup.lift_apply_of, Function.comp_apply, MonoidHom.comp_apply]; rfl
    have hsubst_eq : ∀ w : FreeGroup (ℤ × V),
        PresentedGroup.mk R (incl (subst w)) = PresentedGroup.mk R w := by
      have hcomp4 : (PresentedGroup.mk R).comp (incl.comp subst) = PresentedGroup.mk R := by
        apply FreeGroup.ext_hom; intro p
        simpa [subst, genSubst, PresentedGroup.of] using hgen_eq p
      exact fun w ↦ DFunLike.congr_fun hcomp4 w
    rw [hcomp, MonoidHom.comp_apply]
    rcases (mem_finiteGenRelators_iff a r n hn ha hbez hconn hdom hB T).mp hx with
      ⟨t, v, _, rfl⟩ | ⟨M, u, v, hadj, rfl⟩
    · rw [hsubst_eq]
      exact PresentedGroup.one_of_mem (mem_rsRelators_iff.mpr (Or.inl ⟨t, v, rfl⟩))
    · rw [hsubst_eq]
      exact PresentedGroup.one_of_mem (mem_rsRelators_iff.mpr (Or.inr ⟨M, u, v, hadj, rfl⟩))
  have hsound_subst : ∀ x ∈ R,
      FreeGroup.lift (PresentedGroup.mk R_fin ∘ genWord a r n hn ha hbez hconn hdom hB) x =
        1 := by
    intro x hx
    have hcomp : FreeGroup.lift
        (PresentedGroup.mk R_fin ∘ genWord a r n hn ha hbez hconn hdom hB) =
        (PresentedGroup.mk R_fin).comp subst := by
      apply FreeGroup.ext_hom; intro p; simp [subst, genSubst]
    rw [hcomp, MonoidHom.comp_apply]
    rcases mem_rsRelators_iff.mp hx with ⟨m, v, rfl⟩ | ⟨M, u, v, hadj, rfl⟩
    · have hcomm_one : ∀ g ∈ Subgroup.normalClosure (commutatorRelators Γ),
          PresentedGroup.mk R_fin (subst (reidemeisterRewriteFG (fun w ↦ (n w : ℤ)) g)) = 1 := by
        intro g hg
        have hle : Subgroup.normalClosure
            {x : FreeGroup (ℤ × V) | ∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
              x = reidemeisterRewriteFG (fun w ↦ (n w : ℤ)) (transversalFG a r M *
                (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
                (transversalFG a r M)⁻¹)} ≤
            ((PresentedGroup.mk R_fin).comp subst).ker := by
          apply Subgroup.normalClosure_le_normal
          rintro _ ⟨M, u', v', hu'v', rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
          exact PresentedGroup.one_of_mem
            ((mem_finiteGenRelators_iff a r n hn ha hbez hconn hdom hB T).mpr
              (Or.inr ⟨M, u', v', hu'v', rfl⟩))
        exact MonoidHom.mem_ker.mp (hle (reidemeisterRewriteFG_normalClosure_commutators Γ a r
          (fun w ↦ (n w : ℤ)) (by simpa using hbez) hg))
      let blockLift : FreeGroup (FinGenIdx B V) →* FreeGroup V :=
        FreeGroup.lift fun q ↦ transversalFG a r q.1.1 * FreeGroup.of q.2 *
          (transversalFG a r (q.1.1 + (n q.2 : ℤ)))⁻¹
      have hker_block : ∀ (k : ℤ) (w : V),
          transversalFG a r k * FreeGroup.of w * (transversalFG a r (k + (n w : ℤ)))⁻¹ ∈
            (charLift (fun u ↦ (n u : ℤ))).ker := fun k w ↦ by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
          charLift_transversalFG_of_bezout (by simpa using hbez),
          charLift_transversalFG_of_bezout (by simpa using hbez), charLift_of,
          ← ofAdd_add, mul_inv_cancel]
      let blockLiftKer : FreeGroup (FinGenIdx B V) →* (charLift (fun u ↦ (n u : ℤ))).ker :=
        FreeGroup.lift fun q ↦ ⟨_, hker_block q.1.1 q.2⟩
      have hblock_coe : ∀ w, (blockLiftKer w : FreeGroup V) = blockLift w := fun w ↦ by
        have hcomp2 :
            (charLift (fun u ↦ (n u : ℤ))).ker.subtype.comp blockLiftKer = blockLift := by
          apply FreeGroup.ext_hom; intro q; simp [blockLiftKer, blockLift]
        exact DFunLike.congr_fun hcomp2 w
      have hτ_eq : PresentedGroup.mk R_fin (subst (reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
              (transversalFG a r m * FreeGroup.of v *
                (transversalFG a r (m + (n v : ℤ)))⁻¹))) =
            PresentedGroup.mk R_fin (subst (reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
              (blockLift (genWord a r n hn ha hbez hconn hdom hB (m, v))))) := by
        apply eq_of_inv_mul_eq_one
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul,
          ← reidemeisterRewriteFG_inv _ (hker_block m v),
          ← reidemeisterRewriteFG_mul _ (Subgroup.inv_mem _ (hker_block m v))]
        exact hcomm_one _ (rsGen_eq_lift_of_mem_ker a r n hn ha hbez hconn hdom hB (m, v))
      have hblock_agree :
          (PresentedGroup.mk R_fin).comp (subst.comp ((reidemeisterRewriteKerHom
            (fun w ↦ (n w : ℤ))).comp blockLiftKer)) = PresentedGroup.mk R_fin := by
        apply FreeGroup.ext_hom; intro q
        have hrel := PresentedGroup.one_of_mem
          ((mem_finiteGenRelators_iff a r n hn ha hbez hconn hdom hB T).mpr
            (Or.inl ⟨q.1.1, q.2, lt_of_lt_of_le q.1.2 hBT, rfl⟩))
        simp only [MonoidHom.comp_apply, reidemeisterRewriteKerHom_apply, blockLiftKer,
          FreeGroup.lift_apply_of]
        simp only [map_mul, map_inv, genSubst, FreeGroup.lift_apply_of] at hrel
        rw [genWord_of_lt a r n hn ha hbez hconn hdom hB q.1.2] at hrel
        exact (inv_mul_eq_one.mp hrel).symm
      have hτ_block : PresentedGroup.mk R_fin (subst (reidemeisterRewriteFG (fun w ↦ (n w : ℤ))
            (blockLift (genWord a r n hn ha hbez hconn hdom hB (m, v))))) =
            PresentedGroup.mk R_fin (genWord a r n hn ha hbez hconn hdom hB (m, v)) := by
        simpa [MonoidHom.comp_apply, reidemeisterRewriteKerHom_apply, hblock_coe] using
          DFunLike.congr_fun hblock_agree (genWord a r n hn ha hbez hconn hdom hB (m, v))
      simp only [map_mul, map_inv]
      have hsub_gen : subst (FreeGroup.of (m, v)) =
          genWord a r n hn ha hbez hconn hdom hB (m, v) := by simp [subst, genSubst]
      rw [hsub_gen, hτ_eq, hτ_block, inv_mul_cancel]
    · exact PresentedGroup.one_of_mem
        ((mem_finiteGenRelators_iff a r n hn ha hbez hconn hdom hB T).mpr
          (Or.inr ⟨M, u, v, hadj, rfl⟩))
  let toR : PresentedGroup R_fin →* PresentedGroup R := PresentedGroup.toGroup hsound_incl
  let ofR : PresentedGroup R →* PresentedGroup R_fin := PresentedGroup.toGroup hsound_subst
  have hequiv : PresentedGroup R_fin ≃* PresentedGroup R :=
    MonoidHom.toMulEquiv toR ofR
      (PresentedGroup.ext fun q ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toR, ofR, PresentedGroup.toGroup.of]
        change (PresentedGroup.toGroup hsound_subst)
            (PresentedGroup.of (rels := R) (q.1.1, q.2)) = _
        rw [PresentedGroup.toGroup.of]
        change PresentedGroup.mk R_fin
          (genWord a r n hn ha hbez hconn hdom hB (q.1.1, q.2)) = _
        rw [genWord_of_lt (p := (q.1.1, q.2)) a r n hn ha hbez hconn hdom hB q.1.2]; rfl)
      (PresentedGroup.ext fun p ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toR, ofR,
          PresentedGroup.toGroup.of, Function.comp_apply]
        have hcomp_toR :
            toR.comp (PresentedGroup.mk R_fin) = (PresentedGroup.mk R).comp incl := by
          apply FreeGroup.ext_hom; intro q
          simp only [MonoidHom.comp_apply, toR, incl, finGenIncl_of]
          change PresentedGroup.toGroup hsound_incl (PresentedGroup.of q) =
            PresentedGroup.of (q.1.1, q.2)
          rw [PresentedGroup.toGroup.of]; rfl
        have h1 : toR (PresentedGroup.mk R_fin (genWord a r n hn ha hbez hconn hdom hB p)) =
            PresentedGroup.mk R (incl (genWord a r n hn ha hbez hconn hdom hB p)) :=
          DFunLike.congr_fun hcomp_toR (genWord a r n hn ha hbez hconn hdom hB p)
        exact h1.trans (hgen_eq p))
  exact hequiv.trans eRS

/-- Exact paper-bound specialization of `finiteGenPresentationEquiv` at
`B = genBound ℓ (rMax r) (lcmWeight n)` (`= ℓ * rMax r * lcmWeight n ^ 2`) and
`T = relBound ℓ (rMax r) (lcmWeight n)` (`= ℓ ^ 2 * rMax r ^ 2 * lcmWeight n ^ 3`). -/
noncomputable def finiteGenPresentationPaperBoundsEquiv [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) (ha : ∀ i, a i ∈ livingVerts Γ φ)
    (hbez : ∑ i, r i * (n (a i) : ℤ) = 1)
    (hconn : (livingGraph Γ φ).Connected) (hdom : IsZeroDominating Γ (livingVerts Γ φ)) :
    PresentedGroup (finiteGenRelators a r n hn ha hbez hconn hdom (B := genBound ℓ (rMax r)
      (lcmWeight n)) le_rfl (relBound ℓ (rMax r) (lcmWeight n))) ≃* φ.ker :=
  finiteGenPresentationEquiv a r n hn ha hbez hconn hdom le_rfl
    (genBound_le_relBound ℓ (rMax r) (lcmWeight n))

end FinitePresentation

/-! ### 2. Bestvina--Brady Single-Layer Presentation and Finite Generation -/

section BestvinaBradyCor

variable {V : Type*}

private lemma rsGen_one_mem_edgeElem (Γ : SimpleGraph V) (hconn : Γ.Connected)
    (v₀ : V) (p : ℤ × V) :
    rsGen Γ (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) (fun _ ↦ (1 : ℤ)) p ∈
      (FreeGroup.lift fun j : V ↦ edgeElem Γ j v₀).range := by
  let f : FreeGroup V →* bestvinaBradySubgroup Γ :=
    (dicksLearyCycleEquiv hconn v₀).toMonoidHom.comp (PresentedGroup.mk _)
  have hsurj : Function.Surjective f :=
    (dicksLearyCycleEquiv hconn v₀).surjective.comp QuotientGroup.mk_surjective
  have hmem :
      rsGen Γ (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) (fun _ ↦ (1 : ℤ)) p ∈
        bestvinaBradySubgroup Γ := by
    rw [bestvinaBradySubgroup_def]
    exact rsGen_mem_ker Γ (canonicalChar Γ) (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) (fun _ ↦ (1 : ℤ))
      (fun w ↦ by simp [vertexWeight_def]) (by simp) p
  obtain ⟨w, hw⟩ := hsurj ⟨_, hmem⟩
  refine ⟨w, ?_⟩
  have hcomp :
      (bestvinaBradySubgroup Γ).subtype.comp f = FreeGroup.lift fun j : V ↦ edgeElem Γ j v₀ := by
    apply FreeGroup.ext_hom; intro j
    change ((dicksLearyCycleEquiv hconn v₀) (PresentedGroup.of j) : Γ.RightAngledArtinGroup) = _
    simp
  exact (DFunLike.congr_fun hcomp w).symm.trans (congrArg Subtype.val hw)

/-- Explicit word `bbGenWord Γ hconn v₀ (m, i)` in `FreeGroup V` representing
`x_{m, i} = a_{v₀}^m a_i a_{v₀}^{-(m + 1)}` in the single-layer generators
`{x_{0, j} = a_j a_{v₀}⁻¹ | j : V}`, with `bbGenWord (0, j) = FreeGroup.of j`. -/
noncomputable def bbGenWord (Γ : SimpleGraph V) (hconn : Γ.Connected) (v₀ : V)
    (p : ℤ × V) : FreeGroup V := by
  classical
  exact if p.1 = 0 then FreeGroup.of p.2
    else (rsGen_one_mem_edgeElem Γ hconn v₀ p).choose

/-- On layer `0`, `bbGenWord` reduces to the single generator `FreeGroup.of j`. -/
@[simp] theorem bbGenWord_zero (Γ : SimpleGraph V) (hconn : Γ.Connected) (v₀ j : V) :
    bbGenWord Γ hconn v₀ (0, j) = FreeGroup.of j := by
  classical
  rw [bbGenWord]
  simp

/-- Evaluating `bbGenWord` via `edgeElem Γ · v₀` recovers the `n ≡ 1` Reidemeister--Schreier
generator `rsGen`. -/
@[simp] theorem lift_bbGenWord_eq_rsGen (Γ : SimpleGraph V) (hconn : Γ.Connected) (v₀ : V)
    (p : ℤ × V) :
    FreeGroup.lift (fun j : V ↦ edgeElem Γ j v₀) (bbGenWord Γ hconn v₀ p) =
      rsGen Γ (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) (fun _ ↦ (1 : ℤ)) p := by
  classical
  rw [bbGenWord]
  split_ifs with hp
  · rcases p with ⟨m, i⟩; subst hp
    simp [rsGen_def, edgeElem_def, transversalElem_eq_prod]
  · exact (rsGen_one_mem_edgeElem Γ hconn v₀ p).choose_spec

/-- Relators of the single-layer (`m = 0`) Reidemeister--Schreier presentation of the
Bestvina--Brady subgroup: `FreeGroup.of v₀` (`x_{0, v₀} = 1`) together with the commutator
rewrites `τ(a_{v₀}^M [u, v] a_{v₀}^{-M})` rewritten into `{x_{0, j} | j : V}` for `M : ℤ` and
`Γ.Adj u v`. -/
noncomputable def bestvinaBradyRSRelators (Γ : SimpleGraph V) (hconn : Γ.Connected) (v₀ : V) :
    Set (FreeGroup V) :=
  {x | x = FreeGroup.of v₀ ∨
    ∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
      x = FreeGroup.lift (bbGenWord Γ hconn v₀) (reidemeisterRewriteFG (fun _ ↦ (1 : ℤ))
        (transversalFG (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) M *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) M)⁻¹))}

/-- Membership characterization for `bestvinaBradyRSRelators`. -/
@[simp] theorem mem_bestvinaBradyRSRelators_iff {Γ : SimpleGraph V} {hconn : Γ.Connected}
    {v₀ : V} {x : FreeGroup V} :
    x ∈ bestvinaBradyRSRelators Γ hconn v₀ ↔
      x = FreeGroup.of v₀ ∨
        ∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
          x = FreeGroup.lift (bbGenWord Γ hconn v₀) (reidemeisterRewriteFG (fun _ ↦ (1 : ℤ))
            (transversalFG (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) M *
              (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
              (transversalFG (fun _ : Fin 1 ↦ v₀) (fun _ ↦ 1) M)⁻¹)) :=
  Iff.rfl

/-- Single-layer Reidemeister--Schreier presentation of the Bestvina--Brady subgroup: for any
connected graph `Γ` and base vertex `v₀ : V`, `bestvinaBradySubgroup Γ` is isomorphic to
`PresentedGroup (bestvinaBradyRSRelators Γ hconn v₀)`, sending
`PresentedGroup.of i ↦ ⟨edgeElem Γ i v₀, _⟩`. -/
noncomputable def bestvinaBradyRSInfiniteEquiv (Γ : SimpleGraph V) (hconn : Γ.Connected)
    (v₀ : V) :
    PresentedGroup (bestvinaBradyRSRelators Γ hconn v₀) ≃* bestvinaBradySubgroup Γ := by
  let a : Fin 1 → V := fun _ ↦ v₀
  let r : Fin 1 → ℤ := fun _ ↦ 1
  let n : V → ℤ := fun _ ↦ 1
  let R := rsRelators Γ a r n
  let R_bb := bestvinaBradyRSRelators Γ hconn v₀
  let incl : FreeGroup V →* FreeGroup (ℤ × V) := FreeGroup.lift fun j ↦ FreeGroup.of (0, j)
  let subst : FreeGroup (ℤ × V) →* FreeGroup V := FreeGroup.lift (bbGenWord Γ hconn v₀)
  have hn : ∀ v, n v = vertexWeight Γ (canonicalChar Γ) v := fun v ↦ by
    simp [n, vertexWeight_def]
  have hbez : ∑ i : Fin 1, r i * n (a i) = 1 := by simp [r, n]
  let eRS := reidemeisterSchreierEquiv Γ (canonicalChar Γ) a r n hn hbez
  have hcomp_eRS : eRS.toMonoidHom.comp ((PresentedGroup.mk R).comp incl) =
      FreeGroup.lift fun j : V ↦
        (⟨edgeElem Γ j v₀, (bestvinaBradySubgroup_def Γ ▸
          edgeElem_mem_bestvinaBradySubgroup Γ j v₀)⟩ : (canonicalChar Γ).ker) := by
    apply FreeGroup.ext_hom; intro j
    change eRS (PresentedGroup.of (0, j)) = _
    simp only [eRS, reidemeisterSchreierEquiv_of]
    apply Subtype.ext
    simp [rsGen_def, transversalElem_eq_prod, a, r, n, edgeElem_def]
  have hcomp_sub :
      (canonicalChar Γ).ker.subtype.comp (FreeGroup.lift fun j : V ↦
        (⟨edgeElem Γ j v₀, (bestvinaBradySubgroup_def Γ ▸
          edgeElem_mem_bestvinaBradySubgroup Γ j v₀)⟩ :
          (canonicalChar Γ).ker)) = FreeGroup.lift fun j : V ↦ edgeElem Γ j v₀ := by
    apply FreeGroup.ext_hom; intro j; simp
  have hgen_eq : ∀ p : ℤ × V,
      PresentedGroup.mk R (incl (bbGenWord Γ hconn v₀ p)) = PresentedGroup.of p := fun p ↦ by
    apply eRS.injective
    have h2 := DFunLike.congr_fun hcomp_eRS (bbGenWord Γ hconn v₀ p)
    change eRS (PresentedGroup.mk R (incl (bbGenWord Γ hconn v₀ p))) = _ at h2
    rw [h2]; simp only [eRS, reidemeisterSchreierEquiv_of]
    apply Subtype.ext
    have h3 := DFunLike.congr_fun hcomp_sub (bbGenWord Γ hconn v₀ p)
    exact h3.trans (lift_bbGenWord_eq_rsGen Γ hconn v₀ p)
  have hsound_incl : ∀ x ∈ R_bb,
      FreeGroup.lift (PresentedGroup.of (rels := R) ∘ fun j : V ↦ (0, j)) x = 1 := by
    intro x hx
    have hcomp : FreeGroup.lift (PresentedGroup.of (rels := R) ∘ fun j : V ↦ (0, j)) =
        (PresentedGroup.mk R).comp incl := by
      apply FreeGroup.ext_hom; intro j
      simp only [FreeGroup.lift_apply_of, Function.comp_apply, MonoidHom.comp_apply]; rfl
    have hsubst_eq : ∀ w : FreeGroup (ℤ × V),
        PresentedGroup.mk R (incl (subst w)) = PresentedGroup.mk R w := by
      have hcomp4 : (PresentedGroup.mk R).comp (incl.comp subst) = PresentedGroup.mk R := by
        apply FreeGroup.ext_hom; intro p
        simpa [subst, PresentedGroup.of] using hgen_eq p
      exact fun w ↦ DFunLike.congr_fun hcomp4 w
    rw [hcomp, MonoidHom.comp_apply]
    rcases (mem_bestvinaBradyRSRelators_iff).mp hx with rfl | ⟨M, u, v, hadj, rfl⟩
    · apply eRS.injective
      have h1 : PresentedGroup.mk R (incl (FreeGroup.of v₀)) = PresentedGroup.of (0, v₀) := rfl
      rw [h1, map_one]
      simp only [eRS, reidemeisterSchreierEquiv_of]
      apply Subtype.ext
      simp [rsGen_def, transversalElem_eq_prod, a, r, n]
    · rw [hsubst_eq]
      exact PresentedGroup.one_of_mem (mem_rsRelators_iff.mpr (Or.inr ⟨M, u, v, hadj, rfl⟩))
  have hsound_subst : ∀ x ∈ R,
      FreeGroup.lift (PresentedGroup.mk R_bb ∘ bbGenWord Γ hconn v₀) x = 1 := by
    intro x hx
    have hcomp : FreeGroup.lift (PresentedGroup.mk R_bb ∘ bbGenWord Γ hconn v₀) =
        (PresentedGroup.mk R_bb).comp subst := by
      apply FreeGroup.ext_hom; intro p; simp [subst]
    rw [hcomp, MonoidHom.comp_apply]
    rcases mem_rsRelators_iff.mp hx with ⟨m, v, rfl⟩ | ⟨M, u, v, hadj, rfl⟩
    · have hcomm_one : ∀ g ∈ Subgroup.normalClosure (commutatorRelators Γ),
          PresentedGroup.mk R_bb (subst (reidemeisterRewriteFG n g)) = 1 := by
        intro g hg
        have hle : Subgroup.normalClosure
            {x : FreeGroup (ℤ × V) | ∃ (M : ℤ) (u v : V), Γ.Adj u v ∧
              x = reidemeisterRewriteFG n (transversalFG a r M *
                (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
                (transversalFG a r M)⁻¹)} ≤
            ((PresentedGroup.mk R_bb).comp subst).ker := by
          apply Subgroup.normalClosure_le_normal
          rintro _ ⟨M, u', v', hu'v', rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
          exact PresentedGroup.one_of_mem
            (mem_bestvinaBradyRSRelators_iff.mpr (Or.inr ⟨M, u', v', hu'v', rfl⟩))
        exact MonoidHom.mem_ker.mp
          (hle (reidemeisterRewriteFG_normalClosure_commutators Γ a r n hbez hg))
      let blockLift : FreeGroup V →* FreeGroup V :=
        FreeGroup.lift fun j ↦ FreeGroup.of j * (FreeGroup.of v₀)⁻¹
      have hker_block : ∀ (k : ℤ) (w : V),
          transversalFG a r k * FreeGroup.of w * (transversalFG a r (k + n w))⁻¹ ∈
            (charLift n).ker := fun k w ↦ by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
          charLift_transversalFG_of_bezout hbez, charLift_transversalFG_of_bezout hbez,
          charLift_of, ← ofAdd_add, mul_inv_cancel]
      have hker_block0 : ∀ j : V, FreeGroup.of j * (FreeGroup.of v₀)⁻¹ ∈ (charLift n).ker :=
        fun j ↦ by
          rw [MonoidHom.mem_ker, map_mul, map_inv, charLift_of, charLift_of]
          simp [n]
      let blockLiftKer : FreeGroup V →* (charLift n).ker :=
        FreeGroup.lift fun j ↦ ⟨_, hker_block0 j⟩
      have hblock_coe : ∀ w, (blockLiftKer w : FreeGroup V) = blockLift w := fun w ↦ by
        have hcomp2 : (charLift n).ker.subtype.comp blockLiftKer = blockLift := by
          apply FreeGroup.ext_hom; intro j; simp [blockLiftKer, blockLift]
        exact DFunLike.congr_fun hcomp2 w
      have hdiff_nc :
          (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹)⁻¹ *
            blockLift (bbGenWord Γ hconn v₀ (m, v)) ∈
              Subgroup.normalClosure (commutatorRelators Γ) := by
        have heq : FreeGroup.lift Γ.raagGen (transversalFG a r m * FreeGroup.of v *
              (transversalFG a r (m + n v))⁻¹) =
            FreeGroup.lift Γ.raagGen (blockLift (bbGenWord Γ hconn v₀ (m, v))) := by
          have hcomp2 : (FreeGroup.lift Γ.raagGen).comp blockLift =
              FreeGroup.lift fun j : V ↦ edgeElem Γ j v₀ := by
            apply FreeGroup.ext_hom; intro j; simp [blockLift, edgeElem_def]
          rw [← MonoidHom.comp_apply (FreeGroup.lift Γ.raagGen) blockLift, hcomp2,
            lift_bbGenWord_eq_rsGen]
          simp only [rsGen_def, transversalElem_def, map_mul, map_inv, FreeGroup.lift_apply_of]
          rfl
        have hmk : PresentedGroup.mk (commutatorRelators Γ)
            ((transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹)⁻¹ *
              blockLift (bbGenWord Γ hconn v₀ (m, v))) = 1 := by
          apply (presentedGroupEquiv Γ).symm.injective
          have heq' : ∀ w : FreeGroup V,
              (presentedGroupEquiv Γ).symm (PresentedGroup.mk (commutatorRelators Γ) w) =
                FreeGroup.lift Γ.raagGen w := fun w ↦ by
            have hc : (presentedGroupEquiv Γ).symm.toMonoidHom.comp
                (PresentedGroup.mk (commutatorRelators Γ)) = FreeGroup.lift Γ.raagGen := by
              apply FreeGroup.ext_hom; intro j
              simpa [PresentedGroup.of] using presentedGroupEquiv_symm_of Γ j
            exact DFunLike.congr_fun hc w
          rw [map_one, heq', map_mul, map_inv, heq, inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp hmk
      have hτ_eq : PresentedGroup.mk R_bb (subst (reidemeisterRewriteFG n
              (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹))) =
            PresentedGroup.mk R_bb (subst (reidemeisterRewriteFG n
              (blockLift (bbGenWord Γ hconn v₀ (m, v))))) := by
        apply eq_of_inv_mul_eq_one
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul,
          ← reidemeisterRewriteFG_inv _ (hker_block m v),
          ← reidemeisterRewriteFG_mul _ (Subgroup.inv_mem _ (hker_block m v))]
        exact hcomm_one _ hdiff_nc
      have hblock_agree :
          (PresentedGroup.mk R_bb).comp (subst.comp ((reidemeisterRewriteKerHom n).comp
            blockLiftKer)) = PresentedGroup.mk R_bb := by
        apply FreeGroup.ext_hom; intro j
        simp only [MonoidHom.comp_apply, reidemeisterRewriteKerHom_apply, blockLiftKer,
          FreeGroup.lift_apply_of]
        have hv₀ : PresentedGroup.mk R_bb (FreeGroup.of v₀) = 1 :=
          PresentedGroup.one_of_mem (mem_bestvinaBradyRSRelators_iff.mpr (Or.inl rfl))
        have hword : FreeGroup.of j * (FreeGroup.of v₀)⁻¹ =
            FreeGroup.mk [(j, true), (v₀, false)] := by
          change FreeGroup.mk [(j, true)] * (FreeGroup.mk [(v₀, true)])⁻¹ = _
          rw [FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl
        have hrw : reidemeisterRewrite n [(j, true), (v₀, false)] =
            FreeGroup.of (0, j) * (FreeGroup.of (0, v₀))⁻¹ := by
          rw [reidemeisterRewrite_def]
          simp only [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_cons_false,
            TauCeti.Schreier.rewrite_nil, charPerm_apply, charPerm_symm_apply, zero_add, n,
            sub_self]
          have hmk : FreeGroup.mk [(((0 : ℤ), j), true), (((0 : ℤ), v₀), false)] =
              FreeGroup.mk ([(((0 : ℤ), j), true)] ++ [(((0 : ℤ), v₀), false)]) := rfl
          rw [hmk, ← FreeGroup.mul_mk]; rfl
        rw [hword, reidemeisterRewriteFG_mk, hrw, map_mul, map_inv, map_mul, map_inv]
        simp only [subst, FreeGroup.lift_apply_of, bbGenWord_zero]
        rw [hv₀, inv_one, mul_one]
      have hτ_block : PresentedGroup.mk R_bb (subst (reidemeisterRewriteFG n
            (blockLift (bbGenWord Γ hconn v₀ (m, v))))) =
            PresentedGroup.mk R_bb (bbGenWord Γ hconn v₀ (m, v)) := by
        simpa [MonoidHom.comp_apply, reidemeisterRewriteKerHom_apply, hblock_coe] using
          DFunLike.congr_fun hblock_agree (bbGenWord Γ hconn v₀ (m, v))
      simp only [map_mul, map_inv]
      have hsub_gen : subst (FreeGroup.of (m, v)) = bbGenWord Γ hconn v₀ (m, v) := by
        simp [subst]
      rw [hsub_gen, hτ_eq, hτ_block, inv_mul_cancel]
    · exact PresentedGroup.one_of_mem
        (mem_bestvinaBradyRSRelators_iff.mpr (Or.inr ⟨M, u, v, hadj, rfl⟩))
  let toR : PresentedGroup R_bb →* PresentedGroup R := PresentedGroup.toGroup hsound_incl
  let ofR : PresentedGroup R →* PresentedGroup R_bb := PresentedGroup.toGroup hsound_subst
  have hequiv : PresentedGroup R_bb ≃* PresentedGroup R :=
    MonoidHom.toMulEquiv toR ofR
      (PresentedGroup.ext fun j ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toR, ofR, PresentedGroup.toGroup.of]
        change (PresentedGroup.toGroup hsound_subst) (PresentedGroup.of (rels := R) (0, j)) = _
        rw [PresentedGroup.toGroup.of]
        exact congrArg (PresentedGroup.mk R_bb) (bbGenWord_zero Γ hconn v₀ j))
      (PresentedGroup.ext fun p ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toR, ofR,
          PresentedGroup.toGroup.of, Function.comp_apply]
        have hcomp_toR : toR.comp (PresentedGroup.mk R_bb) = (PresentedGroup.mk R).comp incl := by
          apply FreeGroup.ext_hom; intro j
          simp only [MonoidHom.comp_apply, toR, incl, FreeGroup.lift_apply_of]
          change PresentedGroup.toGroup hsound_incl (PresentedGroup.of j) =
            PresentedGroup.of (0, j)
          rw [PresentedGroup.toGroup.of]; rfl
        have h1 : toR (PresentedGroup.mk R_bb (bbGenWord Γ hconn v₀ p)) =
            PresentedGroup.mk R (incl (bbGenWord Γ hconn v₀ p)) :=
          DFunLike.congr_fun hcomp_toR (bbGenWord Γ hconn v₀ p)
        exact h1.trans (hgen_eq p))
  exact (hequiv.trans eRS).trans (MulEquiv.subgroupCongr (bestvinaBradySubgroup_def Γ).symm)

/-- Generator map of `bestvinaBradyRSInfiniteEquiv`: `x_{0, i} ↦ a_i a_{v₀}⁻¹`. -/
@[simp] theorem bestvinaBradyRSInfiniteEquiv_of (Γ : SimpleGraph V) (hconn : Γ.Connected)
    (v₀ i : V) :
    bestvinaBradyRSInfiniteEquiv Γ hconn v₀ (PresentedGroup.of i) =
      ⟨edgeElem Γ i v₀, edgeElem_mem_bestvinaBradySubgroup Γ i v₀⟩ := by
  apply Subtype.ext
  simp [bestvinaBradyRSInfiniteEquiv, PresentedGroup.toGroup.of, rsGen_def,
    transversalElem_eq_prod, edgeElem_def]

/-- For any finite connected graph `Γ`, the Bestvina--Brady subgroup `bestvinaBradySubgroup Γ` is
finitely generated. -/
theorem fg_bestvinaBradySubgroup_of_connected_via_char [Finite V] {Γ : SimpleGraph V}
    (hconn : Γ.Connected) :
    Group.FG (bestvinaBradySubgroup Γ) := by
  have hneV : Nonempty V := hconn.nonempty
  have hL : livingVerts Γ (canonicalChar Γ) = Set.univ := by
    ext v; simp [mem_livingVerts_iff]
  have hconnL : (livingGraph Γ (canonicalChar Γ)).Connected := by
    let e : Γ ≃g livingGraph Γ (canonicalChar Γ) :=
      { toFun := fun v ↦ ⟨v, hL ▸ Set.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by simp }
    exact e.connected_iff.mp hconn
  have hdomL : IsZeroDominating Γ (livingVerts Γ (canonicalChar Γ)) := by
    rw [hL]; exact isZeroDominating_univ Γ
  rw [bestvinaBradySubgroup_def]
  exact (ker_fg_iff_connected_and_isZeroDominating (canonicalChar_surjective Γ)).mpr
    ⟨hconnL, hdomL⟩

end BestvinaBradyCor

/-! ### 3. Proof-Step Counterexample on `(K₂, (1, 2))` for Discrepancy 2 -/

section Discrepancy2

/-- Character on `(⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup` sending `0 ↦ 1` and `1 ↦ 2`. -/
noncomputable def k2OneTwoChar :
    (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup →* Multiplicative ℤ :=
  (⊤ : SimpleGraph (Fin 2)).raagLift
    (fun i ↦ Multiplicative.ofAdd ((![1, 2] i : ℕ) : ℤ))
    (fun {_ _} _ ↦ Commute.all _ _)

/-- Evaluation of `k2OneTwoChar` on a generator of `(⊤ : SimpleGraph (Fin 2))`. -/
@[simp] theorem k2OneTwoChar_raagGen (i : Fin 2) :
    k2OneTwoChar ((⊤ : SimpleGraph (Fin 2)).raagGen i) =
      Multiplicative.ofAdd ((![1, 2] i : ℕ) : ℤ) := by
  rw [k2OneTwoChar]
  exact (⊤ : SimpleGraph (Fin 2)).raagLift_raagGen _ (fun {_ _} _ ↦ Commute.all _ _) i

/-- The single-sided Type-(2) edge expansion
`w_x e_{1, 0}^N w_x⁻¹ = (w_x a₁^{N/n₁} w_{x+N}⁻¹) * (w_{x+N} a₀^{-N/n₀} w_x⁻¹)` expressed as a
word in `FreeGroup (ℤ × Fin 2)` at `x`, `N = 2`, `n = ![1, 2]` uses generators at `(x, 1)`,
`(x + 1, 0)`, and `(x, 0)`. -/
def paperTypeTwoEdgeWord (x : ℤ) : FreeGroup (ℤ × Fin 2) :=
  FreeGroup.of (x, 1) * (FreeGroup.of (x + 1, 0))⁻¹ * (FreeGroup.of (x, 0))⁻¹

/-- Proof-step counterexample for Discrepancy 2: on `K₂ = ⊤ : SimpleGraph (Fin 2)` with weights
`n = ![1, 2]`, Bézout witness `a = ![0]`, `r = ![1]` (`ℓ = 1`, `rMax r = 1`, `lcmWeight n = 2`),
the strict inequality `N ^ 2 < r * N ^ 2` fails (`4 < 4` is false), the paper bound
`ℓ * rMax r * (lcmWeight n) ^ 2` equals `4`, and at `m = 3`, `i = 1` (`d' = 1`, `x = d' + n₁ = 3`),
the single-sided Type-(2) expansion `paperTypeTwoEdgeWord 3` uses generator index `4 ≥ 4`, with
nonzero `(4, 0)`-coordinate in the abelianization `ℤ^(ℤ × Fin 2)`. -/
theorem erratum2_type2_index_ge_paper_bound :
    let n : Fin 2 → ℕ := ![1, 2]
    let a : Fin 1 → Fin 2 := ![0]
    let r : Fin 1 → ℤ := ![1]
    let paperBound : ℕ := 1 * rMax r * lcmWeight n ^ 2
    ¬ (lcmWeight n ^ 2 < rMax r * lcmWeight n ^ 2) ∧
      paperBound = 4 ∧
      (∑ t : Fin 1, r t * (n (a t) : ℤ)) = 1 ∧
      (∀ t : Fin 1,
        vertexWeight (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar (a t) = (n (a t) : ℤ)) ∧
      ((3 : ℤ) * r 0 % (lcmWeight n : ℤ)) * (n (a 0) : ℤ) + (n 1 : ℤ) = 3 ∧
      (3 + (lcmWeight n : ℤ) - (n 0 : ℤ)).natAbs ≥ paperBound ∧
      (Group.Abelianization.lift (FreeGroup.lift fun p : ℤ × Fin 2 ↦
        Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))))
          (Group.Abelianization.of (paperTypeTwoEdgeWord 3)) ≠
        Group.Abelianization.lift (FreeGroup.lift fun p : ℤ × Fin 2 ↦
          if p.1.natAbs < paperBound then Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))
          else 1)
          (Group.Abelianization.of (paperTypeTwoEdgeWord 3)) := by
  intro n a r paperBound
  have hlcm : lcmWeight n = 2 := by
    apply Nat.dvd_antisymm
    · rw [lcmWeight_def, Finset.lcm_dvd_iff]
      intro v _; fin_cases v <;> decide
    · have h1 := dvd_lcmWeight (n := n) (by decide : n 1 ≠ 0)
      change (2 : ℕ) ∣ lcmWeight n at h1
      exact h1
  have hr : rMax r = 1 := by
    apply le_antisymm
    · rw [rMax_def, Finset.sup_le_iff]; intro i _; fin_cases i; decide
    · have h0 := natAbs_le_rMax r 0
      change 1 ≤ rMax r at h0
      exact h0
  have hpb : paperBound = 4 := by
    change 1 * rMax r * lcmWeight n ^ 2 = 4; rw [hr, hlcm]
    norm_num
  refine ⟨?_, hpb, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hr, hlcm]; decide
  · intro t; fin_cases t
    simp [vertexWeight_def, a, n]
  · rw [hlcm]; decide
  · rw [hpb, hlcm]; decide
  · intro heq
    let eval40 : Multiplicative (ℤ × Fin 2 →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (4, (0 : Fin 2)))
    have h40 := congrArg eval40 heq
    have h1 : eval40 ((Group.Abelianization.lift (FreeGroup.lift fun p : ℤ × Fin 2 ↦
        Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))))
        (Group.Abelianization.of (paperTypeTwoEdgeWord 3))) = Multiplicative.ofAdd (-1 : ℤ) := by
      simp [paperTypeTwoEdgeWord, eval40]
    have h2 : eval40 ((Group.Abelianization.lift (FreeGroup.lift fun p : ℤ × Fin 2 ↦
        if p.1.natAbs < paperBound then Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))
        else 1))
        (Group.Abelianization.of (paperTypeTwoEdgeWord 3))) = 1 := by
      simp [paperTypeTwoEdgeWord, hpb, eval40]
    rw [h1, h2] at h40
    exact absurd (Multiplicative.toAdd.congr_arg h40) (by decide)

/-- Despite the proof-step gap at `r = 1`, the finite-generation statement itself holds on
`(K₂, (1, 2))` at the exact paper bound `4 = 1 * rMax ![1] * lcmWeight ![1, 2] ^ 2`. -/
theorem k2OneTwoChar_ker_eq_closure_paperBound :
    k2OneTwoChar.ker =
      Subgroup.closure
        (rsGenBounded (⊤ : SimpleGraph (Fin 2)) (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → ℤ)
          (fun w ↦ ((![1, 2] w : ℕ) : ℤ)) 4) := by
  let n : Fin 2 → ℕ := ![1, 2]
  let a : Fin 1 → Fin 2 := ![0]
  let r : Fin 1 → ℤ := ![1]
  have hn : ∀ w, (n w : ℤ) = vertexWeight (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar w := fun w ↦ by
    fin_cases w <;> simp [vertexWeight_def, n]
  have hL : livingVerts (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar = Set.univ := by
    ext v; rw [mem_livingVerts_iff_vertexWeight_ne_zero, ← hn v]; fin_cases v <;> decide
  have ha : ∀ i, a i ∈ livingVerts (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar := fun _ ↦
    hL ▸ Set.mem_univ _
  have hconn : (livingGraph (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar).Connected := by
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨0, hL ▸ Set.mem_univ 0⟩⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact ⟨Walk.cons (by rw [livingGraph_adj]; exact Subtype.coe_ne_coe.mpr hxy) .nil⟩
  have hdom : IsZeroDominating (⊤ : SimpleGraph (Fin 2))
      (livingVerts (⊤ : SimpleGraph (Fin 2)) k2OneTwoChar) :=
    hL ▸ isZeroDominating_univ _
  have hlcm : lcmWeight n = 2 := by
    apply Nat.dvd_antisymm
    · rw [lcmWeight_def, Finset.lcm_dvd_iff]; intro v _; fin_cases v <;> decide
    · exact dvd_lcmWeight (n := n) (by decide : n 1 ≠ 0)
  have hr : rMax r = 1 := by
    apply le_antisymm
    · rw [rMax_def, Finset.sup_le_iff]; intro i _; fin_cases i; decide
    · exact natAbs_le_rMax r 0
  have hB : genBound 1 (rMax r) (lcmWeight n) ≤ 4 := by
    rw [genBound_def, hr, hlcm]; norm_num
  exact ker_eq_closure_rsGenBounded a r n hn ha (by decide) hconn hdom hB

end Discrepancy2

end Papers.arxiv_2409_06315
