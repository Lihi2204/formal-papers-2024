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

public import PaperLib.GroupTheory.RightAngledArtin.Functoriality
public import TauCeti.GroupTheory.Presentation.Schreier.Rewriting

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Presentation.Schreier.Presentation

/-!
# Reidemeister--Schreier Presentation for Rational Characters of RAAGs

Given `Γ : SimpleGraph V` and `φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ`, this module
formalizes the rational-character setting, the Reidemeister rewriting homomorphism, and the
Reidemeister--Schreier presentation of `φ.ker` under standard Lean axioms.

## Main declarations

* `livingVerts`, `livingGraph`, `vertexWeight`, `signFlipEquiv`, `kerEquivSignFlipKer`,
  `exists_bezout_witness`: living vertices, induced living subgraph, integer weights, sign-flipping
  reduction to nonnegative weights, and Bézout witnesses.
* `zpowWord`, `transversalWord`, `transversalFG`, `transversalElem`, `charPerm`, `charLift`,
  `reidemeisterRewrite`, `rsGen`, `rsGen_mem_ker`: transversal words `w_m`, right-translation
  action on `ℤ`, Reidemeister rewriting `τ`, and Reidemeister--Schreier generators `x_{m, v}`.
* `reidemeisterRewrite_eq_of_mk_eq`, `reidemeisterRewriteFG`, `reidemeisterRewriteFG_mul`,
  `reidemeisterRewriteFG_inv`, `reidemeisterRewriteKerHom`, `reidemeisterRewriteFG_conj_commutator`:
  descent of `τ` to `FreeGroup V`, homomorphism property on `(charLift n).ker`, and commutator
  conjugate splitting.
* `rsRelators`, `reidemeisterSchreierEquiv`, `reidemeisterSchreierEquiv_of`,
  `reidemeisterSchreierEquiv_symm_rsGen`, `reidemeisterSchreierEquiv_mk_reidemeisterRewriteFG`,
  `closure_range_rsGen`: Reidemeister--Schreier presentation
  `PresentedGroup (rsRelators Γ a r n) ≃* φ.ker`.

## Source correspondence

Anchors refer to `main.tex` (lines 497--584):

* Setting (lines 497--502): `livingVerts`, `livingGraph`, `vertexWeight`, `signFlipEquiv`,
  `vertexWeight_comp_signFlipEquiv_nonneg`, `livingVerts_comp_signFlipEquiv`,
  `kerEquivSignFlipKer`, `exists_bezout_witness`.
* Definition 3.4 (lines 513--528), Remark 3.6 (lines 542--553): `transversalWord`,
  `transversalElem`, `map_transversalElem_of_bezout`, `charPerm`, `reidemeisterRewrite`,
  `reidemeisterRewrite_three_letter`, `rsGen`, `rsGen_mem_ker`.
* Lemma 3.7 (lines 558--570): `reidemeisterRewrite_eq_of_mk_eq`, `reidemeisterRewriteFG`,
  `reidemeisterRewriteFG_mul`, `reidemeisterRewriteFG_inv`, `reidemeisterRewriteKerHom`,
  `reidemeisterRewriteFG_conj_commutator`.
* Theorem 3.5 (lines 534--540): `rsRelators`, `reidemeisterSchreierEquiv`,
  `reidemeisterSchreierEquiv_of`, `closure_range_rsGen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06315

open TauCeti SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### Living vertices, weights, sign-flipping reduction, and Bézout witnesses -/

section Setting
variable {V : Type*} (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)

/-- The set of living vertices of `Γ` with respect to a rational character `φ`. -/
def livingVerts : Set V := {v | φ (Γ.raagGen v) ≠ 1}
theorem livingVerts_def : livingVerts Γ φ = {v | φ (Γ.raagGen v) ≠ 1} := by rw [livingVerts]
@[simp, grind =] theorem mem_livingVerts_iff {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {v : V} :
    v ∈ livingVerts Γ φ ↔ φ (Γ.raagGen v) ≠ 1 := by rw [livingVerts_def]; exact Iff.rfl

/-- The living subgraph `Γ_L` induced by `livingVerts Γ φ`. -/
def livingGraph : SimpleGraph (livingVerts Γ φ) := Γ.induce (livingVerts Γ φ)
theorem livingGraph_def : livingGraph Γ φ = Γ.induce (livingVerts Γ φ) := by rw [livingGraph]
@[simp, grind =] theorem livingGraph_adj {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {u v : livingVerts Γ φ} :
    (livingGraph Γ φ).Adj u v ↔ Γ.Adj u.1 v.1 := by rw [livingGraph_def]; exact Iff.rfl

/-- The integer weight assigned to vertex `v` by `φ`. -/
noncomputable def vertexWeight (v : V) : ℤ := Multiplicative.toAdd (φ (Γ.raagGen v))
theorem vertexWeight_def (v : V) :
    vertexWeight Γ φ v = Multiplicative.toAdd (φ (Γ.raagGen v)) := by rw [vertexWeight]
@[simp, grind =] theorem ofAdd_vertexWeight (v : V) :
    Multiplicative.ofAdd (vertexWeight Γ φ v) = φ (Γ.raagGen v) := by
  rw [vertexWeight_def]; exact ofAdd_toAdd _

/-- A vertex is living if and only if its integer weight is nonzero. -/
theorem mem_livingVerts_iff_vertexWeight_ne_zero {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {v : V} :
    v ∈ livingVerts Γ φ ↔ vertexWeight Γ φ v ≠ 0 := by
  rw [mem_livingVerts_iff, vertexWeight_def]
  exact ⟨fun h h0 ↦ h (by rw [← ofAdd_toAdd (φ (Γ.raagGen v)), h0]; rfl),
    fun h h1 ↦ h (by rw [h1]; rfl)⟩

/-- A living vertex with nonnegative weight has strictly positive weight. -/
theorem vertexWeight_pos_of_mem_livingVerts {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {v : V}
    (hnonneg : 0 ≤ vertexWeight Γ φ v) (hv : v ∈ livingVerts Γ φ) : 0 < vertexWeight Γ φ v :=
  lt_of_le_of_ne hnonneg (mem_livingVerts_iff_vertexWeight_ne_zero.mp hv).symm

private noncomputable def signFlipGen (v : V) : Γ.RightAngledArtinGroup :=
  if vertexWeight Γ φ v < 0 then (Γ.raagGen v)⁻¹ else Γ.raagGen v
private lemma commute_signFlipGen {u v : V} (hadj : Γ.Adj u v) :
    Commute (signFlipGen Γ φ u) (signFlipGen Γ φ v) := by
  have hc := Γ.commute_raagGen_of_adj hadj; unfold signFlipGen
  split_ifs <;> [exact hc.inv_left.inv_right; exact hc.inv_left; exact hc.inv_right; exact hc]
private noncomputable def signFlipHom : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup :=
  Γ.raagLift (signFlipGen Γ φ) fun hadj ↦ commute_signFlipGen Γ φ hadj
private lemma signFlipHom_comp_self :
    (signFlipHom Γ φ).comp (signFlipHom Γ φ) = MonoidHom.id Γ.RightAngledArtinGroup := by
  apply Γ.raag_hom_ext; intro v
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, signFlipHom, SimpleGraph.raagLift_raagGen,
    signFlipGen]
  split_ifs with h <;> simp [signFlipGen, h]

/-- Involutive sign-flipping automorphism of `Γ.RightAngledArtinGroup` inverting generators of
strictly negative weight and fixing the rest. -/
noncomputable def signFlipEquiv : Γ.RightAngledArtinGroup ≃* Γ.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv (signFlipHom Γ φ) (signFlipHom Γ φ)
    (signFlipHom_comp_self Γ φ) (signFlipHom_comp_self Γ φ)
/-- Generator evaluation formula for `signFlipEquiv`. -/
theorem signFlipEquiv_raagGen (v : V) :
    signFlipEquiv Γ φ (Γ.raagGen v) =
      if vertexWeight Γ φ v < 0 then (Γ.raagGen v)⁻¹ else Γ.raagGen v :=
  Γ.raagLift_raagGen (signFlipGen Γ φ) (fun hadj ↦ commute_signFlipGen Γ φ hadj) v
@[simp, grind =] theorem signFlipEquiv_raagGen_of_neg {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {v : V} (hv : vertexWeight Γ φ v < 0) :
    signFlipEquiv Γ φ (Γ.raagGen v) = (Γ.raagGen v)⁻¹ := by
  rw [signFlipEquiv_raagGen, ite_eq_left hv]
@[simp, grind =] theorem signFlipEquiv_raagGen_of_nonneg {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {v : V} (hv : 0 ≤ vertexWeight Γ φ v) :
    signFlipEquiv Γ φ (Γ.raagGen v) = Γ.raagGen v := by
  rw [signFlipEquiv_raagGen, ite_eq_right (not_lt.mpr hv)]
@[simp, grind =] theorem signFlipEquiv_symm :
    (signFlipEquiv Γ φ).symm = signFlipEquiv Γ φ := by rw [signFlipEquiv]; rfl
@[simp, grind =] theorem signFlipEquiv_apply_apply (x : Γ.RightAngledArtinGroup) :
    signFlipEquiv Γ φ (signFlipEquiv Γ φ x) = x := (signFlipEquiv Γ φ).left_inv x
@[simp, grind =] theorem vertexWeight_comp_signFlipEquiv (v : V) :
    vertexWeight Γ
      (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)) v =
      |vertexWeight Γ φ v| := by
  rw [vertexWeight_def, MonoidHom.comp_apply, MonoidHom.coe_ofClass, signFlipEquiv_raagGen]
  split_ifs with h
  · rw [map_inv, toAdd_inv, ← vertexWeight_def, abs_of_neg h]
  · rw [← vertexWeight_def, abs_of_nonneg (not_lt.mp h)]

/-- After applying `signFlipEquiv`, every vertex has nonnegative weight. -/
theorem vertexWeight_comp_signFlipEquiv_nonneg (v : V) :
    0 ≤ vertexWeight Γ
      (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)) v := by
  rw [vertexWeight_comp_signFlipEquiv]; exact abs_nonneg _

/-- Precomposing `φ` with `signFlipEquiv Γ φ` preserves `livingVerts`. -/
@[simp, grind =] theorem livingVerts_comp_signFlipEquiv :
    livingVerts Γ
      (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)) =
      livingVerts Γ φ := by
  ext v; rw [mem_livingVerts_iff_vertexWeight_ne_zero, mem_livingVerts_iff_vertexWeight_ne_zero,
    vertexWeight_comp_signFlipEquiv, abs_ne_zero]

/-- Multiplicative equivalence `φ.ker ≃* (φ.comp ↑(signFlipEquiv Γ φ)).ker`. -/
noncomputable def kerEquivSignFlipKer :
    φ.ker ≃*
      (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)).ker where
  toFun x := ⟨signFlipEquiv Γ φ x.1, by
    change φ (signFlipEquiv Γ φ (signFlipEquiv Γ φ x.1)) = 1
    rw [signFlipEquiv_apply_apply]; exact x.2⟩
  invFun y := ⟨signFlipEquiv Γ φ y.1, y.2⟩
  left_inv x := Subtype.ext (signFlipEquiv_apply_apply Γ φ x.1)
  right_inv y := Subtype.ext (signFlipEquiv_apply_apply Γ φ y.1)
  map_mul' x y := Subtype.ext (map_mul (signFlipEquiv Γ φ) x.1 y.1)
@[simp, grind =] theorem kerEquivSignFlipKer_apply_coe (x : φ.ker) :
    ((kerEquivSignFlipKer Γ φ x :
      (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)).ker) :
      Γ.RightAngledArtinGroup) = signFlipEquiv Γ φ x.1 := by rw [kerEquivSignFlipKer]; rfl
@[simp, grind =] theorem kerEquivSignFlipKer_symm_apply_coe
    (y : (φ.comp (signFlipEquiv Γ φ : Γ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup)).ker) :
    (((kerEquivSignFlipKer Γ φ).symm y : φ.ker) : Γ.RightAngledArtinGroup) =
      signFlipEquiv Γ φ y.1 := by rw [kerEquivSignFlipKer]; rfl

private lemma apply_eq_ofAdd_sum_toFinsuppInt (g : Γ.RightAngledArtinGroup) :
    φ g = Multiplicative.ofAdd
      (∑ v ∈ (Multiplicative.toAdd (Γ.toFinsuppInt g)).support,
        (Multiplicative.toAdd (Γ.toFinsuppInt g)) v * vertexWeight Γ φ v) := by
  let evalFinsupp : (V →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun v ↦ AddMonoidHom.mulRight (vertexWeight Γ φ v)
  have hφψ : φ = evalFinsupp.toMultiplicative.comp Γ.toFinsuppInt :=
    Γ.raag_hom_ext fun v ↦ by simp [evalFinsupp]
  conv_lhs => rw [hφψ]
  simp [evalFinsupp, Finsupp.liftAddHom_apply, Finsupp.sum]

/-- For any surjective character `φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ`, there exists a
finite injective family of living vertices `a : Fin ℓ → V` (`0 < ℓ`) and nonzero integer exponents
`r : Fin ℓ → ℤ` satisfying `∑ i, r i * vertexWeight Γ φ (a i) = 1`. -/
theorem exists_bezout_witness {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (hφ : Function.Surjective φ) :
    ∃ (ℓ : ℕ) (a : Fin ℓ → V) (r : Fin ℓ → ℤ),
      0 < ℓ ∧ Function.Injective a ∧ (∀ i, a i ∈ livingVerts Γ φ) ∧
      (∀ i, r i ≠ 0) ∧ ∑ i, r i * vertexWeight Γ φ (a i) = 1 := by
  classical
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (1 : ℤ))
  let c : V →₀ ℤ := Multiplicative.toAdd (Γ.toFinsuppInt g)
  have hsum_supp : ∑ v ∈ c.support, c v * vertexWeight Γ φ v = 1 := by
    have h1 := apply_eq_ofAdd_sum_toFinsuppInt Γ φ g
    rw [hg] at h1; exact (Multiplicative.ofAdd.injective h1).symm
  let S : Finset V := c.support.filter fun v ↦ vertexWeight Γ φ v ≠ 0
  have hsum_S : ∑ v ∈ S, c v * vertexWeight Γ φ v = 1 := by
    rw [← hsum_supp]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvS ↦ by
      have hw : vertexWeight Γ φ v = 0 := by
        by_contra hne; exact hvS (Finset.mem_filter.mpr ⟨hv, hne⟩)
      simp [hw]
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum_S
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun i ↦ (e i).1, fun i ↦ c (e i).1, hS_ne.card_pos,
    Subtype.val_injective.comp e.injective,
    fun i ↦ mem_livingVerts_iff_vertexWeight_ne_zero.mpr (Finset.mem_filter.mp (e i).2).2,
    fun i ↦ Finsupp.mem_support_iff.mp (Finset.mem_filter.mp (e i).2).1, ?_⟩
  rw [← hsum_S, ← Finset.sum_coe_sort S (fun v ↦ c v * vertexWeight Γ φ v)]
  exact Fintype.sum_equiv e (fun i : Fin S.card ↦ c (e i).1 * vertexWeight Γ φ (e i).1)
    (fun x : S ↦ c x.1 * vertexWeight Γ φ x.1) (fun _ ↦ rfl)

end Setting

/-! ### Transversal words, Reidemeister rewriting, and Reidemeister--Schreier generators -/

section Rewriting

variable {V : Type*}

private lemma mk_cons_true {α : Type*} (a : α) (w : TauCeti.PresentationWord α) :
    FreeGroup.mk ((a, true) :: w) = FreeGroup.of a * FreeGroup.mk w := by
  change FreeGroup.mk ([(a, true)] ++ w) = _; rw [← FreeGroup.mul_mk]; rfl
private lemma mk_cons_false {α : Type*} (a : α) (w : TauCeti.PresentationWord α) :
    FreeGroup.mk ((a, false) :: w) = (FreeGroup.of a)⁻¹ * FreeGroup.mk w := by
  change FreeGroup.mk ([(a, false)] ++ w) = _; rw [← FreeGroup.mul_mk]
  simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
private lemma prod_map_ofAdd_list {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun x ↦ Multiplicative.ofAdd (f x)).prod = Multiplicative.ofAdd (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← ofAdd_add]
private lemma mk_flatMap {α β : Type*} (l : List α) (f : α → TauCeti.PresentationWord β) :
    FreeGroup.mk (l.flatMap f) = (l.map fun x ↦ FreeGroup.mk (f x)).prod := by
  induction l with
  | nil => exact FreeGroup.one_eq_mk.symm
  | cons x l ih => rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk, ih]

/-- Signed presentation word representing `v ^ k` in `FreeGroup V`, with `zpowWord v 0 = []`. -/
def zpowWord (v : V) (k : ℤ) : TauCeti.PresentationWord V :=
  List.replicate k.natAbs (v, decide (0 ≤ k))
theorem zpowWord_def (v : V) (k : ℤ) :
    zpowWord v k = List.replicate k.natAbs (v, decide (0 ≤ k)) := by rw [zpowWord]
@[simp, grind =] theorem zpowWord_zero (v : V) : zpowWord v 0 = [] := by rw [zpowWord_def]; rfl
@[simp, grind =] theorem mk_zpowWord (v : V) (k : ℤ) :
    FreeGroup.mk (zpowWord v k) = FreeGroup.of v ^ k := by
  have hrep : ∀ (s : Bool) (m : ℕ), FreeGroup.mk (List.replicate m (v, s)) =
      (if s then FreeGroup.of v else (FreeGroup.of v)⁻¹) ^ m := fun s m ↦ by
    induction m with
    | zero => rw [List.replicate_zero, ← FreeGroup.one_eq_mk, pow_zero]
    | succ m ih =>
      rw [List.replicate_succ]; cases s
      · rw [mk_cons_false, ih, ite_eq_right (by decide), pow_succ']
      · rw [mk_cons_true, ih, ite_eq_left rfl, pow_succ']
  cases k with
  | ofNat n => simp [zpowWord, hrep]
  | negSucc n =>
    have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
    simp only [zpowWord, Int.natAbs_negSucc, hneg, decide_false, zpow_negSucc, hrep false (n + 1),
      Bool.false_eq_true, ↓reduceIte, inv_pow]
@[simp, grind =] theorem invRev_zpowWord (v : V) (k : ℤ) :
    FreeGroup.invRev (zpowWord v k) = zpowWord v (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [zpowWord, FreeGroup.invRev]
    | succ n =>
      have hpos : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
      have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [Int.ofNat_eq_natCast, zpowWord_def, decide_eq_true hpos, decide_eq_false hneg,
        Int.natAbs_neg, Int.natAbs_natCast, FreeGroup.invRev, List.map_replicate,
        List.reverse_replicate, Bool.not_true]
  | negSucc n =>
    have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
    have hpos : (0 : ℤ) ≤ -(Int.negSucc n) := by omega
    simp only [zpowWord_def, decide_eq_false hneg, decide_eq_true hpos, Int.natAbs_neg,
      FreeGroup.invRev, List.map_replicate, List.reverse_replicate, Bool.not_false]

/-- Transversal presentation word `w_m = a_0^(m * r_0) ⋯ a_{ℓ - 1}^(m * r_{ℓ - 1})`. -/
def transversalWord {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (m : ℤ) :
    TauCeti.PresentationWord V :=
  (List.finRange ℓ).flatMap fun i ↦ zpowWord (a i) (m * r i)
theorem transversalWord_def {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (m : ℤ) :
    transversalWord a r m = (List.finRange ℓ).flatMap fun i ↦ zpowWord (a i) (m * r i) := by
  rw [transversalWord]
@[simp, grind =] theorem transversalWord_zero {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) :
    transversalWord a r 0 = [] := by simp [transversalWord]

/-- Free-group transversal element `w_m ∈ FreeGroup V` represented by `transversalWord a r m`. -/
def transversalFG {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (m : ℤ) : FreeGroup V :=
  FreeGroup.mk (transversalWord a r m)
theorem transversalFG_def {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (m : ℤ) :
    transversalFG a r m = FreeGroup.mk (transversalWord a r m) := by rw [transversalFG]
@[simp, grind =] theorem transversalFG_zero {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) :
    transversalFG a r 0 = 1 := by
  rw [transversalFG_def, transversalWord_zero, ← FreeGroup.one_eq_mk]
/-- Product expansion of `transversalFG a r m`. -/
theorem transversalFG_eq_prod {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (m : ℤ) :
    transversalFG a r m = ((List.finRange ℓ).map fun i ↦ FreeGroup.of (a i) ^ (m * r i)).prod := by
  rw [transversalFG_def, transversalWord_def, mk_flatMap]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ mk_zpowWord (a i) (m * r i))

/-- Transversal element `w_m ∈ Γ.RightAngledArtinGroup`. -/
noncomputable def transversalElem (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (m : ℤ) : Γ.RightAngledArtinGroup :=
  FreeGroup.lift Γ.raagGen (transversalFG a r m)
theorem transversalElem_def (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (m : ℤ) : transversalElem Γ a r m = FreeGroup.lift Γ.raagGen (transversalFG a r m) := by
  rw [transversalElem]
@[simp, grind =] theorem transversalElem_zero (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V)
    (r : Fin ℓ → ℤ) : transversalElem Γ a r 0 = 1 := by simp [transversalElem]
/-- Product expansion of `transversalElem Γ a r m` in `Γ.RightAngledArtinGroup`. -/
theorem transversalElem_eq_prod (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (m : ℤ) :
    transversalElem Γ a r m =
      ((List.finRange ℓ).map fun i ↦ Γ.raagGen (a i) ^ (m * r i)).prod := by
  rw [transversalElem_def, transversalFG_eq_prod, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ by simp)

/-- Image of `transversalElem Γ a r m` under a character `φ`. -/
theorem map_transversalElem {Γ : SimpleGraph V}
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (m : ℤ) :
    φ (transversalElem Γ a r m) =
      Multiplicative.ofAdd (m * ∑ i, r i * vertexWeight Γ φ (a i)) := by
  rw [transversalElem_eq_prod, map_list_prod, List.map_map]
  have h1 : ((List.finRange ℓ).map (φ ∘ fun i ↦ Γ.raagGen (a i) ^ (m * r i))) =
      ((List.finRange ℓ).map fun i ↦
        Multiplicative.ofAdd (m * (r i * vertexWeight Γ φ (a i)))) :=
    List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, map_zpow, ← ofAdd_vertexWeight, ← ofAdd_zsmul, zsmul_eq_mul,
        Int.cast_id, mul_assoc]
  rw [h1, prod_map_ofAdd_list, Finset.mul_sum, Fin.sum_univ_def]

/-- When `∑ i, r i * vertexWeight Γ φ (a i) = 1`, `φ (transversalElem Γ a r m) = ofAdd m`. -/
theorem map_transversalElem_of_bezout {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {ℓ : ℕ} {a : Fin ℓ → V} {r : Fin ℓ → ℤ}
    (hbez : ∑ i, r i * vertexWeight Γ φ (a i) = 1) (m : ℤ) :
    φ (transversalElem Γ a r m) = Multiplicative.ofAdd m := by
  rw [map_transversalElem, hbez, mul_one]

/-- Integer-shift permutation on `ℤ` associated to vertex weight `n v`. -/
def charPerm (n : V → ℤ) (v : V) : Equiv.Perm ℤ := Equiv.addRight (n v)
theorem charPerm_def (n : V → ℤ) (v : V) : charPerm n v = Equiv.addRight (n v) := by
  rw [charPerm]
@[simp, grind =] theorem charPerm_apply (n : V → ℤ) (v : V) (m : ℤ) :
    charPerm n v m = m + n v := by rw [charPerm_def]; rfl
@[simp, grind =] theorem charPerm_symm_apply (n : V → ℤ) (v : V) (m : ℤ) :
    (charPerm n v).symm m = m - n v := by simp [charPerm, sub_eq_add_neg]

/-- Free-group lift of the integer weight assignment `n : V → ℤ`. -/
def charLift (n : V → ℤ) : FreeGroup V →* Multiplicative ℤ :=
  FreeGroup.lift fun v ↦ Multiplicative.ofAdd (n v)
theorem charLift_def (n : V → ℤ) :
    charLift n = FreeGroup.lift fun v ↦ Multiplicative.ofAdd (n v) := by rw [charLift]
@[simp, grind =] theorem charLift_of (n : V → ℤ) (v : V) :
    charLift n (FreeGroup.of v) = Multiplicative.ofAdd (n v) := by simp [charLift]

/-- Evaluation of `charLift` on `transversalFG a r m`. -/
theorem charLift_transversalFG (n : V → ℤ) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (m : ℤ) :
    charLift n (transversalFG a r m) = Multiplicative.ofAdd (m * ∑ i, r i * n (a i)) := by
  rw [transversalFG_eq_prod, map_list_prod, List.map_map]
  have h1 : ((List.finRange ℓ).map (charLift n ∘ fun i ↦ FreeGroup.of (a i) ^ (m * r i))) =
      ((List.finRange ℓ).map fun i ↦ Multiplicative.ofAdd (m * (r i * n (a i)))) :=
    List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, map_zpow, charLift_of, ← ofAdd_zsmul, zsmul_eq_mul,
        Int.cast_id, mul_assoc]
  rw [h1, prod_map_ofAdd_list, Finset.mul_sum, Fin.sum_univ_def]

/-- When `∑ i, r i * n (a i) = 1`, `charLift n (transversalFG a r m) = ofAdd m`. -/
theorem charLift_transversalFG_of_bezout {n : V → ℤ} {ℓ : ℕ} {a : Fin ℓ → V} {r : Fin ℓ → ℤ}
    (hbez : ∑ i, r i * n (a i) = 1) (m : ℤ) :
    charLift n (transversalFG a r m) = Multiplicative.ofAdd m := by
  rw [charLift_transversalFG, hbez, mul_one]

/-- The Schreier trace of `charPerm n` shifts the initial integer state by the word weight. -/
theorem trace_charPerm (n : V → ℤ) (m : ℤ) (w : TauCeti.PresentationWord V) :
    TauCeti.Schreier.trace (charPerm n) m w =
      m + Multiplicative.toAdd (charLift n (FreeGroup.mk w)) := by
  induction w generalizing m with
  | nil => simp [charLift]
  | cons l w ih =>
    rcases l with ⟨v, s⟩; cases s
    · rw [TauCeti.Schreier.trace_cons_false, charPerm_symm_apply, ih, mk_cons_false, map_mul,
        toAdd_mul, map_inv, charLift_of, toAdd_inv, toAdd_ofAdd]; abel
    · rw [TauCeti.Schreier.trace_cons_true, charPerm_apply, ih, mk_cons_true, map_mul,
        toAdd_mul, charLift_of, toAdd_ofAdd, add_assoc]

private lemma rewrite_charPerm_shift (n : V → ℤ) (k m : ℤ) (w : TauCeti.PresentationWord V) :
    TauCeti.Schreier.rewrite (charPerm n) (k + m) w =
      (TauCeti.Schreier.rewrite (charPerm n) m w).map fun p ↦ ((k + p.1.1, p.1.2), p.2) := by
  induction w generalizing m with
  | nil => simp
  | cons l w ih =>
    rcases l with ⟨v, s⟩; cases s <;>
      simp only [TauCeti.Schreier.rewrite_cons_false, TauCeti.Schreier.rewrite_cons_true,
        charPerm_symm_apply, charPerm_apply, List.map_cons]
    · rw [add_sub_assoc, ih]
    · rw [add_assoc, ih]

private lemma mk_map_prod_fst {α β : Type*} (f : α → β) (w : TauCeti.PresentationWord α) :
    FreeGroup.mk (w.map fun p ↦ (f p.1, p.2)) = FreeGroup.map f (FreeGroup.mk w) := by
  induction w with
  | nil => rw [List.map_nil, ← FreeGroup.one_eq_mk, ← FreeGroup.one_eq_mk, map_one]
  | cons l w ih =>
    rcases l with ⟨a, s⟩; cases s
    · rw [List.map_cons, mk_cons_false, mk_cons_false, map_mul, map_inv, FreeGroup.map.of, ih]
    · rw [List.map_cons, mk_cons_true, mk_cons_true, map_mul, FreeGroup.map.of, ih]

/-- The Reidemeister rewriting map `τ : PresentationWord V → FreeGroup (ℤ × V)` starting at `0`. -/
def reidemeisterRewrite (n : V → ℤ) (w : TauCeti.PresentationWord V) : FreeGroup (ℤ × V) :=
  FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) 0 w)
theorem reidemeisterRewrite_def (n : V → ℤ) (w : TauCeti.PresentationWord V) :
    reidemeisterRewrite n w = FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) 0 w) := by
  rw [reidemeisterRewrite]

private lemma mk_rewrite_charPerm_eq_map (n : V → ℤ) (k : ℤ) (w : TauCeti.PresentationWord V) :
    FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) k w) =
      FreeGroup.map (fun p : ℤ × V ↦ (k + p.1, p.2)) (reidemeisterRewrite n w) := by
  have h := rewrite_charPerm_shift n k 0 w; rw [add_zero] at h; rw [h]
  exact mk_map_prod_fst (fun p : ℤ × V ↦ (k + p.1, p.2))
    (TauCeti.Schreier.rewrite (charPerm n) 0 w)

@[simp, grind =] theorem reidemeisterRewrite_nil (n : V → ℤ) : reidemeisterRewrite n [] = 1 := by
  rw [reidemeisterRewrite_def, TauCeti.Schreier.rewrite_nil, ← FreeGroup.one_eq_mk]
@[simp, grind =] theorem reidemeisterRewrite_singleton_true (n : V → ℤ) (v : V) :
    reidemeisterRewrite n [(v, true)] = FreeGroup.of (0, v) := by
  simp [reidemeisterRewrite, FreeGroup.of]
@[simp, grind =] theorem reidemeisterRewrite_singleton_false (n : V → ℤ) (v : V) :
    reidemeisterRewrite n [(v, false)] = (FreeGroup.of (-n v, v))⁻¹ := by
  simp [reidemeisterRewrite, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
@[simp] theorem reidemeisterRewrite_append (n : V → ℤ) (u v : TauCeti.PresentationWord V) :
    reidemeisterRewrite n (u ++ v) = reidemeisterRewrite n u *
      FreeGroup.map
        (fun p : ℤ × V ↦ (Multiplicative.toAdd (charLift n (FreeGroup.mk u)) + p.1, p.2))
        (reidemeisterRewrite n v) := by
  rw [reidemeisterRewrite_def]
  rw [TauCeti.Schreier.rewrite_append]
  rw [← FreeGroup.mul_mk]
  rw [trace_charPerm]
  rw [zero_add]
  rw [← reidemeisterRewrite_def]
  rw [mk_rewrite_charPerm_eq_map]
@[simp] theorem reidemeisterRewrite_invRev (n : V → ℤ) (w : TauCeti.PresentationWord V) :
    reidemeisterRewrite n (FreeGroup.invRev w) = FreeGroup.map
      (fun p : ℤ × V ↦ (-Multiplicative.toAdd (charLift n (FreeGroup.mk w)) + p.1, p.2))
      (reidemeisterRewrite n w)⁻¹ := by
  set d : ℤ := Multiplicative.toAdd (charLift n (FreeGroup.mk w))
  have htr : TauCeti.Schreier.trace (charPerm n) (-d) w = 0 := by
    rw [trace_charPerm]
    exact neg_add_cancel d
  have hrev := TauCeti.Schreier.rewrite_invRev (charPerm n) (-d) w
  rw [htr] at hrev
  rw [reidemeisterRewrite_def]
  rw [hrev]
  rw [← FreeGroup.inv_mk]
  rw [mk_rewrite_charPerm_eq_map]
  rw [map_inv]

/-- Explicit evaluation of `reidemeisterRewrite` on the three-letter word `v₁ * v₂⁻¹ * v₃`. -/
theorem reidemeisterRewrite_three_letter (n : V → ℤ) (v₁ v₂ v₃ : V) :
    reidemeisterRewrite n [(v₁, true), (v₂, false), (v₃, true)] =
      FreeGroup.of (0, v₁) * (FreeGroup.of (n v₁ - n v₂, v₂))⁻¹ *
        FreeGroup.of (n v₁ - n v₂, v₃) := by
  rw [reidemeisterRewrite_def]
  rw [TauCeti.Schreier.rewrite_cons_true]
  rw [TauCeti.Schreier.rewrite_cons_false]
  rw [TauCeti.Schreier.rewrite_cons_true]
  rw [TauCeti.Schreier.rewrite_nil]
  simp only [charPerm_apply, charPerm_symm_apply, zero_add]
  rw [mk_cons_true, mk_cons_false, mk_cons_true]
  rw [← FreeGroup.one_eq_mk, mul_one, mul_assoc]

/-- The Reidemeister--Schreier generator `x_{m, v} = w_m * a_v * w_{m + n v}⁻¹`. -/
noncomputable def rsGen (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (n : V → ℤ) (p : ℤ × V) : Γ.RightAngledArtinGroup :=
  transversalElem Γ a r p.1 * Γ.raagGen p.2 * (transversalElem Γ a r (p.1 + n p.2))⁻¹
theorem rsGen_def (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (n : V → ℤ) (p : ℤ × V) : rsGen Γ a r n p =
      transversalElem Γ a r p.1 * Γ.raagGen p.2 * (transversalElem Γ a r (p.1 + n p.2))⁻¹ := by
  rw [rsGen]

/-- Every Reidemeister--Schreier generator lies in `φ.ker` when `n = vertexWeight Γ φ` and
`∑ i, r i * n (a i) = 1`. -/
theorem rsGen_mem_ker (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
    {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ)
    (hn : ∀ v, n v = vertexWeight Γ φ v) (hbez : ∑ i, r i * n (a i) = 1) (p : ℤ × V) :
    rsGen Γ a r n p ∈ φ.ker := by
  have hbez' : ∑ i, r i * vertexWeight Γ φ (a i) = 1 := by simpa only [← hn] using hbez
  rw [MonoidHom.mem_ker, rsGen_def, map_mul, map_mul, map_inv,
    map_transversalElem_of_bezout hbez', map_transversalElem_of_bezout hbez',
    ← ofAdd_vertexWeight, ← hn p.2, ← ofAdd_add, mul_inv_cancel]

/-- Telescoping evaluation of `reidemeisterRewrite n w` under `rsGen Γ a r n` for words in
`(charLift n).ker`. -/
theorem lift_rsGen_reidemeisterRewrite (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V)
    (r : Fin ℓ → ℤ) (n : V → ℤ) {w : TauCeti.PresentationWord V}
    (hw : FreeGroup.mk w ∈ (charLift n).ker) :
    FreeGroup.lift (rsGen Γ a r n) (reidemeisterRewrite n w) =
      FreeGroup.lift Γ.raagGen (FreeGroup.mk w) := by
  have hgen : rsGen Γ a r n =
      TauCeti.Schreier.generator (charPerm n) Γ.raagGen (transversalElem Γ a r) := by
    funext ⟨m, v⟩
    rw [rsGen_def, TauCeti.Schreier.generator_apply, charPerm_apply]
  rw [hgen]
  rw [reidemeisterRewrite_def]
  rw [TauCeti.Schreier.lift_rewrite]
  rw [trace_charPerm]
  rw [MonoidHom.mem_ker.mp hw]
  simp [toAdd_one, transversalElem_zero]

end Rewriting

/-! ### Descent of `τ` to `FreeGroup V` and homomorphism properties -/

section Homomorphism

variable {V : Type*} (n : V → ℤ)

/-- `reidemeisterRewrite n` depends only on the free-group element represented by the word. -/
theorem reidemeisterRewrite_eq_of_mk_eq {w₁ w₂ : TauCeti.PresentationWord V}
    (h : FreeGroup.mk w₁ = FreeGroup.mk w₂) :
    reidemeisterRewrite n w₁ = reidemeisterRewrite n w₂ := by
  have h1 := congrArg Prod.snd (TauCeti.Schreier.lift_pathPerm (charPerm n)
    (FreeGroup.of : ℤ × V → FreeGroup (ℤ × V)) 0 (1 : FreeGroup (ℤ × V)) w₁)
  have h2 := congrArg Prod.snd (TauCeti.Schreier.lift_pathPerm (charPerm n)
    (FreeGroup.of : ℤ × V → FreeGroup (ℤ × V)) 0 (1 : FreeGroup (ℤ × V)) w₂)
  rw [h] at h1
  simpa only [one_mul, FreeGroup.lift_of_apply, ← reidemeisterRewrite_def] using h1.symm.trans h2

/-- The Reidemeister rewriting map `τ : FreeGroup V → FreeGroup (ℤ × V)` descended to free-group
elements via `TauCeti.Schreier.pathPerm`. -/
def reidemeisterRewriteFG (g : FreeGroup V) : FreeGroup (ℤ × V) :=
  ((FreeGroup.lift (fun v ↦ (TauCeti.Schreier.pathPerm (charPerm n)
    (FreeGroup.of : ℤ × V → FreeGroup (ℤ × V)) v)⁻¹) g)⁻¹ (0, 1)).2
theorem reidemeisterRewriteFG_def (g : FreeGroup V) :
    reidemeisterRewriteFG n g = ((FreeGroup.lift (fun v ↦ (TauCeti.Schreier.pathPerm (charPerm n)
      (FreeGroup.of : ℤ × V → FreeGroup (ℤ × V)) v)⁻¹) g)⁻¹ (0, 1)).2 := by
  rw [reidemeisterRewriteFG]
@[simp, grind =] theorem reidemeisterRewriteFG_mk (w : TauCeti.PresentationWord V) :
    reidemeisterRewriteFG n (FreeGroup.mk w) = reidemeisterRewrite n w := by
  rw [reidemeisterRewriteFG_def, TauCeti.Schreier.lift_pathPerm, one_mul,
    FreeGroup.lift_of_apply, reidemeisterRewrite_def]
@[simp, grind =] theorem reidemeisterRewriteFG_one : reidemeisterRewriteFG n 1 = 1 := by
  rw [FreeGroup.one_eq_mk, reidemeisterRewriteFG_mk, reidemeisterRewrite_nil]
@[simp, grind =] theorem reidemeisterRewriteFG_of (v : V) :
    reidemeisterRewriteFG n (FreeGroup.of v) = FreeGroup.of (0, v) := by
  change reidemeisterRewriteFG n (FreeGroup.mk [(v, true)]) = _
  rw [reidemeisterRewriteFG_mk, reidemeisterRewrite_singleton_true]
theorem reidemeisterRewriteFG_inv_of (v : V) :
    reidemeisterRewriteFG n (FreeGroup.of v)⁻¹ = (FreeGroup.of (-n v, v))⁻¹ := by
  have hmk : FreeGroup.mk [(v, false)] = (FreeGroup.of v)⁻¹ := by
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  rw [← hmk, reidemeisterRewriteFG_mk, reidemeisterRewrite_singleton_false]
/-- Multiplicativity of `reidemeisterRewriteFG n` when the left factor lies in `(charLift n).ker`.
-/
theorem reidemeisterRewriteFG_mul {u : FreeGroup V} (hu : u ∈ (charLift n).ker) (v : FreeGroup V) :
    reidemeisterRewriteFG n (u * v) = reidemeisterRewriteFG n u * reidemeisterRewriteFG n v := by
  classical
  have hwu : FreeGroup.mk u.toWord = u := FreeGroup.mk_toWord
  have hwv : FreeGroup.mk v.toWord = v := FreeGroup.mk_toWord
  rw [← hwu] at hu
  rw [← hwu, ← hwv, FreeGroup.mul_mk, reidemeisterRewriteFG_mk, reidemeisterRewriteFG_mk,
    reidemeisterRewriteFG_mk, reidemeisterRewrite_append, MonoidHom.mem_ker.mp hu]
  have hid : (fun p : ℤ × V ↦ (Multiplicative.toAdd (1 : Multiplicative ℤ) + p.1, p.2)) = id := by
    funext ⟨m, x⟩; simp
  rw [hid, FreeGroup.map.id]
/-- Inversion compatibility of `reidemeisterRewriteFG n` on `(charLift n).ker`. -/
theorem reidemeisterRewriteFG_inv {u : FreeGroup V} (hu : u ∈ (charLift n).ker) :
    reidemeisterRewriteFG n u⁻¹ = (reidemeisterRewriteFG n u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← reidemeisterRewriteFG_mul n hu u⁻¹, mul_inv_cancel, reidemeisterRewriteFG_one]
/-- The restriction of `reidemeisterRewriteFG n` to `(charLift n).ker` as a group homomorphism. -/
def reidemeisterRewriteKerHom : (charLift n).ker →* FreeGroup (ℤ × V) where
  toFun u := reidemeisterRewriteFG n u.1
  map_one' := reidemeisterRewriteFG_one n
  map_mul' u v := reidemeisterRewriteFG_mul n u.2 v.1
theorem reidemeisterRewriteKerHom_def :
    (reidemeisterRewriteKerHom n : (charLift n).ker → FreeGroup (ℤ × V)) =
      fun u ↦ reidemeisterRewriteFG n u.1 := by rw [reidemeisterRewriteKerHom]; rfl
@[simp, grind =] theorem reidemeisterRewriteKerHom_apply (u : (charLift n).ker) :
    reidemeisterRewriteKerHom n u = reidemeisterRewriteFG n u.1 := by
  rw [reidemeisterRewriteKerHom]; rfl
/-- Conjugation-splitting formula for `reidemeisterRewriteFG n` on any kernel element `c`. -/
theorem reidemeisterRewriteFG_conj {g w_m c : FreeGroup V} {m : ℤ}
    (hg : charLift n g = Multiplicative.ofAdd m) (hw : charLift n w_m = Multiplicative.ofAdd m)
    (hc : c ∈ (charLift n).ker) :
    reidemeisterRewriteFG n (g * c * g⁻¹) =
      reidemeisterRewriteFG n (g * w_m⁻¹) * reidemeisterRewriteFG n (w_m * c * w_m⁻¹) *
        (reidemeisterRewriteFG n (g * w_m⁻¹))⁻¹ := by
  have hgw : g * w_m⁻¹ ∈ (charLift n).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hw, mul_inv_cancel]
  have hwcw : w_m * c * w_m⁻¹ ∈ (charLift n).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hc, mul_one,
      mul_inv_cancel]
  have hid : g * c * g⁻¹ = (g * w_m⁻¹) * (w_m * c * w_m⁻¹) * (g * w_m⁻¹)⁻¹ := by group
  rw [hid, reidemeisterRewriteFG_mul n (Subgroup.mul_mem _ hgw hwcw),
    reidemeisterRewriteFG_mul n hgw, reidemeisterRewriteFG_inv n hgw]
/-- Splitting the Reidemeister rewrite of any conjugate of a generator commutator across
`w_m = transversalFG a r m`. -/
theorem reidemeisterRewriteFG_conj_commutator {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (hbez : ∑ i, r i * n (a i) = 1) {g : FreeGroup V} {m : ℤ}
    (hg : charLift n g = Multiplicative.ofAdd m) (u v : V) :
    reidemeisterRewriteFG n
        (g * (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) * g⁻¹) =
      reidemeisterRewriteFG n (g * (transversalFG a r m)⁻¹) *
        reidemeisterRewriteFG n
          (transversalFG a r m *
            (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
            (transversalFG a r m)⁻¹) *
        (reidemeisterRewriteFG n (g * (transversalFG a r m)⁻¹))⁻¹ := by
  have hcomm :
      FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ ∈
        (charLift n).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, charLift_of, charLift_of,
      mul_comm (Multiplicative.ofAdd (n u)) (Multiplicative.ofAdd (n v))]
    group
  exact reidemeisterRewriteFG_conj n hg (charLift_transversalFG_of_bezout hbez m) hcomm
end Homomorphism

/-! ### The Reidemeister--Schreier presentation of `φ.ker` -/

section Presentation
variable {V : Type*}

/-- The Reidemeister--Schreier relators of `φ.ker` in `FreeGroup (ℤ × V)`:
`(x_{m, v})⁻¹ * τ(w_m * v * w_{m + n v}⁻¹)` and `τ(w_m * [u, v] * w_m⁻¹)` for `Γ.Adj u v`. -/
def rsRelators (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ) :
    Set (FreeGroup (ℤ × V)) :=
  {x | (∃ (m : ℤ) (v : V), x = (FreeGroup.of (m, v))⁻¹ *
        reidemeisterRewriteFG n
          (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹)) ∨
    (∃ (m : ℤ) (u v : V), Γ.Adj u v ∧ x = reidemeisterRewriteFG n
        (transversalFG a r m *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG a r m)⁻¹))}
theorem rsRelators_def (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ) :
    rsRelators Γ a r n =
      {x | (∃ (m : ℤ) (v : V), x = (FreeGroup.of (m, v))⁻¹ *
            reidemeisterRewriteFG n
              (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹)) ∨
        (∃ (m : ℤ) (u v : V), Γ.Adj u v ∧ x = reidemeisterRewriteFG n
            (transversalFG a r m *
              (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
              (transversalFG a r m)⁻¹))} := by rw [rsRelators]
@[simp, grind =] theorem mem_rsRelators_iff {Γ : SimpleGraph V} {ℓ : ℕ} {a : Fin ℓ → V}
    {r : Fin ℓ → ℤ} {n : V → ℤ} {x : FreeGroup (ℤ × V)} :
    x ∈ rsRelators Γ a r n ↔
      (∃ (m : ℤ) (v : V), x = (FreeGroup.of (m, v))⁻¹ *
          reidemeisterRewriteFG n
            (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹)) ∨
      (∃ (m : ℤ) (u v : V), Γ.Adj u v ∧ x = reidemeisterRewriteFG n
          (transversalFG a r m *
            (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
            (transversalFG a r m)⁻¹)) := by rw [rsRelators_def]; exact Iff.rfl
private def commutatorWords (Γ : SimpleGraph V) : Set (TauCeti.PresentationWord V) :=
  {w | ∃ u v : V, Γ.Adj u v ∧ w = [(u, true), (v, true), (u, false), (v, false)]}
private lemma mk_commutatorWord (u v : V) :
    FreeGroup.mk [(u, true), (v, true), (u, false), (v, false)] =
      FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ := by
  rw [mk_cons_true, mk_cons_true, mk_cons_false, mk_cons_false, ← FreeGroup.one_eq_mk, mul_one,
    mul_assoc, mul_assoc]
private lemma image_mk_commutatorWords (Γ : SimpleGraph V) :
    FreeGroup.mk '' commutatorWords Γ = commutatorRelators Γ := by
  ext x; rw [mem_commutatorRelators_iff]
  exact ⟨fun ⟨_, ⟨u, v, hadj, rfl⟩, hx⟩ ↦ ⟨u, v, hadj, hx ▸ mk_commutatorWord u v⟩,
    fun ⟨u, v, hadj, hx⟩ ↦ ⟨[(u, true), (v, true), (u, false), (v, false)], ⟨u, v, hadj, rfl⟩,
      (mk_commutatorWord u v).trans hx.symm⟩⟩
private lemma trace_transversalWord {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ)
    (hbez : ∑ i, r i * n (a i) = 1) (m : ℤ) :
    TauCeti.Schreier.trace (charPerm n) 0 (transversalWord a r m) = m := by
  rw [trace_charPerm, zero_add, ← transversalFG_def, charLift_transversalFG_of_bezout hbez,
    toAdd_ofAdd]
private lemma reidemeisterRewriteFG_transversal_gen {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (n : V → ℤ) (hbez : ∑ i, r i * n (a i) = 1) (m : ℤ) (v : V) :
    reidemeisterRewriteFG n
        (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹) =
      reidemeisterRewrite n (transversalWord a r m) * FreeGroup.of (m, v) *
        (reidemeisterRewrite n (transversalWord a r (m + n v)))⁻¹ := by
  have hword : FreeGroup.mk (transversalWord a r m ++ [(v, true)] ++
      FreeGroup.invRev (transversalWord a r (m + n v))) =
      transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]; rfl
  have htr1 := trace_transversalWord a r n hbez m
  have htr2 : TauCeti.Schreier.trace (charPerm n) 0 (transversalWord a r m ++ [(v, true)]) =
      m + n v := by rw [TauCeti.Schreier.trace_append, htr1]; simp
  have hrev := TauCeti.Schreier.rewrite_invRev (charPerm n) 0 (transversalWord a r (m + n v))
  rw [trace_transversalWord a r n hbez (m + n v)] at hrev
  rw [← hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_def,
    TauCeti.Schreier.rewrite_append, TauCeti.Schreier.rewrite_append,
    ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, htr1, htr2, hrev, ← FreeGroup.inv_mk]
  simp only [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_nil,
    reidemeisterRewrite_def]; rfl
private lemma reidemeisterRewriteFG_transversal_commutator {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (n : V → ℤ) (hbez : ∑ i, r i * n (a i) = 1) (m : ℤ) (u v : V) :
    reidemeisterRewriteFG n
        (transversalFG a r m *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG a r m)⁻¹) =
      reidemeisterRewrite n (transversalWord a r m) *
        FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) m
          [(u, true), (v, true), (u, false), (v, false)]) *
        (reidemeisterRewrite n (transversalWord a r m))⁻¹ := by
  let cw : TauCeti.PresentationWord V := [(u, true), (v, true), (u, false), (v, false)]
  have hword : FreeGroup.mk
        (transversalWord a r m ++ cw ++ FreeGroup.invRev (transversalWord a r m)) =
      transversalFG a r m *
        (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
        (transversalFG a r m)⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mk_commutatorWord]; rfl
  have htr1 := trace_transversalWord a r n hbez m
  have htr2 : TauCeti.Schreier.trace (charPerm n) 0 (transversalWord a r m ++ cw) = m := by
    rw [TauCeti.Schreier.trace_append, htr1]; simp [cw]; abel
  have hrev := TauCeti.Schreier.rewrite_invRev (charPerm n) 0 (transversalWord a r m)
  rw [htr1] at hrev
  rw [← hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_def,
    TauCeti.Schreier.rewrite_append, TauCeti.Schreier.rewrite_append,
    ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, htr1, htr2, hrev, ← FreeGroup.inv_mk,
    reidemeisterRewrite_def]
private lemma normalClosure_rsRelators_eq_stabilizerRelators (Γ : SimpleGraph V) {ℓ : ℕ}
    (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ) (hbez : ∑ i, r i * n (a i) = 1) :
    Subgroup.normalClosure (rsRelators Γ a r n) =
      Subgroup.normalClosure (TauCeti.Schreier.stabilizerRelators (charPerm n)
        (commutatorWords Γ) 0 (transversalWord a r)) := by
  let R₁ := rsRelators Γ a r n
  let R₂ := TauCeti.Schreier.stabilizerRelators (charPerm n) (commutatorWords Γ) 0
    (transversalWord a r)
  apply le_antisymm <;> apply Subgroup.normalClosure_le_normal
  · rintro x (⟨m, v, rfl⟩ | ⟨m, u, v, hadj, rfl⟩)
    · rw [reidemeisterRewriteFG_transversal_gen a r n hbez m v]
      have hm : reidemeisterRewrite n (transversalWord a r m) ∈ Subgroup.normalClosure R₂ :=
        Subgroup.subset_normalClosure
          ((TauCeti.Schreier.mem_stabilizerRelators _ _ _ _ _).mpr (Or.inr ⟨m, rfl⟩))
      have hmn :
          reidemeisterRewrite n (transversalWord a r (m + n v)) ∈ Subgroup.normalClosure R₂ :=
        Subgroup.subset_normalClosure
          ((TauCeti.Schreier.mem_stabilizerRelators _ _ _ _ _).mpr (Or.inr ⟨m + n v, rfl⟩))
      simpa [mul_assoc] using Subgroup.mul_mem _
        ((Subgroup.normalClosure_normal (s := R₂)).conj_mem _ hm (FreeGroup.of (m, v))⁻¹)
        (Subgroup.inv_mem _ hmn)
    · rw [reidemeisterRewriteFG_transversal_commutator a r n hbez m u v]
      have hcw : FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) m
            [(u, true), (v, true), (u, false), (v, false)]) ∈ Subgroup.normalClosure R₂ :=
        Subgroup.subset_normalClosure ((TauCeti.Schreier.mem_stabilizerRelators _ _ _ _ _).mpr
          (Or.inl ⟨m, [(u, true), (v, true), (u, false), (v, false)], ⟨u, v, hadj, rfl⟩, rfl⟩))
      exact (Subgroup.normalClosure_normal (s := R₂)).conj_mem _ hcw
        (reidemeisterRewrite n (transversalWord a r m))
  · let q : FreeGroup (ℤ × V) →* PresentedGroup R₁ := PresentedGroup.mk R₁
    let c : ℤ → PresentedGroup R₁ := fun m ↦ q (reidemeisterRewrite n (transversalWord a r m))
    have hc0 : c 0 = 1 := by simp [c, q]
    have hstep : ∀ (m : ℤ) (v : V),
        q (FreeGroup.of (m, v)) = c m * q (FreeGroup.of (m, v)) * (c (m + n v))⁻¹ := fun m v ↦ by
      have h1 : q ((FreeGroup.of (m, v))⁻¹ * reidemeisterRewriteFG n
          (transversalFG a r m * FreeGroup.of v * (transversalFG a r (m + n v))⁻¹)) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨m, v, rfl⟩)
      rw [reidemeisterRewriteFG_transversal_gen a r n hbez m v, map_mul, map_mul, map_mul,
        map_inv, map_inv] at h1
      exact eq_of_inv_mul_eq_one (by simpa [c, mul_assoc] using h1)
    have hword : ∀ (k : ℤ) (w : TauCeti.PresentationWord V),
        q (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) k w)) =
          c k * q (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm n) k w)) *
            (c (TauCeti.Schreier.trace (charPerm n) k w))⁻¹ := by
      intro k w; induction w generalizing k with
      | nil =>
        rw [TauCeti.Schreier.rewrite_nil, TauCeti.Schreier.trace_nil, ← FreeGroup.one_eq_mk,
          map_one, mul_one, mul_inv_cancel]
      | cons l w ih =>
        rcases l with ⟨v, s⟩; cases s
        · rw [TauCeti.Schreier.rewrite_cons_false, TauCeti.Schreier.trace_cons_false,
            charPerm_symm_apply, mk_cons_false, map_mul, map_inv]
          have hstep_inv : (q (FreeGroup.of (k - n v, v)))⁻¹ =
              c k * (q (FreeGroup.of (k - n v, v)))⁻¹ * (c (k - n v))⁻¹ := by
            have hs := hstep (k - n v) v; rw [sub_add_cancel] at hs
            simpa [mul_assoc] using congrArg Inv.inv hs
          conv_lhs => rw [hstep_inv, ih (k - n v)]
          group
        · rw [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.trace_cons_true,
            charPerm_apply, mk_cons_true, map_mul]
          conv_lhs => rw [hstep k v, ih (k + n v)]
          group
    have hcm : ∀ m : ℤ, c m = 1 := fun m ↦ by
      have hw := hword 0 (transversalWord a r m)
      rw [trace_transversalWord a r n hbez m, hc0, one_mul] at hw
      change c m = c m * (c m)⁻¹ at hw; rwa [mul_inv_cancel] at hw
    intro x hx; rw [TauCeti.Schreier.mem_stabilizerRelators] at hx
    rcases hx with ⟨m, w, ⟨u, v, hadj, rfl⟩, rfl⟩ | ⟨m, rfl⟩
    · have h1 : q (reidemeisterRewriteFG n (transversalFG a r m *
          (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) *
          (transversalFG a r m)⁻¹)) = 1 := PresentedGroup.one_of_mem (Or.inr ⟨m, u, v, hadj, rfl⟩)
      rw [reidemeisterRewriteFG_transversal_commutator a r n hbez m u v, map_mul, map_mul,
        map_inv] at h1
      change c m * q _ * (c m)⁻¹ = 1 at h1
      rw [hcm m, one_mul, inv_one, mul_one] at h1; exact (QuotientGroup.eq_one_iff _).mp h1
    · exact (QuotientGroup.eq_one_iff _).mp (hcm m)
@[instance_reducible]
private def shiftMulAction {G : Type*} [Group G] (ψ : G →* Multiplicative ℤ) : MulAction G ℤ where
  smul g m := m - Multiplicative.toAdd (ψ g)
  one_smul m := by change m - Multiplicative.toAdd (ψ 1) = m; simp
  mul_smul g₁ g₂ m := by
    change m - Multiplicative.toAdd (ψ (g₁ * g₂)) =
      (m - Multiplicative.toAdd (ψ g₂)) - Multiplicative.toAdd (ψ g₁)
    rw [map_mul, toAdd_mul]; abel
private lemma presentedGroupEquiv_symm_mk (Γ : SimpleGraph V) (x : FreeGroup V) :
    (presentedGroupEquiv Γ).symm (PresentedGroup.mk (commutatorRelators Γ) x) =
      FreeGroup.lift Γ.raagGen x := by
  have heq :
      (presentedGroupEquiv Γ).symm.toMonoidHom.comp (PresentedGroup.mk (commutatorRelators Γ)) =
        FreeGroup.lift Γ.raagGen := by
    apply FreeGroup.ext_hom; intro v
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of]
    exact presentedGroupEquiv_symm_of Γ v
  exact DFunLike.congr_fun heq x
private noncomputable def wordsEquivRaag (Γ : SimpleGraph V) :
    PresentedGroup (FreeGroup.mk '' commutatorWords Γ) ≃* Γ.RightAngledArtinGroup :=
  (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure
    (image_mk_commutatorWords Γ))).trans (presentedGroupEquiv Γ).symm
private lemma wordsEquivRaag_mk (Γ : SimpleGraph V) (x : FreeGroup V) :
    wordsEquivRaag Γ (PresentedGroup.mk (FreeGroup.mk '' commutatorWords Γ) x) =
      FreeGroup.lift Γ.raagGen x := by simp [wordsEquivRaag, presentedGroupEquiv_symm_mk]
private lemma wordsEquivRaag_of (Γ : SimpleGraph V) (v : V) :
    wordsEquivRaag Γ (PresentedGroup.of v) = Γ.raagGen v := by
  change wordsEquivRaag Γ
    (PresentedGroup.mk (FreeGroup.mk '' commutatorWords Γ) (FreeGroup.of v)) = Γ.raagGen v
  rw [wordsEquivRaag_mk, FreeGroup.lift_apply_of]
private lemma actionPerm_shiftMulAction_eq_charPerm (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (n : V → ℤ)
    (hn : ∀ v, n v = vertexWeight Γ φ v) :
    let _ : MulAction (PresentedGroup (FreeGroup.mk '' commutatorWords Γ)) ℤ :=
      shiftMulAction (φ.comp (wordsEquivRaag Γ).toMonoidHom)
    TauCeti.Schreier.actionPerm (Q := ℤ)
        (PresentedGroup.of : V → PresentedGroup (FreeGroup.mk '' commutatorWords Γ)) =
      charPerm n := by
  let _ : MulAction (PresentedGroup (FreeGroup.mk '' commutatorWords Γ)) ℤ :=
    shiftMulAction (φ.comp (wordsEquivRaag Γ).toMonoidHom)
  funext v; ext m; rw [TauCeti.Schreier.actionPerm_apply, charPerm_apply]
  change m - Multiplicative.toAdd (φ (wordsEquivRaag Γ (PresentedGroup.of v)⁻¹)) = m + n v
  rw [map_inv, map_inv, toAdd_inv, sub_neg_eq_add, wordsEquivRaag_of, ← vertexWeight_def, hn v]

section RSEquiv
variable (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
  {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℤ)

/-- **Reidemeister--Schreier presentation theorem**: `φ.ker` is canonically isomorphic to
`PresentedGroup (rsRelators Γ a r n)` via `PresentedGroup.of (m, v) ↦ rsGen Γ a r n (m, v)`. -/
noncomputable def reidemeisterSchreierEquiv (hn : ∀ v, n v = vertexWeight Γ φ v)
    (hbez : ∑ i, r i * n (a i) = 1) : PresentedGroup (rsRelators Γ a r n) ≃* φ.ker := by
  let _ : MulAction (PresentedGroup (FreeGroup.mk '' commutatorWords Γ)) ℤ :=
    shiftMulAction (φ.comp (wordsEquivRaag Γ).toMonoidHom)
  have hσ := actionPerm_shiftMulAction_eq_charPerm Γ φ n hn
  have hbez' : ∑ i, r i * vertexWeight Γ φ (a i) = 1 := by simpa only [← hn] using hbez
  have hr : ∀ m : ℤ, ((PresentedGroup.mk (FreeGroup.mk '' commutatorWords Γ))
      (FreeGroup.mk (transversalWord a r m)))⁻¹ • (0 : ℤ) = m := fun m ↦ by
    change (0 : ℤ) - Multiplicative.toAdd (φ (wordsEquivRaag Γ
      (PresentedGroup.mk (FreeGroup.mk '' commutatorWords Γ) (transversalFG a r m))⁻¹)) = m
    rw [map_inv, map_inv, toAdd_inv, zero_sub, neg_neg, wordsEquivRaag_mk,
      ← transversalElem_def, map_transversalElem_of_bezout hbez', toAdd_ofAdd]
  have hb : (PresentedGroup.mk (FreeGroup.mk '' commutatorWords Γ))
      (FreeGroup.mk (transversalWord a r 0)) = 1 := by
    rw [transversalWord_zero, ← FreeGroup.one_eq_mk, map_one]
  have hnc : Subgroup.normalClosure (rsRelators Γ a r n) = Subgroup.normalClosure
      (TauCeti.Schreier.stabilizerRelators (TauCeti.Schreier.actionPerm (Q := ℤ)
        (PresentedGroup.of : V → PresentedGroup (FreeGroup.mk '' commutatorWords Γ)))
        (commutatorWords Γ) 0 (transversalWord a r)) := by
    rw [hσ]; exact normalClosure_rsRelators_eq_stabilizerRelators Γ a r n hbez
  let eStab :
      MulAction.stabilizer (PresentedGroup (FreeGroup.mk '' commutatorWords Γ)) (0 : ℤ) ≃*
        φ.ker :=
    { toFun := fun g ↦ ⟨wordsEquivRaag Γ g.1, by
        have hg : (0 : ℤ) - Multiplicative.toAdd (φ (wordsEquivRaag Γ g.1)) = 0 := g.2
        have h0 : Multiplicative.toAdd (φ (wordsEquivRaag Γ g.1)) = 0 := by omega
        rw [MonoidHom.mem_ker, ← ofAdd_toAdd (φ (wordsEquivRaag Γ g.1)), h0]; rfl⟩
      invFun := fun g ↦ ⟨(wordsEquivRaag Γ).symm g.1, by
        change (0 : ℤ) -
          Multiplicative.toAdd (φ (wordsEquivRaag Γ ((wordsEquivRaag Γ).symm g.1))) = 0
        rw [(wordsEquivRaag Γ).apply_symm_apply, MonoidHom.mem_ker.mp g.2]; rfl⟩
      left_inv := fun g ↦ Subtype.ext ((wordsEquivRaag Γ).symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext ((wordsEquivRaag Γ).apply_symm_apply g.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul (wordsEquivRaag Γ) x.1 y.1) }
  exact (PresentedGroup.equivOfNormalClosureEq hnc).trans <|
    (TauCeti.Schreier.stabilizerEquiv (commutatorWords Γ) (0 : ℤ) (transversalWord a r) hr
      hb).trans eStab
@[simp, grind =] theorem reidemeisterSchreierEquiv_of (hn : ∀ v, n v = vertexWeight Γ φ v)
    (hbez : ∑ i, r i * n (a i) = 1) (p : ℤ × V) :
    reidemeisterSchreierEquiv Γ φ a r n hn hbez (PresentedGroup.of p) =
      ⟨rsGen Γ a r n p, rsGen_mem_ker Γ φ a r n hn hbez p⟩ := by
  let _ : MulAction (PresentedGroup (FreeGroup.mk '' commutatorWords Γ)) ℤ :=
    shiftMulAction (φ.comp (wordsEquivRaag Γ).toMonoidHom)
  have hσ := actionPerm_shiftMulAction_eq_charPerm Γ φ n hn
  apply Subtype.ext; rcases p with ⟨m, v⟩
  simp only [reidemeisterSchreierEquiv, MulEquiv.trans_apply, PresentedGroup.of,
    PresentedGroup.equivOfNormalClosureEq_mk]
  change wordsEquivRaag Γ
    ((TauCeti.Schreier.stabilizerEquiv (commutatorWords Γ) (0 : ℤ) (transversalWord a r) _ _
      (PresentedGroup.of (m, v))).1) = rsGen Γ a r n (m, v)
  rw [TauCeti.Schreier.stabilizerEquiv_apply, TauCeti.Schreier.stabilizerHom_of,
    TauCeti.Schreier.coe_stabilizerGenerator, TauCeti.Schreier.generator_apply, hσ, charPerm_apply,
    map_mul, map_mul, map_inv, wordsEquivRaag_mk, wordsEquivRaag_of, wordsEquivRaag_mk,
    rsGen_def, transversalElem_def, transversalElem_def, transversalFG_def, transversalFG_def]
@[simp, grind =] theorem reidemeisterSchreierEquiv_symm_rsGen
    (hn : ∀ v, n v = vertexWeight Γ φ v) (hbez : ∑ i, r i * n (a i) = 1) (p : ℤ × V) :
    (reidemeisterSchreierEquiv Γ φ a r n hn hbez).symm
        ⟨rsGen Γ a r n p, rsGen_mem_ker Γ φ a r n hn hbez p⟩ = PresentedGroup.of p := by
  apply (reidemeisterSchreierEquiv Γ φ a r n hn hbez).injective; simp
/-- Word dictionary for `reidemeisterSchreierEquiv`. -/
theorem reidemeisterSchreierEquiv_mk_reidemeisterRewriteFG (hn : ∀ v, n v = vertexWeight Γ φ v)
    (hbez : ∑ i, r i * n (a i) = 1) {g : FreeGroup V} (hg : FreeGroup.lift Γ.raagGen g ∈ φ.ker) :
    reidemeisterSchreierEquiv Γ φ a r n hn hbez
        (PresentedGroup.mk (rsRelators Γ a r n) (reidemeisterRewriteFG n g)) =
      ⟨FreeGroup.lift Γ.raagGen g, hg⟩ := by
  classical
  apply Subtype.ext
  have hcomp : φ.ker.subtype.comp ((reidemeisterSchreierEquiv Γ φ a r n hn hbez).toMonoidHom.comp
      (PresentedGroup.mk (rsRelators Γ a r n))) = FreeGroup.lift (rsGen Γ a r n) := by
    apply FreeGroup.ext_hom; intro p
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Subgroup.coe_subtype, FreeGroup.lift_apply_of]
    exact congrArg Subtype.val (reidemeisterSchreierEquiv_of Γ φ a r n hn hbez p)
  have heval := DFunLike.congr_fun hcomp (reidemeisterRewriteFG n g)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Subgroup.coe_subtype] at heval
  rw [heval]
  change FreeGroup.lift (rsGen Γ a r n) (reidemeisterRewriteFG n g) = FreeGroup.lift Γ.raagGen g
  have hwg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  rw [← hwg] at hg ⊢
  have hker : FreeGroup.mk g.toWord ∈ (charLift n).ker := by
    have hφ_eq : φ.comp (FreeGroup.lift Γ.raagGen) = charLift n := by
      apply FreeGroup.ext_hom; intro v; simp [hn v, ← ofAdd_vertexWeight]
    rw [MonoidHom.mem_ker, ← hφ_eq, MonoidHom.comp_apply]; exact MonoidHom.mem_ker.mp hg
  rw [reidemeisterRewriteFG_mk]; exact lift_rsGen_reidemeisterRewrite Γ a r n hker
/-- The Reidemeister--Schreier generators `{rsGen Γ a r n p | p : ℤ × V}` generate `φ.ker`. -/
theorem closure_range_rsGen (hn : ∀ v, n v = vertexWeight Γ φ v)
    (hbez : ∑ i, r i * n (a i) = 1) : Subgroup.closure (Set.range (rsGen Γ a r n)) = φ.ker := by
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨p, rfl⟩; exact rsGen_mem_ker Γ φ a r n hn hbez p
  · intro g hg; let e := reidemeisterSchreierEquiv Γ φ a r n hn hbez
    have hmap : ∀ x : PresentedGroup (rsRelators Γ a r n),
        (e x : φ.ker).1 ∈ Subgroup.closure (Set.range (rsGen Γ a r n)) := fun x ↦ by
      have hx : x ∈ Subgroup.closure (Set.range (PresentedGroup.of : ℤ × V → _)) := by simp
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨p, rfl⟩ := hy
        have hp : (e (PresentedGroup.of p) : φ.ker).1 = rsGen Γ a r n p := by simp [e]
        rw [hp]; exact Subgroup.subset_closure ⟨p, rfl⟩
      | one => simp
      | mul y z _ _ ihy ihz => simpa [map_mul] using Subgroup.mul_mem _ ihy ihz
      | inv y _ ihy => simpa [map_inv] using Subgroup.inv_mem _ ihy
    have hgx : (e (e.symm ⟨g, hg⟩) : φ.ker).1 = g :=
      congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)
    rw [← hgx]; exact hmap (e.symm ⟨g, hg⟩)
end RSEquiv
end Presentation

end Papers.arxiv_2409_06315
