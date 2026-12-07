module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, Aoi
   Murakami, Shoma Morimoto, "A Problem of Knot", arXiv:2409.02932 (v1),
   https://arxiv.org/abs/2409.02932. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02932.Combinatorics
public import Papers.arxiv_2409_02932.CanonicalKnots

import Mathlib.Data.Fintype.Card
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic

/-!
# Remaining Classifications and Complete 256-Diagram Theorem (`arXiv:2409.02932v1`)

This module completes the formalization of `arXiv:2409.02932v1` across all 256 glued six-blade
diagrams:

1. **Vertical symmetry**: verifies the 7 vertical-flip pairs (`IsVerticallySymmetric`) via
   planar tangle reflection, proves the induced `gluedPDCode` shadow-reflection isomorphisms
   (`lemma_vertical_symmetry_shadowReflectedIso`), and proves
   `¬ IsVerticallySymmetric .D1 .D2 .D2 .D3`.
2. **R1-to-unknot diagrams**: proves `A1E1`, `A2E2`, `E1A1`, `E2A2` are always the trivial knot via
   a single `reidemeisterOne` kink on `fig8Base`.
3. **16 trefoil-shadow diagrams**: proves all 16 pairs (8 named plus 8 horizontal reverses,
   including omitted `C4D3` and `C5D1`) yield `2` trefoils and `6` trivial knots.
4. **12 R1-to-trefoil diagrams**: proves the explicit `reidemeisterOne` reductions (`C1E1`–`C4E2` to
   `C1D3`–`C4D3`, plus omitted `C5E1` and `C4E2`) and proves all 12 pairs (6 plus 6 reverses) yield
   `4` trefoils and `12` trivial knots.
5. **18 figure-eight-shadow diagrams**: proves all 18 pairs yield `2` figure-eight knots, `2`
   trefoils, and `12` trivial knots.
6. **Complete 256-diagram classification (`full_256_classification`)**: partitions all `256` pairs
   `(L, R)` into Type I (`120`) and Type II (`136`: `86` with `≤ 2` crossings, `4` R1-unknot, `16`
   trefoil-shadow, `12` R1-trefoil, and `18` figure-eight-shadow).

## Source correspondence

* `main.tex` (Section 2–3):
  * Vertical symmetry lemma (items `(i)`–`(vii)`): `lemma_vertical_symmetry`,
    `lemma_vertical_symmetry_shadowReflectedIso`, `not_verticallySymmetric_d1d2_d2d3`.
  * `A1E1` / `A2E2` triviality lemma: `lemma_a1e1_a2e2_trivial`, `r1UnknotPairs_trivial`.
  * Trefoil-shadow lemma: `trefoilShadowPairs_classification`, `lemma_trefoil_shadow_diagrams`.
  * R1-reduction lemma: `lemma_r1_reductions`, `r1TrefoilPairs_classification`,
    `lemma_r1_trefoil_classification`.
  * Theorem 4 and Figures 63–68:
    `figureEightShadowPairs_classification`, `theorem_figureEight_shadow_diagrams`,
    `erratum_d1d2_trefoil_witness`.

## Formalization Notes

* Vertical symmetry item `(iv)` prints `D1D2` vs `D2D3`; the vertical reflection of `D1D2` is
  `D3D2` (`not_verticallySymmetric_d1d2_d2d3`, `lemma_vertical_symmetry`).
* The trefoil-shadow lemma omits `C4D3` and `C5D1`, and the R1-reduction lemma omits `C5E1 → C5D1`
  and `C4E2 → C4D3`.
* The final figure-eight-shadow theorem claims `14` trivial and `2` figure-eight knots (and omits
  `D2D3`, `C4E1`, `C5E2`); each of the `18` pairs actually yields `2` figure-eight, `2` trefoil,
  and `12` trivial knots (`theorem_figureEight_shadow_diagrams`, `erratum_d1d2_trefoil_witness`).

All declarations stay strictly inside `namespace Papers.arxiv_2409_02932`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02932

open TauCeti Equiv

/-! ### Generic computable permutations and shadow-isomorphism checker -/

private def invFin {n : ℕ} [NeZero n] (f : Fin n → Fin n) (y : Fin n) : Fin n :=
  ((List.finRange n).find? fun i ↦ decide (f i = y)).getD 0

private theorem invFin_left_inv {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (hf : ∀ x y, f x = f y → x = y) (x : Fin n) : invFin f (f x) = x := by
  dsimp only [invFin]
  cases h : (List.finRange n).find? fun i ↦ decide (f i = f x) with
  | none =>
    exfalso
    have hn := List.find?_eq_none.mp h x (List.mem_finRange x)
    simp at hn
  | some i =>
    have hi : f i = f x :=
      of_decide_eq_true (List.find?_some (p := fun j ↦ decide (f j = f x)) h)
    exact hf i x hi

private theorem invFin_right_inv {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (hf : ∀ x y, f x = f y → x = y) (y : Fin n) : f (invFin f y) = y := by
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  obtain ⟨x, rfl⟩ := hsurj y
  rw [invFin_left_inv f hf x]

private def mkPermEquiv {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (hf : ∀ x y, f x = f y → x = y) : Fin n ≃ Fin n where
  toFun := f
  invFun := invFin f
  left_inv := invFin_left_inv f hf
  right_inv := invFin_right_inv f hf

@[simp] private theorem mkPermEquiv_apply {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (hf : ∀ x y, f x = f y → x = y) (x : Fin n) : mkPermEquiv f hf x = f x := rfl

private def isPermInj {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun x ↦ (List.finRange n).all fun y ↦ !(f x == f y) || (x == y)

private theorem isPermInj_eq_true {n : ℕ} {f : Fin n → Fin n} (h : isPermInj f = true) :
    ∀ x y, f x = f y → x = y := by
  intro x y hxy
  have h1 := List.all_eq_true.mp h x (List.mem_finRange x)
  have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h2
  rcases h2 with hne | heq
  · exact absurd hxy hne
  · exact heq

private def checkEdgeFunShadow (n m : ℕ) (fD fE : ℕ → ℕ)
    (perm : Fin n → Fin m) (r : Fin n → Fin 4) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange 4).all fun s ↦
    let y := fD (s.1 + 4 * i.1)
    if hy : y < 4 * n then
      let j1 : Fin n := ⟨y / 4, Nat.div_lt_of_lt_mul hy⟩
      let j2 : Fin 4 := ⟨y % 4, Nat.mod_lt _ (by decide)⟩
      fE ((s + r i).1 + 4 * (perm i).1) == (j2 + r j1).1 + 4 * (perm j1).1
    else false

private theorem checkEdgeFunShadow_congr_left {n m : ℕ} (hn : n = m) (fD fE : ℕ → ℕ)
    (perm : Fin m → Fin m) (r : Fin m → Fin 4)
    (h : checkEdgeFunShadow m m fD fE perm r = true) :
    checkEdgeFunShadow n m fD fE (perm ∘ finCongr hn) (fun i ↦ r (finCongr hn i)) = true := by
  subst hn
  exact h

private theorem checkEdgeFunShadow_congr_right {n m : ℕ} (hm : m = n) (fD fE : ℕ → ℕ)
    (perm : Fin n → Fin n) (r : Fin n → Fin 4)
    (h : checkEdgeFunShadow n n fD fE perm r = true) :
    checkEdgeFunShadow n m fD fE ((finCongr hm).symm ∘ perm) r = true := by
  subst hm
  exact h

private theorem checkEdgeFunShadow_congr_both {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (fD fE : ℕ → ℕ) (perm : Fin n' → Fin m') (r : Fin n' → Fin 4)
    (h : checkEdgeFunShadow n' m' fD fE perm r = true) :
    checkEdgeFunShadow n m fD fE ((finCongr hm).symm ∘ perm ∘ finCongr hn)
      (fun i ↦ r (finCongr hn i)) = true := by
  subst hn; subst hm
  exact h

private theorem isShadowIso_of_checkEdgeFunShadow {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (hDhe : D.halfEdge = 1) (hEhe : E.halfEdge = 1)
    (hcc : D.crossinglessComponentCount = E.crossinglessComponentCount)
    (fD fE : ℕ → ℕ)
    (hfD : ∀ x : Fin (4 * n), (D.edgePair.val x).1 = fD x.1)
    (hfE : ∀ y : Fin (4 * m), (E.edgePair.val y).1 = fE y.1)
    (cross : Fin n ≃ Fin m) (r : Fin n → Fin 4)
    (hchk : checkEdgeFunShadow n m fD fE cross r = true) :
    IsShadowIso D E cross r := by
  refine isShadowIso_of_edgeFun hDhe hEhe hcc cross r D.edgePair.val E.edgePair.val
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun i s ↦ ?_
  have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
  have hs := List.all_eq_true.mp hi s (List.mem_finRange s)
  dsimp only at hs ⊢
  let x : Fin (4 * n) := slotFin n (i, s)
  let y₀ : Fin (4 * n) := D.edgePair.val x
  have hyval : y₀.1 = fD (s.1 + 4 * i.1) := by
    rw [hfD x]
    rfl
  have hylt : fD (s.1 + 4 * i.1) < 4 * n := by
    rw [← hyval]
    exact y₀.isLt
  split_ifs at hs
  have heq : fE ((s + r i).1 + 4 * (cross i).1) =
      (⟨fD (s.1 + 4 * i.1) % 4, Nat.mod_lt _ (by decide)⟩ +
        r ⟨fD (s.1 + 4 * i.1) / 4, Nat.div_lt_of_lt_mul hylt⟩).1 +
      4 * (cross ⟨fD (s.1 + 4 * i.1) / 4, Nat.div_lt_of_lt_mul hylt⟩).1 :=
    of_decide_eq_true hs
  apply Fin.ext
  rw [hfE (slotFin m (cross i, s + r i))]
  change fE ((s + r i).1 + 4 * (cross i).1) =
    (((slotFin n).symm y₀).2 + r ((slotFin n).symm y₀).1).1 +
      4 * (cross ((slotFin n).symm y₀).1).1
  rw [heq]
  have hj1 : ((slotFin n).symm y₀).1 =
      ⟨fD (s.1 + 4 * i.1) / 4, Nat.div_lt_of_lt_mul hylt⟩ := by
    apply Fin.ext
    change y₀.1 / 4 = fD (s.1 + 4 * i.1) / 4
    rw [hyval]
  have hj2 : ((slotFin n).symm y₀).2 =
      ⟨fD (s.1 + 4 * i.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    change y₀.1 % 4 = fD (s.1 + 4 * i.1) % 4
    rw [hyval]
  rw [hj1, hj2]

private theorem exists_witness_of_pairs {α : Type*} (pairs : List (EndType × EndType))
    (witnesses : List α) (key : α → EndType × EndType)
    (hall : pairs.all (fun q ↦
      witnesses.any fun w ↦ ((key w).1 == q.1) && ((key w).2 == q.2)) = true)
    {p : EndType × EndType} (hp : p ∈ pairs) :
    ∃ w ∈ witnesses, key w = p := by
  have hq := List.any_eq_true.mp (List.all_eq_true.mp hall p hp)
  rcases hq with ⟨w, hwmem, hweq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hweq
  exact ⟨w, hwmem, Prod.ext hweq.1 hweq.2⟩

private def snocPairEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun := fun c ↦ (Fin.init c, c (Fin.last n))
  invFun := fun p ↦ Fin.snoc p.1 p.2
  left_inv := fun c ↦ Fin.snoc_init_self c
  right_inv := fun p ↦ Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])

@[simp] private theorem snocPairEquiv_apply (n : ℕ) (c : Fin (n + 1) → Bool) :
    snocPairEquiv n c = (Fin.init c, c (Fin.last n)) := rfl

@[simp] private theorem snocPairEquiv_symm_apply (n : ℕ) (p : (Fin n → Bool) × Bool) :
    (snocPairEquiv n).symm p = Fin.snoc p.1 p.2 := rfl

private def r1SubtypeEquiv {m : ℕ} (mkD : (Fin m → Bool) → PDCode m)
    (e : (Fin 4 → Bool) ≃ (Fin m → Bool))
    (he : ∀ c, PDCode.ReidemeisterEquiv
      ((withTrefoilShadow (Fin.init c)).reidemeisterOne 1 (c (Fin.last 3))) (mkD (e c)))
    (P : ∀ {k}, PDCode k → Prop)
    (hP : ∀ {k₁ k₂} {D₁ : PDCode k₁} {D₂ : PDCode k₂},
      PDCode.ReidemeisterEquiv D₁ D₂ → P D₁ → P D₂) :
    {b : Fin m → Bool // P (mkD b)} ≃
      {c' : Fin 3 → Bool // P (withTrefoilShadow c')} × Bool where
  toFun := fun b ↦
    let c := e.symm b.1
    have hR1 : PDCode.ReidemeisterEquiv
        ((withTrefoilShadow (Fin.init c)).reidemeisterOne 1 (c (Fin.last 3)))
        (withTrefoilShadow (Fin.init c)) :=
      (PDCode.reidemeisterEquiv_reidemeisterOne _ 1 (c (Fin.last 3))).symm
    have h0 : PDCode.ReidemeisterEquiv (mkD b.1)
        ((withTrefoilShadow (Fin.init c)).reidemeisterOne 1 (c (Fin.last 3))) := by
      have h' := (he c).symm
      rwa [show e c = b.1 from e.apply_symm_apply b.1] at h'
    (⟨Fin.init c, hP (h0.trans hR1) b.2⟩, c (Fin.last 3))
  invFun := fun p ↦
    let c := (snocPairEquiv 3).symm (p.1.1, p.2)
    have hR1 : PDCode.ReidemeisterEquiv (withTrefoilShadow (Fin.init c))
        ((withTrefoilShadow (Fin.init c)).reidemeisterOne 1 (c (Fin.last 3))) :=
      PDCode.reidemeisterEquiv_reidemeisterOne _ 1 (c (Fin.last 3))
    have hc' : P (withTrefoilShadow (Fin.init c)) := by
      simpa [c] using p.1.2
    ⟨e c, hP (hR1.trans (he c)) hc'⟩
  left_inv := fun b ↦ by
    apply Subtype.ext
    have hsn : Fin.snoc (Fin.init (e.symm b.1)) ((e.symm b.1) (Fin.last 3)) = e.symm b.1 :=
      Fin.snoc_init_self (e.symm b.1)
    dsimp only
    rw [snocPairEquiv_symm_apply, hsn, e.apply_symm_apply]
  right_inv := fun p ↦ by
    rcases p with ⟨⟨c', hc'⟩, fl⟩
    have h1 : Fin.init (e.symm (e ((snocPairEquiv 3).symm (c', fl)))) = c' := by
      rw [e.symm_apply_apply, snocPairEquiv_symm_apply]
      simp [Fin.init_snoc]
    have h2 : (e.symm (e ((snocPairEquiv 3).symm (c', fl)))) (Fin.last 3) = fl := by
      rw [e.symm_apply_apply, snocPairEquiv_symm_apply]
      exact Fin.snoc_last (α := fun _ ↦ Bool) fl c'
    exact Prod.ext (Subtype.ext h1) h2

private def trefoilNat (k : ℕ) : ℕ :=
  if hk : k < 12 then (trefoilMatchFun ⟨k, hk⟩).1 else k

private def fig8Nat (k : ℕ) : ℕ :=
  if hk : k < 16 then (fig8EdgeVal ⟨k, hk⟩).1 else k

private def fig8BaseNat (k : ℕ) : ℕ :=
  if hk : k < 8 then (fig8BaseEdgeVal ⟨k, hk⟩).1 else k

private theorem withTrefoilShadow_edgePair_nat (x : Fin 12) :
    ((withTrefoilShadow (fun _ ↦ false)).edgePair.val x).1 = trefoilNat x.1 := by
  rw [withTrefoilShadow_edgePair_apply]
  simp [trefoilNat, x.isLt]

private theorem withFigureEightShadow_edgePair_nat (x : Fin 16) :
    ((withFigureEightShadow (fun _ ↦ false)).edgePair.val x).1 = fig8Nat x.1 := by
  rw [withFigureEightShadow_edgePair_apply]
  simp [fig8Nat, x.isLt]

private theorem gluedPDCode_edgePair_nat (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    ((gluedPDCode L R b).edgePair.val x).1 = gluedEdgeNat L R x.1 := by
  rw [gluedPDCode_edgePair_apply]
  rfl

/-! ### 1. Vertical symmetry of six-blade diagrams -/

/-- Vertical symmetry is symmetric under swapping the two diagrams. -/
theorem isVerticallySymmetric_symm {L₁ R₁ L₂ R₂ : EndType}
    (h : IsVerticallySymmetric L₁ R₁ L₂ R₂) : IsVerticallySymmetric L₂ R₂ L₁ R₁ := by
  rw [isVerticallySymmetric_iff] at h ⊢
  exact ⟨by rw [h.1, verticalFlip_involutive], by rw [h.2, verticalFlip_involutive]⟩

/-- Erratum witness for vertical symmetry: `(D1, D2)` does NOT map to `(D2, D3)` under vertical
reflection (its vertical image is `(D3, D2)`, the horizontal reverse of `(D2, D3)`). -/
theorem not_verticallySymmetric_d1d2_d2d3 : ¬ IsVerticallySymmetric .D1 .D2 .D2 .D3 := by
  rw [isVerticallySymmetric_iff]
  decide

/-- All seven pairs of vertically symmetrical six-blade diagrams (with `(D1, D2)` paired with
`(D3, D2)`). -/
theorem lemma_vertical_symmetry :
    IsVerticallySymmetric .C1 .E1 .C5 .E1 ∧
    IsVerticallySymmetric .C1 .D3 .C5 .D1 ∧
    IsVerticallySymmetric .C2 .D1 .C4 .D3 ∧
    IsVerticallySymmetric .D1 .D2 .D3 .D2 ∧
    IsVerticallySymmetric .C2 .E1 .C4 .E1 ∧
    IsVerticallySymmetric .C1 .E2 .C5 .E2 ∧
    IsVerticallySymmetric .C2 .E2 .C4 .E2 := by
  simp only [isVerticallySymmetric_iff]
  decide

/-- Existence of a planar shadow-reflection isomorphism `IsShadowReflectedIso` between
`gluedPDCode L₁ R₁ (fun _ ↦ false)` and `gluedPDCode L₂ R₂ (fun _ ↦ false)`. -/
abbrev HasGluedShadowReflection (L₁ R₁ L₂ R₂ : EndType) : Prop :=
  ∃ (cross : Fin (L₁.crossingCount + R₁.crossingCount) ≃
      Fin (L₂.crossingCount + R₂.crossingCount))
    (shift : Fin (L₁.crossingCount + R₁.crossingCount) → Fin 4),
    IsShadowReflectedIso (gluedPDCode L₁ R₁ (fun _ ↦ false))
      (gluedPDCode L₂ R₂ (fun _ ↦ false)) cross shift

/-- Each of the seven vertically symmetric pairs in `lemma_vertical_symmetry` induces a planar
shadow-reflection isomorphism `IsShadowReflectedIso` on `gluedPDCode`. -/
theorem lemma_vertical_symmetry_shadowReflectedIso :
    HasGluedShadowReflection .C1 .E1 .C5 .E1 ∧
    HasGluedShadowReflection .C1 .D3 .C5 .D1 ∧
    HasGluedShadowReflection .C2 .D1 .C4 .D3 ∧
    HasGluedShadowReflection .D1 .D2 .D3 .D2 ∧
    HasGluedShadowReflection .C2 .E1 .C4 .E1 ∧
    HasGluedShadowReflection .C1 .E2 .C5 .E2 ∧
    HasGluedShadowReflection .C2 .E2 .C4 .E2 := by
  rcases lemma_vertical_symmetry with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h1,
    gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h2,
    gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h3,
    gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h4,
    gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h5,
    gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h6,
    gluedPDCode_isShadowReflectedIso_of_isVerticallySymmetric h7⟩

/-! ### 2. R1-to-unknot diagrams (`A1E1`, `A2E2`, and horizontal reverses) -/

private theorem isTrivial_of_r1_fig8Base (L R : EndType)
    (cross : Fin 3 ≃ Fin (L.crossingCount + R.crossingCount)) (r : Fin 3 → Fin 4)
    (hiso : IsShadowIso ((fig8Base false false).reidemeisterOne 3 false)
      (gluedPDCode L R (fun _ ↦ false)) cross r) :
    ∀ b : Fin (L.crossingCount + R.crossingCount) → Bool, IsTrivialKnot (gluedPDCode L R b) := by
  let mkR1 : (Fin 3 → Bool) → PDCode 3 := fun c ↦ (fig8Base (c 0) (c 1)).reidemeisterOne 3 (c 2)
  have hhe : ∀ c, (mkR1 c).halfEdge = 1 :=
    fun c ↦ reidemeisterOne_halfEdge_eq_one (fig8Base_halfEdge (c 0) (c 1)) 3 (c 2)
  have hep : ∀ c, (mkR1 c).edgePair = (mkR1 (fun _ ↦ false)).edgePair := by
    intro c
    apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
    rw [reidemeisterOne_edgePair_val_eq (fig8Base (c 0) (c 1)) 3 (c 2) fig8BaseNat
      (fun z ↦ by rw [fig8Base_edgePair_apply]; simp [fig8BaseNat, z.isLt]) x]
    rw [reidemeisterOne_edgePair_val_eq (fig8Base false false) 3 false fig8BaseNat
      (fun z ↦ by rw [fig8Base_edgePair_apply]; simp [fig8BaseNat, z.isLt]) x]
  have hcc : ∀ c, (mkR1 c).crossinglessComponentCount =
      (mkR1 (fun _ ↦ false)).crossinglessComponentCount := by
    intro c
    simp [mkR1]
  have hov : ∀ c i, (mkR1 c).overPair i = c i := by
    intro c i
    fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        PDCode.reidemeisterOne_overPair_castSucc, fig8Base_overPair]; rfl
    · rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        PDCode.reidemeisterOne_overPair_castSucc, fig8Base_overPair]; rfl
    · rw [show (2 : Fin 3) = Fin.last 2 from rfl, PDCode.reidemeisterOne_overPair_last]; rfl
  obtain ⟨e, he⟩ := reidemeisterEquiv_transport_overPair mkR1 (gluedPDCode L R) hhe hep hcc hov
    (gluedPDCode_halfEdge L R) (gluedPDCode_edgePair_eq L R) (gluedPDCode_crossingless_eq L R)
    (gluedPDCode_overPair L R) hiso
  intro b
  let c := e.symm b
  have hre : PDCode.ReidemeisterEquiv (gluedPDCode L R b) (fig8Base (c 0) (c 1)) := by
    have h1 := (he c).symm
    rw [show e c = b from e.apply_symm_apply b] at h1
    exact h1.trans (PDCode.reidemeisterEquiv_reidemeisterOne (fig8Base (c 0) (c 1)) 3 (c 2)).symm
  exact IsTrivialKnot.of_reidemeisterEquiv hre (isTrivialKnot_fig8Base (c 0) (c 1))

/-- The four `3`-crossing Type II pairs that reduce directly to `fig8Base` by one Reidemeister I
move. -/
@[expose] def r1UnknotPairs : List (EndType × EndType) :=
  [(.A1, .E1), (.E1, .A1), (.A2, .E2), (.E2, .A2)]

private def r1UnknotWitnesses : List (EndType × EndType × (Fin 3 → Fin 3) × (Fin 3 → Fin 4)) :=
  [ (.A1, .E1, ![0, 1, 2], ![0, 1, 0]),
    (.E1, .A1, ![0, 2, 1], ![3, 1, 0]),
    (.A2, .E2, ![0, 2, 1], ![3, 0, 0]),
    (.E2, .A2, ![0, 1, 2], ![0, 1, 1]) ]

private theorem r1UnknotWitnesses_ok :
    ∀ t ∈ r1UnknotWitnesses,
      ∀ b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool,
        IsTrivialKnot (gluedPDCode t.1 t.2.1 b) := by
  intro t ht
  have hall : r1UnknotWitnesses.all (fun w ↦
      decide (w.1.crossingCount + w.2.1.crossingCount = 3) &&
      decide (gluedCrossinglessCount w.1 w.2.1 = 0) &&
      isPermInj w.2.2.1 &&
      checkEdgeFunShadow 3 3 (r1Nat fig8BaseNat 3 2) (gluedEdgeNat w.1 w.2.1)
        w.2.2.1 w.2.2.2) = true := by decide
  have hw := List.all_eq_true.mp hall t ht
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨h3d, hccd⟩, hinj⟩, hchk⟩
  have h3 : t.1.crossingCount + t.2.1.crossingCount = 3 := of_decide_eq_true h3d
  have hcc0 : gluedCrossinglessCount t.1 t.2.1 = 0 := of_decide_eq_true hccd
  let cross : Fin 3 ≃ Fin (t.1.crossingCount + t.2.1.crossingCount) :=
    (mkPermEquiv t.2.2.1 (isPermInj_eq_true hinj)).trans (finCongr h3).symm
  have hiso : IsShadowIso ((fig8Base false false).reidemeisterOne 3 false)
      (gluedPDCode t.1 t.2.1 (fun _ ↦ false)) cross t.2.2.2 := by
    refine isShadowIso_of_checkEdgeFunShadow
      (reidemeisterOne_halfEdge_eq_one (fig8Base_halfEdge false false) 3 false)
      (gluedPDCode_halfEdge t.1 t.2.1 _) ?_
      (r1Nat fig8BaseNat 3 2) (gluedEdgeNat t.1 t.2.1)
      (fun x ↦ reidemeisterOne_edgePair_val_eq (fig8Base false false) 3 false fig8BaseNat
        (fun z ↦ by rw [fig8Base_edgePair_apply]; simp [fig8BaseNat, z.isLt]) x)
      (gluedPDCode_edgePair_nat t.1 t.2.1 _) cross t.2.2.2 ?_
    · rw [PDCode.reidemeisterOne_crossinglessComponentCount, fig8Base_crossinglessComponentCount,
        gluedPDCode_crossinglessComponentCount, hcc0]
    · exact checkEdgeFunShadow_congr_right h3 _ _ _ _ hchk
  exact isTrivial_of_r1_fig8Base t.1 t.2.1 cross t.2.2.2 hiso

/-- Every pair in `r1UnknotPairs` presents the trivial knot for all crossing assignments. -/
theorem r1UnknotPairs_trivial :
    ∀ p ∈ r1UnknotPairs, ∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
      IsTrivialKnot (gluedPDCode p.1 p.2 b) := by
  intro p hp
  rcases exists_witness_of_pairs r1UnknotPairs r1UnknotWitnesses
      (fun w ↦ (w.1, w.2.1)) (by decide) hp with ⟨w, hwmem, rfl⟩
  exact r1UnknotWitnesses_ok w hwmem

/-- `A1E1`, `A2E2`, `E1A1`, and `E2A2` present the trivial knot for every choice of crossing
signs. -/
theorem lemma_a1e1_a2e2_trivial :
    (∀ b : Fin 3 → Bool, IsTrivialKnot (gluedPDCode .A1 .E1 b)) ∧
    (∀ b : Fin 3 → Bool, IsTrivialKnot (gluedPDCode .A2 .E2 b)) ∧
    (∀ b : Fin 3 → Bool, IsTrivialKnot (gluedPDCode .E1 .A1 b)) ∧
    (∀ b : Fin 3 → Bool, IsTrivialKnot (gluedPDCode .E2 .A2 b)) :=
  ⟨r1UnknotPairs_trivial (.A1, .E1) (by decide),
   r1UnknotPairs_trivial (.A2, .E2) (by decide),
   r1UnknotPairs_trivial (.E1, .A1) (by decide),
   r1UnknotPairs_trivial (.E2, .A2) (by decide)⟩

/-! ### 3. All 16 trefoil-shadow diagrams -/

/-- The 16 glued six-blade pairs sharing the 3-crossing trefoil shadow. -/
@[expose] def trefoilShadowPairs : List (EndType × EndType) :=
  [ (.A1, .E2), (.E2, .A1), (.A2, .E1), (.E1, .A2),
    (.C1, .D3), (.D3, .C1), (.C2, .D1), (.D1, .C2),
    (.C3, .D2), (.D2, .C3), (.C4, .D3), (.D3, .C4),
    (.C5, .D1), (.D1, .C5), (.C6, .D2), (.D2, .C6) ]

private def trefoilShadowWitnesses : List (EndType × EndType × (Fin 3 → Fin 4)) :=
  [ (.A1, .E2, ![0, 1, 3]), (.E2, .A1, ![1, 0, 2]),
    (.A2, .E1, ![1, 0, 3]), (.E1, .A2, ![0, 1, 2]),
    (.C1, .D3, ![3, 3, 0]), (.D3, .C1, ![2, 1, 2]),
    (.C2, .D1, ![2, 1, 0]), (.D1, .C2, ![0, 1, 3]),
    (.C3, .D2, ![3, 0, 0]), (.D2, .C3, ![1, 1, 2]),
    (.C4, .D3, ![0, 0, 3]), (.D3, .C4, ![1, 2, 1]),
    (.C5, .D1, ![3, 0, 1]), (.D1, .C5, ![1, 0, 2]),
    (.C6, .D2, ![3, 3, 1]), (.D2, .C6, ![2, 0, 2]) ]

private theorem glued_trefoil_classification_of_isShadowIso {L R : EndType}
    {cross : Fin (L.crossingCount + R.crossingCount) ≃ Fin 3}
    {r : Fin (L.crossingCount + R.crossingCount) → Fin 4}
    (hsh : IsShadowIso (gluedPDCode L R (fun _ ↦ false))
      (withTrefoilShadow (fun _ ↦ false)) cross r) :
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsTrefoilKnot (gluedPDCode L R b)} = 2 ∧
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsTrivialKnot (gluedPDCode L R b)} = 6 ∧
    (∀ b : Fin (L.crossingCount + R.crossingCount) → Bool,
      IsTrefoilKnot (gluedPDCode L R b) ∨ IsTrivialKnot (gluedPDCode L R b)) := by
  obtain ⟨e, he⟩ := reidemeisterEquiv_transport_overPair (gluedPDCode L R) withTrefoilShadow
    (gluedPDCode_halfEdge L R) (gluedPDCode_edgePair_eq L R) (gluedPDCode_crossingless_eq L R)
    (gluedPDCode_overPair L R) withTrefoilShadow_halfEdge withTrefoilShadow_edgePair
    (fun b ↦ by simp) withTrefoilShadow_overPair hsh
  obtain ⟨hCT, hCU, hDisj⟩ := lemmafortrefoil_classification
  have eTref : {b : Fin (L.crossingCount + R.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode L R b)} ≃
      {b' : Fin 3 → Bool // IsTrefoilKnot (withTrefoilShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  have eTriv : {b : Fin (L.crossingCount + R.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode L R b)} ≃
      {b' : Fin 3 → Bool // IsTrivialKnot (withTrefoilShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  refine ⟨?_, ?_, fun b ↦ ?_⟩
  · rw [Nat.card_congr eTref]; exact hCT
  · rw [Nat.card_congr eTriv]; exact hCU
  · rcases hDisj (e b) with ht | hu
    · exact Or.inl (ht.of_reidemeisterEquiv (he b))
    · exact Or.inr (hu.of_reidemeisterEquiv (he b))

private theorem trefoilShadowWitnesses_ok :
    ∀ t ∈ trefoilShadowWitnesses,
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode t.1 t.2.1 b)} = 2 ∧
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode t.1 t.2.1 b)} = 6 ∧
      (∀ b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool,
        IsTrefoilKnot (gluedPDCode t.1 t.2.1 b) ∨ IsTrivialKnot (gluedPDCode t.1 t.2.1 b)) := by
  intro t ht
  have hall : trefoilShadowWitnesses.all (fun w ↦
      decide (w.1.crossingCount + w.2.1.crossingCount = 3) &&
      decide (gluedCrossinglessCount w.1 w.2.1 = 0) &&
      checkEdgeFunShadow 3 3 (gluedEdgeNat w.1 w.2.1) trefoilNat id w.2.2) = true := by
    decide
  have hw := List.all_eq_true.mp hall t ht
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨h3d, hccd⟩, hchk⟩
  have h3 : t.1.crossingCount + t.2.1.crossingCount = 3 := of_decide_eq_true h3d
  have hcc0 : gluedCrossinglessCount t.1 t.2.1 = 0 := of_decide_eq_true hccd
  have hiso : IsShadowIso (gluedPDCode t.1 t.2.1 (fun _ ↦ false))
      (withTrefoilShadow (fun _ ↦ false)) (finCongr h3) (fun i ↦ t.2.2 (finCongr h3 i)) := by
    refine isShadowIso_of_checkEdgeFunShadow (gluedPDCode_halfEdge t.1 t.2.1 _)
      (withTrefoilShadow_halfEdge _) ?_ (gluedEdgeNat t.1 t.2.1) trefoilNat
      (gluedPDCode_edgePair_nat t.1 t.2.1 _) withTrefoilShadow_edgePair_nat (finCongr h3)
      (fun i ↦ t.2.2 (finCongr h3 i)) ?_
    · rw [gluedPDCode_crossinglessComponentCount, withTrefoilShadow_crossinglessComponentCount,
        hcc0]
    · exact checkEdgeFunShadow_congr_left h3 _ _ id t.2.2 hchk
  exact glued_trefoil_classification_of_isShadowIso hiso

/-- Every pair in `trefoilShadowPairs` yields `2` trefoils and `6` trivial knots. -/
theorem trefoilShadowPairs_classification :
    ∀ p ∈ trefoilShadowPairs,
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode p.1 p.2 b)} = 2 ∧
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode p.1 p.2 b)} = 6 ∧
      (∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
        IsTrefoilKnot (gluedPDCode p.1 p.2 b) ∨ IsTrivialKnot (gluedPDCode p.1 p.2 b)) := by
  intro p hp
  rcases exists_witness_of_pairs trefoilShadowPairs trefoilShadowWitnesses
      (fun w ↦ (w.1, w.2.1)) (by decide) hp with ⟨w, hwmem, rfl⟩
  exact trefoilShadowWitnesses_ok w hwmem

/-- All 16 trefoil-shadow diagrams (including `C4D3`, `C5D1`, and all 8 horizontal reverses):
each yields `2` trefoils and `6` trivial knots. -/
theorem lemma_trefoil_shadow_diagrams :
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .A1 .E2 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .A1 .E2 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .A1 .E2 b) ∨ IsTrivialKnot (gluedPDCode .A1 .E2 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .E2 .A1 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .E2 .A1 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .E2 .A1 b) ∨ IsTrivialKnot (gluedPDCode .E2 .A1 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .A2 .E1 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .A2 .E1 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .A2 .E1 b) ∨ IsTrivialKnot (gluedPDCode .A2 .E1 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .E1 .A2 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .E1 .A2 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .E1 .A2 b) ∨ IsTrivialKnot (gluedPDCode .E1 .A2 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .C1 .D3 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .C1 .D3 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .C1 .D3 b) ∨ IsTrivialKnot (gluedPDCode .C1 .D3 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .D3 .C1 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .D3 .C1 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .D3 .C1 b) ∨ IsTrivialKnot (gluedPDCode .D3 .C1 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .C2 .D1 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .C2 .D1 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .C2 .D1 b) ∨ IsTrivialKnot (gluedPDCode .C2 .D1 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .D1 .C2 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .D1 .C2 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .D1 .C2 b) ∨ IsTrivialKnot (gluedPDCode .D1 .C2 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .C3 .D2 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .C3 .D2 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .C3 .D2 b) ∨ IsTrivialKnot (gluedPDCode .C3 .D2 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .D2 .C3 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .D2 .C3 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .D2 .C3 b) ∨ IsTrivialKnot (gluedPDCode .D2 .C3 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .C4 .D3 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .C4 .D3 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .C4 .D3 b) ∨ IsTrivialKnot (gluedPDCode .C4 .D3 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .D3 .C4 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .D3 .C4 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .D3 .C4 b) ∨ IsTrivialKnot (gluedPDCode .D3 .C4 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .C5 .D1 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .C5 .D1 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .C5 .D1 b) ∨ IsTrivialKnot (gluedPDCode .C5 .D1 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .D1 .C5 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .D1 .C5 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .D1 .C5 b) ∨ IsTrivialKnot (gluedPDCode .D1 .C5 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .C6 .D2 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .C6 .D2 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .C6 .D2 b) ∨ IsTrivialKnot (gluedPDCode .C6 .D2 b)) ∧
    (Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .D2 .C6 b)} = 2 ∧
     Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .D2 .C6 b)} = 6 ∧
     ∀ b : Fin 3 → Bool,
       IsTrefoilKnot (gluedPDCode .D2 .C6 b) ∨ IsTrivialKnot (gluedPDCode .D2 .C6 b)) :=
  ⟨a1e2_classification,
   trefoilShadowPairs_classification (.E2, .A1) (by decide),
   trefoilShadowPairs_classification (.A2, .E1) (by decide),
   trefoilShadowPairs_classification (.E1, .A2) (by decide),
   trefoilShadowPairs_classification (.C1, .D3) (by decide),
   trefoilShadowPairs_classification (.D3, .C1) (by decide),
   trefoilShadowPairs_classification (.C2, .D1) (by decide),
   trefoilShadowPairs_classification (.D1, .C2) (by decide),
   trefoilShadowPairs_classification (.C3, .D2) (by decide),
   trefoilShadowPairs_classification (.D2, .C3) (by decide),
   trefoilShadowPairs_classification (.C4, .D3) (by decide),
   trefoilShadowPairs_classification (.D3, .C4) (by decide),
   trefoilShadowPairs_classification (.C5, .D1) (by decide),
   trefoilShadowPairs_classification (.D1, .C5) (by decide),
   trefoilShadowPairs_classification (.C6, .D2) (by decide),
   trefoilShadowPairs_classification (.D2, .C6) (by decide)⟩

/-! ### 4. All 12 R1-to-trefoil diagrams -/

private theorem glued_r1_reduction_of_isShadowIso (L₁ R₁ L₂ R₂ : EndType)
    (h : Fin (4 * (L₂.crossingCount + R₂.crossingCount)))
    {cross : Fin (L₂.crossingCount + R₂.crossingCount + 1) ≃
      Fin (L₁.crossingCount + R₁.crossingCount)}
    {r : Fin (L₂.crossingCount + R₂.crossingCount + 1) → Fin 4}
    (hsh : IsShadowIso ((gluedPDCode L₂ R₂ (fun _ ↦ false)).reidemeisterOne h false)
      (gluedPDCode L₁ R₁ (fun _ ↦ false)) cross r) :
    ∃ e : (Fin (L₁.crossingCount + R₁.crossingCount) → Bool) ≃
        (Fin (L₂.crossingCount + R₂.crossingCount) → Bool) × Bool,
      ∀ b : Fin (L₁.crossingCount + R₁.crossingCount) → Bool,
        PDCode.ReidemeisterEquiv (gluedPDCode L₁ R₁ b) (gluedPDCode L₂ R₂ (e b).1) := by
  let n := L₂.crossingCount + R₂.crossingCount
  let mkR1 : (Fin (n + 1) → Bool) → PDCode (n + 1) :=
    fun c ↦ (gluedPDCode L₂ R₂ (Fin.init c)).reidemeisterOne h (c (Fin.last n))
  have hRhe : ∀ c, (mkR1 c).halfEdge = 1 :=
    fun c ↦ reidemeisterOne_halfEdge_eq_one (gluedPDCode_halfEdge L₂ R₂ _) h _
  have hRep : ∀ c, (mkR1 c).edgePair = (mkR1 (fun _ ↦ false)).edgePair := by
    intro c
    apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
    rw [reidemeisterOne_edgePair_val_eq _ h _ (gluedEdgeNat L₂ R₂)
      (gluedPDCode_edgePair_nat L₂ R₂ _) x,
      reidemeisterOne_edgePair_val_eq _ h _ (gluedEdgeNat L₂ R₂)
      (gluedPDCode_edgePair_nat L₂ R₂ _) x]
  have hRcc : ∀ c, (mkR1 c).crossinglessComponentCount =
      (mkR1 (fun _ ↦ false)).crossinglessComponentCount := by
    intro c
    simp only [mkR1, PDCode.reidemeisterOne_crossinglessComponentCount,
      gluedPDCode_crossinglessComponentCount]
  have hRov : ∀ c i, (mkR1 c).overPair i = c i := by
    intro c i
    induction i using Fin.lastCases with
    | cast j =>
      rw [PDCode.reidemeisterOne_overPair_castSucc, gluedPDCode_overPair]
      rfl
    | last =>
      rw [PDCode.reidemeisterOne_overPair_last]
  obtain ⟨e₀, he₀⟩ := reidemeisterEquiv_transport_overPair mkR1 (gluedPDCode L₁ R₁) hRhe hRep
    hRcc hRov (gluedPDCode_halfEdge L₁ R₁) (gluedPDCode_edgePair_eq L₁ R₁)
    (gluedPDCode_crossingless_eq L₁ R₁) (gluedPDCode_overPair L₁ R₁) hsh
  refine ⟨e₀.symm.trans (snocPairEquiv n), fun b ↦ ?_⟩
  let c := e₀.symm b
  have h1 : PDCode.ReidemeisterEquiv (gluedPDCode L₁ R₁ b) (mkR1 c) := by
    have h0 := (he₀ c).symm
    rwa [show e₀ c = b from e₀.apply_symm_apply b] at h0
  have h2 : PDCode.ReidemeisterEquiv (mkR1 c) (gluedPDCode L₂ R₂ (Fin.init c)) :=
    (PDCode.reidemeisterEquiv_reidemeisterOne _ h (c (Fin.last n))).symm
  have hsn : ((e₀.symm.trans (snocPairEquiv n)) b).1 = Fin.init c := by
    rw [Equiv.trans_apply]
    rfl
  rw [hsn]
  exact h1.trans h2

private def r1ReductionWitnesses :
    List (EndType × EndType × EndType × EndType × Fin 12 × (Fin 4 → Fin 4) × (Fin 4 → Fin 4)) :=
  [ (.C1, .E1, .C1, .D3, 0, ![2, 3, 0, 1], ![0, 3, 1, 2]),
    (.C3, .E1, .C3, .D2, 0, ![3, 1, 0, 2], ![1, 2, 3, 3]),
    (.C2, .E2, .C2, .D1, 1, ![2, 1, 0, 3], ![0, 2, 0, 2]),
    (.C6, .E2, .C6, .D2, 0, ![3, 2, 0, 1], ![3, 3, 2, 1]),
    (.C5, .E1, .C5, .D1, 0, ![1, 2, 0, 3], ![3, 3, 2, 0]),
    (.C4, .E2, .C4, .D3, 1, ![1, 0, 3, 2], ![1, 0, 3, 0]) ]

private theorem r1ReductionWitnesses_ok :
    ∀ t ∈ r1ReductionWitnesses,
      ∃ e : (Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool) ≃
          (Fin (t.2.2.1.crossingCount + t.2.2.2.1.crossingCount) → Bool) × Bool,
        ∀ b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool,
          PDCode.ReidemeisterEquiv (gluedPDCode t.1 t.2.1 b)
            (gluedPDCode t.2.2.1 t.2.2.2.1 (e b).1) := by
  intro t ht
  have hall : r1ReductionWitnesses.all (fun w ↦
      decide (w.1.crossingCount + w.2.1.crossingCount = 4) &&
      decide (w.2.2.1.crossingCount + w.2.2.2.1.crossingCount = 3) &&
      decide (gluedCrossinglessCount w.1 w.2.1 =
        gluedCrossinglessCount w.2.2.1 w.2.2.2.1) &&
      isPermInj w.2.2.2.2.2.1 &&
      checkEdgeFunShadow 4 4 (r1Nat (gluedEdgeNat w.2.2.1 w.2.2.2.1) w.2.2.2.2.1.1 3)
        (gluedEdgeNat w.1 w.2.1) w.2.2.2.2.2.1 w.2.2.2.2.2.2) = true := by
    decide
  have hw := List.all_eq_true.mp hall t ht
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨hBigD, hSmallD⟩, hccD⟩, hinj⟩, hchk⟩
  have hBig : t.1.crossingCount + t.2.1.crossingCount = 4 := of_decide_eq_true hBigD
  have hSmall : t.2.2.1.crossingCount + t.2.2.2.1.crossingCount = 3 := of_decide_eq_true hSmallD
  have hccEq : gluedCrossinglessCount t.1 t.2.1 =
      gluedCrossinglessCount t.2.2.1 t.2.2.2.1 := of_decide_eq_true hccD
  let n := t.2.2.1.crossingCount + t.2.2.2.1.crossingCount
  have hn : n = 3 := hSmall
  let h0 : Fin (4 * n) := finCongr (by rw [hn]) t.2.2.2.2.1
  let perm := t.2.2.2.2.2.1
  let r0 := t.2.2.2.2.2.2
  have hn1 : n + 1 = 4 := by omega
  let cross : Fin (n + 1) ≃ Fin (t.1.crossingCount + t.2.1.crossingCount) :=
    (finCongr hn1).trans ((mkPermEquiv perm (isPermInj_eq_true hinj)).trans (finCongr hBig).symm)
  let r : Fin (n + 1) → Fin 4 := fun i ↦ r0 (finCongr hn1 i)
  have hiso : IsShadowIso ((gluedPDCode t.2.2.1 t.2.2.2.1 (fun _ ↦ false)).reidemeisterOne h0 false)
      (gluedPDCode t.1 t.2.1 (fun _ ↦ false)) cross r := by
    refine isShadowIso_of_checkEdgeFunShadow
      (reidemeisterOne_halfEdge_eq_one (gluedPDCode_halfEdge _ _ _) h0 false)
      (gluedPDCode_halfEdge t.1 t.2.1 _) ?_
      (r1Nat (gluedEdgeNat t.2.2.1 t.2.2.2.1) h0.1 n) (gluedEdgeNat t.1 t.2.1)
      (fun x ↦ reidemeisterOne_edgePair_val_eq _ h0 false _ (gluedPDCode_edgePair_nat _ _ _) x)
      (gluedPDCode_edgePair_nat t.1 t.2.1 _) cross r ?_
    · rw [PDCode.reidemeisterOne_crossinglessComponentCount,
        gluedPDCode_crossinglessComponentCount, gluedPDCode_crossinglessComponentCount, hccEq]
    · have hh0 : h0.1 = t.2.2.2.2.1.1 := rfl
      rw [hh0]
      have hchk' : checkEdgeFunShadow 4 4
          (r1Nat (gluedEdgeNat t.2.2.1 t.2.2.2.1) t.2.2.2.2.1.1 n)
          (gluedEdgeNat t.1 t.2.1) perm r0 = true := by
        rw [hn]
        exact hchk
      exact checkEdgeFunShadow_congr_both hn1 hBig _ _ perm r0 hchk'
  exact glued_r1_reduction_of_isShadowIso t.1 t.2.1 t.2.2.1 t.2.2.2.1 h0 hiso

/-- Explicit Reidemeister I reductions (`C1E1 → C1D3`, `C3E1 → C3D2`, `C2E2 → C2D1`,
`C6E2 → C6D2`, `C5E1 → C5D1`, `C4E2 → C4D3`): each 4-crossing family reduces 2-to-1 to its
3-crossing target family. -/
theorem lemma_r1_reductions :
    (∃ e : (Fin 4 → Bool) ≃ (Fin 3 → Bool) × Bool,
      ∀ b, PDCode.ReidemeisterEquiv (gluedPDCode .C1 .E1 b) (gluedPDCode .C1 .D3 (e b).1)) ∧
    (∃ e : (Fin 4 → Bool) ≃ (Fin 3 → Bool) × Bool,
      ∀ b, PDCode.ReidemeisterEquiv (gluedPDCode .C3 .E1 b) (gluedPDCode .C3 .D2 (e b).1)) ∧
    (∃ e : (Fin 4 → Bool) ≃ (Fin 3 → Bool) × Bool,
      ∀ b, PDCode.ReidemeisterEquiv (gluedPDCode .C2 .E2 b) (gluedPDCode .C2 .D1 (e b).1)) ∧
    (∃ e : (Fin 4 → Bool) ≃ (Fin 3 → Bool) × Bool,
      ∀ b, PDCode.ReidemeisterEquiv (gluedPDCode .C6 .E2 b) (gluedPDCode .C6 .D2 (e b).1)) ∧
    (∃ e : (Fin 4 → Bool) ≃ (Fin 3 → Bool) × Bool,
      ∀ b, PDCode.ReidemeisterEquiv (gluedPDCode .C5 .E1 b) (gluedPDCode .C5 .D1 (e b).1)) ∧
    (∃ e : (Fin 4 → Bool) ≃ (Fin 3 → Bool) × Bool,
      ∀ b, PDCode.ReidemeisterEquiv (gluedPDCode .C4 .E2 b) (gluedPDCode .C4 .D3 (e b).1)) :=
  ⟨r1ReductionWitnesses_ok (.C1, .E1, .C1, .D3, 0, ![2, 3, 0, 1], ![0, 3, 1, 2]) (by decide),
   r1ReductionWitnesses_ok (.C3, .E1, .C3, .D2, 0, ![3, 1, 0, 2], ![1, 2, 3, 3]) (by decide),
   r1ReductionWitnesses_ok (.C2, .E2, .C2, .D1, 1, ![2, 1, 0, 3], ![0, 2, 0, 2]) (by decide),
   r1ReductionWitnesses_ok (.C6, .E2, .C6, .D2, 0, ![3, 2, 0, 1], ![3, 3, 2, 1]) (by decide),
   r1ReductionWitnesses_ok (.C5, .E1, .C5, .D1, 0, ![1, 2, 0, 3], ![3, 3, 2, 0]) (by decide),
   r1ReductionWitnesses_ok (.C4, .E2, .C4, .D3, 1, ![1, 0, 3, 2], ![1, 0, 3, 0]) (by decide)⟩

/-- Generic `4` trefoil + `12` trivial classification from a shadow isomorphism with a
`reidemeisterOne` kink on `withTrefoilShadow`. -/
theorem classification_of_r1_trefoil (L R : EndType)
    {cross : Fin 4 ≃ Fin (L.crossingCount + R.crossingCount)} {r : Fin 4 → Fin 4}
    (hsh : IsShadowIso ((withTrefoilShadow (fun _ ↦ false)).reidemeisterOne 1 false)
      (gluedPDCode L R (fun _ ↦ false)) cross r) :
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsTrefoilKnot (gluedPDCode L R b)} = 4 ∧
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsTrivialKnot (gluedPDCode L R b)} = 12 ∧
    (∀ b : Fin (L.crossingCount + R.crossingCount) → Bool,
      IsTrefoilKnot (gluedPDCode L R b) ∨ IsTrivialKnot (gluedPDCode L R b)) := by
  classical
  let mkR1 : (Fin 4 → Bool) → PDCode 4 :=
    fun c ↦ (withTrefoilShadow (Fin.init c)).reidemeisterOne 1 (c (Fin.last 3))
  have hRhe : ∀ c, (mkR1 c).halfEdge = 1 :=
    fun c ↦ reidemeisterOne_halfEdge_eq_one (withTrefoilShadow_halfEdge _) 1 _
  have hRep : ∀ c, (mkR1 c).edgePair = (mkR1 (fun _ ↦ false)).edgePair := by
    intro c
    apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
    rw [reidemeisterOne_edgePair_val_eq _ 1 _ trefoilNat
      (fun z ↦ by rw [withTrefoilShadow_edgePair_apply]; simp [trefoilNat, z.isLt]) x]
    rw [reidemeisterOne_edgePair_val_eq _ 1 _ trefoilNat
      (fun z ↦ by rw [withTrefoilShadow_edgePair_apply]; simp [trefoilNat, z.isLt]) x]
  have hRcc : ∀ c, (mkR1 c).crossinglessComponentCount =
      (mkR1 (fun _ ↦ false)).crossinglessComponentCount := by
    intro c; simp [mkR1]
  have hRov : ∀ c i, (mkR1 c).overPair i = c i := by
    intro c i
    induction i using Fin.lastCases with
    | cast j => rw [PDCode.reidemeisterOne_overPair_castSucc, withTrefoilShadow_overPair]; rfl
    | last => rw [PDCode.reidemeisterOne_overPair_last]
  obtain ⟨e, he⟩ := reidemeisterEquiv_transport_overPair mkR1 (gluedPDCode L R) hRhe hRep hRcc hRov
    (gluedPDCode_halfEdge L R) (gluedPDCode_edgePair_eq L R) (gluedPDCode_crossingless_eq L R)
    (gluedPDCode_overPair L R) hsh
  have hR1eq : ∀ c : Fin 4 → Bool,
      PDCode.ReidemeisterEquiv (mkR1 c) (withTrefoilShadow (Fin.init c)) := fun c ↦
    (PDCode.reidemeisterEquiv_reidemeisterOne _ 1 (c (Fin.last 3))).symm
  obtain ⟨hCT, hCU, hDisj⟩ := lemmafortrefoil_classification
  let eTref := r1SubtypeEquiv (gluedPDCode L R) e he (fun D ↦ IsTrefoilKnot D)
    (fun h hD ↦ hD.of_reidemeisterEquiv h.symm)
  let eTriv := r1SubtypeEquiv (gluedPDCode L R) e he (fun D ↦ IsTrivialKnot D)
    (fun h hD ↦ hD.of_reidemeisterEquiv h.symm)
  refine ⟨?_, ?_, fun b ↦ ?_⟩
  · rw [Nat.card_congr eTref, Nat.card_prod, hCT, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [Nat.card_congr eTriv, Nat.card_prod, hCU, Nat.card_eq_fintype_card, Fintype.card_bool]
  · let c := e.symm b
    have hbe : PDCode.ReidemeisterEquiv (gluedPDCode L R b) (withTrefoilShadow (Fin.init c)) := by
      have h1 := (he c).symm
      rw [show e c = b from e.apply_symm_apply b] at h1
      exact h1.trans (hR1eq c)
    rcases hDisj (Fin.init c) with ht | hu
    · exact Or.inl (ht.of_reidemeisterEquiv hbe)
    · exact Or.inr (hu.of_reidemeisterEquiv hbe)

/-- The 12 `4`-crossing Type II pairs that reduce by one Reidemeister I move to the trefoil
shadow. -/
@[expose] def r1TrefoilPairs : List (EndType × EndType) :=
  [ (.C1, .E1), (.E1, .C1), (.C3, .E1), (.E1, .C3),
    (.C2, .E2), (.E2, .C2), (.C6, .E2), (.E2, .C6),
    (.C5, .E1), (.E1, .C5), (.C4, .E2), (.E2, .C4) ]

private def r1TrefoilWitnesses : List (EndType × EndType × (Fin 4 → Fin 4) × (Fin 4 → Fin 4)) :=
  [ (.C1, .E1, ![2, 0, 3, 1], ![3, 3, 2, 2]), (.E1, .C1, ![2, 3, 1, 0], ![3, 2, 2, 1]),
    (.C3, .E1, ![3, 0, 1, 2], ![0, 1, 0, 3]), (.E1, .C3, ![0, 3, 2, 1], ![1, 0, 1, 0]),
    (.C2, .E2, ![2, 0, 1, 3], ![0, 2, 3, 2]), (.E2, .C2, ![0, 3, 1, 2], ![2, 3, 1, 1]),
    (.C6, .E2, ![3, 0, 2, 1], ![2, 3, 2, 1]), (.E2, .C6, ![1, 3, 2, 0], ![3, 2, 3, 2]),
    (.C5, .E1, ![1, 0, 2, 3], ![2, 3, 1, 0]), (.E1, .C5, ![1, 3, 0, 2], ![0, 2, 3, 3]),
    (.C4, .E2, ![1, 0, 3, 2], ![1, 0, 0, 0]), (.E2, .C4, ![2, 3, 0, 1], ![1, 1, 0, 3]) ]

private theorem r1TrefoilWitnesses_ok :
    ∀ t ∈ r1TrefoilWitnesses,
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode t.1 t.2.1 b)} = 4 ∧
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode t.1 t.2.1 b)} = 12 ∧
      (∀ b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool,
        IsTrefoilKnot (gluedPDCode t.1 t.2.1 b) ∨ IsTrivialKnot (gluedPDCode t.1 t.2.1 b)) := by
  intro t ht
  have hall : r1TrefoilWitnesses.all (fun w ↦
      decide (w.1.crossingCount + w.2.1.crossingCount = 4) &&
      decide (gluedCrossinglessCount w.1 w.2.1 = 0) &&
      isPermInj w.2.2.1 &&
      checkEdgeFunShadow 4 4 (r1Nat trefoilNat 1 3) (gluedEdgeNat w.1 w.2.1)
        w.2.2.1 w.2.2.2) = true := by decide
  have hw := List.all_eq_true.mp hall t ht
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨h4d, hccd⟩, hinj⟩, hchk⟩
  have h4 : t.1.crossingCount + t.2.1.crossingCount = 4 := of_decide_eq_true h4d
  have hcc0 : gluedCrossinglessCount t.1 t.2.1 = 0 := of_decide_eq_true hccd
  let cross : Fin 4 ≃ Fin (t.1.crossingCount + t.2.1.crossingCount) :=
    (mkPermEquiv t.2.2.1 (isPermInj_eq_true hinj)).trans (finCongr h4).symm
  have hiso : IsShadowIso ((withTrefoilShadow (fun _ ↦ false)).reidemeisterOne 1 false)
      (gluedPDCode t.1 t.2.1 (fun _ ↦ false)) cross t.2.2.2 := by
    refine isShadowIso_of_checkEdgeFunShadow
      (reidemeisterOne_halfEdge_eq_one (withTrefoilShadow_halfEdge _) 1 false)
      (gluedPDCode_halfEdge t.1 t.2.1 _) ?_
      (r1Nat trefoilNat 1 3) (gluedEdgeNat t.1 t.2.1)
      (fun x ↦ reidemeisterOne_edgePair_val_eq _ 1 false trefoilNat
        (fun z ↦ by rw [withTrefoilShadow_edgePair_apply]; simp [trefoilNat, z.isLt]) x)
      (gluedPDCode_edgePair_nat t.1 t.2.1 _) cross t.2.2.2 ?_
    · rw [PDCode.reidemeisterOne_crossinglessComponentCount,
        withTrefoilShadow_crossinglessComponentCount, gluedPDCode_crossinglessComponentCount, hcc0]
    · exact checkEdgeFunShadow_congr_right h4 _ _ _ _ hchk
  exact classification_of_r1_trefoil t.1 t.2.1 hiso

/-- Every pair in `r1TrefoilPairs` yields `4` trefoils and `12` trivial knots. -/
theorem r1TrefoilPairs_classification :
    ∀ p ∈ r1TrefoilPairs,
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode p.1 p.2 b)} = 4 ∧
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode p.1 p.2 b)} = 12 ∧
      (∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
        IsTrefoilKnot (gluedPDCode p.1 p.2 b) ∨ IsTrivialKnot (gluedPDCode p.1 p.2 b)) := by
  intro p hp
  rcases exists_witness_of_pairs r1TrefoilPairs r1TrefoilWitnesses
      (fun w ↦ (w.1, w.2.1)) (by decide) hp with ⟨w, hwmem, rfl⟩
  exact r1TrefoilWitnesses_ok w hwmem

/-- Classification of all 12 R1-to-trefoil diagrams (`C1E1, C3E1, C2E2, C6E2, C5E1, C4E2` and all
6 horizontal reverses): each gives `4` trefoils and `12` trivial knots. -/
theorem lemma_r1_trefoil_classification :
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C1 .E1 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C1 .E1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .C1 .E1 b) ∨ IsTrivialKnot (gluedPDCode .C1 .E1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E1 .C1 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E1 .C1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .E1 .C1 b) ∨ IsTrivialKnot (gluedPDCode .E1 .C1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C3 .E1 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C3 .E1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .C3 .E1 b) ∨ IsTrivialKnot (gluedPDCode .C3 .E1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E1 .C3 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E1 .C3 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .E1 .C3 b) ∨ IsTrivialKnot (gluedPDCode .E1 .C3 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C2 .E2 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C2 .E2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .C2 .E2 b) ∨ IsTrivialKnot (gluedPDCode .C2 .E2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E2 .C2 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E2 .C2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .E2 .C2 b) ∨ IsTrivialKnot (gluedPDCode .E2 .C2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C6 .E2 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C6 .E2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .C6 .E2 b) ∨ IsTrivialKnot (gluedPDCode .C6 .E2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E2 .C6 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E2 .C6 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .E2 .C6 b) ∨ IsTrivialKnot (gluedPDCode .E2 .C6 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C5 .E1 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C5 .E1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .C5 .E1 b) ∨ IsTrivialKnot (gluedPDCode .C5 .E1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E1 .C5 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E1 .C5 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .E1 .C5 b) ∨ IsTrivialKnot (gluedPDCode .E1 .C5 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C4 .E2 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C4 .E2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .C4 .E2 b) ∨ IsTrivialKnot (gluedPDCode .C4 .E2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E2 .C4 b)} = 4 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E2 .C4 b)} = 12 ∧
     ∀ b : Fin 4 → Bool,
       IsTrefoilKnot (gluedPDCode .E2 .C4 b) ∨ IsTrivialKnot (gluedPDCode .E2 .C4 b)) :=
  ⟨r1TrefoilPairs_classification (.C1, .E1) (by decide),
   r1TrefoilPairs_classification (.E1, .C1) (by decide),
   r1TrefoilPairs_classification (.C3, .E1) (by decide),
   r1TrefoilPairs_classification (.E1, .C3) (by decide),
   r1TrefoilPairs_classification (.C2, .E2) (by decide),
   r1TrefoilPairs_classification (.E2, .C2) (by decide),
   r1TrefoilPairs_classification (.C6, .E2) (by decide),
   r1TrefoilPairs_classification (.E2, .C6) (by decide),
   r1TrefoilPairs_classification (.C5, .E1) (by decide),
   r1TrefoilPairs_classification (.E1, .C5) (by decide),
   r1TrefoilPairs_classification (.C4, .E2) (by decide),
   r1TrefoilPairs_classification (.E2, .C4) (by decide)⟩

/-! ### 5. All 18 figure-eight-shadow diagrams -/

/-- The 18 glued six-blade pairs sharing the 4-crossing figure-eight shadow. -/
@[expose] def figureEightShadowPairs : List (EndType × EndType) :=
  [ (.D1, .D2), (.D2, .D1), (.E1, .C2), (.C2, .E1), (.E2, .C1), (.C1, .E2),
    (.D1, .D3), (.D3, .D1), (.E1, .C6), (.C6, .E1), (.E2, .C3), (.C3, .E2),
    (.D2, .D3), (.D3, .D2), (.C4, .E1), (.E1, .C4), (.C5, .E2), (.E2, .C5) ]

private def figureEightShadowWitnesses :
    List (EndType × EndType × (Fin 4 → Fin 4) × (Fin 4 → Fin 4)) :=
  [ (.D1, .D2, ![0, 1, 2, 3], ![3, 3, 2, 3]), (.D2, .D1, ![0, 3, 2, 1], ![3, 2, 2, 2]),
    (.E1, .C2, ![0, 2, 1, 3], ![0, 3, 3, 2]), (.C2, .E1, ![0, 1, 3, 2], ![1, 3, 0, 0]),
    (.E2, .C1, ![0, 1, 2, 3], ![3, 3, 2, 3]), (.C1, .E2, ![0, 1, 2, 3], ![0, 0, 0, 1]),
    (.D1, .D3, ![0, 3, 1, 2], ![2, 2, 3, 3]), (.D3, .D1, ![0, 1, 3, 2], ![0, 0, 1, 1]),
    (.E1, .C6, ![0, 3, 2, 1], ![2, 2, 2, 3]), (.C6, .E1, ![0, 3, 2, 1], ![0, 1, 1, 1]),
    (.E2, .C3, ![0, 3, 1, 2], ![2, 2, 2, 3]), (.C3, .E2, ![0, 2, 3, 1], ![2, 3, 3, 3]),
    (.D2, .D3, ![0, 1, 2, 3], ![0, 3, 2, 2]), (.D3, .D2, ![0, 3, 2, 1], ![3, 3, 1, 2]),
    (.C4, .E1, ![0, 2, 1, 3], ![3, 2, 2, 3]), (.E1, .C4, ![0, 1, 3, 2], ![3, 3, 2, 2]),
    (.C5, .E2, ![0, 3, 1, 2], ![0, 2, 1, 2]), (.E2, .C5, ![0, 2, 3, 1], ![1, 2, 1, 3]) ]

private theorem glued_figureEight_classification_of_isShadowIso {L R : EndType}
    {cross : Fin (L.crossingCount + R.crossingCount) ≃ Fin 4}
    {r : Fin (L.crossingCount + R.crossingCount) → Fin 4}
    (hsh : IsShadowIso (gluedPDCode L R (fun _ ↦ false))
      (withFigureEightShadow (fun _ ↦ false)) cross r) :
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsFigureEightKnot (gluedPDCode L R b)} = 2 ∧
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsTrefoilKnot (gluedPDCode L R b)} = 2 ∧
    Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
      IsTrivialKnot (gluedPDCode L R b)} = 12 ∧
    (∀ b : Fin (L.crossingCount + R.crossingCount) → Bool,
      IsFigureEightKnot (gluedPDCode L R b) ∨
        IsTrefoilKnot (gluedPDCode L R b) ∨ IsTrivialKnot (gluedPDCode L R b)) := by
  obtain ⟨e, he⟩ := reidemeisterEquiv_transport_overPair (gluedPDCode L R) withFigureEightShadow
    (gluedPDCode_halfEdge L R) (gluedPDCode_edgePair_eq L R) (gluedPDCode_crossingless_eq L R)
    (gluedPDCode_overPair L R) withFigureEightShadow_halfEdge withFigureEightShadow_edgePair
    (fun b ↦ by simp) withFigureEightShadow_overPair hsh
  obtain ⟨hCF, hCT, hCU, hDisj⟩ := lemmaforeightfig_classification
  have eFig8 : {b : Fin (L.crossingCount + R.crossingCount) → Bool //
        IsFigureEightKnot (gluedPDCode L R b)} ≃
      {b' : Fin 4 → Bool // IsFigureEightKnot (withFigureEightShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  have eTref : {b : Fin (L.crossingCount + R.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode L R b)} ≃
      {b' : Fin 4 → Bool // IsTrefoilKnot (withFigureEightShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  have eTriv : {b : Fin (L.crossingCount + R.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode L R b)} ≃
      {b' : Fin 4 → Bool // IsTrivialKnot (withFigureEightShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  refine ⟨?_, ?_, ?_, fun b ↦ ?_⟩
  · rw [Nat.card_congr eFig8]; exact hCF
  · rw [Nat.card_congr eTref]; exact hCT
  · rw [Nat.card_congr eTriv]; exact hCU
  · rcases hDisj (e b) with hf | ht | hu
    · exact Or.inl (hf.of_reidemeisterEquiv (he b))
    · exact Or.inr (Or.inl (ht.of_reidemeisterEquiv (he b)))
    · exact Or.inr (Or.inr (hu.of_reidemeisterEquiv (he b)))

private theorem figureEightShadowWitnesses_ok :
    ∀ t ∈ figureEightShadowWitnesses,
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsFigureEightKnot (gluedPDCode t.1 t.2.1 b)} = 2 ∧
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode t.1 t.2.1 b)} = 2 ∧
      Nat.card {b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode t.1 t.2.1 b)} = 12 ∧
      (∀ b : Fin (t.1.crossingCount + t.2.1.crossingCount) → Bool,
        IsFigureEightKnot (gluedPDCode t.1 t.2.1 b) ∨
          IsTrefoilKnot (gluedPDCode t.1 t.2.1 b) ∨ IsTrivialKnot (gluedPDCode t.1 t.2.1 b)) := by
  intro t ht
  have hall : figureEightShadowWitnesses.all (fun w ↦
      decide (w.1.crossingCount + w.2.1.crossingCount = 4) &&
      decide (gluedCrossinglessCount w.1 w.2.1 = 0) &&
      isPermInj w.2.2.1 &&
      checkEdgeFunShadow 4 4 (gluedEdgeNat w.1 w.2.1) fig8Nat w.2.2.1 w.2.2.2) = true := by
    decide
  have hw := List.all_eq_true.mp hall t ht
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨h4d, hccd⟩, hinj⟩, hchk⟩
  have h4 : t.1.crossingCount + t.2.1.crossingCount = 4 := of_decide_eq_true h4d
  have hcc0 : gluedCrossinglessCount t.1 t.2.1 = 0 := of_decide_eq_true hccd
  let cross : Fin (t.1.crossingCount + t.2.1.crossingCount) ≃ Fin 4 :=
    (finCongr h4).trans (mkPermEquiv t.2.2.1 (isPermInj_eq_true hinj))
  let r : Fin (t.1.crossingCount + t.2.1.crossingCount) → Fin 4 := fun i ↦ t.2.2.2 (finCongr h4 i)
  have hiso : IsShadowIso (gluedPDCode t.1 t.2.1 (fun _ ↦ false))
      (withFigureEightShadow (fun _ ↦ false)) cross r := by
    refine isShadowIso_of_checkEdgeFunShadow (gluedPDCode_halfEdge t.1 t.2.1 _)
      (withFigureEightShadow_halfEdge _) ?_ (gluedEdgeNat t.1 t.2.1) fig8Nat
      (gluedPDCode_edgePair_nat t.1 t.2.1 _) withFigureEightShadow_edgePair_nat cross r ?_
    · rw [gluedPDCode_crossinglessComponentCount,
        withFigureEightShadow_crossinglessComponentCount, hcc0]
    · exact checkEdgeFunShadow_congr_left h4 _ _ t.2.2.1 t.2.2.2 hchk
  exact glued_figureEight_classification_of_isShadowIso hiso

/-- Every pair in `figureEightShadowPairs` yields `2` figure-eight knots, `2` trefoils, and `12`
trivial knots. -/
theorem figureEightShadowPairs_classification :
    ∀ p ∈ figureEightShadowPairs,
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsFigureEightKnot (gluedPDCode p.1 p.2 b)} = 2 ∧
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsTrefoilKnot (gluedPDCode p.1 p.2 b)} = 2 ∧
      Nat.card {b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool //
        IsTrivialKnot (gluedPDCode p.1 p.2 b)} = 12 ∧
      (∀ b : Fin (p.1.crossingCount + p.2.crossingCount) → Bool,
        IsFigureEightKnot (gluedPDCode p.1 p.2 b) ∨
          IsTrefoilKnot (gluedPDCode p.1 p.2 b) ∨ IsTrivialKnot (gluedPDCode p.1 p.2 b)) := by
  intro p hp
  rcases exists_witness_of_pairs figureEightShadowPairs figureEightShadowWitnesses
      (fun w ↦ (w.1, w.2.1)) (by decide) hp with ⟨w, hwmem, rfl⟩
  exact figureEightShadowWitnesses_ok w hwmem

/-- All 18 figure-eight-shadow diagrams (including `D2D3`, `D3D2`, `C4E1`, `E1C4`, `C5E2`, `E2C5`,
and all horizontal reverses): each yields `2` figure-eight knots, `2` trefoils, and `12` trivial
knots. -/
theorem theorem_figureEight_shadow_diagrams :
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D1 .D2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D1 .D2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D1 .D2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D1 .D2 b) ∨
       IsTrefoilKnot (gluedPDCode .D1 .D2 b) ∨ IsTrivialKnot (gluedPDCode .D1 .D2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D2 .D1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D2 .D1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D2 .D1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D2 .D1 b) ∨
       IsTrefoilKnot (gluedPDCode .D2 .D1 b) ∨ IsTrivialKnot (gluedPDCode .D2 .D1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .E1 .C2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E1 .C2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E1 .C2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .E1 .C2 b) ∨
       IsTrefoilKnot (gluedPDCode .E1 .C2 b) ∨ IsTrivialKnot (gluedPDCode .E1 .C2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .C2 .E1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C2 .E1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C2 .E1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .C2 .E1 b) ∨
       IsTrefoilKnot (gluedPDCode .C2 .E1 b) ∨ IsTrivialKnot (gluedPDCode .C2 .E1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .E2 .C1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E2 .C1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E2 .C1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .E2 .C1 b) ∨
       IsTrefoilKnot (gluedPDCode .E2 .C1 b) ∨ IsTrivialKnot (gluedPDCode .E2 .C1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .C1 .E2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C1 .E2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C1 .E2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .C1 .E2 b) ∨
       IsTrefoilKnot (gluedPDCode .C1 .E2 b) ∨ IsTrivialKnot (gluedPDCode .C1 .E2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D1 .D3 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D1 .D3 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D1 .D3 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D1 .D3 b) ∨
       IsTrefoilKnot (gluedPDCode .D1 .D3 b) ∨ IsTrivialKnot (gluedPDCode .D1 .D3 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D3 .D1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D3 .D1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D3 .D1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D3 .D1 b) ∨
       IsTrefoilKnot (gluedPDCode .D3 .D1 b) ∨ IsTrivialKnot (gluedPDCode .D3 .D1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .E1 .C6 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E1 .C6 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E1 .C6 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .E1 .C6 b) ∨
       IsTrefoilKnot (gluedPDCode .E1 .C6 b) ∨ IsTrivialKnot (gluedPDCode .E1 .C6 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .C6 .E1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C6 .E1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C6 .E1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .C6 .E1 b) ∨
       IsTrefoilKnot (gluedPDCode .C6 .E1 b) ∨ IsTrivialKnot (gluedPDCode .C6 .E1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .E2 .C3 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E2 .C3 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E2 .C3 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .E2 .C3 b) ∨
       IsTrefoilKnot (gluedPDCode .E2 .C3 b) ∨ IsTrivialKnot (gluedPDCode .E2 .C3 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .C3 .E2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C3 .E2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C3 .E2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .C3 .E2 b) ∨
       IsTrefoilKnot (gluedPDCode .C3 .E2 b) ∨ IsTrivialKnot (gluedPDCode .C3 .E2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D2 .D3 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D2 .D3 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D2 .D3 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D2 .D3 b) ∨
       IsTrefoilKnot (gluedPDCode .D2 .D3 b) ∨ IsTrivialKnot (gluedPDCode .D2 .D3 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D3 .D2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D3 .D2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D3 .D2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D3 .D2 b) ∨
       IsTrefoilKnot (gluedPDCode .D3 .D2 b) ∨ IsTrivialKnot (gluedPDCode .D3 .D2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .C4 .E1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C4 .E1 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C4 .E1 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .C4 .E1 b) ∨
       IsTrefoilKnot (gluedPDCode .C4 .E1 b) ∨ IsTrivialKnot (gluedPDCode .C4 .E1 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .E1 .C4 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E1 .C4 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E1 .C4 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .E1 .C4 b) ∨
       IsTrefoilKnot (gluedPDCode .E1 .C4 b) ∨ IsTrivialKnot (gluedPDCode .E1 .C4 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .C5 .E2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .C5 .E2 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .C5 .E2 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .C5 .E2 b) ∨
       IsTrefoilKnot (gluedPDCode .C5 .E2 b) ∨ IsTrivialKnot (gluedPDCode .C5 .E2 b)) ∧
    (Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .E2 .C5 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .E2 .C5 b)} = 2 ∧
     Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .E2 .C5 b)} = 12 ∧
     ∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .E2 .C5 b) ∨
       IsTrefoilKnot (gluedPDCode .E2 .C5 b) ∨ IsTrivialKnot (gluedPDCode .E2 .C5 b)) :=
  ⟨d1d2_classification,
   figureEightShadowPairs_classification (.D2, .D1) (by decide),
   figureEightShadowPairs_classification (.E1, .C2) (by decide),
   figureEightShadowPairs_classification (.C2, .E1) (by decide),
   figureEightShadowPairs_classification (.E2, .C1) (by decide),
   figureEightShadowPairs_classification (.C1, .E2) (by decide),
   figureEightShadowPairs_classification (.D1, .D3) (by decide),
   figureEightShadowPairs_classification (.D3, .D1) (by decide),
   figureEightShadowPairs_classification (.E1, .C6) (by decide),
   figureEightShadowPairs_classification (.C6, .E1) (by decide),
   figureEightShadowPairs_classification (.E2, .C3) (by decide),
   figureEightShadowPairs_classification (.C3, .E2) (by decide),
   figureEightShadowPairs_classification (.D2, .D3) (by decide),
   figureEightShadowPairs_classification (.D3, .D2) (by decide),
   figureEightShadowPairs_classification (.C4, .E1) (by decide),
   figureEightShadowPairs_classification (.E1, .C4) (by decide),
   figureEightShadowPairs_classification (.C5, .E2) (by decide),
   figureEightShadowPairs_classification (.E2, .C5) (by decide)⟩

/-! ### 6. Complete 256-diagram classification (`full_256_classification`) -/

private theorem remaining50_mem_classes (L R : EndType) (hII : IsTypeII L R)
    (hge : 3 ≤ L.crossingCount + R.crossingCount) :
    (L, R) ∈ r1UnknotPairs ∨ (L, R) ∈ trefoilShadowPairs ∨
      (L, R) ∈ r1TrefoilPairs ∨ (L, R) ∈ figureEightShadowPairs := by
  rw [isTypeII_iff_not_hasCommonColumn] at hII
  have hall : ∀ a b : Fin 16,
      ¬ HasCommonColumn (endTypeEquivFin16.symm a) (endTypeEquivFin16.symm b) →
      3 ≤ (endTypeEquivFin16.symm a).crossingCount +
        (endTypeEquivFin16.symm b).crossingCount →
      (endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈ r1UnknotPairs ∨
        (endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈ trefoilShadowPairs ∨
        (endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈ r1TrefoilPairs ∨
        (endTypeEquivFin16.symm a, endTypeEquivFin16.symm b) ∈ figureEightShadowPairs := by
    decide
  have hres := hall (endTypeEquivFin16 L) (endTypeEquivFin16 R)
  rw [endTypeEquivFin16.symm_apply_apply, endTypeEquivFin16.symm_apply_apply] at hres
  exact hres hII hge

/-- Complete 256-diagram classification for tied six-blades: every ordered pair `(L, R)` of the
16 end types is either Type I (`> 1` link components for all crossing choices) or Type II (`1`
component for all crossing choices), in which case it falls into one of the four exhaustive knot
families: always trivial (`≤ 2` crossings or `r1UnknotPairs`), trefoil-shadow (`2` trefoils + `6`
trivial), R1-to-trefoil (`4` trefoils + `12` trivial), or figure-eight-shadow (`2` figure-eight +
`2` trefoils + `12` trivial). -/
theorem full_256_classification (L R : EndType) :
    (IsTypeI L R ∧ ∀ b, 1 < (gluedPDCode L R b).componentCount) ∨
    (IsTypeII L R ∧ (∀ b, (gluedPDCode L R b).componentCount = 1) ∧
      (((L.crossingCount + R.crossingCount ≤ 2 ∨ (L, R) ∈ r1UnknotPairs) ∧
          ∀ b, IsTrivialKnot (gluedPDCode L R b)) ∨
       ((L, R) ∈ trefoilShadowPairs ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsTrefoilKnot (gluedPDCode L R b)} = 2 ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsTrivialKnot (gluedPDCode L R b)} = 6 ∧
          ∀ b, IsTrefoilKnot (gluedPDCode L R b) ∨ IsTrivialKnot (gluedPDCode L R b)) ∨
       ((L, R) ∈ r1TrefoilPairs ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsTrefoilKnot (gluedPDCode L R b)} = 4 ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsTrivialKnot (gluedPDCode L R b)} = 12 ∧
          ∀ b, IsTrefoilKnot (gluedPDCode L R b) ∨ IsTrivialKnot (gluedPDCode L R b)) ∨
       ((L, R) ∈ figureEightShadowPairs ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsFigureEightKnot (gluedPDCode L R b)} = 2 ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsTrefoilKnot (gluedPDCode L R b)} = 2 ∧
          Nat.card {b : Fin (L.crossingCount + R.crossingCount) → Bool //
            IsTrivialKnot (gluedPDCode L R b)} = 12 ∧
          ∀ b, IsFigureEightKnot (gluedPDCode L R b) ∨
            IsTrefoilKnot (gluedPDCode L R b) ∨ IsTrivialKnot (gluedPDCode L R b)))) := by
  by_cases hI : IsTypeI L R
  · refine Or.inl ⟨hI, fun b ↦ ?_⟩
    rw [isTypeI_def, gluedPDCode_componentCount_eq] at hI
    rw [gluedPDCode_componentCount_eq]
    exact hI
  · have hII : IsTypeII L R := (isTypeII_iff_not_isTypeI L R).mpr hI
    refine Or.inr ⟨hII, gluedPDCode_componentCount_of_isTypeII hII, ?_⟩
    by_cases hle : L.crossingCount + R.crossingCount ≤ 2
    · exact Or.inl ⟨Or.inl hle, all_typeII_le_two_isTrivial L R hII hle⟩
    · have hge : 3 ≤ L.crossingCount + R.crossingCount := by omega
      rcases remaining50_mem_classes L R hII hge with h | h | h | h
      · exact Or.inl ⟨Or.inr h, r1UnknotPairs_trivial (L, R) h⟩
      · exact Or.inr (Or.inl ⟨h, trefoilShadowPairs_classification (L, R) h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, r1TrefoilPairs_classification (L, R) h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, figureEightShadowPairs_classification (L, R) h⟩))

/-- Exact cardinality partition of all 256 pairs: `120` Type I, `86` Type II with `≤ 2`
crossings, `4` R1-unknot, `16` trefoil-shadow, `12` R1-trefoil, and `18` figure-eight-shadow,
with pairwise-disjoint lists covering all `50` Type II pairs with `≥ 3` crossings. -/
theorem remaining50_partition_counts :
    r1UnknotPairs.length = 4 ∧
    trefoilShadowPairs.length = 16 ∧
    r1TrefoilPairs.length = 12 ∧
    figureEightShadowPairs.length = 18 ∧
    (r1UnknotPairs ++ trefoilShadowPairs ++ r1TrefoilPairs ++ figureEightShadowPairs).Nodup ∧
    (∀ p ∈ r1UnknotPairs ++ trefoilShadowPairs ++ r1TrefoilPairs ++ figureEightShadowPairs,
      IsTypeII p.1 p.2 ∧ 3 ≤ p.1.crossingCount + p.2.crossingCount) ∧
    (Finset.univ.filter fun p : EndType × EndType ↦ IsTypeI p.1 p.2).card +
      (Finset.univ.filter fun p : EndType × EndType ↦
        IsTypeII p.1 p.2 ∧ p.1.crossingCount + p.2.crossingCount ≤ 2).card +
      r1UnknotPairs.length + trefoilShadowPairs.length +
      r1TrefoilPairs.length + figureEightShadowPairs.length = 256 := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, fun p hp ↦ ?_, ?_⟩
  · have hall : (r1UnknotPairs ++ trefoilShadowPairs ++ r1TrefoilPairs ++
        figureEightShadowPairs).all (fun q ↦
          !decide (HasCommonColumn q.1 q.2) &&
          decide (3 ≤ q.1.crossingCount + q.2.crossingCount)) = true := by
      decide
    have hq := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)
    refine ⟨?_, of_decide_eq_true hq.2⟩
    rw [isTypeII_iff_not_hasCommonColumn]
    exact of_decide_eq_false (by simpa using hq.1)
  · rw [card_typeI_endPairs, card_typeII_le_two_endPairs]
    decide

/-- Explicit counterexample witness for the figure-eight shadow discrepancy: `D1D2` admits a
crossing assignment yielding a trefoil knot (neither trivial nor figure-eight), and the number of
trivial crossing assignments of `D1D2` is `12 ≠ 14`. -/
theorem erratum_d1d2_trefoil_witness :
    (∃ b : Fin 4 → Bool, IsTrefoilKnot (gluedPDCode .D1 .D2 b) ∧
      ¬ IsTrivialKnot (gluedPDCode .D1 .D2 b) ∧
      ¬ IsFigureEightKnot (gluedPDCode .D1 .D2 b)) ∧
    Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D1 .D2 b)} ≠ 14 := by
  obtain ⟨_, hCT, hCU, _⟩ := d1d2_classification
  have hne : Nonempty {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D1 .D2 b)} :=
    Nat.card_pos_iff.mp (by rw [hCT]; decide) |>.1
  obtain ⟨b, hb⟩ := hne
  refine ⟨⟨b, hb, fun hu ↦ not_trefoil_of_trivial hu hb, not_figureEight_of_trefoil hb⟩, ?_⟩
  rw [hCU]; decide

end Papers.arxiv_2409_02932
