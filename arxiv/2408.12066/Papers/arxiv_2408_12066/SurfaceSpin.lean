module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.PoincareHopf.SpinStructure
public import Papers.arxiv_2408_12066.LoopSystemRelations
public import TauCeti.Combinatorics.RibbonGraph.Examples

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Kasteleyn Signings, Discrete Spin Structures, and Surface Arf Theory

Formalizes Section II.B and Appendix B of Sri Tata, *Rank-$N$ Dimer Models on
Surfaces* (`arXiv:2408.12066v1`):

1. **Kasteleyn signings (`KasteleynSigning`)**: edge signs `ε.sign : Γ.E → ℤˣ` satisfying the
   face condition Eq. (17) (`+1` when `faceDegree Γ f ≡ 2 mod 4`, `-1` when `≡ 0 mod 4`), with
   exact mod-2 parity equivalence `KasteleynSigning.ofBit`.
2. **Vertex gauge transformations (`gaugeKasteleynSigning`)**: invariance of the face condition
   and quadratic refinement under vertex gauges `(gB, gW)`, and gauge-fixing of any signing to `+1`
   or any reference values on `R.edges` (`exists_gaugeKasteleynSigning_eq_on_ref`).
3. **Kasteleyn spin structure (`kasteleynQuadRefinement`)**: descends `invQuadForm R.ciliation z +
   ∑ e, z.1 e * ε.bit e` to `SpinStructure.QuadraticRefinement (surfaceIntersectionForm Γ)`. Proves
   gauge-fixed surjectivity (`exists_kasteleynSigning_ref_one`), gauge-equivalence
   characterization (`kasteleynQuadRefinement_eq_iff_gauge`), and the $H^1(\Sigma, \mathbb{Z}_2)$
   torsor shift law Eq. (52) (`kasteleynQuadRefinement_twist`).
4. **Appendix B surface spin pairing & Arf specializations**: exposes
   `resolving_intersection_loopSpinSign` (Lemma 10), specializes Johnson's theorem (Theorem 11),
   `2 ^ (2 * Γ.genus)` spin-structure count (`card_surfaceSpinStructure`), `spinPairingMatrix`
   orthogonality/inverse (Lemma 12), `arfInvariant = ±1` (Lemma 13), and torus example
   (`TauCeti.BipartiteRibbonGraph.torusDessin`).

## Main declarations

- `Papers.arxiv_2408_12066.KasteleynSigning`
- `Papers.arxiv_2408_12066.gaugeKasteleynSigning`
- `Papers.arxiv_2408_12066.kasteleynQuadRefinement`
- `Papers.arxiv_2408_12066.CocycleSubmodule`,
  `Papers.arxiv_2408_12066.cohomOfCocycle`,
  `Papers.arxiv_2408_12066.twistKasteleynSigning`
- `Papers.arxiv_2408_12066.exists_kasteleynSigning_ref_one`
- `Papers.arxiv_2408_12066.kasteleynQuadRefinement_eq_iff_gauge`
- `Papers.arxiv_2408_12066.surfaceSpinPairingMatrix_inv_apply`
- `Papers.arxiv_2408_12066.surfaceArfInvariant_eq_one_or_neg_one`
- `Papers.arxiv_2408_12066.resolving_intersection_loopSpinSign`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section II.B (Eqs. (16)–(17), lines
  363–404), Section III.B (lines 588–598), Appendix B (Eqs. (52)–(64), lines 1104–1378).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib PaperLib.SpinStructure TauCeti
open scoped BigOperators

universe u

/-! ### 1. Kasteleyn Signings and Bit Equivalence -/

section KasteleynSigning

private lemma zmod2_eq_zero_or_one_ss (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma units_int_eq_neg_one_pow (u : ℤˣ) :
    u = (-1 : ℤˣ) ^ ((if u = 1 then (0 : ZMod 2) else 1).val) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma neg_one_pow_zmod2_val_add (a b : ZMod 2) :
    (-1 : ℤˣ) ^ (a + b).val = (-1 : ℤˣ) ^ a.val * (-1 : ℤˣ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_ss a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_ss b with rfl | rfl <;> decide

private lemma neg_one_pow_zmod2_val_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤˣ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤˣ) ^ (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_one_pow_zmod2_val_add, ih, Finset.prod_insert ha]

private lemma prod_faceBoundary_eq_neg_one_pow {Γ : BipartiteRibbonGraph.{u}}
    (sign : Γ.E → ℤˣ) (f : Γ.Face) :
    (∏ e ∈ faceOrbitEdges Γ f, sign e) * (∏ e ∈ faceOrbitEdges Γ f, sign (Γ.rotW⁻¹ e)) =
    (-1 : ℤˣ) ^
      (∑ e : Γ.E, faceBoundary Γ f e * (if sign e = 1 then (0 : ZMod 2) else 1)).val := by
  classical
  have h1 : (∏ e ∈ faceOrbitEdges Γ f, sign e) =
      ∏ e : Γ.E, if (Quotient.mk'' e : Γ.Face) = f then sign e else 1 := by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext e
    simp [mem_faceOrbitEdges_iff]
  have h2 : (∏ e ∈ faceOrbitEdges Γ f, sign (Γ.rotW⁻¹ e)) =
      ∏ e : Γ.E, if (Quotient.mk'' (Γ.rotW e) : Γ.Face) = f then sign e else 1 := by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun e _ ↦ Γ.rotW⁻¹ e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [mem_faceOrbitEdges_iff] using he
    · intro _ _ _ _ h; exact Γ.rotW⁻¹.injective h
    · intro e he
      refine ⟨Γ.rotW e, (mem_faceOrbitEdges_iff Γ f _).mpr (Finset.mem_filter.mp he).2, ?_⟩
      simp
  rw [h1, h2, ← Finset.prod_mul_distrib, neg_one_pow_zmod2_val_sum]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  let b : ZMod 2 := if sign e = 1 then 0 else 1
  have hs : sign e = (-1 : ℤˣ) ^ b.val := units_int_eq_neg_one_pow (sign e)
  rw [faceBoundary_apply Γ f e]
  by_cases ha : (Quotient.mk'' e : Γ.Face) = f <;>
    by_cases hb : (Quotient.mk'' (Γ.rotW e) : Γ.Face) = f
  · simp only [ha, ↓reduceIte, hb, CharTwo.add_self_eq_zero, zero_mul, ZMod.val_zero, pow_zero]
    rcases Int.units_eq_one_or (sign e) with h | h <;> simp [h]
  · simp only [ha, ↓reduceIte, hb, add_zero, one_mul, mul_one]; exact hs
  · simp only [ha, ↓reduceIte, hb, zero_add, one_mul]; exact hs
  · simp [ha, hb]

private lemma face_rhs_eq_neg_one_pow {Γ : BipartiteRibbonGraph.{u}} (f : Γ.Face) :
    (if faceDegree Γ f % 4 = 2 then (1 : ℤˣ) else -1) =
      (-1 : ℤˣ) ^ ((((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2).val) := by
  rw [faceDegree_def]
  rcases Nat.even_or_odd (faceOrbitEdges Γ f).card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : 2 * (faceOrbitEdges Γ f).card % 4 = 0 := by omega
    have hz : (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2) = 1 := by
      rw [hk, show k + k + 1 = 2 * k + 1 by omega]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hmod, hz, ZMod.val_one, pow_one]; decide
  · have hmod : 2 * (faceOrbitEdges Γ f).card % 4 = 2 := by omega
    have hz : (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2) = 0 := by
      rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hmod, hz, ZMod.val_zero, pow_zero]; decide

private lemma neg_one_pow_zmod2_val_inj :
    Function.Injective (fun x : ZMod 2 ↦ (-1 : ℤˣ) ^ x.val) := by
  intro a b hab
  rcases zmod2_eq_zero_or_one_ss a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_ss b with rfl | rfl <;> first | rfl | exact absurd hab (by decide)

/-- A **Kasteleyn signing** on a bipartite ribbon graph `Γ` assigns signs `sign e ∈ {+1, -1}`
(`ℤˣ`) to edges of `Γ` such that the product around every face `f` equals `+1` when
`faceDegree Γ f ≡ 2 (mod 4)` and `-1` when `faceDegree Γ f ≡ 0 (mod 4)`. -/
@[ext]
structure KasteleynSigning (Γ : BipartiteRibbonGraph.{u}) where
  /-- Edge sign `ε_{b,w} ∈ {+1, -1}` in `ℤˣ`. -/
  sign : Γ.E → ℤˣ
  /-- Face product condition around each face boundary walk of `Γ`. -/
  face_cond : ∀ f : Γ.Face,
    (∏ e ∈ faceOrbitEdges Γ f, sign e) * (∏ e ∈ faceOrbitEdges Γ f, sign (Γ.rotW⁻¹ e)) =
      if faceDegree Γ f % 4 = 2 then 1 else -1

namespace KasteleynSigning

variable {Γ : BipartiteRibbonGraph.{u}}

noncomputable instance instFintype : Fintype (KasteleynSigning Γ) :=
  Fintype.ofInjective KasteleynSigning.sign fun _ _ h ↦ KasteleynSigning.ext h

instance instDecidableEq : DecidableEq (KasteleynSigning Γ) :=
  fun ε₁ ε₂ ↦ decidable_of_iff (ε₁.sign = ε₂.sign) KasteleynSigning.ext_iff.symm

/-- Mod-2 bit `bit e ∈ ZMod 2` of a Kasteleyn sign (`0` for `+1`, `1` for `-1`). -/
def bit (ε : KasteleynSigning Γ) (e : Γ.E) : ZMod 2 :=
  if ε.sign e = 1 then 0 else 1

theorem bit_def (ε : KasteleynSigning Γ) (e : Γ.E) :
    ε.bit e = if ε.sign e = 1 then 0 else 1 := by rfl

theorem sign_eq_neg_one_pow_bit (ε : KasteleynSigning Γ) (e : Γ.E) :
    ε.sign e = (-1 : ℤˣ) ^ (ε.bit e).val :=
  units_int_eq_neg_one_pow (ε.sign e)

/-- Mod-2 linear characterization of the Kasteleyn face condition. -/
theorem face_cond_bit (ε : KasteleynSigning Γ) (f : Γ.Face) :
    ∑ e : Γ.E, faceBoundary Γ f e * ε.bit e =
      (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2) := by
  apply neg_one_pow_zmod2_val_inj
  dsimp only
  have lhs_eq := prod_faceBoundary_eq_neg_one_pow ε.sign f
  have rhs_eq := face_rhs_eq_neg_one_pow f
  simp_rw [← bit_def] at lhs_eq
  rw [← lhs_eq, ε.face_cond f, rhs_eq]

/-- Construct a `KasteleynSigning Γ` from mod-2 bits `b : Γ.E → ZMod 2` satisfying the mod-2
face condition `∑ e, faceBoundary Γ f e * b e = ((faceOrbitEdges Γ f).card + 1 : ZMod 2)`. -/
def ofBit (b : Γ.E → ZMod 2)
    (hb : ∀ f : Γ.Face,
      ∑ e : Γ.E, faceBoundary Γ f e * b e = (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2)) :
    KasteleynSigning Γ where
  sign e := (-1 : ℤˣ) ^ (b e).val
  face_cond f := by
    rw [prod_faceBoundary_eq_neg_one_pow, face_rhs_eq_neg_one_pow]
    have hbit : ∀ e : Γ.E, (if (-1 : ℤˣ) ^ (b e).val = 1 then (0 : ZMod 2) else 1) = b e :=
      fun e ↦ by
        rcases zmod2_eq_zero_or_one_ss (b e) with h | h
        · rw [h]; decide
        · rw [h]; decide
    simp_rw [hbit, hb f]

@[simp]
theorem ofBit_sign (b : Γ.E → ZMod 2)
    (hb : ∀ f : Γ.Face,
      ∑ e : Γ.E, faceBoundary Γ f e * b e = (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2))
    (e : Γ.E) : (ofBit b hb).sign e = (-1 : ℤˣ) ^ (b e).val := by rfl

@[simp]
theorem ofBit_bit (b : Γ.E → ZMod 2)
    (hb : ∀ f : Γ.Face,
      ∑ e : Γ.E, faceBoundary Γ f e * b e = (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2))
    (e : Γ.E) : (ofBit b hb).bit e = b e := by
  rw [bit_def, ofBit_sign]
  rcases zmod2_eq_zero_or_one_ss (b e) with h | h
  · rw [h]; decide
  · rw [h]; decide

end KasteleynSigning

end KasteleynSigning

/-! ### 2. Vertex Gauge Transformations and $H^1(\Sigma, \mathbb{Z}_2)$ Twists -/

section GaugeAndTwist

variable {Γ : BipartiteRibbonGraph.{u}}

private lemma sum_fiber_eq_ss {V : Type u} {M : Type*} [AddCommMonoid M] [Fintype V]
    [DecidableEq V] (endMap : Γ.E → V) (g : Γ.E → M) :
    (∑ v : V, ∑ x : {e : Γ.E // endMap e = v}, g x.1) = ∑ e : Γ.E, g e :=
  (Fintype.sum_sigma (f := fun p : (v : V) × {e : Γ.E // endMap e = v} ↦ g p.2.1)).symm.trans
    (Equiv.sum_comp (Equiv.sigmaFiberEquiv endMap) g)

private lemma sum_faceBoundary_mul_coboundary (f : Γ.Face) (uB : Γ.B → ZMod 2)
    (uW : Γ.W → ZMod 2) :
    ∑ e : Γ.E, faceBoundary Γ f e * (uB (Γ.blackEnd e) + uW (Γ.whiteEnd e)) = 0 := by
  classical
  have h1 := congrFun (congrArg Prod.fst (chainBoundary1_faceBoundary Γ f))
  have h2 := congrFun (congrArg Prod.snd (chainBoundary1_faceBoundary Γ f))
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← sum_fiber_eq_ss Γ.blackEnd (fun e ↦ faceBoundary Γ f e * uB (Γ.blackEnd e)),
    ← sum_fiber_eq_ss Γ.whiteEnd (fun e ↦ faceBoundary Γ f e * uW (Γ.whiteEnd e))]
  have hB : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b,
      faceBoundary Γ f x.1 * uB (Γ.blackEnd x.1)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      have hb0 := h1 b
      simp only [chainBoundary1_fst_apply, Prod.fst_zero, Pi.zero_apply] at hb0
      calc
        ∑ x : IncidentBlack Γ b, faceBoundary Γ f x.1 * uB (Γ.blackEnd x.1)
          = ∑ x : IncidentBlack Γ b, faceBoundary Γ f x.1 * uB b :=
              Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
        _ = (∑ x : IncidentBlack Γ b, faceBoundary Γ f x.1) * uB b := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hb0, zero_mul]
  have hW : (∑ w : Γ.W, ∑ x : IncidentWhite Γ w,
      faceBoundary Γ f x.1 * uW (Γ.whiteEnd x.1)) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by
      have hw0 := h2 w
      simp only [chainBoundary1_snd_apply, Prod.snd_zero, Pi.zero_apply] at hw0
      calc
        ∑ x : IncidentWhite Γ w, faceBoundary Γ f x.1 * uW (Γ.whiteEnd x.1)
          = ∑ x : IncidentWhite Γ w, faceBoundary Γ f x.1 * uW w :=
              Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
        _ = (∑ x : IncidentWhite Γ w, faceBoundary Γ f x.1) * uW w := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hw0, zero_mul]
  rw [hB, hW, add_zero]

/-- Vertex gauge transformation of a Kasteleyn signing `ε` by `gB : Γ.B → ℤˣ` and
`gW : Γ.W → ℤˣ`, sending `ε.sign e` to `gB (Γ.blackEnd e) * ε.sign e * gW (Γ.whiteEnd e)`. -/
def gaugeKasteleynSigning (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ) (ε : KasteleynSigning Γ) :
    KasteleynSigning Γ :=
  let uB : Γ.B → ZMod 2 := fun b ↦ if gB b = 1 then 0 else 1
  let uW : Γ.W → ZMod 2 := fun w ↦ if gW w = 1 then 0 else 1
  KasteleynSigning.ofBit (fun e ↦ ε.bit e + (uB (Γ.blackEnd e) + uW (Γ.whiteEnd e))) fun f ↦ by
    simp only [mul_add, Finset.sum_add_distrib, ε.face_cond_bit f]
    rw [← Finset.sum_add_distrib]
    have hc : (∑ x : Γ.E, (faceBoundary Γ f x * uB (Γ.blackEnd x) +
        faceBoundary Γ f x * uW (Γ.whiteEnd x))) = 0 := by
      simpa only [mul_add] using sum_faceBoundary_mul_coboundary f uB uW
    rw [hc, add_zero]

@[simp]
theorem gaugeKasteleynSigning_sign (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ)
    (ε : KasteleynSigning Γ) (e : Γ.E) :
    (gaugeKasteleynSigning gB gW ε).sign e =
      gB (Γ.blackEnd e) * ε.sign e * gW (Γ.whiteEnd e) := by
  dsimp only [gaugeKasteleynSigning]
  rw [KasteleynSigning.ofBit_sign, neg_one_pow_zmod2_val_add, neg_one_pow_zmod2_val_add,
    ← ε.sign_eq_neg_one_pow_bit, ← units_int_eq_neg_one_pow (gB _),
    ← units_int_eq_neg_one_pow (gW _)]
  rw [mul_left_comm, mul_assoc]

@[simp]
theorem gaugeKasteleynSigning_bit (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ)
    (ε : KasteleynSigning Γ) (e : Γ.E) :
    (gaugeKasteleynSigning gB gW ε).bit e =
      ε.bit e + ((if gB (Γ.blackEnd e) = 1 then (0 : ZMod 2) else 1) +
        (if gW (Γ.whiteEnd e) = 1 then (0 : ZMod 2) else 1)) := by
  dsimp only [gaugeKasteleynSigning]
  exact KasteleynSigning.ofBit_bit _ _ e

/-- Any Kasteleyn signing `ε` can be vertex-gauged at black vertices alone to agree with any
prescribed signs `refSign : Γ.E → ℤˣ` on the edges of a reference dimer cover `R`. -/
theorem exists_gaugeKasteleynSigning_eq_on_ref (R : DimerCover Γ) (refSign : Γ.E → ℤˣ)
    (ε : KasteleynSigning Γ) :
    ∃ gB : Γ.B → ℤˣ, ∀ e ∈ R.edges,
      (gaugeKasteleynSigning gB (fun _ ↦ 1) ε).sign e = refSign e := by
  refine ⟨fun b ↦ refSign (R.blackEdge b).1 * ε.sign (R.blackEdge b).1, fun e he ↦ ?_⟩
  have hbe : (R.blackEdge (Γ.blackEnd e)).1 = e := (R.eq_blackEdge_of_mem he rfl).symm
  rw [gaugeKasteleynSigning_sign, mul_one, hbe, mul_assoc]
  have hsq : ε.sign e * ε.sign e = 1 := by
    rcases Int.units_eq_one_or (ε.sign e) with h | h <;> [rw [h, one_mul]; (rw [h]; decide)]
  rw [hsq, mul_one]

/-- Any Kasteleyn signing `ε` can be vertex-gauged to equal `+1` on every edge of `R.edges`. -/
theorem exists_gaugeKasteleynSigning_one_on_ref (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ∃ gB : Γ.B → ℤˣ, ∀ e ∈ R.edges,
      (gaugeKasteleynSigning gB (fun _ ↦ 1) ε).sign e = 1 :=
  exists_gaugeKasteleynSigning_eq_on_ref R (fun _ ↦ 1) ε

/-- Submodule of mod-2 cellular 1-cocycles `c : Γ.E → ZMod 2` vanishing on every face boundary
`faceBoundary Γ f`. -/
noncomputable def CocycleSubmodule (Γ : BipartiteRibbonGraph.{u}) :
    Submodule (ZMod 2) (Γ.E → ZMod 2) where
  carrier := {c : Γ.E → ZMod 2 | ∀ f : Γ.Face, ∑ e : Γ.E, faceBoundary Γ f e * c e = 0}
  zero_mem' _ := by simp
  add_mem' ha hb f := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha f, hb f, add_zero]
  smul_mem' r _ hx f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hx f, mul_zero]

@[simp]
theorem mem_cocycleSubmodule_iff {c : Γ.E → ZMod 2} :
    c ∈ CocycleSubmodule Γ ↔ ∀ f : Γ.Face, ∑ e : Γ.E, faceBoundary Γ f e * c e = 0 := by rfl

/-- Cohomology functional `SurfaceHomologyZ2 Γ →ₗ[ZMod 2] ZMod 2` represented by a 1-cocycle `c`.
-/
noncomputable def cohomOfCocycle (c : CocycleSubmodule Γ) :
    SurfaceHomologyZ2 Γ →ₗ[ZMod 2] ZMod 2 :=
  let onCycles : CycleSubmodule Γ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ ∑ e : Γ.E, z.1 e * c.1 e
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  (BoundarySubmodule Γ).liftQ onCycles fun b hb ↦ by
    rw [LinearMap.mem_ker]
    obtain ⟨u, hu⟩ := (mem_boundarySubmodule_iff Γ).mp hb
    have hu' : b.1 = chainBoundary2 Γ u := hu.symm
    have hsum : b.1 = ∑ f : Γ.Face, fun e ↦ u f * faceBoundary Γ f e := by
      ext e; rw [hu', chainBoundary2_def]; simp [Finset.sum_apply]
    rw [show onCycles b = ∑ e : Γ.E, b.1 e * c.1 e from rfl, hsum]
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, mem_cocycleSubmodule_iff.mp c.2 f, mul_zero]

@[simp]
theorem cohomOfCocycle_toSurfaceHomology (c : CocycleSubmodule Γ) (z : CycleSubmodule Γ) :
    cohomOfCocycle c (toSurfaceHomology Γ z) = ∑ e : Γ.E, z.1 e * c.1 e := by
  rw [cohomOfCocycle, toSurfaceHomology_def]
  exact Submodule.liftQ_apply _ _ _

/-- Every cohomology class `a : SurfaceHomologyZ2 Γ →ₗ[ZMod 2] ZMod 2` lifts to a cellular
1-cocycle `c ∈ CocycleSubmodule Γ`. -/
theorem cohomOfCocycle_surjective :
    Function.Surjective (cohomOfCocycle (Γ := Γ)) := by
  intro a
  let onCycles : CycleSubmodule Γ →ₗ[ZMod 2] ZMod 2 := a.comp (toSurfaceHomology Γ)
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend onCycles
  let c : Γ.E → ZMod 2 := fun e ↦ Φ (Pi.single e (1 : ZMod 2))
  have hc_eval : ∀ u : Γ.E → ZMod 2, Φ u = ∑ e : Γ.E, u e * c e := fun u ↦ by
    have hu : u = ∑ e : Γ.E, u e • Pi.single e (1 : ZMod 2) := by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  refine ⟨⟨c, fun f ↦ ?_⟩, ?_⟩
  · rw [← hc_eval (faceBoundary Γ f)]
    have h := LinearMap.congr_fun hΦ (faceBoundaryCycle Γ f)
    simpa [onCycles] using h
  · refine LinearMap.ext fun ξ ↦ ?_
    obtain ⟨z, rfl⟩ := toSurfaceHomology_surjective Γ ξ
    rw [cohomOfCocycle_toSurfaceHomology, ← hc_eval z.1]
    exact LinearMap.congr_fun hΦ z

/-- Twisting a Kasteleyn signing `ε` by a 1-cocycle `c ∈ CocycleSubmodule Γ`. -/
def twistKasteleynSigning (c : CocycleSubmodule Γ) (ε : KasteleynSigning Γ) :
    KasteleynSigning Γ :=
  KasteleynSigning.ofBit (fun e ↦ ε.bit e + c.1 e) fun f ↦ by
    simp only [mul_add, Finset.sum_add_distrib, ε.face_cond_bit f,
      mem_cocycleSubmodule_iff.mp c.2 f, add_zero]

@[simp]
theorem twistKasteleynSigning_sign (c : CocycleSubmodule Γ) (ε : KasteleynSigning Γ)
    (e : Γ.E) :
    (twistKasteleynSigning c ε).sign e = (-1 : ℤˣ) ^ (c.1 e).val * ε.sign e := by
  dsimp only [twistKasteleynSigning]
  rw [KasteleynSigning.ofBit_sign, neg_one_pow_zmod2_val_add, ← ε.sign_eq_neg_one_pow_bit,
    mul_comm]

end GaugeAndTwist

/-! ### 3. Induced Spin Quadratic Refinement and Gauge-Fixed Surjectivity -/

section QuadRefinement

variable {Γ : BipartiteRibbonGraph.{u}}

/-- Cycle-level quadratic form `q_{R, ε}(z) = invQuadForm R.ciliation z + ∑ e, z e * ε.bit e`
associated to a reference dimer cover `R` and Kasteleyn signing `ε`. -/
noncomputable def cycleQuadForm (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (z : CycleSubmodule Γ) : ZMod 2 :=
  invQuadForm R.ciliation z + ∑ e : Γ.E, z.1 e * ε.bit e

theorem cycleQuadForm_def (R : DimerCover Γ) (ε : KasteleynSigning Γ) (z : CycleSubmodule Γ) :
    cycleQuadForm R ε z = invQuadForm R.ciliation z + ∑ e : Γ.E, z.1 e * ε.bit e := by rfl

theorem cycleQuadForm_add (R : DimerCover Γ) (ε : KasteleynSigning Γ) (u v : CycleSubmodule Γ) :
    cycleQuadForm R ε (u + v) =
      cycleQuadForm R ε u + cycleQuadForm R ε v + cycleIntersectionForm Γ u v := by
  simp only [cycleQuadForm_def R ε, invQuadForm_add, Submodule.coe_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

@[simp]
theorem cycleQuadForm_faceBoundary (R : DimerCover Γ) (ε : KasteleynSigning Γ) (f : Γ.Face) :
    cycleQuadForm R ε (faceBoundaryCycle Γ f) = 0 := by
  rw [cycleQuadForm_def R ε, invQuadForm_ciliation_faceBoundary, coe_faceBoundaryCycle,
    ε.face_cond_bit f, CharTwo.add_self_eq_zero]

private lemma cycleQuadForm_sum_faces (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (s : Finset Γ.Face) (u : Γ.Face → ZMod 2) :
    cycleQuadForm R ε (∑ f ∈ s, u f • faceBoundaryCycle Γ f) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, cycleQuadForm_def]
    have h0 : invQuadForm R.ciliation 0 = 0 := by
      have h := invQuadForm_add R.ciliation 0 0
      simp only [add_zero, LinearMap.map_zero₂] at h
      rcases zmod2_eq_zero_or_one_ss (invQuadForm R.ciliation 0) with hq | hq
      · exact hq
      · exact absurd (hq ▸ h) (by decide)
    simp [h0]
  | insert f s hf ih =>
    rw [Finset.sum_insert hf, cycleQuadForm_add, ih, add_zero]
    have hpair : cycleIntersectionForm Γ (u f • faceBoundaryCycle Γ f)
        (∑ g ∈ s, u g • faceBoundaryCycle Γ g) = 0 := by
      rw [map_smul, LinearMap.smul_apply, map_sum]
      simp
    rw [hpair, add_zero]
    rcases zmod2_eq_zero_or_one_ss (u f) with hu | hu
    · rw [hu, zero_smul, cycleQuadForm_def]
      have h0 : invQuadForm R.ciliation 0 = 0 := by
        have h := invQuadForm_add R.ciliation 0 0
        simp only [add_zero, LinearMap.map_zero₂] at h
        rcases zmod2_eq_zero_or_one_ss (invQuadForm R.ciliation 0) with hq | hq
        · exact hq
        · exact absurd (hq ▸ h) (by decide)
      simp [h0]
    · rw [hu, one_smul, cycleQuadForm_faceBoundary]

@[simp]
theorem cycleQuadForm_boundary (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    {b : CycleSubmodule Γ} (hb : b ∈ BoundarySubmodule Γ) :
    cycleQuadForm R ε b = 0 := by
  obtain ⟨u, hu⟩ := (mem_boundarySubmodule_iff Γ).mp hb
  have hb_eq : b = ∑ f : Γ.Face, u f • faceBoundaryCycle Γ f := by
    ext e; rw [← hu, chainBoundary2_def]; simp [Finset.sum_apply]
  rw [hb_eq]
  exact cycleQuadForm_sum_faces R ε Finset.univ u

private lemma cycleQuadForm_add_boundary (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (z : CycleSubmodule Γ) {b : CycleSubmodule Γ} (hb : b ∈ BoundarySubmodule Γ) :
    cycleQuadForm R ε (z + b) = cycleQuadForm R ε z := by
  have hb_pair : cycleIntersectionForm Γ z b = 0 := by
    obtain ⟨u, hu⟩ := (mem_boundarySubmodule_iff Γ).mp hb
    have hb_eq : b = ∑ f : Γ.Face, u f • faceBoundaryCycle Γ f := by
      ext e; rw [← hu, chainBoundary2_def]; simp [Finset.sum_apply]
    rw [hb_eq, map_sum]
    simp [cycleIntersectionForm_faceBoundary_right]
  rw [cycleQuadForm_add, cycleQuadForm_boundary R ε hb, add_zero, hb_pair, add_zero]

/-- Spin-structure **quadratic refinement** `q_η : SurfaceHomologyZ2 Γ → ZMod 2` induced by a
reference dimer cover `R` and Kasteleyn signing `ε`. -/
noncomputable def kasteleynQuadRefinement (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    QuadraticRefinement (surfaceIntersectionForm Γ) where
  toFun := Quotient.lift (cycleQuadForm R ε) fun z₁ z₂ hrel ↦ by
    have hdiff : z₂ - z₁ ∈ BoundarySubmodule Γ := by
      have h1 : z₁ - z₂ ∈ BoundarySubmodule Γ := (Submodule.quotientRel_def _).mp hrel
      simpa using (BoundarySubmodule Γ).neg_mem h1
    have hz : z₂ = z₁ + (z₂ - z₁) := by abel
    rw [hz, cycleQuadForm_add_boundary R ε z₁ hdiff]
  map_add' ξ₁ ξ₂ := by
    obtain ⟨z₁, rfl⟩ := toSurfaceHomology_surjective Γ ξ₁
    obtain ⟨z₂, rfl⟩ := toSurfaceHomology_surjective Γ ξ₂
    rw [surfaceIntersectionForm_toSurfaceHomology, ← map_add, toSurfaceHomology_def]
    change cycleQuadForm R ε (z₁ + z₂) =
      cycleQuadForm R ε z₁ + cycleQuadForm R ε z₂ + cycleIntersectionForm Γ z₁ z₂
    exact cycleQuadForm_add R ε z₁ z₂

@[simp]
theorem kasteleynQuadRefinement_apply (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (z : CycleSubmodule Γ) :
    kasteleynQuadRefinement R ε (toSurfaceHomology Γ z) =
      invQuadForm R.ciliation z + ∑ e : Γ.E, z.1 e * ε.bit e := by
  rw [toSurfaceHomology_def]
  exact cycleQuadForm_def R ε z

/-- Vertex gauge transformations leave `kasteleynQuadRefinement` invariant. -/
@[simp]
theorem kasteleynQuadRefinement_gauge (R : DimerCover Γ) (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ)
    (ε : KasteleynSigning Γ) :
    kasteleynQuadRefinement R (gaugeKasteleynSigning gB gW ε) = kasteleynQuadRefinement R ε := by
  refine DFunLike.ext _ _ fun ξ ↦ ?_
  obtain ⟨z, rfl⟩ := toSurfaceHomology_surjective Γ ξ
  simp only [kasteleynQuadRefinement_apply]
  congr 1
  let uB : Γ.B → ZMod 2 := fun b ↦ if gB b = 1 then 0 else 1
  let uW : Γ.W → ZMod 2 := fun w ↦ if gW w = 1 then 0 else 1
  have hbit : ∀ e : Γ.E, (gaugeKasteleynSigning gB gW ε).bit e =
      ε.bit e + (uB (Γ.blackEnd e) + uW (Γ.whiteEnd e)) := fun e ↦
    gaugeKasteleynSigning_bit gB gW ε e
  simp_rw [hbit, mul_add, Finset.sum_add_distrib]
  have hz_cob : (∑ e : Γ.E, z.1 e * (uB (Γ.blackEnd e) + uW (Γ.whiteEnd e))) = 0 := by
    classical
    obtain ⟨hzB, hzW⟩ := (mem_cycleSubmodule_iff Γ).mp z.2
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← sum_fiber_eq_ss Γ.blackEnd (fun e ↦ z.1 e * uB (Γ.blackEnd e)),
      ← sum_fiber_eq_ss Γ.whiteEnd (fun e ↦ z.1 e * uW (Γ.whiteEnd e))]
    have hB : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, z.1 x.1 * uB (Γ.blackEnd x.1)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        calc
          ∑ x : IncidentBlack Γ b, z.1 x.1 * uB (Γ.blackEnd x.1)
            = (∑ x : IncidentBlack Γ b, z.1 x.1) * uB b := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
          _ = 0 := by rw [hzB b, zero_mul]
    have hW : (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, z.1 x.1 * uW (Γ.whiteEnd x.1)) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        calc
          ∑ x : IncidentWhite Γ w, z.1 x.1 * uW (Γ.whiteEnd x.1)
            = (∑ x : IncidentWhite Γ w, z.1 x.1) * uW w := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
          _ = 0 := by rw [hzW w, zero_mul]
    rw [hB, hW, add_zero]
  simp only [mul_add, Finset.sum_add_distrib] at hz_cob
  rw [hz_cob, add_zero]

/-- Twisting a Kasteleyn signing `ε` by a 1-cocycle `c` shifts `kasteleynQuadRefinement` by
`cohomOfCocycle c` via the cohomology torsor action. -/
theorem kasteleynQuadRefinement_twist (R : DimerCover Γ) (c : CocycleSubmodule Γ)
    (ε : KasteleynSigning Γ) :
    kasteleynQuadRefinement R (twistKasteleynSigning c ε) =
      cohomOfCocycle c +ᵥ kasteleynQuadRefinement R ε := by
  refine DFunLike.ext _ _ fun ξ ↦ ?_
  obtain ⟨z, rfl⟩ := toSurfaceHomology_surjective Γ ξ
  rw [QuadraticRefinement.vadd_apply, kasteleynQuadRefinement_apply, kasteleynQuadRefinement_apply,
    cohomOfCocycle_toSurfaceHomology]
  have hbit : ∀ e : Γ.E, (twistKasteleynSigning c ε).bit e = ε.bit e + c.1 e := fun e ↦
    KasteleynSigning.ofBit_bit _ _ e
  simp_rw [hbit, mul_add, Finset.sum_add_distrib]
  ring

private def refSupportSubmodule (R : DimerCover Γ) : Submodule (ZMod 2) (Γ.E → ZMod 2) where
  carrier := {s : Γ.E → ZMod 2 | ∀ e ∉ R.edges, s e = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb e he := by simp [ha e he, hb e he]
  smul_mem' r a ha e he := by simp [ha e he]

private lemma disjoint_cycleSubmodule_refSupport (R : DimerCover Γ) :
    Disjoint (CycleSubmodule Γ) (refSupportSubmodule R) := by
  rw [Submodule.disjoint_def]
  intro z hzC hzS
  obtain ⟨hzB, _⟩ := (mem_cycleSubmodule_iff Γ).mp hzC
  ext e
  by_cases he : e ∈ R.edges
  · let b := Γ.blackEnd e
    have hbe : (R.blackEdge b).1 = e := (R.eq_blackEdge_of_mem he rfl).symm
    have hsum := hzB b
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (R.blackEdge b))] at hsum
    have hrest : (∑ x ∈ Finset.univ.erase (R.blackEdge b), z x.1) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hzS x.1 fun hx_mem ↦ (Finset.mem_erase.mp hx).1
        (Subtype.ext (R.eq_blackEdge_of_mem hx_mem x.2))
    rwa [hrest, add_zero, hbe] at hsum
  · exact hzS e he

/-- **Gauge-fixed realization theorem**: for any reference matching `R : DimerCover Γ`, prescribed
signs `refSign : Γ.E → ℤˣ` on `R.edges`, and quadratic refinement `η`, there exists a Kasteleyn
signing `ε` realizing `η` whose signs on `R.edges` agree with `refSign`. -/
theorem exists_kasteleynSigning_of_ref (R : DimerCover Γ) (refSign : Γ.E → ℤˣ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    ∃ ε : KasteleynSigning Γ,
      kasteleynQuadRefinement R ε = η ∧ ∀ e ∈ R.edges, ε.sign e = refSign e := by
  classical
  let φ : CycleSubmodule Γ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ η (toSurfaceHomology Γ z) + invQuadForm R.ciliation z
      map_add' := fun u v ↦ by
        rw [map_add, η.map_add, invQuadForm_add, surfaceIntersectionForm_toSurfaceHomology]
        have hself := CharTwo.add_self_eq_zero (cycleIntersectionForm Γ u v)
        calc
          η (toSurfaceHomology Γ u) + η (toSurfaceHomology Γ v) + cycleIntersectionForm Γ u v +
              (invQuadForm R.ciliation u + invQuadForm R.ciliation v +
                cycleIntersectionForm Γ u v)
            = (η (toSurfaceHomology Γ u) + invQuadForm R.ciliation u) +
                (η (toSurfaceHomology Γ v) + invQuadForm R.ciliation v) +
                (cycleIntersectionForm Γ u v + cycleIntersectionForm Γ u v) := by ring
          _ = _ := by rw [hself, add_zero]
      map_smul' := fun c z ↦ by
        rcases zmod2_eq_zero_or_one_ss c with rfl | rfl
        · have h0 : invQuadForm R.ciliation 0 = 0 := by
            have h := invQuadForm_add R.ciliation 0 0
            simp only [add_zero, LinearMap.map_zero₂] at h
            rcases zmod2_eq_zero_or_one_ss (invQuadForm R.ciliation 0) with hq | hq
            · exact hq
            · exact absurd (hq ▸ h) (by decide)
          simp [h0]
        · simp }
  let rBit : Γ.E → ZMod 2 := fun e ↦ if refSign e = 1 then 0 else 1
  let ψ : refSupportSubmodule R →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun s ↦ ∑ e : Γ.E, s.1 e * rBit e
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  let comb : (CycleSubmodule Γ × refSupportSubmodule R) →ₗ[ZMod 2] (Γ.E → ZMod 2) :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  have hcomb_inj : Function.Injective comb := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have hp0 : p.1.1 + p.2.1 = 0 := hp
    have hmem : p.1.1 = p.2.1 := funext fun e ↦ CharTwo.add_eq_zero.mp (congrFun hp0 e)
    have hbot : p.1.1 ∈ CycleSubmodule Γ ⊓ refSupportSubmodule R :=
      ⟨p.1.2, hmem ▸ p.2.2⟩
    rw [(disjoint_cycleSubmodule_refSupport R).eq_bot, Submodule.mem_bot] at hbot
    ext1
    · exact Subtype.ext hbot
    · exact Subtype.ext (hmem.symm.trans hbot)
  let eqv := LinearEquiv.ofInjective comb hcomb_inj
  let fSup : LinearMap.range comb →ₗ[ZMod 2] ZMod 2 :=
    (φ.comp (LinearMap.fst (ZMod 2) (CycleSubmodule Γ) (refSupportSubmodule R)) +
      ψ.comp (LinearMap.snd (ZMod 2) (CycleSubmodule Γ) (refSupportSubmodule R))).comp
      eqv.symm.toLinearMap
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend fSup
  let b : Γ.E → ZMod 2 := fun e ↦ Φ (Pi.single e (1 : ZMod 2))
  have hΦ_eval : ∀ u : Γ.E → ZMod 2, Φ u = ∑ e : Γ.E, u e * b e := fun u ↦ by
    have hu : u = ∑ e : Γ.E, u e • Pi.single e (1 : ZMod 2) := by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hΦ_cycle : ∀ z : CycleSubmodule Γ, Φ z.1 = φ z := fun z ↦ by
    have hz : (⟨z.1, ⟨(z, 0), by simp [comb]⟩⟩ : LinearMap.range comb) = eqv (z, 0) :=
      Subtype.ext (by simp [eqv, comb])
    have h1 := LinearMap.congr_fun hΦ ⟨z.1, ⟨(z, 0), by simp [comb]⟩⟩
    change Φ z.1 = fSup ⟨z.1, ⟨(z, 0), by simp [comb]⟩⟩ at h1
    rw [hz] at h1
    simpa [fSup, eqv] using h1
  have hΦ_ref : ∀ {e : Γ.E} (he : e ∈ R.edges), b e = rBit e := fun {e} he ↦ by
    let s : refSupportSubmodule R := ⟨Pi.single e (1 : ZMod 2), fun e' he' ↦ by
      rw [Pi.single_apply]; split_ifs with h <;> [exact absurd (h ▸ he) he'; rfl]⟩
    have hs : (⟨s.1, ⟨(0, s), by simp [comb]⟩⟩ : LinearMap.range comb) = eqv (0, s) :=
      Subtype.ext (by simp [eqv, comb])
    have h1 := LinearMap.congr_fun hΦ ⟨s.1, ⟨(0, s), by simp [comb]⟩⟩
    change Φ s.1 = fSup ⟨s.1, ⟨(0, s), by simp [comb]⟩⟩ at h1
    rw [hs] at h1
    simpa [b, fSup, eqv, ψ, s, Pi.single_apply] using h1
  have hb_face : ∀ f : Γ.Face, ∑ e : Γ.E, faceBoundary Γ f e * b e =
      (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2) := fun f ↦ by
    have h1 := hΦ_cycle (faceBoundaryCycle Γ f)
    rw [hΦ_eval, coe_faceBoundaryCycle] at h1
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, toSurfaceHomology_faceBoundaryCycle, η.map_zero,
      zero_add, invQuadForm_ciliation_faceBoundary] at h1
    exact h1
  let ε := KasteleynSigning.ofBit b hb_face
  refine ⟨ε, ?_, fun e he ↦ ?_⟩
  · refine DFunLike.ext _ _ fun ξ ↦ ?_
    obtain ⟨z, rfl⟩ := toSurfaceHomology_surjective Γ ξ
    rw [kasteleynQuadRefinement_apply]
    dsimp only [ε]
    simp_rw [KasteleynSigning.ofBit_bit b hb_face]
    rw [← hΦ_eval z.1, hΦ_cycle z]
    change invQuadForm R.ciliation z + (η (toSurfaceHomology Γ z) + invQuadForm R.ciliation z) = _
    rw [add_comm (η _), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [KasteleynSigning.ofBit_sign, hΦ_ref he]
    exact (units_int_eq_neg_one_pow (refSign e)).symm

/-- Every quadratic refinement `η` on `SurfaceHomologyZ2 Γ` lifts to a Kasteleyn signing equal to
`+1` on every edge of the reference dimer cover `R`. -/
theorem exists_kasteleynSigning_ref_one (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    ∃ ε : KasteleynSigning Γ, kasteleynQuadRefinement R ε = η ∧ ∀ e ∈ R.edges, ε.sign e = 1 :=
  exists_kasteleynSigning_of_ref R (fun _ ↦ 1) η

/-- `kasteleynQuadRefinement R` is surjective onto all spin structures
`QuadraticRefinement (surfaceIntersectionForm Γ)`. -/
theorem kasteleynQuadRefinement_surjective (R : DimerCover Γ) :
    Function.Surjective (kasteleynQuadRefinement R) := fun η ↦
  let ⟨ε, hε, _⟩ := exists_kasteleynSigning_ref_one R η
  ⟨ε, hε⟩

/-- Every bipartite ribbon graph admitting a dimer cover `R` admits at least one Kasteleyn
signing. -/
theorem exists_kasteleynSigning_of_dimerCover (R : DimerCover Γ) :
    Nonempty (KasteleynSigning Γ) := by
  obtain ⟨η⟩ := QuadraticRefinement.exists_quadraticRefinement (surfaceIntersectionForm_isAlt Γ)
  obtain ⟨ε, _, _⟩ := exists_kasteleynSigning_ref_one R η
  exact ⟨ε⟩

/-- Two Kasteleyn signings induce the same quadratic refinement `kasteleynQuadRefinement R` if and
only if they differ by a vertex gauge transformation `(gB, gW)`. -/
theorem kasteleynQuadRefinement_eq_iff_gauge (R : DimerCover Γ) (ε₁ ε₂ : KasteleynSigning Γ) :
    kasteleynQuadRefinement R ε₁ = kasteleynQuadRefinement R ε₂ ↔
      ∃ (gB : Γ.B → ℤˣ) (gW : Γ.W → ℤˣ), ε₂ = gaugeKasteleynSigning gB gW ε₁ := by
  constructor
  · intro h
    let d : Γ.E → ZMod 2 := fun e ↦ ε₁.bit e + ε₂.bit e
    let f : (Γ.E → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u ↦ ∑ e : Γ.E, u e * d e
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
    have hf_ker : LinearMap.ker (chainBoundary1 Γ) ≤ LinearMap.ker f := by
      intro z hz
      have hzC : z ∈ CycleSubmodule Γ := (cycleSubmodule_def Γ).symm ▸ hz
      have h12 := DFunLike.congr_fun h (toSurfaceHomology Γ ⟨z, hzC⟩)
      simp only [kasteleynQuadRefinement_apply] at h12
      change ∑ e : Γ.E, z e * d e = 0
      simp only [d, mul_add, Finset.sum_add_distrib]
      exact CharTwo.add_eq_zero.mpr (add_left_cancel h12)
    let fQuot : (Γ.E → ZMod 2) ⧸ LinearMap.ker (chainBoundary1 Γ) →ₗ[ZMod 2] ZMod 2 :=
      Submodule.liftQ _ f hf_ker
    let fRange : LinearMap.range (chainBoundary1 Γ) →ₗ[ZMod 2] ZMod 2 :=
      fQuot.comp (chainBoundary1 Γ).quotKerEquivRange.symm.toLinearMap
    obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend fRange
    let gB : Γ.B → ℤˣ := fun b ↦ (-1 : ℤˣ) ^ (Φ (Pi.single b 1, 0)).val
    let gW : Γ.W → ℤˣ := fun w ↦ (-1 : ℤˣ) ^ (Φ (0, Pi.single w 1)).val
    refine ⟨gB, gW, KasteleynSigning.ext (funext fun e ↦ ?_)⟩
    have he_eq : d e = Φ (Pi.single (Γ.blackEnd e) 1, 0) + Φ (0, Pi.single (Γ.whiteEnd e) 1) := by
      let u_e : Γ.E → ZMod 2 := Pi.single e (1 : ZMod 2)
      have hbd : chainBoundary1 Γ u_e =
          (Pi.single (Γ.blackEnd e) (1 : ZMod 2), Pi.single (Γ.whiteEnd e) (1 : ZMod 2)) := by
        ext x
        · rw [chainBoundary1_fst_apply]
          have h1 : ∀ y : IncidentBlack Γ x, u_e y.1 = if y.1 = e then (1 : ZMod 2) else 0 :=
            fun y ↦ by simp only [u_e, Pi.single_apply, eq_comm]
          simp_rw [h1]
          by_cases hx : Γ.blackEnd e = x
          · subst hx
            rw [Finset.sum_eq_single (⟨e, rfl⟩ : IncidentBlack Γ (Γ.blackEnd e))]
            · simp
            · rintro ⟨e', he'⟩ _ hne
              have hne' : e' ≠ e := fun h' ↦ hne (Subtype.ext h')
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · have h0 : (∑ y : IncidentBlack Γ x, if y.1 = e then (1 : ZMod 2) else 0) = 0 :=
              Finset.sum_eq_zero fun y _ ↦ by
                have hy : y.1 ≠ e := fun h' ↦ hx (h' ▸ y.2)
                simp [hy]
            rw [h0, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx]
        · rw [chainBoundary1_snd_apply]
          have h1 : ∀ y : IncidentWhite Γ x, u_e y.1 = if y.1 = e then (1 : ZMod 2) else 0 :=
            fun y ↦ by simp only [u_e, Pi.single_apply, eq_comm]
          simp_rw [h1]
          by_cases hx : Γ.whiteEnd e = x
          · subst hx
            rw [Finset.sum_eq_single (⟨e, rfl⟩ : IncidentWhite Γ (Γ.whiteEnd e))]
            · simp
            · rintro ⟨e', he'⟩ _ hne
              have hne' : e' ≠ e := fun h' ↦ hne (Subtype.ext h')
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · have h0 : (∑ y : IncidentWhite Γ x, if y.1 = e then (1 : ZMod 2) else 0) = 0 :=
              Finset.sum_eq_zero fun y _ ↦ by
                have hy : y.1 ≠ e := fun h' ↦ hx (h' ▸ y.2)
                simp [hy]
            rw [h0, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx]
      have hq : fQuot ((LinearMap.ker (chainBoundary1 Γ)).mkQ u_e) = d e := by
        change ∑ e' : Γ.E, u_e e' * d e' = d e
        simp [u_e, Pi.single_apply]
      have hrange : Φ (chainBoundary1 Γ u_e) =
          fQuot ((LinearMap.ker (chainBoundary1 Γ)).mkQ u_e) := by
        have h1 := LinearMap.congr_fun hΦ ⟨chainBoundary1 Γ u_e, ⟨u_e, rfl⟩⟩
        change Φ (chainBoundary1 Γ u_e) = fRange ⟨chainBoundary1 Γ u_e, ⟨u_e, rfl⟩⟩ at h1
        have hinv : (chainBoundary1 Γ).quotKerEquivRange.symm
            ⟨chainBoundary1 Γ u_e, ⟨u_e, rfl⟩⟩ =
            (LinearMap.ker (chainBoundary1 Γ)).mkQ u_e :=
          (chainBoundary1 Γ).quotKerEquivRange.symm_apply_eq.mpr rfl
        rw [h1]
        change fQuot ((chainBoundary1 Γ).quotKerEquivRange.symm _) = _
        rw [hinv]
      have hsplit : (Pi.single (Γ.blackEnd e) (1 : ZMod 2), Pi.single (Γ.whiteEnd e) (1 : ZMod 2)) =
          ((Pi.single (Γ.blackEnd e) (1 : ZMod 2), 0) : (Γ.B → ZMod 2) × (Γ.W → ZMod 2)) +
            (0, Pi.single (Γ.whiteEnd e) (1 : ZMod 2)) := by
        ext <;> simp
      rw [hbd, hsplit, map_add, hq] at hrange
      exact hrange.symm
    rw [gaugeKasteleynSigning_sign]
    have hsign : ε₂.sign e = (-1 : ℤˣ) ^ (ε₁.bit e + d e).val := by
      have hd : ε₁.bit e + d e = ε₂.bit e := by
        dsimp only [d]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [hd, ε₂.sign_eq_neg_one_pow_bit]
    rw [hsign, he_eq, neg_one_pow_zmod2_val_add, neg_one_pow_zmod2_val_add,
      ← ε₁.sign_eq_neg_one_pow_bit]
    change ε₁.sign e * (gB (Γ.blackEnd e) * gW (Γ.whiteEnd e)) = _
    rw [mul_left_comm, mul_assoc]
  · rintro ⟨gB, gW, rfl⟩
    exact (kasteleynQuadRefinement_gauge R gB gW ε₁).symm

end QuadRefinement

/-! ### 4. Appendix B: Surface Spin Count, Pairing Inverse, Arf Invariant, and Torus Check -/

section SurfaceSpinTheory

/-- On any connected bipartite ribbon graph `Γ`, the number of quadratic refinements of
`surfaceIntersectionForm Γ` equals `2 ^ (2 * Γ.genus)`. -/
theorem card_surfaceSpinStructure {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    Fintype.card (QuadraticRefinement (surfaceIntersectionForm Γ)) = 2 ^ (2 * Γ.genus) :=
  QuadraticRefinement.card_eq_two_pow_two_mul (surfaceIntersectionForm_isAlt Γ) Γ.genus
    (finrank_surfaceHomologyZ2 hΓ)

/-- Row orthogonality of `spinPairingMatrix R (surfaceIntersectionForm_nondegenerate hΓ) η₀`. -/
theorem surfaceSpinPairingMatrix_row_orthogonal (R : Type*) [CommRing R]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected)
    (η₀ : QuadraticRefinement (surfaceIntersectionForm Γ))
    {η η' : QuadraticRefinement (surfaceIntersectionForm Γ)} (hne : η ≠ η') :
    ∑ ξ : QuadraticRefinement (surfaceIntersectionForm Γ),
      spinPairingMatrix R (surfaceIntersectionForm_nondegenerate hΓ) η₀ η ξ *
        spinPairingMatrix R (surfaceIntersectionForm_nondegenerate hΓ) η₀ η' ξ = 0 :=
  spinPairingMatrix_row_orthogonal R (surfaceIntersectionForm_nondegenerate hΓ) η₀ hne

/-- Explicit inverse of `spinPairingMatrix` on `SurfaceHomologyZ2 Γ`:
`(A⁻¹)_{ξ, η} = (2^(2g))⁻¹ * (-1)^{q_η(ξ)}`. -/
theorem surfaceSpinPairingMatrix_inv_apply (R : Type*) [CommRing R]
    {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) (h2 : IsUnit (2 : R))
    (η₀ ξ η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    (spinPairingMatrix R (surfaceIntersectionForm_nondegenerate hΓ) η₀)⁻¹ ξ η =
      Ring.inverse ((2 : R) ^ (2 * Γ.genus)) *
        (-1 : R) ^ (η (toHomology (surfaceIntersectionForm_nondegenerate hΓ) η₀ ξ)).val := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : (Fintype.card (SurfaceHomologyZ2 Γ) : R) = (2 : R) ^ (2 * Γ.genus) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := SurfaceHomologyZ2 Γ), ZMod.card,
      finrank_surfaceHomologyZ2 hΓ]
    push_cast; rfl
  rw [spinPairingMatrix_inv_apply_commRing R (surfaceIntersectionForm_nondegenerate hΓ) η₀ h2 ξ η,
    hcard]

/-- Over any domain `R` with `[Invertible (2 : R)]`, `arfInvariant R Γ.genus η = 1 ∨ -1` for every
spin quadratic refinement `η` on a connected surface. -/
theorem surfaceArfInvariant_eq_one_or_neg_one (R : Type*) [CommRing R] [IsDomain R]
    [Invertible (2 : R)] {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    arfInvariant R Γ.genus η = 1 ∨ arfInvariant R Γ.genus η = -1 :=
  arfInvariant_eq_one_or_neg_one R (surfaceIntersectionForm_isAlt Γ)
    (surfaceIntersectionForm_nondegenerate hΓ) Γ.genus (finrank_surfaceHomologyZ2 hΓ) η

/-- Resolving an intersection between two distinct loops multiplies the product of
`loopSpinSign` values by `-1`. -/
theorem resolving_intersection_loopSpinSign {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (w : ι → ℤ) :
    PoincareHopf.loopSpinSign (w i + w j) *
        ∏ k ∈ (s.erase i).erase j, PoincareHopf.loopSpinSign (w k) =
      -∏ k ∈ s, PoincareHopf.loopSpinSign (w k) :=
  PoincareHopf.prod_loopSpinSign_resolveCrossing s hi hj hij w

end SurfaceSpinTheory

/-! ### 5. Non-Vacuity Instantiation on `torusDessin` (`g = 1`) -/

section TorusInstantiation

private lemma torusDessin_black_unique (b₁ b₂ : BipartiteRibbonGraph.torusDessin.B) :
    b₁ = b₂ := by
  have hc : Fintype.card BipartiteRibbonGraph.torusDessin.B = 1 :=
    BipartiteRibbonGraph.card_B_torusDessin
  exact (Fintype.card_le_one_iff.mp hc.le) b₁ b₂

private lemma torusDessin_white_unique (w₁ w₂ : BipartiteRibbonGraph.torusDessin.W) :
    w₁ = w₂ := by
  have hc : Fintype.card BipartiteRibbonGraph.torusDessin.W = 1 :=
    BipartiteRibbonGraph.card_W_torusDessin
  exact (Fintype.card_le_one_iff.mp hc.le) w₁ w₂

/-- Concrete reference dimer cover on `TauCeti.BipartiteRibbonGraph.torusDessin` consisting of
sheet `0 : Fin 4` connecting the unique black and white vertices. -/
noncomputable def torusRefDimer : DimerCover BipartiteRibbonGraph.torusDessin where
  edges := {(0 : Fin 4)}
  existsUnique_black _b := ⟨(0 : Fin 4),
    ⟨Finset.mem_singleton_self _, torusDessin_black_unique _ _⟩,
    fun _ ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
  existsUnique_white _w := ⟨(0 : Fin 4),
    ⟨Finset.mem_singleton_self _, torusDessin_white_unique _ _⟩,
    fun _ ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩

/-- Concrete Kasteleyn signing on `TauCeti.BipartiteRibbonGraph.torusDessin` assigning `+1` to edge
`0` and `-1` to edges `1, 2, 3`. -/
noncomputable def torusOddSigning : KasteleynSigning BipartiteRibbonGraph.torusDessin where
  sign := ![(1 : ℤˣ), -1, -1, -1]
  face_cond f := by
    have hfp : BipartiteRibbonGraph.torusDessin.facePerm = (finRotate 4 ^ 2)⁻¹ := by
      rw [BipartiteRibbonGraph.facePerm_def]
      rfl
    let toEdge : Fin 4 → BipartiteRibbonGraph.torusDessin.E := fun x ↦ x
    have hrep : ∃ e' : Fin 4, f = Quotient.mk'' (toEdge e') := by
      obtain ⟨e, he⟩ := Quotient.exists_rep f
      exact ⟨e, he.symm⟩
    obtain ⟨e', rfl⟩ := hrep
    have hsame : ∀ a b : Fin 4,
        ((Quotient.mk'' (toEdge a) : BipartiteRibbonGraph.torusDessin.Face) =
            Quotient.mk'' (toEdge b)) ↔
          (a = b ∨ a = (finRotate 4 ^ 2) b) := fun a b ↦ by
      have hq : ((Quotient.mk'' (toEdge a) : BipartiteRibbonGraph.torusDessin.Face) =
          Quotient.mk'' (toEdge b)) ↔
          (BipartiteRibbonGraph.torusDessin.facePerm).SameCycle (toEdge a) (toEdge b) :=
        Quotient.eq''
      have hsc : (BipartiteRibbonGraph.torusDessin.facePerm).SameCycle (toEdge a) (toEdge b) ↔
          ((finRotate 4 ^ 2)⁻¹).SameCycle a b := by
        rw [hfp]; rfl
      rw [hq, hsc, Equiv.Perm.sameCycle_inv]
      fin_cases a <;> fin_cases b <;> decide
    have hset : faceOrbitEdges BipartiteRibbonGraph.torusDessin (Quotient.mk'' (toEdge e')) =
        (Finset.univ.filter fun x : Fin 4 ↦ x = e' ∨ x = (finRotate 4 ^ 2) e') := by
      refine Finset.ext fun (x : Fin 4) ↦ ?_
      change toEdge x ∈
          faceOrbitEdges BipartiteRibbonGraph.torusDessin (Quotient.mk'' (toEdge e')) ↔
        x ∈ Finset.univ.filter fun x : Fin 4 ↦ x = e' ∨ x = (finRotate 4 ^ 2) e'
      rw [mem_faceOrbitEdges_iff, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨Finset.mem_univ _, (hsame x e').mp hx⟩,
        fun hx ↦ (hsame x e').mpr hx.2⟩
    have hcard :
        (faceOrbitEdges BipartiteRibbonGraph.torusDessin (Quotient.mk'' (toEdge e'))).card = 2 := by
      rw [hset]
      fin_cases e' <;> decide
    have hdeg :
        faceDegree BipartiteRibbonGraph.torusDessin (Quotient.mk'' (toEdge e')) % 4 = 0 := by
      rw [faceDegree_def, hcard]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hdeg]; decide), hset]
    change (∏ x ∈ Finset.univ.filter (fun x : Fin 4 ↦ x = e' ∨ x = (finRotate 4 ^ 2) e'),
        ![(1 : ℤˣ), -1, -1, -1] x) *
      (∏ x ∈ Finset.univ.filter (fun x : Fin 4 ↦ x = e' ∨ x = (finRotate 4 ^ 2) e'),
        ![(1 : ℤˣ), -1, -1, -1] ((finRotate 4)⁻¹ x)) = -1
    fin_cases e' <;> decide

/-- Edge set of `torusRefDimer` consists solely of edge `0 : Fin 4`. -/
theorem torusRefDimer_edges :
    torusRefDimer.edges = {(0 : Fin 4)} := by
  rfl

/-- Explicit edge signs of `torusOddSigning` on `Fin 4`. -/
theorem torusOddSigning_sign (e : Fin 4) :
    torusOddSigning.sign e = ![(1 : ℤˣ), -1, -1, -1] e := by
  rfl

/-- Joint verification on `TauCeti.BipartiteRibbonGraph.torusDessin`: connectedness, genus `1`,
dimension `2` of `SurfaceHomologyZ2`, nondegeneracy of `surfaceIntersectionForm`, `4` spin
structures, and nontrivial `kasteleynQuadRefinement torusRefDimer torusOddSigning` with Arf
invariant `±1`. -/
theorem torusDessin_spin_verification :
    BipartiteRibbonGraph.torusDessin.IsConnected ∧
    BipartiteRibbonGraph.torusDessin.genus = 1 ∧
    Module.finrank (ZMod 2) (SurfaceHomologyZ2 BipartiteRibbonGraph.torusDessin) = 2 ∧
    (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin).Nondegenerate ∧
    Fintype.card (QuadraticRefinement (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin)) =
      4 ∧
    (arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus
        (kasteleynQuadRefinement torusRefDimer torusOddSigning) = 1 ∨
      arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus
        (kasteleynQuadRefinement torusRefDimer torusOddSigning) = -1) := by
  refine ⟨BipartiteRibbonGraph.isConnected_torusDessin,
    BipartiteRibbonGraph.genus_torusDessin,
    ?_,
    surfaceIntersectionForm_nondegenerate BipartiteRibbonGraph.isConnected_torusDessin,
    ?_,
    surfaceArfInvariant_eq_one_or_neg_one ℚ BipartiteRibbonGraph.isConnected_torusDessin _⟩
  · rw [finrank_surfaceHomologyZ2 BipartiteRibbonGraph.isConnected_torusDessin,
      BipartiteRibbonGraph.genus_torusDessin]
  · rw [card_surfaceSpinStructure BipartiteRibbonGraph.isConnected_torusDessin,
      BipartiteRibbonGraph.genus_torusDessin]
    decide

end TorusInstantiation

end Papers.arxiv_2408_12066
end
