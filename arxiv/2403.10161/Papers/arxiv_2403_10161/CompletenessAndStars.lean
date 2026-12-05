module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2403_10161.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Basic
import Papers.arxiv_2403_10161.Neighborhoods
import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Generalized Zero-Divisor Graphs: Completeness and Star Graph Characterizations

Formalization of the universal-vertex lemma, completeness characterization, square-zero
star-center lemma, and star-graph characterization from Section 3 of Anita Lande and
Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161v1`), strictly inside `namespace Papers.arxiv_2403_10161`, proved under
standard Lean axioms.

## Main declarations

* Universal vertices:
  `exists_posPow_eq_zero_or_isStarProjection_of_isUniversal_genZeroDivisorGraph`,
  `isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph`
* Completeness: `genZeroDivisorGraph_eq_top_iff`,
  `twoSidedZeroDivisors_eq_nilradical_of_genZeroDivisorGraph_eq_top`,
  `zmod_eight_completeness_witness`
* Square-zero star centers: `star_eq_self_of_eq_starGraph_of_sq_eq_zero`,
  `not_exists_nontrivial_isIdempotentElem_of_eq_starGraph_of_sq_eq_zero`
* Star graph characterization:
  `exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain`,
  `zmod_two_prod_zmod_three_starGraph_witness`

## Source correspondence

* Lemma 3.1:
  `exists_posPow_eq_zero_or_isStarProjection_of_isUniversal_genZeroDivisorGraph`,
  `isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph`.
* Theorem 3.2 (repaired): `genZeroDivisorGraph_eq_top_iff`,
  `twoSidedZeroDivisors_eq_nilradical_of_genZeroDivisorGraph_eq_top`, and the concrete
  $\mathbb{Z}_8$ witness `zmod_eight_completeness_witness`.
* Lemma 3.3 (repaired):
  `star_eq_self_of_eq_starGraph_of_sq_eq_zero`,
  `not_exists_nontrivial_isIdempotentElem_of_eq_starGraph_of_sq_eq_zero`.
* Theorem 3.4:
  `exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain`, and the concrete
  $\mathbb{Z}_2 \times \mathbb{Z}_3$ witness `zmod_two_prod_zmod_three_starGraph_witness`.
-/

public section

namespace Papers.arxiv_2403_10161

open SimpleGraph

/-! ### 0. Graph Isomorphism Helper -/

section Helpers

private lemma starGraph_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : W) : H = starGraph c ↔ G = starGraph (e.symm c) := by
  constructor
  · intro h
    ext u v
    have hm : (starGraph c).Adj (e u) (e v) ↔ G.Adj u v := h ▸ e.map_adj_iff
    rw [← hm, starGraph_adj, starGraph_adj]
    exact and_congr (not_congr e.injective.eq_iff)
      (or_congr (RelIso.eq_symm_apply e).symm (RelIso.eq_symm_apply e).symm)
  · intro h
    ext u v
    have hm : (starGraph (e.symm c)).Adj (e.symm u) (e.symm v) ↔ H.Adj u v :=
      h ▸ e.symm.map_adj_iff
    rw [← hm, starGraph_adj, starGraph_adj]
    exact and_congr (not_congr e.symm.injective.eq_iff)
      (or_congr e.symm.injective.eq_iff e.symm.injective.eq_iff)

end Helpers

/-! ### 1. Universal Vertices -/

section UniversalVertices

/-- Every universal vertex `a` of $\Gamma'(R)$ in a non-unital $*$-ring satisfies either
`posPow a.1 n = 0` for some `n : ℕ+`, or `IsStarProjection a.1`. -/
theorem exists_posPow_eq_zero_or_isStarProjection_of_isUniversal_genZeroDivisorGraph
    {R : Type*} [NonUnitalRing R] [StarRing R] {a : nonZeroTwoSidedZeroDivisors R}
    (ha : (genZeroDivisorGraph R).IsUniversal a) :
    (∃ n : ℕ+, posPow a.1 n = 0) ∨ IsStarProjection a.1 := by
  by_cases hpow : ∃ n : ℕ+, posPow a.1 n = 0
  · exact Or.inl hpow
  · have hsa : star a.1 = a.1 := by
      by_contra hne
      let va : nonZeroTwoSidedZeroDivisors R :=
        ⟨star a.1, star_mem_nonZeroTwoSidedZeroDivisors_iff.mpr a.2⟩
      have hadj := ha (w := va) (fun h ↦ hne (congrArg Subtype.val h).symm)
      rw [genZeroDivisorGraph_adj] at hadj
      obtain ⟨n, hn | hn⟩ := hadj.2
      · exact hpow ⟨n + 1, by rw [posPow_succ]; simpa [va] using hn⟩
      · exact hpow ⟨n + 1, star_eq_zero.mp (by rw [star_posPow, posPow_succ]; exact hn)⟩
    have hsq : a.1 * a.1 = a.1 := by
      by_contra hne
      have ha2_ne : posPow a.1 2 ≠ 0 := fun h ↦ hpow ⟨2, h⟩
      let va2 : nonZeroTwoSidedZeroDivisors R :=
        ⟨posPow a.1 2, posPow_mem_nonZeroTwoSidedZeroDivisors a.2 ha2_ne⟩
      have hne_v : a ≠ va2 := fun h ↦ hne (by
        have := congrArg Subtype.val h
        simpa [va2, show (2 : ℕ+) = 1 + 1 from rfl, posPow_succ, posPow_one] using this.symm)
      have hadj := ha hne_v
      rw [genZeroDivisorGraph_adj] at hadj
      obtain ⟨n, hn | hn⟩ := hadj.2
      · refine hpow ⟨n + 2, ?_⟩
        rw [posPow_add, star_posPow, hsa] at *
        exact hn
      · refine hpow ⟨2 * n + 1, ?_⟩
        change posPow (posPow a.1 2) n * star a.1 = 0 at hn
        rw [posPow_mul, hsa, ← posPow_one a.1, posPow_add, posPow_one] at *
        simpa using hn
    exact Or.inr ⟨hsq, hsa⟩

/-- In a unital $*$-ring `R`, any universal vertex `a` of $\Gamma'(R)$ is either nilpotent or a
projection orthogonal to all other nontrivial projections in `R`. -/
theorem isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph
    {R : Type*} [Ring R] [StarRing R] {a : nonZeroTwoSidedZeroDivisors R}
    (ha : (genZeroDivisorGraph R).IsUniversal a) :
    IsNilpotent a.1 ∨
      (IsStarProjection a.1 ∧
        ∀ f : R, IsStarProjection f → f ≠ 0 → f ≠ 1 → f ≠ a.1 →
          a.1 * f = 0 ∧ f * a.1 = 0) := by
  rcases exists_posPow_eq_zero_or_isStarProjection_of_isUniversal_genZeroDivisorGraph ha with
    ⟨n, hn⟩ | haproj
  · exact Or.inl ⟨n.val, by rwa [← posPow_eq_pow]⟩
  · refine Or.inr ⟨haproj, fun f hf hf0 hf1 hfa ↦ ?_⟩
    let vf : nonZeroTwoSidedZeroDivisors R :=
      ⟨f, isStarProjection_mem_nonZeroTwoSidedZeroDivisors hf hf0 hf1⟩
    have hne : a ≠ vf := fun h ↦ hfa (congrArg Subtype.val h).symm
    exact (genZeroDivisorGraph_adj_projection_projection_iff haproj hf).mp (ha hne)

end UniversalVertices

/-! ### 2. Completeness Characterization -/

section Completeness

open scoped Papers.arxiv_2403_10161.ZModStar

private lemma starRingEquivZModTwo_of_eq_zero_or_one {A : Type*} [Ring A] [StarRing A]
    [Nontrivial A] (h : ∀ x : A, x = 0 ∨ x = 1) : Nonempty (A ≃⋆+* ZMod 2) := by
  classical
  let toFun : A → ZMod 2 := fun x ↦ if x = 0 then 0 else 1
  let invFun : ZMod 2 → A := fun z ↦ if z = 0 then 0 else 1
  have h11 : (1 : A) + 1 = 0 := by
    rcases h (1 + 1) with h0 | h1
    · exact h0
    · exfalso; exact one_ne_zero (add_left_cancel (h1.trans (add_zero 1).symm))
  refine ⟨{
    toFun := toFun, invFun := invFun
    left_inv := fun x ↦ by
      rcases h x with rfl | rfl <;> simp [toFun, invFun, one_ne_zero]
    right_inv := fun z ↦ by
      rcases z with ⟨_ | _ | _, hz⟩
      · change (if (if (0 : ZMod 2) = 0 then (0 : A) else 1) = 0 then (0 : ZMod 2) else 1) = 0
        simp only [↓reduceIte]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have h10A : (1 : A) ≠ 0 := one_ne_zero
        change (if (if (1 : ZMod 2) = 0 then (0 : A) else 1) = 0 then (0 : ZMod 2) else 1) = 1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h10A)]
      · exact absurd hz (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
    map_mul' := fun x y ↦ by
      rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [toFun, one_ne_zero]
    map_add' := fun x y ↦ by
      rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
      · simp [toFun]
      · simp [toFun, one_ne_zero]
      · simp [toFun, one_ne_zero]
      · simp only [toFun, h11, ↓reduceIte, one_ne_zero]; decide
    map_star' := fun x ↦ by
      rcases h x with rfl | rfl <;> simp [toFun, one_ne_zero, star_trivial] }⟩

private lemma corner_equiv_zmod_two_of_genZeroDivisorGraph_eq_top
    {R : Type*} [Ring R] [StarRing R]
    (hcomp : genZeroDivisorGraph R = ⊤) {e : nonZeroTwoSidedZeroDivisors R}
    (he : IsStarProjection e.1) (henil : ¬ IsNilpotent e.1) :
    let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
    Nonempty (he.isIdempotentElem.Corner ≃⋆+* ZMod 2) := by
  let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
  have he1 : e.1 ≠ 1 := fun h1 ↦
    not_isUnit_of_mem_twoSidedZeroDivisors e.2.2 (h1 ▸ isUnit_one)
  have h1e0 : 1 - e.1 ≠ 0 := sub_ne_zero.mpr he1.symm
  have : Nontrivial he.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ e.2.1 (congrArg Subtype.val h)⟩⟩
  have huniv_e : (genZeroDivisorGraph R).IsUniversal e := hcomp ▸ fun _ h ↦ h
  have horth_e :=
    (isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph huniv_e).resolve_left
      henil |>.2
  have h_all : ∀ x : he.isIdempotentElem.Corner, x = 0 ∨ x = 1 := by
    intro x
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hx1 : x = 1
      · exact Or.inr hx1
      · exfalso
        have hx_ne0 : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
        have hx_ne_e : x.1 ≠ e.1 := fun h ↦ hx1 (Subtype.ext h)
        have hmul_1e : x.1 * (1 - e.1) = 0 := by
          calc x.1 * (1 - e.1) = (x.1 * e.1) * (1 - e.1) := by
                rw [he.isIdempotentElem.corner_val_mul]
            _ = x.1 * (e.1 * (1 - e.1)) := mul_assoc _ _ _
            _ = 0 := by rw [he.mul_one_sub_self, mul_zero]
        have hx_univ : (genZeroDivisorGraph R).IsUniversal
            ⟨x.1, hx_ne0, 1 - e.1, h1e0, Or.inl hmul_1e⟩ := hcomp ▸ fun _ h ↦ h
        have hy_ne0 : e.1 - x.1 ≠ 0 := sub_ne_zero.mpr hx_ne_e.symm
        have hmul_y : (e.1 - x.1) * (1 - e.1) = 0 := by
          rw [sub_mul, he.mul_one_sub_self, hmul_1e, sub_zero]
        have hy_univ : (genZeroDivisorGraph R).IsUniversal
            ⟨e.1 - x.1, hy_ne0, 1 - e.1, h1e0, Or.inl hmul_y⟩ := hcomp ▸ fun _ h ↦ h
        have hx_nil : IsNilpotent x.1 := by
          rcases isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph hx_univ with
            hn | ⟨hpx, _⟩
          · exact hn
          · exfalso
            have hne1 : x.1 ≠ 1 := fun h ↦ he1 (by
              have h2 : e.1 * x.1 = e.1 * 1 := congrArg (e.1 * ·) h
              rw [he.isIdempotentElem.mul_corner_val, mul_one] at h2
              exact h2.symm.trans h)
            exact hx_ne0 ((he.isIdempotentElem.mul_corner_val x).symm.trans
              (horth_e x.1 hpx hx_ne0 hne1 hx_ne_e).1)
        have hy_nil : IsNilpotent (e.1 - x.1) := by
          rcases isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph hy_univ with
            hn | ⟨hpy, _⟩
          · exact hn
          · exfalso
            have h2 : e.1 * (e.1 - x.1) = e.1 - x.1 := by
              rw [mul_sub, he.isIdempotentElem.eq, he.isIdempotentElem.mul_corner_val]
            have hy_ne1 : e.1 - x.1 ≠ 1 := fun h1 ↦ he1 (by rwa [h1, mul_one] at h2)
            have hy_ne_e : e.1 - x.1 ≠ e.1 := fun h ↦ hx_ne0 (sub_eq_self.mp h)
            exact hy_ne0 (h2.symm.trans (horth_e (e.1 - x.1) hpy hy_ne0 hy_ne1 hy_ne_e).1)
        have hcomm : Commute x.1 (e.1 - x.1) := by
          change x.1 * (e.1 - x.1) = (e.1 - x.1) * x.1
          rw [mul_sub, sub_mul, he.isIdempotentElem.corner_val_mul,
            he.isIdempotentElem.mul_corner_val]
        exact henil (by
          rw [show e.1 = x.1 + (e.1 - x.1) by abel]
          exact hcomm.isNilpotent_add hx_nil hy_nil)
  exact starRingEquivZModTwo_of_eq_zero_or_one h_all

private lemma mem_nonZeroTwoSidedZeroDivisors_zmod2_prod_iff {a b : ZMod 2} :
    (a, b) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2) ↔
      (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  constructor
  · intro hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab.1
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; obtain ⟨_, ⟨w₁, w₂⟩, hw0, hw | hw⟩ := hab
      · revert hw; fin_cases w₁ <;> fin_cases w₂ <;> first | exact fun _ ↦ hw0 rfl | decide
      · revert hw; fin_cases w₁ <;> fin_cases w₂ <;> first | exact fun _ ↦ hw0 rfl | decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, (0, 1), by decide, Or.inl (by decide)⟩
    · exact ⟨by decide, (1, 0), by decide, Or.inl (by decide)⟩

/-- **Completeness characterization** (repaired): For an abelian unital $*$-ring `R`,
$\Gamma'(R)$ is complete iff either $R \simeq_{\star} \mathbb{Z}_2 \times \mathbb{Z}_2$ (with
trivial involution) or every element of $Z^*(R)$ is nilpotent. -/
theorem genZeroDivisorGraph_eq_top_iff
    {R : Type*} [Ring R] [StarRing R] [Ring.IsIdempotentCentral R] :
    genZeroDivisorGraph R = ⊤ ↔
      Nonempty (R ≃⋆+* ZMod 2 × ZMod 2) ∨
        ∀ x ∈ nonZeroTwoSidedZeroDivisors R, IsNilpotent x := by
  constructor
  · intro hcomp
    by_cases hnil : ∀ x ∈ nonZeroTwoSidedZeroDivisors R, IsNilpotent x
    · exact Or.inr hnil
    · left
      push Not at hnil
      obtain ⟨a, ha_mem, ha_nil⟩ := hnil
      let va : nonZeroTwoSidedZeroDivisors R := ⟨a, ha_mem⟩
      have huniv : (genZeroDivisorGraph R).IsUniversal va := hcomp ▸ fun _ h ↦ h
      have hproj : IsStarProjection a :=
        (isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph huniv).resolve_left
          ha_nil |>.1
      have hca : a ∈ Subring.center R :=
        Ring.IsIdempotentCentral.mem_subring_center hproj.isIdempotentElem
      have ha1 : a ≠ 1 := fun h1 ↦
        not_isUnit_of_mem_twoSidedZeroDivisors ha_mem.2 (h1 ▸ isUnit_one)
      have h1a0 : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
      have h1a_mem : 1 - a ∈ nonZeroTwoSidedZeroDivisors R :=
        isStarProjection_mem_nonZeroTwoSidedZeroDivisors hproj.one_sub h1a0
          (fun h ↦ ha_mem.1 (by have h2 := congrArg (1 - ·) h; simpa using h2))
      have h1a_nil : ¬ IsNilpotent (1 - a) := by
        rintro ⟨n, hn⟩
        rcases n with _ | n
        · rw [pow_zero] at hn
          exact h1a0 (subsingleton_of_zero_eq_one hn.symm |>.elim _ _)
        · rw [hproj.one_sub.pow_succ_eq] at hn; exact h1a0 hn
      let _ : StarRing hproj.isIdempotentElem.Corner := cornerStarRing hproj
      let _ : StarRing hproj.one_sub.isIdempotentElem.Corner := cornerStarRing hproj.one_sub
      obtain ⟨eA⟩ := corner_equiv_zmod_two_of_genZeroDivisorGraph_eq_top hcomp (e := va)
        hproj ha_nil
      obtain ⟨eB⟩ := corner_equiv_zmod_two_of_genZeroDivisorGraph_eq_top hcomp
        (e := ⟨1 - a, h1a_mem⟩) hproj.one_sub h1a_nil
      let φProd :
          hproj.isIdempotentElem.Corner × hproj.one_sub.isIdempotentElem.Corner ≃⋆+*
            ZMod 2 × ZMod 2 :=
        { toFun := fun p ↦ (eA p.1, eB p.2)
          invFun := fun q ↦ (eA.symm q.1, eB.symm q.2)
          left_inv := fun p ↦ Prod.ext (eA.symm_apply_apply _) (eB.symm_apply_apply _)
          right_inv := fun q ↦ Prod.ext (eA.apply_symm_apply _) (eB.apply_symm_apply _)
          map_mul' := fun _ _ ↦ Prod.ext (map_mul eA _ _) (map_mul eB _ _)
          map_add' := fun _ _ ↦ Prod.ext (map_add eA _ _) (map_add eB _ _)
          map_star' := fun _ ↦ Prod.ext (map_star eA _) (map_star eB _) }
      exact ⟨(cornerProdStarRingEquiv hproj hca).trans φProd⟩
  · rintro (he | hnil)
    · obtain ⟨e⟩ := he
      have htop2 : genZeroDivisorGraph (ZMod 2 × ZMod 2) = ⊤ := by
        ext ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩
        simp only [top_adj, ne_eq]
        refine ⟨fun hadj h ↦ hadj.ne h, fun huv ↦ ?_⟩
        rw [genZeroDivisorGraph_adj_iff_val_ne]
        refine ⟨Subtype.ext_iff.not.mp huv, 1, Or.inl ?_⟩
        rw [posPow_one]
        rcases mem_nonZeroTwoSidedZeroDivisors_zmod2_prod_iff.mp hu with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases mem_nonZeroTwoSidedZeroDivisors_zmod2_prod_iff.mp hv with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl huv
        · exact Prod.ext (by change (1 : ZMod 2) * star 0 = 0; decide)
            (by change (0 : ZMod 2) * star 1 = 0; decide)
        · exact Prod.ext (by change (0 : ZMod 2) * star 1 = 0; decide)
            (by change (1 : ZMod 2) * star 0 = 0; decide)
        · exact absurd rfl huv
      let φ := genZeroDivisorGraphIso e
      ext u v
      have hmap := φ.map_adj_iff (v := u) (w := v)
      simp only [htop2, top_adj, ne_eq, φ.injective.eq_iff] at hmap
      rw [top_adj, ne_eq]
      exact hmap.symm
    · ext u v
      simp only [top_adj, ne_eq]
      exact ⟨fun hadj ↦ hadj.ne,
        fun huv ↦ IsNilpotent.isUniversal_genZeroDivisorGraph (hnil u.1 u.2) huv⟩

/-- **Completeness ideal corollary**: For a commutative $*$-ring `R` with $\Gamma'(R) = \top$ and
at least 3 vertices, $Z(R) = \sqrt{0}$ (`nilradical R`), and `Z(R)` is closed under `star` (a
$*$-ideal). -/
theorem twoSidedZeroDivisors_eq_nilradical_of_genZeroDivisorGraph_eq_top
    {R : Type*} [CommRing R] [StarRing R]
    (hcomp : genZeroDivisorGraph R = ⊤)
    (hcard : 3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors R)) :
    twoSidedZeroDivisors R = (nilradical R : Set R) ∧
      ∀ x ∈ twoSidedZeroDivisors R, star x ∈ twoSidedZeroDivisors R := by
  classical
  have hnil : ∀ x ∈ nonZeroTwoSidedZeroDivisors R, IsNilpotent x := by
    rcases genZeroDivisorGraph_eq_top_iff.mp hcomp with he | h
    · obtain ⟨e⟩ := he
      exfalso
      let φ := genZeroDivisorGraphIso e
      have hcard_eq : ENat.card (nonZeroTwoSidedZeroDivisors R) =
          ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2)) :=
        ENat.card_congr φ.toEquiv
      let s : Set (ZMod 2 × ZMod 2) := {(1, 0), (0, 1)}
      have hsub : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2) ⊆ s := by
        rintro ⟨a, b⟩ hab
        rcases mem_nonZeroTwoSidedZeroDivisors_zmod2_prod_iff.mp hab with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
      have hle2 : ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2)) ≤ 2 := by
        calc ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 2))
            ≤ ENat.card s := Set.ecard_le_ecard hsub
          _ ≤ 2 := by simp [s]
      rw [hcard_eq] at hcard
      exact absurd (hcard.trans hle2) (by decide)
    · exact h
  have hne : Nonempty (nonZeroTwoSidedZeroDivisors R) :=
    (ENat.one_le_card_iff_nonempty _).mp (le_trans (by decide : (1 : ℕ∞) ≤ 3) hcard)
  have : Nontrivial R := ⟨⟨hne.some.1, 0, hne.some.2.1⟩⟩
  refine ⟨Set.ext fun x ↦ ?_, fun x hx ↦ star_mem_twoSidedZeroDivisors_iff.mpr hx⟩
  simp only [SetLike.mem_coe, mem_nilradical]
  exact ⟨fun hx ↦ if hx0 : x = 0 then hx0 ▸ IsNilpotent.zero else hnil x ⟨hx0, hx⟩,
    fun hx ↦ if hx0 : x = 0 then hx0 ▸ zero_mem_twoSidedZeroDivisors
      else (isNilpotent_mem_nonZeroTwoSidedZeroDivisors hx0 hx).2⟩

/-- Joint non-vacuity witness for completeness: $\mathbb{Z}_8$ with `ZModStar` satisfies
$\Gamma'(\mathbb{Z}_8) = \top$ and $3 \le |Z^*(\mathbb{Z}_8)|$, realizing
$Z(\mathbb{Z}_8) = \sqrt{0}$ as a $*$-ideal. -/
theorem zmod_eight_completeness_witness :
    genZeroDivisorGraph (ZMod 8) = ⊤ ∧
      3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 8)) ∧
      twoSidedZeroDivisors (ZMod 8) = (nilradical (ZMod 8) : Set (ZMod 8)) ∧
      ∀ x ∈ twoSidedZeroDivisors (ZMod 8), star x ∈ twoSidedZeroDivisors (ZMod 8) := by
  have hcomp : genZeroDivisorGraph (ZMod 8) = ⊤ := by
    refine genZeroDivisorGraph_eq_top_iff.mpr (Or.inr fun x hx ↦ ?_)
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 :=
      (by decide :
        ∀ z : ZMod 8, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7) x
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx.1
    · exfalso; exact not_isUnit_of_mem_twoSidedZeroDivisors hx.2 isUnit_one
    · exact ⟨3, by decide⟩
    · exfalso; exact not_isUnit_of_mem_twoSidedZeroDivisors hx.2
        ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    · exact ⟨2, by decide⟩
    · exfalso; exact not_isUnit_of_mem_twoSidedZeroDivisors hx.2
        ⟨⟨5, 5, by decide, by decide⟩, rfl⟩
    · exact ⟨3, by decide⟩
    · exfalso; exact not_isUnit_of_mem_twoSidedZeroDivisors hx.2
        ⟨⟨7, 7, by decide, by decide⟩, rfl⟩
  have h2 : (2 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
    ⟨by decide, 4, by decide, Or.inl (by decide)⟩
  have h4 : (4 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
    ⟨by decide, 2, by decide, Or.inl (by decide)⟩
  have h6 : (6 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
    ⟨by decide, 4, by decide, Or.inl (by decide)⟩
  let f : Fin 3 → nonZeroTwoSidedZeroDivisors (ZMod 8)
    | 0 => ⟨2, h2⟩
    | 1 => ⟨4, h4⟩
    | 2 => ⟨6, h6⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hval (by dsimp [f]; decide)
  have hcard : 3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 8)) := by
    have hle := ENat.card_le_card_of_injective hf
    simpa using hle
  exact ⟨hcomp, hcard,
    twoSidedZeroDivisors_eq_nilradical_of_genZeroDivisorGraph_eq_top hcomp hcard⟩

end Completeness

/-! ### 3. Square-Zero Star Centers -/

section SquareZeroStarCenter

/-- If $\Gamma'(R)$ is a star graph centered at `e` with `e.1 ^ 2 = 0` and at least `3` vertices,
then `star e.1 = e.1` (repaired). -/
theorem star_eq_self_of_eq_starGraph_of_sq_eq_zero
    {R : Type*} [Ring R] [StarRing R]
    (hcard : 3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors R))
    {e : nonZeroTwoSidedZeroDivisors R}
    (hstar : genZeroDivisorGraph R = starGraph e) (he2 : e.1 ^ 2 = 0) :
    star e.1 = e.1 := by
  by_contra hne
  let es : nonZeroTwoSidedZeroDivisors R :=
    ⟨star e.1, star_mem_nonZeroTwoSidedZeroDivisors_iff.mpr e.2⟩
  have hes_ne : es ≠ e := fun h ↦ hne (congrArg Subtype.val h)
  have hes_sq : es.1 ^ 2 = 0 := by change (star e.1) ^ 2 = 0; rw [← star_pow, he2, star_zero]
  have huniv : (genZeroDivisorGraph R).IsUniversal es :=
    IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, hes_sq⟩
  obtain ⟨w, hwe, hwes⟩ := ENat.exists_ne_ne_of_three_le hcard e es
  have hadj : (starGraph e).Adj es w := hstar ▸ huniv hwes.symm
  rw [starGraph_adj] at hadj
  exact hadj.2.elim hes_ne hwe

/-- If $\Gamma'(R)$ is a star graph centered at `e` with `e.1 ^ 2 = 0`, then `R` contains no
nontrivial idempotent element (unconditionally). -/
theorem not_exists_nontrivial_isIdempotentElem_of_eq_starGraph_of_sq_eq_zero
    {R : Type*} [Ring R] [StarRing R] {e : nonZeroTwoSidedZeroDivisors R}
    (hstar : genZeroDivisorGraph R = starGraph e) (he2 : e.1 ^ 2 = 0) :
    ¬ ∃ x : R, IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1 := by
  rintro ⟨x, hx, hx0, hx1⟩
  have h1x0 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hsx0 : star x ≠ 0 := star_ne_zero.mpr hx0
  have h1sx0 : 1 - star x ≠ 0 := fun h ↦ hx1 (by
    have h2 := congrArg star h; simp [sub_eq_zero] at h2; exact h2.symm)
  have hx_mem : x ∈ nonZeroTwoSidedZeroDivisors R :=
    ⟨hx0, 1 - x, h1x0, Or.inl hx.mul_one_sub_self⟩
  have hy_mem : 1 - star x ∈ nonZeroTwoSidedZeroDivisors R :=
    ⟨h1sx0, star x, hsx0, Or.inl (by rw [sub_mul, one_mul, ← star_mul, hx.eq, sub_self])⟩
  let vx : nonZeroTwoSidedZeroDivisors R := ⟨x, hx_mem⟩
  let vy : nonZeroTwoSidedZeroDivisors R := ⟨1 - star x, hy_mem⟩
  have hvx_ne : vx ≠ e := fun h ↦ hx0 (by
    have hxe : x = e.1 := congrArg Subtype.val h
    rw [← hx.eq, hxe, ← sq, he2])
  have hvy_ne : vy ≠ e := fun h ↦ h1sx0 (by
    have hye : 1 - star x = e.1 := congrArg Subtype.val h
    rw [← hx.star.one_sub.eq, hye, ← sq, he2])
  have hvx_eq_vy : vx = vy := by
    by_contra hne
    have hadj : (genZeroDivisorGraph R).Adj vx vy := by
      rw [genZeroDivisorGraph_adj]
      refine ⟨hne, 1, Or.inl ?_⟩
      change x * star (1 - star x) = 0
      rw [star_sub, star_one, star_star]
      exact hx.mul_one_sub_self
    rw [hstar, starGraph_adj] at hadj
    exact hadj.2.elim hvx_ne hvy_ne
  have hsx_eq : star x = 1 - x :=
    eq_sub_iff_add_eq.mpr
      (add_comm (star x) x ▸ eq_sub_iff_add_eq.mp (congrArg Subtype.val hvx_eq_vy))
  let vsx : nonZeroTwoSidedZeroDivisors R :=
    ⟨star x, star_mem_nonZeroTwoSidedZeroDivisors_iff.mpr hx_mem⟩
  have hvsx_ne : vsx ≠ e := fun h ↦ hsx0 (by
    have hse : star x = e.1 := congrArg Subtype.val h
    rw [← hx.star.eq, hse, ← sq, he2])
  have hvsx_ne_vx : vsx ≠ vx := fun h ↦ by
    have hsxx : star x = x := congrArg Subtype.val h
    have h12x : x + x = 1 := eq_add_of_sub_eq (hsxx.symm.trans hsx_eq).symm |>.symm
    exact hx1 (calc x = x * (x + x) := by rw [h12x, mul_one]
      _ = x * x + x * x := mul_add x x x
      _ = x + x := by rw [hx.eq]
      _ = 1 := h12x)
  have he_self : star e.1 = e.1 := by
    by_contra hne
    let es : nonZeroTwoSidedZeroDivisors R :=
      ⟨star e.1, star_mem_nonZeroTwoSidedZeroDivisors_iff.mpr e.2⟩
    have hes_ne : es ≠ e := fun h ↦ hne (congrArg Subtype.val h)
    have hes_sq : es.1 ^ 2 = 0 := by change (star e.1) ^ 2 = 0; rw [← star_pow, he2, star_zero]
    have huniv : (genZeroDivisorGraph R).IsUniversal es :=
      IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, hes_sq⟩
    by_cases hvx_es : vx = es
    · have hadj : (starGraph e).Adj es vsx :=
        hstar ▸ huniv (fun h ↦ hvsx_ne_vx (h.symm.trans hvx_es.symm))
      rw [starGraph_adj] at hadj; exact hadj.2.elim hes_ne hvsx_ne
    · have hadj : (starGraph e).Adj es vx := hstar ▸ huniv (fun h ↦ hvx_es h.symm)
      rw [starGraph_adj] at hadj; exact hadj.2.elim hes_ne hvx_ne
  by_cases hxe : x * e.1 = 0
  · let u := x + e.1
    have hu0 : u ≠ 0 := fun h ↦ hx0 (by
      have hex : e.1 = -x := eq_neg_of_add_eq_zero_right h
      have hsq : (-x) ^ 2 = e.1 ^ 2 := by rw [hex]
      rwa [neg_sq, sq, hx.eq, he2] at hsq)
    have hmul : x * star u = 0 := by
      dsimp [u]
      rw [star_add, he_self, mul_add, hsx_eq, hx.mul_one_sub_self, zero_add, hxe]
    let vu : nonZeroTwoSidedZeroDivisors R :=
      ⟨u, hu0, star x, hsx0, Or.inl (by simpa using congrArg star hmul)⟩
    have hvu_ne : vu ≠ e := fun h ↦
      hx0 (add_right_cancel ((congrArg Subtype.val h).trans (zero_add e.1).symm))
    have hvu_ne_vx : vu ≠ vx := fun h ↦
      e.2.1 (add_left_cancel ((congrArg Subtype.val h).trans (add_zero x).symm))
    have hadj : (genZeroDivisorGraph R).Adj vx vu := by
      rw [genZeroDivisorGraph_adj]; exact ⟨hvu_ne_vx.symm, 1, Or.inl (by simpa using hmul)⟩
    rw [hstar, starGraph_adj] at hadj
    exact hadj.2.elim hvx_ne hvu_ne
  · let u := x + x * e.1
    have hu0 : u ≠ 0 := fun h ↦ hxe (by
      have h1 : x * e.1 = -x := eq_neg_of_add_eq_zero_right h
      have h2 := congrArg (· * e.1) h1
      rwa [mul_assoc, ← sq, he2, mul_zero, neg_mul, eq_comm, neg_eq_zero] at h2)
    have hmul : star x * u = 0 := by
      dsimp [u]
      rw [hsx_eq, mul_add, hx.one_sub_mul_self, zero_add, ← mul_assoc, hx.one_sub_mul_self,
        zero_mul]
    let vsu : nonZeroTwoSidedZeroDivisors R :=
      ⟨star u, star_mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨hu0, star x, hsx0, Or.inr hmul⟩⟩
    have hvsu_ne : vsu ≠ e := fun h ↦ hxe (by
      have h1 := congrArg star (congrArg Subtype.val h)
      simp only [vsu, star_star, he_self] at h1
      have h3 := congrArg (· * e.1) h1
      dsimp [u] at h3
      rwa [add_mul, mul_assoc, ← sq, he2, mul_zero, add_zero] at h3)
    have hvsu_ne_vsx : vsu ≠ vsx := fun h ↦ hxe (by
      have h2 : u = x := star_injective (congrArg Subtype.val h)
      exact add_left_cancel (h2.trans (add_zero x).symm))
    have hadj : (genZeroDivisorGraph R).Adj vsx vsu := by
      rw [genZeroDivisorGraph_adj]
      exact ⟨hvsu_ne_vsx.symm, 1, Or.inl (by simpa [vsu] using hmul)⟩
    rw [hstar, starGraph_adj] at hadj
    exact hadj.2.elim hvsx_ne hvsu_ne

end SquareZeroStarCenter

/-! ### 4. Star Graph Characterization -/

section StarGraphCharacterization

universe u

open scoped Papers.arxiv_2403_10161.ZModStar

private lemma left_inv_isUnit_of_not_exists_nontrivial_idempotent
    {R : Type*} [Ring R] (hnoidem : ¬ ∃ x : R, IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1)
    {a r : R} (ha0 : a ≠ 0) (hra : r * a = 1) : IsUnit a := by
  have har_idem : IsIdempotentElem (a * r) := by
    change (a * r) * (a * r) = a * r
    calc (a * r) * (a * r) = a * ((r * a) * r) := by simp only [mul_assoc]
      _ = a * r := by rw [hra, one_mul]
  have har_eq : a * r = 0 ∨ a * r = 1 := by
    by_contra! hne; exact hnoidem ⟨a * r, har_idem, hne.1, hne.2⟩
  rcases har_eq with har0 | har1
  · exfalso; apply ha0
    calc a = a * (r * a) := by rw [hra, mul_one]
      _ = (a * r) * a := (mul_assoc a r a).symm
      _ = 0 := by rw [har0, zero_mul]
  · exact ⟨⟨a, r, har1, hra⟩, rfl⟩

private lemma genZeroDivisorGraph_zmod_two_prod_domain
    {D : Type*} [Ring D] [StarRing D] [IsDomain D] :
    ∃ c : nonZeroTwoSidedZeroDivisors (ZMod 2 × D),
      genZeroDivisorGraph (ZMod 2 × D) = starGraph c := by
  let c : nonZeroTwoSidedZeroDivisors (ZMod 2 × D) :=
    ⟨(1, 0), by simp, (0, 1), by simp, Or.inl (by simp)⟩
  refine ⟨c, ?_⟩
  ext ⟨⟨a₁, d₁⟩, h₁⟩ ⟨⟨a₂, d₂⟩, h₂⟩
  have hzero : ∀ {a : ZMod 2} {d : D},
      (a, d) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × D) →
        (a = 1 ∧ d = 0) ∨ (a = 0 ∧ d ≠ 0) := by
    intro a d had
    fin_cases a
    · exact Or.inr ⟨rfl, fun hd0 ↦ had.1 (Prod.ext rfl hd0)⟩
    · refine Or.inl ⟨rfl, ?_⟩
      by_contra hd0
      obtain ⟨_, ⟨u, v⟩, huv0, hmul | hmul⟩ := had
      · rw [Prod.ext_iff] at hmul
        simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hmul
        have hu0 : u = 0 := by
          rcases u with ⟨_ | _ | _, hu⟩
          · rfl
          · have h1 := hmul.1
            change (1 : ZMod 2) * (1 : ZMod 2) = 0 at h1; exact absurd h1 (by decide)
          · exact absurd hu (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
        exact huv0 (Prod.ext hu0 ((mul_eq_zero.mp hmul.2).resolve_left hd0))
      · rw [Prod.ext_iff] at hmul
        simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at hmul
        have hu0 : u = 0 := by
          rcases u with ⟨_ | _ | _, hu⟩
          · rfl
          · have h1 := hmul.1
            change (1 : ZMod 2) * (1 : ZMod 2) = 0 at h1; exact absurd h1 (by decide)
          · exact absurd hu (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
        exact huv0 (Prod.ext hu0 ((mul_eq_zero.mp hmul.2).resolve_right hd0))
  rw [genZeroDivisorGraph_adj, starGraph_adj]
  rcases hzero h₁ with ⟨rfl, rfl⟩ | ⟨rfl, hd₁⟩ <;>
    rcases hzero h₂ with ⟨rfl, rfl⟩ | ⟨rfl, hd₂⟩
  · exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ absurd rfl h.1⟩
  · exact and_congr Iff.rfl
      ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, Or.inl (Prod.ext (by simp) (by simp))⟩⟩
  · exact and_congr Iff.rfl
      ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, Or.inr (Prod.ext (by simp) (by simp))⟩⟩
  · refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨n, hn | hn⟩
      · exfalso; have hsnd := congrArg Prod.snd hn; rw [posPow_eq_pow] at hsnd
        simp only [Prod.snd_mul, Prod.pow_snd, Prod.snd_star, Prod.snd_zero, mul_eq_zero,
          pow_eq_zero_iff (n.ne_zero), star_eq_zero] at hsnd
        exact hsnd.elim hd₁ hd₂
      · exfalso; have hsnd := congrArg Prod.snd hn; rw [posPow_eq_pow] at hsnd
        simp only [Prod.snd_mul, Prod.pow_snd, Prod.snd_star, Prod.snd_zero, mul_eq_zero,
          pow_eq_zero_iff (n.ne_zero), star_eq_zero] at hsnd
        exact hsnd.elim hd₂ hd₁
    · rintro (h | h) <;>
        · have hfst := congrArg (fun p : nonZeroTwoSidedZeroDivisors (ZMod 2 × D) ↦ p.1.1) h
          dsimp [c] at hfst
          exact absurd hfst (by decide)

private lemma exists_domain_of_eq_starGraph_of_isStarProjection
    {R : Type u} [Ring R] [StarRing R] [IsProperStar R]
    (e : nonZeroTwoSidedZeroDivisors R)
    (he : IsStarProjection e.1) (hce : e.1 ∈ Subring.center R)
    (hstar : genZeroDivisorGraph R = starGraph e) :
    ∃ (D : Type u) (_ : Ring D) (_ : StarRing D),
      IsDomain D ∧ Nonempty (R ≃⋆+* ZMod 2 × D) := by
  let _ : StarRing he.isIdempotentElem.Corner := cornerStarRing he
  let _ : StarRing he.one_sub.isIdempotentElem.Corner := cornerStarRing he.one_sub
  have he1 : e.1 ≠ 1 := fun h1 ↦
    not_isUnit_of_mem_twoSidedZeroDivisors e.2.2 (h1 ▸ isUnit_one)
  have h1e0 : 1 - e.1 ≠ 0 := sub_ne_zero.mpr he1.symm
  let φ := cornerProdStarRingEquiv he hce
  have hstar_prod :
      genZeroDivisorGraph (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) =
        starGraph ((genZeroDivisorGraphIso φ) e) := by
    rw [starGraph_iso_iff (genZeroDivisorGraphIso φ) ((genZeroDivisorGraphIso φ) e),
      RelIso.symm_apply_apply]
    exact hstar
  have hφe : ((genZeroDivisorGraphIso φ) e).1 = (1, 0) := by
    ext1 <;> apply Subtype.ext
    · dsimp [φ]
      rw [cornerProdStarRingEquiv_apply_fst, IsIdempotentElem.val_compress,
        he.isIdempotentElem.eq, he.isIdempotentElem.eq, IsIdempotentElem.Corner.val_one]
    · dsimp [φ]
      rw [cornerProdStarRingEquiv_apply_snd, IsIdempotentElem.val_compress,
        he.one_sub_mul_self, zero_mul, IsIdempotentElem.Corner.val_zero]
  have h01_mem :
      ((0 : he.isIdempotentElem.Corner), (1 : he.one_sub.isIdempotentElem.Corner)) ∈
        nonZeroTwoSidedZeroDivisors
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
    ⟨fun h ↦ h1e0 (congrArg Subtype.val (congrArg Prod.snd h)),
     (1, 0), fun h ↦ e.2.1 (congrArg Subtype.val (congrArg Prod.fst h)), Or.inl (by simp)⟩
  let v01 :
      nonZeroTwoSidedZeroDivisors
        (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
    ⟨(0, 1), h01_mem⟩
  have hv01_ne : v01 ≠ (genZeroDivisorGraphIso φ) e := fun h ↦
    e.2.1 (by have h1 := congrArg (fun p ↦ p.1.1.1) h; rw [hφe] at h1; simpa [v01] using h1.symm)
  have hA_eq : ∀ a : he.isIdempotentElem.Corner, a = 0 ∨ a = 1 := by
    intro a
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    refine Or.inr ?_
    let va0 :
        nonZeroTwoSidedZeroDivisors
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
      ⟨(a, 0), fun h ↦ ha0 (congrArg Prod.fst h), (0, 1),
       fun h ↦ h1e0 (congrArg Subtype.val (congrArg Prod.snd h)), Or.inl (by simp)⟩
    have hadj :
        (genZeroDivisorGraph
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner)).Adj va0 v01 := by
      rw [genZeroDivisorGraph_adj]
      exact ⟨fun h ↦ ha0 (congrArg (fun p ↦ p.1.1) h), 1,
        Or.inl (Prod.ext (by simp [va0, v01]) (by simp [va0, v01]))⟩
    rw [hstar_prod, starGraph_adj] at hadj
    have h1 := congrArg (fun p ↦ p.1.1) (hadj.2.resolve_right hv01_ne)
    rwa [hφe] at h1
  have : Nontrivial he.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ e.2.1 (congrArg Subtype.val h)⟩⟩
  obtain ⟨eA⟩ := starRingEquivZModTwo_of_eq_zero_or_one hA_eq
  have : Nontrivial he.one_sub.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ h1e0 (congrArg Subtype.val h)⟩⟩
  have hB_nzd : NoZeroDivisors he.one_sub.isIdempotentElem.Corner := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    by_contra! hne
    let vx :
        nonZeroTwoSidedZeroDivisors
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
      ⟨(0, x), fun h ↦ hne.1 (congrArg Prod.snd h), (1, 0),
       fun h ↦ e.2.1 (congrArg Subtype.val (congrArg Prod.fst h)), Or.inl (by simp)⟩
    let vsy :
        nonZeroTwoSidedZeroDivisors
          (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner) :=
      ⟨(0, star y), fun h ↦ (star_ne_zero.mpr hne.2) (congrArg Prod.snd h), (1, 0),
       fun h ↦ e.2.1 (congrArg Subtype.val (congrArg Prod.fst h)), Or.inl (by simp)⟩
    have hvx_ne : vx ≠ (genZeroDivisorGraphIso φ) e := fun h ↦ e.2.1 (by
      have h1 := congrArg (fun p ↦ p.1.1.1) h; rw [hφe] at h1; simpa [vx] using h1.symm)
    have hvsy_ne : vsy ≠ (genZeroDivisorGraphIso φ) e := fun h ↦ e.2.1 (by
      have h1 := congrArg (fun p ↦ p.1.1.1) h; rw [hφe] at h1; simpa [vsy] using h1.symm)
    have hxsy : x = star y := by
      by_contra hne_xy
      have hadj :
          (genZeroDivisorGraph
            (he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner)).Adj vx vsy := by
        rw [genZeroDivisorGraph_adj]
        exact ⟨fun h ↦ hne_xy (congrArg (fun p ↦ p.1.2) h), 1,
          Or.inl (Prod.ext (by simp [vx, vsy]) (by simp [vx, vsy, hxy]))⟩
      rw [hstar_prod, starGraph_adj] at hadj
      exact hadj.2.elim hvx_ne hvsy_ne
    have hxx : x * star x = 0 := by convert hxy using 2; rw [hxsy, star_star]
    exact hne.1 (Subtype.ext (mul_star_self_eq_zero.mp (congrArg Subtype.val hxx)))
  have hB_dom : IsDomain he.one_sub.isIdempotentElem.Corner :=
    NoZeroDivisors.to_isDomain he.one_sub.isIdempotentElem.Corner
  let ψ :
      he.isIdempotentElem.Corner × he.one_sub.isIdempotentElem.Corner ≃⋆+*
        ZMod 2 × he.one_sub.isIdempotentElem.Corner :=
    { toFun := fun p ↦ (eA p.1, p.2)
      invFun := fun q ↦ (eA.symm q.1, q.2)
      left_inv := fun p ↦ Prod.ext (eA.symm_apply_apply _) rfl
      right_inv := fun q ↦ Prod.ext (eA.apply_symm_apply _) rfl
      map_mul' := fun _ _ ↦ Prod.ext (map_mul eA _ _) rfl
      map_add' := fun _ _ ↦ Prod.ext (map_add eA _ _) rfl
      map_star' := fun _ ↦ Prod.ext (map_star eA _) rfl }
  exact ⟨he.one_sub.isIdempotentElem.Corner, inferInstance, cornerStarRing he.one_sub,
    hB_dom, ⟨φ.trans ψ⟩⟩

/-- **Star graph characterization**: Let `R : Type u` be an abelian, Artinian, proper $*$-ring
such that $\Gamma'(R)$ has at least `3` vertices. Then $\Gamma'(R)$ is a star graph iff
$R \simeq_{\star} \mathbb{Z}_2 \times D$ for some domain $*$-ring `D : Type u`. -/
theorem exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain
    {R : Type u} [Ring R] [StarRing R] [Ring.IsIdempotentCentral R] [IsArtinianRing R]
    [IsProperStar R]
    (hcard : 3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors R)) :
    (∃ e : nonZeroTwoSidedZeroDivisors R, genZeroDivisorGraph R = starGraph e) ↔
      ∃ (D : Type u) (_ : Ring D) (_ : StarRing D),
        IsDomain D ∧ Nonempty (R ≃⋆+* ZMod 2 × D) := by
  constructor
  · rintro ⟨e, hstar⟩
    have huniv : (genZeroDivisorGraph R).IsUniversal e := hstar ▸ isUniversal_starGraph_self
    rcases isNilpotent_or_isStarProjection_of_isUniversal_genZeroDivisorGraph huniv with
      henil | ⟨hproj, _⟩
    · exfalso
      by_cases he2 : e.1 ^ 2 = 0
      · have he_self := star_eq_self_of_eq_starGraph_of_sq_eq_zero hcard hstar he2
        have hnoidem :=
          not_exists_nontrivial_isIdempotentElem_of_eq_starGraph_of_sq_eq_zero hstar he2
        have hall_nil : ∀ a : nonZeroTwoSidedZeroDivisors R, IsNilpotent a.1 := by
          intro a
          by_cases hae : a = e
          · rw [hae]; exact ⟨2, he2⟩
          · by_contra hanil
            let f : ℕ →o (Submodule R R)ᵒᵈ :=
              ⟨fun n ↦ OrderDual.toDual (Submodule.span R {a.1 ^ (n + 1)}), fun n m hnm ↦ by
                change Submodule.span R {a.1 ^ (m + 1)} ≤ Submodule.span R {a.1 ^ (n + 1)}
                rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
                exact ⟨a.1 ^ k, by
                  rw [smul_eq_mul, ← pow_add, show k + (n + 1) = m + 1 by omega]⟩⟩
            obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
            have heq : Submodule.span R {a.1 ^ (n + 1)} = Submodule.span R {a.1 ^ (n + 2)} :=
              OrderDual.ofDual.injective (hn (n + 1) (Nat.le_succ n))
            have hmem : a.1 ^ (n + 1) ∈ Submodule.span R {a.1 ^ (n + 2)} :=
              heq ▸ Submodule.mem_span_singleton_self _
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
            rw [smul_eq_mul, pow_succ', ← mul_assoc] at hr
            have huv : (1 - r * a.1) * a.1 ^ (n + 1) = 0 := by
              rw [sub_mul, one_mul, hr, sub_self]
            have hv0 : a.1 ^ (n + 1) ≠ 0 := fun h0 ↦ hanil ⟨n + 1, h0⟩
            have hu0 : 1 - r * a.1 ≠ 0 := fun h0 ↦ not_isUnit_of_mem_twoSidedZeroDivisors a.2.2
              (left_inv_isUnit_of_not_exists_nontrivial_idempotent hnoidem a.2.1
                (sub_eq_zero.mp h0).symm)
            let vu : nonZeroTwoSidedZeroDivisors R :=
              ⟨1 - r * a.1, hu0, a.1 ^ (n + 1), hv0, Or.inl huv⟩
            let vv : nonZeroTwoSidedZeroDivisors R :=
              ⟨star (a.1 ^ (n + 1)), star_mem_nonZeroTwoSidedZeroDivisors_iff.mpr
                ⟨hv0, 1 - r * a.1, hu0, Or.inr huv⟩⟩
            have hvu_ne_e : vu ≠ e := fun h ↦ by
              have h1 : 1 - r * a.1 = e.1 := congrArg Subtype.val h
              have hra : ((1 + e.1) * r) * a.1 = 1 := by
                have h2 : r * a.1 = 1 - e.1 := by rw [← h1, sub_sub_cancel]
                rw [mul_assoc, h2, add_mul, one_mul, mul_sub, mul_one, ← sq, he2, sub_zero,
                  sub_add_cancel]
              exact not_isUnit_of_mem_twoSidedZeroDivisors a.2.2
                (left_inv_isUnit_of_not_exists_nontrivial_idempotent hnoidem a.2.1 hra)
            have hvv_ne_e : vv ≠ e := fun h ↦ by
              have h2 : a.1 ^ (n + 1) = e.1 := by
                have h1 : star (star (a.1 ^ (n + 1))) = star e.1 :=
                  congrArg star (congrArg Subtype.val h)
                rw [star_star, he_self] at h1
                exact h1
              exact hanil ⟨2 * (n + 1), by rw [two_mul, pow_add, h2, ← sq, he2]⟩
            have hvu_ne_vv : vu ≠ vv := fun h ↦ by
              have h1 : 1 - r * a.1 = star (a.1 ^ (n + 1)) := congrArg Subtype.val h
              have h2 : (1 - r * a.1) * star (1 - r * a.1) = 0 := by
                conv_lhs => rhs; rw [h1, star_star]
                exact huv
              exact hu0 (mul_star_self_eq_zero.mp h2)
            have hadj : (genZeroDivisorGraph R).Adj vu vv := by
              rw [genZeroDivisorGraph_adj]; exact ⟨hvu_ne_vv, 1, Or.inl (by simpa [vv] using huv)⟩
            rw [hstar, starGraph_adj] at hadj
            exact hadj.2.elim hvu_ne_e hvv_ne_e
        have htop : genZeroDivisorGraph R = ⊤ :=
          genZeroDivisorGraph_eq_top_iff.mpr (Or.inr fun x hx ↦ hall_nil ⟨x, hx⟩)
        obtain ⟨u, hue, _⟩ := ENat.exists_ne_ne_of_three_le hcard e e
        obtain ⟨v, hve, hvu⟩ := ENat.exists_ne_ne_of_three_le hcard e u
        have hadj : (starGraph e).Adj u v := by rw [← hstar, htop, top_adj]; exact hvu.symm
        rw [starGraph_adj] at hadj
        exact hadj.2.elim hue hve
      · have he2_mem : e.1 ^ 2 ∈ nonZeroTwoSidedZeroDivisors R := by
          have h2 := posPow_mem_nonZeroTwoSidedZeroDivisors e.2 (n := 2)
            (by rw [posPow_eq_pow]; exact he2)
          rwa [posPow_eq_pow] at h2
        let ve2 : nonZeroTwoSidedZeroDivisors R := ⟨e.1 ^ 2, he2_mem⟩
        have hve2_ne : ve2 ≠ e := fun h ↦ by
          have hid : e.1 * e.1 = e.1 := by simpa [ve2, sq] using congrArg Subtype.val h
          obtain ⟨k, hk⟩ := henil
          rcases k with _ | k
          · rw [pow_zero] at hk
            exact e.2.1 (subsingleton_of_zero_eq_one hk.symm |>.elim _ _)
          · have hk_eq : ∀ m : ℕ, e.1 ^ (m + 1) = e.1 := fun m ↦ by
              induction m with | zero => simp | succ m ihm => rw [pow_succ, ihm, hid]
            exact e.2.1 ((hk_eq k).symm.trans hk)
        have he2_nil : IsNilpotent (e.1 ^ 2) := by
          obtain ⟨k, hk⟩ := henil
          exact ⟨k, by rw [← pow_mul, mul_comm, pow_mul, hk, zero_pow two_ne_zero]⟩
        obtain ⟨w, hwe, hwve2⟩ := ENat.exists_ne_ne_of_three_le hcard e ve2
        have hadj : (starGraph e).Adj ve2 w :=
          hstar ▸ IsNilpotent.isUniversal_genZeroDivisorGraph he2_nil hwve2.symm
        rw [starGraph_adj] at hadj
        exact hadj.2.elim hve2_ne hwe
    · have hce : e.1 ∈ Subring.center R :=
        Ring.IsIdempotentCentral.mem_subring_center hproj.isIdempotentElem
      exact exists_domain_of_eq_starGraph_of_isStarProjection e hproj hce hstar
  · rintro ⟨D, _, _, _, ⟨φ⟩⟩
    obtain ⟨c, hstarD⟩ := genZeroDivisorGraph_zmod_two_prod_domain (D := D)
    exact ⟨(genZeroDivisorGraphIso φ).symm c,
      (starGraph_iso_iff (genZeroDivisorGraphIso φ) c).mp hstarD⟩

/-- Joint non-vacuity witness for the star graph characterization: $\mathbb{Z}_2 \times
\mathbb{Z}_3$ with `ZModStar` is an abelian, Artinian, proper $*$-ring with at least `3` vertices
whose generalized zero-divisor graph $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_3)$ is a star
graph. -/
theorem zmod_two_prod_zmod_three_starGraph_witness :
    Ring.IsIdempotentCentral (ZMod 2 × ZMod 3) ∧
      IsArtinianRing (ZMod 2 × ZMod 3) ∧
      IsProperStar (ZMod 2 × ZMod 3) ∧
      3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3)) ∧
      ∃ e : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3),
        genZeroDivisorGraph (ZMod 2 × ZMod 3) = starGraph e := by
  have habel : Ring.IsIdempotentCentral (ZMod 2 × ZMod 3) := inferInstance
  have hart : IsArtinianRing (ZMod 2 × ZMod 3) := isArtinian_of_finite
  have hproper : IsProperStar (ZMod 2 × ZMod 3) := ⟨fun {x} hx ↦ by
    rcases x with ⟨a, b⟩
    have ha : a = 0 :=
      (by decide : ∀ z : ZMod 2, z * z = 0 → z = 0) a
        (by simpa [star_trivial] using congrArg Prod.fst hx)
    have hb : b = 0 :=
      (by decide : ∀ z : ZMod 3, z * z = 0 → z = 0) b
        (by simpa [star_trivial] using congrArg Prod.snd hx)
    exact Prod.ext ha hb⟩
  have h10 : ((1 : ZMod 2), (0 : ZMod 3)) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3) :=
    ⟨by decide, (0, 1), by decide, Or.inl (by decide)⟩
  have h01 : ((0 : ZMod 2), (1 : ZMod 3)) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3) :=
    ⟨by decide, (1, 0), by decide, Or.inl (by decide)⟩
  have h02 : ((0 : ZMod 2), (2 : ZMod 3)) ∈ nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3) :=
    ⟨by decide, (1, 0), by decide, Or.inl (by decide)⟩
  let f : Fin 3 → nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3)
    | 0 => ⟨(1, 0), h10⟩
    | 1 => ⟨(0, 1), h01⟩
    | 2 => ⟨(0, 2), h02⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hval (by dsimp [f]; decide)
  have hcard : 3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3)) := by
    have hle := ENat.card_le_card_of_injective hf
    simpa using hle
  have hdom : IsDomain (ZMod 3) :=
    have : NoZeroDivisors (ZMod 3) := ⟨fun {a b} hab ↦ by revert a b hab; decide⟩
    have : Nontrivial (ZMod 3) := ⟨⟨1, 0, by decide⟩⟩
    NoZeroDivisors.to_isDomain (ZMod 3)
  have hex : ∃ e : nonZeroTwoSidedZeroDivisors (ZMod 2 × ZMod 3),
      genZeroDivisorGraph (ZMod 2 × ZMod 3) = starGraph e :=
    (exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain hcard).mpr
      ⟨ZMod 3, inferInstance, inferInstance, hdom, ⟨StarRingEquiv.refl⟩⟩
  exact ⟨habel, hart, hproper, hcard, hex⟩

end StarGraphCharacterization

end Papers.arxiv_2403_10161
