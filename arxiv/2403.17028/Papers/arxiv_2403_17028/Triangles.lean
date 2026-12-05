module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2403_17028.Semipolytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Classification of Dyadic Intervals and 2D Triangle Infrastructure

Formalizes the classification and minimal generation of 1-dimensional dyadic intervals and
finitely generated 1-dimensional dyadic subgroupoids, together with 2-dimensional dyadic affine
equivalences, odd-part determinant and gcd invariants, dyadic triangle walls and generation from
sides plus a subsimplex, and integer-vector dyadic segments, under standard Lean axioms.

## Main declarations

- `oddPart`, `vec1Equiv`
- `dyadicUnitInterval_isMinimallyGeneratedBy_one`, `dyadicUnitInterval_isMinimallyGeneratedBy_odd`
- `dyadicClosedInterval_equiv_dyadicUnitInterval`, `dyadicUnitInterval_equiv_iff`
- `finset_dyadicClosure_dim_one_equiv_unitInterval`,
  `dyadicRat_finset_dyadicClosure_equiv_unitInterval`
- `det2`, `linEquivOfMat2`, `affineEquivOfMat2`, `oddPart_gcd_invariant_linEquiv`,
  `oddPart_det2_invariant_of_affineEquiv`
- `isDyadicPolytope_triangle`, `dyadicDim_triangle`, `extremePoints_triangle`,
  `isDyadicWall_triangle_side`, `triangle_generated_of_sides_and_simplex`
- `dyadicConvHull_segment_int`, `dyadicClosure_pair_eq_segment_of_unit`,
  `dyadicConvHull_segment_int_minGen_three`

## Source correspondence

Formalizes the 1-dimensional interval classification and minimal generation in Section 1 and
Section 6 (`main.tex`, lines 128–133, 979–983), along with reusable 2-dimensional dyadic affine
and triangle/segment foundations for Section 6.1 of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Odd parts, units in `DyadicRat`, and minimal-generation helpers -/

/-- The odd part of a natural number $n$, i.e. $n / 2^{v_2(n)}$ (`Nat.ordCompl 2 n`). -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

theorem oddPart_def (n : ℕ) : oddPart n = n / 2 ^ (n.factorization 2) := rfl
@[simp] theorem oddPart_zero : oddPart 0 = 0 := by simp [oddPart]
@[simp] theorem oddPart_one : oddPart 1 = 1 := by simp [oddPart]
theorem oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b := Nat.ordCompl_mul a b 2
theorem oddPart_two_pow_mul (k n : ℕ) : oddPart (2 ^ k * n) = oddPart n :=
  Nat.ordCompl_self_pow_mul n k Nat.prime_two
theorem oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := Nat.ordCompl_pos 2 hn.ne'
theorem odd_oddPart {n : ℕ} (hn : 0 < n) : Odd (oddPart n) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hn.ne'))
theorem oddPart_eq_self_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr
    (Or.inr fun _ ↦ by have := Nat.odd_iff.mp hn; omega)

private lemma isUnit_two : IsUnit (2 : DyadicRat) :=
  ⟨⟨2, dyadicHalf, two_mul_dyadicHalf, dyadicHalf_mul_two⟩, rfl⟩
private lemma isUnit_two_pow (k : ℕ) : IsUnit ((2 : DyadicRat) ^ k) := isUnit_two.pow k
private lemma dyadicRat_rat_eq {a b : DyadicRat} (h : (a : ℚ) = (b : ℚ)) : a = b := Subtype.ext h
private lemma dyadicRat_coe_int (z : ℤ) : ((z : DyadicRat) : ℚ) = z := rfl
private lemma dyadicRat_two_pow_mul_dyadicHalf_pow (k : ℕ) :
    (2 : DyadicRat) ^ k * dyadicHalf ^ k = 1 := by rw [← mul_pow, two_mul_dyadicHalf, one_pow]
private lemma dyadicRat_dyadicHalf_pow_mul_two_pow (k : ℕ) :
    dyadicHalf ^ k * (2 : DyadicRat) ^ k = 1 := by rw [← mul_pow, dyadicHalf_mul_two, one_pow]

private lemma oddPart_int_eq_of_isUnit_mul {u : DyadicRat} (hu : IsUnit u) {a b : ℤ}
    (hab : u * (a : DyadicRat) = (b : DyadicRat) ∨ u * (a : DyadicRat) = -(b : DyadicRat)) :
    oddPart a.natAbs = oddPart b.natAbs := by
  obtain ⟨s, k, hs, huq⟩ := (isUnit_dyadicRat_iff_abs_eq_two_pow u).mp hu
  have hq : (u : ℚ) * (a : ℚ) = (b : ℚ) ∨ (u : ℚ) * (a : ℚ) = -(b : ℚ) := by
    rcases hab with h | h <;> [left; right] <;> simpa using congrArg (fun x : DyadicRat ↦ (x : ℚ)) h
  have hsabs : |(s : ℚ)| = 1 := by rcases hs with rfl | rfl <;> simp
  have habs_q : (2 : ℚ) ^ k * (a.natAbs : ℚ) = (b.natAbs : ℚ) := by
    have h1 : |(u : ℚ) * (a : ℚ)| = (b.natAbs : ℚ) := by
      rcases hq with h | h <;> rw [h] <;> simp [Int.cast_abs]
    rw [abs_mul, huq, abs_mul, hsabs, one_mul, abs_of_pos (zpow_pos (by norm_num) k)] at h1
    simpa [Int.cast_abs] using h1
  rcases le_or_gt 0 k with hk0 | hk0
  · lift k to ℕ using hk0
    rw [← (by exact_mod_cast habs_q : 2 ^ k * a.natAbs = b.natAbs), oddPart_two_pow_mul]
  · lift -k to ℕ using (by omega : 0 ≤ -k) with r hr
    rw [show k = -(r : ℤ) by omega, zpow_neg, zpow_natCast] at habs_q
    have hpow : (2 : ℚ) ^ r ≠ 0 := by positivity
    have hq2 := congrArg ((2 : ℚ) ^ r * ·) habs_q
    rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul] at hq2
    rw [(by exact_mod_cast hq2 : a.natAbs = 2 ^ r * b.natAbs), oddPart_two_pow_mul]

private lemma not_isUnit_of_oddPart_ne_one {n : ℕ} (hodd : oddPart n ≠ 1) :
    ¬ IsUnit (n : DyadicRat) := fun hu ↦ by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have h1 := oddPart_int_eq_of_isUnit_mul (u := v) (a := n) (b := 1)
    ⟨⟨v, n, hv, by rw [mul_comm]; exact hv⟩, rfl⟩ (Or.inl (by simpa using hv))
  simp only [Int.natAbs_natCast, Int.natAbs_one, oddPart_one] at h1; exact hodd h1

private lemma dyadicClosure_empty {E : Type*} [AddCommGroup E] [Module DyadicRat E] :
    (dyadicClosure (∅ : Set E) : Set E) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun _ hx ↦ dyadicClosure_induction (S := (∅ : Set E)) (p := fun _ ↦ False)
    (fun _ h ↦ h) (fun _ _ h _ ↦ h) hx

private lemma dyadicClosure_singleton {E : Type*} [AddCommGroup E] [Module DyadicRat E] (a : E) :
    (dyadicClosure ({a} : Set E) : Set E) = {a} :=
  Set.Subset.antisymm (fun _ hx ↦ dyadicClosure_induction (S := ({a} : Set E))
    (p := fun z ↦ z ∈ ({a} : Set E)) (fun _ h ↦ h) (fun _ _ hu hv ↦ by
      rw [Set.mem_singleton_iff] at hu hv ⊢; subst hu hv; exact dyadicMid_self _) hx)
    (subset_dyadicClosure _)

private lemma subset_dyadicConvHull {n : ℕ} {S : Set (Fin n → DyadicRat)} : S ⊆ dyadicConvHull S :=
  fun _ hx ↦ dyadicClosure_subset_dyadicConvHull S (subset_dyadicClosure S hx)

private lemma dyadicConvHull_mono {n : ℕ} {S T : Set (Fin n → DyadicRat)} (h : S ⊆ T) :
    dyadicConvHull S ⊆ dyadicConvHull T := fun _ hx ↦ by
  rw [mem_dyadicConvHull_iff, realConvHull_def] at hx ⊢; exact convexHull_mono (Set.image_mono h) hx

private lemma minGen_ge_two_of_two_mem {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {G : DyadicGroupoid E} {x y : E} (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y)
    {T : Finset E} (hT : (dyadicClosure (T : Set E) : Set E) = G) : 2 ≤ T.card := by
  by_contra hlt; rcases (by omega : T.card = 0 ∨ T.card = 1) with h0 | h1
  · rw [Finset.card_eq_zero] at h0; subst h0
    rw [Finset.coe_empty, dyadicClosure_empty] at hT; exact (Set.ext_iff.mp hT x).mpr hx
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, dyadicClosure_singleton] at hT
    exact hne ((by simpa using (Set.ext_iff.mp hT x).mpr hx : x = a).trans
      (by simpa using (Set.ext_iff.mp hT y).mpr hy : y = a).symm)

private noncomputable def dyadicGroupoidEquivOfAffineEquiv
    {E F : Type*} [AddCommGroup E] [Module DyadicRat E] [AddCommGroup F] [Module DyadicRat F]
    {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : E ≃ᵃ[DyadicRat] F) (he : e '' (G₁ : Set E) = (G₂ : Set F)) :
    DyadicGroupoidEquiv G₁ G₂ :=
  DyadicGroupoidEquiv.ofInjectiveAffineMap e.toAffineMap e.injective he

private lemma image_dyadicClosure_affine
    {E F : Type*} [AddCommGroup E] [Module DyadicRat E] [AddCommGroup F] [Module DyadicRat F]
    (f : E →ᵃ[DyadicRat] F) (S : Set E) :
    f '' (dyadicClosure S : Set E) = (dyadicClosure (f '' S) : Set F) := by
  ext y; constructor
  · rintro ⟨a, ha, rfl⟩
    exact dyadicClosure_induction (S := S) (p := fun z ↦ f z ∈ dyadicClosure (f '' S))
      (fun z hz ↦ subset_dyadicClosure _ ⟨z, hz, rfl⟩)
      (fun u v hu hv ↦ by rw [affineMap_dyadicMid f]; exact (dyadicClosure _).mid_mem hu hv) ha
  · intro hy
    exact dyadicClosure_induction (S := f '' S) (p := fun z ↦ z ∈ f '' (dyadicClosure S : Set E))
      (fun z ⟨a, ha, haz⟩ ↦ ⟨a, subset_dyadicClosure _ ha, haz⟩)
      (fun _ _ ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩ ↦ ⟨dyadicMid a b, (dyadicClosure _).mid_mem ha hb,
        by rw [affineMap_dyadicMid f, hau, hbv]⟩) hy

private lemma isMinimallyGeneratedBy_le_of_equiv
    {E F : Type*} [AddCommGroup E] [Module DyadicRat E] [AddCommGroup F] [Module DyadicRat F]
    {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (φ : DyadicGroupoidEquiv G₁ G₂) (m : ℕ) (h : IsMinimallyGeneratedBy G₁ m) :
    IsMinimallyGeneratedBy G₂ m := by
  obtain ⟨⟨S, hScard, hS⟩, hmin⟩ := h
  obtain ⟨T, hTle, hT⟩ := φ.exists_finset_dyadicClosure_of_equiv hS
  refine ⟨⟨T, le_antisymm (hScard ▸ hTle) ?_, hT⟩, fun ⟨U, hUlt, hU⟩ ↦ ?_⟩
  · by_contra hlt; obtain ⟨S', _, hS'⟩ := φ.symm.exists_finset_dyadicClosure_of_equiv hT
    exact hmin ⟨S', by omega, hS'⟩
  · obtain ⟨S', _, hS'⟩ := φ.symm.exists_finset_dyadicClosure_of_equiv hU
    exact hmin ⟨S', by omega, hS'⟩

/-- Isomorphic `DyadicGroupoid`s have the same minimal generator count. -/
theorem isMinimallyGeneratedBy_iff_of_equiv
    {E F : Type*} [AddCommGroup E] [Module DyadicRat E] [AddCommGroup F] [Module DyadicRat F]
    {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (φ : DyadicGroupoidEquiv G₁ G₂) (m : ℕ) :
    IsMinimallyGeneratedBy G₁ m ↔ IsMinimallyGeneratedBy G₂ m :=
  ⟨isMinimallyGeneratedBy_le_of_equiv φ m, isMinimallyGeneratedBy_le_of_equiv φ.symm m⟩

/-- If a finite set `U` generates a `DyadicGroupoid` `G`, then `U ∩ W` generates any wall `W`. -/
theorem wall_inter_generators_eq {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    {G : DyadicGroupoid E} {W : Set E} (hW : IsDyadicWall G W)
    {U : Finset E} (hU : (dyadicClosure (U : Set E) : Set E) = G) :
    (dyadicClosure ((U : Set E) ∩ W) : Set E) = W := by
  refine Set.Subset.antisymm ?_ fun x hxW ↦ ?_
  · change (dyadicClosure ((U : Set E) ∩ W) : Set E) ⊆ (hW.toDyadicGroupoid : Set E)
    rw [SetLike.coe_subset_coe, dyadicClosure_le]; exact Set.inter_subset_right
  · have hxU : x ∈ dyadicClosure (U : Set E) := by
      change x ∈ (dyadicClosure (U : Set E) : Set E); rw [hU]; exact hW.subset hxW
    let G' : DyadicGroupoid E :=
      { carrier := {y ∈ G | y ∈ W → y ∈ dyadicClosure ((U : Set E) ∩ W)}
        mid_mem' := fun {a b} ⟨haG, ha⟩ ⟨hbG, hb⟩ ↦ ⟨G.mid_mem haG hbG, fun hm ↦
          have hab := (hW.mid_mem_iff haG hbG).mp hm
          (dyadicClosure _).mid_mem (ha hab.1) (hb hab.2)⟩ }
    have hsub : dyadicClosure (U : Set E) ≤ G' := by
      rw [dyadicClosure_le]
      exact fun y hyU ↦ ⟨by change y ∈ (G : Set E); rw [← hU]; exact subset_dyadicClosure _ hyU,
        fun hyW ↦ subset_dyadicClosure _ ⟨hyU, hyW⟩⟩
    exact (hsub hxU).2 hxW

/-- Every dyadic extreme point of `realConvHull P` belongs to any finite generating set `U` of `P`.
-/
theorem extremePoint_mem_of_dyadicClosure_eq {n : ℕ}
    {P : Set (Fin n → DyadicRat)} {U : Finset (Fin n → DyadicRat)}
    (hU : (dyadicClosure (U : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = P)
    {v : Fin n → DyadicRat}
    (hv : dyadicToRealVec n v ∈ (realConvHull P).extremePoints ℝ) : v ∈ U := by
  have hrc : realConvHull P =
      convexHull ℝ (dyadicToRealVec n '' (U : Set (Fin n → DyadicRat))) := by
    rw [← hU, realConvHull_dyadicClosure, realConvHull_def]
  obtain ⟨w, hwU, hw⟩ := extremePoints_convexHull_subset (hrc ▸ hv)
  rwa [dyadicToRealVec_injective n hw] at hwU

private lemma affineEquiv_map_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (a b : E) :
    e (c₁ • a + c₂ • b) = c₁ • e a + c₂ • e b := by
  have h1 : c₁ • a + c₂ • b = c₂ • (b -ᵥ a) +ᵥ a := by
    rw [vsub_eq_sub, vadd_eq_add, show c₁ = 1 - c₂ by linarith]; simp [sub_smul, smul_sub]; abel
  have h2 : c₁ • e a + c₂ • e b = c₂ • (e b -ᵥ e a) +ᵥ e a := by
    rw [vsub_eq_sub, vadd_eq_add, show c₁ = 1 - c₂ by linarith]; simp [sub_smul, smul_sub]; abel
  have hsub : e.linear (b -ᵥ a) = e b -ᵥ e a := e.toAffineMap.linear_apply_vsub b a
  rw [h1, h2, e.map_vadd, e.linear.map_smul, hsub]

private lemma affineEquiv_image_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (S : Set E) : (e '' S).extremePoints ℝ = e '' S.extremePoints ℝ := by
  ext y; simp only [Set.mem_image, mem_extremePoints]; constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, fun a ha b hb ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩, rfl⟩
    obtain ⟨hea, heb⟩ := hy (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩
      ⟨c₁, c₂, hc₁, hc₂, hc12, by rw [← affineEquiv_map_combo e hc12, hcomb]⟩
    exact ⟨e.injective hea, e.injective heb⟩
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun _ ⟨a, ha, hau⟩ _ ⟨b, hb, hbv⟩ ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩
    subst hau hbv
    obtain ⟨hax, hbx⟩ := hxt a ha b hb ⟨c₁, c₂, hc₁, hc₂, hc12, e.injective
      (by rwa [affineEquiv_map_combo e hc12])⟩
    exact ⟨congrArg e hax, congrArg e hbx⟩

/-! ### 1-dimensional dyadic intervals (`Section 1` & `Section 6`, lines 979–983) -/

/-- Canonical $\mathbb{D}$-affine equivalence $\mathbb{D} \simeq \mathbb{D}^1$. -/
noncomputable def vec1Equiv : DyadicRat ≃ᵃ[DyadicRat] (Fin 1 → DyadicRat) where
  toFun t _ := t
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by rw [Fin.eq_zero i]
  linear :=
    { toFun := fun t _ ↦ t
      invFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  map_vadd' _ _ := rfl

private def mulSubEquiv (c cInv a : DyadicRat) (hinv : cInv * c = 1) :
    DyadicRat ≃ᵃ[DyadicRat] DyadicRat where
  toFun x := c * (x - a)
  invFun y := a + cInv * y
  left_inv x := by calc a + cInv * (c * (x - a)) = a + (cInv * c) * (x - a) := by ring
    _ = x := by rw [hinv, one_mul]; ring
  right_inv y := by calc c * (a + cInv * y - a) = (cInv * c) * y := by ring
    _ = y := by rw [hinv, one_mul]
  linear :=
    { toFun := fun x ↦ c * x
      invFun := fun y ↦ cInv * y
      map_add' := mul_add c
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by change cInv * (c * x) = x; rw [← mul_assoc, hinv, one_mul]
      right_inv := fun y ↦ by
        change c * (cInv * y) = y; rw [← mul_assoc, mul_comm c cInv, hinv, one_mul] }
  map_vadd' p v := by change c * ((v + p) - a) = c * v + c * (p - a); ring

/-- The standard unit dyadic interval $\mathbb{D}_1 = [0, 1] \cap \mathbb{D}$ is minimally
generated by 2 elements (`{0, 1}`). -/
theorem dyadicUnitInterval_isMinimallyGeneratedBy_one :
    IsMinimallyGeneratedBy (dyadicUnitInterval 1) 2 := by
  have heq : (dyadicClosedInterval (0 : DyadicRat) 1 : Set DyadicRat) =
      (dyadicUnitInterval 1 : Set DyadicRat) := by
    ext x; exact ⟨fun h ↦ ⟨h.1, by simpa using h.2⟩, fun h ↦ ⟨h.1, by simpa using h.2⟩⟩
  have hcl := (dyadicClosure_pair_eq_interval_iff (by norm_num : (0 : DyadicRat) < 1)).mpr (by simp)
  refine ⟨⟨{0, 1}, by norm_num, by simpa [heq] using hcl⟩, fun ⟨T, hTlt, hT⟩ ↦ ?_⟩
  have h2 := minGen_ge_two_of_two_mem (G := dyadicUnitInterval 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one hT; omega

/-- For any odd $k > 1$, the dyadic interval $\mathbb{D}_k = [0, k] \cap \mathbb{D}$ is
minimally generated by 3 elements (`{0, 1, k}`). -/
theorem dyadicUnitInterval_isMinimallyGeneratedBy_odd {k : ℕ} (hk_odd : Odd k) (hk_gt : 1 < k) :
    IsMinimallyGeneratedBy (dyadicUnitInterval k) 3 := by
  have hk_pos : 0 < k := by omega
  have h01 : (0 : DyadicRat) ≠ 1 := zero_ne_one
  have h0k : (0 : DyadicRat) ≠ (k : DyadicRat) := fun h ↦ by
    have : k = 0 := by exact_mod_cast (congrArg (fun d : DyadicRat ↦ (d : ℚ)) h).symm
    omega
  have h1k : (1 : DyadicRat) ≠ (k : DyadicRat) := fun h ↦ by
    have : k = 1 := by exact_mod_cast (congrArg (fun d : DyadicRat ↦ (d : ℚ)) h).symm
    omega
  have hcl : (dyadicClosure (({0, 1, (k : DyadicRat)} : Finset DyadicRat) : Set DyadicRat) :
      Set DyadicRat) = (dyadicUnitInterval k : Set DyadicRat) := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ by
      simpa using mem_dyadicClosure_zero_one_nat hk_pos hx.1 hx.2
    rw [SetLike.coe_subset_coe, dyadicClosure_le]; intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl, Nat.cast_nonneg k⟩
    · exact ⟨zero_le_one, by
        rw [← dyadicToReal_le_iff, map_one, map_natCast]; exact_mod_cast hk_pos⟩
    · exact ⟨Nat.cast_nonneg k, le_rfl⟩
  have hcard : ({0, 1, (k : DyadicRat)} : Finset DyadicRat).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0k]),
      Finset.card_insert_of_notMem (by simp [h1k]), Finset.card_singleton]
  refine ⟨⟨{0, 1, (k : DyadicRat)}, hcard, hcl⟩, fun ⟨T, hTlt, hT⟩ ↦ ?_⟩
  have h0k_in : (0 : DyadicRat) ∈ dyadicUnitInterval k ∧ (k : DyadicRat) ∈ dyadicUnitInterval k :=
    ⟨⟨le_rfl, Nat.cast_nonneg k⟩, ⟨Nat.cast_nonneg k, le_rfl⟩⟩
  have h2 := minGen_ge_two_of_two_mem h0k_in.1 h0k_in.2 h0k hT
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
  have hpair : ∀ x y : DyadicRat, x < y →
      (dyadicClosure (({x, y} : Finset DyadicRat) : Set DyadicRat) : Set DyadicRat) =
        (dyadicUnitInterval k : Set DyadicRat) → False := fun x y hxy hTxy ↦ by
    have hsub : (dyadicClosure ({x, y} : Set DyadicRat) : Set DyadicRat) ⊆
        (dyadicClosedInterval x y : Set DyadicRat) := by
      rw [SetLike.coe_subset_coe, dyadicClosure_le]
      rintro z (rfl | rfl) <;> [exact ⟨le_rfl, hxy.le⟩; exact ⟨hxy.le, le_rfl⟩]
    have hx0 : x = 0 := le_antisymm
      (hsub (by simpa using (Set.ext_iff.mp hTxy 0).mpr h0k_in.1)).1
      ((Set.ext_iff.mp hTxy x).mp (subset_dyadicClosure _ (by simp))).1
    have hyk : y = (k : DyadicRat) := le_antisymm
      ((Set.ext_iff.mp hTxy y).mp (subset_dyadicClosure _ (by simp))).2
      (hsub (by simpa using (Set.ext_iff.mp hTxy (k : DyadicRat)).mpr h0k_in.2)).2
    subst hx0 hyk
    have heq : (dyadicClosure ({0, (k : DyadicRat)} : Set DyadicRat) : Set DyadicRat) =
        (dyadicClosedInterval 0 (k : DyadicRat) : Set DyadicRat) := by
      ext z; have hz := Set.ext_iff.mp hTxy z
      simp only [Finset.coe_insert, Finset.coe_singleton] at hz; rw [hz]; rfl
    have hk_posD : (0 : DyadicRat) < (k : DyadicRat) := by
      rw [← dyadicToReal_lt_iff, map_zero, map_natCast]; exact_mod_cast hk_pos
    have hunit := (dyadicClosure_pair_eq_interval_iff hk_posD).mp heq; rw [sub_zero] at hunit
    exact not_isUnit_of_oddPart_ne_one (by rw [oddPart_eq_self_of_odd hk_odd]; omega) hunit
  rcases lt_or_gt_of_ne hab with h | h <;> [exact hpair a b h hT;
    exact hpair b a h (by simpa [Finset.pair_comm] using hT)]

private noncomputable def dyadicClosedInterval_equiv_of_mulSub {a b d : DyadicRat}
    {u uInv : DyadicRat} (hu_pos : 0 < u) (hinv : uInv * u = 1) (heq : u * (b - a) = d) :
    DyadicGroupoidEquiv (dyadicClosedInterval a b) (dyadicClosedInterval 0 d) :=
  let f := mulSubEquiv u uInv a hinv
  have himg : f '' (dyadicClosedInterval a b : Set DyadicRat) =
      (dyadicClosedInterval 0 d : Set DyadicRat) := by
    ext y; constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      refine ⟨mul_nonneg hu_pos.le (sub_nonneg.mpr hax), ?_⟩
      change u * (x - a) ≤ d; rw [← heq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxb a) hu_pos.le
    · rintro ⟨hy0, hyd⟩
      refine ⟨f.symm y, ⟨?_, ?_⟩, f.apply_symm_apply y⟩
      · have hmul : 0 ≤ u * (f.symm y - a) := by
          have : f (f.symm y) = y := f.apply_symm_apply y
          change u * (f.symm y - a) = y at this; rw [this]; exact hy0
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hu_pos)
      · have hmul : u * (f.symm y - a) ≤ u * (b - a) := by
          have : f (f.symm y) = y := f.apply_symm_apply y
          change u * (f.symm y - a) = y at this; rw [this, heq]; exact hyd
        exact (sub_le_sub_iff_right a).mp (le_of_mul_le_mul_left hmul hu_pos)
  dyadicGroupoidEquivOfAffineEquiv f himg

private noncomputable def dyadicClosedInterval_zero_nat_equiv_oddPart (m : ℕ) :
    DyadicGroupoidEquiv (dyadicClosedInterval 0 (m : DyadicRat))
      (dyadicUnitInterval (oddPart m)) :=
  let e_num := m.factorization 2; let c := dyadicHalf ^ e_num
  have hc_pos : (0 : DyadicRat) < c := by
    rw [← dyadicToReal_lt_iff, map_zero, map_pow, dyadicToReal_dyadicHalf]; positivity
  have hc_mul : c * ((m : DyadicRat) - 0) = (oddPart m : DyadicRat) := by
    rw [sub_zero, show (m : DyadicRat) = (2 : DyadicRat) ^ e_num * (oddPart m : DyadicRat)
      by exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self m 2).symm]
    dsimp [c]; rw [← mul_assoc, dyadicRat_dyadicHalf_pow_mul_two_pow, one_mul]
  let φ := dyadicClosedInterval_equiv_of_mulSub hc_pos
    (dyadicRat_two_pow_mul_dyadicHalf_pow e_num) hc_mul
  { toFun := fun x ↦ ⟨(φ x).1, (φ x).2⟩
    invFun := fun y ↦ φ.symm ⟨y.1, y.2⟩
    left_inv := fun x ↦ φ.left_inv x
    right_inv := fun y ↦ Subtype.ext (congrArg Subtype.val (φ.right_inv ⟨y.1, y.2⟩))
    map_mid' := fun x y ↦ Subtype.ext (by simpa using congrArg Subtype.val (φ.map_mid x y)) }

/-- Any closed dyadic interval `[a, b]` (`a < b`) is isomorphic as a `DyadicGroupoid` to
`dyadicUnitInterval k` for some positive odd integer `k`. -/
theorem dyadicClosedInterval_equiv_dyadicUnitInterval {a b : DyadicRat} (hab : a < b) :
    ∃ k : ℕ, Odd k ∧ 0 < k ∧
      Nonempty (DyadicGroupoidEquiv (dyadicClosedInterval a b) (dyadicUnitInterval k)) := by
  obtain ⟨z, n, hz⟩ := exists_int_div_two_pow (b - a)
  have hba0 : (0 : ℚ) < ((b - a : DyadicRat) : ℚ) := sub_pos.mpr (show (a : ℚ) < b from hab)
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hz_pos : 0 < z := (Int.cast_pos (R := ℚ)).mp (by
    have := mul_pos hba0 h2n_pos; rwa [hz, div_mul_cancel₀ _ h2n_pos.ne'] at this)
  lift z to ℕ using hz_pos.le
  have hz_nat_pos : 0 < z := by exact_mod_cast hz_pos
  have hc_pos : (0 : DyadicRat) < (2 : DyadicRat) ^ n := by
    rw [← dyadicToReal_lt_iff, map_zero, map_pow, map_ofNat]; positivity
  have hc_mul : (2 : DyadicRat) ^ n * (b - a) = (z : DyadicRat) := by
    apply dyadicRat_rat_eq
    change ((2 : DyadicRat) : ℚ) ^ n * ((b - a : DyadicRat) : ℚ) = (z : ℚ)
    have h2q : ((2 : DyadicRat) : ℚ) = 2 := rfl
    rw [h2q, hz, mul_div_cancel₀ _ h2n_pos.ne']; simp only [Int.cast_natCast]
  exact ⟨oddPart z, odd_oddPart hz_nat_pos, oddPart_pos hz_nat_pos,
    ⟨(dyadicClosedInterval_equiv_of_mulSub hc_pos (dyadicRat_dyadicHalf_pow_mul_two_pow n)
      hc_mul).trans (dyadicClosedInterval_zero_nat_equiv_oddPart z)⟩⟩

private lemma vec1Equiv_apply (t : DyadicRat) (i : Fin 1) : vec1Equiv t i = t := rfl

private lemma vec1Equiv_dyadicMid (a b : DyadicRat) :
    vec1Equiv (dyadicMid a b) = dyadicMid (vec1Equiv a) (vec1Equiv b) :=
  funext fun _ ↦ rfl

private lemma dyadicUnitInterval_image_vec1_contains_simplex {k : ℕ} (hk : 0 < k) :
    ∃ (a : Fin 1 → DyadicRat) (r : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a + dyadicHalf ^ r • stdDyadicSimplexVerts 1 j) : Set (Fin 1 → DyadicRat)) ⊆
      vec1Equiv '' (dyadicUnitInterval k : Set DyadicRat) := by
  let G : DyadicGroupoid (Fin 1 → DyadicRat) :=
    { carrier := vec1Equiv '' (dyadicUnitInterval k : Set DyadicRat)
      mid_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨dyadicMid u v,
        (dyadicUnitInterval k).mid_mem hu hv, (vec1Equiv_dyadicMid u v).symm⟩ }
  refine ⟨0, 0, ?_⟩
  change (dyadicClosure (Set.range fun j ↦
    0 + dyadicHalf ^ 0 • stdDyadicSimplexVerts 1 j) : Set (Fin 1 → DyadicRat)) ⊆
    (G : Set (Fin 1 → DyadicRat))
  rw [SetLike.coe_subset_coe, dyadicClosure_le]; rintro _ ⟨j, rfl⟩
  simp only [pow_zero, one_smul, zero_add]; fin_cases j
  · exact ⟨0, ⟨le_rfl, Nat.cast_nonneg k⟩, rfl⟩
  · exact ⟨1, ⟨zero_le_one, by rw [← dyadicToReal_le_iff, map_one, map_natCast]; exact_mod_cast hk⟩,
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl⟩

/-- Two dyadic intervals $\mathbb{D}_k = [0, k]$ and $\mathbb{D}_l = [0, l]$ with positive odd
lengths are isomorphic as `DyadicGroupoid`s if and only if $k = l$. -/
theorem dyadicUnitInterval_equiv_iff {k l : ℕ} (hk_odd : Odd k) (hk_pos : 0 < k)
    (hl_odd : Odd l) (hl_pos : 0 < l) :
    Nonempty (DyadicGroupoidEquiv (dyadicUnitInterval k) (dyadicUnitInterval l)) ↔ k = l := by
  constructor
  · rintro ⟨φ⟩
    let mkG : ℕ → DyadicGroupoid (Fin 1 → DyadicRat) := fun m ↦
      { carrier := vec1Equiv '' (dyadicUnitInterval m : Set DyadicRat)
        mid_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨dyadicMid a b,
          (dyadicUnitInterval m).mid_mem ha hb, (vec1Equiv_dyadicMid a b).symm⟩ }
    let Gk := mkG k; let Gl := mkG l
    let ek := dyadicGroupoidEquivOfAffineEquiv vec1Equiv (G₁ := dyadicUnitInterval k) (G₂ := Gk) rfl
    let el := dyadicGroupoidEquivOfAffineEquiv vec1Equiv (G₁ := dyadicUnitInterval l) (G₂ := Gl) rfl
    obtain ⟨e1, _, he1_img⟩ :=
      DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex one_pos
        (dyadicUnitInterval_image_vec1_contains_simplex hk_pos)
        (dyadicUnitInterval_image_vec1_contains_simplex hl_pos) ((ek.symm.trans φ).trans el)
    let e : DyadicRat ≃ᵃ[DyadicRat] DyadicRat := (vec1Equiv.trans e1).trans vec1Equiv.symm
    have he_img : e '' (dyadicUnitInterval k : Set DyadicRat) =
        (dyadicUnitInterval l : Set DyadicRat) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, hzeq⟩ := (he1_img ▸ ⟨vec1Equiv x, ⟨x, hx, rfl⟩, rfl⟩ :
          e1 (vec1Equiv x) ∈ (Gl : Set (Fin 1 → DyadicRat)))
        have : e x = z := by
          change vec1Equiv.symm (e1 (vec1Equiv x)) = z; rw [← hzeq, vec1Equiv.symm_apply_apply]
        rwa [this]
      · intro hy
        obtain ⟨u, ⟨x, hx, rfl⟩, hux⟩ := (Set.ext_iff.mp he1_img (vec1Equiv y)).mpr ⟨y, hy, rfl⟩
        exact ⟨x, hx, by
          change vec1Equiv.symm (e1 (vec1Equiv x)) = y; rw [hux, vec1Equiv.symm_apply_apply]⟩
    let c : DyadicRat := e.linear 1; let cInv : DyadicRat := e.linear.symm 1
    have hc_unit : IsUnit c := by
      have hlin : e.linear cInv = cInv * c := by
        simpa [smul_eq_mul, mul_one, mul_comm] using e.linear.map_smul cInv 1
      have h1 : cInv * c = 1 := by simpa [cInv, hlin] using e.linear.apply_symm_apply 1
      exact ⟨⟨c, cInv, by rw [mul_comm]; exact h1, h1⟩, rfl⟩
    have he_apply : ∀ x : DyadicRat, e x = e 0 + c * x := fun x ↦ by
      have hv := e.toAffineMap.linear_apply_vsub x 0
      have hlin : e.linear x = c * x := by
        simpa [smul_eq_mul, mul_one, mul_comm, c] using e.linear.map_smul x 1
      change e.linear (x - 0) = e x - e 0 at hv; rw [sub_zero, hlin] at hv; linarith
    have he_0 : e 0 ∈ dyadicUnitInterval l :=
      (Set.ext_iff.mp he_img (e 0)).mp ⟨0, ⟨le_rfl, Nat.cast_nonneg k⟩, rfl⟩
    have he_k : e (k : DyadicRat) ∈ dyadicUnitInterval l :=
      (Set.ext_iff.mp he_img (e (k : DyadicRat))).mp
        ⟨(k : DyadicRat), ⟨Nat.cast_nonneg k, le_rfl⟩, rfl⟩
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := (Set.ext_iff.mp he_img 0).mpr ⟨le_rfl, Nat.cast_nonneg l⟩
    obtain ⟨x₁, hx₁, hx₁_eq⟩ :=
      (Set.ext_iff.mp he_img (l : DyadicRat)).mpr ⟨Nat.cast_nonneg l, le_rfl⟩
    have hmul : c * (k : DyadicRat) = (l : DyadicRat) ∨
        c * (k : DyadicRat) = -((l : DyadicRat)) := by
      rcases lt_or_gt_of_ne hc_unit.ne_zero with hc_neg | hc_pos
      · right
        have he0 : e 0 = (l : DyadicRat) := le_antisymm he_0.2 (calc
          (l : DyadicRat) = e x₁ := hx₁_eq.symm
          _ ≤ e 0 := by rw [he_apply x₁, he_apply 0, mul_zero, add_zero]; nlinarith [hx₁.1])
        have hek : e (k : DyadicRat) = 0 := le_antisymm (calc
          e (k : DyadicRat) ≤ e x₀ := by rw [he_apply, he_apply x₀]; nlinarith [hx₀.2]
          _ = 0 := hx₀_eq) he_k.1
        have := congrArg (· - e 0) hek; rw [he_apply (k : DyadicRat), he0] at this; linarith
      · left
        have he0 : e 0 = 0 := le_antisymm (calc
          e 0 ≤ e x₀ := by rw [he_apply 0, he_apply x₀, mul_zero, add_zero]; nlinarith [hx₀.1]
          _ = 0 := hx₀_eq) he_0.1
        have hek : e (k : DyadicRat) = (l : DyadicRat) := le_antisymm he_k.2 (calc
          (l : DyadicRat) = e x₁ := hx₁_eq.symm
          _ ≤ e (k : DyadicRat) := by rw [he_apply x₁, he_apply (k : DyadicRat)]; nlinarith [hx₁.2])
        have := congrArg (· - e 0) hek; rw [he_apply (k : DyadicRat), he0] at this; linarith
    have hodd := oddPart_int_eq_of_isUnit_mul hc_unit (a := k) (b := l) hmul
    simpa [Int.natAbs_natCast, oddPart_eq_self_of_odd hk_odd,
      oddPart_eq_self_of_odd hl_odd] using hodd
  · rintro rfl; exact ⟨DyadicGroupoidEquiv.refl _⟩

/-- Every 1-dimensional dyadic semipolytope in $\mathbb{D}^1$ coincides with a nondegenerate
closed dyadic interval `[a, b]` (`a < b`). -/
theorem dyadicSemipolytope_dim_one_eq_closedInterval (S : Set (Fin 1 → DyadicRat))
    (hS : IsDyadicSemipolytope S) (hdim : dyadicDim S = 1) :
    ∃ a b : DyadicRat, a < b ∧
      S = vec1Equiv '' (dyadicClosedInterval a b : Set DyadicRat) := by
  let P := dyadicConvHull S; have hP := hS.isDyadicPolytope_convHull
  have hPdim : dyadicDim P = 1 := hS.dyadicDim_eq.symm.trans hdim
  obtain ⟨S_v, _, hSv_rc⟩ := hP.2.2
  have hSv_ne : S_v.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.coe_empty, Set.image_empty, convexHull_empty] at hSv_rc
    obtain ⟨p₀, hp₀⟩ := hP.1
    exact (hSv_rc ▸ subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩ : dyadicToRealVec 1 p₀ ∈ (∅ : Set _))
  let T : Finset DyadicRat := S_v.image (fun x ↦ x 0); have hT_ne : T.Nonempty := hSv_ne.image _
  let a := T.min' hT_ne; let b := T.max' hT_ne
  have hab_lt : a < b := by
    refine lt_of_le_of_ne (Finset.min'_le T b (Finset.max'_mem T hT_ne)) fun heq ↦ ?_
    have hSv1 : S_v.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ funext fun i ↦ by
      rw [Fin.eq_zero i]
      have hx' := Finset.mem_image_of_mem (fun z : Fin 1 → DyadicRat ↦ z 0) hx
      have hy' := Finset.mem_image_of_mem (fun z : Fin 1 → DyadicRat ↦ z 0) hy
      have := Finset.min'_le T _ hx'; have := Finset.le_max' T _ hx'
      have := Finset.min'_le T _ hy'; have := Finset.le_max' T _ hy'; linarith
    obtain ⟨x₀, hx₀⟩ := hSv_ne
    have hS_eq : (S_v : Set (Fin 1 → DyadicRat)) = {x₀} := by
      ext y; exact ⟨fun hy ↦ Finset.card_le_one.mp hSv1 y hy x₀ hx₀, fun hy ↦ hy ▸ hx₀⟩
    have hdim0 : dyadicDim P = 0 := by
      rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull, ← realConvHull_def,
        hSv_rc, hS_eq, Set.image_singleton, convexHull_singleton, direction_affineSpan,
        vectorSpan_singleton, finrank_bot]
    omega
  have hrc_eq : ∀ y : Fin 1 → ℝ, y ∈ realConvHull P ↔
      dyadicToReal a ≤ y 0 ∧ y 0 ≤ dyadicToReal b := fun y ↦ by
    rw [hSv_rc]; constructor
    · have h_hull_sub : convexHull ℝ (dyadicToRealVec 1 '' (S_v : Set (Fin 1 → DyadicRat))) ⊆
          (AffineMap.proj 0 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) ⁻¹'
            Set.Icc (dyadicToReal a) (dyadicToReal b) :=
        convexHull_min (fun _ ⟨s, hs, hseq⟩ ↦ by
          subst hseq
          have hsT := Finset.mem_image_of_mem (fun x : Fin 1 → DyadicRat ↦ x 0) hs
          change (dyadicToRealVec 1 s) 0 ∈ Set.Icc (dyadicToReal a) (dyadicToReal b)
          rw [dyadicToRealVec_apply]
          exact ⟨dyadicToReal_le_iff.mpr (Finset.min'_le T _ hsT),
            dyadicToReal_le_iff.mpr (Finset.le_max' T _ hsT)⟩)
          ((convex_Icc (dyadicToReal a) (dyadicToReal b)).affine_preimage
            (AffineMap.proj 0 : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ))
      exact fun hy ↦ h_hull_sub hy
    · rintro ⟨hy1, hy2⟩
      obtain ⟨xa, hxaSv, hxa⟩ := Finset.mem_image.mp (Finset.min'_mem T hT_ne)
      obtain ⟨xb, hxbSv, hxb⟩ := Finset.mem_image.mp (Finset.max'_mem T hT_ne)
      have hpa : dyadicToRealVec 1 (vec1Equiv a) ∈
          convexHull ℝ (dyadicToRealVec 1 '' (S_v : Set (Fin 1 → DyadicRat))) :=
        subset_convexHull ℝ _ ⟨xa, hxaSv, funext fun i ↦ by
          rw [Fin.eq_zero i, dyadicToRealVec_apply, dyadicToRealVec_apply, vec1Equiv_apply, hxa]⟩
      have hpb : dyadicToRealVec 1 (vec1Equiv b) ∈
          convexHull ℝ (dyadicToRealVec 1 '' (S_v : Set (Fin 1 → DyadicRat))) :=
        subset_convexHull ℝ _ ⟨xb, hxbSv, funext fun i ↦ by
          rw [Fin.eq_zero i, dyadicToRealVec_apply, dyadicToRealVec_apply, vec1Equiv_apply, hxb]⟩
      have hdiff : 0 < dyadicToReal b - dyadicToReal a := by
        rw [sub_pos, dyadicToReal_lt_iff]; exact hab_lt
      let lam := (y 0 - dyadicToReal a) / (dyadicToReal b - dyadicToReal a)
      have hy_seg : y = (1 - lam) • dyadicToRealVec 1 (vec1Equiv a) +
          lam • dyadicToRealVec 1 (vec1Equiv b) := by
        ext i; rw [Fin.eq_zero i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
          smul_eq_mul, dyadicToRealVec_apply, dyadicToRealVec_apply, vec1Equiv_apply,
          vec1Equiv_apply]
        dsimp only [lam]; field_simp [hdiff.ne']; ring
      rw [hy_seg]
      exact (convex_convexHull ℝ _) hpa hpb
        (sub_nonneg.mpr ((div_le_one hdiff).mpr (by linarith)))
        (div_nonneg (by linarith) hdiff.le) (by ring)
  have ext_pt : ∀ c : DyadicRat, (c = a ∨ c = b) → vec1Equiv c ∈ S := fun c hc ↦ by
    have h_ext : dyadicToRealVec 1 (vec1Equiv c) ∈ (realConvHull P).extremePoints ℝ := by
      rw [mem_extremePoints]
      refine ⟨(hrc_eq _).mpr ?_, fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩
      · rw [dyadicToRealVec_apply, vec1Equiv_apply]
        rcases hc with rfl | rfl <;>
          [exact ⟨le_rfl, (dyadicToReal_lt_iff.mpr hab_lt).le⟩;
            exact ⟨(dyadicToReal_lt_iff.mpr hab_lt).le, le_rfl⟩]
      · obtain ⟨hx1, hx2⟩ := (hrc_eq x).mp hx; obtain ⟨hy1, hy2⟩ := (hrc_eq y).mp hy
        have h0 : c₁ * x 0 + c₂ * y 0 = dyadicToReal c := by
          have := congrFun hcomb 0
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
            vec1Equiv_apply] using this
        have hc12' : c₁ * dyadicToReal c + c₂ * dyadicToReal c = dyadicToReal c := by
          rw [← add_mul, hc12, one_mul]
        have hxeq : x 0 = dyadicToReal c := by
          rcases hc with rfl | rfl
          · rcases lt_trichotomy (x 0) (dyadicToReal a) with hlt | heq | hgt
            · exact absurd hlt (not_lt_of_ge hx1)
            · exact heq
            · have := mul_lt_mul_of_pos_left hgt hc₁
              have := mul_le_mul_of_nonneg_left hy1 hc₂.le; linarith
          · rcases lt_trichotomy (x 0) (dyadicToReal b) with hlt | heq | hgt
            · have := mul_lt_mul_of_pos_left hlt hc₁
              have := mul_le_mul_of_nonneg_left hy2 hc₂.le; linarith
            · exact heq
            · exact absurd hgt (not_lt_of_ge hx2)
        have hyeq : y 0 = dyadicToReal c := by
          have : c₂ * y 0 = c₂ * dyadicToReal c := by rw [hxeq] at h0; linarith
          exact mul_left_cancel₀ hc₂.ne' this
        exact ⟨funext fun i ↦ by
            rw [Fin.eq_zero i, dyadicToRealVec_apply, vec1Equiv_apply]; exact hxeq,
          funext fun i ↦ by
            rw [Fin.eq_zero i, dyadicToRealVec_apply, vec1Equiv_apply]; exact hyeq⟩
    obtain ⟨w, hwS, hw⟩ := hS.extremePoints_subset (realConvHull_dyadicConvHull S ▸ h_ext)
    rwa [← dyadicToRealVec_injective 1 hw]
  refine ⟨a, b, hab_lt, Set.Subset.antisymm ?_ ?_⟩
  · intro x hxS
    have hxr := (hrc_eq (dyadicToRealVec 1 x)).mp
      (subset_convexHull ℝ _ ⟨x, hS.subset_convHull hxS, rfl⟩)
    exact ⟨x 0, ⟨dyadicToReal_le_iff.mp hxr.1, dyadicToReal_le_iff.mp hxr.2⟩,
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl⟩
  · rintro _ ⟨t, ⟨hta, htb⟩, rfl⟩
    rcases eq_or_lt_of_le hta with rfl | hta_lt; · exact ext_pt a (Or.inl rfl)
    rcases eq_or_lt_of_le htb with rfl | htb_lt; · exact ext_pt b (Or.inr rfl)
    obtain ⟨_, _, _, _, hPaff, _, _, _, _⟩ := exists_dyadicInterior_simplex one_pos hP hPdim
    have hPspan : affineSpan ℝ (realConvHull P) = ⊤ := by
      obtain ⟨p₀, hp₀⟩ := hP.1
      have hp0R : dyadicToRealVec 1 p₀ ∈ realConvHull P := by
        rw [realConvHull_def]; exact subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩
      rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin 1 → ℝ)
        (Fin 1 → ℝ) ⟨dyadicToRealVec 1 p₀, hp0R⟩, ← direction_affineSpan, realConvHull_def,
        affineSpan_convexHull, direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hPdim, Module.finrank_fin_fun])
    apply hS.dyadicInterior_subset
    rw [hS.dyadicInterior_eq, mem_dyadicInterior_iff,
      mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hPspan]
    refine ⟨hPaff ▸ AffineSubspace.mem_top _ _ _, ?_⟩
    let U : Set (Fin 1 → ℝ) := (fun y : Fin 1 → ℝ ↦ y 0) ⁻¹'
      Set.Ioo (dyadicToReal a) (dyadicToReal b)
    have hU : IsOpen U := isOpen_Ioo.preimage (continuous_apply 0)
    refine interior_mono (fun y (hy : y ∈ U) ↦ (hrc_eq y).mpr ⟨hy.1.le, hy.2.le⟩) ?_
    rw [hU.interior_eq]
    show (dyadicToRealVec 1 (vec1Equiv t)) ∈ U
    rw [Set.mem_preimage, dyadicToRealVec_apply, vec1Equiv_apply]
    exact ⟨dyadicToReal_lt_iff.mpr hta_lt, dyadicToReal_lt_iff.mpr htb_lt⟩

/-- Every nonempty finitely generated subgroupoid `G` of $\mathbb{D}^p$ with `dyadicDim G = 1`
is isomorphic as a `DyadicGroupoid` to `dyadicUnitInterval k` for a unique positive odd integer
`k`. -/
theorem finset_dyadicClosure_dim_one_equiv_unitInterval {p : ℕ}
    (X : Finset (Fin p → DyadicRat))
    (hdim : dyadicDim (dyadicClosure (X : Set (Fin p → DyadicRat)) :
      Set (Fin p → DyadicRat)) = 1) :
    ∃! k : ℕ, Odd k ∧ 0 < k ∧
      Nonempty (DyadicGroupoidEquiv (dyadicClosure (X : Set (Fin p → DyadicRat)))
        (dyadicUnitInterval k)) := by
  have hXne : X.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.coe_empty, dyadicClosure_empty, dyadicDim_def, Set.image_empty,
      vectorSpan_empty, finrank_bot] at hdim; omega
  obtain ⟨n, S, hS, hdim_n, ⟨φ₁⟩⟩ := exists_semipolytope_equiv_of_finset_dyadicClosure X hXne
  have hn1 : n = 1 := hdim_n.trans hdim; subst hn1
  have hSdim : dyadicDim S = 1 := by
    apply le_antisymm (dyadicDim_le S)
    have hG_nontriv : ∃ x y : dyadicClosure (X : Set (Fin p → DyadicRat)), x ≠ y := by
      by_contra hsub; push Not at hsub
      have hcard : (dyadicClosure (X : Set (Fin p → DyadicRat)) :
          Set (Fin p → DyadicRat)).Subsingleton :=
        fun a ha b hb ↦ congrArg Subtype.val (hsub ⟨a, ha⟩ ⟨b, hb⟩)
      have hbot : vectorSpan ℝ (dyadicToRealVec p ''
          (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat))) = ⊥ := by
        rw [vectorSpan_def, Submodule.span_eq_bot]
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; dsimp only; rw [hcard ha hb, vsub_self]
      have hdim0 : dyadicDim (dyadicClosure (X : Set (Fin p → DyadicRat)) :
          Set (Fin p → DyadicRat)) = 0 := by rw [dyadicDim_def, hbot, finrank_bot]
      omega
    obtain ⟨x, y, hxy⟩ := hG_nontriv
    have hdiff_ne : dyadicToRealVec 1 (φ₁ x).1 -ᵥ dyadicToRealVec 1 (φ₁ y).1 ≠ 0 := fun h0 ↦
      hxy (φ₁.injective (Subtype.ext (dyadicToRealVec_injective 1 (sub_eq_zero.mp h0))))
    have hne_bot : vectorSpan ℝ (dyadicToRealVec 1 '' S) ≠ ⊥ := fun hbot ↦
      hdiff_ne (by
        have h1 : dyadicToRealVec 1 (φ₁ x).1 ∈ dyadicToRealVec 1 '' S := ⟨(φ₁ x).1, (φ₁ x).2, rfl⟩
        have h2 : dyadicToRealVec 1 (φ₁ y).1 ∈ dyadicToRealVec 1 '' S := ⟨(φ₁ y).1, (φ₁ y).2, rfl⟩
        have hmem := vsub_mem_vectorSpan ℝ h1 h2; rwa [hbot] at hmem)
    rw [dyadicDim_def]; exact Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
  obtain ⟨a, b, hab, hSeq⟩ := dyadicSemipolytope_dim_one_eq_closedInterval S hS hSdim
  obtain ⟨k, hk_odd, hk_pos, ⟨φ₃⟩⟩ := dyadicClosedInterval_equiv_dyadicUnitInterval hab
  let G_int : DyadicGroupoid (Fin 1 → DyadicRat) :=
    { carrier := vec1Equiv '' (dyadicClosedInterval a b : Set DyadicRat)
      mid_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact ⟨dyadicMid u v,
        (dyadicClosedInterval a b).mid_mem hu hv, (vec1Equiv_dyadicMid u v).symm⟩ }
  let φ₂ : DyadicGroupoidEquiv hS.toDyadicGroupoid G_int :=
    { toFun := fun x ↦ ⟨x.1, hSeq ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, hSeq.symm ▸ y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mid' := fun _ _ ↦ rfl }
  let φ_back := (dyadicGroupoidEquivOfAffineEquiv vec1Equiv (G₁ := dyadicClosedInterval a b)
    (G₂ := G_int) rfl).symm
  refine ⟨k, ⟨hk_odd, hk_pos, ⟨((φ₁.trans φ₂).trans φ_back).trans φ₃⟩⟩, ?_⟩
  intro l ⟨hl_odd, hl_pos, ⟨ψ⟩⟩
  exact ((dyadicUnitInterval_equiv_iff hk_odd hk_pos hl_odd hl_pos).mp
    ⟨(((φ₁.trans φ₂).trans φ_back).trans φ₃).symm.trans ψ⟩).symm

/-- Every finitely generated subgroupoid `G` of `DyadicRat` with `dyadicDim (vec1Equiv '' G) = 1`
is isomorphic as a `DyadicGroupoid` to `dyadicUnitInterval k` for a unique positive odd integer
`k`. -/
theorem dyadicRat_finset_dyadicClosure_equiv_unitInterval (X : Finset DyadicRat)
    (hdim : dyadicDim (vec1Equiv ''
      (dyadicClosure (X : Set DyadicRat) : Set DyadicRat)) = 1) :
    ∃! k : ℕ, Odd k ∧ 0 < k ∧
      Nonempty (DyadicGroupoidEquiv (dyadicClosure (X : Set DyadicRat))
        (dyadicUnitInterval k)) := by
  classical
  let X1 : Finset (Fin 1 → DyadicRat) := X.image vec1Equiv
  have himg_eq : (dyadicClosure (X1 : Set (Fin 1 → DyadicRat)) : Set (Fin 1 → DyadicRat)) =
      vec1Equiv '' (dyadicClosure (X : Set DyadicRat) : Set DyadicRat) := by
    have hcoe : (X1 : Set (Fin 1 → DyadicRat)) = vec1Equiv.toAffineMap '' (X : Set DyadicRat) := by
      simp [X1, Finset.coe_image]
    rw [hcoe, ← image_dyadicClosure_affine vec1Equiv.toAffineMap]; rfl
  obtain ⟨k, ⟨hk_odd, hk_pos, ⟨φ⟩⟩, huniq⟩ :=
    finset_dyadicClosure_dim_one_equiv_unitInterval X1 (himg_eq ▸ hdim)
  let e_iso := dyadicGroupoidEquivOfAffineEquiv vec1Equiv himg_eq.symm
  exact ⟨k, ⟨hk_odd, hk_pos, ⟨e_iso.trans φ⟩⟩,
    fun l ⟨hl_odd, hl_pos, ⟨ψ⟩⟩ ↦ huniq l ⟨hl_odd, hl_pos, ⟨e_iso.symm.trans ψ⟩⟩⟩

/-! ### 2D dyadic affine maps, `oddPart` invariants, triangles, and integer segments -/

/-- Two-dimensional determinant $u_0 v_1 - v_0 u_1$ over `DyadicRat`. -/
def det2 (u v : Fin 2 → DyadicRat) : DyadicRat := u 0 * v 1 - v 0 * u 1

/-- Two-dimensional determinant $u_0 v_1 - v_0 u_1$ over `ℝ`. -/
def det2R (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - v 0 * u 1

/-- Compatibility of `det2` and `det2R` under `dyadicToRealVec 2`. -/
theorem dyadicToReal_det2_sub (v₀ v₁ v₂ : Fin 2 → DyadicRat) :
    dyadicToReal (det2 (v₁ - v₀) (v₂ - v₀)) =
      det2R (dyadicToRealVec 2 v₁ - dyadicToRealVec 2 v₀)
        (dyadicToRealVec 2 v₂ - dyadicToRealVec 2 v₀) := by
  simp [det2, det2R, map_sub, map_mul]

/-- Linear automorphism of $\mathbb{D}^2$ given by a $2 \times 2$ matrix with unit determinant. -/
noncomputable def linEquivOfMat2 (a b c d : DyadicRat) (hdet : IsUnit (a * d - b * c)) :
    (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat) :=
  let di : DyadicRat := (hdet.unit⁻¹ : DyadicRatˣ)
  have hdi : di * (a * d - b * c) = 1 := hdet.unit.inv_mul
  { toFun := fun v ↦ ![a * v 0 + b * v 1, c * v 0 + d * v 1]
    invFun := fun w ↦ ![di * (d * w 0 - b * w 1), di * (-c * w 0 + a * w 1)]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
    left_inv := fun v ↦ by
      have h0 : di * (d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1)) = v 0 := by
        linear_combination (v 0) * hdi
      have h1 : di * (-c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1)) = v 1 := by
        linear_combination (v 1) * hdi
      apply funext; intro i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp <;>
        [exact h0; exact h1]
    right_inv := fun w ↦ by
      have h0 : a * (di * (d * w 0 - b * w 1)) + b * (di * (-c * w 0 + a * w 1)) = w 0 := by
        linear_combination (w 0) * hdi
      have h1 : c * (di * (d * w 0 - b * w 1)) + d * (di * (-c * w 0 + a * w 1)) = w 1 := by
        linear_combination (w 1) * hdi
      apply funext; intro i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp <;>
        [exact h0; exact h1] }

/-- Linear automorphism `linEquivOfMat2` viewed as a `DyadicAffineEquiv 2` fixing the origin. -/
noncomputable def affineEquivOfMat2 (a b c d : DyadicRat)
    (hdet : IsUnit (a * d - b * c)) : DyadicAffineEquiv 2 :=
  (linEquivOfMat2 a b c d hdet).toAffineEquiv

/-- Translation by `t` in $\mathbb{D}^2$ as a `DyadicAffineEquiv 2`. -/
noncomputable def translateEquiv2 (t : Fin 2 → DyadicRat) : DyadicAffineEquiv 2 :=
  AffineEquiv.vaddConst DyadicRat t

/-- Determinant multiplicativity for a $\mathbb{D}$-linear automorphism of $\mathbb{D}^2$. -/
theorem det2_linEquiv_mul (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat))
    (u v : Fin 2 → DyadicRat) :
    det2 (L u) (L v) = det2 (L ![1, 0]) (L ![0, 1]) * det2 u v := by
  have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hu, hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Every $\mathbb{D}$-linear automorphism of $\mathbb{D}^2$ has unit determinant in `DyadicRat`. -/
theorem isUnit_det2_linEquiv (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat)) :
    IsUnit (det2 (L ![1, 0]) (L ![0, 1])) := by
  let invD := det2 (L.symm ![1, 0]) (L.symm ![0, 1])
  have h1 : invD * det2 (L ![1, 0]) (L ![0, 1]) = 1 := by
    dsimp [invD]
    rw [← det2_linEquiv_mul L.symm, L.symm_apply_apply, L.symm_apply_apply]; simp [det2]
  exact ⟨⟨det2 (L ![1, 0]) (L ![0, 1]), invD, by rw [mul_comm]; exact h1, h1⟩, rfl⟩

private lemma oddPart_gcd_dvd_of_linMap (L : (Fin 2 → DyadicRat) →ₗ[DyadicRat] (Fin 2 → DyadicRat))
    {v₀ v₁ w₀ w₁ : ℤ} (hL : L ![(v₀ : DyadicRat), v₁] = ![(w₀ : DyadicRat), w₁]) :
    oddPart (Int.gcd v₀ v₁) ∣ oddPart (Int.gcd w₀ w₁) := by
  obtain ⟨z₁₁, k₁₁, h₁₁⟩ := exists_int_div_two_pow (L ![1, 0] 0)
  obtain ⟨z₁₂, k₁₂, h₁₂⟩ := exists_int_div_two_pow (L ![0, 1] 0)
  obtain ⟨z₂₁, k₂₁, h₂₁⟩ := exists_int_div_two_pow (L ![1, 0] 1)
  obtain ⟨z₂₂, k₂₂, h₂₂⟩ := exists_int_div_two_pow (L ![0, 1] 1)
  let K := max k₁₁ (max k₁₂ (max k₂₁ k₂₂))
  have clr : ∀ (x : DyadicRat) (z : ℤ) (r : ℕ), (x : ℚ) = (z : ℚ) / 2 ^ r → r ≤ K →
      ∃ a : ℤ, (2 : DyadicRat) ^ K * x = (a : DyadicRat) := fun x z r hx hrK ↦
    ⟨z * 2 ^ (K - r), dyadicRat_rat_eq (by
      have h2r : (2 : ℚ) ^ r ≠ 0 := by positivity
      calc ((2 : DyadicRat) ^ K * x : ℚ)
          = (2 : ℚ) ^ r * (2 : ℚ) ^ (K - r) * ((z : ℚ) / 2 ^ r) := by
            have hK : r + (K - r) = K := Nat.add_sub_cancel' hrK
            change (2 : ℚ) ^ K * (x : ℚ) = _; rw [hx]; conv_lhs => rw [← hK, pow_add]
        _ = ((z * 2 ^ (K - r) : ℤ) : ℚ) := by push_cast; field_simp [h2r])⟩
  obtain ⟨a₁₁, h11⟩ := clr _ z₁₁ k₁₁ h₁₁ (le_max_left _ _)
  obtain ⟨a₁₂, h12⟩ := clr _ z₁₂ k₁₂ h₁₂ (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨a₂₁, h21⟩ :=
    clr _ z₂₁ k₂₁ h₂₁ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨a₂₂, h22⟩ :=
    clr _ z₂₂ k₂₂ h₂₂ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hvec : ![(v₀ : DyadicRat), v₁] =
      (v₀ : DyadicRat) • ![1, 0] + (v₁ : DyadicRat) • ![0, 1] := by ext i; fin_cases i <;> simp
  have hL' : (2 : DyadicRat) ^ K • L ![(v₀ : DyadicRat), v₁] =
      (v₀ : DyadicRat) • ((2 : DyadicRat) ^ K • L ![1, 0]) +
      (v₁ : DyadicRat) • ((2 : DyadicRat) ^ K • L ![0, 1]) := by
    conv_lhs => rw [hvec, map_add, map_smul, map_smul, smul_add,
      smul_comm ((2 : DyadicRat) ^ K), smul_comm ((2 : DyadicRat) ^ K)]
  have hw0 : (2 : ℤ) ^ K * w₀ = a₁₁ * v₀ + a₁₂ * v₁ := by
    have hj := congrArg (fun x : Fin 2 → DyadicRat ↦ x 0) hL'
    rw [hL] at hj; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h11, h12,
      Matrix.cons_val_zero] at hj
    have hd : (((2 : ℤ) ^ K * w₀ : ℤ) : DyadicRat) = ((a₁₁ * v₀ + a₁₂ * v₁ : ℤ) : DyadicRat) := by
      push_cast; linear_combination hj
    exact Int.cast_injective hd
  have hw1 : (2 : ℤ) ^ K * w₁ = a₂₁ * v₀ + a₂₂ * v₁ := by
    have hj := congrArg (fun x : Fin 2 → DyadicRat ↦ x 1) hL'
    rw [hL] at hj; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h21, h22,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hj
    have hd : (((2 : ℤ) ^ K * w₁ : ℤ) : DyadicRat) = ((a₂₁ * v₀ + a₂₂ * v₁ : ℤ) : DyadicRat) := by
      push_cast; linear_combination hj
    exact Int.cast_injective hd
  have hdvd0 : (Int.gcd v₀ v₁ : ℤ) ∣ (2 : ℤ) ^ K * w₀ := hw0 ▸
    dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left v₀ v₁) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right v₀ v₁) _)
  have hdvd1 : (Int.gcd v₀ v₁ : ℤ) ∣ (2 : ℤ) ^ K * w₁ := hw1 ▸
    dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left v₀ v₁) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right v₀ v₁) _)
  have hdvd_nat : Int.gcd v₀ v₁ ∣ 2 ^ K * Int.gcd w₀ w₁ := by
    have hN : Int.gcd v₀ v₁ ∣ Int.gcd ((2 : ℤ) ^ K * w₀) ((2 : ℤ) ^ K * w₁) := by
      exact_mod_cast Int.dvd_coe_gcd hdvd0 hdvd1
    simpa [Int.gcd_mul_left, Int.natAbs_pow] using hN
  have h1 := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd_nat 2
  rwa [Nat.ordCompl_self_pow_mul _ K Nat.prime_two] at h1

/-- Any $\mathbb{D}$-linear automorphism of $\mathbb{D}^2$ preserves `oddPart (Int.gcd v₀ v₁)` on
integer vectors. -/
theorem oddPart_gcd_invariant_linEquiv
    (L : (Fin 2 → DyadicRat) ≃ₗ[DyadicRat] (Fin 2 → DyadicRat))
    {v₀ v₁ w₀ w₁ : ℤ} (hL : L ![(v₀ : DyadicRat), v₁] = ![(w₀ : DyadicRat), w₁]) :
    oddPart (Int.gcd v₀ v₁) = oddPart (Int.gcd w₀ w₁) :=
  Nat.dvd_antisymm (oddPart_gcd_dvd_of_linMap L.toLinearMap hL)
    (oddPart_gcd_dvd_of_linMap L.symm.toLinearMap
      (by rw [← hL]; exact L.symm_apply_apply ![(v₀ : DyadicRat), v₁]))

private lemma det2_perm_abs (w₀ w₁ w₂ a b c : Fin 2 → DyadicRat)
    (ha : a = w₀ ∨ a = w₁ ∨ a = w₂) (hb : b = w₀ ∨ b = w₁ ∨ b = w₂)
    (hc : c = w₀ ∨ c = w₁ ∨ c = w₂) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det2 (b - a) (c - a) = det2 (w₁ - w₀) (w₂ - w₀) ∨
      det2 (b - a) (c - a) = -det2 (w₁ - w₀) (w₂ - w₀) := by
  have e021 : det2 (w₂ - w₀) (w₁ - w₀) = -det2 (w₁ - w₀) (w₂ - w₀) := by
    simp only [det2, Pi.sub_apply]; ring
  have e102 : det2 (w₀ - w₁) (w₂ - w₁) = -det2 (w₁ - w₀) (w₂ - w₀) := by
    simp only [det2, Pi.sub_apply]; ring
  have e120 : det2 (w₂ - w₁) (w₀ - w₁) = det2 (w₁ - w₀) (w₂ - w₀) := by
    simp only [det2, Pi.sub_apply]; ring
  have e201 : det2 (w₀ - w₂) (w₁ - w₂) = det2 (w₁ - w₀) (w₂ - w₀) := by
    simp only [det2, Pi.sub_apply]; ring
  have e210 : det2 (w₁ - w₂) (w₀ - w₂) = -det2 (w₁ - w₀) (w₂ - w₀) := by
    simp only [det2, Pi.sub_apply]; ring
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | exact Or.inl rfl | exact Or.inl e120 | exact Or.inl e201
    | exact Or.inr e021 | exact Or.inr e102 | exact Or.inr e210

/-- Any `DyadicAffineEquiv 2` mapping `{v₀, v₁, v₂}` onto `{w₀, w₁, w₂}` preserves the odd part
of an integer triangle determinant. -/
theorem oddPart_det2_invariant_of_affineEquiv (e : DyadicAffineEquiv 2)
    {v₀ v₁ v₂ w₀ w₁ w₂ : Fin 2 → DyadicRat} (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (he : e '' ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)) = {w₀, w₁, w₂})
    {d₁ d₂ : ℤ} (hd₁ : det2 (v₁ - v₀) (v₂ - v₀) = (d₁ : DyadicRat))
    (hd₂ : det2 (w₁ - w₀) (w₂ - w₀) = (d₂ : DyadicRat)) :
    oddPart d₁.natAbs = oddPart d₂.natAbs := by
  have hmem : ∀ x ∈ ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)),
      e x = w₀ ∨ e x = w₁ ∨ e x = w₂ := fun x hx ↦ by
    have hx' : e x ∈ ({w₀, w₁, w₂} : Set (Fin 2 → DyadicRat)) := he ▸ ⟨x, hx, rfl⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx'
  have hperm := det2_perm_abs w₀ w₁ w₂ (e v₀) (e v₁) (e v₂)
    (hmem v₀ (by simp)) (hmem v₁ (by simp)) (hmem v₂ (by simp))
    (fun h ↦ hv₀₁ (e.injective h)) (fun h ↦ hv₀₂ (e.injective h)) (fun h ↦ hv₁₂ (e.injective h))
  have hsub : ∀ p q : Fin 2 → DyadicRat, e p - e q = e.linear (p - q) := fun p q ↦
    (e.toAffineMap.linear_apply_vsub p q).symm
  rw [hsub v₁ v₀, hsub v₂ v₀, det2_linEquiv_mul e.linear, hd₁, hd₂] at hperm
  exact oddPart_int_eq_of_isUnit_mul (isUnit_det2_linEquiv e.linear) hperm

/-- Three points `v₀, v₁, v₂` in $\mathbb{D}^2$ are affinely independent iff
`det2 (v₁ - v₀) (v₂ - v₀) ≠ 0`. -/
theorem affineIndependent_iff_det2_ne_zero (v₀ v₁ v₂ : Fin 2 → DyadicRat) :
    AffineIndependent DyadicRat ![v₀, v₁, v₂] ↔ det2 (v₁ - v₀) (v₂ - v₀) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub DyadicRat ![v₀, v₁, v₂] 0]
  dsimp only [Matrix.cons_val_zero]
  let e : {x : Fin 3 // x ≠ 0} ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 1 then 0 else 1,
      invFun := fun j ↦ if j = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩,
      left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi ⊢,
      right_inv := fun j ↦ by fin_cases j <;> simp }
  have hcomp : (fun i : {x : Fin 3 // x ≠ 0} ↦ ![v₀, v₁, v₂] i.1 -ᵥ v₀) =
      ![v₁ - v₀, v₂ - v₀] ∘ e := by
    ext ⟨i, hi⟩ k; fin_cases i <;> simp [e, vsub_eq_sub] at hi ⊢
  rw [hcomp, linearIndependent_equiv e, Fintype.linearIndependent_iff]; constructor
  · intro hlin hdet
    have hdet' : (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₂ 0 - v₀ 0) * (v₁ 1 - v₀ 1) = 0 := hdet
    have hc1 := hlin ![(v₂ - v₀) 1, -(v₁ - v₀) 1] (by
      rw [Fin.sum_univ_two]; apply funext; intro i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
      · linear_combination hdet'
      · ring)
    have hc0 := hlin ![(v₂ - v₀) 0, -(v₁ - v₀) 0] (by
      rw [Fin.sum_univ_two]; apply funext; intro i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
      · ring
      · linear_combination -hdet')
    have ha0 : v₁ - v₀ = 0 := funext fun i ↦ by
      fin_cases i <;> [exact neg_eq_zero.mp (by simpa using hc0 1);
        exact neg_eq_zero.mp (by simpa using hc1 1)]
    have h10 : ∑ i : Fin 2, (![1, 0] : Fin 2 → DyadicRat) i • ![v₁ - v₀, v₂ - v₀] i = 0 := by
      rw [Fin.sum_univ_two]; simp [ha0]
    have hc := hlin (![1, 0] : Fin 2 → DyadicRat) h10 0
    exact (one_ne_zero : (1 : DyadicRat) ≠ 0) hc
  · intro hdet g hsum i; rw [Fin.sum_univ_two] at hsum
    have h0 : g 0 * det2 (v₁ - v₀) (v₂ - v₀) = 0 := calc
      g 0 * det2 (v₁ - v₀) (v₂ - v₀) = det2 (g 0 • ![(v₁ - v₀), (v₂ - v₀)] 0 +
          g 1 • ![(v₁ - v₀), (v₂ - v₀)] 1) (v₂ - v₀) := by simp [det2]; ring
      _ = det2 0 (v₂ - v₀) := by rw [hsum]
      _ = 0 := by simp [det2]
    have h1 : g 1 * det2 (v₁ - v₀) (v₂ - v₀) = 0 := calc
      g 1 * det2 (v₁ - v₀) (v₂ - v₀) = det2 (v₁ - v₀) (g 0 • ![(v₁ - v₀), (v₂ - v₀)] 0 +
          g 1 • ![(v₁ - v₀), (v₂ - v₀)] 1) := by simp [det2]; ring
      _ = det2 (v₁ - v₀) 0 := by rw [hsum]
      _ = 0 := by simp [det2]
    fin_cases i <;> [exact (mul_eq_zero.mp h0).resolve_right hdet;
      exact (mul_eq_zero.mp h1).resolve_right hdet]

private noncomputable def triAffineEquivR (v₀ v₁ v₂ : Fin 2 → ℝ)
    (hdet : det2R (v₁ - v₀) (v₂ - v₀) ≠ 0) : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
  let d₁ := v₁ - v₀; let d₂ := v₂ - v₀; let D := det2R d₁ d₂
  let hD : d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1 ≠ 0 := hdet
  let hD' : d₂ 1 * d₁ 0 - d₂ 0 * d₁ 1 ≠ 0 := fun h ↦ hD (by linear_combination h)
  let hD'' : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 ≠ 0 := fun h ↦ hD (by linear_combination h)
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y ↦ y 0 • d₁ + y 1 • d₂
      invFun := fun z ↦ ![det2R z d₂ / D, det2R d₁ z / D]
      map_add' := fun a b ↦ by ext i; simp [add_mul]; ring
      map_smul' := fun r a ↦ by ext i; simp [smul_eq_mul]; ring
      left_inv := fun y ↦ by
        ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp only [det2R, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp [hD, hD', hD''] <;> ring
      right_inv := fun z ↦ by
        ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · change (det2R z d₂ / D) * d₁ 0 + (det2R d₁ z / D) * d₂ 0 = z 0
          dsimp [D, det2R]; field_simp [hD, hD', hD'']; ring
        · change (det2R z d₂ / D) * d₁ 1 + (det2R d₁ z / D) * d₂ 1 = z 1
          dsimp [D, det2R]; field_simp [hD, hD', hD'']; ring }
  L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v₀)

private lemma triAffineEquivR_image {v₀ v₁ v₂ : Fin 2 → ℝ} (hdet : det2R (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    triAffineEquivR v₀ v₁ v₂ hdet '' ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) = {v₀, v₁, v₂} := by
  have h0 : triAffineEquivR v₀ v₁ v₂ hdet 0 = v₀ := by simp [triAffineEquivR]
  have h1 : triAffineEquivR v₀ v₁ v₂ hdet ![1, 0] = v₁ := by simp [triAffineEquivR]
  have h2 : triAffineEquivR v₀ v₁ v₂ hdet ![0, 1] = v₂ := by simp [triAffineEquivR]
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h0, h1, h2]

private lemma stdTri_convexHull_eq :
    convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) =
      {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
  ext y; constructor
  · have hsub : convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ⊆
        {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} :=
      convexHull_min (fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> simp)
        fun a ha b hb ca cb hca hcb _ ↦
        ⟨add_nonneg (mul_nonneg hca ha.1) (mul_nonneg hcb hb.1),
          add_nonneg (mul_nonneg hca ha.2.1) (mul_nonneg hcb hb.2.1),
          by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ha.2.2, hb.2.2]⟩
    exact fun hy ↦ hsub hy
  · rintro ⟨hy0, hy1, hy01⟩
    rcases eq_or_lt_of_le (add_nonneg hy0 hy1) with hs0 | hs_pos
    · have h0 : y 0 = 0 := by linarith
      have h1 : y 1 = 0 := by linarith
      rw [show y = 0 from funext fun i ↦ by fin_cases i <;> simp [h0, h1]]
      exact subset_convexHull ℝ _ (by simp)
    · let s := y 0 + y 1; let p : Fin 2 → ℝ := (y 0 / s) • ![1, 0] + (y 1 / s) • ![0, 1]
      have hp : p ∈ convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) :=
        (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) ⟨y 0 / s, y 1 / s, div_nonneg hy0 hs_pos.le,
            div_nonneg hy1 hs_pos.le, by rw [← add_div, div_self hs_pos.ne'], rfl⟩
      rw [show y = (1 - s) • (0 : Fin 2 → ℝ) + s • p by
        ext i; fin_cases i <;> simp [p, s, mul_div_cancel₀ _ hs_pos.ne']]
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hp
        ⟨1 - s, s, sub_nonneg.mpr hy01, hs_pos.le, by ring, rfl⟩

private lemma stdTri_extremePoints_eq :
    (convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))).extremePoints ℝ =
      {0, ![1, 0], ![0, 1]} := by
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hv; simpa using extremePoints_convexHull_subset hv
  · rintro (rfl | rfl | rfl) <;>
    · rw [stdTri_convexHull_eq, mem_extremePoints]
      refine ⟨by simp, fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩
      have h0 := congrFun hcomb 0; have h1 := congrFun hcomb 1; simp at h0 h1
      first
      | (constructor <;> ext i <;> fin_cases i <;> simp <;>
          nlinarith [hx.1, hx.2.1, hy.1, hy.2.1])
      | (have : x 0 = 1 := by nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
         have : y 0 = 1 := by nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
         constructor <;> ext i <;> fin_cases i <;> simp <;>
           linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2])
      | (have : x 1 = 1 := by nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
         have : y 1 = 1 := by nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
         constructor <;> ext i <;> fin_cases i <;> simp <;>
           linarith [hx.1, hx.2.2, hy.1, hy.2.2])

private lemma mem_convexHull_triangle_iff {v₀ v₁ v₂ : Fin 2 → ℝ}
    (hdet : det2R (v₁ - v₀) (v₂ - v₀) ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set (Fin 2 → ℝ)) ↔
      0 ≤ (triAffineEquivR v₀ v₁ v₂ hdet).symm x 0 ∧
      0 ≤ (triAffineEquivR v₀ v₁ v₂ hdet).symm x 1 ∧
      (triAffineEquivR v₀ v₁ v₂ hdet).symm x 0 +
        (triAffineEquivR v₀ v₁ v₂ hdet).symm x 1 ≤ 1 := by
  let T := triAffineEquivR v₀ v₁ v₂ hdet; have hT := triAffineEquivR_image hdet
  have hconv : (T '' convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))) =
      convexHull ℝ (T '' ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))) := by
    simpa only [AffineEquiv.coe_toAffineMap] using
      AffineMap.image_convexHull T.toAffineMap ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))
  have h_iff : ∀ s : Set (Fin 2 → ℝ), x ∈ T '' s ↔ T.symm x ∈ s := fun s ↦
    ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (T.symm_apply_apply w).symm ▸ hw,
      fun hx ↦ ⟨T.symm x, hx, T.apply_symm_apply x⟩⟩
  rw [← hT, ← hconv, h_iff, stdTri_convexHull_eq]
  rfl

private lemma mem_interior_convexHull_triangle_of_pos {v₀ v₁ v₂ : Fin 2 → ℝ}
    (hdet : det2R (v₁ - v₀) (v₂ - v₀) ≠ 0) {x : Fin 2 → ℝ}
    (h0 : 0 < (triAffineEquivR v₀ v₁ v₂ hdet).symm x 0)
    (h1 : 0 < (triAffineEquivR v₀ v₁ v₂ hdet).symm x 1)
    (h01 : (triAffineEquivR v₀ v₁ v₂ hdet).symm x 0 +
      (triAffineEquivR v₀ v₁ v₂ hdet).symm x 1 < 1) :
    x ∈ interior (convexHull ℝ ({v₀, v₁, v₂} : Set (Fin 2 → ℝ))) := by
  let invF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦
    ![det2R (z - v₀) (v₂ - v₀) / det2R (v₁ - v₀) (v₂ - v₀),
      det2R (v₁ - v₀) (z - v₀) / det2R (v₁ - v₀) (v₂ - v₀)]
  have hinv_eq : invF = (triAffineEquivR v₀ v₁ v₂ hdet).symm := funext fun _ ↦ rfl
  have hcont : Continuous invF := by unfold invF det2R; fun_prop
  let V : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1}
  have hV : IsOpen V := (isOpen_Ioi.preimage (continuous_apply 0)).inter
    ((isOpen_Ioi.preimage (continuous_apply 1)).inter
      (isOpen_Iio.preimage ((continuous_apply 0).add (continuous_apply 1))))
  have hU : IsOpen (invF ⁻¹' V) := hV.preimage hcont
  refine interior_mono (fun z (hz : z ∈ invF ⁻¹' V) ↦ (mem_convexHull_triangle_iff hdet z).mpr
    (by rw [← hinv_eq]; exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)) ?_
  rw [hU.interior_eq]; change invF x ∈ V; rw [hinv_eq]; exact ⟨h0, h1, h01⟩

/-- The dyadic convex hull of any three points in $\mathbb{D}^2$ is a dyadic polytope. -/
theorem isDyadicPolytope_triangle {v₀ v₁ v₂ : Fin 2 → DyadicRat} :
    IsDyadicPolytope (dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat))) :=
  ⟨⟨v₀, subset_dyadicConvHull (by simp)⟩, isGeometricDyadic_dyadicConvHull _,
    ⟨{v₀, v₁, v₂}, fun _ hx ↦ subset_dyadicConvHull (by simpa using hx), by
      rw [realConvHull_dyadicConvHull, realConvHull_def]; simp⟩⟩

/-- When `det2 (v₁ - v₀) (v₂ - v₀) ≠ 0`, `dyadicConvHull {v₀, v₁, v₂}` has dyadic dimension `2`. -/
theorem dyadicDim_triangle {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    dyadicDim (dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat))) = 2 := by
  apply le_antisymm (dyadicDim_le _)
  have hindR : AffineIndependent ℝ (fun j : Fin 3 ↦ dyadicToRealVec 2 (![v₀, v₁, v₂] j)) :=
    (affineIndependent_dyadicToRealVec_iff _).mpr
      ((affineIndependent_iff_det2_ne_zero v₀ v₁ v₂).mpr hdet)
  have hsub : Set.range (fun j : Fin 3 ↦ dyadicToRealVec 2 (![v₀, v₁, v₂] j)) ⊆
      dyadicToRealVec 2 '' dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)) := by
    rintro _ ⟨j, rfl⟩; refine ⟨![v₀, v₁, v₂] j, subset_dyadicConvHull ?_, rfl⟩
    fin_cases j <;> simp
  calc 2 = Module.finrank ℝ (vectorSpan ℝ (Set.range fun j : Fin 3 ↦
        dyadicToRealVec 2 (![v₀, v₁, v₂] j))) :=
      (hindR.finrank_vectorSpan (Fintype.card_fin 3)).symm
    _ ≤ dyadicDim (dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat))) :=
        by rw [dyadicDim_def]; exact Submodule.finrank_mono (vectorSpan_mono ℝ hsub)

private lemma dyadicToReal_det2_sub_ne_zero {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    det2R (dyadicToRealVec 2 v₁ - dyadicToRealVec 2 v₀)
      (dyadicToRealVec 2 v₂ - dyadicToRealVec 2 v₀) ≠ 0 := fun h ↦
  hdet (dyadicToReal_injective (by rw [dyadicToReal_det2_sub, map_zero]; exact h))

/-- The real extreme points of a nondegenerate dyadic triangle `dyadicConvHull {v₀, v₁, v₂}` are
precisely the real images of `v₀, v₁, v₂`. -/
theorem extremePoints_triangle {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    (realConvHull (dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)))).extremePoints ℝ =
      {dyadicToRealVec 2 v₀, dyadicToRealVec 2 v₁, dyadicToRealVec 2 v₂} := by
  have hdetR := dyadicToReal_det2_sub_ne_zero hdet
  let T := triAffineEquivR (dyadicToRealVec 2 v₀) (dyadicToRealVec 2 v₁)
    (dyadicToRealVec 2 v₂) hdetR
  have hT := triAffineEquivR_image hdetR
  have hconv : (T '' convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))) =
      convexHull ℝ (T '' ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))) := by
    simpa only [AffineEquiv.coe_toAffineMap] using
      AffineMap.image_convexHull T.toAffineMap ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))
  rw [realConvHull_dyadicConvHull, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, ← hT, ← hconv,
    affineEquiv_image_extremePoints, stdTri_extremePoints_eq, hT]

/-- Each side `dyadicConvHull {v₀, v₁}` of a nondegenerate dyadic triangle
`dyadicConvHull {v₀, v₁, v₂}` is a dyadic wall. -/
theorem isDyadicWall_triangle_side {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) :
    IsDyadicWall (dyadicConvHullGroupoid ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)))
      (dyadicConvHull ({v₀, v₁} : Set (Fin 2 → DyadicRat))) := by
  have hdetR := dyadicToReal_det2_sub_ne_zero hdet
  let T := triAffineEquivR (dyadicToRealVec 2 v₀) (dyadicToRealVec 2 v₁)
    (dyadicToRealVec 2 v₂) hdetR
  have hside : ∀ x : Fin 2 → DyadicRat, x ∈ dyadicConvHull ({v₀, v₁} : Set (Fin 2 → DyadicRat)) ↔
      x ∈ dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)) ∧
        T.symm (dyadicToRealVec 2 x) 1 = 0 := fun x ↦ by
    rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_singleton,
      mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton, mem_convexHull_triangle_iff hdetR]
    constructor
    · intro hx; rw [convexHull_pair, segment_eq_image] at hx; obtain ⟨t, ht, hteq⟩ := hx
      have htR : T ![t, 0] = (1 - t) • dyadicToRealVec 2 v₀ + t • dyadicToRealVec 2 v₁ := by
        simp only [T, triAffineEquivR]; ext i; simp; ring
      rw [T.symm_apply_eq.mpr (htR.trans hteq).symm]
      exact ⟨⟨by simp [ht.1], le_rfl, by simp [ht.2]⟩, by simp⟩
    · rintro ⟨⟨hw0, _, hw01⟩, hw1⟩; rw [convexHull_pair, segment_eq_image]
      refine ⟨T.symm (dyadicToRealVec 2 x) 0, ⟨hw0, by linarith⟩, ?_⟩
      have hT_form : ∀ y : Fin 2 → ℝ, T y = (1 - y 0 - y 1) • dyadicToRealVec 2 v₀ +
          y 0 • dyadicToRealVec 2 v₁ + y 1 • dyadicToRealVec 2 v₂ := fun y ↦ by
        dsimp [T, triAffineEquivR]; ext i; simp; ring
      conv_rhs => rw [← T.apply_symm_apply (dyadicToRealVec 2 x), hT_form, hw1]
      simp
  refine ⟨dyadicConvHull_mono (by rintro z (rfl | rfl) <;> simp), fun a ha b hb ↦ ?_⟩
  constructor
  · intro hmid
    have hmid_eq : dyadicToRealVec 2 (dyadicMid a b) =
        (1 / 2 : ℝ) • dyadicToRealVec 2 a + (1 / 2 : ℝ) • dyadicToRealVec 2 b := by
      rw [dyadicMid_def]; ext i; simp [dyadicToRealVec_apply, coe_dyadicHalf]
    have hc : T.symm (dyadicToRealVec 2 (dyadicMid a b)) 1 =
        (1 / 2 : ℝ) * T.symm (dyadicToRealVec 2 a) 1 +
          (1 / 2 : ℝ) * T.symm (dyadicToRealVec 2 b) 1 := by
      rw [hmid_eq, affineEquiv_map_combo T.symm (by norm_num)]; simp
    rw [((hside _).mp hmid).2] at hc
    have memR : ∀ z : Fin 2 → DyadicRat,
        z ∈ dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat)) →
        0 ≤ T.symm (dyadicToRealVec 2 z) 1 := fun z hz ↦ by
      rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
        Set.image_singleton, mem_convexHull_triangle_iff hdetR] at hz
      exact hz.2.1
    exact ⟨(hside a).mpr ⟨ha, by linarith [memR a ha, memR b hb]⟩,
      (hside b).mpr ⟨hb, by linarith [memR a ha, memR b hb]⟩⟩
  · rintro ⟨haW, hbW⟩; exact (dyadicConvHullGroupoid _).mid_mem haW hbW

/-- A 2-dimensional dyadic polytope `P` in $\mathbb{D}^2$ is generated by `S` whenever `S ⊆ P`
generates all boundary points of `P` and a 2-dimensional subpolytope `K ⊆ P`. -/
theorem polytope_dim_two_generated_of_boundary_and_simplex
    {P K : Set (Fin 2 → DyadicRat)} {S : Finset (Fin 2 → DyadicRat)}
    (hP : IsDyadicPolytope P) (hPdim : dyadicDim P = 2) (hSP : (S : Set _) ⊆ P)
    (hK : IsDyadicPolytope K) (hKdim : dyadicDim K = 2) (hKP : K ⊆ P)
    (hKS : K ⊆ (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)))
    (hBdry : ∀ x ∈ P, dyadicToRealVec 2 x ∉ interior (realConvHull P) →
      x ∈ (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat))) :
    (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) = P := by
  have spanTop : ∀ Q : Set (Fin 2 → DyadicRat), IsDyadicPolytope Q → dyadicDim Q = 2 →
      affineSpan ℝ (realConvHull Q) = ⊤ := fun Q hQ hQd ↦ by
    obtain ⟨q₀, hq₀⟩ := hQ.1
    have hq₀R : dyadicToRealVec 2 q₀ ∈ realConvHull Q := by
      rw [realConvHull_def]; exact subset_convexHull ℝ _ ⟨q₀, hq₀, rfl⟩
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin 2 → ℝ)
      (Fin 2 → ℝ) ⟨dyadicToRealVec 2 q₀, hq₀R⟩, ← direction_affineSpan, realConvHull_def,
      affineSpan_convexHull, direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hQd, Module.finrank_fin_fun])
  refine Set.Subset.antisymm (by
    change (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) ⊆
      (hP.toDyadicGroupoid : Set (Fin 2 → DyadicRat))
    rw [SetLike.coe_subset_coe, dyadicClosure_le]; exact hSP) fun x hxP ↦ ?_
  by_cases hxint : x ∈ dyadicInterior P
  · obtain ⟨F, hF, B, hBF, C, hCint, hseg⟩ :=
      exists_mem_facet_and_interior_between two_pos hP hPdim hK hKdim hKP hxint
    have hBP : B ∈ P := by rw [hP.2.1, mem_dyadicConvHull_iff]; exact hF.1.subset hBF
    have hB_not : dyadicToRealVec 2 B ∉ interior (realConvHull P) := fun hBint ↦ by
      apply hF.2.2.1; refine Set.Subset.antisymm hF.1.subset fun z hzQ ↦ ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hBint
      let r := ε / (2 * (‖dyadicToRealVec 2 B - z‖ + 1)); have hr : 0 < r := by positivity
      let w := dyadicToRealVec 2 B + r • (dyadicToRealVec 2 B - z)
      have hwQ : w ∈ realConvHull P := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr]
        calc r * ‖dyadicToRealVec 2 B - z‖ < r * (‖dyadicToRealVec 2 B - z‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) hr
          _ = ε / 2 := by dsimp [r]; field_simp
          _ < ε := by linarith))
      have hcomb : (1 - 1 / (1 + r)) • z + (1 / (1 + r)) • w = dyadicToRealVec 2 B := by
        ext i; dsimp [w]; field_simp; ring
      have hBF' : (1 - 1 / (1 + r)) • z + (1 / (1 + r)) • w ∈ F := by rw [hcomb]; exact hBF
      exact hF.1.mem_left_of_open_combo hzQ hwQ
        ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩ hBF'
    obtain ⟨D, hDK, hx_cl⟩ := dyadicClosure_collinear_mem_of_unit_step hK.2.1 hseg hCint
      (spanTop K hK hKdim)
    have hBcl := hBdry B hBP hB_not
    have hDcl : D ∈ (dyadicClosure (S : Set (Fin 2 → DyadicRat)) :
        Set (Fin 2 → DyadicRat)) := hKS hDK
    have hCcl : C ∈ (dyadicClosure (S : Set (Fin 2 → DyadicRat)) :
        Set (Fin 2 → DyadicRat)) := hKS (dyadicInterior_subset_of_isGeometric hK.2.1 hCint)
    refine (dyadicClosure_le.mpr ?_) hx_cl
    rintro y (rfl | rfl | rfl) <;> assumption
  · exact hBdry x hxP fun hx_in ↦ hxint (mem_dyadicInterior_iff.mpr
      ⟨subset_affineSpan DyadicRat P hxP,
        (mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top
          (spanTop P hP hPdim)).mpr hx_in⟩)

/-- A nondegenerate dyadic triangle `dyadicConvHull {v₀, v₁, v₂}` is generated by `S` whenever `S`
lies in the triangle, generates all three sides, and generates a 2-dimensional subpolytope `K`. -/
theorem triangle_generated_of_sides_and_simplex {v₀ v₁ v₂ : Fin 2 → DyadicRat}
    (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0) {S : Finset (Fin 2 → DyadicRat)}
    (hSP : (S : Set (Fin 2 → DyadicRat)) ⊆ dyadicConvHull {v₀, v₁, v₂})
    {K : Set (Fin 2 → DyadicRat)} (hK : IsDyadicPolytope K) (hKdim : dyadicDim K = 2)
    (hKP : K ⊆ dyadicConvHull {v₀, v₁, v₂})
    (hKS : K ⊆ (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)))
    (hS01 : dyadicConvHull ({v₀, v₁} : Set (Fin 2 → DyadicRat)) ⊆
      (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)))
    (hS02 : dyadicConvHull ({v₀, v₂} : Set (Fin 2 → DyadicRat)) ⊆
      (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)))
    (hS12 : dyadicConvHull ({v₁, v₂} : Set (Fin 2 → DyadicRat)) ⊆
      (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat))) :
    (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull {v₀, v₁, v₂} := by
  have hdetR := dyadicToReal_det2_sub_ne_zero hdet
  let T := triAffineEquivR (dyadicToRealVec 2 v₀) (dyadicToRealVec 2 v₁)
    (dyadicToRealVec 2 v₂) hdetR
  refine polytope_dim_two_generated_of_boundary_and_simplex isDyadicPolytope_triangle
    (dyadicDim_triangle hdet) hSP hK hKdim hKP hKS fun x hxP hx_not ↦ ?_
  have hrcP : realConvHull (dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat))) =
      convexHull ℝ ({dyadicToRealVec 2 v₀, dyadicToRealVec 2 v₁, dyadicToRealVec 2 v₂} :
        Set (Fin 2 → ℝ)) := by
    rw [realConvHull_dyadicConvHull, realConvHull_def, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
  have hx_rc : dyadicToRealVec 2 x ∈ realConvHull
      (dyadicConvHull ({v₀, v₁, v₂} : Set (Fin 2 → DyadicRat))) := by
    rw [realConvHull_dyadicConvHull]; exact mem_dyadicConvHull_iff.mp hxP
  have hxR := (mem_convexHull_triangle_iff hdetR (dyadicToRealVec 2 x)).mp (hrcP ▸ hx_rc)
  let u := T.symm (dyadicToRealVec 2 x)
  have hzero : u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1 := by
    by_contra hnz; push Not at hnz
    exact hx_not (hrcP ▸ mem_interior_convexHull_triangle_of_pos hdetR
      (lt_of_le_of_ne hxR.1 hnz.1.symm) (lt_of_le_of_ne hxR.2.1 hnz.2.1.symm)
      (lt_of_le_of_ne hxR.2.2 hnz.2.2))
  have hrec : dyadicToRealVec 2 x = T u := (T.apply_symm_apply _).symm
  have hT_form : T u = (1 - u 0 - u 1) • dyadicToRealVec 2 v₀ +
      u 0 • dyadicToRealVec 2 v₁ + u 1 • dyadicToRealVec 2 v₂ := by
    dsimp [T, triAffineEquivR]; ext i; simp; ring
  rcases hzero with h0 | h1 | h01
  · apply hS02; rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq,
      Set.image_singleton, convexHull_pair, segment_eq_image]
    refine ⟨u 1, ⟨hxR.2.1, by linarith⟩, ?_⟩; rw [hrec, hT_form, h0]; ext i; simp
  · apply hS01; rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq,
      Set.image_singleton, convexHull_pair, segment_eq_image]
    refine ⟨u 0, ⟨hxR.1, by linarith⟩, ?_⟩; rw [hrec, hT_form, h1]; ext i; simp
  · apply hS12; rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq,
      Set.image_singleton, convexHull_pair, segment_eq_image]
    refine ⟨u 1, ⟨hxR.2.1, by linarith⟩, ?_⟩
    rw [hrec, hT_form, show u 0 = 1 - u 1 by linarith]; ext i; simp

/-- Affine line parameterization $t \mapsto u + t \cdot w$ in $\mathbb{D}^2$. -/
def segLineMap (u w : Fin 2 → DyadicRat) :
    DyadicRat →ᵃ[DyadicRat] (Fin 2 → DyadicRat) :=
  { toFun := fun t ↦ u + t • w
    linear := LinearMap.smulRight LinearMap.id w
    map_vadd' := fun pt t ↦ by dsimp; rw [add_smul]; abel }

/-- Structure, interval type `oddPart m`, and 3-element generation of a dyadic segment whose
difference vector is $m \cdot (p, q)$ with $\gcd(p, q) = 1$ ($rp + sq = 1$). -/
theorem dyadicConvHull_segment_int {u v : Fin 2 → DyadicRat} {m : ℕ} (hm : 0 < m)
    {p q r s : ℤ} (hrs : r * p + s * q = 1)
    (hvu : v - u = (m : DyadicRat) • ![(p : DyadicRat), q]) :
    let w : Fin 2 → DyadicRat := ![(p : DyadicRat), q]
    (dyadicConvHull ({u, v} : Set (Fin 2 → DyadicRat)) =
      segLineMap u w '' (dyadicClosedInterval 0 (m : DyadicRat) : Set DyadicRat)) ∧
    Nonempty (DyadicGroupoidEquiv (dyadicConvHullGroupoid ({u, v} : Set (Fin 2 → DyadicRat)))
      (dyadicUnitInterval (oddPart m))) ∧
    ((dyadicClosure ({u, u + w, v} : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull ({u, v} : Set (Fin 2 → DyadicRat))) := by
  intro w; let f := segLineMap u w
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hp0' : (p : DyadicRat) = 0 := congrFun hw0 0
      have hq0' : (q : DyadicRat) = 0 := congrFun hw0 1
      have hp0 : p = 0 := by exact_mod_cast (congrArg (fun d : DyadicRat ↦ (d : ℚ)) hp0')
      have hq0 : q = 0 := by exact_mod_cast (congrArg (fun d : DyadicRat ↦ (d : ℚ)) hq0')
      rw [hp0, hq0] at hrs; omega
    have hsm : (a - b) • w = 0 := by
      have : u + a • w - (u + b • w) = 0 := sub_eq_zero.mpr hab
      rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hw_ne)
  have hvR : dyadicToRealVec 2 v = dyadicToRealVec 2 u + (m : ℝ) • dyadicToRealVec 2 w := by
    have hv' : v = u + (m : DyadicRat) • w := by rw [← hvu]; abel
    rw [hv']; ext i; simp [dyadicToRealVec_apply]
  have hseg_eq : dyadicConvHull ({u, v} : Set (Fin 2 → DyadicRat)) =
      f '' (dyadicClosedInterval 0 (m : DyadicRat) : Set DyadicRat) := by
    ext x; constructor
    · intro hx
      rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_singleton,
        convexHull_pair, segment_eq_image] at hx
      obtain ⟨θ, hθ, hcomb⟩ := hx
      let t : DyadicRat := (r : DyadicRat) * (x - u) 0 + (s : DyadicRat) * (x - u) 1
      have hxR_diff : dyadicToRealVec 2 x - dyadicToRealVec 2 u =
          (θ * (m : ℝ)) • dyadicToRealVec 2 w := by
        rw [← hcomb, hvR]; ext i; simp [dyadicToRealVec_apply]; ring
      have htR : dyadicToReal t = θ * (m : ℝ) := by
        have hx0 : dyadicToReal ((x - u) 0) = (θ * (m : ℝ)) * (p : ℝ) := by
          simpa [map_sub, dyadicToRealVec_apply, w] using congrFun hxR_diff 0
        have hx1 : dyadicToReal ((x - u) 1) = (θ * (m : ℝ)) * (q : ℝ) := by
          simpa [map_sub, dyadicToRealVec_apply, w] using congrFun hxR_diff 1
        simp only [t, map_add, map_mul, map_intCast, hx0, hx1]
        have hrsR : (r : ℝ) * (p : ℝ) + (s : ℝ) * (q : ℝ) = 1 := by exact_mod_cast hrs
        linear_combination (θ * (m : ℝ)) * hrsR
      have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      refine ⟨t, ⟨by rw [← dyadicToReal_le_iff, map_zero, htR]; exact mul_nonneg hθ.1 hmr,
        by rw [← dyadicToReal_le_iff, map_natCast, htR]; nlinarith [hθ.2]⟩,
        dyadicToRealVec_injective 2 ?_⟩
      ext i
      have hci := congrFun hxR_diff i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply] at hci
      simp only [f, segLineMap, AffineMap.coe_mk, dyadicToRealVec_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, map_add, map_mul, htR]
      linarith
    · rintro ⟨t, ⟨ht0, htm⟩, rfl⟩
      rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_singleton,
        convexHull_pair, segment_eq_image]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hmem : dyadicToReal t / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by rw [← map_zero dyadicToReal]; exact dyadicToReal_le_iff.mpr ht0) hm_pos.le,
          (div_le_one hm_pos).mpr (by
            rw [← map_natCast dyadicToReal]; exact dyadicToReal_le_iff.mpr htm)⟩
      refine ⟨dyadicToReal t / (m : ℝ), hmem, ?_⟩
      rw [hvR]; ext i; simp [f, segLineMap, dyadicToRealVec_apply]; field_simp [hm_pos.ne']; ring
  have hcl_int : (dyadicClosure ({0, 1, (m : DyadicRat)} : Set DyadicRat) : Set DyadicRat) =
      (dyadicClosedInterval 0 (m : DyadicRat) : Set DyadicRat) := by
    refine Set.Subset.antisymm ?_ fun t ht ↦ mem_dyadicClosure_zero_one_nat hm ht.1 ht.2
    rw [SetLike.coe_subset_coe, dyadicClosure_le]; rintro t (rfl | rfl | rfl)
    · exact ⟨le_rfl, Nat.cast_nonneg m⟩
    · exact ⟨zero_le_one, by rw [← dyadicToReal_le_iff, map_one, map_natCast]; exact_mod_cast hm⟩
    · exact ⟨Nat.cast_nonneg m, le_rfl⟩
  have himg_gen : f '' ({0, 1, (m : DyadicRat)} : Set DyadicRat) =
      ({u, u + w, v} : Set (Fin 2 → DyadicRat)) := by
    have hf0 : f 0 = u := by change u + (0 : DyadicRat) • w = u; simp
    have hf1 : f 1 = u + w := by change u + (1 : DyadicRat) • w = u + w; simp
    have hfm : f (m : DyadicRat) = v := by
      change u + (m : DyadicRat) • w = v; rw [← hvu]; abel
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hf0, hf1, hfm]
  have heq_f : f '' (dyadicClosedInterval 0 (m : DyadicRat) : Set DyadicRat) =
      (dyadicConvHullGroupoid ({u, v} : Set (Fin 2 → DyadicRat)) :
        Set (Fin 2 → DyadicRat)) := hseg_eq.symm
  exact ⟨hseg_eq, ⟨(DyadicGroupoidEquiv.ofInjectiveAffineMap f hf_inj heq_f).symm.trans
    (dyadicClosedInterval_zero_nat_equiv_oddPart m)⟩,
    by rw [← himg_gen, hseg_eq, ← hcl_int, ← image_dyadicClosure_affine f]⟩

/-- When `oddPart m = 1`, a dyadic segment $v - u = m \cdot (p, q)$ ($\gcd(p, q) = 1$) is
generated by its two endpoints `{u, v}`. -/
theorem dyadicClosure_pair_eq_segment_of_unit {u v : Fin 2 → DyadicRat} {m : ℕ}
    (hm : 0 < m) (hodd : oddPart m = 1) {p q r s : ℤ} (hrs : r * p + s * q = 1)
    (hvu : v - u = (m : DyadicRat) • ![(p : DyadicRat), q]) :
    (dyadicClosure ({u, v} : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
      dyadicConvHull ({u, v} : Set (Fin 2 → DyadicRat)) := by
  let f := segLineMap u ![(p : DyadicRat), q]
  rw [(dyadicConvHull_segment_int hm hrs hvu).1]
  have hunit : IsUnit ((m : DyadicRat) - 0) := by
    rw [sub_zero, show (m : DyadicRat) = (2 : DyadicRat) ^ (m.factorization 2) by
      have h := Nat.ordProj_mul_ordCompl_eq_self m 2
      change 2 ^ (m.factorization 2) * oddPart m = m at h; rw [hodd, mul_one] at h
      exact_mod_cast h.symm]
    exact isUnit_two_pow _
  have hm_posD : (0 : DyadicRat) < (m : DyadicRat) := by
    rw [← dyadicToReal_lt_iff, map_zero, map_natCast]; exact_mod_cast hm
  have himg_pair : f '' ({0, (m : DyadicRat)} : Set DyadicRat) = {u, v} := by
    have hf0 : f 0 = u := by change u + (0 : DyadicRat) • ![(p : DyadicRat), q] = u; simp
    have hfm : f (m : DyadicRat) = v := by
      change u + (m : DyadicRat) • ![(p : DyadicRat), q] = v; rw [← hvu]; abel
    rw [Set.image_insert_eq, Set.image_singleton, hf0, hfm]
  rw [← himg_pair, ← (dyadicClosure_pair_eq_interval_iff hm_posD).mpr hunit,
    ← image_dyadicClosure_affine f]

/-- When `1 < oddPart m`, a dyadic segment $v - u = m \cdot (p, q)$ ($\gcd(p, q) = 1$) is
minimally generated by `3` elements. -/
theorem dyadicConvHull_segment_int_minGen_three {u v : Fin 2 → DyadicRat} {m : ℕ}
    (hm : 0 < m) (hodd : 1 < oddPart m) {p q r s : ℤ} (hrs : r * p + s * q = 1)
    (hvu : v - u = (m : DyadicRat) • ![(p : DyadicRat), q]) :
    IsMinimallyGeneratedBy (dyadicConvHullGroupoid ({u, v} : Set (Fin 2 → DyadicRat))) 3 := by
  obtain ⟨φ⟩ := (dyadicConvHull_segment_int hm hrs hvu).2.1
  exact (isMinimallyGeneratedBy_iff_of_equiv φ 3).mpr
    (dyadicUnitInterval_isMinimallyGeneratedBy_odd (odd_oddPart hm) hodd)

end Papers.arxiv_2403_17028
