module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân,
   "A complete classification of perfect unitary Cayley graphs", arXiv:2409.01922,
   https://arxiv.org/abs/2409.01922. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PerfectProd
public import Papers.arxiv_2409_01922.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Section 2: Reduction to the Semisimple Case

Formalization of Section 2 of Mináč–Nguyen–Tân (`arXiv:2409.01922`):

1. **One-sided vs. two-sided invertibility in finite rings (Proposition 2.1)**:
   `isUnit_tfae_of_finite`, `isUnit_iff_exists_mul_left`, `isUnit_iff_exists_mul_right`, and
   `exists_mul_left_iff_exists_mul_right`.
2. **Jacobson radical and wreath/lexicographic product decomposition**:
   `isUnit_iff_isUnit_quotient_jacobson` lifts units across `R →+* R ⧸ Ring.jacobson R` via
   nilpotence of the Jacobson radical of a finite Artinian ring, yielding the graph isomorphism
   `unitaryCayleyGraph R ≃g (unitaryCayleyGraph (R ⧸ Ring.jacobson R)).lexProd (⊥ : ...)`
   (`unitaryCayleyGraph_iso_quotient_jacobson_lexProd`) and the perfection equivalence
   `isPerfect_unitaryCayleyGraph_iff_quotient_jacobson`.
3. **Artin–Wedderburn decomposition of the semisimplification**:
   `nonempty_semisimpleWedderburnData` constructs a sorted Wedderburn–Artin decomposition
   `SemisimpleWedderburnData R` for every finite ring `R` using Mathlib's Wedderburn–Artin
   theorem and Wedderburn's Little Theorem.

## Main declarations

* `Papers.arxiv_2409_01922.isUnit_tfae_of_finite`,
  `Papers.arxiv_2409_01922.isUnit_iff_exists_mul_left`,
  `Papers.arxiv_2409_01922.isUnit_iff_exists_mul_right`,
  `Papers.arxiv_2409_01922.exists_mul_left_iff_exists_mul_right`.
* `Papers.arxiv_2409_01922.isUnit_iff_isUnit_quotient_jacobson`,
  `Papers.arxiv_2409_01922.unitaryCayleyGraph_iso_quotient_jacobson_lexProd`,
  `Papers.arxiv_2409_01922.isPerfect_unitaryCayleyGraph_iff_quotient_jacobson`.
* `Papers.arxiv_2409_01922.nonempty_semisimpleWedderburnData`.

## Source correspondence

`perfect_unitary_cayley.tex` (`arXiv:2409.01922`, Section 2):
* Proposition 2.1: `isUnit_tfae_of_finite`, `isUnit_iff_exists_mul_left`,
  `isUnit_iff_exists_mul_right`, `exists_mul_left_iff_exists_mul_right`.
* Section 2 wreath-product display (`G_R ≅ G_{R^{ss}} * E_n`) and Proposition 2.4:
  `unitaryCayleyGraph_iso_quotient_jacobson_lexProd`,
  `isPerfect_unitaryCayleyGraph_iff_quotient_jacobson`.
* Section 2 Artin–Wedderburn display (`R = ∏ R_i × ∏ M_{d_j}(F_j)`):
  `nonempty_semisimpleWedderburnData`.
-/

public section

namespace Papers.arxiv_2409_01922

section FiniteUnits

variable {R : Type*} [Ring R] [Finite R]

/-- **Proposition 2.1**: in a finite unital associative ring `R`,
two-sided invertibility, left invertibility, and right invertibility are equivalent. -/
theorem isUnit_tfae_of_finite (r : R) :
    List.TFAE [IsUnit r, ∃ s : R, s * r = 1, ∃ s : R, r * s = 1] := by
  tfae_have 1 → 2 := fun ⟨u, hu⟩ ↦ ⟨↑u⁻¹, hu ▸ u.inv_mul⟩
  tfae_have 2 → 3 := by
    rintro ⟨s, hsr⟩
    have hinj : Function.Injective (fun a : R ↦ r * a) := by
      intro a b hab
      dsimp only at hab
      calc
        a = (s * r) * a := by rw [hsr, one_mul]
        _ = s * (r * a) := mul_assoc s r a
        _ = s * (r * b) := by rw [hab]
        _ = (s * r) * b := (mul_assoc s r b).symm
        _ = b := by rw [hsr, one_mul]
    exact Finite.surjective_of_injective hinj 1
  tfae_have 3 → 1 := by
    rintro ⟨s', hrs'⟩
    have hinj : Function.Injective (fun a : R ↦ a * r) := by
      intro a b hab
      dsimp only at hab
      calc
        a = a * (r * s') := by rw [hrs', mul_one]
        _ = (a * r) * s' := (mul_assoc a r s').symm
        _ = (b * r) * s' := by rw [hab]
        _ = b * (r * s') := mul_assoc b r s'
        _ = b := by rw [hrs', mul_one]
    obtain ⟨s, hsr⟩ := Finite.surjective_of_injective hinj 1
    dsimp only at hsr
    have hs_eq : s = s' := by
      calc
        s = s * (r * s') := by rw [hrs', mul_one]
        _ = (s * r) * s' := (mul_assoc s r s').symm
        _ = s' := by rw [hsr, one_mul]
    exact ⟨⟨r, s', hrs', hs_eq ▸ hsr⟩, rfl⟩
  tfae_finish

/-- In a finite ring `R`, an element `r : R` is a unit iff it is left invertible. -/
theorem isUnit_iff_exists_mul_left (r : R) : IsUnit r ↔ ∃ s : R, s * r = 1 :=
  (isUnit_tfae_of_finite r).out 1 2

/-- In a finite ring `R`, an element `r : R` is a unit iff it is right invertible. -/
theorem isUnit_iff_exists_mul_right (r : R) : IsUnit r ↔ ∃ s : R, r * s = 1 :=
  (isUnit_tfae_of_finite r).out 1 3

/-- In a finite ring `R`, left invertibility and right invertibility are equivalent. -/
theorem exists_mul_left_iff_exists_mul_right (r : R) :
    (∃ s : R, s * r = 1) ↔ ∃ s : R, r * s = 1 :=
  (isUnit_tfae_of_finite r).out 2 3

end FiniteUnits

section JacobsonReduction

private lemma isArtinianRing_of_finite (R : Type*) [Ring R] [Finite R] : IsArtinianRing R := by
  have : Finite (Ideal R) :=
    Finite.of_injective (SetLike.coe : Ideal R → Set R) SetLike.coe_injective
  exact ⟨(Finite.wellFounded_of_trans_of_irrefl (· < ·)).apply⟩

private lemma one_add_mul_geom_sum {R : Type*} [Ring R] (z : R) (k : ℕ) :
    (1 + z) * ∑ i ∈ Finset.range k, (-z) ^ i = 1 - (-z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

private lemma geom_sum_mul_one_add {R : Type*} [Ring R] (z : R) (k : ℕ) :
    (∑ i ∈ Finset.range k, (-z) ^ i) * (1 + z) = 1 - (-z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

private lemma isUnit_one_add_of_nilpotent {R : Type*} [Ring R] {z : R} (hz : IsNilpotent z) :
    IsUnit (1 + z) := by
  obtain ⟨k, hk⟩ := hz
  have hnegk : (-z) ^ k = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left z).mul_pow, hk, mul_zero]
  refine ⟨⟨1 + z, ∑ i ∈ Finset.range k, (-z) ^ i, ?_, ?_⟩, rfl⟩
  · rw [one_add_mul_geom_sum, hnegk, sub_zero]
  · rw [geom_sum_mul_one_add, hnegk, sub_zero]

/-- In a finite ring `R`, an element `x : R` is a unit if and only if its image in the
semisimplification `R ⧸ Ring.jacobson R` is a unit. -/
theorem isUnit_iff_isUnit_quotient_jacobson {R : Type*} [Ring R] [Finite R] (x : R) :
    IsUnit x ↔ IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x) := by
  let J := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  refine ⟨fun hu ↦ hu.map π.toMonoidHom, fun hq ↦ ?_⟩
  obtain ⟨u, hu⟩ := hq
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ J)ˣ).val
  have hmem : y * x - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (y * x - 1) = 0
    rw [map_sub, map_mul, map_one, hy, ← hu, Units.inv_mul, sub_self]
  have hArt : IsArtinianRing R := isArtinianRing_of_finite R
  have hnil : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  have hz_nil : IsNilpotent (y * x - 1) := by
    obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    have hpow : (y * x - 1) ^ k ∈ J ^ k := Ideal.pow_mem_pow hmem k
    rw [hk, Ideal.zero_eq_bot, Submodule.mem_bot] at hpow
    exact hpow
  have hyx_unit : IsUnit (y * x) := by
    have h1z : 1 + (y * x - 1) = y * x := add_sub_cancel 1 (y * x)
    rw [← h1z]
    exact isUnit_one_add_of_nilpotent hz_nil
  obtain ⟨w, hw⟩ := (isUnit_iff_exists_mul_left (y * x)).1 hyx_unit
  exact (isUnit_iff_exists_mul_left x).2 ⟨w * y, by rwa [mul_assoc]⟩

/-- **Section 2 wreath-product display (`G_R ≅ G_{R^{ss}} * E_n`)**: for any finite ring `R`,
the unitary Cayley graph `unitaryCayleyGraph R` is isomorphic to the lexicographic product
`(unitaryCayleyGraph (R ⧸ Ring.jacobson R)).lexProd (⊥ : SimpleGraph (Ring.jacobson R))`. -/
noncomputable def unitaryCayleyGraph_iso_quotient_jacobson_lexProd
    (R : Type*) [Ring R] [Finite R] :
    unitaryCayleyGraph R ≃g
      (unitaryCayleyGraph (R ⧸ Ring.jacobson R)).lexProd
        (⊥ : SimpleGraph (Ring.jacobson R)) := by
  let J := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  let sec : R ⧸ J → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hsec : ∀ q : R ⧸ J, π (sec q) = q := Function.surjInv_eq Ideal.Quotient.mk_surjective
  refine
    { toFun := fun x ↦
        (π x, ⟨x - sec (π x), by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change π (x - sec (π x)) = 0
          rw [map_sub, hsec, sub_self]⟩)
      invFun := fun p ↦ sec p.1 + p.2.1
      left_inv := fun x ↦ add_sub_cancel (sec (π x)) x
      right_inv := fun ⟨q, j⟩ ↦ by
        have hπj : π j.1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr j.2
        have hq : π (sec q + j.1) = q := by rw [map_add, hsec, hπj, add_zero]
        apply Prod.ext hq
        apply Subtype.ext
        dsimp only
        rw [hq]
        exact add_sub_cancel_left (sec q) j.1
      map_rel_iff' := fun {a b} ↦ ?_ }
  rw [SimpleGraph.lexProd_adj, SimpleGraph.bot_adj, and_false, or_false,
    unitaryCayleyGraph_adj, unitaryCayleyGraph_adj]
  change π a ≠ π b ∧ IsUnit (π a - π b) ↔ a ≠ b ∧ IsUnit (a - b)
  rw [← map_sub, ← isUnit_iff_isUnit_quotient_jacobson]
  refine ⟨fun ⟨hqne, hu⟩ ↦ ⟨fun hab ↦ hqne (congrArg π hab), hu⟩, fun ⟨hab, hu⟩ ↦ ⟨?_, hu⟩⟩
  intro hqeq
  have hsub0 : π (a - b) = 0 := by rw [map_sub, sub_eq_zero.mpr hqeq]
  have hq0 : IsUnit (π 0) := by
    rw [map_zero, ← hsub0]
    exact hu.map π.toMonoidHom
  obtain ⟨u0, hu0⟩ := (isUnit_iff_isUnit_quotient_jacobson (0 : R)).2 hq0
  have h10 : (1 : R) = 0 := by
    calc
      (1 : R) = (u0 : R) * (u0⁻¹ : Rˣ) := u0.mul_inv.symm
      _ = 0 * (u0⁻¹ : Rˣ) := by rw [hu0]
      _ = 0 := zero_mul _
  exact hab (by
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * 0 := by rw [h10]
      _ = 0 := mul_zero a
      _ = b * 0 := (mul_zero b).symm
      _ = b * 1 := by rw [← h10]
      _ = b := mul_one b)

/-- **Proposition 2.4**: for any finite ring `R`, `unitaryCayleyGraph R` is perfect if and only
if `unitaryCayleyGraph (R ⧸ Ring.jacobson R)` is perfect. -/
theorem isPerfect_unitaryCayleyGraph_iff_quotient_jacobson
    (R : Type*) [Ring R] [Finite R] :
    (unitaryCayleyGraph R).IsPerfect ↔
      (unitaryCayleyGraph (R ⧸ Ring.jacobson R)).IsPerfect := by
  have : Nonempty (Ring.jacobson R) := ⟨0⟩
  exact (unitaryCayleyGraph_iso_quotient_jacobson_lexProd R).isPerfect_iff.trans
    SimpleGraph.isPerfect_lexProd_bot_iff

end JacobsonReduction

section WedderburnExistence

universe u

private def matrixOneRingEquiv (A : Type u) [Ring A] :
    Matrix (Fin 1) (Fin 1) A ≃+* A where
  toFun M := M 0 0
  invFun a := fun _ _ ↦ a
  left_inv M := by
    ext i j
    fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by
    simp [Matrix.mul_apply]
  map_add' _ _ := rfl

private def matrixCongrRingEquiv {m n : ℕ} (h : m = n) (A : Type u) [Ring A] :
    Matrix (Fin m) (Fin m) A ≃+* Matrix (Fin n) (Fin n) A := by
  subst h
  exact RingEquiv.refl _

private def piSubtypeProdRingEquiv {α : Type*} (P : α → Prop) [DecidablePred P]
    (A : α → Type u) [∀ a, Ring (A a)] :
    (∀ a : α, A a) ≃+* (∀ a : {a // P a}, A a.1) × (∀ a : {a // ¬ P a}, A a.1) where
  toFun f := (fun a ↦ f a.1, fun a ↦ f a.1)
  invFun p a := if h : P a then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩
  left_inv f := by
    ext a
    by_cases h : P a <;> simp [h]
  right_inv p := by
    ext ⟨a, ha⟩ <;> simp [ha]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Every finite unital associative ring `R` admits a sorted Wedderburn–Artin decomposition
`SemisimpleWedderburnData R` of its semisimplification `R ⧸ Ring.jacobson R`. -/
theorem nonempty_semisimpleWedderburnData (R : Type u) [Ring R] [Finite R] :
    Nonempty (SemisimpleWedderburnData R) := by
  classical
  have hArt : IsArtinianRing R := isArtinianRing_of_finite R
  have hSS : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  have hQuotFin : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective
  obtain ⟨n, D, d, instDiv, hd_ne, ⟨e₀⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  have hD_fin : ∀ k : Fin n, Finite (D k) := by
    intro k
    have hprod_fin : Finite (∀ k' : Fin n, Matrix (Fin (d k')) (Fin (d k')) (D k')) :=
      Finite.of_equiv (R ⧸ Ring.jacobson R) e₀.toEquiv
    have hk_pos : 0 < d k := Nat.pos_of_ne_zero (NeZero.ne (d k))
    let z : Fin (d k) := ⟨0, hk_pos⟩
    let inj : D k → ∀ k' : Fin n, Matrix (Fin (d k')) (Fin (d k')) (D k') :=
      fun x k' i j ↦ if h : k' = k then h ▸ x else 0
    refine Finite.of_injective inj ?_
    intro x y hxy
    have h0 := congrFun (congrFun (congrFun hxy k) z) z
    simpa [inj] using h0
  let instFintypeD : ∀ k : Fin n, Fintype (D k) := fun k ↦ Fintype.ofFinite (D k)
  let e_split := piSubtypeProdRingEquiv (fun k : Fin n ↦ d k = 1)
    (fun k : Fin n ↦ Matrix (Fin (d k)) (Fin (d k)) (D k))
  let K₁ := {k : Fin n // d k = 1}
  let K₂ := {k : Fin n // ¬ d k = 1}
  let _ : Fintype K₁ := Subtype.fintype _
  let _ : Fintype K₂ := Subtype.fintype _
  let s : ℕ := Fintype.card K₁
  let r : ℕ := Fintype.card K₂
  -- Sort K₁ by non-decreasing cardinality of D k.1 (breaking ties by k.1.val).
  let key : K₁ → ℕ ×ₗ ℕ := fun k ↦ toLex (Fintype.card (D k.1), k.1.val)
  have hkey_inj : Function.Injective key := by
    intro a b hab
    have hv : a.1.val = b.1.val := (Prod.mk.inj (ofLex.injective hab)).2
    exact Subtype.ext (Fin.ext hv)
  let imgSet : Finset (ℕ ×ₗ ℕ) := Finset.univ.image key
  have hcard_img : imgSet.card = s := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let ordEmb : Fin s ↪o (ℕ ×ₗ ℕ) := imgSet.orderEmbOfFin hcard_img
  have hord_mem : ∀ i : Fin s, ordEmb i ∈ imgSet := fun i ↦ Finset.orderEmbOfFin_mem _ _ i
  have hex_k1 : ∀ i : Fin s, ∃ k : K₁, key k = ordEmb i := fun i ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hord_mem i)
    exact ⟨k, hk⟩
  let idx₁ : Fin s → K₁ := fun i ↦ (hex_k1 i).choose
  have hidx₁_spec : ∀ i : Fin s, key (idx₁ i) = ordEmb i := fun i ↦ (hex_k1 i).choose_spec
  have hidx₁_bij : Function.Bijective idx₁ :=
    (Fintype.bijective_iff_injective_and_card idx₁).mpr
      ⟨fun i j hij ↦ ordEmb.injective (by rw [← hidx₁_spec i, ← hidx₁_spec j, hij]),
        Fintype.card_fin s⟩
  let eq₁ : Fin s ≃ K₁ := Equiv.ofBijective idx₁ hidx₁_bij
  let eq₂ : Fin r ≃ K₂ := (Fintype.equivFin K₂).symm
  have hmono : Monotone (fun i : Fin s ↦ Fintype.card (D (eq₁ i).1)) := by
    intro i j hij
    have hle : ordEmb i ≤ ordEmb j := ordEmb.monotone hij
    rw [← hidx₁_spec i, ← hidx₁_spec j] at hle
    exact (Prod.Lex.le_iff.mp hle).elim le_of_lt fun ⟨h1, _⟩ ↦ le_of_eq h1
  let e_left : (∀ k : K₁, Matrix (Fin (d k.1)) (Fin (d k.1)) (D k.1)) ≃+*
      (∀ i : Fin s, D (eq₁ i).1) :=
    (RingEquiv.piCongrLeft' (fun k : K₁ ↦ Matrix (Fin (d k.1)) (Fin (d k.1)) (D k.1))
      eq₁.symm).trans
      (RingEquiv.piCongrRight fun i ↦
        (matrixCongrRingEquiv (eq₁ i).2 (D (eq₁ i).1)).trans
          (matrixOneRingEquiv (D (eq₁ i).1)))
  let e_right : (∀ k : K₂, Matrix (Fin (d k.1)) (Fin (d k.1)) (D k.1)) ≃+*
      (∀ j : Fin r, Matrix (Fin (d (eq₂ j).1)) (Fin (d (eq₂ j).1)) (D (eq₂ j).1)) :=
    RingEquiv.piCongrLeft' (fun k : K₂ ↦ Matrix (Fin (d k.1)) (Fin (d k.1)) (D k.1)) eq₂.symm
  refine ⟨
    { s := s
      fieldFactor := fun i ↦ D (eq₁ i).1
      instFieldFactor := fun i ↦ littleWedderburn (D (eq₁ i).1)
      instFintypeFieldFactor := fun i ↦ instFintypeD (eq₁ i).1
      card_fieldFactor_mono := hmono
      r := r
      matSize := fun j ↦ d (eq₂ j).1
      two_le_matSize := fun j ↦ by
        have hpos : 0 < d (eq₂ j).1 := Nat.pos_of_ne_zero (NeZero.ne _)
        have hne1 : d (eq₂ j).1 ≠ 1 := (eq₂ j).2
        omega
      matField := fun j ↦ D (eq₂ j).1
      instMatField := fun j ↦ littleWedderburn (D (eq₂ j).1)
      instFintypeMatField := fun j ↦ instFintypeD (eq₂ j).1
      equiv := e₀.trans (e_split.trans (RingEquiv.prodCongr e_left e_right)) }⟩

end WedderburnExistence

end Papers.arxiv_2409_01922
