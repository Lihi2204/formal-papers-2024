module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Eghbal, Badri N. Vellambi, Lawrence
   Ong, Parastoo Sadeghi, "Group Complete-$\{s\}$ Pliable Index Coding", arXiv:2405.07151 (v1),
   https://arxiv.org/abs/2405.07151v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2405_07151.Defs

/-!
# MDS Broadcast Achievability Scheme for Group Complete-`{s}` Pliable Index Coding

This module formalizes Theorem 1 (`thm:achievable`, `main.tex`,
lines 283--296) under standard Lean axioms, constructing an explicit zero-error broadcast pliable
index code over a finite field $F$ achieving rate
$$\min\left\{s + t,\; \left\lceil \frac{t}{m - s} \right\rceil (m - s)\right\}.$$

## Main declarations

- `Papers.arxiv_2405_07151.exists_achievable_broadcastCode`: constructs a valid decoding choice
  and broadcast pliable index code (`PliableIndexCode.IsBroadcastCode`) achieving the Theorem 1
  rate for $s < m$ and $t \le g(m - s)$.
- `Papers.arxiv_2405_07151.theorem1_optimalBroadcastRate_le`: upper bound on
  `optimalBroadcastRate F m s g t` for $s \le m$ and $t \le g(m - s)$.
- `Papers.arxiv_2405_07151.theorem1_achievable`: Theorem 1 upper bound on
  `optimalRate F m s g t` for $s \le m$ and $t \le g(m - s)$.

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`), Section IV,
  Theorem 1 (`\label{thm:achievable}`, lines 283--296).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset Function

/-! ### 1. Extension-field Vandermonde MDS single-round primitive -/

section MDS

private abbrev ExtField (F : Type*) [Field F] [Finite F] (m : ℕ) : Type :=
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  FiniteField.Extension F (ringChar F) (m + 1)

private noncomputable def extVecEquiv (F : Type*) [Field F] [Finite F] (m : ℕ) :
    (Fin (m + 1) → F) ≃ₗ[F] ExtField F m := by
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  exact (Module.finBasisOfFinrankEq F (FiniteField.Extension F (ringChar F) (m + 1))
    (FiniteField.finrank_extension F (ringChar F) (m + 1))).equivFun.symm

private theorem m_le_card_extField (F : Type*) [Field F] [Finite F] (m : ℕ) :
    m ≤ Nat.card (ExtField F m) := by
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  have hcard : Nat.card (ExtField F m) = Nat.card F ^ (m + 1) :=
    FiniteField.natCard_extension F (ringChar F) (m + 1)
  have h2F : 2 ≤ Nat.card F := Finite.one_lt_card
  have hm2 : m ≤ 2 ^ (m + 1) := by
    calc m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
  rw [hcard]
  exact hm2.trans (Nat.pow_le_pow_left h2F (m + 1))

private noncomputable def evalPoints (F : Type*) [Field F] [Finite F] (m : ℕ) :
    Fin m ↪ ExtField F m := by
  let : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  let : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  let : Fintype (ExtField F m) := Fintype.ofFinite _
  have hle : m ≤ Fintype.card (ExtField F m) := by
    rw [Fintype.card_eq_nat_card]
    exact m_le_card_extField F m
  exact (Fin.castLEEmb hle).trans (Fintype.equivFin (ExtField F m)).symm.toEmbedding

private def mdsEncode {E : Type*} [CommRing E] {m s : ℕ} (α : Fin m ↪ E)
    (u : Fin m → E) (k : Fin (m - s)) : E :=
  ∑ i : Fin m, α i ^ (k : ℕ) * u i

private noncomputable def mdsUnknownEquiv {m s : ℕ} (S : Finset (Fin m)) (hS : S.card = s) :
    Fin (m - s) ≃ {i : Fin m // i ∈ Sᶜ} := by
  have hcard : Sᶜ.card = m - s := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  exact (Finset.equivFinOfCardEq hcard).symm

private noncomputable def mdsDecode {E : Type*} [Field E] {m s : ℕ} (α : Fin m ↪ E)
    (S : Finset (Fin m)) (hS : S.card = s)
    (y : Fin (m - s) → E) (known : S → E) : {i : Fin m // i ∉ S} → E := by
  let eqv := mdsUnknownEquiv S hS
  let V : Matrix (Fin (m - s)) (Fin (m - s)) E :=
    Matrix.vandermonde (fun j ↦ α (eqv j).1)
  let y' : Fin (m - s) → E := fun k ↦ y k - ∑ i : S, α i.1 ^ (k : ℕ) * known i
  let sol : Fin (m - s) → E := (V.transpose)⁻¹.mulVec y'
  exact fun i ↦ sol (eqv.symm ⟨i.1, mem_compl.mpr i.2⟩)

private theorem mdsDecode_spec {E : Type*} [Field E] {m s : ℕ} (α : Fin m ↪ E)
    (S : Finset (Fin m)) (hS : S.card = s) (u : Fin m → E) :
    ∀ i : {i : Fin m // i ∉ S},
      mdsDecode α S hS (mdsEncode α u) (fun x ↦ u x.1) i = u i.1 := by
  intro i
  dsimp only [mdsDecode]
  set eqv := mdsUnknownEquiv S hS
  set V : Matrix (Fin (m - s)) (Fin (m - s)) E :=
    Matrix.vandermonde (fun j ↦ α (eqv j).1)
  have hinj : Injective (fun j : Fin (m - s) ↦ α (eqv j).1) :=
    α.injective.comp (Subtype.coe_injective.comp eqv.injective)
  have hdetV : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff (v := fun j ↦ α (eqv j).1)).mpr hinj
  have hdetVt : IsUnit V.transpose.det := by
    rw [Matrix.det_transpose]
    exact Ne.isUnit hdetV
  let uU : Fin (m - s) → E := fun j ↦ u (eqv j).1
  have hy' : (fun k : Fin (m - s) ↦ mdsEncode α u k - ∑ x : S, α x.1 ^ (k : ℕ) * u x.1) =
      V.transpose.mulVec uU := by
    ext k
    simp only [mdsEncode, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply, V, uU]
    have hsplit : ∑ x : Fin m, α x ^ (k : ℕ) * u x =
        (∑ x ∈ S, α x ^ (k : ℕ) * u x) + ∑ x ∈ Sᶜ, α x ^ (k : ℕ) * u x := by
      rw [← Finset.sum_add_sum_compl S (fun x ↦ α x ^ (k : ℕ) * u x)]
    have hScoe : (∑ x : S, α x.1 ^ (k : ℕ) * u x.1) = ∑ x ∈ S, α x ^ (k : ℕ) * u x :=
      Finset.sum_coe_sort S (fun x ↦ α x ^ (k : ℕ) * u x)
    have hUcoe : (∑ j : Fin (m - s), α (eqv j).1 ^ (k : ℕ) * u (eqv j).1) =
        ∑ x ∈ Sᶜ, α x ^ (k : ℕ) * u x := by
      rw [← Finset.sum_coe_sort Sᶜ (fun x ↦ α x ^ (k : ℕ) * u x)]
      exact Equiv.sum_comp eqv (fun x : {x : Fin m // x ∈ Sᶜ} ↦ α x.1 ^ (k : ℕ) * u x.1)
    rw [hsplit, hScoe, hUcoe, add_sub_cancel_left]
  rw [hy', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetVt, Matrix.one_mulVec]
  exact congrArg (fun x : {x : Fin m // x ∈ Sᶜ} ↦ u x.1)
    (eqv.apply_symm_apply ⟨i.1, mem_compl.mpr i.2⟩)

end MDS

/-! ### 2. Message decomposition and layer-subset helpers -/

section Helpers

private theorem pos_g_of_fin_mul {m g : ℕ} (j : Fin (m * g)) : 0 < g :=
  Nat.pos_of_ne_zero fun hg0 ↦ by
    have hj : j.1 < m * 0 := hg0 ▸ j.2
    omega

private theorem mod_lt_of_fin_mul {m g : ℕ} (j : Fin (m * g)) : j.1 % g < g :=
  Nat.mod_lt j.1 (pos_g_of_fin_mul j)

private theorem mkMsg_msgGroup_mod {m g : ℕ} (j : Fin (m * g)) :
    mkMsg (msgGroup j) ⟨j.1 % g, mod_lt_of_fin_mul j⟩ = j := by
  ext
  rw [val_mkMsg, val_msgGroup, mul_comm, Nat.div_add_mod]

private theorem mod_mkMsg {m g : ℕ} (i : Fin m) (u : Fin g) :
    (mkMsg i u).1 % g = u.1 := by
  rw [val_mkMsg, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]

private def fullLayerSet {m s g : ℕ} (r : Receiver m s) (rounds : ℕ) :
    Finset (Fin (m * g)) :=
  (univ.filter fun i : Fin m ↦ i ∉ r.groups).biUnion fun i ↦
    (univ.filter fun u : Fin g ↦ u.1 < rounds).image (mkMsg i)

private theorem mem_fullLayerSet_iff {m s g : ℕ} {r : Receiver m s} {rounds : ℕ}
    {j : Fin (m * g)} :
    j ∈ fullLayerSet r rounds ↔ msgGroup j ∉ r.groups ∧ j.1 % g < rounds := by
  simp only [fullLayerSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i, hi, u, hu, rfl⟩
    rw [msgGroup_mkMsg, mod_mkMsg]
    exact ⟨hi, hu⟩
  · rintro ⟨hi, hu⟩
    refine ⟨msgGroup j, hi, ⟨j.1 % g, mod_lt_of_fin_mul j⟩, hu, mkMsg_msgGroup_mod j⟩

private theorem fullLayerSet_disjoint {m s g : ℕ} (r : Receiver m s) (rounds : ℕ) :
    Disjoint (fullLayerSet r rounds) (sideInfoMessages g r) := by
  rw [disjoint_left]
  intro j hj hside
  rw [mem_sideInfoMessages_iff] at hside
  exact (mem_fullLayerSet_iff.mp hj).1 hside

private theorem card_filter_lt {g rounds : ℕ} (hrounds : rounds ≤ g) :
    (univ.filter fun u : Fin g ↦ u.1 < rounds).card = rounds := by
  have heq : univ.filter (fun u : Fin g ↦ u.1 < rounds) =
      (univ : Finset (Fin rounds)).map (Fin.castLEEmb hrounds) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hu
      exact ⟨⟨u.1, hu⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact v.2
  rw [heq, card_map, card_fin]

private theorem card_fullLayerSet {m s g : ℕ} (r : Receiver m s) {rounds : ℕ}
    (hrounds : rounds ≤ g) :
    (fullLayerSet (g := g) r rounds).card = rounds * (m - s) := by
  rw [fullLayerSet, card_biUnion]
  · have himg : ∀ i : Fin m, ((univ.filter fun u : Fin g ↦ u.1 < rounds).image (mkMsg i)).card =
        rounds := by
      intro i
      rw [card_image_of_injective _ fun u₁ u₂ h ↦ (mkMsg_inj.mp h).2, card_filter_lt hrounds]
    simp only [sum_const, himg, smul_eq_mul]
    have hcomp : (univ.filter fun i : Fin m ↦ i ∉ r.groups).card = m - s := by
      have heq : (univ.filter fun i : Fin m ↦ i ∉ r.groups) = r.groupsᶜ := by
        ext i
        simp
      rw [heq, Finset.card_compl, Fintype.card_fin, r.card_groups]
    rw [hcomp, mul_comm]
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro j h₁ h₂
    simp only [mem_image] at h₁ h₂
    rcases h₁ with ⟨u₁, _, rfl⟩
    rcases h₂ with ⟨u₂, _, heq⟩
    exact hne (mkMsg_inj.mp heq).1.symm

private theorem card_filter_lt_diff {m s k : ℕ} (r : Receiver m s) (hk : k ≤ m) :
    k - s ≤ (univ.filter fun i : Fin m ↦ i.1 < k ∧ i ∉ r.groups).card := by
  let A : Finset (Fin m) := univ.filter fun i : Fin m ↦ i.1 < k
  have heq : (univ.filter fun i : Fin m ↦ i.1 < k ∧ i ∉ r.groups) = A \ r.groups := by
    ext i
    simp [A]
  have hsub : A ⊆ (A \ r.groups) ∪ r.groups := fun x hx ↦ by
    by_cases hx' : x ∈ r.groups
    · exact mem_union_right _ hx'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hx'⟩)
  have hle : A.card ≤ (A \ r.groups).card + r.groups.card :=
    (Finset.card_le_card hsub).trans (card_union_le _ _)
  have hA : A.card = k := card_filter_lt hk
  rw [heq]
  rw [hA, r.card_groups] at hle
  omega

end Helpers

/-! ### 3. Pure MDS multi-round code and hybrid MDS-plus-uncoded construction -/

section Codes

private noncomputable def mdsLayersEncode {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (rounds : ℕ) (hrounds : rounds ≤ g)
    (X : Fin (m * g) → Fin (m + 1) → F) :
    Fin ((rounds * (m - s)) * (m + 1)) → F := fun idx ↦
  let α := evalPoints F m
  let e := extVecEquiv F m
  let p := finProdFinEquiv.symm idx
  let c := finProdFinEquiv.symm p.1
  let layer : Fin g := ⟨c.1.1, lt_of_lt_of_le c.1.2 hrounds⟩
  let u : Fin m → ExtField F m := fun i ↦ e (X (mkMsg i layer))
  e.symm (mdsEncode α u c.2) p.2

private noncomputable def mdsLayerDecode {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (rounds : ℕ) (hrounds : rounds ≤ g) (r : Receiver m s)
    (cw : Fin ((rounds * (m - s)) * (m + 1)) → F)
    (side : sideInfoMessages g r → Fin (m + 1) → F)
    (j : Fin (m * g)) (hj_side : j ∉ sideInfoMessages g r)
    (hj_layer : j.1 % g < rounds) : Fin (m + 1) → F :=
  let α := evalPoints F m
  let e := extVecEquiv F m
  let qFin : Fin rounds := ⟨j.1 % g, hj_layer⟩
  let layer : Fin g := ⟨j.1 % g, lt_of_lt_of_le hj_layer hrounds⟩
  let y : Fin (m - s) → ExtField F m := fun k ↦
    e (fun b' ↦ cw (finProdFinEquiv (finProdFinEquiv (qFin, k), b')))
  let known : r.groups → ExtField F m := fun i' ↦
    e (side ⟨mkMsg i'.1 layer, mem_sideInfoMessages_iff.mpr (by rw [msgGroup_mkMsg]; exact i'.2)⟩)
  let hi : msgGroup j ∉ r.groups := fun hmem ↦
    hj_side (mem_sideInfoMessages_iff.mpr hmem)
  e.symm (mdsDecode α r.groups r.card_groups y known ⟨msgGroup j, hi⟩)

private theorem mdsLayerDecode_spec {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (rounds : ℕ) (hrounds : rounds ≤ g) (r : Receiver m s)
    (X : Fin (m * g) → Fin (m + 1) → F)
    (j : Fin (m * g)) (hj_side : j ∉ sideInfoMessages g r)
    (hj_layer : j.1 % g < rounds) :
    mdsLayerDecode rounds hrounds r (mdsLayersEncode rounds hrounds X) (fun u ↦ X u.1)
      j hj_side hj_layer = X j := by
  dsimp only [mdsLayerDecode, mdsLayersEncode]
  let α := evalPoints F m
  let e := extVecEquiv F m
  let layer : Fin g := ⟨j.1 % g, lt_of_lt_of_le hj_layer hrounds⟩
  let u : Fin m → ExtField F m := fun i ↦ e (X (mkMsg i layer))
  have hy : (fun k : Fin (m - s) ↦
      e (fun b' ↦
        let qk := finProdFinEquiv (⟨j.1 % g, hj_layer⟩, k)
        let p := finProdFinEquiv.symm (finProdFinEquiv (qk, b'))
        let c := finProdFinEquiv.symm p.1
        e.symm (mdsEncode α (fun i ↦ e (X (mkMsg i ⟨c.1.1, lt_of_lt_of_le c.1.2 hrounds⟩))) c.2)
          p.2)) = mdsEncode α u := by
    ext k
    simp only [Equiv.symm_apply_apply]
    have hfun : (fun b' : Fin (m + 1) ↦ e.symm (mdsEncode α u k) b') = e.symm (mdsEncode α u k) :=
      rfl
    rw [hfun, LinearEquiv.apply_symm_apply]
  have hknown : (fun i' : r.groups ↦
      e (X (mkMsg i'.1 layer))) = fun i' ↦ u i'.1 := rfl
  have hdec := mdsDecode_spec α r.groups r.card_groups u
    ⟨msgGroup j, fun hmem ↦ hj_side (mem_sideInfoMessages_iff.mpr hmem)⟩
  change e.symm (mdsDecode α r.groups r.card_groups _ _ _) = X j
  rw [hy, hknown, hdec]
  dsimp only [u]
  rw [LinearEquiv.symm_apply_apply, mkMsg_msgGroup_mod]

private noncomputable def mdsLayersCode {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (rounds : ℕ) (hrounds : rounds ≤ g)
    (D : Receiver m s → Finset (Fin (m * g)))
    (hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r))
    (hD_layer : ∀ r : Receiver m s, ∀ j ∈ D r, j.1 % g < rounds) :
    PliableIndexCode F m s g D where
  blockLen := m + 1
  blockLen_pos := Nat.succ_pos m
  codeLen := (rounds * (m - s)) * (m + 1)
  encode := mdsLayersEncode rounds hrounds
  decode r p j :=
    mdsLayerDecode rounds hrounds r p.1 p.2 j.1
      (disjoint_left.mp (hD_disj r) j.2) (hD_layer r j.1 j.2)
  decode_spec := by
    intro r X j
    exact mdsLayerDecode_spec rounds hrounds r X j.1
      (disjoint_left.mp (hD_disj r) j.2) (hD_layer r j.1 j.2)

private theorem isBroadcastCode_mdsLayersCode (F : Type*) [Field F] [Finite F] {m s g : ℕ}
    (rounds : ℕ) (hrounds : rounds ≤ g)
    (D : Receiver m s → Finset (Fin (m * g)))
    (hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r))
    (hD_layer : ∀ r : Receiver m s, ∀ j ∈ D r, j.1 % g < rounds) :
    (mdsLayersCode (F := F) rounds hrounds D hD_disj hD_layer).IsBroadcastCode := by
  rw [PliableIndexCode.isBroadcastCode_def]
  intro r' r j hjD hjSide
  refine ⟨fun p ↦ mdsLayerDecode rounds hrounds r p.1 p.2 j hjSide (hD_layer r' j hjD),
    fun X ↦ ?_⟩
  exact mdsLayerDecode_spec rounds hrounds r X j hjSide (hD_layer r' j hjD)

private theorem rate_mdsLayersCode (F : Type*) [Field F] [Finite F] {m s g : ℕ}
    (rounds : ℕ) (hrounds : rounds ≤ g)
    (D : Receiver m s → Finset (Fin (m * g)))
    (hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r))
    (hD_layer : ∀ r : Receiver m s, ∀ j ∈ D r, j.1 % g < rounds) :
    (mdsLayersCode (F := F) rounds hrounds D hD_disj hD_layer).rate =
      ((rounds * (m - s) : ℕ) : ℝ) := by
  rw [PliableIndexCode.rate_def]
  dsimp only [mdsLayersCode]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  exact mul_div_cancel_right₀ _ hm

private noncomputable def hybridEncode {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (q uCount : ℕ) (hq : q < g) (hu : uCount ≤ m)
    (X : Fin (m * g) → Fin (m + 1) → F) :
    Fin ((q * (m - s) + uCount) * (m + 1)) → F := fun idx ↦
  let p := finProdFinEquiv.symm idx
  match finSumFinEquiv.symm p.1 with
  | Sum.inl c =>
      mdsLayersEncode q hq.le X (finProdFinEquiv (c, p.2))
  | Sum.inr a =>
      X (mkMsg ⟨a.1, lt_of_lt_of_le a.2 hu⟩ ⟨q, hq⟩) p.2

private noncomputable def hybridMsgDecode {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (q uCount : ℕ) (hq : q < g) (r : Receiver m s)
    (cw : Fin ((q * (m - s) + uCount) * (m + 1)) → F)
    (side : sideInfoMessages g r → Fin (m + 1) → F)
    (j : Fin (m * g)) (hj_side : j ∉ sideInfoMessages g r)
    (hj_spec : j.1 % g < q ∨ (j.1 % g = q ∧ (msgGroup j).1 < uCount)) : Fin (m + 1) → F := by
  by_cases hlt : j.1 % g < q
  · let cwLeft : Fin ((q * (m - s)) * (m + 1)) → F := fun idx ↦
      let p := finProdFinEquiv.symm idx
      cw (finProdFinEquiv (finSumFinEquiv (Sum.inl p.1), p.2))
    exact mdsLayerDecode q hq.le r cwLeft side j hj_side hlt
  · have heq : j.1 % g = q ∧ (msgGroup j).1 < uCount := hj_spec.resolve_left hlt
    exact fun b ↦ cw (finProdFinEquiv (finSumFinEquiv (Sum.inr ⟨(msgGroup j).1, heq.2⟩), b))

private theorem hybridMsgDecode_spec {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (q uCount : ℕ) (hq : q < g) (hu : uCount ≤ m) (r : Receiver m s)
    (X : Fin (m * g) → Fin (m + 1) → F)
    (j : Fin (m * g)) (hj_side : j ∉ sideInfoMessages g r)
    (hj_spec : j.1 % g < q ∨ (j.1 % g = q ∧ (msgGroup j).1 < uCount)) :
    hybridMsgDecode q uCount hq r (hybridEncode q uCount hq hu X) (fun u ↦ X u.1)
      j hj_side hj_spec = X j := by
  dsimp only [hybridMsgDecode]
  by_cases hlt : j.1 % g < q
  · simp only [hlt, ↓reduceDIte]
    have hleft : (fun idx : Fin ((q * (m - s)) * (m + 1)) ↦
        let p := finProdFinEquiv.symm idx
        hybridEncode q uCount hq hu X (finProdFinEquiv (finSumFinEquiv (Sum.inl p.1), p.2))) =
        mdsLayersEncode q hq.le X := by
      ext idx
      dsimp only [hybridEncode]
      simp only [Equiv.symm_apply_apply]
      rw [finProdFinEquiv.apply_symm_apply]
    rw [hleft]
    exact mdsLayerDecode_spec q hq.le r X j hj_side hlt
  · simp only [hlt, ↓reduceDIte]
    have heq : j.1 % g = q ∧ (msgGroup j).1 < uCount := hj_spec.resolve_left hlt
    ext b
    dsimp only [hybridEncode]
    simp only [Equiv.symm_apply_apply]
    have hlayer : (⟨q, hq⟩ : Fin g) = ⟨j.1 % g, mod_lt_of_fin_mul j⟩ := by
      ext
      exact heq.1.symm
    have hgrp : (⟨(msgGroup j).1, lt_of_lt_of_le heq.2 hu⟩ : Fin m) = msgGroup j := by
      ext
      rfl
    rw [hlayer, hgrp, mkMsg_msgGroup_mod]

private noncomputable def hybridCode {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    (q uCount : ℕ) (hq : q < g) (hu : uCount ≤ m)
    (D : Receiver m s → Finset (Fin (m * g)))
    (hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r))
    (hD_spec : ∀ r : Receiver m s, ∀ j ∈ D r,
      j.1 % g < q ∨ (j.1 % g = q ∧ (msgGroup j).1 < uCount)) :
    PliableIndexCode F m s g D where
  blockLen := m + 1
  blockLen_pos := Nat.succ_pos m
  codeLen := (q * (m - s) + uCount) * (m + 1)
  encode := hybridEncode q uCount hq hu
  decode r p j :=
    hybridMsgDecode q uCount hq r p.1 p.2 j.1
      (disjoint_left.mp (hD_disj r) j.2) (hD_spec r j.1 j.2)
  decode_spec := by
    intro r X j
    exact hybridMsgDecode_spec q uCount hq hu r X j.1
      (disjoint_left.mp (hD_disj r) j.2) (hD_spec r j.1 j.2)

private theorem isBroadcastCode_hybridCode (F : Type*) [Field F] [Finite F] {m s g : ℕ}
    (q uCount : ℕ) (hq : q < g) (hu : uCount ≤ m)
    (D : Receiver m s → Finset (Fin (m * g)))
    (hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r))
    (hD_spec : ∀ r : Receiver m s, ∀ j ∈ D r,
      j.1 % g < q ∨ (j.1 % g = q ∧ (msgGroup j).1 < uCount)) :
    (hybridCode (F := F) q uCount hq hu D hD_disj hD_spec).IsBroadcastCode := by
  rw [PliableIndexCode.isBroadcastCode_def]
  intro r' r j hjD hjSide
  refine ⟨fun p ↦ hybridMsgDecode q uCount hq r p.1 p.2 j hjSide (hD_spec r' j hjD),
    fun X ↦ ?_⟩
  exact hybridMsgDecode_spec q uCount hq hu r X j hjSide (hD_spec r' j hjD)

private theorem rate_hybridCode (F : Type*) [Field F] [Finite F] {m s g : ℕ}
    (q uCount : ℕ) (hq : q < g) (hu : uCount ≤ m)
    (D : Receiver m s → Finset (Fin (m * g)))
    (hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r))
    (hD_spec : ∀ r : Receiver m s, ∀ j ∈ D r,
      j.1 % g < q ∨ (j.1 % g = q ∧ (msgGroup j).1 < uCount)) :
    (hybridCode (F := F) q uCount hq hu D hD_disj hD_spec).rate =
      ((q * (m - s) + uCount : ℕ) : ℝ) := by
  rw [PliableIndexCode.rate_def]
  dsimp only [hybridCode]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  exact mul_div_cancel_right₀ _ hm

end Codes

/-! ### 4. Ceiling identity and Theorem 1 -/

section Theorem1

private theorem ceil_div_eq_of_mod_zero {t d : ℕ} (hd : 0 < d) (hmod : t % d = 0) :
    ⌈(t : ℝ) / (d : ℝ)⌉₊ = t / d := by
  have ht : t = (t / d) * d := by
    have h := Nat.div_add_mod t d
    rw [hmod, add_zero, mul_comm] at h
    exact h.symm
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  conv_lhs => rw [ht]
  push_cast
  rw [mul_div_cancel_right₀ _ hd_ne, Nat.ceil_natCast]

private theorem ceil_div_eq_of_mod_pos {t d : ℕ} (hd : 0 < d) (hmod : 0 < t % d) :
    ⌈(t : ℝ) / (d : ℝ)⌉₊ = t / d + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hq : t = (t / d) * d + t % d := by
    rw [mul_comm]
    exact (Nat.div_add_mod t d).symm
  have hlt1 : ((t / d : ℕ) : ℝ) < (t : ℝ) / (d : ℝ) := by
    rw [lt_div_iff₀ hd_pos]
    exact_mod_cast (by
      have h1 : (t / d) * d < (t / d) * d + t % d := Nat.lt_add_of_pos_right hmod
      linarith)
  have hle2 : (t : ℝ) / (d : ℝ) ≤ ((t / d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    exact_mod_cast (by
      have h2 : t % d < d := Nat.mod_lt t hd
      nlinarith)
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  exact ⟨by push_cast; exact hlt1, hle2⟩

/-- **Theorem 1 (Code Construction)** (`thm:achievable`, `main.tex:283-296`): for $s < m$ and
$t \le g(m - s)$, there exists a valid decoding choice `D` and broadcast pliable index code `C`
over `F` achieving rate $\min\{s + t, \lceil t / (m - s) \rceil (m - s)\}$. -/
theorem exists_achievable_broadcastCode (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s < m) (ht : t ≤ g * (m - s)) :
    ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
      (C : PliableIndexCode F m s g D),
      C.IsBroadcastCode ∧
        C.rate = ((min (s + t) (⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ * (m - s)) : ℕ) : ℝ) := by
  set d : ℕ := m - s
  have hd : 0 < d := Nat.sub_pos_of_lt hsm
  set q : ℕ := t / d
  set t' : ℕ := t % d
  have hdiv : q * d + t' = t := by
    rw [mul_comm]
    exact Nat.div_add_mod t d
  have ht' : t' < d := Nat.mod_lt t hd
  by_cases hmod : t' = 0
  · have htq : t = q * d := by omega
    have hqg : q ≤ g := by
      rw [htq] at ht
      exact Nat.le_of_mul_le_mul_right ht hd
    let D : Receiver m s → Finset (Fin (m * g)) := fun r ↦ fullLayerSet r q
    have hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) :=
      fun r ↦ fullLayerSet_disjoint r q
    have hD_layer : ∀ r : Receiver m s, ∀ j ∈ D r, j.1 % g < q :=
      fun r j hj ↦ (mem_fullLayerSet_iff.mp hj).2
    have hD : IsDecodingChoice m s g t D := by
      rw [isDecodingChoice_iff]
      intro r
      refine ⟨hD_disj r, ?_⟩
      rw [card_fullLayerSet r hqg, htq]
    let C := mdsLayersCode (F := F) q hqg D hD_disj hD_layer
    refine ⟨D, hD, C, isBroadcastCode_mdsLayersCode F q hqg D hD_disj hD_layer, ?_⟩
    rw [rate_mdsLayersCode F q hqg D hD_disj hD_layer, ceil_div_eq_of_mod_zero hd hmod]
    have hmin : min (s + t) (q * d) = q * d := by omega
    rw [hmin]
  · have ht'_pos : 0 < t' := Nat.pos_of_ne_zero hmod
    have hqg : q < g := by
      by_contra hge
      have hge' : g ≤ q := le_of_not_gt hge
      have hmul : g * d ≤ q * d := Nat.mul_le_mul_right d hge'
      omega
    by_cases hcase : s + t' < d
    · have hst'm : s + t' ≤ m := by omega
      have hex : ∀ r : Receiver m s, ∃ T : Finset (Fin m),
          T ⊆ (univ.filter fun i : Fin m ↦ i.1 < s + t' ∧ i ∉ r.groups) ∧ T.card = t' := by
        intro r
        exact exists_subset_card_eq
          (by simpa [Nat.add_sub_cancel_left] using card_filter_lt_diff r hst'm)
      choose T hT_sub hT_card using hex
      let D : Receiver m s → Finset (Fin (m * g)) := fun r ↦
        fullLayerSet r q ∪ (T r).image (fun i ↦ mkMsg i ⟨q, hqg⟩)
      have hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) := by
        intro r
        refine disjoint_union_left.mpr ⟨fullLayerSet_disjoint r q, ?_⟩
        rw [disjoint_left]
        intro j hj hside
        simp only [mem_image] at hj
        rcases hj with ⟨i, hiT, rfl⟩
        rw [mem_sideInfoMessages_iff, msgGroup_mkMsg] at hside
        have hi_cand := (mem_filter.mp (hT_sub r hiT)).2.2
        exact hi_cand hside
      have hD_spec : ∀ r : Receiver m s, ∀ j ∈ D r,
          j.1 % g < q ∨ (j.1 % g = q ∧ (msgGroup j).1 < s + t') := by
        intro r j hj
        rcases mem_union.mp hj with hjL | hjR
        · exact Or.inl (mem_fullLayerSet_iff.mp hjL).2
        · simp only [mem_image] at hjR
          rcases hjR with ⟨i, hiT, rfl⟩
          rw [mod_mkMsg, msgGroup_mkMsg]
          exact Or.inr ⟨rfl, (mem_filter.mp (hT_sub r hiT)).2.1⟩
      have hD : IsDecodingChoice m s g t D := by
        rw [isDecodingChoice_iff]
        intro r
        refine ⟨hD_disj r, ?_⟩
        have hdisjLR : Disjoint (fullLayerSet (g := g) r q)
            ((T r).image (fun i ↦ mkMsg i ⟨q, hqg⟩)) := by
          rw [disjoint_left]
          intro j hjL hjR
          simp only [mem_image] at hjR
          rcases hjR with ⟨i, _, rfl⟩
          have hlt := (mem_fullLayerSet_iff.mp hjL).2
          rw [mod_mkMsg] at hlt
          exact Nat.lt_irrefl q hlt
        have hinjR : Injective (fun i : Fin m ↦ mkMsg i ⟨q, hqg⟩) :=
          fun i₁ i₂ h ↦ (mkMsg_inj.mp h).1
        rw [card_union_of_disjoint hdisjLR, card_fullLayerSet r hqg.le,
          card_image_of_injective _ hinjR, hT_card r, hdiv]
      let C := hybridCode (F := F) q (s + t') hqg hst'm D hD_disj hD_spec
      refine ⟨D, hD, C, isBroadcastCode_hybridCode F q (s + t') hqg hst'm D hD_disj hD_spec, ?_⟩
      rw [rate_hybridCode F q (s + t') hqg hst'm D hD_disj hD_spec,
        ceil_div_eq_of_mod_pos hd ht'_pos]
      have hrate_eq : q * d + (s + t') = s + t := by omega
      have hmin : min (s + t) ((q + 1) * d) = s + t := by
        apply min_eq_left
        calc s + t = q * d + (s + t') := hrate_eq.symm
          _ ≤ q * d + d := Nat.add_le_add_left hcase.le _
          _ = (q + 1) * d := by ring
      rw [hrate_eq, hmin]
    · have hdle : d ≤ s + t' := le_of_not_gt hcase
      have hq1g : q + 1 ≤ g := hqg
      have htle : t ≤ (q + 1) * d := by
        calc t = q * d + t' := hdiv.symm
          _ ≤ q * d + d := Nat.add_le_add_left ht'.le _
          _ = (q + 1) * d := by ring
      have hex : ∀ r : Receiver m s, ∃ D' : Finset (Fin (m * g)),
          D' ⊆ fullLayerSet r (q + 1) ∧ D'.card = t := by
        intro r
        apply exists_subset_card_eq
        rw [card_fullLayerSet r hq1g]
        exact htle
      choose D hD_sub hD_card using hex
      have hD_disj : ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) :=
        fun r ↦ (fullLayerSet_disjoint r (q + 1)).mono_left (hD_sub r)
      have hD_layer : ∀ r : Receiver m s, ∀ j ∈ D r, j.1 % g < q + 1 :=
        fun r j hj ↦ (mem_fullLayerSet_iff.mp (hD_sub r hj)).2
      have hD : IsDecodingChoice m s g t D := by
        rw [isDecodingChoice_iff]
        intro r
        exact ⟨hD_disj r, hD_card r⟩
      let C := mdsLayersCode (F := F) (q + 1) hq1g D hD_disj hD_layer
      refine ⟨D, hD, C, isBroadcastCode_mdsLayersCode F (q + 1) hq1g D hD_disj hD_layer, ?_⟩
      rw [rate_mdsLayersCode F (q + 1) hq1g D hD_disj hD_layer, ceil_div_eq_of_mod_pos hd ht'_pos]
      have hmin : min (s + t) ((q + 1) * d) = (q + 1) * d := by
        apply min_eq_right
        calc (q + 1) * d = q * d + d := by ring
          _ ≤ q * d + (s + t') := Nat.add_le_add_left hdle _
          _ = s + t := by omega
      rw [hmin]

private theorem min_natCast_eq (a b : ℕ) :
    ((min a b : ℕ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  exact_mod_cast rfl

private theorem optimalBroadcastRate_le_zero_of_eq {F : Type*}
    {m g t : ℕ} (ht : t ≤ g * (m - m)) :
    optimalBroadcastRate F m m g t ≤
      min ((m : ℝ) + t) ((⌈(t : ℝ) / ((m - m : ℕ) : ℝ)⌉₊ : ℝ) * (m - m)) := by
  have ht0 : t = 0 := by
    rw [Nat.sub_self, mul_zero] at ht
    omega
  subst ht0
  let D : Receiver m m → Finset (Fin (m * g)) := fun _ ↦ ∅
  have hD : IsDecodingChoice m m g 0 D := by
    rw [isDecodingChoice_iff]
    intro r
    exact ⟨disjoint_empty_left _, card_empty⟩
  let C : PliableIndexCode F m m g D :=
    { blockLen := 1
      blockLen_pos := Nat.one_pos
      codeLen := 0
      encode := fun _ ↦ Fin.elim0
      decode := fun _ _ j ↦ (Finset.notMem_empty j.1 j.2).elim
      decode_spec := fun _ _ j ↦ (Finset.notMem_empty j.1 j.2).elim }
  have hB : C.IsBroadcastCode := by
    rw [PliableIndexCode.isBroadcastCode_def]
    intro _ _ j hj _
    exact (Finset.notMem_empty j hj).elim
  have hle := optimalBroadcastRate_le_rate hD C hB
  have hrate : C.rate = 0 := by
    rw [PliableIndexCode.rate_def]
    simp [C]
  have hrhs : min ((m : ℝ) + (0 : ℕ)) ((⌈((0 : ℕ) : ℝ) / ((m - m : ℕ) : ℝ)⌉₊ : ℝ) * (m - m)) =
      0 := by
    simp
  rw [hrate] at hle
  rw [hrhs]
  exact hle

/-- **Theorem 1 (Broadcast Rate Upper Bound)** (`thm:achievable`, `main.tex:283-296`):
under $s \le m$ and $t \le g(m - s)$, the optimal broadcast-code rate satisfies
$R'(m,s,g,t) \le \min\{s + t, \lceil t / (m - s) \rceil (m - s)\}$. -/
theorem theorem1_optimalBroadcastRate_le (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s ≤ m) (ht : t ≤ g * (m - s)) :
    optimalBroadcastRate F m s g t ≤
      min ((s : ℝ) + t) ((⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ : ℝ) * (m - s)) := by
  rcases hsm.eq_or_lt with rfl | hlt
  · exact optimalBroadcastRate_le_zero_of_eq ht
  · obtain ⟨D, hD, C, hB, hrate⟩ := exists_achievable_broadcastCode F hlt ht
    calc optimalBroadcastRate F m s g t ≤ C.rate := optimalBroadcastRate_le_rate hD C hB
      _ = ((min (s + t) (⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ * (m - s)) : ℕ) : ℝ) := hrate
      _ = min ((s : ℝ) + t) ((⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ : ℝ) * (m - s)) := by
        rw [min_natCast_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsm]

/-- **Theorem 1 (Achievability)** (`thm:achievable`, `main.tex:283-296`):
under $s \le m$ and $t \le g(m - s)$, the optimal pliable index coding rate satisfies
$R^*(m,s,g,t) \le \min\{s + t, \lceil t / (m - s) \rceil (m - s)\}$. -/
theorem theorem1_achievable (F : Type*) [Field F] [Finite F]
    {m s g t : ℕ} (hsm : s ≤ m) (ht : t ≤ g * (m - s)) :
    optimalRate F m s g t ≤
      min ((s : ℝ) + t) ((⌈(t : ℝ) / ((m - s : ℕ) : ℝ)⌉₊ : ℝ) * (m - s)) :=
  (optimalRate_le_optimalBroadcastRate F ht).trans
    (theorem1_optimalBroadcastRate_le F hsm ht)

end Theorem1

end Papers.arxiv_2405_07151
