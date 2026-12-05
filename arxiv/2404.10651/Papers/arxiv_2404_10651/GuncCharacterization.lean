module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10651.GuncRings

import Mathlib.Tactic.NoncommRing

/-!
# Structural Characterization of GUNC Rings

This module formalizes the structural characterization of generalized uniquely nil-clean (GUNC)
rings in Section 2 (Corollary 2.7 through Corollary 2.13) of Peter Danchev, Omid Hasanzadeh, Arash
Javan, and Ahmad Moussavi, *Rings whose Non-Invertible Elements are Strongly Nil-Clean*
(`arXiv:2404.10651v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.IsGUNC.isUniquelyNilCleanRing_corner_of_ne_zero_ne_one`: for any
  nontrivial idempotent $e$ in a GUNC ring $R$, the corner ring $eRe$ is uniquely nil-clean.
- `Papers.arxiv_2404_10651.IsGUNC.isDedekindFiniteMonoid`: every GUNC ring is directly finite.
- `Papers.arxiv_2404_10651.isGUNC_of_isLocalRing_of_jacobson_nil`: every local ring with nil
  Jacobson radical is GUNC.
- `Papers.arxiv_2404_10651.isGUNC_iff_local_or_uniquelyNilClean`: dichotomy characterizing GUNC
  rings as either local rings with nil Jacobson radical or uniquely nil-clean rings.
- `Papers.arxiv_2404_10651.IsGUNC.jacobson_nil`: the Jacobson radical of any GUNC ring is nil.
- `Papers.arxiv_2404_10651.IsGUNC.mem_jacobson_iff_isNilpotent`: in any GUNC ring,
  $J(R) = \mathrm{Nil}(R)$.

## Source correspondence

- Section 2, Corollary 2.7 (`\label{cor2.7}`, second part):
  `IsGUNC.isUniquelyNilCleanRing_corner_of_ne_zero_ne_one`.
- Section 2, Proposition 2.8: `IsGUNC.isDedekindFiniteMonoid`.
- Section 2, Proposition 2.9: `isGUNC_of_isLocalRing_of_jacobson_nil`.
- Section 2, Lemma 2.10: `isGUNC_iff_local_or_uniquelyNilClean`.
- Section 2, Corollary 2.12: `IsGUNC.jacobson_nil`.
- Section 2, Corollary 2.13: `IsGUNC.mem_jacobson_iff_isNilpotent`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_10651

universe u v

section SectionTwoPartTwo

variable {R : Type u} [Ring R]

private theorem pi_isUnit_iff_aux {ι : Type v} {S : ι → Type u} [∀ i, Monoid (S i)]
    (f : ∀ i, S i) : IsUnit f ↔ ∀ i, IsUnit (f i) := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨⟨u.val i, u.inv i, congrFun u.val_inv i, congrFun u.inv_val i⟩, rfl⟩
  · intro h
    choose u hu using h
    refine ⟨⟨fun i ↦ u i, fun i ↦ (u i).inv, funext fun i ↦ (u i).val_inv,
      funext fun i ↦ (u i).inv_val⟩, funext hu⟩

private theorem isUniquelyNilCleanRing_prod {A B : Type*} [Ring A] [Ring B]
    (hA : Ring.IsUniquelyNilCleanRing A) (hB : Ring.IsUniquelyNilCleanRing B) :
    Ring.IsUniquelyNilCleanRing (A × B) := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
  obtain ⟨ea, ⟨hea, ⟨ka, hka⟩⟩, hua⟩ := hA.isUniquelyNilCleanElement a
  obtain ⟨eb, ⟨heb, ⟨kb, hkb⟩⟩, hub⟩ := hB.isUniquelyNilCleanElement b
  refine ⟨(ea, eb), ⟨Prod.ext hea.eq heb.eq, ⟨max ka kb, Prod.ext ?_ ?_⟩⟩, ?_⟩
  · change (a - ea) ^ max ka kb = 0
    rw [← Nat.add_sub_of_le (le_max_left ka kb), pow_add, hka, zero_mul]
  · change (b - eb) ^ max ka kb = 0
    rw [← Nat.add_sub_of_le (le_max_right ka kb), pow_add, hkb, zero_mul]
  · rintro ⟨fa, fb⟩ ⟨hf, ⟨m, hm⟩⟩
    exact Prod.ext
      (hua fa ⟨congrArg Prod.fst hf.eq, ⟨m, congrArg Prod.fst hm⟩⟩)
      (hub fb ⟨congrArg Prod.snd hf.eq, ⟨m, congrArg Prod.snd hm⟩⟩)

/-- If $R$ is GUNC and $e^2 = e \in R$ is a nontrivial idempotent ($e \neq 0$ and $e \neq 1$),
then the corner ring $eRe$ is uniquely nil-clean. -/
theorem IsGUNC.isUniquelyNilCleanRing_corner_of_ne_zero_ne_one (hR : IsGUNC R) {e : R}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    Ring.IsUniquelyNilCleanRing he.Corner := by
  have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
  have : Nontrivial he.Corner := ⟨⟨⟨e, ⟨e, by dsimp only; rw [he.eq, he.eq]⟩⟩, 0, fun h ↦
    he0 (congrArg Subtype.val h)⟩⟩
  have : Nontrivial he.one_sub.Corner :=
    ⟨⟨⟨1 - e, ⟨1 - e, by dsimp only; rw [he.one_sub.eq, he.one_sub.eq]⟩⟩, 0, fun h ↦
      sub_ne_zero.mpr he1.symm (congrArg Subtype.val h)⟩⟩
  let φ : R ≃+* he.Corner × he.one_sub.Corner := peirceCornerProdEquiv he
  let F : Bool → Type u := fun b ↦ match b with
    | true => he.Corner
    | false => he.one_sub.Corner
  let instRingF : ∀ b : Bool, Ring (F b) := fun b ↦ match b with
    | true => inferInstanceAs (Ring he.Corner)
    | false => inferInstanceAs (Ring he.one_sub.Corner)
  have : ∀ b : Bool, Nontrivial (F b) := fun b ↦ match b with
    | true => inferInstanceAs (Nontrivial he.Corner)
    | false => inferInstanceAs (Nontrivial he.one_sub.Corner)
  have hpi : IsGUNC (∀ b : Bool, F b) := by
    intro x hx
    have hx' : ¬ IsUnit (φ.symm (x true, x false)) := by
      intro hu
      apply hx
      rw [pi_isUnit_iff_aux]
      have hmap : IsUnit (x true, x false) := by
        have h1 : φ (φ.symm (x true, x false)) = (x true, x false) := φ.apply_symm_apply _
        rw [← h1]
        exact hu.map φ.toRingHom
      intro b; cases b
      · exact hmap.map (RingHom.snd _ _)
      · exact hmap.map (RingHom.fst _ _)
    obtain ⟨f, ⟨hf, hnil⟩, huniq⟩ := hR (φ.symm (x true, x false)) hx'
    refine ⟨fun b ↦ match b with | true => (φ f).1 | false => (φ f).2, ⟨?_, ?_⟩, ?_⟩
    · have hf' : φ f * φ f = φ f := by
        rw [← map_mul]
        exact congrArg φ hf.eq
      funext b; cases b
      · exact congrArg Prod.snd hf'
      · exact congrArg Prod.fst hf'
    · obtain ⟨k, hk⟩ := hnil
      refine ⟨k, ?_⟩
      have hpow : ((x true, x false) - φ f) ^ k = 0 := by
        have h1 : (φ (φ.symm (x true, x false) - f)) ^ k = 0 := by
          rw [← map_pow, hk, map_zero]
        simpa only [map_sub, φ.apply_symm_apply] using h1
      funext b; cases b
      · exact congrArg Prod.snd hpow
      · exact congrArg Prod.fst hpow
    · intro g ⟨hg, hgnil⟩
      have hfg : φ.symm (g true, g false) = f := huniq (φ.symm (g true, g false)) ⟨by
        rw [IsIdempotentElem, ← map_mul]
        congr 1
        exact Prod.ext (congrFun hg.eq true) (congrFun hg.eq false), by
        obtain ⟨k, hk⟩ := hgnil
        refine ⟨k, ?_⟩
        have hsub : φ.symm (x true, x false) - φ.symm (g true, g false) =
            φ.symm ((x true, x false) - (g true, g false)) :=
          (map_sub φ.symm (x true, x false) (g true, g false)).symm
        have hk1 : (((x true, x false) - (g true, g false)) ^ k).1 =
            (0 : he.Corner × he.one_sub.Corner).1 := congrFun hk true
        have hk2 : (((x true, x false) - (g true, g false)) ^ k).2 =
            (0 : he.Corner × he.one_sub.Corner).2 := congrFun hk false
        have hk' : ((x true, x false) - (g true, g false)) ^ k = 0 := Prod.ext hk1 hk2
        rw [hsub, ← map_pow, hk', map_zero]⟩
      have hfg' : (g true, g false) = φ f := by
        simpa only [φ.apply_symm_apply] using congrArg φ hfg
      funext b; cases b
      · exact congrArg Prod.snd hfg'
      · exact congrArg Prod.fst hfg'
  exact isGUNC_pi_iff.mp hpi true

/-- Every generalized uniquely nil-clean ring is directly finite (`IsDedekindFiniteMonoid`). -/
theorem IsGUNC.isDedekindFiniteMonoid (hR : IsGUNC R) : IsDedekindFiniteMonoid R :=
  @Ring.IsIdempotentCentral.isDedekindFiniteMonoid R _ hR.isIdempotentCentral

/-- Every local ring whose Jacobson radical is nil is generalized uniquely nil-clean. -/
theorem isGUNC_of_isLocalRing_of_jacobson_nil (hloc : IsLocalRing R)
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) : IsGUNC R := by
  intro a ha
  have haJ : a ∈ Ring.jacobson R := by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    by_cases h1 : IsUnit (1 + r * a)
    · exact h1
    · have hra : IsUnit (r * a) := by
        have hsum : IsUnit ((1 + r * a) + -(r * a)) := by simp
        rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h1' | h2
        · exact False.elim (h1 h1')
        · obtain ⟨v, hv⟩ := h2
          exact ⟨-v, by simp [hv]⟩
      exfalso
      exact ha (isUnit_of_mul_isUnit_right hra)
  have hanil : IsNilpotent a := hJ a haJ
  refine ⟨0, ⟨IsIdempotentElem.zero, by simpa using hanil⟩, ?_⟩
  rintro f ⟨hf, hfnil⟩
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hf with rfl | rfl
  · rfl
  · exfalso
    have hu : IsUnit a := by
      have : a = 1 + (a - 1) := (add_sub_cancel 1 a).symm
      rw [this]
      exact isUnit_one_add_of_isNilpotent hfnil
    exact ha hu

/-- A ring $R$ is GUNC if and only if either $R$ is local with nil Jacobson radical, or $R$ is
uniquely nil-clean. -/
theorem isGUNC_iff_local_or_uniquelyNilClean :
    IsGUNC R ↔
      (IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨ Ring.IsUniquelyNilCleanRing R := by
  constructor
  · intro hR
    have hdf : IsDedekindFiniteMonoid R := hR.isDedekindFiniteMonoid
    have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
    by_cases hnt : Nontrivial R
    · by_cases hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1
      · left
        have hnu_nil : ∀ a : R, ¬ IsUnit a → IsNilpotent a := by
          intro a ha
          obtain ⟨e, ⟨he, hnil⟩, _⟩ := hR a ha
          rcases hidem e he with rfl | rfl
          · simpa using hnil
          · exfalso
            have : a = 1 + (a - 1) := (add_sub_cancel 1 a).symm
            rw [this] at ha
            exact ha (isUnit_one_add_of_isNilpotent hnil)
        have hloc : IsLocalRing R := by
          refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · right
            obtain ⟨u, hu⟩ := hab
            have h1 : (↑u⁻¹ : R) * a + (↑u⁻¹ : R) * b = 1 := by
              rw [← mul_add, ← hu, Units.inv_mul]
            have hnu_ua : ¬ IsUnit ((↑u⁻¹ : R) * a) := fun h ↦ ha (isUnit_of_mul_isUnit_right h)
            have hnil_ua : IsNilpotent ((↑u⁻¹ : R) * a) := hnu_nil _ hnu_ua
            have hub : IsUnit ((↑u⁻¹ : R) * b) := by
              have heq : (↑u⁻¹ : R) * b = 1 - (↑u⁻¹ : R) * a := eq_sub_of_add_eq' h1
              rw [heq]
              exact isUnit_one_sub_of_isNilpotent hnil_ua
            exact isUnit_of_mul_isUnit_right hub
        refine ⟨hloc, fun x hx ↦ hnu_nil x fun hu ↦ ?_⟩
        rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hx
        obtain ⟨u, hu_eq⟩ := hu
        have h0 := hx (-(↑u⁻¹ : R))
        have hcalc : 1 + (-(↑u⁻¹ : R)) * (↑u : R) = 0 := by
          rw [neg_mul, Units.inv_mul, add_neg_cancel]
        rw [← hu_eq, hcalc] at h0
        exact not_isUnit_zero h0
      · right
        push Not at hidem
        obtain ⟨e, he, he0, he1⟩ := hidem
        have hc1 : Ring.IsUniquelyNilCleanRing he.Corner :=
          hR.isUniquelyNilCleanRing_corner_of_ne_zero_ne_one he he0 he1
        have hc2 : Ring.IsUniquelyNilCleanRing he.one_sub.Corner :=
          hR.isUniquelyNilCleanRing_corner_of_ne_zero_ne_one he.one_sub
            (sub_ne_zero.mpr he1.symm) (fun h ↦ he0 (sub_eq_self.mp h))
        exact (peirceCornerProdEquiv he).isUniquelyNilCleanRing_iff.mpr
          (isUniquelyNilCleanRing_prod hc1 hc2)
    · right
      rw [not_nontrivial_iff_subsingleton] at hnt
      exact inferInstance
  · rintro (⟨hloc, hJ⟩ | hunc)
    · exact isGUNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · exact @isGUNC_of_isUniquelyNilCleanRing R _ hunc

/-- The Jacobson radical of any generalized uniquely nil-clean ring is nil. -/
theorem IsGUNC.jacobson_nil (hR : IsGUNC R) : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
  rcases isGUNC_iff_local_or_uniquelyNilClean.mp hR with ⟨_, hJ⟩ | hunc
  · exact hJ
  · intro x hx
    obtain ⟨e, ⟨he, hnil⟩, _⟩ := hunc.isUniquelyNilCleanElement x
    have hcomm : e * x = x * e := (hR.isIdempotentCentral.commute_of_isIdempotentElem he x).eq
    let q := x - e
    have hq_nil : IsNilpotent q := hnil
    have hxq : x = e + q := (add_sub_cancel e x).symm
    have hcomm_eq : e * q = q * e := by
      calc e * q = e * (x - e) := rfl
        _ = e * x - e * e := by noncomm_ring
        _ = x * e - e * e := by rw [hcomm]
        _ = (x - e) * e := by noncomm_ring
    have hu1x : IsUnit (1 - x) := by
      have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (-1)
      simpa [sub_eq_add_neg] using h1
    obtain ⟨u, hu⟩ := hu1x
    have he1x : e * (1 - x) = -(q * e) := by
      calc e * (1 - x) = e - e * x := by noncomm_ring
        _ = e - x * e := by rw [hcomm]
        _ = e - (e + q) * e := by rw [← hxq]
        _ = e - e * e - q * e := by noncomm_ring
        _ = -(q * e) := by rw [he.eq]; noncomm_ring
    have he_eq : e = -(q * e) * ↑u⁻¹ := by
      calc e = e * ((1 - x) * ↑u⁻¹) := by rw [← hu, Units.mul_inv, mul_one]
        _ = (e * (1 - x)) * ↑u⁻¹ := by simp only [mul_assoc]
        _ = -(q * e) * ↑u⁻¹ := by rw [he1x]
    have hcomm_qu : Commute (-(q * e)) (↑u⁻¹ : R) := by
      have hcomm1 : Commute (-(q * e)) (1 - x) := by
        rw [Commute, SemiconjBy]
        have hq_x : q * x = x * q := by
          calc q * x = q * (e + q) := by rw [← hxq]
            _ = q * e + q * q := by noncomm_ring
            _ = e * q + q * q := by rw [hcomm_eq]
            _ = (e + q) * q := by noncomm_ring
            _ = x * q := by rw [hxq]
        calc -(q * e) * (1 - x) = -(q * e) + q * (e * x) := by noncomm_ring
          _ = -(q * e) + q * (x * e) := by rw [hcomm]
          _ = -(q * e) + (q * x) * e := by simp only [mul_assoc]
          _ = -(q * e) + (x * q) * e := by rw [hq_x]
          _ = (1 - x) * -(q * e) := by noncomm_ring
      rw [Commute, SemiconjBy]
      calc -(q * e) * ↑u⁻¹ = ↑u⁻¹ * (↑u * -(q * e)) * ↑u⁻¹ := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u⁻¹ * ((1 - x) * -(q * e)) * ↑u⁻¹ := by rw [hu]
        _ = ↑u⁻¹ * (-(q * e) * (1 - x)) * ↑u⁻¹ := by rw [hcomm1.eq]
        _ = ↑u⁻¹ * (-(q * e) * ↑u) * ↑u⁻¹ := by rw [← hu]
        _ = ↑u⁻¹ * -(q * e) := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    have hqe_nil : IsNilpotent (-(q * e)) := by
      obtain ⟨k, hk⟩ := hq_nil
      refine ⟨k, ?_⟩
      have hcomm_qe : Commute q e := hcomm_eq.symm
      rw [neg_pow, hcomm_qe.mul_pow, hk, zero_mul, mul_zero]
    have he_nil : IsNilpotent e := by
      obtain ⟨k, hk⟩ := hqe_nil
      refine ⟨k, ?_⟩
      rw [he_eq, hcomm_qu.mul_pow, hk, zero_mul]
    have he0 : e = 0 := he.eq_zero_of_isNilpotent he_nil
    have hxq' : x = q := by rw [hxq, he0, zero_add]
    rw [hxq']
    exact hq_nil

/-- In any generalized uniquely nil-clean ring $R$, an element belongs to the Jacobson radical
$J(R)$ if and only if it is nilpotent. -/
theorem IsGUNC.mem_jacobson_iff_isNilpotent (hR : IsGUNC R) (x : R) :
    x ∈ Ring.jacobson R ↔ IsNilpotent x := by
  refine ⟨fun hx ↦ hR.jacobson_nil x hx, fun hx ↦ ?_⟩
  have hab : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
  have hrad : ∀ y : R, y ^ 2 ∈ Ring.jacobson R → y ∈ Ring.jacobson R := by
    intro y hy2
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    by_contra hnu
    obtain ⟨e, ⟨he, hnil⟩, _⟩ := hR (1 + r * y) hnu
    have hcomm_e : ∀ z : R, (1 - e) * z = z * (1 - e) :=
      fun z ↦ (hab.commute_of_isIdempotentElem he.one_sub z).eq
    let n := (1 + r * y) - e
    have heq : 1 + r * y = e + n := (add_sub_cancel e (1 + r * y)).symm
    have h1e_eq : (1 - e) + r * y * (1 - e) = n * (1 - e) := by
      calc (1 - e) + r * y * (1 - e) = (1 + r * y) * (1 - e) := by noncomm_ring
        _ = (e + n) * (1 - e) := by rw [heq]
        _ = e * (1 - e) + n * (1 - e) := by rw [add_mul]
        _ = n * (1 - e) := by rw [he.mul_one_sub_self, zero_add]
    have hy2_mem : y ^ 2 * (1 - e) ∈ Ring.jacobson R :=
      (Ring.jacobson R).mul_mem_right (1 - e) hy2
    have hu1n : IsUnit (1 - n) := isUnit_one_sub_of_isNilpotent hnil
    obtain ⟨u, hu⟩ := hu1n
    have hy1e_sq : (y * (1 - e)) * (y * (1 - e)) = y ^ 2 * (1 - e) := by
      calc (y * (1 - e)) * (y * (1 - e)) = y * ((1 - e) * y) * (1 - e) := by simp only [mul_assoc]
        _ = y * (y * (1 - e)) * (1 - e) := by rw [hcomm_e y]
        _ = (y * y) * ((1 - e) * (1 - e)) := by simp only [mul_assoc]
        _ = y ^ 2 * (1 - e) := by rw [he.one_sub.eq, sq]
    have hy1e_u : (1 - n) * (y * (1 - e)) = -(r * (y ^ 2 * (1 - e))) := by
      have h1 : r * y * (1 - e) = -(1 - n) * (1 - e) := by
        calc r * y * (1 - e) = ((1 - e) + r * y * (1 - e)) - (1 - e) := by noncomm_ring
          _ = n * (1 - e) - (1 - e) := by rw [h1e_eq]
          _ = -(1 - n) * (1 - e) := by noncomm_ring
      calc (1 - n) * (y * (1 - e))
          = (1 - n) * (1 - e) * (y * (1 - e)) := by
            calc (1 - n) * (y * (1 - e)) = (1 - n) * ((1 - e) * y) := by rw [hcomm_e y]
              _ = ((1 - n) * (1 - e)) * y := by simp only [mul_assoc]
              _ = ((1 - n) * ((1 - e) * (1 - e))) * y := by rw [he.one_sub.eq]
              _ = (1 - n) * (1 - e) * ((1 - e) * y) := by simp only [mul_assoc]
              _ = (1 - n) * (1 - e) * (y * (1 - e)) := by rw [hcomm_e y]
        _ = -((-(1 - n) * (1 - e)) * (y * (1 - e))) := by noncomm_ring
        _ = -((r * y * (1 - e)) * (y * (1 - e))) := by rw [← h1]
        _ = -(r * ((y * (1 - e)) * (y * (1 - e)))) := by simp only [mul_assoc]
        _ = -(r * (y ^ 2 * (1 - e))) := by rw [hy1e_sq]
    have hy1e_J : y * (1 - e) ∈ Ring.jacobson R := by
      have heq_u : y * (1 - e) = ↑u⁻¹ * -(r * (y ^ 2 * (1 - e))) := by
        calc y * (1 - e) = (↑u⁻¹ * (1 - n)) * (y * (1 - e)) := by rw [← hu, Units.inv_mul, one_mul]
          _ = ↑u⁻¹ * ((1 - n) * (y * (1 - e))) := by simp only [mul_assoc]
          _ = ↑u⁻¹ * -(r * (y ^ 2 * (1 - e))) := by rw [hy1e_u]
      rw [heq_u]
      refine (Ring.jacobson R).mul_mem_left _ ((Ring.jacobson R).neg_mem ?_)
      exact (Ring.jacobson R).mul_mem_left r hy2_mem
    have hv : IsUnit (1 + r * (y * (1 - e))) :=
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hy1e_J) r
    obtain ⟨v, hv_eq⟩ := hv
    have hv1e : ↑v * (1 - e) = n * (1 - e) := by
      calc ↑v * (1 - e) = (1 + r * (y * (1 - e))) * (1 - e) := by rw [hv_eq]
        _ = (1 - e) + r * y * ((1 - e) * (1 - e)) := by noncomm_ring
        _ = (1 - e) + r * y * (1 - e) := by rw [he.one_sub.eq]
        _ = n * (1 - e) := h1e_eq
    have h1e_nil : IsNilpotent (1 - e) := by
      have hcomm_nv : Commute (n * (1 - e)) (↑v⁻¹ : R) := by
        have h1 : Commute (n * (1 - e)) (↑v : R) := by
          rw [Commute, SemiconjBy, ← hv1e]
          calc ↑v * (1 - e) * ↑v = ↑v * ((1 - e) * ↑v) := by simp only [mul_assoc]
            _ = ↑v * (↑v * (1 - e)) := by rw [hcomm_e ↑v]
        rw [Commute, SemiconjBy]
        calc n * (1 - e) * ↑v⁻¹ = ↑v⁻¹ * (↑v * (n * (1 - e))) * ↑v⁻¹ := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ↑v⁻¹ * ((n * (1 - e)) * ↑v) * ↑v⁻¹ := by rw [h1.eq]
          _ = ↑v⁻¹ * (n * (1 - e)) := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      have hn1e_nil : IsNilpotent (n * (1 - e)) := by
        obtain ⟨k, hk⟩ := hnil
        refine ⟨k, ?_⟩
        have hcomm_n1e : Commute n (1 - e) := (hcomm_e n).symm
        rw [hcomm_n1e.mul_pow, hk, zero_mul]
      have h1e_eq_nv : 1 - e = (n * (1 - e)) * ↑v⁻¹ := by
        calc 1 - e = (1 - e) * (↑v * ↑v⁻¹) := by rw [Units.mul_inv, mul_one]
          _ = ((1 - e) * ↑v) * ↑v⁻¹ := by simp only [mul_assoc]
          _ = (↑v * (1 - e)) * ↑v⁻¹ := by rw [hcomm_e ↑v]
          _ = (n * (1 - e)) * ↑v⁻¹ := by rw [hv1e]
      obtain ⟨k, hk⟩ := hn1e_nil
      refine ⟨k, ?_⟩
      rw [h1e_eq_nv, hcomm_nv.mul_pow, hk, zero_mul]
    have h1e0 : 1 - e = 0 := he.one_sub.eq_zero_of_isNilpotent h1e_nil
    have he1 : e = 1 := (sub_eq_zero.mp h1e0).symm
    apply hnu
    rw [heq, he1]
    exact isUnit_one_add_of_isNilpotent hnil
  have hpow2 : ∀ k : ℕ, x ^ (2 ^ k) = 0 → x ∈ Ring.jacobson R := by
    intro k
    induction k generalizing x with
    | zero =>
      rw [pow_zero, pow_one]
      rintro rfl
      exact (Ring.jacobson R).zero_mem
    | succ k ih =>
      intro hk
      apply hrad
      have hk' : (x ^ 2) ^ (2 ^ k) = 0 := by
        rw [← pow_mul, ← pow_succ']
        exact hk
      exact ih (x ^ 2) ⟨2 ^ k, hk'⟩ hk'
  obtain ⟨m, hm⟩ := hx
  apply hpow2 m
  have hm_le : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  rw [← Nat.add_sub_of_le hm_le, pow_add, hm, zero_mul]

end SectionTwoPartTwo

end Papers.arxiv_2404_10651
