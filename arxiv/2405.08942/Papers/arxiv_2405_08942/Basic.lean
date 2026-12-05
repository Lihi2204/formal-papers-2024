module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import Papers.arxiv_2405_08942.Defs

/-!
# Basic Properties of the Zhou Radical and $\delta$-Reversible Rings

This module formalizes Remark 2.2, Lemma 2.3, Definition 2.4, Proposition 2.6, and Theorem 2.7
of Tugce Pekacar Calci and Serhat Emirhan Soycan,
*"Reversibility of rings with respect to the Zhou Radical"* (`arXiv:2405.08942v1`):

1. **Remark 2.2 (`main.tex:99-108`, Zhou [Corollary 1.7])**:
   $S_r \subseteq \delta(R)$ (`rightSocleIdeal_le_zhouRadical`),
   $J(R/S_r) = \delta(R)/S_r$ (`jacobson_quotient_rightSocleIdeal`),
   $J(R) \subseteq \delta(R)$ (`jacobson_le_zhouRadical`), and
   $R = \delta(R) \iff R_R$ is semisimple (`zhouRadical_eq_top_iff`), together with surjective
   ring-homomorphism functoriality (`mem_zhouRadical_of_surjective`,
   `zhouRadical_map_le_of_surjective`).
2. **Lemma 2.3 (`\label{semiprime}`, `main.tex:112-122`)**: $\delta(R)$ is a semiprime ideal of $R$
   (`mem_zhouRadical_of_forall_mul_mul_mem`, `isSemiprime_zhouRadicalTwoSided`).
3. **Definition 2.4 (`main.tex:127-135`), Proposition 2.6 (`main.tex:166-176`), and
   Theorem 2.7 (`main.tex:178-184`)**: $\delta$-reversible and $J$-reversible rings
   (`IsDeltaReversible`, `IsJReversible`), inclusion of reduced/symmetric/reversible/$J$-reversible
   rings, equivalence when $S_r \subseteq J(R)$
   (`isDeltaReversible_iff_isJReversible_of_rightSocleIdeal_le`), quotient transfer from $R/S_r$
   (`isDeltaReversible_of_isJReversible_quotient_rightSocleIdeal`), and retraction transfer
   (`isDeltaReversible_of_retract`).
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

variable {R : Type*} [Ring R]

/-! ### 1. Remark 2.2 and surjective homomorphism functoriality -/

/-- Remark 2.2(1) (`main.tex:101-103`, Zhou [Corollary 1.7(1)]):
$S_r \subseteq \delta(R)$ (`rightSocleIdeal R ≤ zhouRadical R`). -/
theorem rightSocleIdeal_le_zhouRadical : rightSocleIdeal R ≤ zhouRadical R := by
  intro x hx
  rw [mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  exact (Ring.jacobson _).zero_mem

/-- Remark 2.2(1) (`main.tex:101-103`, Zhou [Corollary 1.7(1)]):
$J(R / S_r) = \delta(R) / S_r$. -/
theorem jacobson_quotient_rightSocleIdeal :
    Ring.jacobson (R ⧸ rightSocleIdeal R) =
      (zhouRadical R).map (Ideal.Quotient.mk (rightSocleIdeal R)) := by
  rw [zhouRadical_def, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- Remark 2.2(2) (`main.tex:104-105`, Zhou [Corollary 1.7(2)]):
$J(R) \subseteq \delta(R)$ (`Ring.jacobson R ≤ zhouRadical R`). -/
theorem jacobson_le_zhouRadical : Ring.jacobson R ≤ zhouRadical R := by
  intro x hx
  rw [mem_zhouRadical_iff_forall_isCoatom_isEssential]
  intro M hM _
  exact Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal.mp hx M hM

/-- Membership in `Ring.jacobson R` implies membership in `zhouRadical R`. -/
theorem mem_zhouRadical_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) :
    x ∈ zhouRadical R :=
  jacobson_le_zhouRadical hx

/-- Remark 2.2(2) (`main.tex:106`, Zhou [Corollary 1.7(2)]):
$\delta(R) = R$ (`zhouRadical R = ⊤`) if and only if $R_R$ is semisimple
(`IsSemisimpleModule Rᵐᵒᵖ R`). -/
theorem zhouRadical_eq_top_iff :
    zhouRadical R = ⊤ ↔ IsSemisimpleModule Rᵐᵒᵖ R := by
  rw [← TauCeti.socle_eq_top_iff, Ideal.eq_top_iff_one,
    mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal, map_one]
  refine ⟨fun h1 ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨u, hu0⟩ : IsUnit (0 : R ⧸ rightSocleIdeal R) := by
      simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h1 (-1)
    have h10 : (1 : R ⧸ rightSocleIdeal R) = 0 := by
      calc (1 : R ⧸ rightSocleIdeal R) = ↑u * ↑u⁻¹ := Units.mul_inv u |>.symm
      _ = 0 * ↑u⁻¹ := by rw [hu0]
      _ = 0 := zero_mul _
    rw [Submodule.eq_top_iff']
    intro x
    rw [← mem_rightSocleIdeal_iff, ← Ideal.Quotient.eq_zero_iff_mem]
    calc Ideal.Quotient.mk (rightSocleIdeal R) x
        = Ideal.Quotient.mk (rightSocleIdeal R) x * 1 := (mul_one _).symm
      _ = Ideal.Quotient.mk (rightSocleIdeal R) x * 0 := by rw [h10]
      _ = 0 := mul_zero _
  · have hx : (1 : R) ∈ rightSocleIdeal R := by
      rw [mem_rightSocleIdeal_iff, htop]
      trivial
    have h0 : (1 : R ⧸ rightSocleIdeal R) = 0 := by
      rw [← map_one (Ideal.Quotient.mk (rightSocleIdeal R)),
        Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    rw [h0]
    exact (Ring.jacobson _).zero_mem

/-- For any surjective ring homomorphism `π : S →+* R`, `π(δ(S)) ⊆ δ(R)`. -/
theorem mem_zhouRadical_of_surjective {S : Type*} [Ring S] (π : S →+* R)
    (hπ : Function.Surjective π) {s : S} (hs : s ∈ zhouRadical S) :
    π s ∈ zhouRadical R := by
  rw [mem_zhouRadical_iff_forall_sup_eq_top_isCompl] at hs ⊢
  intro K hK
  let f : S →ₛₗ[RingHom.op π] R :=
    { toFun := π
      map_add' := π.map_add
      map_smul' := fun r a ↦ by
        change π (a * unop r) = π a * unop (RingHom.op π r)
        exact π.map_mul a (unop r) }
  have hsup : Submodule.span Sᵐᵒᵖ ({s} : Set S) ⊔ K.comap f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro g
    have hfg : π g ∈ Submodule.span Rᵐᵒᵖ ({π s} : Set R) ⊔ K := by
      rw [hK]
      trivial
    rw [Submodule.mem_sup] at hfg
    rcases hfg with ⟨a, ha, k, hk, hak⟩
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨⟨r⟩, rfl⟩
    change π s * r + k = π g at hak
    obtain ⟨t, rfl⟩ := hπ r
    have hst : s * t ∈ Submodule.span Sᵐᵒᵖ ({s} : Set S) := by
      change op t • s ∈ Submodule.span Sᵐᵒᵖ ({s} : Set S)
      exact Submodule.smul_mem _ (op t) (Submodule.subset_span (Set.mem_singleton s))
    have hgk : g - s * t ∈ K.comap f := by
      change π (g - s * t) ∈ K
      have h_eq : π (g - s * t) = k := by
        rw [map_sub, map_mul, ← hak, add_sub_cancel_left]
      rwa [h_eq]
    have hsum : s * t + (g - s * t) = g := add_sub_cancel _ _
    exact hsum ▸ Submodule.add_mem_sup hst hgk
  obtain ⟨Y, hY⟩ := hs (K.comap f) hsup
  have h1 : (1 : S) ∈ K.comap f ⊔ Y := by
    rw [codisjoint_iff.mp hY.2]
    trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨e, he, y, hy, hey⟩
  have he_mul : ∀ z ∈ K.comap f, e * z = z := fun z hz ↦ by
    have hz_eq : e * z + y * z = z := by rw [← add_mul, hey, one_mul]
    have hyz_eq : y * z = z - e * z := eq_sub_of_add_eq' hz_eq
    have hyz_K : y * z ∈ K.comap f := by
      rw [hyz_eq]
      exact (K.comap f).sub_mem hz ((K.comap f).smul_mem (op z) he)
    have hyz_Y : y * z ∈ Y := Y.smul_mem (op z) hy
    have hbot : K.comap f ⊓ Y = ⊥ := disjoint_iff.mp hY.1
    have hyz0 : y * z = 0 := by
      have : y * z ∈ (⊥ : Submodule Sᵐᵒᵖ S) := hbot ▸ ⟨hyz_K, hyz_Y⟩
      simpa using this
    rwa [hyz0, add_zero] at hz_eq
  have he_idem : IsIdempotentElem (π e) := by
    rw [IsIdempotentElem, ← map_mul, he_mul e he]
  have hπe_K : π e ∈ K := he
  have hK_mul : ∀ k ∈ K, π e * k = k := fun k hk ↦ by
    obtain ⟨z, rfl⟩ := hπ k
    rw [← map_mul, he_mul z hk]
  refine ⟨Submodule.span Rᵐᵒᵖ ({1 - π e} : Set R), disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro r ⟨hrK, hrY⟩
    change r ∈ Submodule.span Rᵐᵒᵖ ({1 - π e} : Set R) at hrY
    rw [Submodule.mem_span_singleton] at hrY
    rcases hrY with ⟨⟨c⟩, rfl⟩
    change (1 - π e) * c ∈ K at hrK
    have hmul := hK_mul ((1 - π e) * c) hrK
    have h0 : π e * ((1 - π e) * c) = 0 := by
      rw [← mul_assoc, mul_sub, mul_one, he_idem.eq, sub_self, zero_mul]
    exact hmul.symm.trans h0
  · rw [Submodule.eq_top_iff']
    intro r
    have h_left : π e * r ∈ K := K.smul_mem (op r) hπe_K
    have h_right : (1 - π e) * r ∈ Submodule.span Rᵐᵒᵖ ({1 - π e} : Set R) :=
      Submodule.smul_mem _ (op r) (Submodule.subset_span (Set.mem_singleton _))
    have hsum : π e * r + (1 - π e) * r = r := by rw [← add_mul, add_sub_cancel, one_mul]
    exact hsum ▸ Submodule.add_mem_sup h_left h_right

/-- Ideal-level form of `mem_zhouRadical_of_surjective`: for any surjective ring homomorphism
`π : S →+* R`, `(zhouRadical S).map π ≤ zhouRadical R`. -/
theorem zhouRadical_map_le_of_surjective {S : Type*} [Ring S] (π : S →+* R)
    (hπ : Function.Surjective π) :
    (zhouRadical S).map π ≤ zhouRadical R := by
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  exact mem_zhouRadical_of_surjective π hπ hs

/-- Ring isomorphisms preserve membership in `zhouRadical`. -/
@[simp]
theorem mem_zhouRadical_equiv_iff {S : Type*} [Ring S] (e : S ≃+* R) {s : S} :
    e s ∈ zhouRadical R ↔ s ∈ zhouRadical S := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_zhouRadical_of_surjective e.toRingHom e.surjective h⟩
  simpa using mem_zhouRadical_of_surjective e.symm.toRingHom e.symm.surjective h

/-! ### 2. Semiprimeness of $\delta(R)$ (Lemma 2.3) -/

/-- Lemma 2.3 (`\label{semiprime}`, `main.tex:112-122`): if $a R a \subseteq \delta(R)$, then
$a \in \delta(R)$. -/
theorem mem_zhouRadical_of_forall_mul_mul_mem {a : R}
    (ha : ∀ r : R, a * r * a ∈ zhouRadical R) :
    a ∈ zhouRadical R := by
  rw [mem_zhouRadical_iff_forall_isCoatom_isEssential]
  intro M hM hE
  by_contra haM
  have htop : Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ M = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ haM ?_)
    rw [← Submodule.span_singleton_le_iff_mem]
    exact h ▸ le_sup_left
  have h1 : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ M := by
    rw [htop]
    trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨x, hx, m, hm, hxm⟩
  rw [Submodule.mem_span_singleton] at hx
  rcases hx with ⟨⟨r⟩, rfl⟩
  change a * r + m = 1 at hxm
  have ha_eq : a = m * a + a * r * a := by
    calc a = (a * r + m) * a := by rw [hxm, one_mul]
    _ = m * a + a * r * a := by rw [add_mul, add_comm]
  have hma : m * a ∈ M := M.smul_mem (op a) hm
  have hara : a * r * a ∈ M :=
    mem_zhouRadical_iff_forall_isCoatom_isEssential.mp (ha r) M hM hE
  exact haM (ha_eq ▸ M.add_mem hma hara)

/-- Lemma 2.3 (`\label{semiprime}`, `main.tex:112-114`): $\delta(R)$ is a semiprime ideal of $R$
(`(zhouRadicalTwoSided R).IsSemiprime`). -/
instance isSemiprime_zhouRadicalTwoSided : (zhouRadicalTwoSided R).IsSemiprime :=
  TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem.mpr fun a ha ↦ by
    rw [mem_zhouRadicalTwoSided_iff]
    refine mem_zhouRadical_of_forall_mul_mul_mem fun r ↦ ?_
    exact (mem_zhouRadicalTwoSided_iff).mp (ha r)

/-! ### 3. $\delta$-Reversible and $J$-Reversible Rings (Def. 2.4, Prop. 2.6, Thm. 2.7) -/

variable (R) in
/-- Definition 2.4 (`main.tex:127-129`): a ring $R$ is *$\delta$-reversible* if for all
$a, b \in R$, $a b = 0$ implies $b a \in \delta(R)$. -/
def IsDeltaReversible : Prop :=
  ∀ ⦃a b : R⦄, a * b = 0 → b * a ∈ zhouRadical R

variable (R) in
/-- Definitional unfolding of `IsDeltaReversible`. -/
theorem isDeltaReversible_def :
    IsDeltaReversible R = (∀ ⦃a b : R⦄, a * b = 0 → b * a ∈ zhouRadical R) := by
  rfl

/-- Characterization of `IsDeltaReversible R`. -/
@[simp]
theorem isDeltaReversible_iff :
    IsDeltaReversible R ↔ ∀ ⦃a b : R⦄, a * b = 0 → b * a ∈ zhouRadical R := by
  rfl

variable (R) in
/-- A ring $R$ is *$J$-reversible* (`main.tex:65`, Calci–Chen–Halicioglu–Harmanci 2017) if for all
$a, b \in R$, $a b = 0$ implies $b a \in J(R)$. -/
def IsJReversible : Prop :=
  ∀ ⦃a b : R⦄, a * b = 0 → b * a ∈ Ring.jacobson R

variable (R) in
/-- Definitional unfolding of `IsJReversible`. -/
theorem isJReversible_def :
    IsJReversible R = (∀ ⦃a b : R⦄, a * b = 0 → b * a ∈ Ring.jacobson R) := by
  rfl

/-- Characterization of `IsJReversible R`. -/
@[simp]
theorem isJReversible_iff :
    IsJReversible R ↔ ∀ ⦃a b : R⦄, a * b = 0 → b * a ∈ Ring.jacobson R := by
  rfl

/-- Every $J$-reversible ring is $\delta$-reversible (`main.tex:66, 133-134`). -/
theorem isDeltaReversible_of_isJReversible (h : IsJReversible R) : IsDeltaReversible R :=
  fun _ _ hab ↦ jacobson_le_zhouRadical (h hab)

/-- Every reversible ring (`Ring.IsReversible R`) is $J$-reversible. -/
theorem isJReversible_of_isReversible [Ring.IsReversible R] : IsJReversible R :=
  fun _ _ hab ↦ by
    rw [Ring.mul_eq_zero_comm.mp hab]
    exact (Ring.jacobson R).zero_mem

/-- Every reversible ring (`Ring.IsReversible R`) is $\delta$-reversible (`main.tex:133`). -/
theorem isDeltaReversible_of_isReversible [Ring.IsReversible R] : IsDeltaReversible R :=
  isDeltaReversible_of_isJReversible isJReversible_of_isReversible

/-- Every symmetric ring (`Ring.IsSymmetric R`) is $\delta$-reversible (`main.tex:133`). -/
theorem isDeltaReversible_of_isSymmetric [Ring.IsSymmetric R] : IsDeltaReversible R :=
  isDeltaReversible_of_isReversible

/-- Every reduced ring (`IsReduced R`) is $\delta$-reversible (`main.tex:133`). -/
theorem isDeltaReversible_of_isReduced [IsReduced R] : IsDeltaReversible R :=
  isDeltaReversible_of_isReversible

/-- Every commutative ring is $\delta$-reversible (`main.tex:475-476`). -/
theorem isDeltaReversible_of_commRing {C : Type*} [CommRing C] : IsDeltaReversible C :=
  isDeltaReversible_of_isReversible

/-- Every semisimple ring (`IsSemisimpleModule Rᵐᵒᵖ R`) has $\delta(R) = R$ and is therefore
$\delta$-reversible (`main.tex:140-142`). -/
theorem isDeltaReversible_of_isSemisimpleModule [IsSemisimpleModule Rᵐᵒᵖ R] :
    IsDeltaReversible R := by
  intro a b _
  rw [zhouRadical_eq_top_iff.mpr inferInstance]
  trivial

/-- Ring isomorphisms preserve `IsDeltaReversible`. -/
theorem isDeltaReversible_equiv_iff {S : Type*} [Ring S] (e : S ≃+* R) :
    IsDeltaReversible S ↔ IsDeltaReversible R := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · have h0 : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    have hmem := h h0
    rwa [← mem_zhouRadical_equiv_iff e, map_mul, e.apply_symm_apply, e.apply_symm_apply] at hmem
  · have h0 : e a * e b = 0 := by rw [← map_mul, hab, map_zero]
    have hmem := h h0
    rwa [← map_mul, mem_zhouRadical_equiv_iff e] at hmem

/-- Ring isomorphisms preserve `IsJReversible`. -/
theorem isJReversible_equiv_iff {S : Type*} [Ring S] (e : S ≃+* R) :
    IsJReversible S ↔ IsJReversible R := by
  have hJ : ∀ s : S, e s ∈ Ring.jacobson R ↔ s ∈ Ring.jacobson S := fun s ↦ by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right,
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · have hu := h (e y)
      rw [← map_mul, ← map_one e, ← map_add] at hu
      simpa using hu.map e.symm
    · have hu := (h (e.symm y)).map e
      simpa using hu
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · have h0 : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    have hmem := (hJ _).mpr (h h0)
    simpa using hmem
  · have h0 : e a * e b = 0 := by rw [← map_mul, hab, map_zero]
    have hmem := h h0
    rwa [← map_mul, hJ] at hmem

/-- In the proof of Proposition 2.6 (`main.tex:172-175`): if $S_r \subseteq J(R)$, then
$\delta(R) = J(R)$. -/
theorem zhouRadical_eq_jacobson_of_rightSocleIdeal_le
    (hS : rightSocleIdeal R ≤ Ring.jacobson R) :
    zhouRadical R = Ring.jacobson R := by
  refine le_antisymm ?_ jacobson_le_zhouRadical
  intro x hx
  rw [mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right] at hx
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  have hu := hx (Ideal.Quotient.mk (rightSocleIdeal R) y)
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (rightSocleIdeal R)), ← map_add] at hu
  exact (Ring.isUnit_quotient_mk_iff_of_le_jacobson hS).mp hu

/-- Proposition 2.6 (`main.tex:166-176`): if $S_r \subseteq J(R)$, then $R$ is
$\delta$-reversible if and only if $R$ is $J$-reversible. -/
theorem isDeltaReversible_iff_isJReversible_of_rightSocleIdeal_le
    (hS : rightSocleIdeal R ≤ Ring.jacobson R) :
    IsDeltaReversible R ↔ IsJReversible R := by
  simp only [isDeltaReversible_iff, isJReversible_iff,
    zhouRadical_eq_jacobson_of_rightSocleIdeal_le hS]

/-- Theorem 2.7 (`main.tex:178-184`): if $R / S_r$ is a $J$-reversible ring, then $R$ is
$\delta$-reversible. -/
theorem isDeltaReversible_of_isJReversible_quotient_rightSocleIdeal
    (h : IsJReversible (R ⧸ rightSocleIdeal R)) :
    IsDeltaReversible R := by
  intro a b hab
  rw [mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal, map_mul]
  apply h
  rw [← map_mul, hab, map_zero]

/-- If `π : S →+* R` is a surjective ring homomorphism and `ι : R → S` is a multiplicative section
preserving zero (`ι 0 = 0`, `∀ a b, ι (a * b) = ι a * ι b`, `∀ a, π (ι a) = a`), then
$\delta$-reversibility descends from `S` to `R`. -/
theorem isDeltaReversible_of_retract {S : Type*} [Ring S] (π : S →+* R)
    (hπ : Function.Surjective π) (ι : R → S) (hι0 : ι 0 = 0)
    (hι_mul : ∀ a b : R, ι (a * b) = ι a * ι b) (hπι : ∀ a : R, π (ι a) = a)
    (hS : IsDeltaReversible S) :
    IsDeltaReversible R := by
  intro a b hab
  have h0 : ι a * ι b = 0 := by rw [← hι_mul, hab, hι0]
  have hba : ι (b * a) ∈ zhouRadical S := by
    rw [hι_mul]
    exact hS h0
  have hπba := mem_zhouRadical_of_surjective π hπ hba
  rwa [hπι (b * a)] at hπba

end Papers.arxiv_2405_08942
