module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section3Species
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Section 5 (Part 1): Integral Subrings, Conductors, and Boltje's Integrality Criterion

This module formalizes the integral subring $B_{\mathcal{O}}^A(G)$, conductors $c^{G,A}_{H,\Phi}$,
and Boltje's integrality criterion from Section 5 of Benjamín García and Alberto G.
Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 455–480):

1. **Integral subring $B_{R_0}^A(G)$ and conductors $c^{G,A}_{H,\Phi}$** (lines 455–457):
   - `integralBurnsideSubring R₀ G A`: the subring of $B_{\mathbb{K}}^A(G)$ consisting of
     elements whose monomial-basis coefficients lie in a subring $R_0 \subseteq \mathbb{K}$.
   - `conductor K G A p`: the smallest positive integer $t \ge 1$ such that
     $t \cdot e^{G,A}_{H,\Phi} \in B_{\mathcal{O}}^A(G)$ over the ring of algebraic integers
     $\mathcal{O} = \mathrm{integralClosure}\,\mathbb{Z}\,\mathbb{K}$, together with positivity
     (`conductor_pos`), membership (`conductor_smul_mem`), ideal divisibility
     (`conductor_dvd_of_smul_mem`), and $G$-conjugation invariance (`conductor_conj`).
2. **Boltje's integrality criterion** (Proposition 5.2, `\thlabel{BolCong}`, lines 472–480):
   - `boltje_integrality_iff`: characterization of $\rho(B_{R_0}^A(G))$ inside
     $\widetilde{B_{R_0}^A}(G)$ by the Möbius congruences modulo $[N_G(H, \phi) : H]$.

## Source correspondence

- `main.tex` (`\S 5`, lines 455–480):
  - `integralBurnsideSubring`, `conductor`, `conductor_pos`, `conductor_smul_mem`,
    `conductor_dvd_of_smul_mem`: lines 455–457.
  - `boltje_integrality_iff`: Proposition 5.2 (`\thlabel{BolCong}`, lines 472–480).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Integral Subring $B_{R_0}^A(G)$ and Conductors $c^{G,A}_{H,\Phi}$ -/

section Conductors

private lemma subring_intCast_mem {K : Type*} [Ring K] (R₀ : Subring K) (z : ℤ) :
    (z : K) ∈ R₀ := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => simpa using R₀.add_mem ih R₀.one_mem
  | pred n ih => simpa [sub_eq_add_neg] using R₀.sub_mem ih R₀.one_mem

private lemma subring_natCast_mem {K : Type*} [Ring K] (R₀ : Subring K) (n : ℕ) :
    (n : K) ∈ R₀ := by
  simp

private lemma subring_sum_mem {K ι : Type*} [Ring K] (R₀ : Subring K) (s : Finset ι)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ R₀) : (∑ i ∈ s, f i) ∈ R₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R₀.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact R₀.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The subring $B_{R_0}^A(G) \subseteq B_{\mathbb{K}}^A(G)$ of elements whose coefficients with
respect to the standard monomial basis all lie in the subring $R_0 \subseteq \mathbb{K}$. -/
noncomputable def integralBurnsideSubring {K : Type*} [Field K] (R₀ : Subring K) (G : Type u)
    (A : Type v) [Group G] [Finite G] [CommGroup A] :
    Subring (FiberedBurnsideAlgebra K G A) where
  carrier := {a | ∀ o : SubcharacterOrbit G A, a.coeff o ∈ R₀}
  mul_mem' {a b} ha hb o := by
    classical
    have hmul : (a * b).coeff o =
        ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support,
          a.coeff o₁ * b.coeff o₂ *
            ((FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).coeff o : K) := by
      conv_lhs =>
        rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
          ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_smul,
        FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.coeff_sum,
        FiberedBurnsideAlgebra.coeff_smul, coeff_basisMul_cast (R := K)]
    rw [hmul]
    refine subring_sum_mem R₀ _ _ fun o₁ _ ↦ subring_sum_mem R₀ _ _ fun o₂ _ ↦ ?_
    exact R₀.mul_mem (R₀.mul_mem (ha o₁) (hb o₂)) (subring_intCast_mem R₀ _)
  one_mem' o := by
    classical
    rw [FiberedBurnsideAlgebra.one_def, FiberedBurnsideAlgebra.coeff_basis]
    split_ifs
    · exact R₀.one_mem
    · exact R₀.zero_mem
  add_mem' {a b} ha hb o := by
    rw [FiberedBurnsideAlgebra.coeff_add]
    exact R₀.add_mem (ha o) (hb o)
  zero_mem' o := by
    rw [FiberedBurnsideAlgebra.coeff_zero]
    exact R₀.zero_mem
  neg_mem' {a} ha o := by
    rw [FiberedBurnsideAlgebra.coeff_neg]
    exact R₀.neg_mem (ha o)

variable {K : Type*} {G : Type u} {A : Type v} [Field K] [Group G] [Finite G] [CommGroup A]

/-- Membership characterization for `integralBurnsideSubring`. -/
@[simp] theorem mem_integralBurnsideSubring_iff {R₀ : Subring K}
    {a : FiberedBurnsideAlgebra K G A} :
    a ∈ integralBurnsideSubring R₀ G A ↔ ∀ o : SubcharacterOrbit G A, a.coeff o ∈ R₀ :=
  Iff.rfl

/-- Every standard basis element `[H, φ]_G` lies in `integralBurnsideSubring R₀ G A`. -/
theorem basis_mem_integralBurnsideSubring (R₀ : Subring K) (o : SubcharacterOrbit G A) :
    (FiberedBurnsideAlgebra.basis o : FiberedBurnsideAlgebra K G A) ∈
      integralBurnsideSubring R₀ G A := by
  classical
  intro o'
  rw [FiberedBurnsideAlgebra.coeff_basis]
  split_ifs
  · exact R₀.one_mem
  · exact R₀.zero_mem

/-- Scalar multiplication by elements of `R₀` preserves `integralBurnsideSubring R₀ G A`. -/
theorem smul_mem_integralBurnsideSubring {R₀ : Subring K} {r : K} (hr : r ∈ R₀)
    {a : FiberedBurnsideAlgebra K G A} (ha : a ∈ integralBurnsideSubring R₀ G A) :
    r • a ∈ integralBurnsideSubring R₀ G A := fun o ↦ by
  rw [FiberedBurnsideAlgebra.coeff_smul]
  exact R₀.mul_mem hr (ha o)

private lemma isIntegral_of_pow_eq_one_nat {x : K} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) :
    IsIntegral ℤ x :=
  IsIntegral.of_pow hm (hx ▸ isIntegral_one)

private lemma incidenceAlgebra_mu_eq_intCast {α : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] (a b : α) :
    IncidenceAlgebra.mu K a b = ((IncidenceAlgebra.mu ℤ a b : ℤ) : K) := by
  induction hn : Finset.card (Finset.Icc a b) using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    by_cases hab : a = b
    · subst hab; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab,
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab, Int.cast_neg, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp hx
      have hlt : Finset.card (Finset.Icc a x) < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.Icc_ssubset_Icc_right (hax.trans hxb.le) le_rfl hxb)
      exact ih _ hlt x rfl

variable (K G A)

/-- The **conductor** $c^{G,A}_{H,\Phi}$ of a primitive idempotent $e^{G,A}_{H,\Phi}$ over the
subring $\mathcal{O} = \mathrm{integralClosure}\,\mathbb{Z}\,\mathbb{K} \subseteq \mathbb{K}$ of
algebraic integers: the smallest positive integer $t \ge 1$ such that
$t \cdot e^{G,A}_{H,\Phi} \in B_{\mathcal{O}}^A(G)$. -/
noncomputable def conductor [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) : ℕ :=
  sInf {t : ℕ | 0 < t ∧
    (t : K) • primitiveIdempotent K G A p ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G A}

variable {K G A}

/-- Unfolding lemma for `conductor`. -/
theorem conductor_def [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    conductor K G A p = sInf {t : ℕ | 0 < t ∧
      (t : K) • primitiveIdempotent K G A p ∈
        integralBurnsideSubring (integralClosure ℤ K).toSubring G A} := rfl

/-- Clearing the denominator $\lvert N_G(H,\Phi) \rvert \lvert \mathrm{Hom}(H, A) \rvert$ in
Remark 3.3 (`primitiveIdempotent_eq_sum`) places the resulting multiple of $e^{G,A}_{H,\Phi}$
inside $B_{\mathcal{O}}^A(G)$. -/
theorem card_stabilizer_mul_card_hom_smul_primitiveIdempotent_mem [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
    ((Nat.card p.stabilizer * Nat.card (p.subgroup →* A) : ℕ) : K) •
        primitiveIdempotent K G A p ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G A := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
  let _ := Fintype.ofFinite (p.subgroup →* A)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let _ : Finite ((p.subgroup →* A) →* Kˣ) := finite_dualHom_subgroup K p.subgroup
  let R₀ := (integralClosure ℤ K).toSubring
  have hstab_ne : (Nat.card p.stabilizer : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hhom_ne : (Nat.card (p.subgroup →* A) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [primitiveIdempotent_eq_sum]
  dsimp only
  rw [Nat.cast_mul, smul_smul, mul_inv_cancel₀ (mul_ne_zero hstab_ne hhom_ne), one_smul]
  refine sum_mem fun L _ ↦ sum_mem fun φ _ ↦ ?_
  refine smul_mem_integralBurnsideSubring ?_ (basis_mem_integralBurnsideSubring R₀ _)
  refine R₀.mul_mem (R₀.mul_mem (subring_natCast_mem R₀ _) ?_) ?_
  · rw [incidenceAlgebra_mu_eq_intCast]
    exact subring_intCast_mem R₀ _
  · obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite φ⁻¹)
    have hpow' : (p.hom φ⁻¹ : Kˣ) ^ m = 1 := by
      rw [← map_pow, hpow, map_one]
    have hpowK : (((p.hom φ⁻¹ : Kˣ) : K)) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow', Units.val_one]
    exact isIntegral_of_pow_eq_one_nat hm hpowK

/-- Existence of a positive integer $t \ge 1$ such that
$t \cdot e^{G,A}_{H,\Phi} \in B_{\mathcal{O}}^A(G)$. -/
theorem exists_pos_nsmul_primitiveIdempotent_mem [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    ∃ t : ℕ, 0 < t ∧
      (t : K) • primitiveIdempotent K G A p ∈
        integralBurnsideSubring (integralClosure ℤ K).toSubring G A := by
  let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
  exact ⟨Nat.card p.stabilizer * Nat.card (p.subgroup →* A),
    Nat.mul_pos Nat.card_pos Nat.card_pos,
    card_stabilizer_mul_card_hom_smul_primitiveIdempotent_mem p⟩

private lemma conductor_set_nonempty [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    {t : ℕ | 0 < t ∧
      (t : K) • primitiveIdempotent K G A p ∈
        integralBurnsideSubring (integralClosure ℤ K).toSubring G A}.Nonempty := by
  obtain ⟨t, ht1, ht2⟩ := exists_pos_nsmul_primitiveIdempotent_mem p
  exact ⟨t, ht1, ht2⟩

/-- The conductor $c^{G,A}_{H,\Phi}$ is strictly positive. -/
theorem conductor_pos [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    0 < conductor K G A p :=
  (Nat.sInf_mem (conductor_set_nonempty p)).1

/-- By definition of the conductor, $c^{G,A}_{H,\Phi} \cdot e^{G,A}_{H,\Phi} \in
B_{\mathcal{O}}^A(G)$. -/
theorem conductor_smul_mem [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    (conductor K G A p : K) • primitiveIdempotent K G A p ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G A :=
  (Nat.sInf_mem (conductor_set_nonempty p)).2

/-- Ideal divisibility property of the conductor: if $t \in \mathbb{Z}$ satisfies
$t \cdot e^{G,A}_{H,\Phi} \in B_{\mathcal{O}}^A(G)$, then $c^{G,A}_{H,\Phi} \mid t$. -/
theorem conductor_dvd_of_smul_mem [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) {t : ℤ}
    (ht : (t : K) • primitiveIdempotent K G A p ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G A) :
    (conductor K G A p : ℤ) ∣ t := by
  let R₀ := (integralClosure ℤ K).toSubring
  let c : ℤ := (conductor K G A p : ℤ)
  have hc_pos : 0 < c := Int.natCast_pos.mpr (conductor_pos p)
  let r : ℤ := t % c
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg t hc_pos.ne'
  have hr_lt : r < c := Int.emod_lt_of_pos t hc_pos
  have hr_eq : r = t - c * (t / c) := Int.emod_def t c
  have hr_mem : (r : K) • primitiveIdempotent K G A p ∈ integralBurnsideSubring R₀ G A := by
    have hcast : (r : K) • primitiveIdempotent K G A p =
        (t : K) • primitiveIdempotent K G A p -
          ((t / c : ℤ) : K) • ((conductor K G A p : K) • primitiveIdempotent K G A p) := by
      have h1 : (r : K) • primitiveIdempotent K G A p =
          (t : K) • primitiveIdempotent K G A p -
            ((c * (t / c) : ℤ) : K) • primitiveIdempotent K G A p := by
        rw [hr_eq, Int.cast_sub, sub_smul]
      have h2 : ((c * (t / c) : ℤ) : K) • primitiveIdempotent K G A p =
          ((t / c : ℤ) : K) • ((conductor K G A p : K) • primitiveIdempotent K G A p) := by
        rw [Int.cast_mul, mul_comm (c : K), mul_smul]
        dsimp [c]
        rw [Int.cast_natCast]
      rw [h1, h2]
    rw [hcast]
    exact (integralBurnsideSubring R₀ G A).sub_mem ht
      (smul_mem_integralBurnsideSubring (subring_intCast_mem R₀ _) (conductor_smul_mem p))
  have hr0 : r = 0 := by
    by_contra hne
    have hnat_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hne
    have hnat_cast : ((r.natAbs : ℕ) : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
    have hnat_mem : ((r.natAbs : ℕ) : K) • primitiveIdempotent K G A p ∈
        integralBurnsideSubring R₀ G A := by
      have : ((r.natAbs : ℕ) : K) = (r : K) := by rw [← Int.cast_natCast, hnat_cast]
      rwa [this]
    have hle : (conductor K G A p : ℤ) ≤ (r.natAbs : ℤ) :=
      Int.ofNat_le.mpr (Nat.sInf_le ⟨hnat_pos, hnat_mem⟩)
    rw [hnat_cast] at hle
    change c ≤ r at hle
    omega
  exact Int.dvd_of_emod_eq_zero hr0

/-- $G$-conjugation invariance of the conductor:
$c^{G,A}_{g \cdot (H, \Phi)} = c^{G,A}_{H,\Phi}$. -/
@[simp] theorem conductor_conj [CharZero K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (g : G) (p : DualSubcharacter G A K) :
    conductor K G A (g • p) = conductor K G A p := by
  simp only [conductor_def, primitiveIdempotent_conj]

end Conductors

/-! ### 2. Boltje's Integrality Criterion (Proposition 5.2, `\thlabel{BolCong}`) -/

section BoltjeCriterion

/-- Finiteness of `Subcharacter G A` when `A_{\mathrm{exp}(G)}` is finite. -/
lemma finite_subcharacter_of_nTorsion {G : Type u} {A : Type v} [Group G] [Finite G]
    [CommGroup A] [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))] :
    Finite (Subcharacter G A) := by
  let _ : ∀ H : Subgroup G, Finite (H →* A) := finite_monoidHom_subgroup
  refine Finite.of_injective
    (fun p : Subcharacter G A ↦ (⟨p.subgroup, p.hom⟩ : Σ H : Subgroup G, H →* A))
    fun p q h ↦ ?_
  rcases p with ⟨H₁, φ₁⟩; rcases q with ⟨H₂, φ₂⟩; cases h; rfl

variable {K : Type*} {G : Type u} {A : Type v} [Field K] [CharZero K] [Group G] [Finite G]
  [CommGroup A]

private lemma relIndex_stabilizer_eq_of_subcharacterOrbit_mk_eq {p q : Subcharacter G A}
    (h : SubcharacterOrbit.mk p = SubcharacterOrbit.mk q) :
    p.subgroup.relIndex p.stabilizer = q.subgroup.relIndex q.stabilizer := by
  have hsub : Nat.card p.subgroup = Nat.card q.subgroup := by
    have := congrArg SubcharacterOrbit.subgroupCard h
    simpa [SubcharacterOrbit.subgroupCard_mk] using this
  have hstab : Nat.card p.stabilizer = Nat.card q.stabilizer := by
    have := congrArg SubcharacterOrbit.stabilizerCard h
    simpa [SubcharacterOrbit.stabilizerCard_mk] using this
  have hp := Subgroup.relIndex_mul_card p.subgroup p.stabilizer
  have hq := Subgroup.relIndex_mul_card q.subgroup q.stabilizer
  rw [inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer p), hsub] at hp
  rw [inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer q)] at hq
  exact Nat.mul_right_cancel Nat.card_pos (hp.trans (hstab.trans hq.symm))

private lemma card_subgroup_mul_markMultiplicity_eq_card_action (q r₀ : Subcharacter G A) :
    Nat.card r₀.subgroup * markMultiplicity q r₀ =
      Nat.card {g : G // ∃ (h : q.subgroup ≤ (g • r₀).subgroup),
        (g • r₀).hom.comp (Subgroup.inclusion h) = q.hom} := by
  classical
  let _ := Fintype.ofFinite (G ⧸ r₀.subgroup)
  let _ := Fintype.ofFinite r₀.subgroup
  let _ := Fintype.ofFinite G
  let P : G → Prop := fun g ↦ ∃ (h : q.subgroup ≤ (g • r₀).subgroup),
    (g • r₀).hom.comp (Subgroup.inclusion h) = q.hom
  have hP_right : ∀ (g : G) (u : r₀.subgroup), P (g * u.1) ↔ P g := fun g u ↦ by
    have hgu : (g * u.1) • r₀ = g • r₀ := by
      rw [mul_smul, Subcharacter.mem_stabilizer_iff.mp (Subcharacter.subgroup_le_stabilizer r₀ u.2)]
    dsimp only [P]; rw [hgu]
  let e : {c : G ⧸ r₀.subgroup // ∃ g : G, QuotientGroup.mk g = c ∧ P g} × r₀.subgroup ≃
      {g : G // P g} :=
    { toFun := fun ⟨⟨c, hc⟩, u⟩ ↦
        ⟨c.out * u.1, (hP_right c.out u).mpr (by
          rcases hc with ⟨g, hgc, hPg⟩
          have hrel : g⁻¹ * c.out ∈ r₀.subgroup :=
            QuotientGroup.eq.mp (hgc.trans c.out_eq'.symm)
          have heq : c.out = g * (g⁻¹ * c.out) := by group
          rw [heq]; exact (hP_right g ⟨g⁻¹ * c.out, hrel⟩).mpr hPg)⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨⟨QuotientGroup.mk g, ⟨g, rfl, hg⟩⟩,
         ⟨(QuotientGroup.mk g : G ⧸ r₀.subgroup).out⁻¹ * g,
          QuotientGroup.eq.mp (QuotientGroup.mk g : G ⧸ r₀.subgroup).out_eq'⟩⟩
      left_inv := fun ⟨⟨c, _⟩, u⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext
          exact (QuotientGroup.eq.mpr (by simp [u.2]) :
            (QuotientGroup.mk (c.out * u.1) : G ⧸ r₀.subgroup) = QuotientGroup.mk c.out).trans
            c.out_eq'
        · apply Subtype.ext
          have h1 : (QuotientGroup.mk (c.out * u.1) : G ⧸ r₀.subgroup) = c :=
            (QuotientGroup.eq.mpr (by simp [u.2])).trans c.out_eq'
          change (QuotientGroup.mk (c.out * u.1) : G ⧸ r₀.subgroup).out⁻¹ * (c.out * u.1) = u.1
          rw [h1]; simp
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by simp) }
  rw [markMultiplicity_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, mul_comm, ← Fintype.card_prod]
  exact Fintype.card_congr e

private lemma markMultiplicity_eq_relIndex_mul_card_orbit (q r₀ : Subcharacter G A) :
    markMultiplicity q r₀ =
      r₀.subgroup.relIndex r₀.stabilizer *
        Nat.card {r : Subcharacter G A // SubcharacterOrbit.mk r = SubcharacterOrbit.mk r₀ ∧
          ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom} := by
  classical
  let P : Subcharacter G A → Prop := fun r ↦
    ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom
  let S := {r : Subcharacter G A // SubcharacterOrbit.mk r = SubcharacterOrbit.mk r₀ ∧ P r}
  let chooseG : S → G := fun s ↦
    (Classical.choose (SubcharacterOrbit.mk_eq_mk_iff.mp s.2.1))⁻¹
  have hchooseG : ∀ s : S, chooseG s • r₀ = s.1 := fun s ↦
    inv_smul_eq_iff.mpr
      (Classical.choose_spec (SubcharacterOrbit.mk_eq_mk_iff.mp s.2.1)).symm
  let e : S × r₀.stabilizer ≃ {g : G // P (g • r₀)} :=
    { toFun := fun ⟨s, u⟩ ↦
        ⟨chooseG s * u.1, by
          have hsmul : (chooseG s * u.1) • r₀ = s.1 := by
            rw [mul_smul, Subcharacter.mem_stabilizer_iff.mp u.2, hchooseG s]
          exact hsmul ▸ s.2.2⟩
      invFun := fun ⟨g, hg⟩ ↦
        let s : S := ⟨g • r₀, SubcharacterOrbit.conj_smul_mk g r₀, hg⟩
        ⟨s, ⟨(chooseG s)⁻¹ * g, by
          rw [Subcharacter.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hchooseG s]⟩⟩
      left_inv := fun ⟨s, u⟩ ↦ by
        have hsmul : (chooseG s * u.1) • r₀ = s.1 := by
          rw [mul_smul, Subcharacter.mem_stabilizer_iff.mp u.2, hchooseG s]
        have hs_eq : (⟨(chooseG s * u.1) • r₀,
            SubcharacterOrbit.conj_smul_mk (chooseG s * u.1) r₀, hsmul ▸ s.2.2⟩ : S) = s :=
          Subtype.ext hsmul
        refine Prod.ext hs_eq (Subtype.ext ?_)
        change (chooseG _)⁻¹ * (chooseG s * u.1) = u.1
        rw [hs_eq, inv_mul_cancel_left]
      right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        let s : S := ⟨g • r₀, SubcharacterOrbit.conj_smul_mk g r₀, hg⟩
        change chooseG s * ((chooseG s)⁻¹ * g) = g
        rw [mul_inv_cancel_left] }
  have hact : Nat.card r₀.subgroup * markMultiplicity q r₀ =
      Nat.card S * Nat.card r₀.stabilizer := by
    rw [card_subgroup_mul_markMultiplicity_eq_card_action, ← Nat.card_congr e, Nat.card_prod]
  have hstab := Subgroup.relIndex_mul_card r₀.subgroup r₀.stabilizer
  rw [inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer r₀)] at hstab
  rw [← hstab, mul_comm (Nat.card S), mul_comm (r₀.subgroup.relIndex r₀.stabilizer),
    mul_assoc] at hact
  dsimp only [S] at hact
  exact Nat.mul_left_cancel Nat.card_pos hact

omit [CharZero K] in
private lemma ghostCoeff_markAlgHom_eq_sum
    [Fintype (Subcharacter G A)]
    (a : FiberedBurnsideAlgebra K G A) (q : Subcharacter G A)
    [DecidablePred fun r : Subcharacter G A ↦
      ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom] :
    ghostCoeff (markAlgHom K G A a) q =
      ∑ r ∈ Finset.univ.filter (fun r : Subcharacter G A ↦
        ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom),
        (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r) := by
  classical
  have hbasis : ∀ o : SubcharacterOrbit G A,
      ghostCoeff (markAlgHom K G A (FiberedBurnsideAlgebra.basis o)) q =
        ∑ r ∈ Finset.univ.filter (fun r : Subcharacter G A ↦
          ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom),
          (r.subgroup.relIndex r.stabilizer : K) *
            (FiberedBurnsideAlgebra.basis (R := K) o).coeff (SubcharacterOrbit.mk r) := by
    intro o
    induction o using SubcharacterOrbit.ind with | h r₀ =>
    rw [markAlgHom_basis]
    change (pairMark (R := K) r₀ q.subgroup).coeff q.hom = _
    rw [coeff_pairMark, markMultiplicity_eq_relIndex_mul_card_orbit, Nat.cast_mul]
    let S₁ := Finset.univ.filter (fun r : Subcharacter G A ↦
      ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom)
    let S₂ := Finset.univ.filter (fun r : Subcharacter G A ↦
      SubcharacterOrbit.mk r = SubcharacterOrbit.mk r₀ ∧
        ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom)
    have hsub : S₂ ⊆ S₁ := fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩
    have hfilter :
        (∑ r ∈ S₁, (r.subgroup.relIndex r.stabilizer : K) *
          (FiberedBurnsideAlgebra.basis (R := K) (SubcharacterOrbit.mk r₀)).coeff
            (SubcharacterOrbit.mk r)) =
        ∑ r ∈ S₂, (r₀.subgroup.relIndex r₀.stabilizer : K) := by
      rw [← Finset.sum_subset hsub (fun r hr1 hnot ↦ by
        have hne : SubcharacterOrbit.mk r₀ ≠ SubcharacterOrbit.mk r := fun heq ↦ hnot <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm, (Finset.mem_filter.mp hr1).2⟩
        rw [FiberedBurnsideAlgebra.coeff_basis_of_ne hne, mul_zero])]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have heq := (Finset.mem_filter.mp hr).2.1
      have heq' : SubcharacterOrbit.mk r₀ = SubcharacterOrbit.mk r := heq.symm
      rw [heq', FiberedBurnsideAlgebra.coeff_basis_self, mul_one,
        relIndex_stabilizer_eq_of_subcharacterOrbit_mk_eq heq]
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a]
  have hghost_sum : ∀ s : Finset (SubcharacterOrbit G A),
      ghostCoeff (markAlgHom K G A (∑ o ∈ s, a.coeff o • FiberedBurnsideAlgebra.basis o)) q =
        ∑ o ∈ s, a.coeff o * ghostCoeff (markAlgHom K G A (FiberedBurnsideAlgebra.basis o)) q :=
    fun s ↦ Finset.induction_on s (by simp) fun o s ho ih ↦ by
      rw [Finset.sum_insert ho, map_add, ghostCoeff_add, map_smul, ghostCoeff_smul, ih,
        Finset.sum_insert ho]
  rw [hghost_sum]
  simp_rw [hbasis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [mul_left_comm (a.coeff _)]
  rw [← Finset.mul_sum]
  congr 1
  rw [FiberedBurnsideAlgebra.coeff_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [FiberedBurnsideAlgebra.coeff_smul]

private lemma sum_mu_mul_ghostCoeff_markAlgHom
    [DecidableEq (Subgroup G)] [LocallyFiniteOrder (Subgroup G)]
    [Fintype (Subcharacter G A)]
    (a : FiberedBurnsideAlgebra K G A) (p : Subcharacter G A)
    [DecidablePred fun q : Subcharacter G A ↦
      ∃ (h : p.subgroup ≤ q.subgroup),
        q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom]
    [DecidablePred fun r : Subcharacter G A ↦
      ∃ (h : p.subgroup ≤ r.subgroup),
        r.hom.comp (Subgroup.inclusion h) = p.hom ∧ r.subgroup ⊓ p.stabilizer = p.subgroup] :
    (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G A ↦
        ∃ (h : p.subgroup ≤ q.subgroup),
          q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
      ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
        ghostCoeff (markAlgHom K G A a) q) =
    ∑ r ∈ Finset.univ.filter (fun r : Subcharacter G A ↦
        ∃ (h : p.subgroup ≤ r.subgroup),
          r.hom.comp (Subgroup.inclusion h) = p.hom ∧ r.subgroup ⊓ p.stabilizer = p.subgroup),
      (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let Pq : Subcharacter G A → Prop := fun q ↦
    ∃ (h : p.subgroup ≤ q.subgroup),
      q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom
  let Pqr : Subcharacter G A → Subcharacter G A → Prop := fun q r ↦
    ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom
  have h1 :
      (∑ q ∈ Finset.univ.filter Pq,
        ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
          ghostCoeff (markAlgHom K G A a) q) =
      ∑ r : Subcharacter G A,
        ((∑ q ∈ Finset.univ.filter (fun q : Subcharacter G A ↦ Pq q ∧ Pqr q r),
          IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
          ((r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r)) := by
    simp_rw [ghostCoeff_markAlgHom_eq_sum a, Finset.mul_sum, Finset.sum_filter]
    have hpush :
        (∑ q : Subcharacter G A,
          if Pq q then
            ∑ r : Subcharacter G A,
              if ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom then
                ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
                  ((r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r))
              else 0
          else 0) =
        ∑ q : Subcharacter G A, ∑ r : Subcharacter G A,
          if Pq q then
            if ∃ (h : q.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = q.hom then
              ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
                ((r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r))
            else 0
          else 0 := Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h1 h2 h3 <;> simp_all [Pq, Pqr]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hpr_hom :
      ∃ (h : p.subgroup ≤ r.subgroup), r.hom.comp (Subgroup.inclusion h) = p.hom
  · obtain ⟨hpr, hres_p⟩ := hpr_hom
    have hbij :
        (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G A ↦ Pq q ∧ Pqr q r),
          IncidenceAlgebra.mu ℤ p.subgroup q.subgroup) =
        ∑ L ∈ Finset.Icc p.subgroup (r.subgroup ⊓ p.stabilizer),
          IncidenceAlgebra.mu ℤ p.subgroup L := by
      refine Finset.sum_bij (fun q _ ↦ q.subgroup)
        (fun q hq ↦ by
          obtain ⟨_, ⟨hpq, hqN, _⟩, ⟨hqr, _⟩⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Icc.mpr ⟨hpq, le_inf hqr hqN⟩)
        (fun q₁ hq₁ q₂ hq₂ hsub ↦ by
          obtain ⟨_, _, ⟨h1r, h1eq⟩⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨_, _, ⟨h2r, h2eq⟩⟩ := Finset.mem_filter.mp hq₂
          refine Subcharacter.ext hsub fun x hx1 hx2 ↦ ?_
          exact (DFunLike.congr_fun h1eq ⟨x, hx1⟩).symm.trans (DFunLike.congr_fun h2eq ⟨x, hx2⟩))
        (fun L hL ↦ by
          obtain ⟨hpL, hLinf⟩ := Finset.mem_Icc.mp hL
          have hLr : L ≤ r.subgroup := hLinf.trans inf_le_left
          have hLN : L ≤ p.stabilizer := hLinf.trans inf_le_right
          let q : Subcharacter G A := ⟨L, r.hom.comp (Subgroup.inclusion hLr)⟩
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨⟨hpL, hLN, by ext ⟨x, hx⟩; exact DFunLike.congr_fun hres_p ⟨x, hx⟩⟩,
             ⟨hLr, rfl⟩⟩⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hzm :
        (∑ L ∈ Finset.Icc p.subgroup (r.subgroup ⊓ p.stabilizer),
          IncidenceAlgebra.mu ℤ p.subgroup L) =
        if p.subgroup = r.subgroup ⊓ p.stabilizer then 1 else 0 := by
      have hz := congrArg (fun f ↦ f p.subgroup (r.subgroup ⊓ p.stabilizer))
        (IncidenceAlgebra.mu_mul_zeta (𝕜 := ℤ) (α := Subgroup G))
      rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hz
      refine Eq.trans ?_ hz
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      simp [IncidenceAlgebra.zeta_apply, (Finset.mem_Icc.mp hL).2]
    rw [hbij, hzm]
    by_cases hinf_p : r.subgroup ⊓ p.stabilizer = p.subgroup
    · have hr :
          ∃ (h : p.subgroup ≤ r.subgroup),
            r.hom.comp (Subgroup.inclusion h) = p.hom ∧ r.subgroup ⊓ p.stabilizer = p.subgroup :=
        ⟨hpr, hres_p, hinf_p⟩
      simp only [hr, ↓reduceIte]
      split_ifs with h1
      · simp
      · exact absurd hinf_p.symm h1
    · have hr :
          ¬∃ (h : p.subgroup ≤ r.subgroup),
            r.hom.comp (Subgroup.inclusion h) = p.hom ∧ r.subgroup ⊓ p.stabilizer = p.subgroup :=
        fun ⟨_, _, h⟩ ↦ hinf_p h
      simp only [hr, ↓reduceIte]
      split_ifs with h1
      · exact absurd h1.symm hinf_p
      · simp
  · have hr :
        ¬∃ (h : p.subgroup ≤ r.subgroup),
          r.hom.comp (Subgroup.inclusion h) = p.hom ∧ r.subgroup ⊓ p.stabilizer = p.subgroup :=
      fun ⟨h1, h2, _⟩ ↦ hpr_hom ⟨h1, h2⟩
    have hempty : Finset.univ.filter (fun q : Subcharacter G A ↦ Pq q ∧ Pqr q r) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpq, _, hres1⟩, ⟨hqr, hres2⟩⟩
      exact hpr_hom ⟨hpq.trans hqr, by
        ext ⟨x, hx⟩
        exact (DFunLike.congr_fun hres2 ⟨x, hpq hx⟩).trans (DFunLike.congr_fun hres1 ⟨x, hx⟩)⟩
    simp [hr, hempty]

private lemma relIndex_stabilizer_dvd_orbit_sum (R₀ : Subring K) (p : Subcharacter G A)
    (S : Finset (Subcharacter G A))
    (hS_sub : ∀ r ∈ S, p.subgroup ≤ r.subgroup ∧ r.subgroup ⊓ p.stabilizer = p.subgroup)
    (hS_act : ∀ (g : p.stabilizer) (r : Subcharacter G A), r ∈ S → g.1 • r ∈ S)
    (f : Subcharacter G A → K)
    (hf_inv : ∀ (g : p.stabilizer) (r : Subcharacter G A), r ∈ S → f (g.1 • r) = f r)
    (hf_mem : ∀ r ∈ S, f r ∈ R₀) :
    (∑ r ∈ S, (r.subgroup.relIndex r.stabilizer : K) * f r) ∈
      ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) := by
  classical
  let instAct : MulAction p.stabilizer S :=
    { smul := fun g r ↦ ⟨g.1 • r.1, hS_act g r.1 r.2⟩
      one_smul := fun r ↦ Subtype.ext (one_smul G r.1)
      mul_smul := fun g₁ g₂ r ↦ Subtype.ext (mul_smul g₁.1 g₂.1 r.1) }
  let _ : MulAction p.stabilizer S := instAct
  let _ : Fintype S := Finset.fintypeCoeSort S
  let _ := Fintype.ofFinite p.stabilizer
  let _ : Fintype (MulAction.orbitRel.Quotient p.stabilizer S) := Fintype.ofFinite _
  have hpart : (∑ r ∈ S, (r.subgroup.relIndex r.stabilizer : K) * f r) =
      ∑ ω : MulAction.orbitRel.Quotient p.stabilizer S,
        ∑ r ∈ Finset.univ.filter (fun s : S ↦ Quotient.mk _ s = ω),
          (r.1.subgroup.relIndex r.1.stabilizer : K) * f r.1 := by
    rw [← Finset.sum_coe_sort S (fun r ↦ (r.subgroup.relIndex r.stabilizer : K) * f r),
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun s : S ↦ (Quotient.mk (MulAction.orbitRel p.stabilizer S) s))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  have horbit : ∀ ω : MulAction.orbitRel.Quotient p.stabilizer S,
      ∃ u ∈ R₀,
        (∑ r ∈ Finset.univ.filter (fun s : S ↦ Quotient.mk _ s = ω),
          (r.1.subgroup.relIndex r.1.stabilizer : K) * f r.1) =
        (p.subgroup.relIndex p.stabilizer : K) * u := by
    intro ω
    induction ω using Quotient.inductionOn with | h s₀ =>
    let r₀ := s₀.1
    obtain ⟨hp_le, hinf⟩ := hS_sub r₀ s₀.2
    have hterm : ∀ s ∈ Finset.univ.filter (fun s : S ↦
        Quotient.mk (MulAction.orbitRel p.stabilizer S) s = Quotient.mk _ s₀),
        (s.1.subgroup.relIndex s.1.stabilizer : K) * f s.1 =
          (r₀.subgroup.relIndex r₀.stabilizer : K) * f r₀ := by
      intro s hs
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (Finset.mem_filter.mp hs).2)
      have hsr : g.1 • r₀ = s.1 := congrArg Subtype.val hg
      rw [← hsr, hf_inv g r₀ s₀.2,
        relIndex_stabilizer_eq_of_subcharacterOrbit_mk_eq (SubcharacterOrbit.conj_smul_mk g.1 r₀)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    let orb := Finset.univ.filter (fun s : S ↦
      Quotient.mk (MulAction.orbitRel p.stabilizer S) s = Quotient.mk _ s₀)
    have horb_card : orb.card = Nat.card (MulAction.orbit p.stabilizer s₀) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe orb]
      refine Fintype.card_congr
        { toFun := fun s ↦ ⟨s.1, MulAction.mem_orbit_iff.mpr
            (MulAction.orbitRel_apply.mp (Quotient.exact (Finset.mem_filter.mp s.2).2))⟩
          invFun := fun s ↦ ⟨s.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Quotient.sound
              (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mp s.2))⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group p.stabilizer s₀
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← horb_card] at horb_stab
    let Stab0 : Subgroup G := p.stabilizer ⊓ r₀.stabilizer
    have hstab_eq : Nat.card (MulAction.stabilizer p.stabilizer s₀) = Nat.card Stab0 :=
      Nat.card_congr
        { toFun := fun ⟨g, hg⟩ ↦ ⟨g.1, g.2, Subcharacter.mem_stabilizer_iff.mpr
            (congrArg Subtype.val hg)⟩
          invFun := fun ⟨g, hg1, hg2⟩ ↦ ⟨⟨g, hg1⟩, Subtype.ext
            (Subcharacter.mem_stabilizer_iff.mp hg2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hp_le_stab0 : p.subgroup ≤ Stab0 :=
      le_inf (Subcharacter.subgroup_le_stabilizer p)
        (hp_le.trans (Subcharacter.subgroup_le_stabilizer r₀))
    have hstab0_mul := Subgroup.relIndex_mul_card p.subgroup Stab0
    rw [inf_eq_left.mpr hp_le_stab0] at hstab0_mul
    have hp_mul := Subgroup.relIndex_mul_card p.subgroup p.stabilizer
    rw [inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer p)] at hp_mul
    have horb_rel : orb.card * p.subgroup.relIndex Stab0 = p.subgroup.relIndex p.stabilizer := by
      apply Nat.mul_right_cancel (Nat.card_pos (α := p.subgroup))
      calc orb.card * p.subgroup.relIndex Stab0 * Nat.card p.subgroup
          = orb.card * (p.subgroup.relIndex Stab0 * Nat.card p.subgroup) := by ring
        _ = orb.card * Nat.card (MulAction.stabilizer p.stabilizer s₀) := by
            rw [hstab0_mul, ← hstab_eq]
        _ = Nat.card p.stabilizer := horb_stab
        _ = p.subgroup.relIndex p.stabilizer * Nat.card p.subgroup := hp_mul.symm
    let π : r₀.stabilizer →* r₀.stabilizer ⧸ r₀.subgroup.subgroupOf r₀.stabilizer :=
      QuotientGroup.mk' (r₀.subgroup.subgroupOf r₀.stabilizer)
    let j : Stab0 →* r₀.stabilizer := Subgroup.inclusion inf_le_right
    have hker : (π.comp j).ker = p.subgroup.subgroupOf Stab0 := by
      ext ⟨x, hx1, hx2⟩
      simp only [π, j, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_inclusion,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact ⟨fun hxr ↦ hinf ▸ ⟨hxr, hx1⟩, fun hxp ↦ hp_le hxp⟩
    have hdvd_stab : p.subgroup.relIndex Stab0 ∣ r₀.subgroup.relIndex r₀.stabilizer := by
      have hcard_ker : Nat.card (Stab0 ⧸ (π.comp j).ker) = p.subgroup.relIndex Stab0 := by
        rw [hker]; rfl
      have hdvd_q := Subgroup.card_subgroup_dvd_card (π.comp j).range
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (π.comp j)).toEquiv,
        hcard_ker] at hdvd_q
      exact hdvd_q
    obtain ⟨k, hk⟩ := hdvd_stab
    refine ⟨(k : K) * f r₀, R₀.mul_mem (subring_natCast_mem R₀ k) (hf_mem r₀ s₀.2), ?_⟩
    have hcast : (orb.card : K) * (r₀.subgroup.relIndex r₀.stabilizer : K) =
        (p.subgroup.relIndex p.stabilizer : K) * (k : K) := by
      have hnat : orb.card * r₀.subgroup.relIndex r₀.stabilizer =
          p.subgroup.relIndex p.stabilizer * k := by
        calc orb.card * r₀.subgroup.relIndex r₀.stabilizer
            = orb.card * (p.subgroup.relIndex Stab0 * k) := by rw [hk]
          _ = (orb.card * p.subgroup.relIndex Stab0) * k := by ring
          _ = p.subgroup.relIndex p.stabilizer * k := by rw [horb_rel]
      exact_mod_cast hnat
    rw [← mul_assoc, hcast, mul_assoc]
  choose u hu_mem hu_eq using horbit
  refine ⟨∑ ω : MulAction.orbitRel.Quotient p.stabilizer S, u ω,
    subring_sum_mem R₀ _ _ fun ω _ ↦ hu_mem ω, ?_⟩
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ (hu_eq ω).symm

end BoltjeCriterion

/-- **Boltje's integrality criterion** (Proposition 5.2): an element $x \in \widetilde{B_K^A}(G)$
(and in particular any $x \in \widetilde{B_{R_0}^A}(G)$) lies in $\rho_G(B_{R_0}^A(G))$ if and only
if for every subcharacter $p = (H, \phi) \in \mathcal{M}_G^A$,
$$\sum_{\substack{q = (K, \psi) \in \mathcal{M}_G^A \\ H \le K \le N_G(H, \phi),\; \psi|_H = \phi}}
\mu(H, K) \, x_{(K, \psi)} \in [N_G(H, \phi) : H] \cdot R_0.$$ -/
theorem boltje_integrality_iff
    {K : Type*} [Field K] [CharZero K] (R₀ : Subring K) {G : Type u} {A : Type v}
    [Group G] [Finite G] [CommGroup A]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    (x : GhostRing K G A) :
    x ∈ Set.range (fun a : integralBurnsideSubring R₀ G A ↦ markAlgHom K G A a.1) ↔
      let _ := Classical.decEq (Subgroup G)
      let _ := Fintype.ofFinite (Subgroup G)
      let _ : DecidableRel (α := Subgroup G) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
      let _ : DecidableLT (Subgroup G) := fun _ _ ↦ Classical.propDecidable _
      let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
      let _ : Finite (Subcharacter G A) := finite_subcharacter_of_nTorsion
      let _ := Fintype.ofFinite (Subcharacter G A)
      ∀ p : Subcharacter G A,
        let _ := Classical.decPred fun q : Subcharacter G A ↦
          ∃ (h : p.subgroup ≤ q.subgroup),
            q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom
        (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G A ↦
            ∃ (h : p.subgroup ≤ q.subgroup),
              q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) * ghostCoeff x q) ∈
          ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let _ : Finite (Subcharacter G A) := finite_subcharacter_of_nTorsion
  let _ := Fintype.ofFinite (Subcharacter G A)
  let Xp (p : Subcharacter G A) : Finset (Subcharacter G A) :=
    Finset.univ.filter fun r : Subcharacter G A ↦
      ∃ (h : p.subgroup ≤ r.subgroup),
        r.hom.comp (Subgroup.inclusion h) = p.hom ∧ r.subgroup ⊓ p.stabilizer = p.subgroup
  have hXp_act : ∀ (p : Subcharacter G A) (g : p.stabilizer) (r : Subcharacter G A),
      r ∈ Xp p → g.1 • r ∈ Xp p := by
    intro p g r hr
    obtain ⟨_, hpr, hres, hinf⟩ := Finset.mem_filter.mp hr
    have hgp : g.1 • p = p := Subcharacter.mem_stabilizer_iff.mp g.2
    have hgN : MulAut.conj g.1 • p.stabilizer = p.stabilizer := by
      ext y; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      exact ⟨fun hy ↦ by simpa [mul_assoc] using
          p.stabilizer.mul_mem (p.stabilizer.mul_mem g.2 hy) (p.stabilizer.inv_mem g.2),
        fun hy ↦ by simpa [mul_assoc] using
          p.stabilizer.mul_mem (p.stabilizer.mul_mem (p.stabilizer.inv_mem g.2) hy) g.2⟩
    have hsub' : p.subgroup ≤ (g.1 • r).subgroup := by
      have h1 : (g.1 • p).subgroup ≤ (g.1 • r).subgroup :=
        Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hpr
      rwa [congrArg Subcharacter.subgroup hgp] at h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub', ?_, ?_⟩
    · ext ⟨y, hy⟩
      have hy' : g.1⁻¹ * y * g.1 ∈ p.subgroup := by
        have hy1 : y ∈ (g.1 • p).subgroup := (congrArg Subcharacter.subgroup hgp).symm ▸ hy
        simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy1
      have happ := DFunLike.congr_fun hres ⟨g.1⁻¹ * y * g.1, hy'⟩
      have hgp_app := (Subcharacter.eq_iff.mp hgp).2 y
        ((congrArg Subcharacter.subgroup hgp).symm ▸ hy) hy
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.smul_hom_apply]
        at happ hgp_app ⊢
      exact happ.trans hgp_app
    · have hconj_inf : MulAut.conj g.1 • (r.subgroup ⊓ p.stabilizer) =
          (g.1 • r).subgroup ⊓ p.stabilizer := by
        ext z
        simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
          Subcharacter.smul_subgroup]
        refine and_congr_right fun _ ↦ ?_
        refine (Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := MulAut.conj g.1)).symm.trans ?_
        rw [hgN]
      rw [← hconj_inf, hinf]
      exact congrArg Subcharacter.subgroup hgp
  constructor
  · rintro ⟨⟨a, ha_mem⟩, rfl⟩
    dsimp only
    intro p
    have hsum_p := sum_mu_mul_ghostCoeff_markAlgHom a p
    have horb := relIndex_stabilizer_dvd_orbit_sum R₀ p (Xp p)
      (fun r hr ↦ by obtain ⟨_, h1, _, h2⟩ := Finset.mem_filter.mp hr; exact ⟨h1, h2⟩)
      (hXp_act p)
      (fun r ↦ a.coeff (SubcharacterOrbit.mk r))
      (fun g r _ ↦ by rw [SubcharacterOrbit.conj_smul_mk])
      (fun r _ ↦ ha_mem _)
    have hsum_eq :
        (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G A ↦
            ∃ (h : p.subgroup ≤ q.subgroup),
              q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff (markAlgHom K G A a) q) =
        ∑ r ∈ Xp p, (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r) :=
      (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans
        (hsum_p.trans (Finset.sum_congr (by ext; simp [Xp]) fun _ _ ↦ rfl))
    convert horb using 1; convert hsum_eq using 2; ext; simp
  · intro hcong
    let a : FiberedBurnsideAlgebra K G A := (markAlgEquiv K G A).symm x
    have ha_eq : markAlgHom K G A a = x := (markAlgEquiv K G A).apply_symm_apply x
    refine ⟨⟨a, ?_⟩, ha_eq⟩
    suffices hdown : ∀ (m : ℕ) (o : SubcharacterOrbit G A),
        Nat.card G - o.subgroupCard = m → a.coeff o ∈ R₀ from fun o ↦ hdown _ o rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro o hm
      let p : Subcharacter G A := o.out
      have hop : SubcharacterOrbit.mk p = o := SubcharacterOrbit.mk_out o
      have hcong_p := hcong p
      dsimp only at hcong_p
      have hsum_p := sum_mu_mul_ghostCoeff_markAlgHom a p
      rw [← ha_eq] at hcong_p
      have hsum_p' :
          (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G A ↦
              ∃ (h : p.subgroup ≤ q.subgroup),
                q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
            ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
              ghostCoeff (markAlgHom K G A a) q) =
          ∑ r ∈ Xp p,
            (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r) := by
        convert hsum_p using 2
      have hcong_p' :
          (∑ r ∈ Xp p,
            (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r)) ∈
          ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) := by
        rw [← hsum_p']
        convert hcong_p using 3
      have hp_mem : p ∈ Xp p := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, rfl, inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer p)⟩
      let Xp' := (Xp p).erase p
      have hsplit :
          (∑ r ∈ Xp p, (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r)) =
            (p.subgroup.relIndex p.stabilizer : K) * a.coeff o +
              ∑ r ∈ Xp',
                (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r) := by
        rw [← Finset.add_sum_erase (Xp p) _ hp_mem, hop]
      have hrest :
          (∑ r ∈ Xp',
            (r.subgroup.relIndex r.stabilizer : K) * a.coeff (SubcharacterOrbit.mk r)) ∈
            ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) := by
        refine relIndex_stabilizer_dvd_orbit_sum R₀ p Xp'
          (fun r hr ↦ by
            obtain ⟨_, h1, _, h2⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)
            exact ⟨h1, h2⟩)
          (fun g r hr ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_erase.mp hr).1 <| by
              have hgp : g.1 • p = p := Subcharacter.mem_stabilizer_iff.mp g.2
              rw [← inv_smul_smul g.1 r, heq, inv_smul_eq_iff, hgp],
             hXp_act p g r (Finset.mem_of_mem_erase hr)⟩)
          (fun r ↦ a.coeff (SubcharacterOrbit.mk r))
          (fun g r _ ↦ by rw [SubcharacterOrbit.conj_smul_mk])
          (fun r hr ↦ ?_)
        obtain ⟨hne, hr_in⟩ := Finset.mem_erase.mp hr
        obtain ⟨_, hpr, hres, _⟩ := Finset.mem_filter.mp hr_in
        have hlt_sub : p.subgroup < r.subgroup := lt_of_le_of_ne hpr fun hsub_eq ↦ hne <|
          Subcharacter.ext hsub_eq.symm fun y hy1 hy2 ↦ DFunLike.congr_fun hres ⟨y, hy2⟩
        have hlt_card : o.subgroupCard < (SubcharacterOrbit.mk r).subgroupCard := by
          rw [← hop, SubcharacterOrbit.subgroupCard_mk, SubcharacterOrbit.subgroupCard_mk]
          exact Subgroup.card_lt_of_lt hlt_sub
        have hle_G : (SubcharacterOrbit.mk r).subgroupCard ≤ Nat.card G := by
          rw [SubcharacterOrbit.subgroupCard_mk]
          exact Subgroup.card_le_card_group r.subgroup
        exact ih (Nat.card G - (SubcharacterOrbit.mk r).subgroupCard) (by omega) _ rfl
      rw [hsplit] at hcong_p'
      obtain ⟨u₁, hu₁, heq₁⟩ := hcong_p'
      obtain ⟨u₂, hu₂, heq₂⟩ := hrest
      have hrel_ne : (p.subgroup.relIndex p.stabilizer : K) ≠ 0 := by
        have hpos : 0 < p.subgroup.relIndex p.stabilizer :=
          Nat.pos_of_dvd_of_pos
            ((Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card _))
            Nat.card_pos
        exact Nat.cast_ne_zero.mpr hpos.ne'
      dsimp only at heq₁ heq₂
      have hprod : (p.subgroup.relIndex p.stabilizer : K) * a.coeff o =
          (p.subgroup.relIndex p.stabilizer : K) * (u₁ - u₂) := by
        rw [mul_sub, heq₁, heq₂, add_sub_cancel_right]
      rw [mul_left_cancel₀ hrel_ne hprod]
      exact R₀.sub_mem hu₁ hu₂

end Papers.arxiv_2406_14513
