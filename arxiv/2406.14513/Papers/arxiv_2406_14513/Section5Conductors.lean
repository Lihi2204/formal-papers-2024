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

public import Papers.arxiv_2406_14513.Section2Ops
public import Papers.arxiv_2406_14513.Section3Cyclic
public import Papers.arxiv_2406_14513.Section3IndRes
public import Papers.arxiv_2406_14513.Section5Prelude
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Section 5 (Part 3): Conductors of Cyclic Primitive Idempotents (Main Theorem 5.1)

This module proves Propositions 5.5 and 5.6 of Benjamín García and Alberto G. Raggi-Cárdenas,
*On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`,
lines 455–457 and 546–599):

1. **Cyclic conductors (`cyclicConductor`)**: $c^{G,n}_{H,h}$ over $\mathbb{K}$ containing enough
   $n$-th roots of unity (`\S 5`, line 457).
2. **Proposition 5.5 (`\thlabel{GRProp2}`, `index_mul_radical_smul_cyclicPrimitiveIdempotent_mem`,
   `cyclicConductor_dvd_index_mul_radical`)**: for every $(H, h H^{[n]}) \in \mathcal{D}_G^{C_n}$,
   $$[N_G(H, h H^{[n]}) : H^{[n]}] [H^{[n]} : H']_0 \, e^{G,n}_{H,h} \in
   B_{\mathcal{O}}^{C_n}(G),$$
   so $c^{G,n}_{H,h} \mid [N_G(H, h H^{[n]}) : H^{[n]}] [H^{[n]} : H']_0$.
3. **Proposition 5.6 (`\thlabel{GRProp1}`, `index_mul_radical_dvd_cyclicConductor`)**:
   when $n \mid \mathrm{exp}(G)$ with $(n, \mathrm{exp}(G)/n) = 1$,
   $$[N_G(H, h H^{[n]}) : H^{[n]}] [H^{[n]} : H']_0 \mid c^{G,n}_{H,h}.$$

Field-extension invariance (`conductor_fieldExtension`, `cyclicConductor_fieldExtension`),
Main Theorem 5.1 (`cyclicConductor_eq`), the extreme cases $n = 1$ and $n = \mathrm{exp}(G)$,
Example 5.7, and concrete $S_3$ non-vacuity checks live in
`Papers.arxiv_2406_14513.Section5Main`; Remark 5.8 lives in
`Papers.arxiv_2406_14513.Section5Remark`.

## Source correspondence

- `main.tex` (`\S 5`, line 457 and lines 546–599):
  - `cyclicConductor`, `cyclicConductor_def`, `cyclicConductor_pos`,
    `cyclicConductor_smul_mem`, `cyclicConductor_dvd_of_smul_mem`: `\S 5`, line 457.
  - `index_mul_radical_smul_cyclicPrimitiveIdempotent_mem`,
    `cyclicConductor_dvd_index_mul_radical`: Proposition 5.5 (`\thlabel{GRProp2}`, lines 546–571).
  - `index_mul_radical_dvd_cyclicConductor`: Proposition 5.6 (`\thlabel{GRProp1}`, lines 575–599).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators commutatorElement
open UniqueFactorizationMonoid

universe u

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Cyclic Conductor $c^{G,n}_{H,h}$ and Rational Integrality Helpers -/

section CyclicConductorDefs

local instance instFiniteNTorsionCond (K : Type*) [CommMonoid K] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] : Finite ↥(Subgroup.nTorsion Kˣ n) :=
  Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n

local instance instHasEnoughRootsOfUnityNTorsionExpCond (K : Type*) (G : Type u)
    [CommMonoid K] [Group G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    HasEnoughRootsOfUnity K
      (Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G))) :=
  hasEnoughRootsOfUnity_nTorsion_units K G n

/-- The conductor $c^{G,n}_{H,h}$ (`\S 5`, line 457) of the cyclic primitive idempotent
$e^{G,n}_{H,h} \in B_{\mathbb{K}}^{C_n}(G)$ over the ring of algebraic integers
$\mathcal{O} = \mathrm{integralClosure}\,\mathbb{Z}\,\mathbb{K}$. -/
noncomputable def cyclicConductor (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) : ℕ :=
  conductor K G ↥(Subgroup.nTorsion Kˣ n)
    (cyclicDualPairEquivDualSubcharacter G K n
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩)

/-- Unfolding lemma for `cyclicConductor`. -/
theorem cyclicConductor_def (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    cyclicConductor K G n H h =
      sInf {t : ℕ | 0 < t ∧
        (t : K) • cyclicPrimitiveIdempotent K G n H h ∈
          integralBurnsideSubring (integralClosure ℤ K).toSubring G ↥(Subgroup.nTorsion Kˣ n)} :=
  rfl

/-- Positivity $0 < c^{G,n}_{H,h}$. -/
theorem cyclicConductor_pos (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    0 < cyclicConductor K G n H h :=
  conductor_pos _

/-- By definition, $c^{G,n}_{H,h} \cdot e^{G,n}_{H,h} \in B_{\mathcal{O}}^{C_n}(G)$. -/
theorem cyclicConductor_smul_mem (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    (cyclicConductor K G n H h : K) • cyclicPrimitiveIdempotent K G n H h ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G ↥(Subgroup.nTorsion Kˣ n) :=
  conductor_smul_mem _

/-- Ideal divisibility: if $t \in \mathbb{Z}$ satisfies
$t \cdot e^{G,n}_{H,h} \in B_{\mathcal{O}}^{C_n}(G)$, then $c^{G,n}_{H,h} \mid t$. -/
theorem cyclicConductor_dvd_of_smul_mem (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) {t : ℤ}
    (ht : (t : K) • cyclicPrimitiveIdempotent K G n H h ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G ↥(Subgroup.nTorsion Kˣ n)) :
    (cyclicConductor K G n H h : ℤ) ∣ t :=
  conductor_dvd_of_smul_mem _ ht

/-- If $a / b \in \mathcal{O}$ for integers $a \in \mathbb{Z}$ and $b \in \mathbb{N}_{>0}$, then
$b \mid a$ in $\mathbb{Z}$ since $\mathbb{Z}$ is integrally closed in $\mathbb{Q}$. -/
lemma int_dvd_of_div_mem_integralClosure {K : Type*} [Field K] [CharZero K]
    {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hmem : (a : K) / (b : K) ∈ (integralClosure ℤ K).toSubring) :
    (b : ℤ) ∣ a := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hmap : algebraMap ℚ K q = (a : K) / (b : K) := by
    simp [q]
  have hintK : IsIntegral ℤ (algebraMap ℚ K q) := hmap ▸ hmem
  have hintQ : IsIntegral ℤ q := (isIntegral_algebraMap_iff).mp hintK
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have hzQ : (z : ℚ) = (a : ℚ) / (b : ℚ) := hz
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hmulQ : (z : ℚ) * (b : ℚ) = (a : ℚ) := ((div_eq_iff hbQ).mp hzQ.symm).symm
  have hmulZ : z * (b : ℤ) = a := by exact_mod_cast hmulQ
  exact ⟨z, by linarith⟩

/-- For positive natural numbers $a, b$, $\mathrm{rad}(a b) \mid \mathrm{rad}(a) \cdot
\mathrm{rad}(b)$, hence $\mathrm{rad}(a b) \mid a \cdot \mathrm{rad}(b)$. -/
private lemma nat_radical_mul_dvd_left_mul_radical {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ∣ a * radical b := by
  have hgcd : radical (Nat.gcd a b) ∣ radical b :=
    radical_dvd_radical (Nat.gcd_dvd_right a b) hb
  exact (Nat.radical_mul_dvd_mul_div_radical ha hb).trans
    (Nat.mul_dvd_mul_left a (Nat.div_dvd_of_dvd hgcd))

/-- In a finite group $G$, $\mathrm{rad}([G : H G'])$ divides
$[G : H G^{[n]}] \cdot \mathrm{rad}([G^{[n]} : G'])$ (`\S 5`, line 560). -/
private lemma radical_sup_commutator_dvd_mul {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (n : ℕ) :
    radical ((H ⊔ _root_.commutator G).index : ℤ) ∣
      ((H ⊔ Subgroup.exponentResidual G n).index : ℤ) *
        ((radical ((_root_.commutator G).relIndex (Subgroup.exponentResidual G n)) : ℕ) : ℤ) := by
  have hcomm_le : _root_.commutator G ≤ Subgroup.exponentResidual G n :=
    Subgroup.commutator_le_exponentResidual G n
  have hsup_le : H ⊔ _root_.commutator G ≤ H ⊔ Subgroup.exponentResidual G n :=
    sup_le_sup_left hcomm_le H
  have : (H ⊔ _root_.commutator G).Normal := ⟨fun y hy x ↦ by
    have hcomm : ⁅x, y⁆ ∈ _root_.commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hxy : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
    rw [hxy]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hcomm) hy⟩
  have hidx_mul :
      (H ⊔ Subgroup.exponentResidual G n).index *
        (H ⊔ _root_.commutator G).relIndex (H ⊔ Subgroup.exponentResidual G n) =
      (H ⊔ _root_.commutator G).index :=
    (mul_comm _ _).trans (Subgroup.relIndex_mul_index hsup_le)
  let π : ↥(Subgroup.exponentResidual G n) →*
      ↥(H ⊔ Subgroup.exponentResidual G n) ⧸
        (H ⊔ _root_.commutator G).subgroupOf (H ⊔ Subgroup.exponentResidual G n) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have hsurj : Function.Surjective π := by
    intro q
    induction q using QuotientGroup.induction_on with | H x =>
    rcases x with ⟨x, hx⟩
    rcases (Subgroup.mem_sup_of_normal_right).mp hx with ⟨h, hh, r, hr, rfl⟩
    refine ⟨⟨r, hr⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    have hcomm : ⁅h⁻¹, r⁻¹⁆ ∈ _root_.commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top h⁻¹) (Subgroup.mem_top r⁻¹)
    rw [commutatorElement_def, inv_inv, inv_inv] at hcomm
    change r⁻¹ * (h * r) ∈ H ⊔ _root_.commutator G
    have h3 : r⁻¹ * (h * r) = h * (h⁻¹ * r⁻¹ * h * r) := by group
    rw [h3]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hcomm)
  have hker_le : (_root_.commutator G).subgroupOf (Subgroup.exponentResidual G n) ≤ π.ker := by
    rintro ⟨r, hr⟩ hcomm
    simp only [π, MonoidHom.comp_apply, MonoidHom.mem_ker, Subgroup.coe_inclusion,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp hcomm)
  have hdvd_rel :
      (H ⊔ _root_.commutator G).relIndex (H ⊔ Subgroup.exponentResidual G n) ∣
        (_root_.commutator G).relIndex (Subgroup.exponentResidual G n) := by
    change Nat.card (↥(H ⊔ Subgroup.exponentResidual G n) ⧸
        (H ⊔ _root_.commutator G).subgroupOf (H ⊔ Subgroup.exponentResidual G n)) ∣
      Nat.card (↥(Subgroup.exponentResidual G n) ⧸
        (_root_.commutator G).subgroupOf (Subgroup.exponentResidual G n))
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_of_le hker_le
  have hdvd_idx : (H ⊔ _root_.commutator G).index ∣
      (H ⊔ Subgroup.exponentResidual G n).index *
        (_root_.commutator G).relIndex (Subgroup.exponentResidual G n) := by
    rw [← hidx_mul]
    exact Nat.mul_dvd_mul_left _ hdvd_rel
  have hrel_ne : (_root_.commutator G).relIndex (Subgroup.exponentResidual G n) ≠ 0 := by
    let _ : Finite ↥(Subgroup.exponentResidual G n) := Subtype.finite
    let _ : Finite (↥(Subgroup.exponentResidual G n) ⧸
        (_root_.commutator G).subgroupOf (Subgroup.exponentResidual G n)) := Quotient.finite _
    exact Subgroup.index_ne_zero_of_finite
  have hrad1 : radical (H ⊔ _root_.commutator G).index ∣
      radical ((H ⊔ Subgroup.exponentResidual G n).index *
        (_root_.commutator G).relIndex (Subgroup.exponentResidual G n)) :=
    radical_dvd_radical hdvd_idx (mul_ne_zero Subgroup.index_ne_zero_of_finite hrel_ne)
  have hrad2 := nat_radical_mul_dvd_left_mul_radical
    (a := (H ⊔ Subgroup.exponentResidual G n).index)
    (b := (_root_.commutator G).relIndex (Subgroup.exponentResidual G n))
    Subgroup.index_ne_zero_of_finite hrel_ne
  rw [Int.radical_natCast]
  exact_mod_cast hrad1.trans hrad2

/-- Index product identity $[H : H^{[n]}] [N_G(H, h H^{[n]}) : H] = [N_G(H, h H^{[n]}) : H^{[n]}]$
and cardinality formula $\lvert H^{[n]} \rvert [N_G(H, h H^{[n]}) : H^{[n]}] =
\lvert N_G(H, h H^{[n]}) \rvert$. -/
lemma relIndex_map_exponentResidual {G : Type u} [Group G] [Finite G] (n : ℕ)
    (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    ((Subgroup.exponentResidual H n).index * H.relIndex p.stabilizer =
      ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer) ∧
    (Nat.card ↥(Subgroup.exponentResidual H n) *
      ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer =
      Nat.card p.stabilizer) := by
  let _ : Finite H := Subtype.finite
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let R : Subgroup H := Subgroup.exponentResidual H n
  have hle_H : R.map H.subtype ≤ H := Subgroup.map_subtype_le R
  have hle_stab : R.map H.subtype ≤ p.stabilizer :=
    hle_H.trans (CyclicDualPair.subgroup_le_stabilizer p)
  have hcard_R : Nat.card ↥(R.map H.subtype) = Nat.card R :=
    Nat.card_congr (subgroupMapEquiv H.subtype H.subtype_injective R).symm.toEquiv
  have hrel_R : (R.map H.subtype).relIndex p.stabilizer * Nat.card R = Nat.card p.stabilizer := by
    have h1 := Subgroup.relIndex_mul_card (R.map H.subtype) p.stabilizer
    rwa [inf_eq_left.mpr hle_stab, hcard_R] at h1
  have hrel_H : H.relIndex p.stabilizer * Nat.card H = Nat.card p.stabilizer := by
    have h1 := Subgroup.relIndex_mul_card H p.stabilizer
    rwa [inf_eq_left.mpr (CyclicDualPair.subgroup_le_stabilizer p)] at h1
  have hidx_R : R.index * Nat.card R = Nat.card H := Subgroup.index_mul_card R
  have h1 : (R.index * H.relIndex p.stabilizer) * Nat.card R =
      (R.map H.subtype).relIndex p.stabilizer * Nat.card R := by
    calc (R.index * H.relIndex p.stabilizer) * Nat.card R
        = H.relIndex p.stabilizer * (R.index * Nat.card R) := by ring
      _ = H.relIndex p.stabilizer * Nat.card H := by rw [hidx_R]
      _ = Nat.card p.stabilizer := hrel_H
      _ = (R.map H.subtype).relIndex p.stabilizer * Nat.card R := hrel_R.symm
  exact ⟨Nat.mul_right_cancel Nat.card_pos h1, (mul_comm _ _).trans hrel_R⟩

end CyclicConductorDefs

/-! ### 2. Proposition 5.5 (`\thlabel{GRProp2}`): Upper Divisibility -/

section Proposition55

/-- **Proposition 5.5 (`\thlabel{GRProp2}`, top case $H = G$)**:
$[G : G^{[n]}] [G^{[n]} : G']_0 \, e^{G,n}_{G,g} \in B_{\mathcal{O}}^{C_n}(G)$. -/
theorem index_exponentResidual_mul_radical_smul_top_mem (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (g : G) :
    (((Subgroup.exponentResidual G n).index *
        radical ((_root_.commutator G).relIndex (Subgroup.exponentResidual G n)) : ℕ) : K) •
      cyclicPrimitiveIdempotent K G n ⊤ ⟨g, Subgroup.mem_top g⟩ ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G ↥(Subgroup.nTorsion Kˣ n) := by
  classical
  let C := ↥(Subgroup.nTorsion Kˣ n)
  let _ : Finite C := Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite ↥(Subgroup.nTorsion C (Monoid.exponent G)) := Subtype.finite
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  let _ : Finite (G →* C) :=
    Finite.of_injective (DFunLike.coe : (G →* C) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (G →* C)
  let _ : Finite (Subcharacter G C) := finite_subcharacter_of_nTorsion
  let _ := Fintype.ofFinite (Subcharacter G C)
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let R₀ := (integralClosure ℤ K).toSubring
  let sf : ℕ := radical ((_root_.commutator G).relIndex (Subgroup.exponentResidual G n))
  let target : FiberedBurnsideAlgebra K G C :=
    (((Subgroup.exponentResidual G n).index * sf : ℕ) : K) •
      cyclicPrimitiveIdempotent K G n ⊤ ⟨g, Subgroup.mem_top g⟩
  have hev_eq :
      cyclicDualPairEquivDualSubcharacter G K n
        ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup G) n)
          ⟨g, Subgroup.mem_top g⟩⟩ =
      ⟨⊤, evalTopHom K G n g⟩ := by
    refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
    have hψ_eq : ψ' = ψ.comp (Subgroup.inclusion le_rfl) :=
      MonoidHom.ext fun ⟨x, hx⟩ ↦ (hψ x hx hx).symm
    subst hψ_eq
    rfl
  have htarget_eq :
      target = (sf : K) • (((Subgroup.exponentResidual G n).index : K) •
        primitiveIdempotent K G C ⟨⊤, evalTopHom K G n g⟩) := by
    dsimp only [target]
    rw [cyclicPrimitiveIdempotent_def, hev_eq, Nat.cast_mul,
      mul_comm ((Subgroup.exponentResidual G n).index : K), mul_smul]
  have hmark_target :
      markAlgHom K G C target = (sf : K) • ghostIntegralTopIdempotent K G n g := by
    rw [htarget_eq, map_smul, markAlgHom_index_exponentResidual_smul_primitiveIdempotent_top n g]
  have hghost_mem : ∀ q : Subcharacter G C,
      ghostCoeff ((sf : K) • ghostIntegralTopIdempotent K G n g) q ∈ R₀ := fun q ↦ by
    rw [ghostCoeff_smul]
    exact R₀.mul_mem (natCast_mem R₀ sf)
      (ghostCoeff_ghostIntegralTopIdempotent_mem_integralClosure n g q)
  have hboltje :
      (sf : K) • ghostIntegralTopIdempotent K G n g ∈
        Set.range (fun a : integralBurnsideSubring R₀ G C ↦ markAlgHom K G C a.1) := by
    rw [boltje_integrality_iff R₀]
    dsimp only
    intro p
    let S_p := Finset.univ.filter (fun q : Subcharacter G C ↦
      ∃ (h : p.subgroup ≤ q.subgroup),
        q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom)
    have hsum_top :
        (∑ q ∈ S_p, ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
          ghostCoeff ((sf : K) • ghostIntegralTopIdempotent K G n g) q) =
        ∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((sf : K) • ghostIntegralTopIdempotent K G n g) q := by
      rw [← Finset.sum_filter_add_sum_filter_not S_p (fun q : Subcharacter G C ↦ q.subgroup = ⊤)]
      have hzero : (∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ ¬ q.subgroup = ⊤),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((sf : K) • ghostIntegralTopIdempotent K G n g) q) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hnot : q.subgroup ≠ ⊤ := (Finset.mem_filter.mp hq).2
        rw [ghostCoeff_smul, ghostCoeff_ghostIntegralTopIdempotent]
        simp [hnot]
      rw [hzero, add_zero]
    suffices hsum_top_mem :
        (∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((sf : K) • ghostIntegralTopIdempotent K G n g) q) ∈
          ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) by
      refine (congrArg
        (· ∈ ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K)) ?_).mpr hsum_top_mem
      rw [← hsum_top]
      exact Finset.sum_congr (by ext q; simp [S_p]) fun _ _ ↦ rfl
    by_cases hnorm : (⊤ : Subgroup G) ≤ p.stabilizer
    · by_cases hext : p.hom ∈ (MonoidHom.domRestrictHom p.subgroup C).range
      · let resTop : (G →* C) ≃* ((⊤ : Subgroup G) →* C) :=
          { toFun := fun lam ↦ lam.comp (⊤ : Subgroup G).subtype
            invFun := fun ψ ↦
              { toFun := fun x ↦ ψ ⟨x, Subgroup.mem_top x⟩
                map_one' := map_one ψ
                map_mul' := fun _ _ ↦ map_mul ψ ⟨_, _⟩ ⟨_, _⟩ }
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        let eFib : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom} ≃
            {q : Subcharacter G C // q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤)} :=
          { toFun := fun ⟨φ, hφ⟩ ↦
              ⟨⟨⊤, resTop φ⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨le_top, hnorm, MonoidHom.ext fun ⟨x, hx⟩ ↦
                  DFunLike.congr_fun hφ ⟨x, hx⟩⟩⟩, rfl⟩⟩
            invFun := fun ⟨q, hq⟩ ↦
              have hq1 := Finset.mem_filter.mp hq
              have htop_q : q.subgroup = ⊤ := hq1.2
              ⟨{ toFun := fun x ↦ q.hom ⟨x, htop_q ▸ Subgroup.mem_top x⟩
                 map_one' := map_one q.hom
                 map_mul' := fun _ _ ↦ map_mul q.hom ⟨_, _⟩ ⟨_, _⟩ }, by
                obtain ⟨h_le, _, hcomp⟩ := (Finset.mem_filter.mp hq1.1).2
                exact MonoidHom.ext fun ⟨x, hx⟩ ↦
                  (congrArg q.hom (Subtype.ext rfl)).trans
                    (DFunLike.congr_fun hcomp ⟨x, hx⟩)⟩
            left_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
            right_inv := fun ⟨q, hq⟩ ↦ by
              have htop_q : q.subgroup = ⊤ := (Finset.mem_filter.mp hq).2
              apply Subtype.ext
              refine Subcharacter.ext htop_q.symm fun x hx1 hx2 ↦ by
                have : (⟨x, hx2⟩ : q.subgroup) = ⟨x, htop_q ▸ Subgroup.mem_top x⟩ :=
                  Subtype.ext rfl
                rw [this]
                rfl }
        have hfin_fib : Finite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom} :=
          Finite.of_equiv _ eFib.symm
        let _ := Fintype.ofFinite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom}
        have hsum_fib :
            (∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
              ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
                ghostCoeff ((sf : K) • ghostIntegralTopIdempotent K G n g) q) =
            ((IncidenceAlgebra.mu ℤ p.subgroup ⊤ : ℤ) : K) * (sf : K) *
              ∑ φ : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom},
                (((φ.1 g : C) : Kˣ) : K)⁻¹ := by
          rw [← Finset.sum_coe_sort (S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤)),
            Finset.mul_sum]
          refine Fintype.sum_equiv eFib.symm _ _ fun q ↦ ?_
          have htop_q : q.1.subgroup = ⊤ := (Finset.mem_filter.mp q.2).2
          rw [ghostCoeff_smul, ghostCoeff_ghostIntegralTopIdempotent]
          simp only [htop_q, ↓reduceDIte]
          exact (mul_assoc _ _ _).symm
        rw [hsum_fib]
        have hext_inv : p.hom⁻¹ ∈ (MonoidHom.domRestrictHom p.subgroup C).range := by
          obtain ⟨φ₀, hφ₀⟩ := hext
          refine ⟨φ₀⁻¹, MonoidHom.ext fun x ↦ ?_⟩
          change (φ₀ (p.subgroup.subtype x))⁻¹ = (p.hom x)⁻¹
          exact congrArg Inv.inv (DFunLike.congr_fun hφ₀ x)
        let eInv : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom} ≃
            {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹} :=
          { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, MonoidHom.ext fun x ↦ by
              change (φ (p.subgroup.subtype x))⁻¹ = (p.hom x)⁻¹
              exact congrArg Inv.inv (DFunLike.congr_fun hφ x)⟩
            invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, MonoidHom.ext fun x ↦ by
              change (φ (p.subgroup.subtype x))⁻¹ = p.hom x
              have hx : φ (p.subgroup.subtype x) = (p.hom x)⁻¹ := DFunLike.congr_fun hφ x
              rw [hx, inv_inv]⟩
            left_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (inv_inv φ)
            right_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (inv_inv φ) }
        have hfin_inv : Finite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹} :=
          Finite.of_equiv _ eInv
        let _ := Fintype.ofFinite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹}
        have hsum_inv :
            (∑ φ : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom},
              (((φ.1 g : C) : Kˣ) : K)⁻¹) =
            ∑ φ : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹},
              ((φ.1 g : Kˣ) : K) := by
          refine Fintype.sum_equiv eInv _ _ fun ⟨φ, hφ⟩ ↦ ?_
          change (((φ g : C) : Kˣ) : K)⁻¹ = (((φ⁻¹ g : C) : Kˣ) : K)
          rw [MonoidHom.inv_apply, Subgroup.coe_inv, Units.val_inv_eq_inv_val]
        rw [hsum_inv, mullerLemma_part3 p.subgroup n hext_inv g]
        have hstab_eq : p.stabilizer = ⊤ := eq_top_iff.mpr hnorm
        have hnorm_top : Subgroup.normalizer (p.subgroup : Set G) = ⊤ :=
          eq_top_iff.mpr (hstab_eq ▸ Subcharacter.stabilizer_le_normalizer p)
        have hrel_eq : p.subgroup.relIndex p.stabilizer =
            p.subgroup.relIndex (Subgroup.normalizer (p.subgroup : Set G)) := by
          rw [hstab_eq, hnorm_top]
        have hdvd_hio := hawkesIsaacsOzaydin_thm45 p.subgroup
        have hdvd_sup := radical_sup_commutator_dvd_mul p.subgroup n
        have hdvd_prod :
            (p.subgroup.relIndex p.stabilizer : ℤ) ∣
              IncidenceAlgebra.mu ℤ p.subgroup ⊤ *
                (((p.subgroup ⊔ Subgroup.exponentResidual G n).index : ℤ) * (sf : ℤ)) := by
          rw [hrel_eq]
          dsimp only [sf]
          exact hdvd_hio.trans (mul_dvd_mul_left _ hdvd_sup)
        obtain ⟨k, hk⟩ := hdvd_prod
        split_ifs with hg_sup
        · refine ⟨(k : K) * (((mullerExtension p.subgroup n hext_inv ⟨g, hg_sup⟩ : C) : Kˣ) : K),
            R₀.mul_mem (intCast_mem R₀ k) ?_, ?_⟩
          · let u : C := mullerExtension p.subgroup n hext_inv ⟨g, hg_sup⟩
            have hu_pow : (u : Kˣ) ^ n = 1 := Subgroup.mem_nTorsion_iff.mp u.2
            have huK_pow : (((u : Kˣ) : K)) ^ n = 1 := by
              rw [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
            exact IsIntegral.of_pow (NeZero.pos n) (huK_pow ▸ isIntegral_one)
          · dsimp only
            have hkK :
                ((IncidenceAlgebra.mu ℤ p.subgroup ⊤ : ℤ) : K) *
                  (((p.subgroup ⊔ Subgroup.exponentResidual G n).index : ℤ) * (sf : ℤ)) =
                (p.subgroup.relIndex p.stabilizer : K) * (k : K) := by
              exact_mod_cast hk
            symm
            calc ((IncidenceAlgebra.mu ℤ p.subgroup ⊤ : ℤ) : K) * (sf : K) *
                  (((p.subgroup ⊔ Subgroup.exponentResidual G n).index : K) *
                    (((mullerExtension p.subgroup n hext_inv ⟨g, hg_sup⟩ : C) : Kˣ) : K))
                = (((IncidenceAlgebra.mu ℤ p.subgroup ⊤ : ℤ) : K) *
                    (((p.subgroup ⊔ Subgroup.exponentResidual G n).index : ℤ) * (sf : ℤ))) *
                  (((mullerExtension p.subgroup n hext_inv ⟨g, hg_sup⟩ : C) : Kˣ) : K) := by
                    simp only [Int.cast_natCast]; ring
              _ = ((p.subgroup.relIndex p.stabilizer : K) * (k : K)) *
                  (((mullerExtension p.subgroup n hext_inv ⟨g, hg_sup⟩ : C) : Kˣ) : K) := by
                    rw [hkK]
              _ = (p.subgroup.relIndex p.stabilizer : K) *
                  ((k : K) *
                    (((mullerExtension p.subgroup n hext_inv ⟨g, hg_sup⟩ : C) : Kˣ) : K)) := by
                    ring
        · simp only [mul_zero]
          exact ⟨0, R₀.zero_mem, by simp⟩
      · have hemp : S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq htop_q
          obtain ⟨h_le, _, hcomp⟩ := (Finset.mem_filter.mp hq).2
          apply hext
          refine ⟨{ toFun := fun x ↦ q.hom ⟨x, htop_q ▸ Subgroup.mem_top x⟩
                    map_one' := map_one q.hom
                    map_mul' := fun _ _ ↦ map_mul q.hom ⟨_, _⟩ ⟨_, _⟩ },
            MonoidHom.ext fun ⟨x, hx⟩ ↦
              (congrArg q.hom (Subtype.ext rfl)).trans (DFunLike.congr_fun hcomp ⟨x, hx⟩)⟩
        rw [hemp, Finset.sum_empty]
        exact ⟨0, R₀.zero_mem, by simp⟩
    · have hemp : S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq htop_q
        obtain ⟨_, hq_le, _⟩ := (Finset.mem_filter.mp hq).2
        exact hnorm (htop_q ▸ hq_le)
      rw [hemp, Finset.sum_empty]
      exact ⟨0, R₀.zero_mem, by simp⟩
  obtain ⟨a, ha_eq⟩ := hboltje
  have htarget_a : target = a.1 := markAlgHom_injective (hmark_target.trans ha_eq.symm)
  change target ∈ _
  rw [htarget_a]
  exact a.2

/-- **Proposition 5.5 (`\thlabel{GRProp2}`, general case)**: for every $(H, h H^{[n]}) \in
\mathcal{D}_G^{C_n}$,
$$[N_G(H, h H^{[n]}) : H^{[n]}] [H^{[n]} : H']_0 \, e^{G,n}_{H,h} \in B_{\mathcal{O}}^{C_n}(G).$$ -/
theorem index_mul_radical_smul_cyclicPrimitiveIdempotent_mem (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    ((((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
        radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) : ℕ) : K) •
      cyclicPrimitiveIdempotent K G n H h ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring G ↥(Subgroup.nTorsion Kˣ n) := by
  let _ : Finite H := Subtype.finite
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let R₀ := (integralClosure ℤ K).toSubring
  have hmemH := index_exponentResidual_mul_radical_smul_top_mem K H n h
  have hind_mem : ∀ y : FiberedBurnsideAlgebra K H ↥(Subgroup.nTorsion Kˣ n),
      y ∈ integralBurnsideSubring R₀ H ↥(Subgroup.nTorsion Kˣ n) →
      indAlgMap K H y ∈ integralBurnsideSubring R₀ G ↥(Subgroup.nTorsion Kˣ n) := by
    intro y hy
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis y, map_sum]
    refine sum_mem fun o _ ↦ ?_
    rw [map_smul]
    induction o using SubcharacterOrbit.ind with | h q =>
    rw [indAlgMap_basis]
    exact smul_mem_integralBurnsideSubring (hy _) (basis_mem_integralBurnsideSubring R₀ _)
  have hindH := hind_mem _ hmemH
  rw [map_smul, indAlgMap_cyclicPrimitiveIdempotent K G n H h, smul_smul] at hindH
  have hrel_mul :
      (Subgroup.exponentResidual H n).index * H.relIndex p.stabilizer =
        ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer :=
    (relIndex_map_exponentResidual n H h).1
  have hnat_eq :
      (Subgroup.exponentResidual H n).index *
        radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) *
        H.relIndex p.stabilizer =
      ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
        radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) := by
    calc (Subgroup.exponentResidual H n).index *
          radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) *
          H.relIndex p.stabilizer
        = ((Subgroup.exponentResidual H n).index * H.relIndex p.stabilizer) *
            radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) := by
          ring
      _ = ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
            radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) := by
          rw [hrel_mul]
  have hcast_eq :
      ((((Subgroup.exponentResidual H n).index *
          radical ((_root_.commutator H).relIndex
            (Subgroup.exponentResidual H n)) : ℕ) : K) *
        (H.relIndex p.stabilizer : K)) =
      ((((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
          radical ((_root_.commutator H).relIndex
            (Subgroup.exponentResidual H n)) : ℕ) : K) := by
    exact_mod_cast hnat_eq
  rwa [hcast_eq] at hindH

/-- **Proposition 5.5 (`\thlabel{GRProp2}`, divisibility form)**:
$c^{G,n}_{H,h} \mid [N_G(H, h H^{[n]}) : H^{[n]}] [H^{[n]} : H']_0$. -/
theorem cyclicConductor_dvd_index_mul_radical (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    cyclicConductor K G n H h ∣
      ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
        radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) := by
  have hmem := index_mul_radical_smul_cyclicPrimitiveIdempotent_mem K G n H h
  dsimp only at hmem ⊢
  exact Int.natCast_dvd_natCast.mp
    (cyclicConductor_dvd_of_smul_mem K G n H h (by simpa only [Int.cast_natCast] using hmem))

end Proposition55

/-! ### 3. Proposition 5.6 (`\thlabel{GRProp1}`): Lower Divisibility -/

section Proposition56

/-- The coefficient of $[H, 1]_G$ in $e^{G,n}_{H,h}$ is
$[N_G(H, h H^{[n]}) : H^{[n]}]^{-1}$ (`\S 5`, line 580). -/
lemma coeff_cyclicPrimitiveIdempotent_trivial (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    (cyclicPrimitiveIdempotent K G n H h).coeff (SubcharacterOrbit.mk ⟨H, 1⟩) =
      ((((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer : ℕ) : K)⁻¹ := by
  classical
  let _ : Finite H := Subtype.finite
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite (H →* ↥(Subgroup.nTorsion Kˣ n)) :=
    Finite.of_injective (DFunLike.coe : (H →* ↥(Subgroup.nTorsion Kˣ n)) → _)
      DFunLike.coe_injective
  let _ := Fintype.ofFinite (H →* ↥(Subgroup.nTorsion Kˣ n))
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  rw [cyclicPrimitiveIdempotent_eq_sum]
  dsimp only
  rw [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_sum]
  have hsumL :
      (∑ L ∈ (Finset.Iic H).attach,
        (∑ φ : H →* ↥(Subgroup.nTorsion Kˣ n),
          ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H *
            (((φ h : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ)⁻¹ : K)) •
              FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
                ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩)).coeff
          (SubcharacterOrbit.mk ⟨H, 1⟩)) =
      (Nat.card H : K) := by
    rw [Finset.sum_eq_single ⟨H, Finset.mem_Iic.mpr le_rfl⟩]
    · rw [FiberedBurnsideAlgebra.coeff_sum, Finset.sum_eq_single (1 : H →* _)]
      · rw [FiberedBurnsideAlgebra.coeff_smul]
        have horb1 : SubcharacterOrbit.mk
            (⟨H, (1 : H →* ↥(Subgroup.nTorsion Kˣ n)).comp (Subgroup.inclusion le_rfl)⟩ :
              Subcharacter G ↥(Subgroup.nTorsion Kˣ n)) =
            SubcharacterOrbit.mk ⟨H, 1⟩ :=
          congrArg SubcharacterOrbit.mk (Subcharacter.ext rfl fun _ _ _ ↦ rfl)
        rw [horb1, FiberedBurnsideAlgebra.coeff_basis_self, IncidenceAlgebra.mu_self]
        simp
      · intro φ _ hφ1
        rw [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_basis_of_ne, mul_zero]
        intro horb
        obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp horb
        apply hφ1
        refine MonoidHom.ext fun x ↦ ?_
        have hsub : MulAut.conj g • H = H := congrArg Subcharacter.subgroup hg
        have hy_mem : g * (x : G) * g⁻¹ ∈ (g • (⟨H, φ.comp (Subgroup.inclusion le_rfl)⟩ :
            Subcharacter G ↥(Subgroup.nTorsion Kˣ n))).subgroup :=
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])
        have hy_mem' : g * (x : G) * g⁻¹ ∈ H :=
          (SetLike.ext_iff.mp hsub (g * (x : G) * g⁻¹)).mp hy_mem
        have happ2 := (Subcharacter.eq_iff.mp hg).2 (g * (x : G) * g⁻¹) hy_mem hy_mem'
        change φ ⟨g⁻¹ * (g * (x : G) * g⁻¹) * g, _⟩ = (1 : ↥(Subgroup.nTorsion Kˣ n)) at happ2
        exact (congrArg φ (Subtype.ext (by group))).symm.trans happ2
      · intro h1; exact absurd (Finset.mem_univ _) h1
    · intro L _ hLH
      rw [FiberedBurnsideAlgebra.coeff_sum]
      refine Finset.sum_eq_zero fun φ _ ↦ ?_
      rw [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_basis_of_ne, mul_zero]
      intro horb
      obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp horb
      have hsub : MulAut.conj g • L.1 = H := congrArg Subcharacter.subgroup hg
      have hcard : Nat.card L.1 = Nat.card H := Subgroup.IsConjugate.card_eq ⟨g, hsub⟩
      exact hLH (Subtype.ext (Subgroup.eq_of_le_of_card_ge (Finset.mem_Iic.mp L.2) hcard.ge))
    · intro hH; exact absurd (Finset.mem_attach _ _) hH
  rw [hsumL]
  have hnat_prod :
      Nat.card ↥(Subgroup.exponentResidual H n) *
        ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer =
      Nat.card p.stabilizer :=
    (relIndex_map_exponentResidual n H h).2
  have hH_ne : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hR_ne : (Nat.card ↥(Subgroup.exponentResidual H n) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hstab_ne : (Nat.card p.stabilizer : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcast_prod :
      (Nat.card ↥(Subgroup.exponentResidual H n) : K) *
        (((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer : K) =
      (Nat.card p.stabilizer : K) := by
    exact_mod_cast hnat_prod
  have hrel_ne :
      (((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer : K) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcast_prod
    exact hstab_ne hcast_prod.symm
  dsimp only [p] at hcast_prod hrel_ne
  rw [← hcast_prod]
  field_simp [hH_ne, hR_ne, hrel_ne]

private noncomputable def zmodUnitOfNeZero {p : ℕ} (hp : p.Prime) (a : ZMod p)
    (ha : a ≠ 0) : (ZMod p)ˣ :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha (by
    rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have ha_cop : a.val.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha_pos (ZMod.val_lt a))).symm
  have ha_unit : IsUnit a := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val p).mpr ha_cop
  ha_unit.unit

private lemma val_zmodUnitOfNeZero {p : ℕ} (hp : p.Prime) (a : ZMod p) (ha : a ≠ 0) :
    (zmodUnitOfNeZero hp a ha : ZMod p) = a :=
  IsUnit.unit_spec _

/-- For any finite group $H$ and prime $p \mid [H : H']$, the number of subgroups $K \le H$ of
index $p$ satisfies $\lvert \{K \le H \mid [H : K] = p\} \rvert \equiv 1 \pmod p$
(`\S 5`, line 587). -/
private lemma card_index_prime_subgroups_mod_eq_one {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ (_root_.commutator H).index) :
    Nat.card {K : Subgroup H // K.index = p} % p = 1 % p := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (Subgroup H)
  let _ : Fact p.Prime := ⟨hp⟩
  let S : Finset (Subgroup H) := Finset.univ.filter fun K : Subgroup H ↦ K.index = p
  have hS_card : Nat.card {K : Subgroup H // K.index = p} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hS_card, ← Finset.card_filter_add_card_filter_not (fun K : Subgroup H ↦ K.Normal)]
  have hnon_norm : (S.filter fun K : Subgroup H ↦ ¬ K.Normal).card % p = 0 := by
    let NonNorm := {K : Subgroup H // K ∈ S.filter fun K : Subgroup H ↦ ¬ K.Normal}
    let actH : H → NonNorm ≃ NonNorm := fun h ↦
      { toFun := fun ⟨K, hK⟩ ↦ ⟨MulAut.conj h • K, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hcard : Nat.card (MulAut.conj h • K : Subgroup H) = Nat.card K :=
              (Subgroup.IsConjugate.card_eq ⟨h, rfl⟩).symm
            have h1 := Subgroup.index_mul_card (MulAut.conj h • K : Subgroup H)
            have h2 := Subgroup.index_mul_card K
            rw [hcard, ← h2] at h1
            exact (Nat.mul_right_cancel Nat.card_pos h1).trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2⟩, fun hN ↦
            (Finset.mem_filter.mp hK).2 ⟨fun x hx y ↦ by
              have h1 : h * x * h⁻¹ ∈ MulAut.conj h • K :=
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hx)
              have h2 := hN.conj_mem _ h1 (h * y * h⁻¹)
              have h3 : h * (y * x * y⁻¹) * h⁻¹ ∈ MulAut.conj h • K := by
                convert h2 using 1; group
              simpa [mul_assoc] using
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h3⟩⟩⟩
        invFun := fun ⟨K, hK⟩ ↦ ⟨MulAut.conj h⁻¹ • K, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hcard : Nat.card (MulAut.conj h⁻¹ • K : Subgroup H) = Nat.card K :=
              (Subgroup.IsConjugate.card_eq ⟨h⁻¹, rfl⟩).symm
            have h1 := Subgroup.index_mul_card (MulAut.conj h⁻¹ • K : Subgroup H)
            have h2 := Subgroup.index_mul_card K
            rw [hcard, ← h2] at h1
            exact (Nat.mul_right_cancel Nat.card_pos h1).trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2⟩, fun hN ↦
            (Finset.mem_filter.mp hK).2 ⟨fun x hx y ↦ by
              have h1 : h⁻¹ * x * h ∈ MulAut.conj h⁻¹ • K :=
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hx)
              have h2 := hN.conj_mem _ h1 (h⁻¹ * y * h)
              have h3 : h⁻¹ * (y * x * y⁻¹) * h ∈ MulAut.conj h⁻¹ • K := by
                convert h2 using 1; group
              simpa [mul_assoc] using
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h3⟩⟩⟩
        left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul])
        right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]) }
    let _ : MulAction H NonNorm :=
      { smul := fun h K ↦ actH h K
        one_smul := fun ⟨K, _⟩ ↦ Subtype.ext (by
          change MulAut.conj (1 : H) • K = K
          simp)
        mul_smul := fun h₁ h₂ ⟨K, _⟩ ↦ Subtype.ext (by
          change MulAut.conj (h₁ * h₂) • K = MulAut.conj h₁ • (MulAut.conj h₂ • K)
          rw [map_mul, mul_smul]) }
    have horb_dvd : ∀ ω : MulAction.orbitRel.Quotient H NonNorm,
        p ∣ Nat.card {x : NonNorm // Quotient.mk (MulAction.orbitRel H NonNorm) x = ω} := by
      intro ω
      induction ω using Quotient.inductionOn with | h K =>
      have hstab_eq : MulAction.stabilizer H K = K.1 := by
        ext h
        rw [MulAction.mem_stabilizer_iff]
        have heq_iff : h • K = K ↔ MulAut.conj h • K.1 = K.1 :=
          ⟨fun h1 ↦ congrArg Subtype.val h1, fun h1 ↦ Subtype.ext h1⟩
        rw [heq_iff]
        have hK_idx : K.1.index = p := (Finset.mem_filter.mp (Finset.mem_filter.mp K.2).1).2
        have hK_notN : ¬ K.1.Normal := (Finset.mem_filter.mp K.2).2
        have hnorm_lt : Subgroup.normalizer (K.1 : Set H) < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          exact hK_notN (Subgroup.normalizer_eq_top_iff.mp htop)
        have hnorm_eq_K : Subgroup.normalizer (K.1 : Set H) = K.1 := by
          have hdvd_idx : (Subgroup.normalizer (K.1 : Set H)).index ∣ K.1.index :=
            Subgroup.index_dvd_of_le Subgroup.le_normalizer
          rw [hK_idx] at hdvd_idx
          rcases (Nat.dvd_prime hp).mp hdvd_idx with h1 | hp'
          · exact absurd (Subgroup.index_eq_one.mp h1) hnorm_lt.ne
          · have h1 := Subgroup.index_mul_card (Subgroup.normalizer (K.1 : Set H))
            have h2 := Subgroup.index_mul_card K.1
            rw [hp'] at h1
            rw [hK_idx] at h2
            have hcard_eq : Nat.card (Subgroup.normalizer (K.1 : Set H)) = Nat.card K.1 :=
              Nat.mul_left_cancel hp.pos (h1.trans h2.symm)
            exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer hcard_eq.le).symm
        have hmem_norm : MulAut.conj h • K.1 = K.1 ↔ h ∈ Subgroup.normalizer (K.1 : Set H) := by
          rw [Subgroup.mem_normalizer_iff]
          refine ⟨fun h1 x ↦ ?_, fun h1 ↦ ?_⟩
          · have hmem : h * x * h⁻¹ ∈ MulAut.conj h • K.1 ↔ x ∈ K.1 := by
              rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                MulAut.coe_inv, MulAut.conj_symm_apply]
              group
            rw [← hmem, h1]
          · ext x
            rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
              MulAut.coe_inv, MulAut.conj_symm_apply]
            have := h1 (h⁻¹ * x * h)
            simpa [mul_assoc] using this
        rw [hmem_norm, hnorm_eq_K]
      have horb_eq :
          Nat.card {x : NonNorm //
              Quotient.mk (MulAction.orbitRel H NonNorm) x = Quotient.mk _ K} =
            Nat.card (MulAction.orbit H K) := by
        let _ := Fintype.ofFinite NonNorm
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, MulAction.mem_orbit_iff.mpr
              (MulAction.orbitRel_apply.mp (Quotient.exact hx))⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, Quotient.sound
              (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mp hx))⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H K
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hstab_eq, ← horb_eq, ← Subgroup.index_mul_card K.1] at horb_stab
      have hcard_eq :
          Nat.card {x : NonNorm //
              Quotient.mk (MulAction.orbitRel H NonNorm) x = Quotient.mk _ K} = K.1.index :=
        Nat.mul_right_cancel Nat.card_pos horb_stab
      rw [hcard_eq]
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp K.2).1).2 ▸ dvd_rfl)
    have hsum_orbits :
        (S.filter fun K : Subgroup H ↦ ¬ K.Normal).card =
          ∑ ω : MulAction.orbitRel.Quotient H NonNorm,
            Nat.card {x : NonNorm // Quotient.mk (MulAction.orbitRel H NonNorm) x = ω} := by
      let _ : Fintype NonNorm := Finset.fintypeCoeSort _
      let _ : Fintype (MulAction.orbitRel.Quotient H NonNorm) := Fintype.ofFinite _
      rw [← Fintype.card_coe,
        ← Fintype.card_congr
          (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel H NonNorm))),
        Fintype.card_sigma]
      refine Finset.sum_congr (by ext ω; simp) fun ω _ ↦ (Nat.card_eq_fintype_card).symm
    rw [hsum_orbits]
    exact Nat.dvd_iff_mod_eq_zero.mp (Finset.dvd_sum fun ω _ ↦ horb_dvd ω)
  have hnorm_mod : (S.filter fun K : Subgroup H ↦ K.Normal).card % p = 1 % p := by
    let HomP := H →* Multiplicative (ZMod p)
    let _ : Finite HomP :=
      Finite.of_injective (DFunLike.coe : HomP → _) DFunLike.coe_injective
    let _ := Fintype.ofFinite HomP
    have hbij :
        (p - 1) * (S.filter fun K : Subgroup H ↦ K.Normal).card =
          Fintype.card HomP - 1 := by
      have hcard_non1 :
          Fintype.card {φ : HomP // φ ≠ 1} =
            (p - 1) * (S.filter fun K : Subgroup H ↦ K.Normal).card := by
        have hker_mem : ∀ φ : {φ : HomP // φ ≠ 1},
            φ.1.ker ∈ S.filter fun K : Subgroup H ↦ K.Normal := by
          intro ⟨φ, hφ1⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.normal_ker⟩
          have hrng_eq : φ.range = ⊤ := by
            have hdvd : Nat.card φ.range ∣ p := by
              have h1 := Subgroup.card_subgroup_dvd_card φ.range
              rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod p)),
                Fintype.card_multiplicative, ZMod.card] at h1
            rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
            · exfalso
              apply hφ1
              ext x
              have hmem : φ x ∈ φ.range := ⟨x, rfl⟩
              have hsub1 : φ.range = ⊥ := Subgroup.card_eq_one.mp h1
              rw [hsub1, Subgroup.mem_bot] at hmem
              exact hmem
            · refine Subgroup.eq_top_of_card_eq φ.range (hp'.trans ?_)
              rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
          have hcard_ker : Nat.card (H ⧸ φ.ker) = p := by
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrng_eq,
              Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
              Fintype.card_multiplicative, ZMod.card]
          exact hcard_ker
        have hfib_card : ∀ K : {K : Subgroup H // K ∈ S.filter fun K : Subgroup H ↦ K.Normal},
            Nat.card {φ : {φ : HomP // φ ≠ 1} // φ.1.ker = K.1} = p - 1 := by
          intro ⟨K, hK⟩
          let _ : K.Normal := (Finset.mem_filter.mp hK).2
          have hK_idx : K.index = p := (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2
          have hcard_HK : Nat.card (H ⧸ K) = p := hK_idx
          let _ := Fintype.ofFinite (H ⧸ K)
          let _ : IsCyclic (H ⧸ K) := isCyclic_of_prime_card (p := p) hcard_HK
          obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := H ⧸ K)
          let expOf : (H ⧸ K) → ℤ := fun q ↦
            Classical.choose (Subgroup.mem_zpowers_iff.mp (hg₀ q))
          have hexp_spec : ∀ q : H ⧸ K, g₀ ^ expOf q = q := fun q ↦
            Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hg₀ q))
          let eQuot : (H ⧸ K) ≃* Multiplicative (ZMod p) :=
            MulEquiv.ofBijective
              ({ toFun := fun q ↦ Multiplicative.ofAdd (expOf q : ZMod p)
                 map_one' := by
                   have h1 : g₀ ^ expOf 1 = 1 := hexp_spec 1
                   have hdvd : (p : ℤ) ∣ expOf 1 := by
                     rw [← hcard_HK, ← orderOf_eq_card_of_forall_mem_zpowers hg₀]
                     exact orderOf_dvd_iff_zpow_eq_one.mpr h1
                   have hz : (expOf 1 : ZMod p) = 0 :=
                     (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
                   simp [hz]
                 map_mul' := fun q₁ q₂ ↦ by
                   have ha : g₀ ^ expOf q₁ = q₁ := hexp_spec q₁
                   have hb : g₀ ^ expOf q₂ = q₂ := hexp_spec q₂
                   have hc : g₀ ^ expOf (q₁ * q₂) = q₁ * q₂ := hexp_spec (q₁ * q₂)
                   have hsub1 : g₀ ^ (expOf (q₁ * q₂) - (expOf q₁ + expOf q₂)) = 1 := by
                     rw [zpow_sub, zpow_add, hc, ha, hb]; exact mul_inv_cancel (q₁ * q₂)
                   have hdvd : (p : ℤ) ∣ expOf (q₁ * q₂) - (expOf q₁ + expOf q₂) := by
                     rw [← hcard_HK, ← orderOf_eq_card_of_forall_mem_zpowers hg₀]
                     exact orderOf_dvd_iff_zpow_eq_one.mpr hsub1
                   have hz : ((expOf (q₁ * q₂) - (expOf q₁ + expOf q₂) : ℤ) : ZMod p) = 0 :=
                     (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
                   rw [Int.cast_sub, Int.cast_add, sub_eq_zero] at hz
                   simp [hz, ofAdd_add] } : (H ⧸ K) →* Multiplicative (ZMod p))
              (by
                rw [Fintype.bijective_iff_injective_and_card]
                refine ⟨?_, ?_⟩
                · rw [injective_iff_map_eq_one]
                  intro q hq
                  have hz : (expOf q : ZMod p) = 0 := by
                    simpa using congrArg Multiplicative.toAdd hq
                  have hdvd : (p : ℤ) ∣ expOf q :=
                    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
                  have hord : (orderOf g₀ : ℤ) ∣ expOf q := by
                    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, hcard_HK]
                    exact hdvd
                  exact (hexp_spec q).symm.trans (orderOf_dvd_iff_zpow_eq_one.mp hord)
                · rw [← Nat.card_eq_fintype_card, hcard_HK, Fintype.card_multiplicative,
                    ZMod.card])
          let mulU (u : (ZMod p)ˣ) : Multiplicative (ZMod p) →* Multiplicative (ZMod p) :=
            { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd x)
              map_one' := by simp
              map_mul' := fun _ _ ↦ by simp [mul_add, ofAdd_add] }
          let _ : NeZero p := ⟨hp.ne_zero⟩
          let eUnit : (ZMod p)ˣ ≃ {φ : {φ : HomP // φ ≠ 1} // φ.1.ker = K} :=
            { toFun := fun u ↦
                let φ : HomP := ((mulU u).comp eQuot.toMonoidHom).comp (QuotientGroup.mk' K)
                ⟨⟨φ, fun h1 ↦ by
                  have hg0_1 := DFunLike.congr_fun h1 (Quotient.out g₀)
                  have hmk : QuotientGroup.mk' K (Quotient.out g₀) = g₀ :=
                    (QuotientGroup.mk'_apply K (Quotient.out g₀)).trans (Quotient.out_eq' g₀)
                  dsimp only [φ] at hg0_1
                  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hmk] at hg0_1
                  change mulU u (eQuot g₀) = 1 at hg0_1
                  have hmul0 : (u : ZMod p) * Multiplicative.toAdd (eQuot g₀) = 0 := by
                    have hadd := congrArg Multiplicative.toAdd hg0_1
                    dsimp only [mulU, MonoidHom.coe_mk, OneHom.coe_mk] at hadd
                    rw [toAdd_ofAdd, toAdd_one] at hadd
                    exact hadd
                  have heq0 : eQuot g₀ = 1 :=
                    Multiplicative.toAdd.injective ((Units.mul_right_eq_zero u).mp hmul0)
                  have hg0_eq1 : g₀ = 1 := eQuot.injective (heq0.trans (map_one eQuot).symm)
                  have hcard1 : Fintype.card (H ⧸ K) = 1 := by
                    rw [Fintype.card_eq_one_iff]
                    refine ⟨1, fun q ↦ ?_⟩
                    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ q)
                    rw [hg0_eq1, one_zpow]
                  rw [← Nat.card_eq_fintype_card, hcard_HK] at hcard1
                  exact hp.ne_one hcard1⟩, by
                  ext x
                  simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
                    MulEquiv.coe_toMonoidHom, mulU, MonoidHom.coe_mk, OneHom.coe_mk]
                  refine ⟨fun hx ↦ ?_, fun hx ↦ by
                    rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]; simp⟩
                  have hmul0 : (u : ZMod p) *
                      Multiplicative.toAdd (eQuot (QuotientGroup.mk x)) = 0 := by
                    simpa using congrArg Multiplicative.toAdd hx
                  have heq0 : eQuot (QuotientGroup.mk x) = 1 :=
                    Multiplicative.toAdd.injective ((Units.mul_right_eq_zero u).mp hmul0)
                  exact (QuotientGroup.eq_one_iff x).mp
                    (eQuot.injective (heq0.trans (map_one eQuot).symm))⟩
              invFun := fun ⟨⟨φ, hφ1⟩, hker⟩ ↦
                let hle : K ≤ φ.ker := hker ▸ le_rfl
                let ψ : (H ⧸ K) →* Multiplicative (ZMod p) := QuotientGroup.lift K φ hle
                let ψ' : Multiplicative (ZMod p) →* Multiplicative (ZMod p) :=
                  ψ.comp eQuot.symm.toMonoidHom
                let a : ZMod p := Multiplicative.toAdd (ψ' (Multiplicative.ofAdd 1))
                have ha_ne : a ≠ 0 := by
                  intro ha0
                  apply hφ1
                  ext x
                  have hx_ker : x ∈ φ.ker := by
                    rw [MonoidHom.mem_ker]
                    have h1 : ψ (QuotientGroup.mk x) = 1 := by
                      have heq : ψ (QuotientGroup.mk x) =
                          ψ' (eQuot (QuotientGroup.mk x)) := by
                        simp [ψ']
                      rw [heq]
                      set m := ZMod.val (Multiplicative.toAdd (eQuot (QuotientGroup.mk x)))
                      have hpow_m : eQuot (QuotientGroup.mk x) =
                          (Multiplicative.ofAdd (1 : ZMod p)) ^ m := by
                        apply Multiplicative.toAdd.injective
                        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                      rw [hpow_m, map_pow]
                      have h1_eq : ψ' (Multiplicative.ofAdd (1 : ZMod p)) = 1 :=
                        Multiplicative.toAdd.injective ha0
                      rw [h1_eq, one_pow]
                    exact (QuotientGroup.lift_mk K hle x).symm.trans h1
                  exact hx_ker
                zmodUnitOfNeZero hp a ha_ne
              left_inv := fun u ↦ Units.ext (by
                dsimp only
                rw [val_zmodUnitOfNeZero]
                set q : H ⧸ K := eQuot.symm (Multiplicative.ofAdd (1 : ZMod p))
                set x : H := Quotient.out q
                have hq_mk : (QuotientGroup.mk x : H ⧸ K) = q := Quotient.out_eq' q
                have harg : eQuot.symm.toMonoidHom (Multiplicative.ofAdd (1 : ZMod p)) =
                    QuotientGroup.mk x := hq_mk.symm
                rw [MonoidHom.comp_apply, harg, QuotientGroup.lift_mk]
                change Multiplicative.toAdd
                  ((((mulU u).comp eQuot.toMonoidHom).comp (QuotientGroup.mk' K)) x) = (u : ZMod p)
                rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
                  MulEquiv.coe_toMonoidHom, hq_mk, eQuot.apply_symm_apply]
                simp [mulU])
              right_inv := fun ⟨⟨φ, hφ1⟩, hker⟩ ↦ by
                apply Subtype.ext; apply Subtype.ext
                refine MonoidHom.ext fun x ↦ ?_
                let hle : K ≤ φ.ker := hker ▸ le_rfl
                let ψ : (H ⧸ K) →* Multiplicative (ZMod p) := QuotientGroup.lift K φ hle
                let ψ' : Multiplicative (ZMod p) →* Multiplicative (ZMod p) :=
                  ψ.comp eQuot.symm.toMonoidHom
                let a : ZMod p := Multiplicative.toAdd (ψ' (Multiplicative.ofAdd 1))
                change (((mulU (zmodUnitOfNeZero hp a _)).comp eQuot.toMonoidHom).comp
                  (QuotientGroup.mk' K)) x = φ x
                rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
                  MulEquiv.coe_toMonoidHom]
                apply Multiplicative.toAdd.injective
                change (zmodUnitOfNeZero hp a _ : ZMod p) *
                    Multiplicative.toAdd (eQuot (QuotientGroup.mk x)) =
                  Multiplicative.toAdd (φ x)
                rw [val_zmodUnitOfNeZero]
                set m := ZMod.val (Multiplicative.toAdd (eQuot (QuotientGroup.mk x)))
                have hpow_m : eQuot (QuotientGroup.mk x) =
                    (Multiplicative.ofAdd (1 : ZMod p)) ^ m := by
                  apply Multiplicative.toAdd.injective
                  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
                have hx_mk : QuotientGroup.mk x =
                    (eQuot.symm (Multiplicative.ofAdd (1 : ZMod p))) ^ m := by
                  apply eQuot.injective
                  rw [hpow_m, map_pow, eQuot.apply_symm_apply]
                have hφ_eq : φ x = ψ (QuotientGroup.mk x) :=
                  (QuotientGroup.lift_mk K hle x).symm
                conv_rhs =>
                  rw [hφ_eq, hx_mk, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val,
                    mul_comm]
                rfl }
          rw [← Nat.card_congr eUnit, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
            Nat.totient_prime hp]
        let fKer : {φ : HomP // φ ≠ 1} →
            {K : Subgroup H // K ∈ S.filter fun K : Subgroup H ↦ K.Normal} :=
          fun φ ↦ ⟨φ.1.ker, hker_mem φ⟩
        have hfib_sum : ∀ K : {K : Subgroup H // K ∈ S.filter fun K : Subgroup H ↦ K.Normal},
            Fintype.card {φ : {φ : HomP // φ ≠ 1} // fKer φ = K} = p - 1 := fun K ↦ by
          rw [← Nat.card_eq_fintype_card]
          have heq_type : {φ : {φ : HomP // φ ≠ 1} // fKer φ = K} ≃
              {φ : {φ : HomP // φ ≠ 1} // φ.1.ker = K.1} :=
            { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, congrArg Subtype.val hφ⟩
              invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [Nat.card_congr heq_type, hfib_card K]
        rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv fKer), Fintype.card_sigma]
        simp_rw [hfib_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
          mul_comm]
      have hcard_all : Fintype.card HomP = Fintype.card {φ : HomP // φ ≠ 1} + 1 := by
        have huniq : Fintype.card {φ : HomP // φ = 1} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
        have hcomp := Fintype.card_subtype_compl (fun φ : HomP ↦ φ = 1)
        rw [huniq] at hcomp
        change Fintype.card {φ : HomP // φ ≠ 1} = Fintype.card HomP - 1 at hcomp
        rw [hcomp]
        exact (Nat.sub_add_cancel Fintype.card_pos).symm
      rw [hcard_all, hcard_non1, Nat.add_sub_cancel]
    have hcard_homP : p ∣ Fintype.card HomP := by
      let eAb : HomP ≃* (Group.Abelianization H →* Multiplicative (ZMod p)) :=
        { toFun := fun φ ↦ Group.Abelianization.lift φ
          invFun := fun ψ ↦ ψ.comp Group.Abelianization.of
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun ψ ↦ Group.Abelianization.hom_ext _ _ (by ext x; simp)
          map_mul' := fun f g ↦ Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun x ↦ by
            simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of,
              MonoidHom.mul_apply]
            change ((f : H →* Multiplicative (ZMod p)) * g) x = f x * g x
            exact MonoidHom.mul_apply f g x) }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eAb.toEquiv]
      let cAb : CommGroup (Group.Abelianization H) := inferInstance
      let _ : NeZero p := ⟨hp.ne_zero⟩
      have hcard_dual :=
        @MonoidHom.card_monoidHom_cyclic_eq_index_exponentResidual (Group.Abelianization H)
          cAb.toGroup _ p _ (Multiplicative (ZMod p)) _ _
          (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
      rw [hcard_dual]
      have hp_ab : p ∣ Nat.card (Group.Abelianization H) := hdvd
      by_contra hnot
      have hidx1 : (Subgroup.exponentResidual (Group.Abelianization H) p).index = 1 := by
        by_contra hne1
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
        rcases (Nat.dvd_prime hp).mp
            (Subgroup.prime_dvd_index_exponentResidual hq_prime hq_dvd) with rfl | rfl
        · exact absurd rfl hq_prime.ne_one
        · exact hnot hq_dvd
      have hres_top : Subgroup.exponentResidual (Group.Abelianization H) p = ⊤ :=
        Subgroup.index_eq_one.mp hidx1
      rw [Subgroup.exponentResidual_eq_range_powMonoidHom] at hres_top
      have hsurj_pow : Function.Surjective (powMonoidHom (α := Group.Abelianization H) p) := by
        intro x
        have hx : x ∈ (powMonoidHom (α := Group.Abelianization H) p).range := hres_top ▸ trivial
        exact hx
      have hinj_pow : Function.Injective (powMonoidHom (α := Group.Abelianization H) p) :=
        Finite.injective_iff_surjective.mpr hsurj_pow
      let _ := Fintype.ofFinite (Group.Abelianization H)
      have hp_fintype : p ∣ Fintype.card (Group.Abelianization H) :=
        (Nat.card_eq_fintype_card (α := Group.Abelianization H)) ▸ hp_ab
      obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hp_fintype
      have hqp1 : powMonoidHom (α := Group.Abelianization H) p q =
          powMonoidHom (α := Group.Abelianization H) p 1 := by
        simp only [powMonoidHom_apply, one_pow, ← hq_ord, pow_orderOf_eq_one]
      have hq1 : q = 1 := hinj_pow hqp1
      rw [hq1, orderOf_one] at hq_ord
      exact hp.ne_one hq_ord.symm
    obtain ⟨m, hm⟩ := hcard_homP
    have hbij_plus : (p - 1) * (S.filter fun K : Subgroup H ↦ K.Normal).card + 1 = p * m := by
      rw [hbij, ← hm]
      exact Nat.sub_add_cancel Fintype.card_pos
    have hmod_z :
        (((p - 1) * (S.filter fun K : Subgroup H ↦ K.Normal).card + 1 : ℕ) : ZMod p) =
          ((p * m : ℕ) : ZMod p) := congrArg Nat.cast hbij_plus
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, CharP.cast_eq_zero, zero_mul] at hmod_z
    rw [Nat.cast_sub hp.pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub, neg_one_mul] at hmod_z
    have hnorm_z : ((S.filter fun K : Subgroup H ↦ K.Normal).card : ZMod p) = 1 := by
      rw [neg_add_eq_zero] at hmod_z
      exact hmod_z
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff'] at hnorm_z
    exact hnorm_z
  rw [Nat.add_mod, hnorm_mod, hnon_norm, add_zero, Nat.mod_mod]

/-- **Proposition 5.6 (`\thlabel{GRProp1}`)**: when $n \mid \mathrm{exp}(G)$ with
$(n, \mathrm{exp}(G)/n) = 1$, for every $(H, h H^{[n]}) \in \mathcal{D}_G^{C_n}$,
$$[N_G(H, h H^{[n]}) : H^{[n]}] [H^{[n]} : H']_0 \mid c^{G,n}_{H,h}.$$ -/
theorem index_mul_radical_dvd_cyclicConductor (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (hn : n ∣ Monoid.exponent G)
    (hcop : n.Coprime (Monoid.exponent G / n)) (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
        radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) ∣
      cyclicConductor K G n H h := by
  classical
  let _ : Finite H := Subtype.finite
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let C := ↥(Subgroup.nTorsion Kˣ n)
  let _ : Finite C := Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite (H →* C) :=
    Finite.of_injective (DFunLike.coe : (H →* C) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (H →* C)
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let R₀ := (integralClosure ℤ K).toSubring
  let r : ℕ := ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer
  let c : ℕ := cyclicConductor K G n H h
  have hc_mem := cyclicConductor_smul_mem K G n H h
  have hcoeff_triv :
      ((c : K) • cyclicPrimitiveIdempotent K G n H h).coeff (SubcharacterOrbit.mk ⟨H, 1⟩) =
        (c : K) / (r : K) := by
    rw [FiberedBurnsideAlgebra.coeff_smul, coeff_cyclicPrimitiveIdempotent_trivial, div_eq_mul_inv]
  have hr_pos : 0 < r := by
    let _ : Finite p.stabilizer := Subtype.finite
    let _ : Finite (↥p.stabilizer ⧸
        ((Subgroup.exponentResidual H n).map H.subtype).subgroupOf p.stabilizer) :=
      Quotient.finite _
    exact Nat.card_pos
  have hr_dvd_c : r ∣ c := by
    have hmem_div : ((c : ℤ) : K) / (r : K) ∈ R₀ := by
      rw [Int.cast_natCast, ← hcoeff_triv]
      exact hc_mem _
    exact_mod_cast int_dvd_of_div_mem_integralClosure hr_pos hmem_div
  obtain ⟨s, hs⟩ := hr_dvd_c
  rw [show cyclicConductor K G n H h = r * s from hs]
  refine Nat.mul_dvd_mul_left r ?_
  let y : FiberedBurnsideAlgebra K G C := (r : K) • cyclicPrimitiveIdempotent K G n H h
  have hsy_mem : (s : K) • y ∈ integralBurnsideSubring R₀ G C := by
    have hcast : (s : K) • y = (c : K) • cyclicPrimitiveIdempotent K G n H h := by
      dsimp only [y]
      rw [smul_smul, ← Nat.cast_mul, mul_comm s r, ← hs]
    rwa [hcast]
  have hcop_H :
      ((Subgroup.exponentResidual H n).index).Coprime
        ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) :=
    Subgroup.coprime_index_exponentResidual_relIndex_commutator_of_le H hn hcop
  rw [Nat.radical_eq_prod_primeFactors]
  refine Finset.prod_primes_dvd s
    (fun q hq ↦ Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hq)) fun q hq ↦ ?_
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_rel : q ∣ (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) :=
    Nat.dvd_of_mem_primeFactors hq
  have hq_not_res : ¬ q ∣ (Subgroup.exponentResidual H n).index := fun hdiv ↦
    hq_prime.not_dvd_one (hcop_H ▸ Nat.dvd_gcd hdiv hq_dvd_rel)
  have hq_dvd_comm : q ∣ (_root_.commutator H).index := by
    have hmul := Subgroup.relIndex_mul_index (Subgroup.commutator_le_exponentResidual H n)
    rw [← hmul]
    exact dvd_mul_of_dvd_left hq_dvd_rel _
  let Sp := {L : Subgroup H // L.index = q}
  let _ := Fintype.ofFinite (Subgroup H)
  let _ := Fintype.ofFinite Sp
  have hSp_mod : Fintype.card Sp % q = 1 % q := by
    rw [← Nat.card_eq_fintype_card]
    exact card_index_prime_subgroups_mod_eq_one hq_prime hq_dvd_comm
  let orbRel : Setoid Sp :=
    ⟨fun L₁ L₂ ↦ SubcharacterOrbit.mk (⟨L₁.1.map H.subtype, 1⟩ : Subcharacter G C) =
        SubcharacterOrbit.mk ⟨L₂.1.map H.subtype, 1⟩,
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  have hnot_all_dvd : ¬ ∀ ω : Quotient orbRel,
      q ∣ Nat.card {L : Sp // Quotient.mk orbRel L = ω} := by
    intro hall
    have hsum_card :
        Fintype.card Sp = ∑ ω : Quotient orbRel,
          Nat.card {L : Sp // Quotient.mk orbRel L = ω} := by
      let _ : Fintype (Quotient orbRel) := Fintype.ofFinite _
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk orbRel)), Fintype.card_sigma]
      refine Finset.sum_congr (by ext ω; simp) fun ω _ ↦ (Nat.card_eq_fintype_card).symm
    have hq_dvd_Sp : q ∣ Fintype.card Sp := by
      rw [hsum_card]
      exact Finset.dvd_sum fun ω _ ↦ hall ω
    have hmod0 : Fintype.card Sp % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_dvd_Sp
    rw [hSp_mod, Nat.mod_eq_of_lt hq_prime.one_lt] at hmod0
    exact one_ne_zero hmod0
  push Not at hnot_all_dvd
  obtain ⟨ω₀, hω₀_not_dvd⟩ := hnot_all_dvd
  induction ω₀ using Quotient.inductionOn with | h K₀ =>
  let Cls : Finset (Subgroup H) :=
    Finset.univ.filter fun L : Subgroup H ↦
      L.index = q ∧
        SubcharacterOrbit.mk (⟨L.map H.subtype, 1⟩ : Subcharacter G C) =
          SubcharacterOrbit.mk ⟨K₀.1.map H.subtype, 1⟩
  have hCls_card :
      Nat.card {L : Sp // Quotient.mk orbRel L = Quotient.mk orbRel K₀} = Cls.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Cls]
    exact Fintype.card_congr
      ({ toFun := fun ⟨L, hL⟩ ↦ ⟨L.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.2,
           Quotient.exact hL⟩⟩
         invFun := fun ⟨L, hL⟩ ↦ ⟨⟨L, (Finset.mem_filter.mp hL).2.1⟩,
           Quotient.sound (Finset.mem_filter.mp hL).2.2⟩
         left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
         right_inv := fun ⟨_, _⟩ ↦ rfl } :
        {L : Sp // Quotient.mk orbRel L = Quotient.mk orbRel K₀} ≃ ↥Cls)
  rw [hCls_card] at hω₀_not_dvd
  let oK : SubcharacterOrbit G C := SubcharacterOrbit.mk ⟨K₀.1.map H.subtype, 1⟩
  have hres_inj_of_idx : ∀ {M : Subgroup H}, M.index = q →
      Function.Injective (fun φ : H →* C ↦ φ.comp M.subtype) := by
    intro M hM_idx φ₁ φ₂ hcomp
    have hsup_top : M ⊔ Subgroup.exponentResidual H n = ⊤ := by
      have hdvd1 : (M ⊔ Subgroup.exponentResidual H n).index ∣ M.index :=
        Subgroup.index_dvd_of_le le_sup_left
      have hdvd2 : (M ⊔ Subgroup.exponentResidual H n).index ∣
          (Subgroup.exponentResidual H n).index :=
        Subgroup.index_dvd_of_le le_sup_right
      rw [hM_idx] at hdvd1
      rcases (Nat.dvd_prime hq_prime).mp hdvd1 with h1 | hq'
      · exact Subgroup.index_eq_one.mp h1
      · exact absurd (hq' ▸ hdvd2) hq_not_res
    ext x
    have hx_mem : x ∈ M ⊔ Subgroup.exponentResidual H n := hsup_top ▸ Subgroup.mem_top x
    rcases (Subgroup.mem_sup_of_normal_right).mp hx_mem with ⟨m, hm, t, ht, rfl⟩
    have hm_eq : φ₁ m = φ₂ m := DFunLike.congr_fun hcomp ⟨m, hm⟩
    have ht1 : φ₁ t = 1 :=
      MonoidHom.mem_ker.mp ((Subgroup.exponentResidual_le_ker_iff φ₁).mpr
        (fun g ↦ Subtype.ext (Subgroup.mem_nTorsion_iff.mp (φ₁ g).2)) ht)
    have ht2 : φ₂ t = 1 :=
      MonoidHom.mem_ker.mp ((Subgroup.exponentResidual_le_ker_iff φ₂).mpr
        (fun g ↦ Subtype.ext (Subgroup.mem_nTorsion_iff.mp (φ₂ g).2)) ht)
    rw [map_mul, map_mul, hm_eq, ht1, ht2]
  have hcoeff_y : y.coeff oK = - ((Cls.card : K) / (q : K)) := by
    dsimp only [y]
    rw [cyclicPrimitiveIdempotent_eq_sum]
    dsimp only
    rw [smul_smul, FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_sum]
    have hpref :
        (r : K) * ((Nat.card ↥(Subgroup.exponentResidual H n) : K) /
            ((Nat.card p.stabilizer : K) * (Nat.card H : K))) =
          (Nat.card H : K)⁻¹ := by
      have hH_ne : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hnat_eq : r * Nat.card ↥(Subgroup.exponentResidual H n) = Nat.card p.stabilizer :=
        (mul_comm _ _).trans (relIndex_map_exponentResidual n H h).2
      have hcast_eq :
          (r : K) * (Nat.card ↥(Subgroup.exponentResidual H n) : K) =
            (Nat.card p.stabilizer : K) := by
        exact_mod_cast hnat_eq
      rw [mul_div_assoc', hcast_eq, div_mul_eq_div_div,
        div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_div]
    rw [hpref]
    have hsum_L :
        (∑ L ∈ (Finset.Iic H).attach,
          (∑ φ : H →* C,
            ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H *
              (((φ h : C) : Kˣ)⁻¹ : K)) •
                FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
                  ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩)).coeff oK) =
        ∑ M ∈ Cls, (- ((Nat.card H : K) / (q : K))) := by
      let eEmb : Subgroup H ↪ {L : Subgroup G // L ∈ Finset.Iic H} :=
        ⟨fun M ↦ ⟨M.map H.subtype, Finset.mem_Iic.mpr (Subgroup.map_subtype_le M)⟩,
          fun M₁ M₂ h ↦ by
            have h1 : M₁.map H.subtype = M₂.map H.subtype := congrArg Subtype.val h
            ext x
            have hx : (x : G) ∈ M₁.map H.subtype ↔ (x : G) ∈ M₂.map H.subtype := by rw [h1]
            simpa [Subgroup.mem_map] using hx⟩
      rw [← Finset.sum_subset (s₁ := Cls.map eEmb) (s₂ := (Finset.Iic H).attach)
        (fun _ _ ↦ Finset.mem_attach _ _)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        obtain ⟨hM_idx, hM_orb⟩ := (Finset.mem_filter.mp hM).2
        have hM_rel : (M.map H.subtype).relIndex H = q := by
          have hcard_map : Nat.card (M.map H.subtype) = Nat.card M :=
            Nat.card_congr (subgroupMapEquiv H.subtype H.subtype_injective M).symm.toEquiv
          have h1 := Subgroup.relIndex_mul_card (M.map H.subtype) H
          rw [inf_eq_left.mpr (Subgroup.map_subtype_le M)] at h1
          have h2 := Subgroup.index_mul_card M
          have hmul : (M.map H.subtype).relIndex H * Nat.card M = M.index * Nat.card M := by
            calc (M.map H.subtype).relIndex H * Nat.card M
                = (M.map H.subtype).relIndex H * Nat.card (M.map H.subtype) := by rw [hcard_map]
              _ = Nat.card H := h1
              _ = M.index * Nat.card M := h2.symm
          exact (Nat.mul_right_cancel Nat.card_pos hmul).trans hM_idx
        have hM_cov : M.map H.subtype ⋖ H :=
          Subgroup.covBy_of_relIndex_prime (Subgroup.map_subtype_le M) (hM_rel ▸ hq_prime)
        have hmu_M : IncidenceAlgebra.mu K (M.map H.subtype) H = -1 :=
          IncidenceAlgebra.mu_eq_neg_one_of_covBy hM_cov
        have hcard_M : (Nat.card (M.map H.subtype) : K) = (Nat.card H : K) / (q : K) := by
          have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
          have h1 : (M.map H.subtype).relIndex H * Nat.card (M.map H.subtype) = Nat.card H := by
            have h1' := Subgroup.relIndex_mul_card (M.map H.subtype) H
            rwa [inf_eq_left.mpr (Subgroup.map_subtype_le M)] at h1'
          rw [hM_rel] at h1
          have h1K : (q : K) * (Nat.card (M.map H.subtype) : K) = (Nat.card H : K) := by
            exact_mod_cast h1
          exact eq_div_of_mul_eq hq_ne
            ((mul_comm (Nat.card (M.map H.subtype) : K) (q : K)).trans h1K)
        rw [FiberedBurnsideAlgebra.coeff_sum, Finset.sum_eq_single (1 : H →* C)]
        · rw [FiberedBurnsideAlgebra.coeff_smul]
          have horb1 : SubcharacterOrbit.mk
              (⟨↑(eEmb M),
                (1 : H →* C).comp (Subgroup.inclusion (Finset.mem_Iic.mp (eEmb M).2))⟩ :
                  Subcharacter G C) = oK := by
            refine Eq.trans (congrArg SubcharacterOrbit.mk ?_) hM_orb
            exact Subcharacter.ext rfl fun _ _ _ ↦ rfl
          have hcoe_eEmb : (eEmb M : Subgroup G) = M.map H.subtype := rfl
          rw [horb1, FiberedBurnsideAlgebra.coeff_basis_self, hcoe_eEmb, hmu_M, hcard_M,
            MonoidHom.one_apply, Subgroup.coe_one, Units.val_one, inv_one]
          ring
        · intro φ _ hφ1
          rw [FiberedBurnsideAlgebra.coeff_smul,
            FiberedBurnsideAlgebra.coeff_basis_of_ne, mul_zero]
          intro horb
          obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp horb
          have horb_M : SubcharacterOrbit.mk
              (⟨M.map H.subtype,
                φ.comp (Subgroup.inclusion (Subgroup.map_subtype_le M))⟩ :
                  Subcharacter G C) =
              SubcharacterOrbit.mk ⟨M.map H.subtype, 1⟩ := horb.trans hM_orb.symm
          obtain ⟨g', hg'⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp horb_M
          apply hφ1
          apply hres_inj_of_idx hM_idx
          dsimp only
          refine MonoidHom.ext fun m ↦ ?_
          change φ (M.subtype m) = 1
          have hsub : MulAut.conj g' • (M.map H.subtype) = M.map H.subtype :=
            congrArg Subcharacter.subgroup hg'
          have hm_map : (m : G) ∈ M.map H.subtype := ⟨m, m.2, rfl⟩
          have hm_conj : g' * (m : G) * g'⁻¹ ∈ MulAut.conj g' • (M.map H.subtype) :=
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])
          have hm_conj' : g' * (m : G) * g'⁻¹ ∈ M.map H.subtype := hsub ▸ hm_conj
          have happ := (Subcharacter.eq_iff.mp hg').2 (g' * (m : G) * g'⁻¹) hm_conj hm_conj'
          change φ ⟨g'⁻¹ * (g' * (m : G) * g'⁻¹) * g', _⟩ = 1 at happ
          rw [← happ]
          congr 1
          exact Subtype.ext (by change (m : G) = _; group)
        · intro h1; exact absurd (Finset.mem_univ _) h1
      · intro L _ hL_not
        rw [FiberedBurnsideAlgebra.coeff_sum]
        refine Finset.sum_eq_zero fun φ _ ↦ ?_
        rw [FiberedBurnsideAlgebra.coeff_smul,
          FiberedBurnsideAlgebra.coeff_basis_of_ne, mul_zero]
        intro horb
        apply hL_not
        rw [Finset.mem_map]
        let M : Subgroup H := L.1.subgroupOf H
        have hM_map : M.map H.subtype = L.1 := by
          ext x
          simp only [M, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, (Finset.mem_Iic.mp L.2) hx⟩, hx, rfl⟩⟩
        have hM_card : Nat.card M = Nat.card K₀.1 := by
          obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp horb
          have hsub : MulAut.conj g • L.1 = K₀.1.map H.subtype :=
            congrArg Subcharacter.subgroup hg
          have hcardL : Nat.card L.1 = Nat.card (K₀.1.map H.subtype) := by
            rw [← hsub]; exact Subgroup.IsConjugate.card_eq ⟨g, rfl⟩
          have hcardM : Nat.card M = Nat.card L.1 := by
            rw [← hM_map]
            exact Nat.card_congr (subgroupMapEquiv H.subtype H.subtype_injective M).toEquiv
          have hcardK₀ : Nat.card K₀.1 = Nat.card (K₀.1.map H.subtype) :=
            Nat.card_congr (subgroupMapEquiv H.subtype H.subtype_injective K₀.1).toEquiv
          exact hcardM.trans (hcardL.trans hcardK₀.symm)
        have hM_idx : M.index = q := by
          have h1 := Subgroup.index_mul_card M
          have h2 := Subgroup.index_mul_card K₀.1
          rw [hM_card, ← h2, K₀.2] at h1
          exact Nat.mul_right_cancel Nat.card_pos h1
        obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp horb
        have horb_M : SubcharacterOrbit.mk (⟨M.map H.subtype, 1⟩ : Subcharacter G C) = oK := by
          rw [hM_map, SubcharacterOrbit.mk_eq_mk_iff]
          have hsub : MulAut.conj g • L.1 = K₀.1.map H.subtype :=
            congrArg Subcharacter.subgroup hg
          refine ⟨g, Subcharacter.ext hsub fun _ _ _ ↦ rfl⟩
        exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_idx, horb_M⟩, Subtype.ext hM_map⟩
    rw [hsum_L, Finset.sum_const, nsmul_eq_mul]
    have hH_ne : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    calc (Nat.card H : K)⁻¹ * ((Cls.card : K) * -((Nat.card H : K) / (q : K)))
        = - ((Cls.card : K) * ((Nat.card H : K)⁻¹ * (Nat.card H : K) / (q : K))) := by ring
      _ = - ((Cls.card : K) / (q : K)) := by rw [inv_mul_cancel₀ hH_ne, one_div]; ring
  have hmem_int : ((- ((s * Cls.card : ℕ) : ℤ) : ℤ) : K) / (q : K) ∈ R₀ := by
    have hcoeff_sy : ((s : K) • y).coeff oK =
        ((- ((s * Cls.card : ℕ) : ℤ) : ℤ) : K) / (q : K) := by
      rw [FiberedBurnsideAlgebra.coeff_smul, hcoeff_y]
      push_cast; ring
    rw [← hcoeff_sy]
    exact hsy_mem oK
  have hq_dvd_sc : (q : ℤ) ∣ -((s * Cls.card : ℕ) : ℤ) :=
    int_dvd_of_div_mem_integralClosure hq_prime.pos hmem_int
  have hq_dvd_nat : q ∣ s * Cls.card := by
    exact_mod_cast (dvd_neg.mp hq_dvd_sc)
  exact (hq_prime.dvd_mul.mp hq_dvd_nat).resolve_right hω₀_not_dvd

end Proposition56

end Papers.arxiv_2406_14513
