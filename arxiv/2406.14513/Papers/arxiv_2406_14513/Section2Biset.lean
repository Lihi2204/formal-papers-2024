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

public import Papers.arxiv_2406_14513.Section2Ring
public import PaperLib.RepresentationTheory.BurnsideRing.BifreeBiset
public import Mathlib.GroupTheory.Goursat

/-!
# Section 2 (Part 2): Biset Functoriality, Equation (1), and Basic Biset Operations

This module formalizes the second half of Section 2 of Benjamín García and Alberto G.
Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 195–225):

1. **Goursat subgroups and subgroup composition**: `leftKernel` ($k_1(E)$), `leftProj` ($p_1(E)$),
   `rightKernel` ($k_2(E)$), `rightProj` ($p_2(E)$), normality $k_i(E) \trianglelefteq p_i(E)$,
   Goursat's canonical isomorphisms `goursatLeftEquiv`, `goursatRightEquiv`, and `goursatEquiv`,
   subgroup composition `subgroupComp` ($T \star E$), associativity `subgroupComp_assoc`, and the
   right-free criterion $k_2(E) = \bot$ (`isRightFreeBiset_quotient_prod_iff`).
2. **$A$-free amalgamated biset product & Mackey orbit criterion**: `bisetTensorFiberedGSet`
   ($U \otimes_G X$), the right-freeness criterion $k_2(E \star {}^{(g,1)}\Gamma_\phi(K)) = \bot
   \iff k_2(E)^g \cap K \le \ker(\phi)$ (`rightKernel_subgroupComp_conj_graph_eq_bot_iff`), the
   induced subgroup `mackeySubgroup` ($L_g$), and the well-defined character `mackeyHom` ($\psi_g$).
3. **Equation (1) and biset functoriality**: `transitiveBisetAlgMap`, coset-representative
   independence, agreement with `bisetTensorFiberedGSet ((H × G) ⧸ E) (ofSubcharacter p)` over
   $\mathbb{Z}$ (`transitiveBisetAlgMap_int_basis`), and composition functoriality
   `transitiveBisetAlgMap_comp`.

## Source correspondence

- `main.tex` (`\S 2`, lines 195–211):
  - `leftKernel`, `leftProj`, `rightKernel`, `rightProj`, `goursatEquiv`, `subgroupComp`:
    lines 197–204.
  - `bisetTensorFiberedGSet`, `rightKernel_subgroupComp_conj_graph_eq_bot_iff`, `mackeySubgroup`,
    `mackeyHom`, `transitiveBisetAlgMap`: Equation (1), lines 205–211.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u u₁ u₂ u₃ v w₁ w₂

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Goursat Subgroups, Canonical Isomorphisms, and Subgroup Composition -/

section GoursatAndComp

variable {H : Type u₁} {G : Type u₂} {K : Type u₃} {L : Type*}
  [Group H] [Group G] [Group K] [Group L]

/-- The left Goursat kernel $k_1(E) = \{h \in H \mid (h, 1) \in E\} \le H$. -/
def leftKernel (E : Subgroup (H × G)) : Subgroup H := E.goursatFst

/-- The first coordinate projection $p_1(E) = \{h \in H \mid \exists g \in G,\, (h, g) \in E\}$. -/
def leftProj (E : Subgroup (H × G)) : Subgroup H := E.map (MonoidHom.fst H G)

/-- The right Goursat kernel $k_2(E) = \{g \in G \mid (1, g) \in E\} \le G$. -/
def rightKernel (E : Subgroup (H × G)) : Subgroup G := E.goursatSnd

/-- The second coordinate projection $p_2(E) = \{g \in G \mid \exists h \in H,\, (h, g) \in E\}$. -/
def rightProj (E : Subgroup (H × G)) : Subgroup G := E.map (MonoidHom.snd H G)

@[simp, grind =] lemma mem_leftKernel_iff (E : Subgroup (H × G)) (h : H) :
    h ∈ leftKernel E ↔ (h, (1 : G)) ∈ E := Subgroup.mem_goursatFst
@[simp, grind =] lemma mem_leftProj_iff (E : Subgroup (H × G)) (h : H) :
    h ∈ leftProj E ↔ ∃ g : G, (h, g) ∈ E := by simp [leftProj, Subgroup.mem_map]
@[simp, grind =] lemma mem_rightKernel_iff (E : Subgroup (H × G)) (g : G) :
    g ∈ rightKernel E ↔ ((1 : H), g) ∈ E := Subgroup.mem_goursatSnd
@[simp, grind =] lemma mem_rightProj_iff (E : Subgroup (H × G)) (g : G) :
    g ∈ rightProj E ↔ ∃ h : H, (h, g) ∈ E := by simp [rightProj, Subgroup.mem_map]
lemma leftKernel_le_leftProj (E : Subgroup (H × G)) : leftKernel E ≤ leftProj E :=
  fun h hh ↦ (mem_leftProj_iff E h).mpr ⟨1, (mem_leftKernel_iff E h).mp hh⟩
lemma rightKernel_le_rightProj (E : Subgroup (H × G)) : rightKernel E ≤ rightProj E :=
  fun g hg ↦ (mem_rightProj_iff E g).mpr ⟨1, (mem_rightKernel_iff E g).mp hg⟩

/-- Normality $k_1(E) \trianglelefteq p_1(E)$. -/
instance instNormalLeftKernelSubgroupOfLeftProj (E : Subgroup (H × G)) :
    ((leftKernel E).subgroupOf (leftProj E)).Normal where
  conj_mem n hn x := by
    obtain ⟨g, hxg⟩ := (mem_leftProj_iff E x.1).mp x.2
    rw [Subgroup.mem_subgroupOf, mem_leftKernel_iff] at hn ⊢
    simpa [mul_assoc] using E.mul_mem (E.mul_mem hxg hn) (E.inv_mem hxg)

/-- Normality $k_2(E) \trianglelefteq p_2(E)$. -/
instance instNormalRightKernelSubgroupOfRightProj (E : Subgroup (H × G)) :
    ((rightKernel E).subgroupOf (rightProj E)).Normal where
  conj_mem n hn x := by
    obtain ⟨h, hhx⟩ := (mem_rightProj_iff E x.1).mp x.2
    rw [Subgroup.mem_subgroupOf, mem_rightKernel_iff] at hn ⊢
    simpa [mul_assoc] using E.mul_mem (E.mul_mem hhx hn) (E.inv_mem hhx)

/-- Canonical projection $E \to^* p_1(E) / k_1(E)$. -/
def goursatLeftProjHom (E : Subgroup (H × G)) :
    E →* leftProj E ⧸ (leftKernel E).subgroupOf (leftProj E) :=
  (QuotientGroup.mk' ((leftKernel E).subgroupOf (leftProj E))).comp
    ((MonoidHom.fst H G).subgroupMap E)

lemma ker_goursatLeftProjHom (E : Subgroup (H × G)) :
    (goursatLeftProjHom E).ker = ((leftKernel E).prod (rightKernel E)).subgroupOf E := by
  ext ⟨⟨h, g⟩, hmem⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_prod, mem_leftKernel_iff,
    mem_rightKernel_iff]
  change (QuotientGroup.mk' ((leftKernel E).subgroupOf (leftProj E)))
    ⟨h, ⟨(h, g), hmem, rfl⟩⟩ = 1 ↔ (h, (1 : G)) ∈ E ∧ ((1 : H), g) ∈ E
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    mem_leftKernel_iff]
  exact ⟨fun hh1 ↦ ⟨hh1, by simpa using E.mul_mem (E.inv_mem hh1) hmem⟩, fun h ↦ h.1⟩

/-- Canonical projection $E \to^* p_2(E) / k_2(E)$. -/
def goursatRightProjHom (E : Subgroup (H × G)) :
    E →* rightProj E ⧸ (rightKernel E).subgroupOf (rightProj E) :=
  (QuotientGroup.mk' ((rightKernel E).subgroupOf (rightProj E))).comp
    ((MonoidHom.snd H G).subgroupMap E)

lemma ker_goursatRightProjHom (E : Subgroup (H × G)) :
    (goursatRightProjHom E).ker = ((leftKernel E).prod (rightKernel E)).subgroupOf E := by
  ext ⟨⟨h, g⟩, hmem⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_prod, mem_leftKernel_iff,
    mem_rightKernel_iff]
  change (QuotientGroup.mk' ((rightKernel E).subgroupOf (rightProj E)))
    ⟨g, ⟨(h, g), hmem, rfl⟩⟩ = 1 ↔ (h, (1 : G)) ∈ E ∧ ((1 : H), g) ∈ E
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    mem_rightKernel_iff]
  exact ⟨fun hg1 ↦ ⟨by simpa using E.mul_mem hmem (E.inv_mem hg1), hg1⟩, fun h ↦ h.2⟩

/-- Normality $k_1(E) \times k_2(E) \trianglelefteq E$. -/
instance instNormalKernelProdSubgroupOf (E : Subgroup (H × G)) :
    (((leftKernel E).prod (rightKernel E)).subgroupOf E).Normal :=
  ker_goursatLeftProjHom E ▸ (goursatLeftProjHom E).normal_ker

/-- Canonical isomorphism $E / (k_1(E) \times k_2(E)) \simeq^* p_1(E) / k_1(E)$. -/
noncomputable def goursatLeftEquiv (E : Subgroup (H × G)) :
    (E ⧸ ((leftKernel E).prod (rightKernel E)).subgroupOf E) ≃*
      (leftProj E ⧸ (leftKernel E).subgroupOf (leftProj E)) :=
  have hsurj : Function.Surjective (goursatLeftProjHom E) :=
    (QuotientGroup.mk'_surjective _).comp ((MonoidHom.fst H G).subgroupMap_surjective E)
  QuotientGroup.liftEquiv (((leftKernel E).prod (rightKernel E)).subgroupOf E)
    hsurj (ker_goursatLeftProjHom E).symm

/-- Canonical isomorphism $E / (k_1(E) \times k_2(E)) \simeq^* p_2(E) / k_2(E)$. -/
noncomputable def goursatRightEquiv (E : Subgroup (H × G)) :
    (E ⧸ ((leftKernel E).prod (rightKernel E)).subgroupOf E) ≃*
      (rightProj E ⧸ (rightKernel E).subgroupOf (rightProj E)) :=
  have hsurj : Function.Surjective (goursatRightProjHom E) :=
    (QuotientGroup.mk'_surjective _).comp ((MonoidHom.snd H G).subgroupMap_surjective E)
  QuotientGroup.liftEquiv (((leftKernel E).prod (rightKernel E)).subgroupOf E)
    hsurj (ker_goursatRightProjHom E).symm

/-- Goursat's canonical isomorphism $p_1(E) / k_1(E) \simeq^* p_2(E) / k_2(E)$. -/
noncomputable def goursatEquiv (E : Subgroup (H × G)) :
    (leftProj E ⧸ (leftKernel E).subgroupOf (leftProj E)) ≃*
      (rightProj E ⧸ (rightKernel E).subgroupOf (rightProj E)) :=
  (goursatLeftEquiv E).symm.trans (goursatRightEquiv E)

/-- Composition $T \star E = \{(k, g) \in K \times G \mid \exists h \in H,\, (k, h) \in T \wedge
(h, g) \in E\}$ of subgroups $T \le K \times H$ and $E \le H \times G$. -/
def subgroupComp (T : Subgroup (K × H)) (E : Subgroup (H × G)) : Subgroup (K × G) where
  carrier := {p : K × G | ∃ h : H, (p.1, h) ∈ T ∧ (h, p.2) ∈ E}
  one_mem' := ⟨1, T.one_mem, E.one_mem⟩
  mul_mem' := fun ⟨h₁, ht₁, he₁⟩ ⟨h₂, ht₂, he₂⟩ ↦
    ⟨h₁ * h₂, T.mul_mem ht₁ ht₂, E.mul_mem he₁ he₂⟩
  inv_mem' := fun ⟨h, ht, he⟩ ↦ ⟨h⁻¹, T.inv_mem ht, E.inv_mem he⟩

@[simp, grind =] lemma mem_subgroupComp_iff (T : Subgroup (K × H)) (E : Subgroup (H × G))
    (p : K × G) : p ∈ subgroupComp T E ↔ ∃ h : H, (p.1, h) ∈ T ∧ (h, p.2) ∈ E := Iff.rfl

/-- Associativity $(S \star T) \star E = S \star (T \star E)$ of subgroup composition. -/
theorem subgroupComp_assoc (S : Subgroup (L × K)) (T : Subgroup (K × H))
    (E : Subgroup (H × G)) :
    subgroupComp (subgroupComp S T) E = subgroupComp S (subgroupComp T E) := by
  ext ⟨l, g⟩
  simp only [mem_subgroupComp_iff]
  exact ⟨fun ⟨h, ⟨k, hlk, hkh⟩, hhg⟩ ↦ ⟨k, hlk, h, hkh, hhg⟩,
    fun ⟨k, hlk, h, hkh, hhg⟩ ↦ ⟨h, ⟨k, hlk, hkh⟩, hhg⟩⟩

namespace BisetAction

/-- Scoped left $H$-action on $(H \times G) / E$ given by $h \cdot (x, y) E = (h x, y) E$. -/
scoped instance instSMulLeftQuotientProd (E : Subgroup (H × G)) : SMul H ((H × G) ⧸ E) :=
  ⟨fun h q ↦ ((h, (1 : G)) : H × G) • q⟩

/-- Scoped left $H$-action instance on $(H \times G) / E$. -/
scoped instance instMulActionLeftQuotientProd (E : Subgroup (H × G)) :
    MulAction H ((H × G) ⧸ E) where
  one_smul q := by change (((1 : H), (1 : G)) : H × G) • q = q; rw [Prod.mk_one_one, one_smul]
  mul_smul h₁ h₂ q := by
    change ((h₁ * h₂, (1 : G)) : H × G) • q =
      ((h₁, (1 : G)) : H × G) • (((h₂, (1 : G)) : H × G) • q)
    rw [← mul_smul, Prod.mk_mul_mk, mul_one]

/-- Scoped right $G$-action on $(H \times G) / E$ given by $(x, y) E \cdot g = (x, g^{-1} y) E$. -/
scoped instance instSMulRightQuotientProd (E : Subgroup (H × G)) : SMul Gᵐᵒᵖ ((H × G) ⧸ E) :=
  ⟨fun g q ↦ (((1 : H), (MulOpposite.unop g)⁻¹) : H × G) • q⟩

/-- Scoped right $G$-action instance on $(H \times G) / E$. -/
scoped instance instMulActionRightQuotientProd (E : Subgroup (H × G)) :
    MulAction Gᵐᵒᵖ ((H × G) ⧸ E) where
  one_smul q := by
    change (((1 : H), (1 : G)⁻¹) : H × G) • q = q; rw [inv_one, Prod.mk_one_one, one_smul]
  mul_smul g₁ g₂ q := by
    change (((1 : H), (MulOpposite.unop (g₁ * g₂))⁻¹) : H × G) • q =
      (((1 : H), (MulOpposite.unop g₁)⁻¹) : H × G) •
        ((((1 : H), (MulOpposite.unop g₂)⁻¹) : H × G) • q)
    rw [← mul_smul, Prod.mk_mul_mk, one_mul, MulOpposite.unop_mul, mul_inv_rev]

/-- Scoped commutativity of left $H$-action and right $G$-action on $(H \times G) / E$. -/
scoped instance instSMulCommClassQuotientProd (E : Subgroup (H × G)) :
    SMulCommClass H Gᵐᵒᵖ ((H × G) ⧸ E) :=
  ⟨fun h g q ↦ by
    change ((h, (1 : G)) : H × G) • ((((1 : H), (MulOpposite.unop g)⁻¹) : H × G) • q) =
      (((1 : H), (MulOpposite.unop g)⁻¹) : H × G) • (((h, (1 : G)) : H × G) • q)
    simp only [← mul_smul, Prod.mk_mul_mk, one_mul, mul_one]⟩
end BisetAction

open scoped BisetAction

/-- Right-freeness criterion: the transitive $(H, G)$-biset $(H \times G) / E$ is right-free
under $G$ if and only if $k_2(E) = \bot$. -/
theorem isRightFreeBiset_quotient_prod_iff (E : Subgroup (H × G)) :
    MulAction.IsRightFreeBiset G ((H × G) ⧸ E) ↔ rightKernel E = ⊥ := by
  rw [MulAction.isRightFreeBiset_iff, eq_bot_iff]
  refine ⟨fun hR g hg ↦ ?_, fun hk g q hq ↦ ?_⟩
  · have hfix : MulOpposite.op g • (QuotientGroup.mk (1 : H × G) : (H × G) ⧸ E) =
        QuotientGroup.mk (1 : H × G) := by
      change (((((1 : H), g⁻¹) * (1 : H × G)) : H × G) : (H × G) ⧸ E) =
        ((1 : H × G) : (H × G) ⧸ E)
      rw [mul_one, QuotientGroup.eq]; simpa using (mem_rightKernel_iff E g).mp hg
    exact Subgroup.mem_bot.mpr (hR g _ hfix)
  · induction q using QuotientGroup.induction_on with | H x =>
    rcases x with ⟨h₀, g₀⟩
    change (((((1 : H), g⁻¹) * (h₀, g₀)) : H × G) : (H × G) ⧸ E) = ((h₀, g₀) : (H × G) ⧸ E) at hq
    rw [QuotientGroup.eq] at hq
    have hmem : g₀⁻¹ * g * g₀ ∈ rightKernel E := by
      rw [mem_rightKernel_iff]; simpa [mul_assoc] using hq
    have h1 : g₀⁻¹ * g * g₀ = 1 := Subgroup.mem_bot.mp (hk hmem)
    exact Subgroup.mem_bot.mpr (by simpa [mul_assoc] using congr_arg (fun z ↦ g₀ * z * g₀⁻¹) h1)
end GoursatAndComp

/-! ### 2. $A$-Free Part of $U \otimes_G X$ and Mackey Orbit Criterion -/
section BisetTensorAndMackey

namespace BisetAction

variable {G : Type u₂} {A : Type v} [Group G] [CommGroup A]

/-- Scoped left $G$-action on the carrier of an $A$-fibered $G$-set $X$. -/
scoped instance instMulActionLeftFiberedGSet (X : FiberedGSet G A) : MulAction G X.carrier where
  smul g x := ((g, (1 : A)) : G × A) • x
  one_smul x := by change ((1 : G × A)) • x = x; simp
  mul_smul g₁ g₂ x := by
    change ((g₁ * g₂, (1 : A)) : G × A) • x =
      ((g₁, (1 : A)) : G × A) • (((g₂, (1 : A)) : G × A) • x)
    rw [← mul_smul, Prod.mk_mul_mk, mul_one]

/-- Scoped right $A$-action on the carrier of an $A$-fibered $G$-set $X$. -/
scoped instance instMulActionRightFiberedGSet (X : FiberedGSet G A) :
    MulAction Aᵐᵒᵖ X.carrier where
  smul a x := (((1 : G), (MulOpposite.unop a)⁻¹) : G × A) • x
  one_smul x := by
    change (((1 : G), (1 : A)⁻¹) : G × A) • x = x; rw [inv_one, Prod.mk_one_one, one_smul]
  mul_smul a₁ a₂ x := by
    change (((1 : G), (MulOpposite.unop (a₁ * a₂))⁻¹) : G × A) • x =
      (((1 : G), (MulOpposite.unop a₁)⁻¹) : G × A) •
        ((((1 : G), (MulOpposite.unop a₂)⁻¹) : G × A) • x)
    rw [← mul_smul, Prod.mk_mul_mk, one_mul, MulOpposite.unop_mul, mul_inv_rev]

/-- Scoped commutativity of left $G$-action and right $A$-action on `X.carrier`. -/
scoped instance instSMulCommClassFiberedGSet (X : FiberedGSet G A) :
    SMulCommClass G Aᵐᵒᵖ X.carrier :=
  ⟨fun g a x ↦ by
    change ((g, (1 : A)) : G × A) • ((((1 : G), (MulOpposite.unop a)⁻¹) : G × A) • x) =
      (((1 : G), (MulOpposite.unop a)⁻¹) : G × A) • (((g, (1 : A)) : G × A) • x)
    simp only [← mul_smul, Prod.mk_mul_mk, one_mul, mul_one]⟩
end BisetAction

open scoped BisetAction
section AmalgamatedAFree

variable {H : Type u₁} {G : Type u₂} {A : Type v} [Group H] [Group G] [CommGroup A]
  {U : Type w₁} [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U]

omit [Group H] [MulAction H U] [SMulCommClass H Gᵐᵒᵖ U] in
variable (U) in
/-- The $A$-free $(H \times A)$-stable subtype of `MulAction.AmalgamatedBiset G U X.carrier`. -/
def AFreeBisetSubtype (X : FiberedGSet.{u₂, v, w₂} G A) :
    Type (max w₁ w₂) :=
  {z : MulAction.AmalgamatedBiset G U X.carrier //
    ∀ a : A, MulOpposite.op a • z = z → a = 1}

lemma bisetProdSMul_preserves_aFree {X : FiberedGSet.{u₂, v, w₂} G A}
    (ha : H × A) {z : MulAction.AmalgamatedBiset G U X.carrier}
    (hz : ∀ a : A, MulOpposite.op a • z = z → a = 1) :
    ∀ a : A, MulOpposite.op a • MulAction.bisetProdSMul ha z =
      MulAction.bisetProdSMul ha z → a = 1 := by
  intro a hfix
  rcases ha with ⟨h, b⟩
  rw [MulAction.bisetProdSMul_apply, ← smul_comm, ← mul_smul, ← MulOpposite.op_mul,
    mul_comm b⁻¹ a, MulOpposite.op_mul, mul_smul, smul_comm] at hfix
  have h1 := congr_arg (fun w ↦ MulOpposite.op b • (h⁻¹ • w)) hfix
  simp only [inv_smul_smul] at h1
  rw [← smul_comm h⁻¹ (MulOpposite.op b), ← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel,
    MulOpposite.op_one, one_smul, inv_smul_smul, ← mul_smul, ← MulOpposite.op_mul,
    inv_mul_cancel, MulOpposite.op_one, one_smul] at h1
  exact hz a h1

variable (H U) in
/-- Left $(H \times A)$-action on `AFreeBisetSubtype U X`. -/
instance instMulActionAFreeBisetSubtype (X : FiberedGSet.{u₂, v, w₂} G A) :
    MulAction (H × A) (AFreeBisetSubtype U X) where
  smul ha z := ⟨MulAction.bisetProdSMul ha z.1, bisetProdSMul_preserves_aFree ha z.2⟩
  one_smul z := Subtype.ext (MulAction.bisetProdSMul_one z.1)
  mul_smul ha₁ ha₂ z := Subtype.ext (MulAction.bisetProdSMul_mul ha₁ ha₂ z.1)

variable (U) in
/-- The $A$-fibered $H$-set $U \otimes_G X$ obtained as the $A$-free $(H \times A)$-stable
part of the amalgamated biset product $U \times_G X$. -/
noncomputable def bisetTensorFiberedGSet [Finite U] (X : FiberedGSet.{u₂, v, w₂} G A) :
    FiberedGSet.{u₁, v, max w₁ w₂} H A where
  carrier := AFreeBisetSubtype U X
  action := instMulActionAFreeBisetSubtype H U X
  finiteOrbits := by
    let _ : MulAction (H × A) (MulAction.AmalgamatedBiset G U X.carrier) :=
      { smul := MulAction.bisetProdSMul, one_smul := MulAction.bisetProdSMul_one,
        mul_smul := MulAction.bisetProdSMul_mul }
    let ι : MulAction.orbitRel.Quotient (H × A) (AFreeBisetSubtype U X) →
        MulAction.orbitRel.Quotient (H × A) (MulAction.AmalgamatedBiset G U X.carrier) :=
      Quotient.map Subtype.val fun _ _ ⟨ha, h⟩ ↦ ⟨ha, congr_arg Subtype.val h⟩
    have hι : Function.Injective ι := fun q₁ q₂ ↦
      Quotient.inductionOn₂ q₁ q₂ fun z₁ z₂ h ↦ by
        rcases Quotient.exact h with ⟨ha, hha⟩; exact Quotient.sound ⟨ha, Subtype.ext hha⟩
    let surj : U × MulAction.orbitRel.Quotient (G × A) X.carrier →
        MulAction.orbitRel.Quotient (H × A) (MulAction.AmalgamatedBiset G U X.carrier) :=
      fun ⟨u, q⟩ ↦ Quotient.mk _ (MulAction.AmalgamatedBiset.mk G u q.out)
    have hsurj : Function.Surjective surj := fun q ↦
      Quotient.inductionOn q fun z ↦
        MulAction.AmalgamatedBiset.ind (fun u x ↦ by
          let qx := Quotient.mk (MulAction.orbitRel (G × A) X.carrier) x
          obtain ⟨⟨g, a⟩, hx⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq qx))
          refine ⟨(MulOpposite.op g⁻¹ • u, qx), Quotient.sound ⟨((1 : H), a), ?_⟩⟩
          change MulAction.bisetProdSMul ((1 : H), a) (MulAction.AmalgamatedBiset.mk G u x) =
            MulAction.AmalgamatedBiset.mk G (MulOpposite.op g⁻¹ • u) qx.out
          rw [MulAction.bisetProdSMul_apply, one_smul,
            MulAction.AmalgamatedBiset.right_smul_mk, MulAction.AmalgamatedBiset.mk_eq_mk_iff]
          refine ⟨g⁻¹, by simp, ?_⟩
          have hx' : g • MulOpposite.op a⁻¹ • x = qx.out := by
            change ((g, (1 : A)) : G × A) • (((1 : G), (a⁻¹)⁻¹) • x) = qx.out
            rwa [inv_inv, ← mul_smul, Prod.mk_mul_mk, mul_one, one_mul]
          rw [inv_inv]; exact hx'.symm) z
    have _ := Finite.of_surjective surj hsurj
    exact Finite.of_injective ι hι
  free_fiber a z h := by
    have h1 : MulOpposite.op a⁻¹ • z.1 = z.1 := by
      have hv := congr_arg Subtype.val h
      change MulAction.bisetProdSMul ((1 : H), a) z.1 = z.1 at hv
      rwa [MulAction.bisetProdSMul_apply, one_smul] at hv
    exact inv_eq_one.mp (z.2 a⁻¹ h1)
end AmalgamatedAFree
section MackeyOrbitCriterion

variable {H : Type u₁} {G : Type u₂} {A : Type v} [Group H] [Group G] [CommGroup A]

/-- The Mackey $A$-freeness condition $k_2(E)^g \cap K \le \ker(\phi)$ for
$E \le H \times G$, $(K, \phi) \in \mathcal{M}_G^A$, and $g \in G$. -/
def mackeyKerCond (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) : Prop :=
  ((MulAut.conj g⁻¹ • rightKernel E) ⊓ p.subgroup).subgroupOf p.subgroup ≤ p.hom.ker

/-- Unfolding lemma for `mackeyKerCond`. -/
lemma mackeyKerCond_def (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) :
    mackeyKerCond E p g =
      (((MulAut.conj g⁻¹ • rightKernel E) ⊓ p.subgroup).subgroupOf p.subgroup ≤ p.hom.ker) := rfl

/-- Characterization of `mackeyKerCond`. -/
@[simp, grind =]
lemma mackeyKerCond_iff (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) :
    mackeyKerCond E p g ↔
      ((MulAut.conj g⁻¹ • rightKernel E) ⊓ p.subgroup).subgroupOf p.subgroup ≤ p.hom.ker := Iff.rfl

/-- Equivalence between $k_2(E \star {}^{(g,1)}\Gamma_\phi(K)) = \bot$ and
$k_2(E)^g \cap K \le \ker(\phi)$. -/
theorem rightKernel_subgroupComp_conj_graph_eq_bot_iff
    (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) :
    rightKernel (subgroupComp E (MulAut.conj (g, (1 : A)) • p.graph)) = ⊥ ↔
      mackeyKerCond E p g := by
  rw [eq_bot_iff, Subcharacter.conj_one_smul_graph]
  constructor
  · intro hbot ⟨k, hk⟩ hmem
    obtain ⟨hkE, hkK⟩ := Subgroup.mem_subgroupOf.mp hmem
    have hgx : g * k * g⁻¹ ∈ rightKernel E := by
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hkE
    have hgxK : g * k * g⁻¹ ∈ (g • p).subgroup := by
      rw [Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [mul_assoc] using hkK
    have ha : p.hom ⟨k, hkK⟩ ∈ rightKernel (subgroupComp E (g • p).graph) := by
      rw [mem_rightKernel_iff, mem_subgroupComp_iff]
      refine ⟨g * k * g⁻¹, (mem_rightKernel_iff E _).mp hgx, ?_⟩
      rw [Subcharacter.mem_graph_iff]; refine ⟨hgxK, ?_⟩
      rw [Subcharacter.smul_hom_apply]; exact congrArg p.hom (Subtype.ext (by group))
    exact Subgroup.mem_bot.mp (hbot ha)
  · intro hker a ha
    rw [mem_rightKernel_iff, mem_subgroupComp_iff] at ha
    rcases ha with ⟨x, hxE, hxp⟩
    obtain ⟨hxK, ha_eq⟩ := (Subcharacter.mem_graph_iff (g • p) (x, a)).mp hxp
    dsimp only at ha_eq
    have hgxK : g⁻¹ * x * g ∈ p.subgroup := by
      have hx0 : x ∈ MulAut.conj g • p.subgroup := hxK
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx0
    have hgxE : g⁻¹ * x * g ∈ MulAut.conj g⁻¹ • rightKernel E := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv]
      simpa [mul_assoc] using (mem_rightKernel_iff E x).mpr hxE
    have h1 : p.hom ⟨g⁻¹ * x * g, hgxK⟩ = 1 :=
      hker (Subgroup.mem_subgroupOf.mpr ⟨hgxE, hgxK⟩)
    rw [ha_eq, Subcharacter.smul_hom_apply, h1]; exact Subgroup.mem_bot.mpr rfl

/-- The Mackey subgroup $L_g = p_1(E \star {}^{(g,1)}\Gamma_\phi(K)) \le H$. -/
def mackeySubgroup (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) : Subgroup H :=
  leftProj (subgroupComp E (MulAut.conj (g, (1 : A)) • p.graph))

lemma mem_mackeySubgroup_iff (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) (y : H) :
    y ∈ mackeySubgroup E p g ↔ ∃ x : G, (y, x) ∈ E ∧ g⁻¹ * x * g ∈ p.subgroup := by
  simp only [mackeySubgroup, Subcharacter.conj_one_smul_graph, mem_leftProj_iff,
    mem_subgroupComp_iff, Subcharacter.mem_graph_iff, Subcharacter.smul_subgroup,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨fun ⟨a, x, hyx, hxK, _⟩ ↦ ⟨x, hyx, by simpa [mul_assoc] using hxK⟩,
    fun ⟨x, hyx, hgx⟩ ↦ ⟨(g • p).hom ⟨x, by
      rw [Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [mul_assoc] using hgx⟩, x, hyx, by simpa [mul_assoc] using hgx, rfl⟩⟩
private lemma mackeyHom_well_defined {E : Subgroup (H × G)} {p : Subcharacter G A} {g : G}
    (hker : mackeyKerCond E p g) {y : H} {x₁ x₂ : G}
    (h1E : (y, x₁) ∈ E) (h1K : g⁻¹ * x₁ * g ∈ p.subgroup)
    (h2E : (y, x₂) ∈ E) (h2K : g⁻¹ * x₂ * g ∈ p.subgroup) :
    p.hom ⟨g⁻¹ * x₁ * g, h1K⟩ = p.hom ⟨g⁻¹ * x₂ * g, h2K⟩ := by
  have hx12E : x₁⁻¹ * x₂ ∈ rightKernel E := by
    rw [mem_rightKernel_iff]; simpa using E.mul_mem (E.inv_mem h1E) h2E
  have hconjE : g⁻¹ * (x₁⁻¹ * x₂) * g ∈ MulAut.conj g⁻¹ • rightKernel E := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv]; simpa [mul_assoc] using hx12E
  have hconjK : g⁻¹ * (x₁⁻¹ * x₂) * g ∈ p.subgroup := by
    have heq : g⁻¹ * (x₁⁻¹ * x₂) * g = (g⁻¹ * x₁ * g)⁻¹ * (g⁻¹ * x₂ * g) := by group
    rw [heq]; exact p.subgroup.mul_mem (p.subgroup.inv_mem h1K) h2K
  have hk1 : p.hom ⟨g⁻¹ * (x₁⁻¹ * x₂) * g, hconjK⟩ = 1 :=
    hker (Subgroup.mem_subgroupOf.mpr ⟨hconjE, hconjK⟩)
  have hmul_hom : p.hom ⟨g⁻¹ * (x₁⁻¹ * x₂) * g, hconjK⟩ =
      (p.hom ⟨g⁻¹ * x₁ * g, h1K⟩)⁻¹ * p.hom ⟨g⁻¹ * x₂ * g, h2K⟩ := by
    rw [← map_inv, ← map_mul]
    exact congrArg p.hom (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group))
  rw [hmul_hom] at hk1; exact inv_mul_eq_one.mp hk1

/-- The Mackey homomorphism $\psi_g : L_g \to^* A$ sending $y \mapsto \phi(g^{-1} x g)$ for
$(y, x) \in E$ with $x \in {}^g K$, defined whenever $k_2(E)^g \cap K \le \ker(\phi)$. -/
noncomputable def mackeyHom (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G)
    (hker : mackeyKerCond E p g) : mackeySubgroup E p g →* A where
  toFun y :=
    let hy := (mem_mackeySubgroup_iff E p g y.1).mp y.2
    p.hom ⟨g⁻¹ * Classical.choose hy * g, (Classical.choose_spec hy).2⟩
  map_one' := by
    let hy := (mem_mackeySubgroup_iff E p g (1 : mackeySubgroup E p g).1).mp
      (1 : mackeySubgroup E p g).2
    have h1 := mackeyHom_well_defined hker (Classical.choose_spec hy).1
      (Classical.choose_spec hy).2 E.one_mem (by simp)
    rw [h1]; exact (congrArg p.hom (Subtype.ext (by simp))).trans (map_one p.hom)
  map_mul' y₁ y₂ := by
    let hy₁ := (mem_mackeySubgroup_iff E p g y₁.1).mp y₁.2
    let hy₂ := (mem_mackeySubgroup_iff E p g y₂.1).mp y₂.2
    let hy₁₂ := (mem_mackeySubgroup_iff E p g (y₁ * y₂).1).mp (y₁ * y₂).2
    let x₁ := Classical.choose hy₁; let x₂ := Classical.choose hy₂
    have hprodE : ((y₁ * y₂).1, x₁ * x₂) ∈ E :=
      E.mul_mem (Classical.choose_spec hy₁).1 (Classical.choose_spec hy₂).1
    have hprodK : g⁻¹ * (x₁ * x₂) * g ∈ p.subgroup := by
      have heq : g⁻¹ * (x₁ * x₂) * g = (g⁻¹ * x₁ * g) * (g⁻¹ * x₂ * g) := by group
      rw [heq]; exact p.subgroup.mul_mem (Classical.choose_spec hy₁).2 (Classical.choose_spec hy₂).2
    rw [mackeyHom_well_defined hker (Classical.choose_spec hy₁₂).1 (Classical.choose_spec hy₁₂).2
      hprodE hprodK, ← map_mul]
    exact congrArg p.hom (Subtype.ext (by dsimp only [Subgroup.coe_mul, x₁, x₂]; group))

/-- Evaluating `mackeyHom E p g hker` on any witness $(y, x) \in E$ with $g^{-1} x g \in K$. -/
lemma mackeyHom_apply_of_mem {E : Subgroup (H × G)} {p : Subcharacter G A} {g : G}
    (hker : mackeyKerCond E p g) {y : H} (hy : y ∈ mackeySubgroup E p g) {x : G}
    (hyx : (y, x) ∈ E) (hxK : g⁻¹ * x * g ∈ p.subgroup) :
    mackeyHom E p g hker ⟨y, hy⟩ = p.hom ⟨g⁻¹ * x * g, hxK⟩ := by
  let h0 := (mem_mackeySubgroup_iff E p g y).mp hy
  exact mackeyHom_well_defined hker (Classical.choose_spec h0).1 (Classical.choose_spec h0).2
    hyx hxK

/-- The Mackey subcharacter $(L_g, \psi_g) \in \mathcal{M}_H^A$. -/
noncomputable def mackeySubcharacter (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G)
    (hker : mackeyKerCond E p g) : Subcharacter H A :=
  ⟨mackeySubgroup E p g, mackeyHom E p g hker⟩

/-- When $k_2(E)^g \cap K \le \ker(\phi)$, $E \star {}^{(g,1)}\Gamma_\phi(K)$ equals the graph of
$(L_g, \psi_g)$. -/
theorem subgroupComp_conj_graph_eq_mackeyGraph {E : Subgroup (H × G)} {p : Subcharacter G A}
    {g : G} (hker : mackeyKerCond E p g) :
    subgroupComp E (MulAut.conj (g, (1 : A)) • p.graph) =
      (mackeySubcharacter E p g hker).graph := by
  ext ⟨y, a⟩
  rw [Subcharacter.conj_one_smul_graph, mem_subgroupComp_iff, Subcharacter.mem_graph_iff]
  refine ⟨fun ⟨x, hyx, hxp⟩ ↦ ?_, fun ⟨hy, ha⟩ ↦ ?_⟩
  · obtain ⟨hxK, ha_eq⟩ := (Subcharacter.mem_graph_iff (g • p) (x, a)).mp hxp
    dsimp only at ha_eq
    have hgx : g⁻¹ * x * g ∈ p.subgroup := by
      have hx0 : x ∈ MulAut.conj g • p.subgroup := hxK
      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx0
    have hy : y ∈ mackeySubgroup E p g := (mem_mackeySubgroup_iff E p g y).mpr ⟨x, hyx, hgx⟩
    refine ⟨hy, ?_⟩
    rw [ha_eq]
    change (g • p).hom ⟨x, hxK⟩ = mackeyHom E p g hker ⟨y, hy⟩
    rw [Subcharacter.smul_hom_apply, mackeyHom_apply_of_mem hker hy hyx hgx]
  · obtain ⟨x, hyx, hgx⟩ := (mem_mackeySubgroup_iff E p g y).mp hy
    have hxK : x ∈ (g • p).subgroup := by
      rw [Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [mul_assoc] using hgx
    refine ⟨x, hyx, (Subcharacter.mem_graph_iff (g • p) (x, a)).mpr ⟨hxK, ?_⟩⟩
    change a = (g • p).hom ⟨x, hxK⟩
    rw [Subcharacter.smul_hom_apply, ← mackeyHom_apply_of_mem hker hy hyx hgx]; exact ha

end MackeyOrbitCriterion

end BisetTensorAndMackey

/-! ### 3. Equation (1), Agreement with $U \otimes_G X$, and Composition Functoriality -/

section EquationOne

variable {R : Type*} {H : Type u₁} {G : Type u₂} {K : Type u₃} {A : Type v}
  [CommRing R] [Group H] [Finite H] [Group G] [Finite G] [Group K] [Finite K] [CommGroup A]

omit [Finite H] [Finite G] in
private lemma subgroupComp_doubleCoset_graph (E : Subgroup (H × G)) (p : Subcharacter G A)
    {g₁ u k : G} {h₀ : H} (hhu : (h₀, u) ∈ E) (hk : k ∈ p.subgroup) :
    subgroupComp E (MulAut.conj (u * g₁ * k, (1 : A)) • p.graph) =
      MulAut.conj (h₀, (1 : A)) • subgroupComp E (MulAut.conj (g₁, (1 : A)) • p.graph) := by
  have hk_graph : MulAut.conj (k, (1 : A)) • p.graph = p.graph := by
    rw [Subcharacter.conj_one_smul_graph, Subcharacter.graph_eq_iff]
    exact Subcharacter.subgroup_le_stabilizer p hk
  have hprod : (u * g₁ * k, (1 : A)) = ((u, (1 : A)) * (g₁, (1 : A))) * (k, (1 : A)) := by simp
  rw [hprod, map_mul, mul_smul, map_mul, mul_smul, hk_graph]
  ext ⟨y, a⟩
  simp only [mem_subgroupComp_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  refine ⟨fun ⟨x, hyx, hxp⟩ ↦ ⟨u⁻¹ * x * u, ?_, by simpa [mul_assoc] using hxp⟩,
    fun ⟨x, hyx, hxp⟩ ↦ ⟨u * x * u⁻¹, ?_, by simpa [mul_assoc] using hxp⟩⟩
  · simpa [mul_assoc] using E.mul_mem (E.mul_mem (E.inv_mem hhu) hyx) hhu
  · simpa [mul_assoc] using E.mul_mem (E.mul_mem hhu hyx) (E.inv_mem hhu)

omit [Finite H] [Finite G] in
private lemma mackeyKerCond_respects (E : Subgroup (H × G)) (p : Subcharacter G A)
    {g₁ g₂ : G} (hrel : DoubleCoset.setoid (rightProj E : Set G) (p.subgroup : Set G) g₁ g₂) :
    mackeyKerCond E p g₁ ↔ mackeyKerCond E p g₂ := by
  obtain ⟨u, hu, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
  obtain ⟨h₀, hhu⟩ := (mem_rightProj_iff E u).mp hu
  rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff,
    ← rightKernel_subgroupComp_conj_graph_eq_bot_iff,
    subgroupComp_doubleCoset_graph E p hhu hk, eq_bot_iff, eq_bot_iff]
  have hmem_iff (a : A) :
      ((1 : H), a) ∈ MulAut.conj (h₀, (1 : A)) •
        subgroupComp E (MulAut.conj (g₁, (1 : A)) • p.graph) ↔
      ((1 : H), a) ∈ subgroupComp E (MulAut.conj (g₁, (1 : A)) • p.graph) := by
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    refine ⟨?_, fun ha ↦ ⟨((1 : H), a), ha, by simp [MulAut.smul_def]⟩⟩
    rintro ⟨⟨y, b⟩, hyb, hconj⟩
    simp only [MulAut.smul_def, MulAut.conj_apply, Prod.mk_mul_mk, Prod.inv_mk, inv_one,
      one_mul, mul_one, Prod.mk.injEq] at hconj
    have hy1 : y = 1 := by
      simpa [mul_assoc] using congr_arg (fun z ↦ h₀⁻¹ * z * h₀) hconj.1
    rwa [hy1, hconj.2] at hyb
  exact ⟨fun h a ha ↦ h ((mem_rightKernel_iff _ a).mpr ((hmem_iff a).mp
    ((mem_rightKernel_iff _ a).mp ha))),
    fun h a ha ↦ h ((mem_rightKernel_iff _ a).mpr ((hmem_iff a).mpr
    ((mem_rightKernel_iff _ a).mp ha)))⟩

omit [Finite H] [Finite G] in
private lemma mackeySubcharacter_respects (E : Subgroup (H × G)) (p : Subcharacter G A)
    {g₁ g₂ : G} (hrel : DoubleCoset.setoid (rightProj E : Set G) (p.subgroup : Set G) g₁ g₂)
    (hker₁ : mackeyKerCond E p g₁) (hker₂ : mackeyKerCond E p g₂) :
    SubcharacterOrbit.mk (mackeySubcharacter E p g₁ hker₁) =
      SubcharacterOrbit.mk (mackeySubcharacter E p g₂ hker₂) := by
  obtain ⟨u, hu, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
  obtain ⟨h₀, hhu⟩ := (mem_rightProj_iff E u).mp hu
  rw [← SubcharacterOrbit.conj_smul_mk h₀]; congr 1
  rw [← Subcharacter.graph_eq_iff, ← Subcharacter.conj_one_smul_graph,
    ← subgroupComp_conj_graph_eq_mackeyGraph hker₁,
    ← subgroupComp_conj_graph_eq_mackeyGraph hker₂,
    subgroupComp_doubleCoset_graph E p hhu hk]

variable (R) in
/-- Double-coset summand in Equation (1) for $p = (K, \phi)$ and $d \in p_2(E) \backslash G / K$. -/
noncomputable def transitiveBisetDoubleCosetTerm
    (E : Subgroup (H × G)) (p : Subcharacter G A) :
    DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) →
      FiberedBurnsideAlgebra R H A := by
  classical
  exact Quotient.lift
    (fun g : G ↦ if hker : mackeyKerCond E p g then
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (mackeySubcharacter E p g hker)) else 0)
    (fun g₁ g₂ hrel ↦ by
      have hiff := mackeyKerCond_respects E p hrel
      by_cases h1 : mackeyKerCond E p g₁
      · have h2 : mackeyKerCond E p g₂ := hiff.mp h1; split_ifs
        exact congrArg FiberedBurnsideAlgebra.basis (mackeySubcharacter_respects E p hrel h1 h2)
      · have h2 : ¬ mackeyKerCond E p g₂ := mt hiff.mpr h1; split_ifs; rfl)

omit [Finite H] [Finite G] in
variable (R) in
@[simp, grind =] lemma transitiveBisetDoubleCosetTerm_mk
    (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) :
    transitiveBisetDoubleCosetTerm R E p (DoubleCoset.mk (rightProj E) p.subgroup g) =
      let _ := Classical.dec (mackeyKerCond E p g)
      if hker : mackeyKerCond E p g then
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (mackeySubcharacter E p g hker))
      else 0 := by
  classical
  dsimp [transitiveBisetDoubleCosetTerm]

variable (R) in
/-- Representative-level formula for $B_R^A((H \times G) / E)([K, \phi]_G)$ (Equation 1). -/
noncomputable def transitiveBisetPair
    (E : Subgroup (H × G)) (p : Subcharacter G A) : FiberedBurnsideAlgebra R H A :=
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
  ∑ d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
    transitiveBisetDoubleCosetTerm R E p d

omit [Finite H] in
variable (R) in
/-- Unfolding lemma for `transitiveBisetPair`. -/
lemma transitiveBisetPair_def
    (E : Subgroup (H × G)) (p : Subcharacter G A) :
    transitiveBisetPair R E p =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
      ∑ d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
        transitiveBisetDoubleCosetTerm R E p d := rfl

omit [Finite H] in
variable (R) in
lemma transitiveBisetPair_congr (E : Subgroup (H × G))
    {p q : Subcharacter G A} (h : Subcharacter.subcharacterSetoid G A p q) :
    transitiveBisetPair R E p = transitiveBisetPair R E q := by
  classical
  rcases MulAction.orbitRel_apply.mp h with ⟨c, rfl⟩
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (q.subgroup : Set G))
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient (rightProj E : Set G) ((c • q).subgroup : Set G))
  let e : DoubleCoset.Quotient (rightProj E : Set G) (q.subgroup : Set G) ≃
      DoubleCoset.Quotient (rightProj E : Set G) ((c • q).subgroup : Set G) :=
    Quotient.congr (Equiv.mulRight c⁻¹) fun g₁ g₂ ↦ by
      rw [DoubleCoset.rel_iff, DoubleCoset.rel_iff]
      refine ⟨fun ⟨u, hu, k, hk, hg⟩ ↦ ⟨u, hu, c * k * c⁻¹,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hk), ?_⟩,
        fun ⟨u, hu, k, hk, hg⟩ ↦ ⟨u, hu, c⁻¹ * k * c,
          by simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk, ?_⟩⟩
      · dsimp only [Equiv.coe_mulRight]; rw [hg]; group
      · dsimp only [Equiv.coe_mulRight] at hg; simpa [mul_assoc] using congr_arg (· * c) hg
  refine (Fintype.sum_equiv e (transitiveBisetDoubleCosetTerm R E q)
    (transitiveBisetDoubleCosetTerm R E (c • q)) fun d ↦ ?_).symm
  induction d using Quotient.inductionOn' with | h g =>
  change transitiveBisetDoubleCosetTerm R E q (DoubleCoset.mk (rightProj E) q.subgroup g) =
    transitiveBisetDoubleCosetTerm R E (c • q)
      (DoubleCoset.mk (rightProj E) (c • q).subgroup (g * c⁻¹))
  rw [transitiveBisetDoubleCosetTerm_mk, transitiveBisetDoubleCosetTerm_mk]
  have hgraph : MulAut.conj (g * c⁻¹, (1 : A)) • (c • q).graph =
      MulAut.conj (g, (1 : A)) • q.graph := by
    rw [Subcharacter.conj_one_smul_graph, Subcharacter.conj_one_smul_graph, ← mul_smul,
      inv_mul_cancel_right]
  have hiff : mackeyKerCond E q g ↔ mackeyKerCond E (c • q) (g * c⁻¹) := by
    rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff,
      ← rightKernel_subgroupComp_conj_graph_eq_bot_iff, hgraph]
  by_cases h1 : mackeyKerCond E q g
  · have h2 : mackeyKerCond E (c • q) (g * c⁻¹) := hiff.mp h1; split_ifs; congr 2
    rw [← Subcharacter.graph_eq_iff, ← subgroupComp_conj_graph_eq_mackeyGraph h1,
      ← subgroupComp_conj_graph_eq_mackeyGraph h2, hgraph]
  · have h2 : ¬ mackeyKerCond E (c • q) (g * c⁻¹) := mt hiff.mpr h1; split_ifs; rfl

variable (R) in
/-- **Equation (1)**: the $R$-linear biset operation $B_R^A((H \times G) / E) : B_R^A(G) \to_R
B_R^A(H)$ mapping $[K, \phi]_G \mapsto \sum_{g \in [p_2(E) \backslash G / K],\,
k_2(E)^g \cap K \le \ker(\phi)} [L_g, \psi_g]_H$. -/
noncomputable def transitiveBisetAlgMap (E : Subgroup (H × G)) :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R H A where
  toFun a := a.toFinsupp.sum fun o r ↦
    r • Quotient.lift (transitiveBisetPair R E)
      (fun _ _ h ↦ transitiveBisetPair_congr R E h) o
  map_add' a b := by
    rw [FiberedBurnsideAlgebra.toFinsupp_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
  map_smul' r a := by
    rw [FiberedBurnsideAlgebra.toFinsupp_smul, RingHom.id_apply, Finsupp.smul_sum]
    have h1 := Finsupp.sum_smul_index' (g := a.toFinsupp) (b := r)
      (h := fun o r₁ ↦ r₁ • Quotient.lift (transitiveBisetPair R E)
        (fun _ _ h ↦ transitiveBisetPair_congr R E h) o) (fun _ ↦ zero_smul R _)
    rw [h1]; exact Finsupp.sum_congr fun _ _ ↦ mul_smul _ _ _

/-- Evaluating `transitiveBisetAlgMap R E` on a basis element `[p]_G` (Equation 1). -/
@[simp] theorem transitiveBisetAlgMap_basis (E : Subgroup (H × G)) (p : Subcharacter G A) :
    transitiveBisetAlgMap R E (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
      ∑ d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
        transitiveBisetDoubleCosetTerm R E p d := by
  simp [transitiveBisetAlgMap, Finsupp.sum_single_index]; rfl

open scoped BisetAction in
/-- Over $R = \mathbb{Z}$, `transitiveBisetAlgMap ℤ E` agrees on $[K, \phi]_G$ with the Burnside
class of the $A$-free amalgamated biset product $((H \times G) / E) \otimes_G
((G \times A) / \Gamma_\phi(K))$. -/
theorem transitiveBisetAlgMap_int_basis (E : Subgroup (H × G)) (p : Subcharacter G A) :
    transitiveBisetAlgMap ℤ E (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) =
      (bisetTensorFiberedGSet ((H × G) ⧸ E) (FiberedGSet.ofSubcharacter p)).toBurnside := by
  classical
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (H × A)
    (bisetTensorFiberedGSet (H := H) ((H × G) ⧸ E) (FiberedGSet.ofSubcharacter p)).carrier)
  let mkX (x : G × A) : (FiberedGSet.ofSubcharacter p).carrier := QuotientGroup.mk x
  have hmkX_smul (g₀ : G) (a₀ : A) (x₀ : G × A) :
      g₀ • (MulOpposite.op a₀ • mkX x₀) = mkX ((g₀, a₀⁻¹) * x₀) := by
    change ((g₀, (1 : A)) : G × A) • (((1 : G), a₀⁻¹) • mkX x₀) = _
    rw [← mul_smul, Prod.mk_mul_mk, mul_one, one_mul]; rfl
  have hmkX_l (g₀ : G) (x₀ : G × A) : g₀ • mkX x₀ = mkX ((g₀, (1 : A)) * x₀) := by
    simpa using hmkX_smul g₀ 1 x₀
  have hmkX_r (a₀ : A) (x₀ : G × A) : MulOpposite.op a₀ • mkX x₀ = mkX (((1 : G), a₀⁻¹) * x₀) := by
    simpa using hmkX_smul 1 a₀ x₀
  let base (g : G) :
      MulAction.AmalgamatedBiset G ((H × G) ⧸ E) (FiberedGSet.ofSubcharacter p).carrier :=
    MulAction.AmalgamatedBiset.mk G (QuotientGroup.mk ((1 : H), (1 : G))) (mkX (g, (1 : A)))
  have hstab_base (g : G) (ha : H × A) :
      MulAction.bisetProdSMul ha (base g) = base g ↔
        ha ∈ subgroupComp E (MulAut.conj (g, (1 : A)) • p.graph) := by
    rcases ha with ⟨y, a⟩
    dsimp only [base]
    rw [MulAction.bisetProdSMul_apply, MulAction.AmalgamatedBiset.right_smul_mk,
      MulAction.AmalgamatedBiset.left_smul_mk, MulAction.AmalgamatedBiset.mk_eq_mk_iff,
      Subcharacter.conj_one_smul_graph, mem_subgroupComp_iff]
    constructor
    · rintro ⟨s, hU, hX⟩
      change (((1 : H), (1 : G)) : (H × G) ⧸ E) =
        ((((1 : H), s⁻¹) * ((y, (1 : G)) * ((1 : H), (1 : G)))) : (H × G) ⧸ E) at hU
      simp only [Prod.mk_mul_mk, one_mul, mul_one, QuotientGroup.eq] at hU
      rw [hmkX_r, hmkX_l, inv_inv] at hX
      change (((g, (1 : A)) : G × A) : (G × A) ⧸ p.graph) =
        ((((s⁻¹, (1 : A)) * ((1, a) * (g, (1 : A)))) : G × A) : (G × A) ⧸ p.graph) at hX
      rw [QuotientGroup.eq] at hX
      refine ⟨s⁻¹, by simpa using hU, ?_⟩
      rw [Subcharacter.mem_graph_iff]
      obtain ⟨hgx, ha_eq⟩ := (Subcharacter.mem_graph_iff p _).mp hX
      have hsK : s⁻¹ ∈ (g • p).subgroup := by
        rw [Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        convert hgx using 1; simp [MulAut.smul_def, mul_assoc]
      refine ⟨hsK, ?_⟩
      simp only [Prod.snd_mul, Prod.snd_inv, inv_one, one_mul, mul_one] at ha_eq
      rw [ha_eq, Subcharacter.smul_hom_apply]
      exact congrArg p.hom (Subtype.ext (by simp [mul_assoc]))
    · rintro ⟨x, hyx, hxp⟩
      obtain ⟨hxK, ha_eq⟩ := (Subcharacter.mem_graph_iff (g • p) (x, a)).mp hxp
      refine ⟨x⁻¹, ?_, ?_⟩
      · change (((1 : H), (1 : G)) : (H × G) ⧸ E) =
          ((((1 : H), (x⁻¹)⁻¹) * ((y, (1 : G)) * ((1 : H), (1 : G)))) : (H × G) ⧸ E)
        simp only [Prod.mk_mul_mk, one_mul, mul_one, inv_inv, QuotientGroup.eq]
        simpa using hyx
      · rw [hmkX_r, hmkX_l, inv_inv, inv_inv]
        change (((g, (1 : A)) : G × A) : (G × A) ⧸ p.graph) =
          ((((x, (1 : A)) * ((1, a) * (g, (1 : A)))) : G × A) : (G × A) ⧸ p.graph)
        rw [QuotientGroup.eq, Subcharacter.mem_graph_iff]
        have hgx : g⁻¹ * x * g ∈ p.subgroup := by
          have hx0 : x ∈ MulAut.conj g • p.subgroup := hxK
          simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx0
        have hgx_inv : (((g, (1 : A))⁻¹ * ((x, (1 : A)) * ((1, a) * (g, (1 : A))))).1) ∈
            p.subgroup := by
          convert hgx using 1; simp only [Prod.fst_mul, Prod.fst_inv]; group
        refine ⟨hgx_inv, ?_⟩
        simp only [Prod.snd_mul, Prod.snd_inv, inv_one, one_mul, mul_one] at ha_eq ⊢
        rw [ha_eq, Subcharacter.smul_hom_apply]
        exact congrArg p.hom (Subtype.ext (by simp [mul_assoc]))
  have hfree_base (g : G) :
      (∀ a : A, MulOpposite.op a • base g = base g → a = 1) ↔ mackeyKerCond E p g := by
    rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff, eq_bot_iff]
    refine ⟨fun hf a ha ↦ Subgroup.mem_bot.mpr (hf a ?_), fun hk a ha ↦ ?_⟩
    · have hmem : ((1 : H), a⁻¹) ∈ subgroupComp E (MulAut.conj (g, (1 : A)) • p.graph) := by
        have hinv := (subgroupComp E _).inv_mem ((mem_rightKernel_iff _ a).mp ha)
        rwa [Prod.inv_mk, inv_one] at hinv
      have h1 := (hstab_base g ((1 : H), a⁻¹)).mpr hmem
      rwa [MulAction.bisetProdSMul_apply, one_smul, inv_inv] at h1
    · have h1 : MulAction.bisetProdSMul ((1 : H), a⁻¹) (base g) = base g := by
        rwa [MulAction.bisetProdSMul_apply, one_smul, inv_inv]
      have hmem := (hstab_base g ((1 : H), a⁻¹)).mp h1
      exact inv_eq_one.mp (Subgroup.mem_bot.mp (hk ((mem_rightKernel_iff _ a⁻¹).mpr hmem)))
  have hex_rep : ∀ (h : H) (s g : G) (a : A),
      ∃ (d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G)) (ha : H × A),
        MulAction.bisetProdSMul ha (base d.out) =
          MulAction.AmalgamatedBiset.mk G (QuotientGroup.mk (h, s)) (mkX (g, a)) := by
    intro h s g a
    let d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) :=
      DoubleCoset.mk (rightProj E) p.subgroup (s⁻¹ * g)
    obtain ⟨u, hu, k, hk, hrel⟩ := DoubleCoset.eq.mp (Quotient.out_eq d)
    obtain ⟨h₁, hh₁⟩ := (mem_rightProj_iff E u⁻¹).mp ((rightProj E).inv_mem hu)
    refine ⟨d, (h * h₁⁻¹, a * (p.hom ⟨k, hk⟩)⁻¹), ?_⟩
    dsimp only [base]
    rw [MulAction.bisetProdSMul_apply, MulAction.AmalgamatedBiset.right_smul_mk,
      MulAction.AmalgamatedBiset.left_smul_mk, MulAction.AmalgamatedBiset.mk_eq_mk_iff]
    refine ⟨u⁻¹ * s⁻¹, ?_, ?_⟩
    · change (((h, s) : H × G) : (H × G) ⧸ E) =
        ((((1 : H), (u⁻¹ * s⁻¹)⁻¹) * ((h * h₁⁻¹, (1 : G)) * ((1 : H), (1 : G)))) : (H × G) ⧸ E)
      simp only [Prod.mk_mul_mk, one_mul, mul_one, QuotientGroup.eq]
      convert E.inv_mem hh₁ using 1; ext <;> simp
    · rw [hmkX_r, inv_inv, hmkX_l]
      change (((g, a) : G × A) : (G × A) ⧸ p.graph) =
        (((((u⁻¹ * s⁻¹)⁻¹, (1 : A)) *
            ((1, a * (p.hom ⟨k, hk⟩)⁻¹) * (Quotient.out d, (1 : A)))) : G × A) :
          (G × A) ⧸ p.graph)
      rw [QuotientGroup.eq, Subcharacter.mem_graph_iff]
      have hfst : (((g, a)⁻¹ * (((u⁻¹ * s⁻¹)⁻¹, (1 : A)) *
          ((1, a * (p.hom ⟨k, hk⟩)⁻¹) * (Quotient.out d, (1 : A))))).1) = k⁻¹ := by
        calc g⁻¹ * ((u⁻¹ * s⁻¹)⁻¹ * (1 * Quotient.out d))
            = g⁻¹ * (s * (u * Quotient.out d * k) * k⁻¹) := by group
          _ = g⁻¹ * (s * (s⁻¹ * g) * k⁻¹) := by rw [← hrel]
          _ = k⁻¹ := by group
      have hmemK : (((g, a)⁻¹ * (((u⁻¹ * s⁻¹)⁻¹, (1 : A)) *
          ((1, a * (p.hom ⟨k, hk⟩)⁻¹) * (Quotient.out d, (1 : A))))).1) ∈ p.subgroup :=
        hfst ▸ p.subgroup.inv_mem hk
      refine ⟨hmemK, ?_⟩
      have hhom : p.hom ⟨_, hmemK⟩ = (p.hom ⟨k, hk⟩)⁻¹ := by
        rw [← map_inv]; exact congrArg p.hom (Subtype.ext hfst)
      simp only [Prod.snd_mul, Prod.snd_inv]; rw [hhom]; group
  let Φ : {d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) //
        mackeyKerCond E p (Quotient.out d)} ≃
      MulAction.orbitRel.Quotient (H × A)
        (bisetTensorFiberedGSet (H := H) ((H × G) ⧸ E) (FiberedGSet.ofSubcharacter p)).carrier :=
    Equiv.ofBijective
      (fun ⟨d, hd⟩ ↦ Quotient.mk _ ⟨base (Quotient.out d), (hfree_base (Quotient.out d)).mpr hd⟩)
      ⟨by
        rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
        rcases Quotient.exact heq with ⟨⟨h, a⟩, hha⟩
        have hv := congr_arg Subtype.val hha
        change MulAction.bisetProdSMul (h, a) (base (Quotient.out d₂)) =
          base (Quotient.out d₁) at hv
        dsimp only [base] at hv
        rw [MulAction.bisetProdSMul_apply, MulAction.AmalgamatedBiset.right_smul_mk,
          MulAction.AmalgamatedBiset.left_smul_mk, MulAction.AmalgamatedBiset.mk_eq_mk_iff] at hv
        rcases hv with ⟨s, hU, hX⟩
        change (((1 : H), (1 : G)) : (H × G) ⧸ E) =
          ((((1 : H), s⁻¹) * ((h, (1 : G)) * ((1 : H), (1 : G)))) : (H × G) ⧸ E) at hU
        simp only [Prod.mk_mul_mk, one_mul, mul_one, QuotientGroup.eq] at hU
        rw [hmkX_r, hmkX_l, inv_inv] at hX
        change (((Quotient.out d₁, (1 : A)) : G × A) : (G × A) ⧸ p.graph) =
          ((((s⁻¹, (1 : A)) * ((1, a) * (Quotient.out d₂, (1 : A)))) : G × A) :
            (G × A) ⧸ p.graph) at hX
        rw [QuotientGroup.eq] at hX
        have hsE : s⁻¹ ∈ rightProj E := (mem_rightProj_iff E s⁻¹).mpr ⟨h, by simpa using hU⟩
        have hkK : (((Quotient.out d₁, (1 : A))⁻¹ *
            ((s⁻¹, (1 : A)) * ((1, a) * (Quotient.out d₂, (1 : A))))).1) ∈ p.subgroup :=
          ((Subcharacter.mem_graph_iff p _).mp hX).1
        apply Subtype.ext; dsimp only
        rw [← Quotient.out_eq d₁, ← Quotient.out_eq d₂]
        refine DoubleCoset.eq.mpr ⟨s, by simpa using (rightProj E).inv_mem hsE,
          (((Quotient.out d₁, (1 : A))⁻¹ *
            ((s⁻¹, (1 : A)) * ((1, a) * (Quotient.out d₂, (1 : A))))).1), hkK, ?_⟩
        simp only [Prod.fst_mul, Prod.fst_inv]; group,
       by
        intro q
        induction q using Quotient.inductionOn with | h z =>
        rcases z with ⟨z₀, hz₀⟩
        induction z₀ using MulAction.AmalgamatedBiset.ind with | mk u x =>
        induction u using QuotientGroup.induction_on with | H hx0 =>
        induction x using QuotientGroup.induction_on with | H ga =>
        rcases hx0 with ⟨h, s⟩; rcases ga with ⟨g, a⟩
        obtain ⟨d, ha, hact⟩ := hex_rep h s g a
        have hinv : MulAction.bisetProdSMul ha⁻¹
            (MulAction.bisetProdSMul ha (base (Quotient.out d))) = base (Quotient.out d) := by
          rw [← MulAction.bisetProdSMul_mul, inv_mul_cancel, MulAction.bisetProdSMul_one]
        have hd : mackeyKerCond E p (Quotient.out d) := by
          rw [← hfree_base]
          intro c hc
          refine @bisetProdSMul_preserves_aFree H G A _ _ _ ((H × G) ⧸ E) _ _
            (BisetAction.instSMulCommClassQuotientProd E) (FiberedGSet.ofSubcharacter p)
            ha⁻¹ (MulAction.AmalgamatedBiset.mk G (QuotientGroup.mk (h, s)) (mkX (g, a)))
            hz₀ c ?_
          exact (congrArg (fun z ↦ MulOpposite.op c • MulAction.bisetProdSMul ha⁻¹ z)
            hact.symm).trans ((congrArg (MulOpposite.op c • ·) hinv).trans
              (hc.trans (hinv.symm.trans (congrArg (MulAction.bisetProdSMul ha⁻¹) hact))))
        exact ⟨⟨d, hd⟩, Quotient.sound ⟨ha⁻¹, Subtype.ext
          ((congrArg (MulAction.bisetProdSMul ha⁻¹) hact.symm).trans hinv)⟩⟩⟩
  let sD := Finset.univ.filter fun d :
      DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) ↦
    mackeyKerCond E p (Quotient.out d)
  rw [transitiveBisetAlgMap_basis, FiberedGSet.toBurnside_def, ← Fintype.sum_equiv Φ
    (fun x ↦ FiberedBurnsideAlgebra.basis (FiberedGSet.orbitSubcharacter (Φ x)))
    (fun q ↦ FiberedBurnsideAlgebra.basis (FiberedGSet.orbitSubcharacter q)) (fun _ ↦ rfl)]
  have hsub_sum :
      (∑ x : {d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) //
          mackeyKerCond E p (Quotient.out d)},
        FiberedBurnsideAlgebra.basis (FiberedGSet.orbitSubcharacter (Φ x))) =
      ∑ x : {d : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) //
          mackeyKerCond E p (Quotient.out d)},
        transitiveBisetDoubleCosetTerm ℤ E p x.1 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hd : mackeyKerCond E p (Quotient.out x.1) := x.2
    conv_rhs => rw [← Quotient.out_eq x.1]
    rw [transitiveBisetDoubleCosetTerm_mk]
    simp only [eq_true hd, ↓reduceDIte]
    congr 1
    let pt : (bisetTensorFiberedGSet (G := G) (H := H) ((H × G) ⧸ E)
        (FiberedGSet.ofSubcharacter (G := G) p)).carrier :=
      ⟨base (Quotient.out x.1), (hfree_base (Quotient.out x.1)).mpr hd⟩
    refine (FiberedGSet.orbitSubcharacter_mk pt).trans ?_
    symm; refine congrArg SubcharacterOrbit.mk (FiberedGSet.pointSubcharacter_unique pt ?_)
    ext ⟨y, a⟩
    rw [MulAction.mem_stabilizer_iff, ← subgroupComp_conj_graph_eq_mackeyGraph hd]
    exact (hstab_base (Quotient.out x.1) (y, a)).symm.trans
      (Subtype.ext_iff (a1 := (y, a) • pt) (a2 := pt)).symm
  rw [hsub_sum]
  refine (Finset.sum_subset (Finset.subset_univ sD) fun d _ hnot ↦ ?_).symm.trans
    (Finset.sum_subtype sD (fun d ↦ by simp [sD])
      (fun d ↦ transitiveBisetDoubleCosetTerm ℤ E p d))
  simp only [sD, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  conv_lhs => rw [← Quotient.out_eq d, transitiveBisetDoubleCosetTerm_mk]
  exact dite_eq_right fun h ↦ absurd h hnot

omit [Finite H] [Finite G] in
private lemma subgroupComp_conj_mid_eq (E : Subgroup (H × G)) (S : Subgroup (G × A)) (h : H) :
    subgroupComp (MulAut.conj (h, (1 : G)) • E) S =
      MulAut.conj (h, (1 : A)) • subgroupComp E S := by
  ext ⟨y, a⟩
  simp only [mem_subgroupComp_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  simp

omit [Finite H] [Finite G] [Finite K] in
private lemma mackeyKerCond_subgroupComp_conj_iff
    (T : Subgroup (K × H)) (E : Subgroup (H × G)) (p : Subcharacter G A) (h : H) (g : G) :
    mackeyKerCond (subgroupComp T (MulAut.conj (h, (1 : G)) • E)) p g ↔
      ∃ (h₂ : mackeyKerCond E p g), mackeyKerCond T (mackeySubcharacter E p g h₂) h := by
  rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff, subgroupComp_assoc,
    subgroupComp_conj_mid_eq E _ h]
  refine ⟨fun hbot ↦ ?_, fun ⟨h₂, h₁⟩ ↦ ?_⟩
  · have h₂ : mackeyKerCond E p g := by
      rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff, eq_bot_iff]
      intro a ha
      have ha' : a ∈ rightKernel (subgroupComp T
          (MulAut.conj (h, (1 : A)) • subgroupComp E (MulAut.conj (g, (1 : A)) • p.graph))) := by
        rw [mem_rightKernel_iff, mem_subgroupComp_iff]
        refine ⟨1, T.one_mem, ?_⟩
        simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
        simpa using (mem_rightKernel_iff _ a).mp ha
      exact Subgroup.mem_bot.mp (hbot.le ha')
    refine ⟨h₂, ?_⟩
    rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff,
      ← subgroupComp_conj_graph_eq_mackeyGraph h₂]
    exact hbot
  · rw [subgroupComp_conj_graph_eq_mackeyGraph h₂,
      rightKernel_subgroupComp_conj_graph_eq_bot_iff]
    exact h₁

omit [Finite H] [Finite G] [Finite K] in
private lemma mackeySubcharacter_subgroupComp_conj_eq
    (T : Subgroup (K × H)) (E : Subgroup (H × G)) (p : Subcharacter G A) (h : H) (g : G)
    (h' : mackeyKerCond (subgroupComp T (MulAut.conj (h, (1 : G)) • E)) p g)
    (h₂ : mackeyKerCond E p g) (h₁ : mackeyKerCond T (mackeySubcharacter E p g h₂) h) :
    mackeySubcharacter (subgroupComp T (MulAut.conj (h, (1 : G)) • E)) p g h' =
      mackeySubcharacter T (mackeySubcharacter E p g h₂) h h₁ := by
  rw [← Subcharacter.graph_eq_iff, ← subgroupComp_conj_graph_eq_mackeyGraph h',
    ← subgroupComp_conj_graph_eq_mackeyGraph h₁,
    ← subgroupComp_conj_graph_eq_mackeyGraph h₂, subgroupComp_assoc,
    subgroupComp_conj_mid_eq E _ h]

omit [Finite H] [Finite G] [Finite K] in
private lemma subgroupComp_conj_left_eq (T : Subgroup (K × H)) (E : Subgroup (H × G))
    {k₀ : K} {t₂ h e₁ : H} {e₂ : G} (hk₀t₂ : (k₀, t₂) ∈ T) (he₁₂ : (e₁, e₂) ∈ E) :
    subgroupComp T (MulAut.conj (t₂ * h * e₁, (1 : G)) • E) =
      MulAut.conj (k₀, e₂⁻¹) • subgroupComp T (MulAut.conj (h, (1 : G)) • E) := by
  ext ⟨k, g⟩
  simp only [mem_subgroupComp_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  refine ⟨fun ⟨y, hky, he⟩ ↦ ⟨t₂⁻¹ * y * t₂, ?_, ?_⟩,
    fun ⟨y, hky, he⟩ ↦ ⟨t₂ * y * t₂⁻¹, ?_, ?_⟩⟩
  · simpa [mul_assoc] using T.mul_mem (T.mul_mem (T.inv_mem hk₀t₂) hky) hk₀t₂
  · convert E.mul_mem (E.mul_mem he₁₂ he) (E.inv_mem he₁₂) using 1; ext <;> simp [mul_assoc]
  · convert T.mul_mem (T.mul_mem hk₀t₂ hky) (T.inv_mem hk₀t₂) using 1; ext <;> simp [mul_assoc]
  · convert E.mul_mem (E.mul_mem (E.inv_mem he₁₂) he) he₁₂ using 1; ext <;> simp [mul_assoc]

omit [Finite G] [Finite K] in
private lemma rightProj_conj_smul (S : Subgroup (K × G)) (k₀ : K) (c : G) :
    rightProj (MulAut.conj (k₀, c) • S) = MulAut.conj c • rightProj S := by
  ext g
  simp only [mem_rightProj_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k₀⁻¹ * k * k₀, by simpa [mul_assoc] using hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k₀ * k * k₀⁻¹, by convert hk using 1; ext <;> simp [mul_assoc]⟩⟩

omit [Finite H] [Finite G] [Finite K] in
private lemma subgroupComp_conj_left_graph (S : Subgroup (K × G)) (p : Subcharacter G A)
    (k₀ : K) (e₂ g : G) :
    subgroupComp (MulAut.conj (k₀, e₂⁻¹) • S) (MulAut.conj (e₂⁻¹ * g, (1 : A)) • p.graph) =
      MulAut.conj (k₀, (1 : A)) • subgroupComp S (MulAut.conj (g, (1 : A)) • p.graph) := by
  ext ⟨k, a⟩
  simp only [mem_subgroupComp_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  refine ⟨fun ⟨u, huS, hup⟩ ↦ ⟨e₂ * u * e₂⁻¹, ?_, ?_⟩,
    fun ⟨u, huS, hup⟩ ↦ ⟨e₂⁻¹ * u * e₂, ?_, ?_⟩⟩
  · convert huS using 1; ext <;> simp [mul_assoc]
  · convert hup using 1; ext <;> simp [mul_assoc]
  · convert huS using 1; ext <;> simp [mul_assoc]
  · convert hup using 1; ext <;> simp [mul_assoc]

omit [Finite H] [Finite G] [Finite K] in
private lemma mackeyKerCond_conj_left_iff (S : Subgroup (K × G)) (p : Subcharacter G A)
    (k₀ : K) (e₂ g : G) :
    mackeyKerCond (MulAut.conj (k₀, e₂⁻¹) • S) p (e₂⁻¹ * g) ↔ mackeyKerCond S p g := by
  rw [← rightKernel_subgroupComp_conj_graph_eq_bot_iff,
    ← rightKernel_subgroupComp_conj_graph_eq_bot_iff,
    subgroupComp_conj_left_graph S p k₀ e₂ g, eq_bot_iff, eq_bot_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · apply h; rw [mem_rightKernel_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
    simpa using (mem_rightKernel_iff (subgroupComp S _) a).mp ha
  · rw [mem_rightKernel_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def] at ha
    exact h ((mem_rightKernel_iff (subgroupComp S _) a).mpr (by simpa using ha))

omit [Finite H] [Finite G] [Finite K] in
private lemma mackeySubcharacter_conj_left_orbit (S : Subgroup (K × G)) (p : Subcharacter G A)
    (k₀ : K) (e₂ g : G) (h₁ : mackeyKerCond (MulAut.conj (k₀, e₂⁻¹) • S) p (e₂⁻¹ * g))
    (h₂ : mackeyKerCond S p g) :
    SubcharacterOrbit.mk (mackeySubcharacter (MulAut.conj (k₀, e₂⁻¹) • S) p (e₂⁻¹ * g) h₁) =
      SubcharacterOrbit.mk (mackeySubcharacter S p g h₂) := by
  symm; rw [← SubcharacterOrbit.conj_smul_mk k₀]; symm; congr 1
  rw [← Subcharacter.graph_eq_iff, ← Subcharacter.conj_one_smul_graph,
    ← subgroupComp_conj_graph_eq_mackeyGraph h₁, ← subgroupComp_conj_graph_eq_mackeyGraph h₂,
    subgroupComp_conj_left_graph S p k₀ e₂ g]

omit [Finite H] [Finite G] in
private lemma mackeySubgroup_le_leftProj (E : Subgroup (H × G)) (p : Subcharacter G A) (g : G) :
    mackeySubgroup E p g ≤ leftProj E := fun y hy ↦ by
  obtain ⟨x, hyx, _⟩ := (mem_mackeySubgroup_iff E p g y).mp hy
  exact (mem_leftProj_iff E y).mpr ⟨x, hyx⟩

omit [Finite H] [Finite G] [Finite K] in
private lemma rightProj_subgroupComp_le_rightProj (T : Subgroup (K × H)) (E : Subgroup (H × G))
    (h : H) : rightProj (subgroupComp T (MulAut.conj (h, (1 : G)) • E)) ≤ rightProj E := by
  intro g hg
  obtain ⟨k, hkg⟩ := (mem_rightProj_iff _ g).mp hg
  obtain ⟨y, _, hyE⟩ := (mem_subgroupComp_iff _ _ _).mp hkg
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hyE
  exact (mem_rightProj_iff E g).mpr ⟨h⁻¹ * y * h, by simpa [mul_assoc] using hyE⟩

/-- Composition functoriality of Equation (1): $B_R^A((K \times H)/T) \circ B_R^A((H \times G)/E)$
decomposes over $p_2(T) \backslash H / p_1(E)$ into $B_R^A((K \times G)/(T \star {}^{(h,1)}E))$. -/
theorem transitiveBisetAlgMap_comp (T : Subgroup (K × H)) (E : Subgroup (H × G))
    (a : FiberedBurnsideAlgebra R G A) :
    transitiveBisetAlgMap R T (transitiveBisetAlgMap R E a) =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H))
      ∑ d : DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H),
        transitiveBisetAlgMap R (subgroupComp T (MulAut.conj (d.out, (1 : G)) • E)) a := by
  classical
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H))
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum, map_sum]
  simp_rw [map_sum, map_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← Finset.smul_sum]; congr 1
  induction o using SubcharacterOrbit.ind with | h p =>
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
  let _ (d₂ : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G)) :
      Fintype (DoubleCoset.Quotient (rightProj T : Set H) (mackeySubgroup E p d₂.out : Set H)) :=
    Fintype.ofFinite _
  let _ (d₁ : DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H)) :
      Fintype (DoubleCoset.Quotient
        (rightProj (subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E)) : Set G)
        (p.subgroup : Set G)) := Fintype.ofFinite _
  let XIdx := {x : Σ d₂ : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
      DoubleCoset.Quotient (rightProj T : Set H) (mackeySubgroup E p (Quotient.out d₂) : Set H) //
      ∃ h₂ : mackeyKerCond E p (Quotient.out x.1),
        mackeyKerCond T (mackeySubcharacter E p (Quotient.out x.1) h₂) (Quotient.out x.2)}
  let YIdx := {y : Σ d₁ : DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H),
      DoubleCoset.Quotient
        (rightProj (subgroupComp T (MulAut.conj (Quotient.out d₁, (1 : G)) • E)) : Set G)
        (p.subgroup : Set G) //
      mackeyKerCond (subgroupComp T (MulAut.conj (Quotient.out y.1, (1 : G)) • E)) p
        (Quotient.out y.2)}
  rw [transitiveBisetAlgMap_basis, map_sum]
  have hlhs :
      (∑ d₂ : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
        transitiveBisetAlgMap R T (transitiveBisetDoubleCosetTerm R E p d₂)) =
      ∑ x : XIdx, FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
        (mackeySubcharacter T (mackeySubcharacter E p x.1.1.out x.2.choose)
          x.1.2.out x.2.choose_spec)) := by
    have hterm : ∀ d₂ : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
        transitiveBisetAlgMap R T (transitiveBisetDoubleCosetTerm R E p d₂) =
          ∑ d₁ : DoubleCoset.Quotient (rightProj T : Set H) (mackeySubgroup E p d₂.out : Set H),
            if hx : ∃ h₂ : mackeyKerCond E p d₂.out,
                mackeyKerCond T (mackeySubcharacter E p d₂.out h₂) d₁.out then
              FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
                (mackeySubcharacter T (mackeySubcharacter E p d₂.out hx.choose)
                  d₁.out hx.choose_spec))
            else 0 := by
      intro d₂; conv_lhs => rw [← Quotient.out_eq d₂, transitiveBisetDoubleCosetTerm_mk]
      by_cases h₂ : mackeyKerCond E p d₂.out
      · conv_lhs => simp only [eq_true h₂, ↓reduceDIte]
        rw [transitiveBisetAlgMap_basis]
        refine Finset.sum_congr rfl fun (d₁ : DoubleCoset.Quotient (rightProj T : Set H)
            (mackeySubgroup E p d₂.out : Set H)) _ ↦ ?_
        conv_lhs => rw [← Quotient.out_eq d₁]
        change transitiveBisetDoubleCosetTerm R T (mackeySubcharacter E p d₂.out h₂)
          (DoubleCoset.mk _ _ d₁.out) = _
        rw [transitiveBisetDoubleCosetTerm_mk]
        by_cases h₁ :
            mackeyKerCond T (mackeySubcharacter E p (Quotient.out d₂) h₂) (Quotient.out d₁)
        · conv_lhs => simp only [eq_true h₁, ↓reduceDIte]
          have hex : ∃ h₂ : mackeyKerCond E p (Quotient.out d₂),
              mackeyKerCond T (mackeySubcharacter E p (Quotient.out d₂) h₂) (Quotient.out d₁) :=
            ⟨h₂, h₁⟩
          conv_rhs => simp only [eq_true hex, ↓reduceDIte]
        · conv_lhs => simp only [eq_false h₁, ↓reduceDIte]
          have hnex : ¬∃ h₂ : mackeyKerCond E p (Quotient.out d₂),
              mackeyKerCond T (mackeySubcharacter E p (Quotient.out d₂) h₂) (Quotient.out d₁) :=
            fun ⟨_, h⟩ ↦ absurd h h₁
          conv_rhs => simp only [eq_false hnex, ↓reduceDIte]
      · conv_lhs => simp only [eq_false h₂, ↓reduceDIte, map_zero]
        symm
        exact Finset.sum_eq_zero fun (d₁ : DoubleCoset.Quotient (rightProj T : Set H)
            (mackeySubgroup E p d₂.out : Set H)) _ ↦ dite_eq_right fun ⟨h₂', _⟩ ↦ absurd h₂' h₂
    let fX (x : Σ d₂ : DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G),
        DoubleCoset.Quotient (rightProj T : Set H) (mackeySubgroup E p d₂.out : Set H)) :
        FiberedBurnsideAlgebra R K A :=
      if hx : ∃ h₂ : mackeyKerCond E p x.1.out,
          mackeyKerCond T (mackeySubcharacter E p x.1.out h₂) x.2.out then
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
          (mackeySubcharacter T (mackeySubcharacter E p x.1.out hx.choose) x.2.out hx.choose_spec))
      else 0
    let sX := Finset.univ.filter fun x : Σ d₂ : DoubleCoset.Quotient (rightProj E : Set G)
        (p.subgroup : Set G), DoubleCoset.Quotient (rightProj T : Set H)
        (mackeySubgroup E p d₂.out : Set H) ↦
      ∃ h₂ : mackeyKerCond E p x.1.out, mackeyKerCond T (mackeySubcharacter E p x.1.out h₂) x.2.out
    simp_rw [hterm]; rw [← Fintype.sum_sigma (f := fX), ← Finset.sum_subset (Finset.subset_univ sX)
      (fun x _ hx ↦ by
        simp only [sX, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [fX, hx, ↓reduceDIte]),
      ← Finset.sum_coe_sort sX fX, Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
          : {x // x ∈ sX} ≃ XIdx) (fun x ↦ fX x.1) (fun x ↦ fX x.1) (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by simp only [fX, hx, ↓reduceDIte]
  have hrhs :
      (∑ d₁ : DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H),
        transitiveBisetAlgMap R (subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E))
          (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p))) =
      ∑ y : YIdx, FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
        (mackeySubcharacter (subgroupComp T (MulAut.conj (y.1.1.out, (1 : G)) • E)) p
          y.1.2.out y.2)) := by
    let fY (y : Σ d₁ : DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H),
        DoubleCoset.Quotient
          (rightProj (subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E)) : Set G)
          (p.subgroup : Set G)) : FiberedBurnsideAlgebra R K A :=
      transitiveBisetDoubleCosetTerm R (subgroupComp T (MulAut.conj (y.1.out, (1 : G)) • E)) p y.2
    let sY := Finset.univ.filter fun y : Σ d₁ : DoubleCoset.Quotient (rightProj T : Set H)
        (leftProj E : Set H), DoubleCoset.Quotient
        (rightProj (subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E)) : Set G)
        (p.subgroup : Set G) ↦
      mackeyKerCond (subgroupComp T (MulAut.conj (y.1.out, (1 : G)) • E)) p y.2.out
    simp_rw [transitiveBisetAlgMap_basis]; rw [← Fintype.sum_sigma (f := fY),
      ← Finset.sum_subset (Finset.subset_univ sY) (fun y _ hy ↦ by
        simp only [sY, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        dsimp only [fY]; rw [transitiveBisetDoubleCosetTerm, ← Quotient.out_eq y.2]
        simp only [Quotient.lift_mk]; exact dite_eq_right fun h ↦ absurd h hy),
      ← Finset.sum_coe_sort sY fY, Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun y ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))
          : {y // y ∈ sY} ≃ YIdx) (fun y ↦ fY y.1) (fun y ↦ fY y.1) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun ⟨y, hy⟩ _ ↦ ?_
    dsimp only [fY]; conv_lhs => rw [transitiveBisetDoubleCosetTerm, ← Quotient.out_eq y.2]
    simp only [Quotient.lift_mk, hy, ↓reduceDIte]
  rw [hlhs, hrhs]
  let witnessTo (h : H) : Σ' (t₂ e₁ : H) (e₂ : G), t₂ ∈ rightProj T ∧ (e₁, e₂) ∈ E ∧
      (DoubleCoset.mk (rightProj T) (leftProj E) h).out = t₂ * h * e₁ := by
    let d₁' := DoubleCoset.mk (rightProj T) (leftProj E) h
    have hout1 := DoubleCoset.rel_iff.mp (Quotient.exact (Quotient.out_eq d₁')).symm
    have he₁ := Classical.choose_spec hout1; have he₁p := Classical.choose_spec he₁.2
    have he₂ := (mem_leftProj_iff E (Classical.choose he₁.2)).mp he₁p.1
    exact ⟨Classical.choose hout1, Classical.choose he₁.2, Classical.choose he₂,
      he₁.1, Classical.choose_spec he₂, he₁p.2⟩
  have witnessTo_sub (h : H) : ∃ k₀ : K,
      subgroupComp T
          (MulAut.conj ((DoubleCoset.mk (rightProj T) (leftProj E) h).out, (1 : G)) • E) =
        MulAut.conj (k₀, (witnessTo h).2.2.1⁻¹) •
          subgroupComp T (MulAut.conj (h, (1 : G)) • E) := by
    let w := witnessTo h; obtain ⟨k₀, hk₀t₂⟩ := (mem_rightProj_iff T w.1).mp w.2.2.2.1
    refine ⟨k₀, ?_⟩
    have h1 := subgroupComp_conj_left_eq T E (h := h) hk₀t₂ w.2.2.2.2.1
    conv_lhs => rw [w.2.2.2.2.2]; exact h1
  let toRHS : XIdx → YIdx := fun ⟨⟨d₂, d₁⟩, hx⟩ ↦
    let d₁' := DoubleCoset.mk (rightProj T) (leftProj E) d₁.out; let w := witnessTo d₁.out
    let d₂' := DoubleCoset.mk (rightProj (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)))
      p.subgroup (w.2.2.1⁻¹ * d₂.out)
    ⟨⟨d₁', d₂'⟩, by
      obtain ⟨k₀, hsub_eq⟩ := witnessTo_sub d₁.out
      have hker1 := (mackeyKerCond_subgroupComp_conj_iff T E p d₁.out d₂.out).mpr hx
      have hker2 : mackeyKerCond (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)) p
          (w.2.2.1⁻¹ * d₂.out) := by
        rw [hsub_eq]; exact (mackeyKerCond_conj_left_iff _ p k₀ w.2.2.1 d₂.out).mpr hker1
      exact (mackeyKerCond_respects _ p (Quotient.exact (Quotient.out_eq d₂'))).mpr hker2⟩
  let witnessInv (d₁' : DoubleCoset.Quotient (rightProj T : Set H) (leftProj E : Set H))
      (d₂' : DoubleCoset.Quotient
        (rightProj (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)) : Set G)
        (p.subgroup : Set G)) : Σ' (u k₂ : G) (y₁ : H), k₂ ∈ p.subgroup ∧ (y₁, u) ∈ E ∧
          (DoubleCoset.mk (rightProj E) p.subgroup d₂'.out).out = u * d₂'.out * k₂ := by
    let d₂'' := DoubleCoset.mk (rightProj E) p.subgroup d₂'.out
    have hout2 := DoubleCoset.rel_iff.mp (Quotient.exact (Quotient.out_eq d₂'')).symm
    have hk₂ := Classical.choose_spec hout2; have hk₂p := Classical.choose_spec hk₂.2
    have hy₁ := (mem_rightProj_iff E (Classical.choose hout2)).mp hk₂.1
    exact ⟨Classical.choose hout2, Classical.choose hk₂.2, Classical.choose hy₁,
      hk₂p.1, Classical.choose_spec hy₁, hk₂p.2⟩
  let invRHS : YIdx → XIdx := fun ⟨⟨d₁', d₂'⟩, hy⟩ ↦
    let d₂'' := DoubleCoset.mk (rightProj E) p.subgroup d₂'.out; let wi := witnessInv d₁' d₂'
    let d₁'' := DoubleCoset.mk (rightProj T) (mackeySubgroup E p d₂''.out)
      (d₁'.out * wi.2.2.1⁻¹)
    ⟨⟨d₂'', d₁''⟩, by
      rw [← mackeyKerCond_subgroupComp_conj_iff]
      obtain ⟨t₂, ht₂, l, hl, hd1_eq⟩ :=
        DoubleCoset.rel_iff.mp (Quotient.exact (Quotient.out_eq d₁''))
      obtain ⟨k₀, hk₀t₂⟩ := (mem_rightProj_iff T t₂).mp ht₂
      obtain ⟨xl, hxlE, hxlK⟩ := (mem_mackeySubgroup_iff E p d₂''.out l).mp hl
      have hsub_eq : subgroupComp T (MulAut.conj (d₁''.out, (1 : G)) • E) =
          MulAut.conj (k₀⁻¹, (wi.1⁻¹ * xl⁻¹)⁻¹) •
            subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E) := by
        have hd1_assoc : d₁''.out = t₂⁻¹ * d₁'.out * (wi.2.2.1⁻¹ * l⁻¹) :=
          (show d₁''.out = t₂⁻¹ * (t₂ * d₁''.out * l) * l⁻¹ by group).trans
            ((congrArg (fun q ↦ t₂⁻¹ * q * l⁻¹) hd1_eq.symm).trans (by group))
        rw [hd1_assoc]; exact subgroupComp_conj_left_eq T E (T.inv_mem hk₀t₂)
          (E.mul_mem (E.inv_mem wi.2.2.2.2.1) (E.inv_mem hxlE))
      have hker_shift : mackeyKerCond (subgroupComp T (MulAut.conj (d₁''.out, (1 : G)) • E)) p
          ((wi.1⁻¹ * xl⁻¹)⁻¹ * d₂'.out) := by
        rw [hsub_eq]; exact (mackeyKerCond_conj_left_iff _ p k₀⁻¹ _ d₂'.out).mpr hy
      refine (mackeyKerCond_respects _ p ?_).mp hker_shift
      refine DoubleCoset.rel_iff.mpr ⟨1, (rightProj _).one_mem,
        wi.2.1 * (d₂''.out⁻¹ * xl⁻¹ * d₂''.out),
        p.subgroup.mul_mem wi.2.2.2.1 (by simpa [mul_assoc] using p.subgroup.inv_mem hxlK), ?_⟩
      exact wi.2.2.2.2.2.trans ((by group : wi.1 * d₂'.out * wi.2.1 =
        1 * ((wi.1⁻¹ * xl⁻¹)⁻¹ * d₂'.out) *
          (wi.2.1 * ((wi.1 * d₂'.out * wi.2.1)⁻¹ * xl⁻¹ * (wi.1 * d₂'.out * wi.2.1)))).trans
        (congrArg (fun q ↦ 1 * ((wi.1⁻¹ * xl⁻¹)⁻¹ * d₂'.out) * (wi.2.1 * (q⁻¹ * xl⁻¹ * q)))
          wi.2.2.2.2.2.symm))⟩
  let e : XIdx ≃ YIdx :=
    { toFun := toRHS, invFun := invRHS
      left_inv := fun ⟨⟨d₂, d₁⟩, hx⟩ ↦ by
        apply Subtype.ext
        let d₁' := DoubleCoset.mk (rightProj T) (leftProj E) d₁.out; let w := witnessTo d₁.out
        let d₂' := DoubleCoset.mk
          (rightProj (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)))
          p.subgroup (w.2.2.1⁻¹ * d₂.out)
        obtain ⟨k₀, hsub_eq⟩ := witnessTo_sub d₁.out
        obtain ⟨u', hu', k', hk', hg'_eq⟩ :=
          DoubleCoset.rel_iff.mp (Quotient.exact (Quotient.out_eq d₂'))
        have hu'_conj : u' ∈ MulAut.conj w.2.2.1⁻¹ •
            rightProj (subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E)) := by
          rwa [hsub_eq, rightProj_conj_smul] at hu'
        have hu_mem : w.2.2.1 * u' * w.2.2.1⁻¹ ∈
            rightProj (subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E)) := by
          simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hu'_conj
        have hwuE : w.2.2.1 * u' ∈ rightProj E := by
          simpa [mul_assoc] using (rightProj E).mul_mem
            (rightProj_subgroupComp_le_rightProj T E d₁.out hu_mem)
            ((mem_rightProj_iff E w.2.2.1).mpr ⟨w.2.1, w.2.2.2.2.1⟩)
        have hd2_eq : DoubleCoset.mk (rightProj E) p.subgroup d₂'.out = d₂ := by
          rw [← Quotient.out_eq d₂]; refine DoubleCoset.eq.mpr ⟨w.2.2.1 * u', hwuE, k', hk', ?_⟩
          exact (by group : d₂.out = w.2.2.1 * (w.2.2.1⁻¹ * d₂.out)).trans
            ((congrArg (w.2.2.1 * ·) hg'_eq).trans (by group))
        refine Sigma.ext hd2_eq ?_
        let wi := witnessInv d₁' d₂'
        have hd2_out : d₂.out = wi.1 * d₂'.out * wi.2.1 :=
          (congr_arg Quotient.out hd2_eq).symm.trans wi.2.2.2.2.2
        obtain ⟨k_T, hku'⟩ := (mem_rightProj_iff _ u').mp hu'
        obtain ⟨z, hkzT, hzwE⟩ := (mem_subgroupComp_iff _ _ _).mp hku'
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hzwE
        have hzwE' : (d₁'.out⁻¹ * z * d₁'.out, u') ∈ E := by simpa [mul_assoc] using hzwE
        have hl_mem : wi.2.2.1 * (d₁'.out⁻¹ * z⁻¹ * d₁'.out) * w.2.1⁻¹ ∈
            mackeySubgroup E p d₂.out := by
          refine (mem_mackeySubgroup_iff E p d₂.out _).mpr ⟨wi.1 * u'⁻¹ * w.2.2.1⁻¹, ?_, ?_⟩
          · convert E.mul_mem (E.mul_mem wi.2.2.2.2.1 (E.inv_mem hzwE'))
              (E.inv_mem w.2.2.2.2.1) using 1; ext <;> simp [mul_assoc]
          have hconj_k : d₂.out⁻¹ * (wi.1 * u'⁻¹ * w.2.2.1⁻¹) * d₂.out = wi.2.1⁻¹ * k' :=
            (by group : d₂.out⁻¹ * (wi.1 * u'⁻¹ * w.2.2.1⁻¹) * d₂.out =
              d₂.out⁻¹ * (wi.1 * u'⁻¹ * (w.2.2.1⁻¹ * d₂.out))).trans
              ((by rw [← hd2_out, hg'_eq] : d₂.out⁻¹ * (wi.1 * u'⁻¹ * (w.2.2.1⁻¹ * d₂.out)) =
                (wi.1 * d₂'.out * wi.2.1)⁻¹ * (wi.1 * u'⁻¹ * (u' * d₂'.out * k'))).trans
                (by group))
          rw [hconj_k]; exact p.subgroup.mul_mem (p.subgroup.inv_mem wi.2.2.2.1) hk'
        have hd1_l_eq : DoubleCoset.mk (rightProj T) (mackeySubgroup E p d₂.out)
            (d₁'.out * wi.2.2.1⁻¹) = d₁ := by
          rw [← Quotient.out_eq d₁]
          refine DoubleCoset.eq.mpr ⟨w.1⁻¹ * z,
            (rightProj T).mul_mem ((rightProj T).inv_mem w.2.2.2.1)
              ((mem_rightProj_iff T z).mpr ⟨k_T, hkzT⟩),
            wi.2.2.1 * (d₁'.out⁻¹ * z⁻¹ * d₁'.out) * w.2.1⁻¹, hl_mem, ?_⟩
          have hw1 : w.1 * d₁.out * w.2.1 = d₁'.out := w.2.2.2.2.2.symm
          exact (by group : d₁.out = w.1⁻¹ * (w.1 * d₁.out * w.2.1) * w.2.1⁻¹).trans
            ((congrArg (fun q ↦ w.1⁻¹ * q * w.2.1⁻¹) hw1).trans (by group))
        exact HEq.trans (congr_arg_heq (fun q ↦ DoubleCoset.mk (rightProj T)
          (mackeySubgroup E p (Quotient.out q)) (d₁'.out * wi.2.2.1⁻¹)) hd2_eq)
          (heq_of_eq hd1_l_eq)
      right_inv := fun ⟨⟨d₁', d₂'⟩, hy⟩ ↦ by
        apply Subtype.ext
        let d₂'' := DoubleCoset.mk (rightProj E) p.subgroup d₂'.out; let wi := witnessInv d₁' d₂'
        let d₁'' := DoubleCoset.mk (rightProj T) (mackeySubgroup E p d₂''.out)
          (d₁'.out * wi.2.2.1⁻¹)
        obtain ⟨t_tilde, ht_tilde, l_tilde, hl_tilde, hd1''_eq⟩ :=
          DoubleCoset.rel_iff.mp (Quotient.exact (Quotient.out_eq d₁''))
        have hd1'_eq : DoubleCoset.mk (rightProj T) (leftProj E) d₁''.out = d₁' := by
          rw [← Quotient.out_eq d₁']
          refine DoubleCoset.eq.mpr ⟨t_tilde, ht_tilde, l_tilde * wi.2.2.1,
            (leftProj E).mul_mem (mackeySubgroup_le_leftProj E p d₂''.out hl_tilde)
              ((mem_leftProj_iff E wi.2.2.1).mpr ⟨wi.1, wi.2.2.2.2.1⟩), ?_⟩
          have h1 : d₁'.out = (t_tilde * d₁''.out * l_tilde) * wi.2.2.1 := by
            rw [← hd1''_eq]; group
          exact h1.trans (by group)
        refine Sigma.ext hd1'_eq ?_
        let w := witnessTo d₁''.out
        have hrel1 : d₁'.out = w.1 * d₁''.out * w.2.1 :=
          (congr_arg Quotient.out hd1'_eq).symm.trans w.2.2.2.2.2
        obtain ⟨x_tilde, hx_tildeE, hx_tildeK⟩ :=
          (mem_mackeySubgroup_iff E p d₂''.out l_tilde).mp hl_tilde
        let t_star := w.1 * t_tilde⁻¹; let e₁_star := wi.2.2.1⁻¹ * l_tilde⁻¹ * w.2.1
        obtain ⟨k_T, hk_T⟩ := (mem_rightProj_iff T t_star).mp
          ((rightProj T).mul_mem w.2.2.2.1 ((rightProj T).inv_mem ht_tilde))
        have he_star_eq : d₁'.out⁻¹ * t_star⁻¹ * d₁'.out = e₁_star := by
          dsimp only [t_star, e₁_star]
          have h1 : d₁'.out = w.1 * (t_tilde⁻¹ * (d₁'.out * wi.2.2.1⁻¹) * l_tilde⁻¹) * w.2.1 :=
            hrel1.trans (congrArg (fun q ↦ w.1 * q * w.2.1)
              ((show d₁''.out =
                t_tilde⁻¹ * (t_tilde * d₁''.out * l_tilde) * l_tilde⁻¹ by group).trans
                (congrArg (fun q ↦ t_tilde⁻¹ * q * l_tilde⁻¹) hd1''_eq.symm)))
          exact (congrArg (fun q ↦ d₁'.out⁻¹ * (w.1 * t_tilde⁻¹)⁻¹ * q) h1).trans (by group)
        have hw_star_E : (d₁'.out⁻¹ * t_star⁻¹ * d₁'.out, wi.1⁻¹ * x_tilde⁻¹ * w.2.2.1) ∈ E := by
          rw [he_star_eq]
          exact E.mul_mem (E.mul_mem (E.inv_mem wi.2.2.2.2.1) (E.inv_mem hx_tildeE)) w.2.2.2.2.1
        have hw_star_mem : wi.1⁻¹ * x_tilde⁻¹ * w.2.2.1 ∈
            rightProj (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)) := by
          refine (mem_rightProj_iff _ _).mpr ⟨k_T⁻¹, (mem_subgroupComp_iff _ _ _).mpr
            ⟨t_star⁻¹, T.inv_mem hk_T, ?_⟩⟩
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
          convert hw_star_E using 1; ext <;> simp [mul_assoc]
        have h_eq : DoubleCoset.mk (rightProj (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)))
            p.subgroup (w.2.2.1⁻¹ * d₂''.out) = d₂' := by
          rw [(Quotient.out_eq d₂').symm]
          refine DoubleCoset.eq.mpr ⟨wi.1⁻¹ * x_tilde⁻¹ * w.2.2.1, hw_star_mem,
            (d₂''.out⁻¹ * x_tilde * d₂''.out) * wi.2.1⁻¹,
            p.subgroup.mul_mem hx_tildeK (p.subgroup.inv_mem wi.2.2.2.1), ?_⟩
          have hwi1 : wi.1 * d₂'.out * wi.2.1 = d₂''.out := wi.2.2.2.2.2.symm
          exact (by group : d₂'.out = wi.1⁻¹ * (wi.1 * d₂'.out * wi.2.1) * wi.2.1⁻¹).trans
            ((congrArg (fun z ↦ wi.1⁻¹ * z * wi.2.1⁻¹) hwi1).trans (by group))
        exact HEq.trans (congr_arg_heq (fun q ↦ DoubleCoset.mk
          (rightProj (subgroupComp T (MulAut.conj (Quotient.out q, (1 : G)) • E)))
          p.subgroup (w.2.2.1⁻¹ * d₂''.out)) hd1'_eq) (heq_of_eq h_eq) }
  let _ : Fintype XIdx := Subtype.fintype _; let _ : Fintype YIdx := Subtype.fintype _
  refine Fintype.sum_equiv e _ _ fun ⟨⟨d₂, d₁⟩, hx⟩ ↦ ?_; congr 1
  let d₁' := DoubleCoset.mk (rightProj T) (leftProj E) d₁.out; let w := witnessTo d₁.out
  let d₂' := DoubleCoset.mk (rightProj (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)))
    p.subgroup (w.2.2.1⁻¹ * d₂.out)
  obtain ⟨k₀, hsub_eq⟩ := witnessTo_sub d₁.out
  have hker1 := (mackeyKerCond_subgroupComp_conj_iff T E p d₁.out d₂.out).mpr hx
  have hker2_conj := (mackeyKerCond_conj_left_iff _ p k₀ w.2.2.1 d₂.out).mpr hker1
  have hker2 : mackeyKerCond (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)) p
      (w.2.2.1⁻¹ * d₂.out) := hsub_eq ▸ hker2_conj
  have hstep1 : SubcharacterOrbit.mk (mackeySubcharacter
        (subgroupComp T (MulAut.conj (d₁'.out, (1 : G)) • E)) p (w.2.2.1⁻¹ * d₂.out) hker2) =
      SubcharacterOrbit.mk (mackeySubcharacter
        (MulAut.conj (k₀, w.2.2.1⁻¹) • subgroupComp T (MulAut.conj (d₁.out, (1 : G)) • E)) p
        (w.2.2.1⁻¹ * d₂.out) hker2_conj) := by
    congr 1; rw [← Subcharacter.graph_eq_iff, ← subgroupComp_conj_graph_eq_mackeyGraph hker2,
      ← subgroupComp_conj_graph_eq_mackeyGraph hker2_conj, hsub_eq]
  exact (congrArg SubcharacterOrbit.mk (mackeySubcharacter_subgroupComp_conj_eq T E p d₁.out d₂.out
    hker1 hx.choose hx.choose_spec)).symm.trans ((mackeySubcharacter_conj_left_orbit _ p k₀
    w.2.2.1 d₂.out hker2_conj hker1).symm.trans (hstep1.symm.trans
    (mackeySubcharacter_respects _ p (Quotient.exact (Quotient.out_eq d₂')).symm hker2
      (toRHS ⟨⟨d₂, d₁⟩, hx⟩).2)))

end EquationOne
end Papers.arxiv_2406_14513
