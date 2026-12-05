module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section2Ops

/-!
# Section 2 (Part 4): Inflation, Deflation, Isomorphism, and Conjugation Operations

This module formalizes the remaining basic biset operations from Section 2 of Benjamín García and
Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 195–196 and 213–225):

1. **Inflation (`infAlgHom`)**: $\mathrm{inf}^G_{G/N} : B_R^A(G/N) \to_{R\text{-alg}} B_R^A(G)$ for
   $N \trianglelefteq G$, sending $[H/N, \varphi]_{G/N} \mapsto [H, \varphi \circ \pi|_H]_G$,
   realized via `infBisetSubgroup N`.
2. **Deflation (`defAlgMap`)**: $\mathrm{def}^G_{G/N} : B_R^A(G) \to_R B_R^A(G/N)$ for
   $N \trianglelefteq G$, sending $[K, \psi]_G \mapsto [KN/N, \psi^\pi]_{G/N}$ when
   $K \cap N \le \ker(\psi)$ and $0$ otherwise, realized via `defBisetSubgroup N`.
3. **Isomorphism & subgroup conjugation (`isoAlgEquiv`, `conjAlgEquiv`)**:
   $\mathrm{iso}(\alpha) : B_R^A(G) \simeq_{R\text{-alg}} B_R^A(H)$ for $\alpha : G \simeq^* H$ and
   $c_g : B_R^A(H) \simeq_{R\text{-alg}} B_R^A({}^g H)$ for $H \le G$ and $g \in G$.

## Main declarations

- `infSubcharacter`, `infAlgHom`, `infAlgHom_basis`, `infBisetSubgroup`,
  `infAlgHom_toLinearMap_eq_transitiveBisetAlgMap`.
- `defKerCond`, `defSubcharacter`, `defAlgMap`, `defAlgMap_basis`, `defBisetSubgroup`,
  `defAlgMap_eq_transitiveBisetAlgMap`.
- `isoSubcharacter`, `isoAlgEquiv`, `isoAlgEquiv_basis`, `isoBisetSubgroup`,
  `isoAlgEquiv_toLinearMap_eq_transitiveBisetAlgMap`, `conjSubcharacter`, `conjAlgEquiv`,
  `conjAlgEquiv_basis`.

## Source correspondence

- `main.tex` (`\S 2`, lines 195–196 and 213–225):
  basic biset operations $\mathrm{inf}^G_{G/N}$, $\mathrm{def}^G_{G/N}$, $\mathrm{iso}(\alpha)$,
  and $c_g$, and their transitive-biset realizations.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u u₁ v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Inflation $\mathrm{inf}^G_{G/N} : B_R^A(G/N) \to_{R\text{-alg}} B_R^A(G)$ -/

section InflationOp
variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- Pull $(H/N, \varphi)$ of $G/N$ back along $\pi : G \to^* G/N$ to $(H, \varphi \circ \pi|_H)$. -/
def infSubcharacter (N : Subgroup G) [N.Normal] (q : Subcharacter (G ⧸ N) A) :
    Subcharacter G A where
  subgroup := q.subgroup.comap (QuotientGroup.mk' N); hom := q.hom.comp
    { toFun := fun x ↦ ⟨QuotientGroup.mk x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

lemma infSubcharacter_conj (N : Subgroup G) [N.Normal] (g : G) (q : Subcharacter (G ⧸ N) A) :
    infSubcharacter N ((QuotientGroup.mk g : G ⧸ N) • q) = g • infSubcharacter N q := by
  apply Subcharacter.ext
  · ext x; simp only [infSubcharacter, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.coe_inv, MulAut.conj_symm_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  · intro x hx₁ _; change ((QuotientGroup.mk g : G ⧸ N) • q).hom ⟨QuotientGroup.mk x, hx₁⟩ =
      q.hom ⟨QuotientGroup.mk (g⁻¹ * x * g), _⟩; rw [Subcharacter.smul_hom_apply]
    exact congrArg q.hom (Subtype.ext (by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]))

/-- Underlying $R$-linear inflation map $B_R^A(G/N) \to_R B_R^A(G)$ for $N \trianglelefteq G$. -/
noncomputable def infLinearMap (R : Type*) [CommRing R] (N : Subgroup G) [N.Normal] :
    FiberedBurnsideAlgebra R (G ⧸ N) A →ₗ[R] FiberedBurnsideAlgebra R G A :=
  subcharBasisMap (infSubcharacter N) fun _ _ h ↦ by
    rcases MulAction.orbitRel_apply.mp h with ⟨c, rfl⟩
    induction c using QuotientGroup.induction_on with | H g =>
    exact MulAction.orbitRel_apply.mpr ⟨g, (infSubcharacter_conj N g _).symm⟩

/-- Inflation $\mathrm{inf}^G_{G/N} : B_R^A(G/N) \to_{R\text{-alg}} B_R^A(G)$,
sending $[H/N, \varphi]_{G/N} \mapsto [H, \varphi \circ \pi|_H]_G$. -/
noncomputable def infAlgHom [Finite G] (R : Type*) [CommRing R] (N : Subgroup G) [N.Normal] :
    FiberedBurnsideAlgebra R (G ⧸ N) A →ₐ[R] FiberedBurnsideAlgebra R G A :=
  AlgHom.ofLinearMap (infLinearMap R N)
    (subcharBasisMap_one _ _ (Subcharacter.ext (by ext g; simp [infSubcharacter]) fun _ _ _ ↦ rfl))
    (subcharBasisMap_mul_of_equiv _ _ fun q₁ q₂ ↦ by
      let eDC : DoubleCoset.Quotient (infSubcharacter N q₁).subgroup
          (infSubcharacter N q₂).subgroup ≃ DoubleCoset.Quotient q₁.subgroup q₂.subgroup :=
        { toFun := Quotient.map' (QuotientGroup.mk' N) (fun g₁ g₂ hrel ↦ by
            obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.rel_iff.mp hrel
            exact DoubleCoset.rel_iff.mpr ⟨QuotientGroup.mk k₁, hk₁, QuotientGroup.mk k₂, hk₂,
              by simp⟩),
          invFun := Quotient.lift (fun c : G ⧸ N ↦
              DoubleCoset.mk (infSubcharacter N q₁).subgroup (infSubcharacter N q₂).subgroup c.out)
            (fun c₁ c₂ hrel ↦ by
              obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := DoubleCoset.rel_iff.mp hrel
              obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk_surjective u₁
              obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk_surjective u₂
              have hc1 : (c₁.out : G ⧸ N) = c₁ := Quotient.out_eq c₁
              have hc2 : (c₂.out : G ⧸ N) = c₂ := Quotient.out_eq c₂
              have hker : (x₁ * c₁.out * x₂)⁻¹ * c₂.out ∈ N := by
                rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  QuotientGroup.mk_mul, QuotientGroup.mk_mul, hx₁, hx₂, hc1, hc2, h12,
                  mul_inv_rev, mul_assoc]; group
              refine DoubleCoset.eq.mpr ⟨x₁, by simpa [infSubcharacter, hx₁] using hu₁,
                x₂ * ((x₁ * c₁.out * x₂)⁻¹ * c₂.out), ?_, by group⟩
              simp only [infSubcharacter, Subgroup.mem_comap, QuotientGroup.mk'_apply,
                QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hker, mul_one, hx₂]
              exact hu₂)
          left_inv := fun d ↦ Quotient.inductionOn' d fun g ↦ by
            change DoubleCoset.mk (infSubcharacter N q₁).subgroup (infSubcharacter N q₂).subgroup
                (QuotientGroup.mk g : G ⧸ N).out =
              DoubleCoset.mk (infSubcharacter N q₁).subgroup (infSubcharacter N q₂).subgroup g
            have hc : ((QuotientGroup.mk g : G ⧸ N).out : G ⧸ N) = QuotientGroup.mk g :=
              Quotient.out_eq (QuotientGroup.mk g : G ⧸ N)
            have hker : ((QuotientGroup.mk g : G ⧸ N).out)⁻¹ * g ∈ N :=
              QuotientGroup.eq.mp hc
            exact DoubleCoset.eq.mpr ⟨1, (infSubcharacter N q₁).subgroup.one_mem,
              ((QuotientGroup.mk g : G ⧸ N).out)⁻¹ * g,
              by simp [infSubcharacter, (QuotientGroup.eq_one_iff _).mpr hker], by group⟩
          right_inv := fun d ↦ Quotient.inductionOn' d fun c ↦ by
            change DoubleCoset.mk q₁.subgroup q₂.subgroup (c.out : G ⧸ N) =
              DoubleCoset.mk q₁.subgroup q₂.subgroup c
            exact congrArg (DoubleCoset.mk q₁.subgroup q₂.subgroup) (Quotient.out_eq c) }
      refine ⟨eDC.symm, fun d ↦ Quotient.inductionOn' d fun c ↦ by
        change subcharBasisMap (infSubcharacter N) _
            (FiberedBurnsideAlgebra.basis (FiberedBurnsideAlgebra.doubleCosetTerm q₁ q₂
              (DoubleCoset.mk q₁.subgroup q₂.subgroup c))) =
          FiberedBurnsideAlgebra.basis (FiberedBurnsideAlgebra.doubleCosetTerm
            (infSubcharacter N q₁) (infSubcharacter N q₂)
            (DoubleCoset.mk (infSubcharacter N q₁).subgroup (infSubcharacter N q₂).subgroup c.out))
        rw [FiberedBurnsideAlgebra.doubleCosetTerm_mk, FiberedBurnsideAlgebra.doubleCosetTerm_mk,
          subcharBasisMap_basis]; congr 2; apply Subcharacter.ext
        · ext x; simp only [infSubcharacter, Subgroup.mem_inf,
            Subgroup.mem_comap, QuotientGroup.mk'_apply,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.coe_inv,
            MulAut.conj_symm_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, Quotient.out_eq]
        · intro x _ _
          dsimp only [infSubcharacter, MonoidHom.comp_apply, Subgroup.coe_inclusion,
            Subgroup.inclusion, MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk,
            MonoidHom.mk'_apply, Subcharacter.conjHom_apply]
          refine congrArg (fun z ↦ q₁.hom _ * z) (congrArg q₂.hom (Subtype.ext ?_))
          change c⁻¹ * (QuotientGroup.mk x : G ⧸ N) * c =
            QuotientGroup.mk ((Quotient.out c)⁻¹ * x * Quotient.out c)
          simp [Quotient.out_eq]⟩)

@[simp]
theorem infAlgHom_basis (R : Type*) [CommRing R] [Finite G] (N : Subgroup G) [N.Normal]
    (q : Subcharacter (G ⧸ N) A) : infAlgHom R N (FiberedBurnsideAlgebra.basis
      (SubcharacterOrbit.mk q)) = FiberedBurnsideAlgebra.basis
        (SubcharacterOrbit.mk (infSubcharacter N q)) := by
  dsimp only [infAlgHom, infLinearMap]
  rw [AlgHom.ofLinearMap_apply, subcharBasisMap_basis]

/-- Subgroup $\{(g, gN) \mid g \in G\} \le G \times (G/N)$ realizing $\mathrm{inf}^G_{G/N}$. -/
def infBisetSubgroup (N : Subgroup G) [N.Normal] : Subgroup (G × (G ⧸ N)) :=
  Subgroup.map ((MonoidHom.id G).prod (QuotientGroup.mk' N)) ⊤

/-- Inflation $\mathrm{inf}^G_{G/N}$ agrees with `transitiveBisetAlgMap R (infBisetSubgroup N)`. -/
theorem infAlgHom_toLinearMap_eq_transitiveBisetAlgMap (R : Type*) [CommRing R] [Finite G]
    (N : Subgroup G) [N.Normal] :
    (infAlgHom (A := A) R N).toLinearMap =
      transitiveBisetAlgMap (A := A) R (infBisetSubgroup N) := by
  refine LinearMap.ext (eq_transitiveBisetAlgMap_of_unit (A := A) (infAlgHom R N).toLinearMap
    (infBisetSubgroup N) (fun c ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      exact (mem_rightProj_iff _ _).mpr ⟨g, ⟨g, Subgroup.mem_top g, rfl⟩⟩) fun q ↦ ?_)
  change infAlgHom R N (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) = _
  rw [infAlgHom_basis, transitiveBisetDoubleCosetTerm_mk]
  have hker : mackeyKerCond (infBisetSubgroup N) q 1 := by
    intro k hk; have hk' : (k : G ⧸ N) ∈ rightKernel (infBisetSubgroup N) := by
      simpa [MulAut.smul_def, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk.1
    rcases (mem_rightKernel_iff _ (k : G ⧸ N)).mp hk' with ⟨g, _, hgk⟩; rw [Prod.mk.injEq] at hgk
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply] at hgk
    have hg1 : g = 1 := hgk.1; subst hg1; have : k = 1 := Subtype.ext hgk.2.symm; simp [this]
  simp only [eq_true hker, ↓reduceDIte]; congr 2; apply Subcharacter.ext
  · ext g; change g ∈ (infSubcharacter N q).subgroup ↔ g ∈ mackeySubgroup (infBisetSubgroup N) q 1
    rw [mem_mackeySubgroup_iff]
    refine ⟨fun hg ↦ ⟨QuotientGroup.mk g, ⟨g, Subgroup.mem_top g, rfl⟩,
      by simpa [infSubcharacter] using hg⟩, ?_⟩
    rintro ⟨c, ⟨g', _, hgc⟩, hcK⟩; rw [Prod.mk.injEq] at hgc
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply] at hgc
    obtain ⟨rfl, rfl⟩ := hgc; simpa [infSubcharacter] using hcK
  · intro g hg₁ hg₂
    change (infSubcharacter N q).hom ⟨g, hg₁⟩ =
      mackeyHom (infBisetSubgroup N) q 1 hker ⟨g, hg₂⟩
    rw [mackeyHom_apply_of_mem hker hg₂ ⟨g, Subgroup.mem_top g, rfl⟩
      (by simpa [infSubcharacter] using hg₁)]
    dsimp only [infSubcharacter, MonoidHom.comp_apply, Subgroup.coe_inclusion, Subgroup.inclusion,
      MonoidHom.coe_mk, OneHom.coe_mk]
    refine congrArg q.hom (Subtype.ext ?_)
    change (QuotientGroup.mk g : G ⧸ N) = 1⁻¹ * QuotientGroup.mk g * 1
    simp

end InflationOp

/-! ### 2. Deflation $\mathrm{def}^G_{G/N} : B_R^A(G) \to_R B_R^A(G/N)$ -/

section DeflationOp
variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- Kernel condition $K \cap N \le \ker(\psi)$ for deflation of $(K, \psi)$ modulo $N$. -/
def defKerCond (N : Subgroup G) (p : Subcharacter G A) : Prop :=
  ∀ x : p.subgroup, (x : G) ∈ N → p.hom x = 1

/-- Induced character $\psi^\pi : KN/N \to^* A$ sending $kN \mapsto \psi(k)$. -/
noncomputable def defHom (N : Subgroup G) [N.Normal] (p : Subcharacter G A)
    (hker : defKerCond N p) : p.subgroup.map (QuotientGroup.mk' N) →* A where
  toFun y := p.hom ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩; map_one' := by
    have hspec := Classical.choose_spec (1 : p.subgroup.map (QuotientGroup.mk' N)).2
    exact hker ⟨_, hspec.1⟩ ((QuotientGroup.eq_one_iff _).mp (by simpa using hspec.2))
  map_mul' y₁ y₂ := by
    have h1 := Classical.choose_spec y₁.2; have h2 := Classical.choose_spec y₂.2
    have h12 := Classical.choose_spec (y₁ * y₂).2; have hN : (Classical.choose (y₁ * y₂).2)⁻¹ *
        (Classical.choose y₁.2 * Classical.choose y₂.2) ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_mul, ← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply,
        ← QuotientGroup.mk'_apply, h12.2, h1.2, h2.2]
      change (y₁.1 * y₂.1)⁻¹ * (y₁.1 * y₂.1) = 1; group
    have htriv : p.hom (⟨Classical.choose (y₁ * y₂).2, h12.1⟩⁻¹ *
        (⟨Classical.choose y₁.2, h1.1⟩ * ⟨Classical.choose y₂.2, h2.1⟩)) = 1 :=
      hker ⟨_, p.subgroup.mul_mem (p.subgroup.inv_mem h12.1) (p.subgroup.mul_mem h1.1 h2.1)⟩ hN
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul] at htriv; exact htriv

lemma defHom_apply_mk (N : Subgroup G) [N.Normal] (p : Subcharacter G A)
    (hker : defKerCond N p) {k : G} (hk : k ∈ p.subgroup)
    (hmem : QuotientGroup.mk k ∈ p.subgroup.map (QuotientGroup.mk' N)) :
    defHom N p hker ⟨QuotientGroup.mk k, hmem⟩ = p.hom ⟨k, hk⟩ := by
  have hspec := Classical.choose_spec hmem; have hN : (Classical.choose hmem)⁻¹ * k ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      ← QuotientGroup.mk'_apply, hspec.2, inv_mul_cancel]
  have htriv : p.hom (⟨Classical.choose hmem, hspec.1⟩⁻¹ * ⟨k, hk⟩) = 1 :=
    hker ⟨_, p.subgroup.mul_mem (p.subgroup.inv_mem hspec.1) hk⟩ hN
  rw [map_mul, map_inv, inv_mul_eq_one] at htriv; exact htriv

/-- Deflated $A$-subcharacter $(KN/N, \psi^\pi)$ of $G/N$ when $K \cap N \le \ker(\psi)$. -/
noncomputable def defSubcharacter (N : Subgroup G) [N.Normal] (p : Subcharacter G A)
    (hker : defKerCond N p) : Subcharacter (G ⧸ N) A where
  subgroup := p.subgroup.map (QuotientGroup.mk' N); hom := defHom N p hker

lemma defKerCond_conj_iff (N : Subgroup G) [N.Normal] (g : G) (p : Subcharacter G A) :
    defKerCond N (g • p) ↔ defKerCond N p := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hgx : g * (x : G) * g⁻¹ ∈ (g • p).subgroup :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])
    have h1 := h ⟨g * (x : G) * g⁻¹, hgx⟩ (Subgroup.Normal.conj_mem _ hx g)
    rw [Subcharacter.smul_hom_apply] at h1
    exact (congrArg p.hom (Subtype.ext (by group))).symm.trans h1
  · have hgx : g⁻¹ * (x : G) * g ∈ p.subgroup :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.2; rw [Subcharacter.smul_hom_apply]
    exact h ⟨g⁻¹ * (x : G) * g, hgx⟩
      (by simpa [mul_assoc] using Subgroup.Normal.conj_mem _ hx g⁻¹)

lemma defSubcharacter_conj (N : Subgroup G) [N.Normal] (g : G) (p : Subcharacter G A)
    (hker₁ : defKerCond N (g • p)) (hker₂ : defKerCond N p) :
    defSubcharacter N (g • p) hker₁ = (QuotientGroup.mk g : G ⧸ N) • defSubcharacter N p hker₂ := by
  apply Subcharacter.ext
  · ext c; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    simp only [defSubcharacter, Subgroup.mem_map, QuotientGroup.mk'_apply,
      Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hkx⟩
      have hgk : g⁻¹ * k * g ∈ p.subgroup := by
        simpa [MulAut.smul_def, mul_assoc] using hk
      refine ⟨g⁻¹ * k * g, hgk, ?_⟩
      simp only [MulAut.smul_def, MulAut.coe_inv, MulAut.conj_symm_apply,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, hkx]
    · rintro ⟨k, hk, hkx⟩
      let y : G := g * k * g⁻¹
      have hy : (MulAut.conj g)⁻¹ • y ∈ p.subgroup := by
        simpa [y, MulAut.smul_def, mul_assoc] using hk
      refine ⟨y, hy, ?_⟩
      have h1 := congr_arg
        (fun z ↦ (QuotientGroup.mk g : G ⧸ N) * z * (QuotientGroup.mk g)⁻¹) hkx
      simpa [y, MulAut.smul_def, MulAut.coe_inv, MulAut.conj_symm_apply,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc] using h1
  · intro c hc₁ hc₂; have hc₁' : c ∈ (g • p).subgroup.map (QuotientGroup.mk' N) := hc₁
    rcases (Subgroup.mem_map).mp hc₁' with ⟨k, hk, rfl⟩; have hgk : g⁻¹ * k * g ∈ p.subgroup :=
      (Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := MulAut.conj g)).mp hk
    have h1 : (defSubcharacter N (g • p) hker₁).hom ⟨QuotientGroup.mk' N k, hc₁⟩ =
        (g • p).hom ⟨k, hk⟩ := defHom_apply_mk N (g • p) hker₁ hk hc₁
    rw [h1, Subcharacter.smul_hom_apply, Subcharacter.smul_hom_apply]
    have hmem2 : QuotientGroup.mk (g⁻¹ * k * g) ∈ p.subgroup.map (QuotientGroup.mk' N) :=
      ⟨g⁻¹ * k * g, hgk, rfl⟩
    have hc₂' : (QuotientGroup.mk g : G ⧸ N)⁻¹ * QuotientGroup.mk' N k * QuotientGroup.mk g ∈
        (defSubcharacter N p hker₂).subgroup :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hc₂
    have heq : (⟨(QuotientGroup.mk g : G ⧸ N)⁻¹ * QuotientGroup.mk' N k * QuotientGroup.mk g,
        hc₂'⟩ : (defSubcharacter N p hker₂).subgroup) =
        ⟨QuotientGroup.mk (g⁻¹ * k * g), hmem2⟩ := by
      apply Subtype.ext; simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [heq]; exact (defHom_apply_mk N p hker₂ hgk hmem2).symm

/-- Deflation $\mathrm{def}^G_{G/N} : B_R^A(G) \to_R B_R^A(G/N)$, sending
$[K, \psi]_G \mapsto [KN/N, \psi^\pi]_{G/N}$ if $K \cap N \le \ker(\psi)$, else $0$. -/
noncomputable def defAlgMap (R : Type*) [CommRing R] (N : Subgroup G) [N.Normal] :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R (G ⧸ N) A := by
  classical
  exact basisLinearMap (fun p : Subcharacter G A ↦ if hker : defKerCond N p then
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (defSubcharacter N p hker)) else 0)
    (fun p₁ p₂ h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩; have hiff := defKerCond_conj_iff N g p₂
      by_cases h1 : defKerCond N p₂
      · have h2 : defKerCond N (g • p₂) := hiff.mpr h1
        simp only [eq_true h1, eq_true h2, ↓reduceDIte]
        rw [defSubcharacter_conj N g p₂ h2 h1, SubcharacterOrbit.conj_smul_mk]
      · have h2 : ¬defKerCond N (g • p₂) := mt hiff.mp h1
        simp only [eq_false h1, eq_false h2, ↓reduceDIte])

@[simp]
theorem defAlgMap_basis (R : Type*) [CommRing R] (N : Subgroup G) [N.Normal]
    (p : Subcharacter G A) :
    defAlgMap R N (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) =
      let _ := Classical.dec (defKerCond N p); if hker : defKerCond N p then
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (defSubcharacter N p hker))
      else 0 := by
  classical
  exact basisLinearMap_basis _ _ p

/-- Subgroup $\{(gN, g) \mid g \in G\} \le (G/N) \times G$ realizing $\mathrm{def}^G_{G/N}$. -/
def defBisetSubgroup (N : Subgroup G) [N.Normal] : Subgroup ((G ⧸ N) × G) :=
  Subgroup.map ((QuotientGroup.mk' N).prod (MonoidHom.id G)) ⊤

/-- Deflation $\mathrm{def}^G_{G/N}$ agrees with `transitiveBisetAlgMap R (defBisetSubgroup N)`. -/
theorem defAlgMap_eq_transitiveBisetAlgMap (R : Type*) [CommRing R] [Finite G]
    (N : Subgroup G) [N.Normal] (x : FiberedBurnsideAlgebra R G A) :
    defAlgMap R N x = transitiveBisetAlgMap R (defBisetSubgroup N) x := by
  classical
  refine eq_transitiveBisetAlgMap_of_unit (A := A) (defAlgMap R N) (defBisetSubgroup N)
    (fun g ↦ (mem_rightProj_iff _ g).mpr ⟨QuotientGroup.mk g, ⟨g, Subgroup.mem_top g, rfl⟩⟩)
    (fun p ↦ ?_) x; rw [defAlgMap_basis, transitiveBisetDoubleCosetTerm_mk]
  have hiff : defKerCond N p ↔ mackeyKerCond (defBisetSubgroup N) p 1 := by
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · apply h; have hk' : (k : G) ∈ rightKernel (defBisetSubgroup N) := by
        simpa [MulAut.smul_def, mul_assoc] using
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk.1
      rcases (mem_rightKernel_iff _ (k : G)).mp hk' with ⟨g, _, hgk⟩; rw [Prod.mk.injEq] at hgk
      dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply] at hgk
      have : g = k := hgk.2; subst this; exact (QuotientGroup.eq_one_iff _).mp hgk.1
    · apply h; refine ⟨?_, k.2⟩
      change (k : G) ∈ MulAut.conj 1⁻¹ • rightKernel (defBisetSubgroup N)
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_rightKernel_iff]
      exact ⟨(k : G), Subgroup.mem_top _, Prod.ext ((QuotientGroup.eq_one_iff _).mpr hk) (by simp)⟩
  by_cases h1 : defKerCond N p
  · have h2 : mackeyKerCond (defBisetSubgroup N) p 1 := hiff.mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceDIte]; congr 2; apply Subcharacter.ext
    · ext c; change c ∈ p.subgroup.map (QuotientGroup.mk' N) ↔
        c ∈ mackeySubgroup (defBisetSubgroup N) p 1; rw [Subgroup.mem_map, mem_mackeySubgroup_iff]
      refine ⟨fun ⟨g, hgK, hgc⟩ ↦ ⟨g, ⟨g, Subgroup.mem_top g, Prod.ext hgc rfl⟩,
        by simpa using hgK⟩, ?_⟩; rintro ⟨g, ⟨g', _, hgc⟩, hgK⟩; rw [Prod.mk.injEq] at hgc
      dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply] at hgc
      obtain ⟨hgc1, rfl⟩ := hgc; exact ⟨g', by simpa using hgK, hgc1⟩
    · intro c hc₁ hc₂; have hc₁' : c ∈ p.subgroup.map (QuotientGroup.mk' N) := hc₁
      rcases (Subgroup.mem_map).mp hc₁' with ⟨g, hgK, rfl⟩
      have h1' : (defSubcharacter N p h1).hom ⟨QuotientGroup.mk' N g, hc₁⟩ = p.hom ⟨g, hgK⟩ :=
        defHom_apply_mk N p h1 hgK hc₁
      have h2' := mackeyHom_apply_of_mem h2 hc₂ ⟨g, Subgroup.mem_top g, rfl⟩ (by simpa using hgK)
      exact h1'.trans (h2'.trans (congrArg p.hom (Subtype.ext (by simp)))).symm
  · have h2 : ¬mackeyKerCond (defBisetSubgroup N) p 1 := mt hiff.mpr h1
    simp only [eq_false h1, eq_false h2, ↓reduceDIte]

end DeflationOp

/-! ### 3. Isomorphism $\mathrm{iso}(\alpha)$ and Subgroup Conjugation $c_g$ -/

section IsoAndConjOps

variable {G : Type u} {H : Type u₁} {A : Type v} [Group G] [Group H] [CommGroup A]

/-- Transport an $A$-subcharacter $(K, \varphi)$ of $G$ along a group isomorphism
$\alpha : G \simeq^* H$ to $(\alpha(K), \varphi \circ \alpha^{-1}|_{\alpha(K)})$. -/
noncomputable def isoSubcharacter (α : G ≃* H) (p : Subcharacter G A) : Subcharacter H A where
  subgroup := p.subgroup.map α.toMonoidHom
  hom := p.hom.comp (subgroupMapEquiv α.toMonoidHom α.injective p.subgroup).symm.toMonoidHom

lemma isoSubcharacter_conj (α : G ≃* H) (g : G) (p : Subcharacter G A) :
    isoSubcharacter α (g • p) = α g • isoSubcharacter α p := by
  apply Subcharacter.ext
  · ext h; simp only [isoSubcharacter, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨g⁻¹ * x * g, by simpa [MulAut.smul_def, mul_assoc] using hx,
        by simp [map_mul, map_inv, mul_assoc]⟩
    · rintro ⟨x, hx, hgx⟩; exact ⟨g * x * g⁻¹, by simpa [MulAut.smul_def, mul_assoc] using hx,
        by simpa [map_mul, map_inv, mul_assoc] using congr_arg (fun z ↦ α g * z * (α g)⁻¹) hgx⟩
  · intro h hh₁ hh₂; have hh₁' : h ∈ (g • p).subgroup.map α.toMonoidHom := hh₁
    rcases (Subgroup.mem_map).mp hh₁' with ⟨x, hx, rfl⟩; have hgx : g⁻¹ * x * g ∈ p.subgroup :=
      (Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := MulAut.conj g)).mp hx
    have heq1 := subgroupMapEquiv_symm_apply α.toMonoidHom α.injective (g • p).subgroup hx hh₁
    have lhs_eq : (isoSubcharacter α (g • p)).hom ⟨α.toMonoidHom x, hh₁⟩ = (g • p).hom ⟨x, hx⟩ :=
      congrArg (g • p).hom heq1
    have hconj_mem : (α g)⁻¹ * α.toMonoidHom x * α g ∈ (isoSubcharacter α p).subgroup :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh₂
    have hconj_eq : α.toMonoidHom (g⁻¹ * x * g) = (α g)⁻¹ * α.toMonoidHom x * α g := by
      simp [map_mul, map_inv, mul_assoc]
    have heq2 : (subgroupMapEquiv α.toMonoidHom α.injective p.subgroup).symm
        ⟨(α g)⁻¹ * α.toMonoidHom x * α g, hconj_mem⟩ = ⟨g⁻¹ * x * g, hgx⟩ := by
      have hsub : (⟨(α g)⁻¹ * α.toMonoidHom x * α g, hconj_mem⟩ :
          p.subgroup.map α.toMonoidHom) = ⟨α.toMonoidHom (g⁻¹ * x * g), ⟨g⁻¹ * x * g, hgx, rfl⟩⟩ :=
        Subtype.ext hconj_eq.symm
      rw [hsub]; exact subgroupMapEquiv_symm_apply α.toMonoidHom α.injective p.subgroup hgx _
    have rhs_eq : (α g • isoSubcharacter α p).hom ⟨α.toMonoidHom x, hh₂⟩ =
        p.hom ⟨g⁻¹ * x * g, hgx⟩ :=
      (Subcharacter.smul_hom_apply (α g) (isoSubcharacter α p) ⟨α.toMonoidHom x, hh₂⟩).trans
        (congrArg p.hom heq2)
    exact lhs_eq.trans ((Subcharacter.smul_hom_apply g p ⟨x, hx⟩).trans rhs_eq.symm)

lemma isoSubcharacter_symm_self (α : G ≃* H) (p : Subcharacter G A) :
    isoSubcharacter α.symm (isoSubcharacter α p) = p := by
  apply Subcharacter.ext
  · ext g; simp [isoSubcharacter]
  · intro g hg₁ hg₂; have hgα : α g ∈ (isoSubcharacter α p).subgroup := ⟨g, hg₂, rfl⟩
    have hsub : (⟨g, hg₁⟩ : (isoSubcharacter α p).subgroup.map α.symm.toMonoidHom) =
        ⟨α.symm.toMonoidHom (α g), ⟨α g, hgα, rfl⟩⟩ :=
      Subtype.ext (α.symm_apply_apply g).symm
    have heq1 : (subgroupMapEquiv α.symm.toMonoidHom α.symm.injective
        (isoSubcharacter α p).subgroup).symm ⟨g, hg₁⟩ = ⟨α g, hgα⟩ := by
      rw [hsub]; exact subgroupMapEquiv_symm_apply α.symm.toMonoidHom α.symm.injective _ hgα _
    have heq2 : (subgroupMapEquiv α.toMonoidHom α.injective p.subgroup).symm ⟨α g, hgα⟩ =
        ⟨g, hg₂⟩ :=
      subgroupMapEquiv_symm_apply α.toMonoidHom α.injective p.subgroup hg₂ hgα
    exact (congrArg (p.hom.comp
      (subgroupMapEquiv α.toMonoidHom α.injective p.subgroup).symm.toMonoidHom) heq1).trans
      (congrArg p.hom heq2)

/-- Underlying $R$-linear transport map $B_R^A(G) \to_R B_R^A(H)$ induced by
$\alpha : G \simeq^* H$. -/
noncomputable def isoLinearMap (R : Type*) [CommRing R] (α : G ≃* H) :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R H A :=
  subcharBasisMap (isoSubcharacter α) fun _ _ h ↦ by
    rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
    exact MulAction.orbitRel_apply.mpr ⟨α g, (isoSubcharacter_conj α g _).symm⟩

/-- The $R$-algebra isomorphism $\mathrm{iso}(\alpha) : B_R^A(G) \simeq_{R\text{-alg}} B_R^A(H)$
induced by a group isomorphism $\alpha : G \simeq^* H$. -/
noncomputable def isoAlgEquiv (R : Type*) [CommRing R] [Finite G] [Finite H] (α : G ≃* H) :
    FiberedBurnsideAlgebra R G A ≃ₐ[R] FiberedBurnsideAlgebra R H A :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := isoLinearMap R α, invFun := isoLinearMap R α.symm,
      left_inv := fun a ↦ by
        change isoLinearMap R α.symm (isoLinearMap R α a) = a
        rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum, map_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        induction o using SubcharacterOrbit.ind with | h p =>
        simp only [map_smul, isoLinearMap, subcharBasisMap_basis]
        congr 3; exact isoSubcharacter_symm_self α p
      right_inv := fun b ↦ by
        change isoLinearMap R α (isoLinearMap R α.symm b) = b
        rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, map_sum, map_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        induction o using SubcharacterOrbit.ind with | h q =>
        simp only [map_smul, isoLinearMap, subcharBasisMap_basis]
        congr 3; simpa using isoSubcharacter_symm_self α.symm q }
    (subcharBasisMap_one (isoSubcharacter α)
      (fun _ _ h ↦ by
        rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
        exact MulAction.orbitRel_apply.mpr ⟨α g, (isoSubcharacter_conj α g _).symm⟩)
      (Subcharacter.ext
        (by ext h; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨α.symm h, Subgroup.mem_top _, by simp⟩⟩)
        fun _ _ _ ↦ rfl))
    (subcharBasisMap_mul_of_equiv (R := R) (isoSubcharacter α)
      (fun _ _ h ↦ by
        rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
        exact MulAction.orbitRel_apply.mpr ⟨α g, (isoSubcharacter_conj α g _).symm⟩) fun p₁ p₂ ↦ by
      let eDC : DoubleCoset.Quotient p₁.subgroup p₂.subgroup ≃
          DoubleCoset.Quotient (isoSubcharacter α p₁).subgroup (isoSubcharacter α p₂).subgroup :=
        { toFun := Quotient.map' α (fun g₁ g₂ hrel ↦ by
            obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.rel_iff.mp hrel
            exact DoubleCoset.rel_iff.mpr ⟨α k₁, ⟨k₁, hk₁, rfl⟩, α k₂, ⟨k₂, hk₂, rfl⟩,
              by simp [map_mul]⟩),
          invFun := Quotient.map' α.symm (fun h₁ h₂ hrel ↦ by
            obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := DoubleCoset.rel_iff.mp hrel
            rcases hu₁ with ⟨k₁, hk₁, rfl⟩; rcases hu₂ with ⟨k₂, hk₂, rfl⟩
            exact DoubleCoset.rel_iff.mpr ⟨k₁, hk₁, k₂, hk₂, by simp [map_mul]⟩),
          left_inv := fun d ↦ Quotient.inductionOn' d fun g ↦ by
            change DoubleCoset.mk p₁.subgroup p₂.subgroup (α.symm (α g)) =
              DoubleCoset.mk p₁.subgroup p₂.subgroup g; simp
          right_inv := fun d ↦ Quotient.inductionOn' d fun h ↦ by
            change DoubleCoset.mk (isoSubcharacter α p₁).subgroup (isoSubcharacter α p₂).subgroup
                (α (α.symm h)) =
              DoubleCoset.mk (isoSubcharacter α p₁).subgroup (isoSubcharacter α p₂).subgroup h
            simp }
      refine ⟨eDC, fun d ↦ Quotient.inductionOn' d fun g ↦ by
        change subcharBasisMap (isoSubcharacter α) _
            (FiberedBurnsideAlgebra.basis (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂
              (DoubleCoset.mk p₁.subgroup p₂.subgroup g))) =
          FiberedBurnsideAlgebra.basis (FiberedBurnsideAlgebra.doubleCosetTerm
            (isoSubcharacter α p₁) (isoSubcharacter α p₂)
            (DoubleCoset.mk (isoSubcharacter α p₁).subgroup (isoSubcharacter α p₂).subgroup (α g)))
        rw [FiberedBurnsideAlgebra.doubleCosetTerm_mk, FiberedBurnsideAlgebra.doubleCosetTerm_mk,
          subcharBasisMap_basis]; congr 2; apply Subcharacter.ext
        · ext h; simp only [isoSubcharacter, Subgroup.mem_inf,
            Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
            MulAut.coe_inv, MulAut.conj_symm_apply]
          refine ⟨fun ⟨x, ⟨hx₁, hx₂⟩, hxh⟩ ↦ ⟨⟨x, hx₁, hxh⟩,
              ⟨g⁻¹ * x * g, hx₂, by simp [← hxh, map_mul, map_inv, mul_assoc]⟩⟩,
            fun ⟨⟨x, hx₁, hxh⟩, ⟨y, hy₂, hgy⟩⟩ ↦ by
              have hy_eq : y = g⁻¹ * x * g := by
                apply α.injective
                calc α y = (α g)⁻¹ * h * α g := hgy
                  _ = (α g)⁻¹ * α x * α g := by rw [← hxh]
                  _ = α (g⁻¹ * x * g) := by simp [map_mul, map_inv, mul_assoc]
              subst hy_eq; exact ⟨x, ⟨hx₁, hy₂⟩, hxh⟩⟩
        · intro h hh₁ hh₂
          have hh₁' : h ∈ (p₁.subgroup ⊓ MulAut.conj g • p₂.subgroup).map α.toMonoidHom := hh₁
          rcases (Subgroup.mem_map).mp hh₁' with ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
          have hx₂' : g⁻¹ * x * g ∈ p₂.subgroup := by
            simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx₂
          have h0 : ((subgroupMapEquiv α.toMonoidHom α.injective
              (p₁.subgroup ⊓ MulAut.conj g • p₂.subgroup)).symm ⟨α.toMonoidHom x, hh₁⟩ : G) = x :=
            congrArg Subtype.val (subgroupMapEquiv_symm_apply α.toMonoidHom α.injective
              (p₁.subgroup ⊓ MulAut.conj g • p₂.subgroup) ⟨hx₁, hx₂⟩ hh₁)
          have h1 : ((subgroupMapEquiv α.toMonoidHom α.injective p₁.subgroup).symm
              ⟨α.toMonoidHom x, hh₂.1⟩ : G) = x :=
            congrArg Subtype.val
              (subgroupMapEquiv_symm_apply α.toMonoidHom α.injective p₁.subgroup hx₁ hh₂.1)
          have h2_val : ((subgroupMapEquiv α.toMonoidHom α.injective p₂.subgroup).symm
              ⟨(α g)⁻¹ * α x * α g,
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh₂.2⟩ : G) =
              g⁻¹ * x * g := by
            have heq2 := subgroupMapEquiv_symm_apply α.toMonoidHom α.injective p₂.subgroup hx₂'
              (show α.toMonoidHom (g⁻¹ * x * g) ∈ p₂.subgroup.map α.toMonoidHom from
                ⟨g⁻¹ * x * g, hx₂', rfl⟩)
            have hsub_arg : (⟨(α g)⁻¹ * α x * α g,
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh₂.2⟩ :
                p₂.subgroup.map α.toMonoidHom) =
                ⟨α.toMonoidHom (g⁻¹ * x * g), ⟨g⁻¹ * x * g, hx₂', rfl⟩⟩ :=
              Subtype.ext (by simp [map_mul, map_inv, mul_assoc])
            change ((subgroupMapEquiv α.toMonoidHom α.injective p₂.subgroup).symm _ : G) = _
            rw [hsub_arg]
            exact congrArg Subtype.val heq2
          simp only [isoSubcharacter]
          refine congrArg₂ (· * ·)
            (congrArg p₁.hom (Subtype.ext (h0.trans h1.symm)))
            (congrArg p₂.hom (Subtype.ext ?_))
          change g⁻¹ * ((subgroupMapEquiv α.toMonoidHom α.injective
              (p₁.subgroup ⊓ MulAut.conj g • p₂.subgroup)).symm ⟨α.toMonoidHom x, hh₁⟩ : G) * g =
            ((subgroupMapEquiv α.toMonoidHom α.injective p₂.subgroup).symm
              ⟨(α g)⁻¹ * α x * α g,
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh₂.2⟩ : G)
          rw [h0, h2_val]⟩)

@[simp]
theorem isoAlgEquiv_basis (R : Type*) [CommRing R] [Finite G] [Finite H] (α : G ≃* H)
    (p : Subcharacter G A) : isoAlgEquiv R α (FiberedBurnsideAlgebra.basis
      (SubcharacterOrbit.mk p)) = FiberedBurnsideAlgebra.basis
        (SubcharacterOrbit.mk (isoSubcharacter α p)) := by
  dsimp only [isoAlgEquiv, isoLinearMap]
  rw [AlgEquiv.ofLinearEquiv_apply]
  exact subcharBasisMap_basis (R := R) (isoSubcharacter α)
    (fun _ _ h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      exact MulAction.orbitRel_apply.mpr ⟨α g, (isoSubcharacter_conj α g _).symm⟩) p

/-- Subgroup $\{(\alpha(g), g) \mid g \in G\} \le H \times G$ realizing $\mathrm{iso}(\alpha)$. -/
def isoBisetSubgroup (α : G ≃* H) : Subgroup (H × G) :=
  Subgroup.map (α.toMonoidHom.prod (MonoidHom.id G)) ⊤

/-- $\mathrm{iso}(\alpha)$ agrees with `transitiveBisetAlgMap R (isoBisetSubgroup α)`. -/
theorem isoAlgEquiv_toLinearMap_eq_transitiveBisetAlgMap (R : Type*) [CommRing R]
    [Finite G] [Finite H] (α : G ≃* H) :
    (isoAlgEquiv (A := A) R α).toLinearMap =
      transitiveBisetAlgMap (A := A) R (isoBisetSubgroup α) := by
  refine LinearMap.ext (eq_transitiveBisetAlgMap_of_unit (A := A) (isoAlgEquiv R α).toLinearMap
    (isoBisetSubgroup α) (fun g ↦ (mem_rightProj_iff _ g).mpr ⟨α g, ⟨g, Subgroup.mem_top g, rfl⟩⟩)
    fun p ↦ ?_); change isoAlgEquiv R α (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) = _
  rw [isoAlgEquiv_basis, transitiveBisetDoubleCosetTerm_mk]
  have hker : mackeyKerCond (isoBisetSubgroup α) p 1 := by
    intro k hk; have hk' : (k : G) ∈ rightKernel (isoBisetSubgroup α) := by
      simpa [MulAut.smul_def, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk.1
    rcases (mem_rightKernel_iff _ (k : G)).mp hk' with ⟨g, _, hgk⟩; rw [Prod.mk.injEq] at hgk
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom] at hgk
    have hg_eq : g = k := hgk.2; subst hg_eq
    have hk1 : k = 1 := Subtype.ext (α.injective (hgk.1.trans (map_one α).symm)); simp [hk1]
  simp only [eq_true hker, ↓reduceDIte]; congr 2; apply Subcharacter.ext
  · ext h; change h ∈ p.subgroup.map α.toMonoidHom ↔ h ∈ mackeySubgroup (isoBisetSubgroup α) p 1
    rw [Subgroup.mem_map, mem_mackeySubgroup_iff]
    refine ⟨fun ⟨g, hgK, hgh⟩ ↦ ⟨g, ⟨g, Subgroup.mem_top g, Prod.ext hgh rfl⟩,
      by simpa using hgK⟩, ?_⟩
    rintro ⟨g, ⟨g', _, hgh⟩, hgK⟩; rw [Prod.mk.injEq] at hgh
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom] at hgh
    obtain ⟨hgh1, rfl⟩ := hgh; exact ⟨g', by simpa using hgK, hgh1⟩
  · intro h hh₁ hh₂; have hh₁' : h ∈ p.subgroup.map α.toMonoidHom := hh₁
    rcases (Subgroup.mem_map).mp hh₁' with ⟨g, hgK, rfl⟩
    change (isoSubcharacter α p).hom ⟨α.toMonoidHom g, hh₁⟩ =
      mackeyHom (isoBisetSubgroup α) p 1 hker ⟨α.toMonoidHom g, hh₂⟩
    rw [mackeyHom_apply_of_mem hker hh₂ ⟨g, Subgroup.mem_top g, rfl⟩ (by simpa using hgK)]
    have heq := subgroupMapEquiv_symm_apply α.toMonoidHom α.injective p.subgroup hgK hh₁
    change p.hom ((subgroupMapEquiv α.toMonoidHom α.injective p.subgroup).symm
      ⟨α.toMonoidHom g, hh₁⟩) = _
    rw [heq]; exact congrArg p.hom (Subtype.ext (by simp))

/-- Conjugate $(K, \varphi)$ of $H \le G$ by $g \in G$ to $({}^g K, {}^g \varphi)$ of ${}^g H$. -/
noncomputable def conjSubcharacter (H : Subgroup G) (g : G) (p : Subcharacter H A) :
    Subcharacter (MulAut.conj g • H : Subgroup G) A :=
  isoSubcharacter (conjSubgroupMulEquiv H g) p

/-- Subgroup conjugation $c_g : B_R^A(H) \simeq_{R\text{-alg}} B_R^A({}^g H)$ sending
$[K, \varphi]_H \mapsto [{}^g K, {}^g \varphi]_{{}^g H}$ for $H \le G$ and $g \in G$. -/
noncomputable def conjAlgEquiv (R : Type*) [CommRing R] (H : Subgroup G) [Finite H] [Finite G]
    (g : G) : FiberedBurnsideAlgebra R H A ≃ₐ[R]
      FiberedBurnsideAlgebra R (MulAut.conj g • H : Subgroup G) A :=
  isoAlgEquiv R (conjSubgroupMulEquiv H g)

@[simp]
theorem conjAlgEquiv_basis (R : Type*) [CommRing R] (H : Subgroup G) [Finite H] [Finite G] (g : G)
    (p : Subcharacter H A) : conjAlgEquiv R H g (FiberedBurnsideAlgebra.basis
      (SubcharacterOrbit.mk p)) = FiberedBurnsideAlgebra.basis
        (SubcharacterOrbit.mk (conjSubcharacter H g p)) :=
  isoAlgEquiv_basis R (A := A) (conjSubgroupMulEquiv H g) p

end IsoAndConjOps
end Papers.arxiv_2406_14513
