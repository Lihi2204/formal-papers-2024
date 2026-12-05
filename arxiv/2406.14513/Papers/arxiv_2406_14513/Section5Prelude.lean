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

public import Papers.arxiv_2406_14513.Section5Criterion
public import PaperLib.GroupTheory.Abelianization.TorsionDuality
public import PaperLib.GroupTheory.Subgroup.MobiusIndex

import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Section 5 (Part 2): Müller's Restriction Lemma, HIO Theorem 4.5, and Twisted Elements

This module formalizes the remaining preparatory ingredients of Section 5 of Benjamín García and
Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 482–545):

1. **Generalized Müller restriction lemma** (Lemma 5.3, `\thlabel{MullerLemma}`, lines 484–504):
   - `mullerLemma_part1`, `mullerLemma_part2`, and `mullerLemma_part3`: image isomorphism
     $\mathrm{Im}(\mathrm{res}^G_H) \simeq^* H G^{[n]} / G^{[n]}$, fiber cardinality
     $[G : H G^{[n]}]$, and fiber character sum evaluation on $H G^{[n]}$ and outside it.
2. **Hawkes–Isaacs–Özaydin Theorem 4.5** (Lemma 5.4, `\thlabel{Rota}`, lines 508–510):
   - `hawkesIsaacsOzaydin_thm45`: $[N_G(H) : H] \mid \mu(H, G) [G : H G']_0$.
3. **Twisted elements $x_\lambda$ and $y_g$** (Equations 10–14, lines 512–545):
   - `twistedTopElement` ($x_\lambda$), `ghostCoeff_markAlgHom_twistedTopElement` (Equation 12),
     `ghostIntegralTopIdempotent` ($y_g$), and
     `index_exponentResidual_smul_primitiveIdempotent_top_eq_sum` /
     `markAlgHom_index_exponentResidual_smul_primitiveIdempotent_top` (Equation 14).

## Source correspondence

- `main.tex` (`\S 5`, lines 482–545):
  - `mullerLemma_part1`, `mullerLemma_part2`, `mullerLemma_part3`:
    Lemma 5.3 (`\thlabel{MullerLemma}`, lines 484–504).
  - `hawkesIsaacsOzaydin_thm45`: Lemma 5.4 (`\thlabel{Rota}`, lines 508–510).
  - `twistedTopElement`, `ghostCoeff_markAlgHom_twistedTopElement`,
    `ghostIntegralTopIdempotent`,
    `index_exponentResidual_smul_primitiveIdempotent_top_eq_sum`,
    `markAlgHom_index_exponentResidual_smul_primitiveIdempotent_top`:
    Equations (10)–(14), lines 512–545.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Generalized Müller Restriction Lemma (Lemma 5.3, `\thlabel{MullerLemma}`) -/

section MullerLemma

/-- **Lemma 5.3 (1)** (`\thlabel{MullerLemma}`, cyclic group form): for a finite group $G$,
$H \le G$, $n \ge 1$, and cyclic $C$ of order $n$, the image of restriction
$\mathrm{res}^G_H : \mathrm{Hom}(G, C) \to^* \mathrm{Hom}(H, C)$ is isomorphic to
$H G^{[n]} / G^{[n]}$. -/
theorem mullerLemma_part1_cyclic {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    (H : Subgroup G) {n : ℕ} [NeZero n] (C : Type*) [CommGroup C] [IsCyclic C]
    (hC : Nat.card C = n) :
    Nonempty ((MonoidHom.domRestrictHom H C).range ≃*
      (↥(H ⊔ Subgroup.exponentResidual G n) ⧸
        (Subgroup.exponentResidual G n).subgroupOf (H ⊔ Subgroup.exponentResidual G n))) := by
  obtain ⟨e₁⟩ := MonoidHom.nonempty_range_domRestrictHom_cyclic_mulEquiv_map H hC
  let f : ↥(H ⊔ Subgroup.exponentResidual G n) →* G ⧸ Subgroup.exponentResidual G n :=
    (QuotientGroup.mk' (Subgroup.exponentResidual G n)).comp
      (H ⊔ Subgroup.exponentResidual G n).subtype
  have hker : f.ker =
      (Subgroup.exponentResidual G n).subgroupOf (H ⊔ Subgroup.exponentResidual G n) := by
    ext ⟨x, hx⟩; simp [f, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hrng : f.range = H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases (Subgroup.mem_sup_of_normal_right).mp hx with ⟨h, hh, r, hr, rfl⟩
      refine ⟨h, hh, ?_⟩
      simp [f, hr]
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨⟨h, Subgroup.mem_sup_left hh⟩, rfl⟩
  let e₂ : (↥(H ⊔ Subgroup.exponentResidual G n) ⧸
      (Subgroup.exponentResidual G n).subgroupOf (H ⊔ Subgroup.exponentResidual G n)) ≃*
      ↥(H.map (QuotientGroup.mk' (Subgroup.exponentResidual G n))) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrng))
  exact ⟨e₁.trans e₂.symm⟩

/-- **Lemma 5.3 (1)** (`\thlabel{MullerLemma}`): for $C_n = (\mathbb{K}^\times)_n$ with
`[HasEnoughRootsOfUnity K n]` and $n \ne 0$,
$\mathrm{Im}(\mathrm{res}^G_H : \mathrm{Hom}(G, C_n) \to^* \mathrm{Hom}(H, C_n)) \simeq^*
H G^{[n]} / G^{[n]}$. -/
theorem mullerLemma_part1 {G K : Type*} [Group G] [Finite (Group.Abelianization G)]
    (H : Subgroup G) [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    Nonempty ((MonoidHom.domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range ≃*
      (↥(H ⊔ Subgroup.exponentResidual G n) ⧸
        (Subgroup.exponentResidual G n).subgroupOf (H ⊔ Subgroup.exponentResidual G n))) :=
  have _ : IsCyclic ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity K n
  mullerLemma_part1_cyclic H ↥(Subgroup.nTorsion Kˣ n)
    (Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity K n)

/-- **Lemma 5.3 (2)** (`\thlabel{MullerLemma}`, cyclic group form): for $\psi$ in the image of
$\mathrm{res}^G_H : \mathrm{Hom}(G, C) \to^* \mathrm{Hom}(H, C)$, the fiber
$\{\phi \in \mathrm{Hom}(G, C) \mid \phi|_H = \psi\}$ has cardinality $[G : H G^{[n]}]$. -/
theorem mullerLemma_part2_cyclic {G : Type*} [Group G] [Finite (Group.Abelianization G)]
    (H : Subgroup G) {n : ℕ} [NeZero n] (C : Type*) [CommGroup C] [IsCyclic C]
    (hC : Nat.card C = n) {ψ : H →* C} (hψ : ψ ∈ (MonoidHom.domRestrictHom H C).range) :
    Nat.card {φ : G →* C // φ.comp H.subtype = ψ} =
      (H ⊔ Subgroup.exponentResidual G n).index :=
  MonoidHom.card_fiber_domRestrictHom_cyclic H hC hψ

/-- **Lemma 5.3 (2)** (`\thlabel{MullerLemma}`): for $C_n = (\mathbb{K}^\times)_n$ and
$\psi \in \mathrm{Im}(\mathrm{res}^G_H)$,
$\lvert \{\phi \in \mathrm{Hom}(G, C_n) \mid \phi|_H = \psi\} \rvert = [G : H G^{[n]}]$. -/
theorem mullerLemma_part2 {G K : Type*} [Group G] [Finite (Group.Abelianization G)]
    (H : Subgroup G) [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    {ψ : H →* ↥(Subgroup.nTorsion Kˣ n)}
    (hψ : ψ ∈ (MonoidHom.domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range) :
    Nat.card {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.comp H.subtype = ψ} =
      (H ⊔ Subgroup.exponentResidual G n).index :=
  MonoidHom.card_fiber_domRestrictHom_nTorsion H n hψ

/-- Canonical extension $\psi' : H G^{[n]} \to^* (\mathbb{K}^\times)_n$ of a character
$\psi \in \mathrm{Im}(\mathrm{res}^G_H)$ vanishing on $G^{[n]}$. -/
noncomputable def mullerExtension {G K : Type*} [Group G] (H : Subgroup G) [CommMonoid K]
    (n : ℕ) {ψ : H →* ↥(Subgroup.nTorsion Kˣ n)}
    (hψ : ψ ∈ (MonoidHom.domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range) :
    ↥(H ⊔ Subgroup.exponentResidual G n) →* ↥(Subgroup.nTorsion Kˣ n) :=
  (Classical.choose hψ).domRestrict (H ⊔ Subgroup.exponentResidual G n)

/-- On $H$, `mullerExtension` agrees with $\psi$. -/
@[simp] theorem mullerExtension_apply_of_mem_left {G K : Type*} [Group G] (H : Subgroup G)
    [CommMonoid K] (n : ℕ) {ψ : H →* ↥(Subgroup.nTorsion Kˣ n)}
    (hψ : ψ ∈ (MonoidHom.domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range)
    {h : G} (hh : h ∈ H) :
    mullerExtension H n hψ ⟨h, Subgroup.mem_sup_left hh⟩ = ψ ⟨h, hh⟩ :=
  DFunLike.congr_fun (Classical.choose_spec hψ) ⟨h, hh⟩

/-- On $G^{[n]}$, `mullerExtension` evaluates to $1$. -/
@[simp] theorem mullerExtension_apply_of_mem_right {G K : Type*} [Group G] (H : Subgroup G)
    [CommMonoid K] (n : ℕ) {ψ : H →* ↥(Subgroup.nTorsion Kˣ n)}
    (hψ : ψ ∈ (MonoidHom.domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range)
    {r : G} (hr : r ∈ Subgroup.exponentResidual G n) :
    mullerExtension H n hψ ⟨r, Subgroup.mem_sup_right hr⟩ = 1 := by
  have hker : Subgroup.exponentResidual G n ≤ (Classical.choose hψ).ker :=
    (Subgroup.exponentResidual_le_ker_iff (Classical.choose hψ)).mpr fun g ↦
      Subtype.ext (Subgroup.mem_nTorsion_iff.mp ((Classical.choose hψ) g).2)
  exact MonoidHom.mem_ker.mp (hker hr)

/-- **Lemma 5.3 (3)** (`\thlabel{MullerLemma}`): for $\psi \in \mathrm{Im}(\mathrm{res}^G_H)$
and $g \in G$, summing $\phi(g)$ over $\{\phi \in \mathrm{Hom}(G, C_n) \mid \phi|_H = \psi\}$
yields $[G : H G^{[n]}] \psi'(g)$ if $g \in H G^{[n]}$ and $0$ otherwise. -/
theorem mullerLemma_part3 {G K : Type*} [Group G] [Finite (Group.Abelianization G)]
    (H : Subgroup G) [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    {ψ : H →* ↥(Subgroup.nTorsion Kˣ n)}
    (hψ : ψ ∈ (MonoidHom.domRestrictHom H ↥(Subgroup.nTorsion Kˣ n)).range) (g : G)
    [Decidable (g ∈ H ⊔ Subgroup.exponentResidual G n)]
    [Fintype {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.comp H.subtype = ψ}] :
    (∑ φ : {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.comp H.subtype = ψ},
      ((φ.1 g : Kˣ) : K)) =
      if hg : g ∈ H ⊔ Subgroup.exponentResidual G n then
        ((H ⊔ Subgroup.exponentResidual G n).index : K) *
          ((mullerExtension H n hψ ⟨g, hg⟩ : Kˣ) : K)
      else 0 := by
  classical
  have hsum :
      (∑ φ : {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.comp H.subtype = ψ},
        ((φ.1 g : Kˣ) : K)) =
      if g ∈ H ⊔ Subgroup.exponentResidual G n then
        ((H ⊔ Subgroup.exponentResidual G n).index : K) *
          ((Classical.choose hψ g : Kˣ) : K)
      else 0 := by
    let φ₀ := Classical.choose hψ
    have hφ₀ : φ₀.domRestrict H = ψ := Classical.choose_spec hψ
    let eFib : {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.comp H.subtype = ψ} ≃
        {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.domRestrict H = φ₀.domRestrict H} :=
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.trans hφ₀.symm⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.trans hφ₀⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfin : Finite {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.domRestrict H = φ₀.domRestrict H} :=
      Finite.of_equiv _ eFib
    let _ := Fintype.ofFinite
      {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.domRestrict H = φ₀.domRestrict H}
    refine (Fintype.sum_equiv eFib
      (fun φ : {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.comp H.subtype = ψ} ↦
        ((φ.1 g : Kˣ) : K))
      (fun φ : {φ : G →* ↥(Subgroup.nTorsion Kˣ n) // φ.domRestrict H = φ₀.domRestrict H} ↦
        ((φ.1 g : Kˣ) : K))
      (fun _ ↦ rfl)).trans ?_
    exact MonoidHom.sum_fiber_domRestrictHom_nTorsion_eq_ite H n φ₀ g
  rw [hsum]
  by_cases hg : g ∈ H ⊔ Subgroup.exponentResidual G n
  · simp only [hg, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [hg, ↓reduceDIte, ↓reduceIte]

end MullerLemma

/-! ### 2. Hawkes–Isaacs–Özaydin Theorem 4.5 (Lemma 5.4, `\thlabel{Rota}`) -/

section HawkesIsaacsOzaydinLemma

/-- **Lemma 5.4** (`\thlabel{Rota}`, Hawkes–Isaacs–Özaydin Theorem 4.5): for any subgroup
$H \le G$ of a finite group $G$, $[N_G(H) : H]$ divides $\mu(H, G) [G : H G']_0$ in $\mathbb{Z}$. -/
theorem hawkesIsaacsOzaydin_thm45 {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)] (H : Subgroup G) :
    (H.relIndex (Subgroup.normalizer (H : Set G)) : ℤ) ∣
      IncidenceAlgebra.mu ℤ H (⊤ : Subgroup G) *
        (UniqueFactorizationMonoid.radical (H ⊔ _root_.commutator G).index : ℤ) :=
  Subgroup.relIndex_normalizer_dvd_mu_mul_radical_index H

end HawkesIsaacsOzaydinLemma

/-! ### 3. Twisted Elements $x_\lambda$ and $y_g$ (Equations 10–14) -/

section TwistedElementsDefs

/-- Evaluation character $\mathrm{ev}_h : \mathrm{Hom}(H, (\mathbb{K}^\times)_n) \to^*
\mathbb{K}^\times$ sending $\phi \mapsto \phi(h)$. -/
def evalSubgroupHom {G : Type u} [Group G] (K : Type*) [CommMonoid K] (n : ℕ)
    (H : Subgroup G) (h : H) :
    (H →* ↥(Subgroup.nTorsion Kˣ n)) →* Kˣ where
  toFun φ := (φ h : Kˣ)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation character $\mathrm{ev}_g : \mathrm{Hom}(\top, (\mathbb{K}^\times)_n) \to^*
\mathbb{K}^\times$ at the top subgroup $\top \le G$. -/
def evalTopHom (K : Type*) (G : Type u) [CommMonoid K] [Group G] (n : ℕ) (g : G) :
    ((⊤ : Subgroup G) →* ↥(Subgroup.nTorsion Kˣ n)) →* Kˣ :=
  evalSubgroupHom K n ⊤ ⟨g, Subgroup.mem_top g⟩

@[simp] theorem evalTopHom_apply (K : Type*) (G : Type u) [CommMonoid K] [Group G] (n : ℕ)
    (g : G) (ψ : (⊤ : Subgroup G) →* ↥(Subgroup.nTorsion Kˣ n)) :
    evalTopHom K G n g ψ = (ψ ⟨g, Subgroup.mem_top g⟩ : Kˣ) := rfl

/-- The trivial $1$-torsion group `nTorsion Unit m` has exponent $1$, so any field $K$ has enough
roots of unity of that exponent. -/
lemma hasEnoughRootsOfUnity_nTorsion_unit (K : Type*) [Field K] (m : ℕ) :
    HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion Unit m)) := by
  have hexp : Monoid.exponent ↥(Subgroup.nTorsion Unit m) = 1 :=
    Nat.dvd_one.mp (Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ Subsingleton.elim _ _)
  rw [hexp]
  infer_instance

/-- Every field with enough $n$-th roots of unity ($n \ne 0$) also has enough roots of unity of
exponent $\mathrm{exp}(((\mathbb{K}^\times)_n)_{\mathrm{exp}(G)})$. -/
lemma hasEnoughRootsOfUnity_nTorsion_units_exp (K : Type*) (G : Type u) [Field K] [Group G]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    HasEnoughRootsOfUnity K
      (Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G))) := by
  have hdvd :
      Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G)) ∣ n :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦
      Subtype.ext (Subtype.ext (Subgroup.mem_nTorsion_iff.mp x.1.2))
  exact HasEnoughRootsOfUnity.of_dvd K hdvd

/-- The twisted element $x_\lambda := \sum_{H \in [\mathcal{S}_G]} a_H [H, \lambda|_H]_G \in
B_{\mathbb{K}}^{C_n}(G)$ associated to $\lambda \in \mathrm{Hom}(G, C_n)$ and the top primitive
idempotent $e^G_G = \sum_{H \in [\mathcal{S}_G]} a_H [G/H] \in B_{\mathbb{K}}(G)$. -/
noncomputable def twistedTopElement (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) (lam : G →* ↥(Subgroup.nTorsion Kˣ n)) :
    FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n) :=
  let _ : Finite (SubcharacterOrbit G Unit) :=
    Finite.of_surjective SubcharacterOrbit.mk Quotient.mk_surjective
  let _ := Fintype.ofFinite (SubcharacterOrbit G Unit)
  let _ := hasEnoughRootsOfUnity_nTorsion_unit K (Monoid.exponent G)
  let eGG : FiberedBurnsideAlgebra K G Unit := primitiveIdempotent K G Unit ⟨⊤, 1⟩
  ∑ o : SubcharacterOrbit G Unit,
    (eGG.coeff o) •
      FiberedBurnsideAlgebra.basis
        (SubcharacterOrbit.mk ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩)

/-- The ghost element $y_g := \rho\left(\sum_{\lambda \in \mathrm{Hom}(G, C_n)}
\overline{\lambda(g)} x_\lambda\right) \in \widetilde{B_{\mathbb{K}}^{C_n}}(G)$. -/
noncomputable def ghostIntegralTopIdempotent (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (g : G) :
    GhostRing K G ↥(Subgroup.nTorsion Kˣ n) :=
  let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite (G →* ↥(Subgroup.nTorsion Kˣ n)) :=
    Finite.of_injective (DFunLike.coe : (G →* _) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (G →* ↥(Subgroup.nTorsion Kˣ n))
  ∑ lam : G →* ↥(Subgroup.nTorsion Kˣ n),
    (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ •
      markAlgHom K G ↥(Subgroup.nTorsion Kˣ n) (twistedTopElement K G n lam)

end TwistedElementsDefs

section TwistedElements

variable {K : Type*} {G : Type u} [Field K] [CharZero K] [Group G] [Finite G]

/-- **Equation (12)**: for every $\lambda \in \mathrm{Hom}(G, C_n)$ and every subcharacter
$p = (K', \psi) \in \mathcal{M}_G^{C_n}$, the ghost coefficient of $\rho(x_\lambda)$ at $(K', \psi)$
equals $1$ if $K' = \top$ and $\psi = \lambda|_{K'}$, and $0$ otherwise. -/
@[simp] theorem ghostCoeff_markAlgHom_twistedTopElement (n : ℕ)
    (lam : G →* ↥(Subgroup.nTorsion Kˣ n))
    (p : Subcharacter G ↥(Subgroup.nTorsion Kˣ n)) :
    let _ := Classical.decEq (Subgroup G)
    let _ := Classical.decEq ((p.subgroup →* ↥(Subgroup.nTorsion Kˣ n)))
    ghostCoeff
        (markAlgHom K G ↥(Subgroup.nTorsion Kˣ n) (twistedTopElement K G n lam)) p =
      if p.subgroup = ⊤ ∧ p.hom = lam.comp p.subgroup.subtype then 1 else 0 := by
  classical
  let _ : Finite (SubcharacterOrbit G Unit) :=
    Finite.of_surjective SubcharacterOrbit.mk Quotient.mk_surjective
  let _ := Fintype.ofFinite (SubcharacterOrbit G Unit)
  let _ := hasEnoughRootsOfUnity_nTorsion_unit K (Monoid.exponent G)
  let eGG : FiberedBurnsideAlgebra K G Unit := primitiveIdempotent K G Unit ⟨⊤, 1⟩
  have hsum :
      ghostCoeff (markAlgHom K G ↥(Subgroup.nTorsion Kˣ n) (twistedTopElement K G n lam)) p =
        ∑ o : SubcharacterOrbit G Unit,
          eGG.coeff o *
            ghostCoeff (ghostBasis K
              (SubcharacterOrbit.mk ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩)) p := by
    dsimp only [twistedTopElement]
    have hlin : ∀ s : Finset (SubcharacterOrbit G Unit),
        ghostCoeff (markAlgHom K G ↥(Subgroup.nTorsion Kˣ n)
          (∑ o ∈ s, (eGG.coeff o) • FiberedBurnsideAlgebra.basis
            (SubcharacterOrbit.mk ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩))) p =
          ∑ o ∈ s, eGG.coeff o *
            ghostCoeff (ghostBasis K
              (SubcharacterOrbit.mk ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩)) p :=
      fun s ↦ Finset.induction_on s (by simp) fun o s ho ih ↦ by
        rw [Finset.sum_insert ho, map_add, ghostCoeff_add, map_smul, ghostCoeff_smul,
          markAlgHom_basis, ih, Finset.sum_insert ho]
    exact hlin Finset.univ
  have hbasis : ∀ o : SubcharacterOrbit G Unit,
      ghostCoeff
        (ghostBasis K (SubcharacterOrbit.mk ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩)) p =
        if p.hom = lam.comp p.subgroup.subtype then
          ghostCoeff (ghostBasis K o) ⟨p.subgroup, 1⟩
        else 0 := by
    intro o
    change (pairMark (R := K) ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩ p.subgroup).coeff
        p.hom = _
    rw [coeff_pairMark]
    have hunit_rhs : ghostCoeff (ghostBasis K o) ⟨p.subgroup, 1⟩ =
        (markMultiplicity ⟨p.subgroup, 1⟩ o.out : K) := by
      have hout : SubcharacterOrbit.mk o.out = o := SubcharacterOrbit.mk_out o
      conv_lhs => rw [← hout]
      exact coeff_pairMark o.out ⟨p.subgroup, 1⟩
    rw [hunit_rhs]
    by_cases hhom : p.hom = lam.comp p.subgroup.subtype
    · simp only [hhom, ↓reduceIte]
      congr 1
      rw [markMultiplicity_def, markMultiplicity_def]
      refine Nat.card_congr
        { toFun := fun ⟨c, hc⟩ ↦
            ⟨c, by
              obtain ⟨g, hgc, hle, _⟩ := hc
              exact ⟨g, hgc, hle, MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩⟩
          invFun := fun ⟨c, hc⟩ ↦
            ⟨c, by
              obtain ⟨g, hgc, hle, _⟩ := hc
              refine ⟨g, hgc, hle, ?_⟩
              ext ⟨x, hx⟩
              have hconj : lam (g⁻¹ * x * g) = lam x := by
                rw [map_mul, map_mul, map_inv, mul_comm ((lam g)⁻¹ * lam x) (lam g), ← mul_assoc,
                  mul_inv_cancel, one_mul]
              simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply,
                hhom, Subgroup.coe_subtype]
              exact Units.val_inj.mpr (congrArg Subtype.val hconj)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    · simp only [hhom, ↓reduceIte]
      suffices markMultiplicity p ⟨o.out.subgroup, lam.comp o.out.subgroup.subtype⟩ = 0 by
        simp [this]
      rw [markMultiplicity_def, Nat.card_eq_zero]
      left
      refine ⟨fun ⟨_, g, _, hle, heq⟩ ↦ hhom ?_⟩
      ext ⟨x, hx⟩
      have happ := DFunLike.congr_fun heq ⟨x, hx⟩
      have hconj : lam (g⁻¹ * x * g) = lam x := by
        rw [map_mul, map_mul, map_inv, mul_comm ((lam g)⁻¹ * lam x) (lam g), ← mul_assoc,
          mul_inv_cancel, one_mul]
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply,
        Subgroup.coe_subtype] at happ ⊢
      exact Units.val_inj.mpr (congrArg Subtype.val (happ.symm.trans hconj))
  rw [hsum]
  simp_rw [hbasis]
  by_cases hhom : p.hom = lam.comp p.subgroup.subtype
  · simp only [hhom, and_true, ↓reduceIte]
    have hunit_sum :
        (∑ o : SubcharacterOrbit G Unit, eGG.coeff o *
          ghostCoeff (ghostBasis K o) ⟨p.subgroup, 1⟩) =
        ghostCoeff (markAlgHom K G Unit eGG) ⟨p.subgroup, 1⟩ := by
      conv_rhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis eGG]
      have hghost_u : ∀ s : Finset (SubcharacterOrbit G Unit),
          ghostCoeff (markAlgHom K G Unit (∑ o ∈ s, eGG.coeff o • FiberedBurnsideAlgebra.basis o))
            ⟨p.subgroup, 1⟩ =
          ∑ o ∈ s, eGG.coeff o * ghostCoeff (ghostBasis K o) ⟨p.subgroup, 1⟩ :=
        fun s ↦ Finset.induction_on s (by simp) fun o s ho ih ↦ by
          rw [Finset.sum_insert ho, map_add, ghostCoeff_add, map_smul, ghostCoeff_smul,
            markAlgHom_basis, ih, Finset.sum_insert ho]
      rw [hghost_u]
      refine (Finset.sum_subset (Finset.subset_univ eGG.support) fun o _ hnot ↦ ?_).symm
      rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_mul]
    have hghost_sp :
        ghostCoeff (markAlgHom K G Unit eGG) ⟨p.subgroup, 1⟩ =
          speciesAlgHom K G Unit ⟨p.subgroup, 1⟩ eGG := by
      have huniq : Unique (p.subgroup →* Unit) :=
        ⟨⟨1⟩, fun _ ↦ MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩
      let _ : Fintype (p.subgroup →* Unit) := Fintype.ofFinite (p.subgroup →* Unit)
      rw [speciesAlgHom_apply, ghostSpeciesAlgHom_apply, MonoidAlgebra.lift_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_unique]
      have hdef : (default : p.subgroup →* Unit) = 1 := Subsingleton.elim _ _
      rw [hdef]
      simp [ghostCoeff_def]
    rw [hunit_sum, hghost_sp]
    dsimp only [eGG]
    rw [speciesAlgHom_primitiveIdempotent]
    have horb_iff :
        (DualSubcharacterOrbit.mk (⟨p.subgroup, 1⟩ : DualSubcharacter G Unit K) =
          DualSubcharacterOrbit.mk ⟨⊤, 1⟩) ↔ p.subgroup = ⊤ := by
      rw [DualSubcharacterOrbit.mk_eq_mk_iff]
      refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun htop ↦ ⟨1, ?_⟩⟩
      · have hsub : MulAut.conj g • p.subgroup = ⊤ := congrArg DualSubcharacter.subgroup hg
        have hcard :
            Nat.card (MulAut.conj g • p.subgroup : Subgroup G) = Nat.card (⊤ : Subgroup G) :=
          congrArg (fun S : Subgroup G ↦ Nat.card S) hsub
        rw [Subgroup.IsConjugate.card_eq
          ⟨g⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩] at hcard
        exact Subgroup.eq_top_of_card_eq p.subgroup (hcard.trans Subgroup.card_top)
      · rw [one_smul]
        exact DualSubcharacter.ext htop fun _ _ _ ↦ rfl
    by_cases htop : p.subgroup = ⊤
    · simp [htop, horb_iff.mpr htop]
    · simp [htop, mt horb_iff.mp htop]
  · simp [hhom]

/-- Explicit ghost coefficient formula for `ghostIntegralTopIdempotent`: it vanishes at every
subcharacter $(K', \psi)$ with $K' \ne \top$, and equals $\psi(g)^{-1}$ at $(\top, \psi)$. -/
theorem ghostCoeff_ghostIntegralTopIdempotent (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (g : G) (p : Subcharacter G ↥(Subgroup.nTorsion Kˣ n)) :
    let _ := Classical.decEq (Subgroup G)
    ghostCoeff (ghostIntegralTopIdempotent K G n g) p =
      if h : p.subgroup = ⊤ then
        (((p.hom ⟨g, h ▸ Subgroup.mem_top g⟩ : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹
      else 0 := by
  classical
  let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite (G →* ↥(Subgroup.nTorsion Kˣ n)) :=
    Finite.of_injective (DFunLike.coe : (G →* _) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (G →* ↥(Subgroup.nTorsion Kˣ n))
  have hsum :
      ghostCoeff (ghostIntegralTopIdempotent K G n g) p =
        ∑ lam : G →* ↥(Subgroup.nTorsion Kˣ n),
          (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ *
            ghostCoeff (markAlgHom K G ↥(Subgroup.nTorsion Kˣ n)
              (twistedTopElement K G n lam)) p := by
    dsimp only [ghostIntegralTopIdempotent]
    have hlin : ∀ s : Finset (G →* ↥(Subgroup.nTorsion Kˣ n)),
        ghostCoeff (∑ lam ∈ s,
          (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ •
            markAlgHom K G ↥(Subgroup.nTorsion Kˣ n) (twistedTopElement K G n lam)) p =
          ∑ lam ∈ s, (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ *
            ghostCoeff (markAlgHom K G ↥(Subgroup.nTorsion Kˣ n)
              (twistedTopElement K G n lam)) p :=
      fun s ↦ Finset.induction_on s (by simp) fun lam s hlam ih ↦ by
        rw [Finset.sum_insert hlam, ghostCoeff_add, ghostCoeff_smul, ih, Finset.sum_insert hlam]
    exact hlin Finset.univ
  rw [hsum]
  simp_rw [ghostCoeff_markAlgHom_twistedTopElement]
  by_cases htop : p.subgroup = ⊤
  · simp only [htop, true_and, ↓reduceDIte]
    let lam₀ : G →* ↥(Subgroup.nTorsion Kˣ n) :=
      { toFun := fun x ↦ p.hom ⟨x, htop ▸ Subgroup.mem_top x⟩
        map_one' := map_one p.hom
        map_mul' := fun _ _ ↦ map_mul p.hom ⟨_, _⟩ ⟨_, _⟩ }
    have huniq : ∀ lam : G →* ↥(Subgroup.nTorsion Kˣ n),
        p.hom = lam.comp p.subgroup.subtype ↔ lam = lam₀ := fun lam ↦ by
      refine ⟨fun h ↦ MonoidHom.ext fun x ↦ ?_, fun h ↦ ?_⟩
      · exact (DFunLike.congr_fun h ⟨x, htop ▸ Subgroup.mem_top x⟩).symm
      · subst h; ext ⟨x, hx⟩; rfl
    have hrewrite :
        (∑ lam : G →* ↥(Subgroup.nTorsion Kˣ n),
          (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ *
            if p.hom = lam.comp p.subgroup.subtype then (1 : K) else 0) =
        ∑ lam : G →* ↥(Subgroup.nTorsion Kˣ n),
          if lam = lam₀ then (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [huniq lam]
      split_ifs <;> simp
    rw [hrewrite, Finset.sum_ite_eq']
    simp [lam₀]
  · simp [htop]

/-- Every ghost coefficient of $y_g = \text{ghostIntegralTopIdempotent}\ K\ G\ n\ g$ is an
algebraic integer in $\mathrm{integralClosure}\,\mathbb{Z}\,\mathbb{K}$. -/
theorem ghostCoeff_ghostIntegralTopIdempotent_mem_integralClosure (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (g : G) (p : Subcharacter G ↥(Subgroup.nTorsion Kˣ n)) :
    ghostCoeff (ghostIntegralTopIdempotent K G n g) p ∈ (integralClosure ℤ K).toSubring := by
  classical
  rw [ghostCoeff_ghostIntegralTopIdempotent]
  by_cases htop : p.subgroup = ⊤
  · simp only [htop, ↓reduceDIte]
    let u : Subgroup.nTorsion Kˣ n := p.hom ⟨g, htop ▸ Subgroup.mem_top g⟩
    have hpow : (u⁻¹ : Subgroup.nTorsion Kˣ n) ^ n = 1 :=
      Subtype.ext (Subgroup.mem_nTorsion_iff.mp u⁻¹.2)
    have hinv_eq : (((u : Kˣ) : K))⁻¹ = (((u⁻¹ : Subgroup.nTorsion Kˣ n) : Kˣ) : K) := by
      rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
    have hpowK : ((((u⁻¹ : Subgroup.nTorsion Kˣ n) : Kˣ) : K)) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hpow, Subgroup.coe_one, Units.val_one]
    rw [hinv_eq]
    exact IsIntegral.of_pow (NeZero.pos n) (hpowK ▸ isIntegral_one)
  · simp [htop, (integralClosure ℤ K).toSubring.zero_mem]

/-- **Equation (14) (algebra identity)**:
$$[G : G^{[n]}] e^{G,n}_{G,g} = \sum_{\lambda \in \mathrm{Hom}(G, C_n)} \overline{\lambda(g)}
x_\lambda \in B_{\mathbb{K}}^{C_n}(G).$$ -/
theorem index_exponentResidual_smul_primitiveIdempotent_top_eq_sum (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (g : G) :
    let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
      Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
    let _ : Finite ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G)) :=
      Subtype.finite
    let _ := hasEnoughRootsOfUnity_nTorsion_units_exp K G n
    let _ : Finite (G →* ↥(Subgroup.nTorsion Kˣ n)) :=
      Finite.of_injective (DFunLike.coe : (G →* _) → _) DFunLike.coe_injective
    let _ := Fintype.ofFinite (G →* ↥(Subgroup.nTorsion Kˣ n))
    ((Subgroup.exponentResidual G n).index : K) •
        primitiveIdempotent K G ↥(Subgroup.nTorsion Kˣ n) ⟨⊤, evalTopHom K G n g⟩ =
      ∑ lam : G →* ↥(Subgroup.nTorsion Kˣ n),
        (((lam g : Subgroup.nTorsion Kˣ n) : Kˣ) : K)⁻¹ • twistedTopElement K G n lam := by
  classical
  let C := ↥(Subgroup.nTorsion Kˣ n)
  let _ : Finite C := Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite ↥(Subgroup.nTorsion C (Monoid.exponent G)) := Subtype.finite
  let _ := hasEnoughRootsOfUnity_nTorsion_units_exp K G n
  let _ : Finite (G →* C) :=
    Finite.of_injective (DFunLike.coe : (G →* C) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (G →* C)
  apply (boltjeYilmaz_speciesAlgEquiv K G C).injective
  ext o
  induction o using DualSubcharacterOrbit.ind with | h q =>
  rw [boltjeYilmaz_speciesAlgEquiv_apply_mk, boltjeYilmaz_speciesAlgEquiv_apply_mk,
    map_smul, smul_eq_mul, speciesAlgHom_primitiveIdempotent, speciesAlgHom_apply]
  have hmark_rhs :
      markAlgHom K G C
        (∑ lam : G →* C, (((lam g : C) : Kˣ) : K)⁻¹ • twistedTopElement K G n lam) =
        ghostIntegralTopIdempotent K G n g := by
    rw [map_sum]; refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [map_smul]
  rw [hmark_rhs]
  by_cases htop : q.subgroup = ⊤
  · rcases q with ⟨H, Φ⟩
    dsimp only at htop
    subst htop
    let resTop : (G →* C) ≃* ((⊤ : Subgroup G) →* C) :=
      { toFun := fun lam ↦ lam.comp (⊤ : Subgroup G).subtype
        invFun := fun ψ ↦
          { toFun := fun x ↦ ψ ⟨x, Subgroup.mem_top x⟩
            map_one' := map_one ψ
            map_mul' := fun _ _ ↦ map_mul ψ ⟨_, _⟩ ⟨_, _⟩ }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let _ : Finite ((⊤ : Subgroup G) →* C) := Finite.of_equiv (G →* C) resTop.toEquiv
    let _ := Fintype.ofFinite ((⊤ : Subgroup G) →* C)
    let Φ' : (G →* C) →* Kˣ := Φ.comp resTop.toMonoidHom
    obtain ⟨q₀, hq₀⟩ := (QuotientGroup.evalNTorsionDualMulEquiv G K n).surjective Φ'
    induction q₀ using QuotientGroup.induction_on with | H z =>
    have hΦ_apply : ∀ ψ : (⊤ : Subgroup G) →* C,
        Φ ψ = ((resTop.symm ψ z : C) : Kˣ) := fun ψ ↦ by
      have happ := DFunLike.congr_fun hq₀ (resTop.symm ψ)
      rw [QuotientGroup.evalNTorsionDualMulEquiv_mk_apply] at happ
      have hΦ' : Φ' (resTop.symm ψ) = Φ ψ := congrArg Φ (resTop.apply_symm_apply ψ)
      exact hΦ'.symm.trans happ.symm
    have hghost_eval :
        ghostSpeciesAlgHom K G C ⟨⊤, Φ⟩ (ghostIntegralTopIdempotent K G n g) =
          ∑ lam : G →* C,
            (((lam g : C) : Kˣ) : K)⁻¹ * ((lam z : C) : Kˣ) := by
      have hy_top : (ghostIntegralTopIdempotent K G n g).1 ⊤ =
          ∑ ψ : (⊤ : Subgroup G) →* C,
            (((ψ ⟨g, Subgroup.mem_top g⟩ : C) : Kˣ) : K)⁻¹ • MonoidAlgebra.single ψ 1 := by
        ext ψ
        rw [MonoidAlgebra.coeff_sum]
        have hcoeff :
            ((ghostIntegralTopIdempotent K G n g).1 ⊤).coeff ψ =
              ghostCoeff (ghostIntegralTopIdempotent K G n g) ⟨⊤, ψ⟩ := rfl
        rw [hcoeff, ghostCoeff_ghostIntegralTopIdempotent]
        simp only [↓reduceDIte]
        rw [Finset.sum_apply']
        simp [Finsupp.single_apply]
      rw [ghostSpeciesAlgHom_apply, hy_top, map_sum]
      refine Fintype.sum_equiv resTop.symm.toEquiv _ _ fun ψ ↦ ?_
      rw [map_smul, MonoidAlgebra.lift_single, one_smul, smul_eq_mul]
      change (((ψ ⟨g, Subgroup.mem_top g⟩ : C) : Kˣ) : K)⁻¹ * (Φ ψ : K) =
        (((resTop.symm ψ g : C) : Kˣ) : K)⁻¹ * ((resTop.symm ψ z : C) : Kˣ)
      rw [hΦ_apply ψ]
      rfl
    rw [hghost_eval]
    let Q := G ⧸ Subgroup.exponentResidual G n
    let cQ : CommGroup Q := { toGroup := inferInstance, mul_comm := IsMulCommutative.is_comm.comm }
    have hfinQ : Finite Q := inferInstance
    have hrootsQ : @HasEnoughRootsOfUnity K _ (@Monoid.exponent Q cQ.toMonoid) :=
      HasEnoughRootsOfUnity.of_dvd K (Subgroup.exponent_quotient_exponentResidual_dvd G n)
    let eQ : (G →* C) ≃* (Q →* Kˣ) := MonoidHom.monoidHomNTorsionEquivQuotientTarget G Kˣ n
    have hsumQ :
        (∑ lam : G →* C, (((lam g : C) : Kˣ) : K)⁻¹ * ((lam z : C) : Kˣ)) =
          ∑ η : Q →* Kˣ,
            ((η (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z)) : Kˣ) : K) := by
      refine Fintype.sum_equiv eQ _ _ fun lam ↦ ?_
      have hmk : eQ lam (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z)) =
          ((lam g : C) : Kˣ)⁻¹ * ((lam z : C) : Kˣ) := by
        change (MonoidHom.monoidHomNTorsionEquivQuotientTarget G Kˣ n lam)
            (QuotientGroup.mk (g⁻¹ * z)) = _
        rw [MonoidHom.monoidHomNTorsionEquivQuotientTarget_apply_mk, map_mul, map_inv,
          Subgroup.coe_mul, Subgroup.coe_inv]
      change (((lam g : C) : Kˣ) : K)⁻¹ * ((lam z : C) : Kˣ) =
        ((eQ lam (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z)) : Kˣ) : K)
      rw [hmk, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [hsumQ, @CommGroup.sum_monoidHom_apply_eq_ite Q hfinQ K _ _ cQ hrootsQ _
      (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z))]
    have horb_iff :
        (DualSubcharacterOrbit.mk (⟨⊤, Φ⟩ : DualSubcharacter G C K) =
          DualSubcharacterOrbit.mk ⟨⊤, evalTopHom K G n g⟩) ↔
          QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z) = 1 := by
      rw [DualSubcharacterOrbit.mk_eq_mk_iff]
      constructor
      · rintro ⟨x, hx⟩
        have hhom := (DualSubcharacter.eq_iff.mp hx).2
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        suffices hall : ∀ η : Q →* Kˣ,
            η (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z)) = 1 by
          by_contra hnot
          have hne1 : QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z) ≠ 1 :=
            fun h1 ↦ hnot ((QuotientGroup.eq_one_iff _).mp h1)
          have hsum0 := @CommGroup.sum_monoidHom_apply_eq_ite Q hfinQ K _ _ cQ hrootsQ _
            (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z))
          rw [ite_eq_right hne1] at hsum0
          have hsum_card :
              (∑ η : Q →* Kˣ,
                ((η (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z)) : Kˣ) : K)) =
              (Nat.card (Q →* Kˣ) : K) := by
            simp_rw [hall, Units.val_one, Finset.sum_const, Finset.card_univ,
              ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
          rw [hsum_card] at hsum0
          exact Nat.cast_ne_zero.mpr Nat.card_pos.ne' hsum0
        intro η
        let lam : G →* C := eQ.symm η
        let ψ : (⊤ : Subgroup G) →* C := resTop lam
        have hxψ := hhom (Subcharacter.conjHom x ψ) ψ fun y _ _ ↦ by
          change (Subcharacter.conjHom x ψ) ⟨y, _⟩ = ψ ⟨y, _⟩
          rw [Subcharacter.conjHom_apply]
          change lam (x⁻¹ * y * x) = lam y
          rw [map_mul, map_mul, map_inv, mul_comm ((lam x)⁻¹ * lam y) (lam x), ← mul_assoc,
            mul_inv_cancel, one_mul]
        change (x • (⟨⊤, Φ⟩ : DualSubcharacter G C K)).hom (Subcharacter.conjHom x ψ) =
          evalTopHom K G n g ψ at hxψ
        rw [DualSubcharacter.smul_hom_conjHom] at hxψ
        have hΦψ : Φ ψ = (lam z : Kˣ) := by
          rw [hΦ_apply ψ]
          exact congrArg Subtype.val (DFunLike.congr_fun (resTop.symm_apply_apply lam) z)
        rw [hΦψ, evalTopHom_apply] at hxψ
        have hlam_eq : (lam z : Kˣ) = (lam g : Kˣ) := hxψ
        have hη_g : η (QuotientGroup.mk' (Subgroup.exponentResidual G n) g) = (lam g : Kˣ) := by
          have := MonoidHom.monoidHomNTorsionEquivQuotientTarget_apply_mk (G := G) (A := Kˣ)
            (n := n) (eQ.symm η) g
          rwa [eQ.apply_symm_apply] at this
        have hη_z : η (QuotientGroup.mk' (Subgroup.exponentResidual G n) z) = (lam z : Kˣ) := by
          have := MonoidHom.monoidHomNTorsionEquivQuotientTarget_apply_mk (G := G) (A := Kˣ)
            (n := n) (eQ.symm η) z
          rwa [eQ.apply_symm_apply] at this
        have hqmul : QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z) =
            (QuotientGroup.mk' (Subgroup.exponentResidual G n) g)⁻¹ *
              QuotientGroup.mk' (Subgroup.exponentResidual G n) z := rfl
        rw [hqmul, map_mul, map_inv, hη_g, hη_z, hlam_eq, inv_mul_cancel]
      · intro h1
        refine ⟨1, ?_⟩
        rw [one_smul]
        refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
        have hψeq : ψ = ψ' := MonoidHom.ext fun ⟨y, hy⟩ ↦ hψ y (Subgroup.mem_top y) hy
        subst hψeq
        have h1_apply : (QuotientGroup.evalNTorsionDualMulEquiv G K n
            (QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z))) (resTop.symm ψ) = 1 := by
          rw [h1, map_one, MonoidHom.one_apply]
        change (QuotientGroup.evalNTorsionDualMulEquiv G K n
            (QuotientGroup.mk (g⁻¹ * z))) (resTop.symm ψ) = 1 at h1_apply
        rw [QuotientGroup.evalNTorsionDualMulEquiv_mk_apply, map_mul, map_inv,
          Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_one] at h1_apply
        change Φ ψ = ((resTop.symm ψ g : C) : Kˣ)
        rw [hΦ_apply ψ]
        exact h1_apply.symm
    by_cases hq1 : QuotientGroup.mk' (Subgroup.exponentResidual G n) (g⁻¹ * z) = 1
    · rw [ite_eq_left (horb_iff.mpr hq1), ite_eq_left hq1, mul_one, Subgroup.index_eq_card]
    · rw [ite_eq_right (mt horb_iff.mp hq1), ite_eq_right hq1, mul_zero]
  · have horb_ne :
        DualSubcharacterOrbit.mk q ≠ DualSubcharacterOrbit.mk ⟨⊤, evalTopHom K G n g⟩ := by
      intro heq
      obtain ⟨x, hx⟩ := DualSubcharacterOrbit.mk_eq_mk_iff.mp heq
      have hsub : MulAut.conj x • q.subgroup = ⊤ := congrArg DualSubcharacter.subgroup hx
      have hcard : Nat.card (MulAut.conj x • q.subgroup : Subgroup G) = Nat.card (⊤ : Subgroup G) :=
        congrArg (fun S : Subgroup G ↦ Nat.card S) hsub
      rw [Subgroup.IsConjugate.card_eq
        ⟨x⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩] at hcard
      exact htop (Subgroup.eq_top_of_card_eq q.subgroup (hcard.trans Subgroup.card_top))
    rw [ite_eq_right horb_ne, mul_zero, ghostSpeciesAlgHom_apply]
    have hy0 : (ghostIntegralTopIdempotent K G n g).1 q.subgroup = 0 := by
      ext ψ
      change ghostCoeff (ghostIntegralTopIdempotent K G n g) ⟨q.subgroup, ψ⟩ = 0
      rw [ghostCoeff_ghostIntegralTopIdempotent]
      simp [htop]
    rw [hy0, map_zero]

/-- **Equation (14) (ghost image)**:
$$\rho\left([G : G^{[n]}] e^{G,n}_{G,g}\right) = y_g \in \widetilde{B_{\mathbb{K}}^{C_n}}(G).$$ -/
theorem markAlgHom_index_exponentResidual_smul_primitiveIdempotent_top (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (g : G) :
    let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
      Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
    let _ : Finite ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G)) :=
      Subtype.finite
    let _ := hasEnoughRootsOfUnity_nTorsion_units_exp K G n
    markAlgHom K G ↥(Subgroup.nTorsion Kˣ n)
      (((Subgroup.exponentResidual G n).index : K) •
        primitiveIdempotent K G ↥(Subgroup.nTorsion Kˣ n) ⟨⊤, evalTopHom K G n g⟩) =
      ghostIntegralTopIdempotent K G n g := by
  let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G)) :=
    Subtype.finite
  let _ := hasEnoughRootsOfUnity_nTorsion_units_exp K G n
  let _ : Finite (G →* ↥(Subgroup.nTorsion Kˣ n)) :=
    Finite.of_injective (DFunLike.coe : (G →* _) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (G →* ↥(Subgroup.nTorsion Kˣ n))
  dsimp only
  rw [index_exponentResidual_smul_primitiveIdempotent_top_eq_sum n g, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul]

end TwistedElements

end Papers.arxiv_2406_14513
