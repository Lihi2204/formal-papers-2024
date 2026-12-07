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
public import Papers.arxiv_2406_14513.Section4Maps
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Section 4 (Part 2): Biset Naturality of Fiber Change Maps and Cyclic Fiber Change

This module formalizes the second half of Section 4 of Benjamín García and Alberto G.
Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 369–450):

1. **Equations (6)–(7) (`fiberChange_transitiveBisetAlgMap_of_ker_le`)**: explicit comparison of
   $f_*(B_R^A((H \times G)/E)([K, \phi]_G))$ and
   $B_R^C((H \times G)/E)(f_*([K, \phi]_G))$ for any $E \le H \times G$ and
   $(K, \phi) \in \mathcal{M}_G^A$.
2. **Theorem 4.5 (`\thlabel{fiberchange1}`, `fiberChange_commutes_transitiveBiset_iff`)**:
   the fiber change maps $f_* : B_R^A(G) \to B_R^C(G)$ commute with all transitive biset
   operations $B_R^\bullet((H \times G)/E)$ if and only if $f$ is injective on $\mathrm{tor}(A)$
   (with explicit failure on $\mathrm{def}^{C_n}_1([C_n, \phi]_{C_n})$ when
   $f|_{\mathrm{tor}(A)}$ is not injective).
3. **Theorem 4.6 (`fiberChange_commutes_rightFree_transitiveBiset`)**: for every homomorphism
   $f : A \to^* C$ of commutative groups, $f_*$ commutes with every right-free transitive biset
   operation ($k_2(E) = \bot$), hence defines a morphism of inflation functors.
4. **Cyclic fiber change maps $(i_{t,n})_*$ and $(\pi_{n,t})_*$ (`main.tex`, lines 424–432)**:
   - Injectivity of $(i_{t,n})_* : B_R^{C_t}(G) \to B_R^{C_n}(G)$ (`cyclicInclAlgHom_injective`),
   - Surjectivity of $(\pi_{n,t})_* : B_R^{C_n}(G) \to B_R^{C_t}(G)$ when $(n/t, t) = 1$
     (`cyclicProjAlgHom_surjective_of_coprime`),
   - Non-surjectivity counterexample for $G = C_{p^2} \times C_p$, $n = p^2$, $t = p$
     (`cyclicProjAlgHom_not_surjective_p2_p`),
   - Species compatibility $s^{G,n}_{H,h} \circ (i_{t,n})_* = s^{G,t}_{H,h}$ and
     $s^{G,t}_{H,h} \circ (\pi_{n,t})_* = s^{G,n}_{H,h^{n/t}}$.
5. **Corollary 4.8 (`cyclicIncl_primitiveIdempotent`, `cyclicProj_primitiveIdempotent`,
   `cyclicProj_one_primitiveIdempotent`)**: decomposition of $(i_{t,n})_*(e^{G,t}_{H,h})$,
   $(\pi_{n,t})_*(e^{G,n}_{H,h})$, and $(\pi_{n,1})_*(e^{G,n}_{H,h})$ into cyclic primitive
   idempotents.

## Main declarations

- `fiberChange_transitiveBisetAlgMap_of_ker_le`: Equations (6)–(7) under
  $\ker(f \circ \phi) = \ker(\phi)$.
- `fiberChange_commutes_transitiveBiset_iff`: Theorem 4.5 (`\thlabel{fiberchange1}`).
- `fiberChange_commutes_rightFree_transitiveBiset`: Theorem 4.6.
- `cyclicInclHom`, `cyclicProjHom`, `cyclicInclAlgHom`, `cyclicInclRingHom`,
  `cyclicProjAlgHom`, `cyclicProjRingHom`: cyclic fiber change homomorphisms $(i_{t,n})_*$ and
  $(\pi_{n,t})_*$.
- `cyclicInclAlgHom_injective`, `cyclicProjAlgHom_surjective_of_coprime`,
  `cyclicProjAlgHom_not_surjective_p2_p`: injectivity/surjectivity properties and the
  $C_{p^2} \times C_p$ counterexample (`\S 4`, lines 424–428).
- `cyclicSpeciesAlgHom_comp_cyclicInclAlgHom`, `cyclicSpeciesAlgHom_comp_cyclicProjAlgHom`:
  species compatibility with $(i_{t,n})_*$ and $(\pi_{n,t})_*$ (`\S 4`, lines 429–431).
- `cyclicIncl_primitiveIdempotent`, `cyclicProj_primitiveIdempotent`,
  `cyclicProj_one_primitiveIdempotent`: Corollary 4.8(1)–(3).

## Source correspondence

- `main.tex` (`\S 4`, lines 369–450):
  - `fiberChange_transitiveBisetAlgMap_of_ker_le`: Equations (6)–(7) (lines 370–383).
  - `fiberChange_commutes_transitiveBiset_iff`: Theorem 4.5 (`\thlabel{fiberchange1}`,
    lines 385–390).
  - `fiberChange_commutes_rightFree_transitiveBiset`: Theorem 4.6 (lines 394–399).
  - `cyclicInclAlgHom`, `cyclicProjAlgHom`, `cyclicInclAlgHom_injective`,
    `cyclicProjAlgHom_surjective_of_coprime`, `cyclicProjAlgHom_not_surjective_p2_p`,
    `cyclicSpeciesAlgHom_comp_cyclicInclAlgHom`, `cyclicSpeciesAlgHom_comp_cyclicProjAlgHom`:
    `\S 4`, lines 424–432.
  - `cyclicIncl_primitiveIdempotent`, `cyclicProj_primitiveIdempotent`,
    `cyclicProj_one_primitiveIdempotent`: Corollary 4.8 (lines 434–450).

## Formalization Notes

- `speciesRingHom_eq_lift_trunc_resAlgHom`, `speciesRingHom_inv_formula_counterexample`, and
  `speciesRingHom_inv_formula_nonvacuous` record the formalization note on `main.tex` line 246
  (where $\Phi(({}^g\phi|_H)^{-1})$ carries an extraneous inverse compared with the composite
  definition $\Phi \circ \pi_H \circ \mathrm{res}^G_H$ on line 240 and the proof of Proposition 4.7
  on line 416); see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u u₁ u₂ v w

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Equations (6)–(7) and Theorems 4.5–4.6: Biset Functor Naturality -/

section BisetNaturality

variable {H : Type u₁} {G : Type u₂} {A : Type v} {C : Type w}
  [Group H] [Group G] [CommGroup A] [CommGroup C]

/-- Pushout of a subcharacter $(K, \phi)$ along $f : A \to^* C$ preserves the Mackey subgroup
$L_g = p_1(E \star {}^{(g,1)}\Gamma_\phi(K)) = T_g$ (`\S 4`, line 381). -/
lemma mackeySubgroup_pushoutSubcharacter (E : Subgroup (H × G)) (f : A →* C)
    (p : Subcharacter G A) (g : G) :
    mackeySubgroup E (pushoutSubcharacter f p) g = mackeySubgroup E p g := by
  ext y
  simp only [mem_mackeySubgroup_iff, pushoutSubcharacter_subgroup]

/-- Pushout of a subcharacter $(K, \phi)$ along $f : A \to^* C$ commutes with the Mackey
homomorphism $\theta_g = f \circ \psi_g$ (`\S 4`, lines 381–383). -/
lemma mackeyHom_pushoutSubcharacter (E : Subgroup (H × G)) (f : A →* C)
    (p : Subcharacter G A) (g : G) (hker : mackeyKerCond E p g)
    (hker_f : mackeyKerCond E (pushoutSubcharacter f p) g) :
    mackeyHom E (pushoutSubcharacter f p) g hker_f =
      (f.comp (mackeyHom E p g hker)).comp
        (MulEquiv.subgroupCongr (mackeySubgroup_pushoutSubcharacter E f p g)).toMonoidHom := by
  ext ⟨y, hy⟩
  have hy' : y ∈ mackeySubgroup E p g :=
    (mackeySubgroup_pushoutSubcharacter E f p g) ▸ hy
  have hex := (mem_mackeySubgroup_iff E p g y).mp hy'
  obtain ⟨x, hyx, hgx⟩ := hex
  rw [mackeyHom_apply_of_mem hker_f hy hyx hgx]
  have hcoe : (MulEquiv.subgroupCongr (mackeySubgroup_pushoutSubcharacter E f p g)) ⟨y, hy⟩ =
      ⟨y, hy'⟩ := Subtype.ext rfl
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pushoutSubcharacter_hom]
  rw [hcoe, mackeyHom_apply_of_mem hker hy' hyx hgx]
  rfl

/-- **Equations (6)–(7) (`\S 4`, lines 370–383)**: if `mackeyKerCond E p g` and
`mackeyKerCond E (pushoutSubcharacter f p) g` are equivalent for all $g \in G$, then
$f_* \circ B_R^A((H \times G)/E) = B_R^C((H \times G)/E) \circ f_*$. -/
theorem fiberChange_transitiveBisetAlgMap_of_ker_iff (R : Type*) [CommRing R]
    [Finite H] [Finite G] (E : Subgroup (H × G)) (f : A →* C)
    (hiff : ∀ (p : Subcharacter G A) (g : G),
      mackeyKerCond E p g ↔ mackeyKerCond E (pushoutSubcharacter f p) g)
    (x : FiberedBurnsideAlgebra R G A) :
    fiberChangeAlgHom R H f (transitiveBisetAlgMap R E x) =
      transitiveBisetAlgMap R E (fiberChangeAlgHom R G f x) := by
  classical
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x,
    map_sum (fiberChangeAlgHom R G f),
    map_sum (transitiveBisetAlgMap (A := A) R E),
    map_sum (transitiveBisetAlgMap (A := C) R E),
    map_sum (fiberChangeAlgHom R H f)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using SubcharacterOrbit.ind with | h p =>
  simp_rw [map_smul]
  congr 1
  rw [fiberChangeAlgHom_basis, pushoutSubcharacterOrbit_mk,
    transitiveBisetAlgMap_basis, transitiveBisetAlgMap_basis, map_sum]
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  induction d using Quotient.inductionOn' with | h g =>
  change fiberChangeAlgHom R H f
      (transitiveBisetDoubleCosetTerm R E p (DoubleCoset.mk (rightProj E) p.subgroup g)) =
    transitiveBisetDoubleCosetTerm R E (pushoutSubcharacter f p)
      (DoubleCoset.mk (rightProj E) (pushoutSubcharacter f p).subgroup g)
  rw [transitiveBisetDoubleCosetTerm_mk, transitiveBisetDoubleCosetTerm_mk]
  by_cases h1 : mackeyKerCond E p g
  · have h2 : mackeyKerCond E (pushoutSubcharacter f p) g := (hiff p g).mp h1
    simp only [h1, h2, ↓reduceDIte, fiberChangeAlgHom_basis, pushoutSubcharacterOrbit_mk]
    congr 2
    refine Subcharacter.ext (mackeySubgroup_pushoutSubcharacter E f p g).symm fun y hy₁ hy₂ ↦ ?_
    have hθ := DFunLike.congr_fun (mackeyHom_pushoutSubcharacter E f p g h1 h2) ⟨y, hy₂⟩
    dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply]
      at hθ
    exact hθ.symm
  · have h2 : ¬ mackeyKerCond E (pushoutSubcharacter f p) g := mt (hiff p g).mpr h1
    simp only [h1, h2, ↓reduceDIte, map_zero]

/-- Auxiliary cyclic homomorphism $\mathrm{Multiplicative}(\mathrm{ZMod}\,n) \to^* A$ sending
$1 \mapsto a$ when $a^n = 1$. -/
private def zmodMultHom {n : ℕ} [NeZero n] (a : A) (ha : a ^ n = 1) :
    Multiplicative (ZMod n) →* A where
  toFun x := a ^ (ZMod.val (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by
    change a ^ ZMod.val (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      a ^ ZMod.val (Multiplicative.toAdd x) * a ^ ZMod.val (Multiplicative.toAdd y)
    have hval : (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) % n =
        ZMod.val (Multiplicative.toAdd x + Multiplicative.toAdd y) := by
      rw [ZMod.val_add]
    have hpow_eq : a ^ (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) =
        a ^ ZMod.val (Multiplicative.toAdd x + Multiplicative.toAdd y) := by
      rw [← Nat.div_add_mod
            (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) n,
          pow_add, pow_mul, ha, one_pow, one_mul, hval]
    rw [← pow_add, hpow_eq]

private lemma zmodMultHom_ofAdd_one {n : ℕ} [NeZero n] (hn1 : n ≠ 1) (a : A) (ha : a ^ n = 1) :
    zmodMultHom a ha (Multiplicative.ofAdd (1 : ZMod n)) = a := by
  let _ : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne n)) hn1.symm⟩
  change a ^ ZMod.val (1 : ZMod n) = a
  rw [ZMod.val_one, pow_one]

/-- **Theorem 4.5 (`\thlabel{fiberchange1}`)**: let $f : A \to^* C$ be a homomorphism of
commutative groups. Then the fiber change maps $f_* : B_R^A(G) \to B_R^C(G)$ commute with all
transitive biset operations $B_R^\bullet((H \times G)/E)$ for all finite groups $H, G$ and all
subgroups $E \le H \times G$ if and only if $f$ is injective on $\mathrm{tor}(A)$. -/
theorem fiberChange_commutes_transitiveBiset_iff (R : Type*) [CommRing R] [Nontrivial R]
    (f : A →* C) :
    (∀ (H G : Type) [Group H] [Finite H] [Group G] [Finite G]
        (E : Subgroup (H × G)) (x : FiberedBurnsideAlgebra R G A),
      fiberChangeAlgHom R H f (transitiveBisetAlgMap R E x) =
        transitiveBisetAlgMap R E (fiberChangeAlgHom R G f x)) ↔
      ∀ a : A, IsOfFinOrder a → f a = 1 → a = 1 := by
  constructor
  · intro hcomm a ha_ord hfa
    by_contra ha1
    set n := orderOf a
    have hn_pos : 0 < n := orderOf_pos_iff.mpr ha_ord
    let _ : NeZero n := ⟨hn_pos.ne'⟩
    have hn1 : n ≠ 1 := fun h1 ↦ ha1 (orderOf_eq_one_iff.mp h1)
    let G₀ := Multiplicative (ZMod n)
    let H₀ := Unit
    let φ : (⊤ : Subgroup G₀) →* A :=
      (zmodMultHom a (pow_orderOf_eq_one a)).comp (⊤ : Subgroup G₀).subtype
    let p : Subcharacter G₀ A := ⟨⊤, φ⟩
    let E : Subgroup (H₀ × G₀) := ⊤
    have hcomm_p := hcomm H₀ G₀ E (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p))
    rw [fiberChangeAlgHom_basis, pushoutSubcharacterOrbit_mk,
      transitiveBisetAlgMap_basis, transitiveBisetAlgMap_basis] at hcomm_p
    have hsub_dc :
        Subsingleton (DoubleCoset.Quotient (rightProj E : Set G₀) (p.subgroup : Set G₀)) :=
      ⟨fun d₁ d₂ ↦ Quotient.inductionOn₂' d₁ d₂ fun g₁ g₂ ↦
        DoubleCoset.eq.mpr ⟨1, (mem_rightProj_iff E 1).mpr ⟨(), trivial⟩,
          g₁⁻¹ * g₂, trivial, by group⟩⟩
    have hsub_dc2 : Subsingleton
        (DoubleCoset.Quotient (rightProj E : Set G₀)
          ((pushoutSubcharacter f p).subgroup : Set G₀)) :=
      hsub_dc
    let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G₀) (p.subgroup : Set G₀))
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (rightProj E : Set G₀) ((pushoutSubcharacter f p).subgroup : Set G₀))
    rw [Fintype.sum_subsingleton _ (DoubleCoset.mk (rightProj E) p.subgroup 1),
      Fintype.sum_subsingleton _
        (DoubleCoset.mk (rightProj E) (pushoutSubcharacter f p).subgroup 1),
      transitiveBisetDoubleCosetTerm_mk, transitiveBisetDoubleCosetTerm_mk] at hcomm_p
    have hker_not : ¬ mackeyKerCond E p 1 := by
      intro hker
      let x₀ : G₀ := Multiplicative.ofAdd (1 : ZMod n)
      have hx₀_mem :
          (⟨x₀, trivial⟩ : p.subgroup) ∈
            ((MulAut.conj (1 : G₀)⁻¹ • rightKernel E) ⊓ p.subgroup).subgroupOf p.subgroup := by
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
        refine ⟨?_, trivial⟩
        rw [inv_one, map_one, one_smul, mem_rightKernel_iff]
        trivial
      have hφx₀ : φ ⟨x₀, trivial⟩ = 1 := hker hx₀_mem
      have hval : φ ⟨x₀, trivial⟩ = a := zmodMultHom_ofAdd_one hn1 a (pow_orderOf_eq_one a)
      exact ha1 (hval.symm.trans hφx₀)
    have hker_f : mackeyKerCond E (pushoutSubcharacter f p) 1 := by
      intro ⟨x, _⟩ _
      rw [MonoidHom.mem_ker]
      change f (φ ⟨x, trivial⟩) = 1
      dsimp only [φ, zmodMultHom, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_mk,
        OneHom.coe_mk]
      rw [map_pow, hfa, one_pow]
    simp only [hker_not, hker_f, ↓reduceDIte, map_zero] at hcomm_p
    exact absurd hcomm_p.symm (FiberedBurnsideAlgebra.basis_ne_zero _)
  · intro hinj H G _ _ _ _ E x
    refine fiberChange_transitiveBisetAlgMap_of_ker_iff R E f (fun p g ↦ ?_) x
    rw [pushoutSubcharacter_def f p, mackeyKerCond_iff, mackeyKerCond_iff]
    constructor
    · intro h ⟨k, hk⟩ hmem
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (h hmem), map_one]
    · intro h ⟨k, hk⟩ hmem
      have hfk : f (p.hom ⟨k, hk⟩) = 1 := MonoidHom.mem_ker.mp (h hmem)
      have hord_k : IsOfFinOrder (⟨k, hk⟩ : p.subgroup) :=
        @isOfFinOrder_of_finite p.subgroup _ Subtype.finite ⟨k, hk⟩
      obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hord_k
      exact MonoidHom.mem_ker.mpr (hinj (p.hom ⟨k, hk⟩)
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, hpow, map_one]⟩) hfk)

private lemma mackeyKerCond_of_rightKernel_eq_bot {A' : Type*} [CommGroup A']
    {E : Subgroup (H × G)} (hfree : rightKernel E = ⊥)
    (q : Subcharacter G A') (g : G) : mackeyKerCond E q g := by
  intro ⟨k, hk⟩ hmem
  obtain ⟨hkE, _⟩ := Subgroup.mem_inf.mp (Subgroup.mem_subgroupOf.mp hmem)
  change k ∈ MulAut.conj g⁻¹ • rightKernel E at hkE
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hfree, Subgroup.mem_bot] at hkE
  simp only [MulAut.smul_def, ← map_inv, inv_inv, MulAut.conj_apply] at hkE
  have hk1 : k = 1 := by
    calc k = g⁻¹ * (g * k * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [hkE]
      _ = 1 := by group
  have hksub1 : (⟨k, hk⟩ : q.subgroup) = 1 := Subtype.ext hk1
  rw [hksub1]
  exact q.hom.ker.one_mem

/-- **Theorem 4.6 (`\S 4`, lines 394–399)**: for every homomorphism $f : A \to^* C$ of commutative
groups and every right-free transitive biset $(H \times G)/E$ ($k_2(E) = \bot$), the fiber change
maps commute with $B_R^\bullet((H \times G)/E)$ (defining a morphism of inflation functors). -/
theorem fiberChange_commutes_rightFree_transitiveBiset (R : Type*) [CommRing R]
    [Finite H] [Finite G] (E : Subgroup (H × G)) (hfree : rightKernel E = ⊥)
    (f : A →* C) (x : FiberedBurnsideAlgebra R G A) :
    fiberChangeAlgHom R H f (transitiveBisetAlgMap R E x) =
      transitiveBisetAlgMap R E (fiberChangeAlgHom R G f x) := by
  refine fiberChange_transitiveBisetAlgMap_of_ker_iff R E f (fun p g ↦ ?_) x
  exact ⟨fun _ ↦ mackeyKerCond_of_rightKernel_eq_bot hfree (pushoutSubcharacter f p) g,
    fun _ ↦ mackeyKerCond_of_rightKernel_eq_bot hfree p g⟩

end BisetNaturality

/-! ### 2. Cyclic Fiber Change Maps $(i_{t,n})_*$ and $(\pi_{n,t})_*$ (`\S 4`, lines 424–450) -/

section CyclicFiberChange

/-- Natural inclusion $i_{t,n} : (K^\times)_t \hookrightarrow (K^\times)_n$ for $t \mid n$. -/
def cyclicInclHom (K : Type*) [CommMonoid K] {t n : ℕ} (htn : t ∣ n) :
    ↥(Subgroup.nTorsion Kˣ t) →* ↥(Subgroup.nTorsion Kˣ n) :=
  Subgroup.inclusion (Subgroup.nTorsion_dvd htn)

/-- Power projection $\pi_{n,t} : (K^\times)_n \to^* (K^\times)_t$, $\zeta \mapsto \zeta^{n/t}$,
for $t \mid n$. -/
def cyclicProjHom (K : Type*) [CommMonoid K] {n t : ℕ} (htn : t ∣ n) :
    ↥(Subgroup.nTorsion Kˣ n) →* ↥(Subgroup.nTorsion Kˣ t) where
  toFun ζ := ⟨(ζ : Kˣ) ^ (n / t), by
    rw [Subgroup.mem_nTorsion_iff, ← pow_mul, Nat.div_mul_cancel htn]
    exact Subgroup.mem_nTorsion_iff.mp ζ.2⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' _ _ := Subtype.ext (mul_pow _ _ _)

/-- Algebra fiber change $(i_{t,n})_* : B_R^{C_t}(G) \to_{R\text{-alg}} B_R^{C_n}(G)$. -/
noncomputable def cyclicInclAlgHom (R K : Type*) (G : Type u) [CommRing R] [CommMonoid K]
    [Group G] [Finite G] {t n : ℕ} (htn : t ∣ n) :
    FiberedBurnsideAlgebra R G ↥(Subgroup.nTorsion Kˣ t) →ₐ[R]
      FiberedBurnsideAlgebra R G ↥(Subgroup.nTorsion Kˣ n) :=
  fiberChangeAlgHom R G (cyclicInclHom K htn)

/-- Ring fiber change $(i_{t,n})_* : B^{C_t}(G) \to+* B^{C_n}(G)$. -/
noncomputable def cyclicInclRingHom (K : Type*) (G : Type u) [CommMonoid K]
    [Group G] [Finite G] {t n : ℕ} (htn : t ∣ n) :
    FiberedBurnsideRing G ↥(Subgroup.nTorsion Kˣ t) →+*
      FiberedBurnsideRing G ↥(Subgroup.nTorsion Kˣ n) :=
  fiberChangeRingHom G (cyclicInclHom K htn)

/-- Algebra fiber change $(\pi_{n,t})_* : B_R^{C_n}(G) \to_{R\text{-alg}} B_R^{C_t}(G)$. -/
noncomputable def cyclicProjAlgHom (R K : Type*) (G : Type u) [CommRing R] [CommMonoid K]
    [Group G] [Finite G] {n t : ℕ} (htn : t ∣ n) :
    FiberedBurnsideAlgebra R G ↥(Subgroup.nTorsion Kˣ n) →ₐ[R]
      FiberedBurnsideAlgebra R G ↥(Subgroup.nTorsion Kˣ t) :=
  fiberChangeAlgHom R G (cyclicProjHom K htn)

/-- Ring fiber change $(\pi_{n,t})_* : B^{C_n}(G) \to+* B^{C_t}(G)$. -/
noncomputable def cyclicProjRingHom (K : Type*) (G : Type u) [CommMonoid K]
    [Group G] [Finite G] {n t : ℕ} (htn : t ∣ n) :
    FiberedBurnsideRing G ↥(Subgroup.nTorsion Kˣ n) →+*
      FiberedBurnsideRing G ↥(Subgroup.nTorsion Kˣ t) :=
  fiberChangeRingHom G (cyclicProjHom K htn)

/-- **Injectivity of $(i_{t,n})_*$ (`\S 4`, line 426)**: for $t \mid n$,
$(i_{t,n})_* : B_R^{C_t}(G) \to B_R^{C_n}(G)$ is injective over any commutative ring $R$. -/
theorem cyclicInclAlgHom_injective (R K : Type*) (G : Type u) [CommRing R] [CommMonoid K]
    [Group G] [Finite G] {t n : ℕ} (htn : t ∣ n) :
    Function.Injective (cyclicInclAlgHom R K G htn) := by
  refine fiberChangeAlgHom_injective_of_injective_nTorsion R fun a₁ a₂ h ↦ ?_
  exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(Subgroup.nTorsion Kˣ n) ↦ (z : Kˣ)) h))

/-- **Injectivity of $(i_{t,n})_*$ on $B^{C_t}(G)$ (`\S 4`, line 426)**. -/
theorem cyclicInclRingHom_injective (K : Type*) (G : Type u) [CommMonoid K]
    [Group G] [Finite G] {t n : ℕ} (htn : t ∣ n) :
    Function.Injective (cyclicInclRingHom K G htn) :=
  cyclicInclAlgHom_injective ℤ K G htn

/-- **Surjectivity of $(\pi_{n,t})_*$ when $(n/t, t) = 1$ (`\S 4`, line 428)**:
since $\zeta \mapsto \zeta^{n/t}$ restricts to an automorphism of $C_t$ via
$\pi_{n,t} \circ i_{t,n}$, $(\pi_{n,t})_* \circ (i_{t,n})_*$ is bijective and hence
$(\pi_{n,t})_*$ is surjective. -/
theorem cyclicProjAlgHom_surjective_of_coprime (R K : Type*) (G : Type u) [CommRing R]
    [CommMonoid K] [Group G] [Finite G] {n t : ℕ} (htn : t ∣ n) (hcop : (n / t).Coprime t) :
    Function.Surjective (cyclicProjAlgHom R K G htn) := by
  let f : ↥(Subgroup.nTorsion Kˣ t) →* ↥(Subgroup.nTorsion Kˣ t) :=
    (cyclicProjHom K htn).comp (cyclicInclHom K htn)
  have hcomp : fiberChangeAlgHom R G f =
      (cyclicProjAlgHom R K G htn).comp (cyclicInclAlgHom R K G htn) :=
    fiberChangeAlgHom_comp (cyclicProjHom K htn) (cyclicInclHom K htn)
  have hbij_tor : Function.Bijective (nTorsionMap f (Monoid.exponent G)) := by
    let d := n / t
    have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d t + (t : ℤ) * Nat.gcdB d t := by
      have hg := Nat.gcd_eq_gcd_ab d t
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at hg
      exact hg
    have hpow_inv : ∀ y : ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ t) (Monoid.exponent G)),
        (y.1 : ↥(Subgroup.nTorsion Kˣ t)) ^ Nat.gcdA d t ∈
          Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ t) (Monoid.exponent G) := by
      intro y
      rw [Subgroup.mem_nTorsion_iff, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        Subgroup.mem_nTorsion_iff.mp y.2, one_zpow]
    have hself : ∀ u : ↥(Subgroup.nTorsion Kˣ t), (u ^ d) ^ Nat.gcdA d t = u := by
      intro u
      have hut : u ^ t = 1 := Subtype.ext (Subgroup.mem_nTorsion_iff.mp u.2)
      calc (u ^ d) ^ Nat.gcdA d t
          = (u ^ d) ^ Nat.gcdA d t * (u ^ t) ^ Nat.gcdB d t := by
              rw [hut, one_zpow, mul_one]
        _ = u ^ ((d : ℤ) * Nat.gcdA d t + (t : ℤ) * Nat.gcdB d t) := by
              rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = u ^ (1 : ℤ) := by rw [← hbez]
        _ = u := zpow_one u
    have hf_val : ∀ u : ↥(Subgroup.nTorsion Kˣ t), f u = u ^ d := fun u ↦
      Subtype.ext rfl
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext ?_,
        fun y ↦ ⟨⟨y.1 ^ Nat.gcdA d t, hpow_inv y⟩, Subtype.ext ?_⟩⟩
    · have h1 : f x₁.1 = f x₂.1 := congrArg Subtype.val h
      rw [hf_val, hf_val] at h1
      calc x₁.1 = (x₁.1 ^ d) ^ Nat.gcdA d t := (hself x₁.1).symm
        _ = (x₂.1 ^ d) ^ Nat.gcdA d t := by rw [h1]
        _ = x₂.1 := hself x₂.1
    · change f (y.1 ^ Nat.gcdA d t) = y.1
      rw [hf_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      exact hself y.1
  have hbij : Function.Bijective (fiberChangeAlgHom R G f) :=
    fiberChangeAlgHom_bijective_of_bijective_nTorsion R hbij_tor
  intro b
  obtain ⟨a, ha⟩ := hbij.2 b
  refine ⟨cyclicInclAlgHom R K G htn a, ?_⟩
  rw [← AlgHom.comp_apply, ← hcomp]
  exact ha

/-- **Surjectivity of $(\pi_{n,t})_*$ on $B^{C_n}(G)$ when $(n/t, t) = 1$ (`\S 4`, line 428)**. -/
theorem cyclicProjRingHom_surjective_of_coprime (K : Type*) (G : Type u) [CommMonoid K]
    [Group G] [Finite G] {n t : ℕ} (htn : t ∣ n) (hcop : (n / t).Coprime t) :
    Function.Surjective (cyclicProjRingHom K G htn) :=
  cyclicProjAlgHom_surjective_of_coprime ℤ K G htn hcop

/-- **Non-surjectivity of $(\pi_{p^2, p})_*$ for $G = C_{p^2} \times C_p$ (`\S 4`, line 428)**:
for a prime $p$, $n = p^2$, $t = p$, and $G = C_{p^2} \times C_p = \langle x, y \rangle$, the basis
element $[G, \eta]_G \in B_R^{C_p}(G)$ with $\eta(x) = \eta(y) = \zeta_p$ does not lie in the
image of $(\pi_{p^2, p})_*$. -/
theorem cyclicProjAlgHom_not_surjective_p2_p (R K : Type*) [CommRing R] [Nontrivial R] [Field K]
    {p : ℕ} (hp : p.Prime) [HasEnoughRootsOfUnity K (p ^ 2)] :
    let G := Multiplicative (ZMod (p ^ 2) × ZMod p)
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    let htn : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    ¬ Function.Surjective (cyclicProjAlgHom R K G htn) := by
  intro G _ _ htn hsurj
  have hroots_p : HasEnoughRootsOfUnity K p := HasEnoughRootsOfUnity.of_dvd K htn
  have hfin_p : Finite ↥(Subgroup.nTorsion Kˣ p) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K p
  have hcyc_p : IsCyclic ↥(Subgroup.nTorsion Kˣ p) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity K p
  have hcard_p : Nat.card ↥(Subgroup.nTorsion Kˣ p) = p :=
    Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity K p
  obtain ⟨ζ, hζ_gen⟩ := IsCyclic.exists_generator (α := ↥(Subgroup.nTorsion Kˣ p))
  have hζ_ord : orderOf ζ = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ_gen, hcard_p]
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hζ_ord, h1, orderOf_one])
  have hζ_pow : ζ ^ p = 1 := Subtype.ext (Subgroup.mem_nTorsion_iff.mp ζ.2)
  have hp2_gt1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
  let _ : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Fact (1 < p ^ 2) := ⟨hp2_gt1⟩
  let η : (⊤ : Subgroup G) →* ↥(Subgroup.nTorsion Kˣ p) :=
    { toFun := fun g ↦
        ζ ^ (ZMod.val (Multiplicative.toAdd g.1).1 + ZMod.val (Multiplicative.toAdd g.1).2)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        change ζ ^ (ZMod.val ((Multiplicative.toAdd g₁.1).1 + (Multiplicative.toAdd g₂.1).1) +
            ZMod.val ((Multiplicative.toAdd g₁.1).2 + (Multiplicative.toAdd g₂.1).2)) =
          ζ ^ (ZMod.val (Multiplicative.toAdd g₁.1).1 + ZMod.val (Multiplicative.toAdd g₁.1).2) *
          ζ ^ (ZMod.val (Multiplicative.toAdd g₂.1).1 + ZMod.val (Multiplicative.toAdd g₂.1).2)
        have hmod (k : ℕ) : ζ ^ k = ζ ^ (k % p) := by
          conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
        have heq1 : ζ ^ ZMod.val ((Multiplicative.toAdd g₁.1).1 + (Multiplicative.toAdd g₂.1).1) =
            ζ ^ (ZMod.val (Multiplicative.toAdd g₁.1).1 +
              ZMod.val (Multiplicative.toAdd g₂.1).1) := by
          rw [hmod, hmod (ZMod.val (Multiplicative.toAdd g₁.1).1 +
              ZMod.val (Multiplicative.toAdd g₂.1).1),
            ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self p two_ne_zero)]
        have heq2 : ζ ^ ZMod.val ((Multiplicative.toAdd g₁.1).2 + (Multiplicative.toAdd g₂.1).2) =
            ζ ^ (ZMod.val (Multiplicative.toAdd g₁.1).2 +
              ZMod.val (Multiplicative.toAdd g₂.1).2) := by
          rw [ZMod.val_add, ← hmod]
        rw [pow_add, heq1, heq2, ← pow_add, ← pow_add]
        congr 1
        omega }
  let q : Subcharacter G ↥(Subgroup.nTorsion Kˣ p) := ⟨⊤, η⟩
  obtain ⟨a, ha⟩ := hsurj (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q))
  have hcoeff1 :
      (cyclicProjAlgHom R K G htn a).coeff (SubcharacterOrbit.mk q) = 1 := by
    rw [ha, FiberedBurnsideAlgebra.coeff_basis_self]
  have hex_o : ∃ o ∈ a.support,
      pushoutSubcharacterOrbit (cyclicProjHom K htn) o = SubcharacterOrbit.mk q := by
    by_contra hnone
    push Not at hnone
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum,
      FiberedBurnsideAlgebra.coeff_sum] at hcoeff1
    have hsum0 : (∑ o ∈ a.support,
        (cyclicProjAlgHom R K G htn (a.coeff o • FiberedBurnsideAlgebra.basis o)).coeff
          (SubcharacterOrbit.mk q)) = 0 := by
      refine Finset.sum_eq_zero fun o ho ↦ ?_
      rw [map_smul, cyclicProjAlgHom, fiberChangeAlgHom_basis, FiberedBurnsideAlgebra.coeff_smul,
        FiberedBurnsideAlgebra.coeff_basis_of_ne (hnone o ho), mul_zero]
    rw [hsum0] at hcoeff1
    exact zero_ne_one hcoeff1
  obtain ⟨o, _, ho_eq⟩ := hex_o
  induction o using SubcharacterOrbit.ind with | h r =>
  rw [pushoutSubcharacterOrbit_mk, SubcharacterOrbit.mk_eq_mk_iff] at ho_eq
  obtain ⟨g₀, hg₀⟩ := ho_eq
  have hsub : MulAut.conj g₀ • r.subgroup = ⊤ := congrArg Subcharacter.subgroup hg₀
  have hr_top : r.subgroup = ⊤ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : g₀ * x * g₀⁻¹ ∈ MulAut.conj g₀ • r.subgroup := hsub.symm ▸ trivial
    simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx
  let y : G := Multiplicative.ofAdd ((0 : ZMod (p ^ 2)), (1 : ZMod p))
  have hy_mem : y ∈ (g₀ • pushoutSubcharacter (cyclicProjHom K htn) r).subgroup := by
    rw [Subcharacter.smul_subgroup, pushoutSubcharacter_subgroup, hsub]
    trivial
  have hy_conj : g₀⁻¹ * y * g₀ ∈ r.subgroup := hr_top ▸ trivial
  have happ := (Subcharacter.eq_iff.mp hg₀).2 y hy_mem trivial
  change cyclicProjHom K htn (r.hom ⟨g₀⁻¹ * y * g₀, hy_conj⟩) = η ⟨y, trivial⟩ at happ
  have hη_y : η ⟨y, trivial⟩ = ζ := by
    change ζ ^ (ZMod.val (0 : ZMod (p ^ 2)) + ZMod.val (1 : ZMod p)) = ζ
    rw [ZMod.val_zero, ZMod.val_one, zero_add, pow_one]
  rw [hη_y] at happ
  have hyp : y ^ p = 1 := by
    change Multiplicative.ofAdd (p • ((0 : ZMod (p ^ 2)), (1 : ZMod p))) = 1
    simp [Prod.smul_mk, nsmul_eq_mul]
  have hr_pow : (r.hom ⟨g₀⁻¹ * y * g₀, hy_conj⟩) ^ p = 1 := by
    rw [← map_pow]
    have hconj_p : (⟨g₀⁻¹ * y * g₀, hy_conj⟩ : r.subgroup) ^ p = 1 := by
      refine Subtype.ext ?_
      change (g₀⁻¹ * y * g₀) ^ p = 1
      have hconj_eq : (g₀⁻¹ * y * g₀) ^ p = g₀⁻¹ * y ^ p * g₀ := by
        simp
      rw [hconj_eq, hyp]
      group
    rw [hconj_p, map_one]
  have hp2_div : p ^ 2 / p = p := by
    simpa [pow_one] using Nat.pow_div (by omega : 1 ≤ 2) hp.pos
  have hproj_one : cyclicProjHom K htn (r.hom ⟨g₀⁻¹ * y * g₀, hy_conj⟩) = 1 :=
    Subtype.ext <| by
      change ((r.hom ⟨g₀⁻¹ * y * g₀, hy_conj⟩ : Kˣ) ^ (p ^ 2 / p)) = 1
      rw [hp2_div]
      simpa using congrArg Subtype.val hr_pow
  rw [hproj_one] at happ
  exact hζ_ne1 happ.symm

/-- **Species compatibility with $(i_{t,n})_*$ (`\S 4`, line 429)**:
$s^{G,n}_{H,h} \circ (i_{t,n})_* = s^{G,t}_{H,h}$. -/
theorem cyclicSpeciesAlgHom_comp_cyclicInclAlgHom (K : Type*) (G : Type u) [Field K]
    [Group G] [Finite G] {t n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (htn : t ∣ n) (H : Subgroup G) (h : H) :
    have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
    have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
    (cyclicSpeciesAlgHom K G n H h).comp (cyclicInclAlgHom K K G htn) =
      cyclicSpeciesAlgHom K G t H h := by
  dsimp only
  have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
  have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
  rw [cyclicSpeciesAlgHom_def, cyclicSpeciesAlgHom_def]
  dsimp only [cyclicInclAlgHom]
  rw [speciesAlgHom_comp_fiberChangeAlgHom]
  congr 1

/-- **Species compatibility with $(\pi_{n,t})_*$ (`\S 4`, line 431)**:
$s^{G,t}_{H,h} \circ (\pi_{n,t})_* = s^{G,n}_{H,h^{n/t}}$. -/
theorem cyclicSpeciesAlgHom_comp_cyclicProjAlgHom (K : Type*) (G : Type u) [Field K]
    [Group G] [Finite G] {n t : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (htn : t ∣ n) (H : Subgroup G) (h : H) :
    have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
    have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
    (cyclicSpeciesAlgHom K G t H h).comp (cyclicProjAlgHom K K G htn) =
      cyclicSpeciesAlgHom K G n H (h ^ (n / t)) := by
  dsimp only
  have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
  have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
  rw [cyclicSpeciesAlgHom_def, cyclicSpeciesAlgHom_def]
  dsimp only [cyclicProjAlgHom]
  rw [speciesAlgHom_comp_fiberChangeAlgHom]
  congr 1
  refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
  have hψ_eq : ψ' = ψ.comp (Subgroup.inclusion le_rfl) :=
    MonoidHom.ext fun ⟨x, hx⟩ ↦ (hψ x hx hx).symm
  subst hψ_eq
  let h' : ↥(pullbackDualSubcharacter (cyclicProjHom K htn)
      (cyclicDualPairEquivDualSubcharacter G K t
        ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H t) h⟩)).subgroup := ⟨h.1, h.2⟩
  have hpow' : h' ^ (n / t) = ⟨(h ^ (n / t) : H).1, (h ^ (n / t) : H).2⟩ :=
    Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_pow])
  change ((ψ h' : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ) ^ (n / t) =
    ((ψ ⟨(h ^ (n / t) : H).1, (h ^ (n / t) : H).2⟩ : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ)
  rw [← hpow', map_pow, Subgroup.coe_pow]

/-- Natural projection $L / L^{[n]} \to^* L / L^{[t]}$ for $t \mid n$. -/
def quotExponentResidualDvdHom (L : Type*) [Group L] {t n : ℕ} (htn : t ∣ n) :
    (L ⧸ Subgroup.exponentResidual L n) →* (L ⧸ Subgroup.exponentResidual L t) :=
  QuotientGroup.map _ _ (MonoidHom.id L) (Subgroup.exponentResidual_antitone_dvd L htn)

lemma quotExponentResidualDvdHom_mk (L : Type*) [Group L] {t n : ℕ}
    (htn : t ∣ n) (x : L) :
    quotExponentResidualDvdHom L htn (QuotientGroup.mk' (Subgroup.exponentResidual L n) x) =
      QuotientGroup.mk' (Subgroup.exponentResidual L t) x := rfl

@[simp] lemma quotExponentResidualDvdHom_coe (L : Type*) [Group L] {t n : ℕ}
    (htn : t ∣ n) (x : L) :
    quotExponentResidualDvdHom L htn (x : L ⧸ Subgroup.exponentResidual L n) =
      (x : L ⧸ Subgroup.exponentResidual L t) := rfl

private lemma mapExponentResidual_mk' {G H : Type*} [Group G] [Group H]
    (f : G →* H) (n : ℕ) (g : G) :
    QuotientGroup.mapExponentResidual f n (QuotientGroup.mk' (Subgroup.exponentResidual G n) g) =
      QuotientGroup.mk' (Subgroup.exponentResidual H n) (f g) := rfl

private lemma cyclicSpeciesAlgEquiv_apply_mk (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (x : FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n))
    (L : Subgroup G) (l : L) :
    cyclicSpeciesAlgEquiv K G n x
        (CyclicDualPairOrbit.mk ⟨L, (l : L ⧸ Subgroup.exponentResidual L n)⟩) =
      cyclicSpeciesAlgHom K G n L l x := by
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  let e := cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n
  have h1 : (CyclicDualPairOrbit.mk ⟨L, (l : L ⧸ Subgroup.exponentResidual L n)⟩) =
      e.symm (DualSubcharacterOrbit.mk (cyclicDualPairEquivDualSubcharacter G K n
        ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩)) :=
    (e.symm_apply_apply _).symm
  change (AlgEquiv.piCongrLeft K (fun _ ↦ K) e.symm)
      (boltjeYilmaz_speciesAlgEquiv K G ↥(Subgroup.nTorsion Kˣ n) x)
      (CyclicDualPairOrbit.mk ⟨L, (l : L ⧸ Subgroup.exponentResidual L n)⟩) =
    cyclicSpeciesAlgHom K G n L l x
  rw [AlgEquiv.piCongrLeft_apply, h1, Equiv.piCongrLeft_apply_apply,
    boltjeYilmaz_speciesAlgEquiv_apply_mk, ← cyclicSpeciesAlgHom_def]

private lemma cyclicDualPair_coset_eq {G : Type u} [Group G] {n : ℕ}
    {p q : CyclicDualPair G n} (hpq : p = q) :
    QuotientGroup.mapExponentResidual
        (MulEquiv.subgroupCongr (congrArg CyclicDualPair.subgroup hpq)).toMonoidHom n
        p.coset =
      q.coset := by
  subst hpq
  rw [show (MulEquiv.subgroupCongr (rfl : p.subgroup = p.subgroup)).toMonoidHom =
      MonoidHom.id p.subgroup from rfl, QuotientGroup.mapExponentResidual_id]
  rfl

private lemma cyclicDualPair_smul_coset_eq {G : Type u} [Group G] {n : ℕ}
    {g : G} {p q : CyclicDualPair G n} (hg : g • p = q)
    (hsub : MulAut.conj g • p.subgroup = q.subgroup) :
    QuotientGroup.mapExponentResidual
        (MulEquiv.subgroupCongr hsub).toMonoidHom n
        (conjExponentResidualMulEquiv g p.subgroup n p.coset) =
      q.coset := by
  have h := cyclicDualPair_coset_eq hg
  dsimp only [CyclicDualPair.smul_coset] at h
  exact h

/-- **Corollary 4.8(1)**: for $t \mid n$ and $(H, h H^{[t]}) \in \mathcal{D}_G^{C_t}$,
$$(i_{t,n})_*(e^{G,t}_{H,h}) = \sum_{\substack{
[K, k K^{[n]}]_G \in G \backslash \mathcal{D}_G^{C_n},\\
[K, k K^{[t]}]_G = [H, h H^{[t]}]_G}} e^{G,n}_{K,k}.$$ -/
theorem cyclicIncl_primitiveIdempotent (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] {t n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (htn : t ∣ n) (H : Subgroup G) (h : H) :
    have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
    have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
    let _ := Classical.decEq (CyclicDualPairOrbit G t)
    let _ := Classical.decEq (CyclicDualPairOrbit G n)
    let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
      Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
    let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
    let _ : Finite (DualSubcharacterOrbit G ↥(Subgroup.nTorsion Kˣ n) K) :=
      finite_dualSubcharacterOrbit K
    let _ : Finite (CyclicDualPairOrbit G n) :=
      Finite.of_equiv _ (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n).symm
    let _ := Fintype.ofFinite (CyclicDualPairOrbit G n)
    cyclicInclAlgHom K K G htn (cyclicPrimitiveIdempotent K G t H h) =
      ∑ o ∈ Finset.univ.filter (fun o : CyclicDualPairOrbit G n ↦
        CyclicDualPairOrbit.mk ⟨o.out.subgroup,
          quotExponentResidualDvdHom _ htn o.out.coset⟩ =
        CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H t) h⟩),
        cyclicPrimitiveIdempotent K G n o.out.subgroup (Quotient.out o.out.coset) := by
  dsimp only
  classical
  have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
  have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
  let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  let _ : Finite (DualSubcharacterOrbit G ↥(Subgroup.nTorsion Kˣ n) K) :=
    finite_dualSubcharacterOrbit K
  let _ : Finite (CyclicDualPairOrbit G n) :=
    Finite.of_equiv _ (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n).symm
  let _ := Fintype.ofFinite (CyclicDualPairOrbit G n)
  apply (cyclicSpeciesAlgEquiv K G n).injective
  ext o'
  induction o' using CyclicDualPairOrbit.ind with | h q =>
  rcases q with ⟨L, c⟩
  induction c using QuotientGroup.induction_on with | H l =>
  rw [cyclicSpeciesAlgEquiv_apply_mk, ← AlgHom.comp_apply,
    cyclicSpeciesAlgHom_comp_cyclicInclAlgHom, cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent,
    map_sum, Finset.sum_apply]
  have hterm : ∀ o : CyclicDualPairOrbit G n,
      (cyclicSpeciesAlgEquiv K G n)
          (cyclicPrimitiveIdempotent K G n o.out.subgroup (Quotient.out o.out.coset))
          (CyclicDualPairOrbit.mk ⟨L, (l : L ⧸ Subgroup.exponentResidual L n)⟩) =
        if CyclicDualPairOrbit.mk
            ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩ = o then
          (1 : K) else 0 := fun o ↦ by
    rw [cyclicSpeciesAlgEquiv_apply_mk, cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent]
    have hcos_out : (⟨o.out.subgroup,
        QuotientGroup.mk' (Subgroup.exponentResidual o.out.subgroup n)
          (Quotient.out o.out.coset)⟩ : CyclicDualPair G n) = o.out := by
      rcases o.out with ⟨K₀, c₀⟩
      dsimp only
      exact congrArg (CyclicDualPair.mk K₀) (Quotient.out_eq' c₀)
    rw [hcos_out, CyclicDualPairOrbit.mk_out]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hquot_eq : CyclicDualPairOrbit.mk ⟨(CyclicDualPairOrbit.mk
      ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩).out.subgroup,
      quotExponentResidualDvdHom _ htn
        (CyclicDualPairOrbit.mk
          ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩).out.coset⟩ =
      CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩ := by
    obtain ⟨g, hg⟩ := CyclicDualPairOrbit.mk_eq_mk_iff.mp (CyclicDualPairOrbit.mk_out
      (CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩))
    rw [CyclicDualPairOrbit.mk_eq_mk_iff]
    refine ⟨g, ?_⟩
    set p₀ := (CyclicDualPairOrbit.mk
      ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩).out
    have hsub : MulAut.conj g • p₀.subgroup = L := congrArg CyclicDualPair.subgroup hg
    refine CyclicDualPair.ext hsub fun k₁ k₂ hk h1 ↦ ?_
    have hcos := congrArg (quotExponentResidualDvdHom L htn)
      (cyclicDualPair_smul_coset_eq hg hsub)
    dsimp only [CyclicDualPair.smul_coset] at h1
    have hcomm_map : quotExponentResidualDvdHom ↥(MulAut.conj g • p₀.subgroup) htn
        (conjExponentResidualMulEquiv g p₀.subgroup n p₀.coset) =
        conjExponentResidualMulEquiv g p₀.subgroup t
          (quotExponentResidualDvdHom p₀.subgroup htn p₀.coset) := by
      have hp₀_out : QuotientGroup.mk' (Subgroup.exponentResidual p₀.subgroup n)
          (Quotient.out p₀.coset) = p₀.coset := Quotient.out_eq' p₀.coset
      rw [← hp₀_out, conjExponentResidualMulEquiv_mk, quotExponentResidualDvdHom_mk,
        quotExponentResidualDvdHom_mk, conjExponentResidualMulEquiv_mk]
    have hcomm2 : quotExponentResidualDvdHom L htn
        (QuotientGroup.mapExponentResidual (MulEquiv.subgroupCongr hsub).toMonoidHom n
          (conjExponentResidualMulEquiv g p₀.subgroup n p₀.coset)) =
        QuotientGroup.mapExponentResidual (MulEquiv.subgroupCongr hsub).toMonoidHom t
          (quotExponentResidualDvdHom ↥(MulAut.conj g • p₀.subgroup) htn
            (conjExponentResidualMulEquiv g p₀.subgroup n p₀.coset)) := by
      set q₁ := conjExponentResidualMulEquiv g p₀.subgroup n p₀.coset
      have hq₁ : QuotientGroup.mk' (Subgroup.exponentResidual ↥(MulAut.conj g • p₀.subgroup) n)
          (Quotient.out q₁) = q₁ := Quotient.out_eq' q₁
      rw [← hq₁, mapExponentResidual_mk', quotExponentResidualDvdHom_mk,
        quotExponentResidualDvdHom_mk, mapExponentResidual_mk']
    have hcos_rhs : QuotientGroup.mapExponentResidual
        (MulEquiv.subgroupCongr hsub).toMonoidHom t
        (quotExponentResidualDvdHom ↥(MulAut.conj g • p₀.subgroup) htn
          (conjExponentResidualMulEquiv g p₀.subgroup n p₀.coset)) =
        QuotientGroup.mk' (Subgroup.exponentResidual L t) l := by
      rw [← hcomm2, hcos, quotExponentResidualDvdHom_mk]
    have h1' : QuotientGroup.mk' (Subgroup.exponentResidual ↥(MulAut.conj g • p₀.subgroup) t)
        ⟨k₁.1, k₁.2⟩ =
        quotExponentResidualDvdHom ↥(MulAut.conj g • p₀.subgroup) htn
          (conjExponentResidualMulEquiv g p₀.subgroup n p₀.coset) := by
      rw [hcomm_map]
      exact h1
    have hk1_map := congrArg (QuotientGroup.mapExponentResidual
      (MulEquiv.subgroupCongr hsub).toMonoidHom t) h1'
    rw [mapExponentResidual_mk', hcos_rhs] at hk1_map
    have hk2_eq : k₂ = (MulEquiv.subgroupCongr hsub).toMonoidHom ⟨k₁.1, k₁.2⟩ :=
      Subtype.ext hk.symm
    change QuotientGroup.mk' (Subgroup.exponentResidual L t) k₂ =
      QuotientGroup.mk' (Subgroup.exponentResidual L t) l
    rw [hk2_eq, hk1_map]
  simp only [hquot_eq]

/-- **Corollary 4.8(2)**: for $t \mid n$ and $(H, h H^{[n]}) \in \mathcal{D}_G^{C_n}$,
$$(\pi_{n,t})_*(e^{G,n}_{H,h}) = \sum_{\substack{
[K, k K^{[t]}]_G \in G \backslash \mathcal{D}_G^{C_t},\\
[K, k^{n/t} K^{[n]}]_G = [H, h H^{[n]}]_G}} e^{G,t}_{K,k}.$$ -/
theorem cyclicProj_primitiveIdempotent (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] {n t : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (htn : t ∣ n) (H : Subgroup G) (h : H) :
    have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
    have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
    let _ := Classical.decEq (CyclicDualPairOrbit G t)
    let _ := Classical.decEq (CyclicDualPairOrbit G n)
    let _ : Finite ↥(Subgroup.nTorsion Kˣ t) :=
      Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K t
    let _ := hasEnoughRootsOfUnity_nTorsion_units K G t
    let _ : Finite (DualSubcharacterOrbit G ↥(Subgroup.nTorsion Kˣ t) K) :=
      finite_dualSubcharacterOrbit K
    let _ : Finite (CyclicDualPairOrbit G t) :=
      Finite.of_equiv _ (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K t).symm
    let _ := Fintype.ofFinite (CyclicDualPairOrbit G t)
    cyclicProjAlgHom K K G htn (cyclicPrimitiveIdempotent K G n H h) =
      ∑ o ∈ Finset.univ.filter (fun o : CyclicDualPairOrbit G t ↦
        CyclicDualPairOrbit.mk ⟨o.out.subgroup,
          QuotientGroup.mk' (Subgroup.exponentResidual o.out.subgroup n)
            ((Quotient.out o.out.coset) ^ (n / t))⟩ =
        CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩),
        cyclicPrimitiveIdempotent K G t o.out.subgroup (Quotient.out o.out.coset) := by
  dsimp only
  classical
  have : NeZero t := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) htn⟩
  have : HasEnoughRootsOfUnity K t := HasEnoughRootsOfUnity.of_dvd K htn
  let _ : Finite ↥(Subgroup.nTorsion Kˣ t) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K t
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G t
  let _ : Finite (DualSubcharacterOrbit G ↥(Subgroup.nTorsion Kˣ t) K) :=
    finite_dualSubcharacterOrbit K
  let _ : Finite (CyclicDualPairOrbit G t) :=
    Finite.of_equiv _ (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K t).symm
  let _ := Fintype.ofFinite (CyclicDualPairOrbit G t)
  apply (cyclicSpeciesAlgEquiv K G t).injective
  ext o'
  induction o' using CyclicDualPairOrbit.ind with | h q =>
  rcases q with ⟨L, c⟩
  induction c using QuotientGroup.induction_on with | H l =>
  rw [cyclicSpeciesAlgEquiv_apply_mk, ← AlgHom.comp_apply,
    cyclicSpeciesAlgHom_comp_cyclicProjAlgHom, cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent,
    map_sum, Finset.sum_apply]
  have hterm : ∀ o : CyclicDualPairOrbit G t,
      (cyclicSpeciesAlgEquiv K G t)
          (cyclicPrimitiveIdempotent K G t o.out.subgroup (Quotient.out o.out.coset))
          (CyclicDualPairOrbit.mk ⟨L, (l : L ⧸ Subgroup.exponentResidual L t)⟩) =
        if CyclicDualPairOrbit.mk
            ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩ = o then
          (1 : K) else 0 := fun o ↦ by
    rw [cyclicSpeciesAlgEquiv_apply_mk, cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent]
    have hcos_out : (⟨o.out.subgroup,
        QuotientGroup.mk' (Subgroup.exponentResidual o.out.subgroup t)
          (Quotient.out o.out.coset)⟩ : CyclicDualPair G t) = o.out := by
      rcases o.out with ⟨K₀, c₀⟩
      dsimp only
      exact congrArg (CyclicDualPair.mk K₀) (Quotient.out_eq' c₀)
    rw [hcos_out, CyclicDualPairOrbit.mk_out]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hquot_eq : CyclicDualPairOrbit.mk ⟨(CyclicDualPairOrbit.mk
      ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩).out.subgroup,
      QuotientGroup.mk' (Subgroup.exponentResidual
          (CyclicDualPairOrbit.mk
            ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩).out.subgroup n)
        ((Quotient.out (CyclicDualPairOrbit.mk
          ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩).out.coset) ^ (n / t))⟩ =
      CyclicDualPairOrbit.mk
        ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ (n / t))⟩ := by
    obtain ⟨g, hg⟩ := CyclicDualPairOrbit.mk_eq_mk_iff.mp (CyclicDualPairOrbit.mk_out
      (CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩))
    rw [CyclicDualPairOrbit.mk_eq_mk_iff]
    refine ⟨g, ?_⟩
    set p₀ := (CyclicDualPairOrbit.mk
      ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L t) l⟩).out
    have hsub : MulAut.conj g • p₀.subgroup = L := congrArg CyclicDualPair.subgroup hg
    refine CyclicDualPair.ext hsub fun k₁ k₂ hk h1 ↦ ?_
    have hcos := cyclicDualPair_smul_coset_eq hg hsub
    dsimp only [CyclicDualPair.smul_coset] at h1
    have hp₀_out : QuotientGroup.mk' (Subgroup.exponentResidual p₀.subgroup t)
        (Quotient.out p₀.coset) = p₀.coset := Quotient.out_eq' p₀.coset
    rw [← hp₀_out, conjExponentResidualMulEquiv_mk, mapExponentResidual_mk'] at hcos
    have hcos' : QuotientGroup.mk' (Subgroup.exponentResidual L t)
        (MulEquiv.subgroupCongr hsub
          (conjSubgroupMulEquiv p₀.subgroup g (Quotient.out p₀.coset))) =
        QuotientGroup.mk' (Subgroup.exponentResidual L t) l := hcos
    let cQ : CommGroup (↥L ⧸ Subgroup.exponentResidual (↥L) n) :=
      { toGroup := inferInstance, mul_comm := IsMulCommutative.is_comm.comm }
    let φ : ↥L →* (↥L ⧸ Subgroup.exponentResidual (↥L) n) :=
      { toFun := fun x ↦ (QuotientGroup.mk' (Subgroup.exponentResidual (↥L) n) x) ^ (n / t)
        map_one' := by rw [map_one, one_pow]
        map_mul' := fun a b ↦ by
          rw [map_mul]
          exact @mul_pow _ cQ.toCommMonoid _ _ (n / t) }
    have hφ_pow : ∀ x : ↥L, (φ x) ^ t = 1 := fun x ↦ by
      dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← pow_mul, Nat.div_mul_cancel htn]
      exact Subgroup.pow_mk_exponentResidual_eq_one (↥L) n _
    have hpow_n := congrArg (@QuotientGroup.exponentResidualLift (↥L) _ _ cQ t φ hφ_pow) hcos'
    change (QuotientGroup.mk' (Subgroup.exponentResidual L n)
        (MulEquiv.subgroupCongr hsub
          (conjSubgroupMulEquiv p₀.subgroup g (Quotient.out p₀.coset)))) ^ (n / t) =
      (QuotientGroup.mk' (Subgroup.exponentResidual L n) l) ^ (n / t) at hpow_n
    rw [← map_pow, ← map_pow] at hpow_n
    have hconj_pow :
        conjSubgroupMulEquiv p₀.subgroup g ((Quotient.out p₀.coset) ^ (n / t)) =
          (conjSubgroupMulEquiv p₀.subgroup g (Quotient.out p₀.coset)) ^ (n / t) :=
      map_pow _ _ _
    have hpow_l : QuotientGroup.mk' (Subgroup.exponentResidual L n)
        ((MulEquiv.subgroupCongr hsub).toMonoidHom
          (conjSubgroupMulEquiv p₀.subgroup g ((Quotient.out p₀.coset) ^ (n / t)))) =
        QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ (n / t)) := by
      rw [hconj_pow, MulEquiv.coe_toMonoidHom, map_pow]
      exact hpow_n
    have h1' : QuotientGroup.mk' (Subgroup.exponentResidual ↥(MulAut.conj g • p₀.subgroup) n)
        ⟨k₁.1, k₁.2⟩ =
        QuotientGroup.mk' (Subgroup.exponentResidual ↥(MulAut.conj g • p₀.subgroup) n)
          (conjSubgroupMulEquiv p₀.subgroup g ((Quotient.out p₀.coset) ^ (n / t))) := by
      rw [conjExponentResidualMulEquiv_mk] at h1
      exact h1
    have hk1_map := congrArg (QuotientGroup.mapExponentResidual
      (MulEquiv.subgroupCongr hsub).toMonoidHom n) h1'
    rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hk1_map
    have hk2_eq : k₂ = (MulEquiv.subgroupCongr hsub).toMonoidHom ⟨k₁.1, k₁.2⟩ :=
      Subtype.ext hk.symm
    change QuotientGroup.mk' (Subgroup.exponentResidual L n) k₂ =
      QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ (n / t))
    rw [hk2_eq, hk1_map, hpow_l]
  simp only [hquot_eq]

/-- **Corollary 4.8(3)**: for $t = 1$,
$$(\pi_{n,1})_*(e^{G,n}_{H,h}) = \begin{cases} e^{G,1}_{H,1} & \text{if } h \in H^{[n]},\\
0 & \text{otherwise.} \end{cases}$$ -/
theorem cyclicProj_one_primitiveIdempotent (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    let _ := Classical.decPred fun x : H ↦ x ∈ Subgroup.exponentResidual H n
    cyclicProjAlgHom K K G (one_dvd n) (cyclicPrimitiveIdempotent K G n H h) =
      if h ∈ Subgroup.exponentResidual H n then
        cyclicPrimitiveIdempotent K G 1 H 1
      else 0 := by
  dsimp only
  classical
  have : HasEnoughRootsOfUnity K 1 := HasEnoughRootsOfUnity.of_dvd K (one_dvd n)
  apply (cyclicSpeciesAlgEquiv K G 1).injective
  ext o'
  induction o' using CyclicDualPairOrbit.ind with | h q =>
  rcases q with ⟨L, c⟩
  induction c using QuotientGroup.induction_on with | H l =>
  rw [cyclicSpeciesAlgEquiv_apply_mk, ← AlgHom.comp_apply,
    cyclicSpeciesAlgHom_comp_cyclicProjAlgHom,
    cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent, Nat.div_one]
  by_cases hh : h ∈ Subgroup.exponentResidual H n
  · simp only [hh, ↓reduceIte, cyclicSpeciesAlgEquiv_apply_mk,
      cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent]
    have hiff : CyclicDualPairOrbit.mk
          ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ n)⟩ =
          CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ ↔
        CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L 1) l⟩ =
          CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H 1) 1⟩ := by
      have hl_res : l ^ n ∈ Subgroup.exponentResidual L n :=
        Subgroup.pow_mem_exponentResidual (↥L) n l
      have hH1 : Subgroup.exponentResidual H 1 = ⊤ := Subgroup.exponentResidual_one H
      rw [CyclicDualPairOrbit.mk_eq_mk_iff, CyclicDualPairOrbit.mk_eq_mk_iff]
      refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
      · have hsub : MulAut.conj g • L = H := congrArg CyclicDualPair.subgroup hg
        refine CyclicDualPair.ext hsub fun k₁ k₂ _ _ ↦ ?_
        apply QuotientGroup.eq.mpr
        exact (SetLike.ext_iff.mp hH1 _).mpr trivial
      · have hsub : MulAut.conj g • L = H := congrArg CyclicDualPair.subgroup hg
        refine CyclicDualPair.ext hsub fun k₁ k₂ hk h1 ↦ ?_
        have hln1 : QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ n) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hl_res
        have hh1 : QuotientGroup.mk' (Subgroup.exponentResidual H n) h = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hh
        have h1' : QuotientGroup.mk' (Subgroup.exponentResidual ↥(MulAut.conj g • L) n)
            ⟨k₁.1, k₁.2⟩ =
            conjExponentResidualMulEquiv g L n
              (QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ n)) := by
          dsimp only [CyclicDualPair.smul_coset] at h1
          exact h1
        have hk1_map := congrArg (QuotientGroup.mapExponentResidual
          (MulEquiv.subgroupCongr hsub).toMonoidHom n) h1'
        rw [mapExponentResidual_mk', hln1, map_one, map_one] at hk1_map
        have hk2_eq : k₂ = (MulEquiv.subgroupCongr hsub).toMonoidHom ⟨k₁.1, k₁.2⟩ :=
          Subtype.ext hk.symm
        change QuotientGroup.mk' (Subgroup.exponentResidual H n) k₂ =
          QuotientGroup.mk' (Subgroup.exponentResidual H n) h
        rw [hk2_eq, hk1_map, hh1]
    simp only [hiff]
  · simp only [hh, ↓reduceIte, map_zero, Pi.zero_apply]
    have hne : CyclicDualPairOrbit.mk
        ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ n)⟩ ≠
        CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ := by
      intro heq
      obtain ⟨g, hg⟩ := CyclicDualPairOrbit.mk_eq_mk_iff.mp heq
      have hcos := cyclicDualPair_coset_eq hg
      dsimp only [CyclicDualPair.smul_coset] at hcos
      have hln1 : QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ n) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.pow_mem_exponentResidual (↥L) n l)
      have hconj1 : conjExponentResidualMulEquiv g L n
          (QuotientGroup.mk' (Subgroup.exponentResidual L n) (l ^ n)) = 1 := by
        rw [hln1, map_one]
      rw [hconj1, map_one] at hcos
      exact hh ((QuotientGroup.eq_one_iff _).mp hcos.symm)
    simp only [hne, ↓reduceIte]

end CyclicFiberChange

/-! ### 4. Formalization Note on `main.tex` Line 246 vs Line 240 and Line 416 -/

section SpeciesBasisErratum

/-- For every finite group $G$, commutative group $A$, commutative ring $K$, dual subcharacter
$p = (H, \Phi) \in \mathcal{D}_G^A$, and basis element $[L, \phi]_G \in B^A(G)$,
$s^{G,A}_{H,\Phi}([L, \phi]_G)$ equals the composite
$\Phi(\pi_H(\mathrm{res}^G_H([L, \phi]_G)))$ (`main.tex`, line 240). -/
theorem speciesRingHom_eq_lift_trunc_resAlgHom (K : Type*) (G : Type u) (A : Type v)
    [CommRing K] [Group G] [Finite G] [CommGroup A]
    (p : DualSubcharacter G A K) (q : Subcharacter G A) :
    let _ : Finite p.subgroup := Subtype.finite
    speciesRingHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      (MonoidAlgebra.lift ℤ K (p.subgroup →* A) ((Units.coeHom K).comp p.hom))
        (truncHomMap ℤ p.subgroup A
          (resAlgHom ℤ p.subgroup (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)))) := by
  classical
  let H : Subgroup G := p.subgroup
  let _ : Finite H := Subtype.finite
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
  let preTop : ((⊤ : Subgroup H) →* A) →* (H →* A) :=
    { toFun := fun ψ ↦ ψ.comp Subgroup.topEquiv.symm.toMonoidHom
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let pTop : DualSubcharacter H A K := ⟨⊤, p.hom.comp preTop⟩
  have hpTop_basis : ∀ r : Subcharacter H A,
      speciesAlgHom K H A pTop (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk r)) =
        (MonoidAlgebra.lift ℤ K (H →* A) ((Units.coeHom K).comp p.hom))
          (truncHomMap ℤ H A (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk r))) := by
    intro r
    let _ := Fintype.ofFinite (H ⧸ r.subgroup)
    by_cases htop : r.subgroup = ⊤
    · let ψ : H →* A :=
        (r.hom.comp (MulEquiv.subgroupCongr htop).symm.toMonoidHom).comp
          Subgroup.topEquiv.symm.toMonoidHom
      have horb : SubcharacterOrbit.mk r =
          SubcharacterOrbit.mk
            ⟨(⊤ : Subgroup H), ψ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)⟩ := by
        refine congrArg SubcharacterOrbit.mk ?_
        refine Subcharacter.ext htop fun x hx₁ hx₂ ↦ ?_
        dsimp only [ψ]
        simp only [MonoidHom.comp_apply]
        congr 1
      rw [horb, truncHomMap_basis_top, MonoidAlgebra.lift_single, one_smul,
        speciesAlgHom_basis]
      let _ := Fintype.ofFinite (H ⧸ (⊤ : Subgroup H))
      have huniv : (Finset.univ : Finset (H ⧸ (⊤ : Subgroup H))) = {QuotientGroup.mk 1} := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        induction c using QuotientGroup.induction_on with | H y =>
        exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
      change (∑ c ∈ (Finset.univ : Finset (H ⧸ (⊤ : Subgroup H))), _) = _
      rw [huniv, Finset.sum_singleton, cosetSpeciesTerm_mk]
      have hle : pTop.subgroup ≤ MulAut.conj (1 : H) • (⊤ : Subgroup H) := fun _ _ ↦ by
        rw [map_one, one_smul]; trivial
      simp only [hle, ↓reduceDIte]
      change ((p.hom (preTop ((Subcharacter.conjHom (1 : H)
        (ψ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H))).comp (Subgroup.inclusion hle))) :
        Kˣ) : K) = ((p.hom ψ : Kˣ) : K)
      congr 2
      ext x
      change ψ ((1 : H)⁻¹ * x * 1) = ψ x
      congr 1
      group
    · rw [truncHomMap_basis_of_ne_top ℤ H A htop, map_zero, speciesAlgHom_basis]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      induction c using QuotientGroup.induction_on with | H y =>
      rw [cosetSpeciesTerm_mk]
      have hnot : ¬ (pTop.subgroup ≤ MulAut.conj y • r.subgroup) := fun hle ↦ htop <| by
        have h1 : MulAut.conj y • r.subgroup = ⊤ := top_le_iff.mp hle
        have h2 := congrArg ((MulAut.conj y)⁻¹ • ·) h1
        rw [inv_smul_smul] at h2
        rw [eq_top_iff]
        intro x _
        rw [h2]
        exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr trivial
      simp only [hnot, ↓reduceDIte]
  have hp_eq :
      (⟨pTop.subgroup.map H.subtype,
          pTop.hom.comp (resGhostPrecompEquiv H pTop.subgroup).toMonoidHom⟩ :
        DualSubcharacter G A K) = p := by
    have hsub : (⊤ : Subgroup H).map H.subtype = H := by
      ext g
      simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
    refine DualSubcharacter.ext hsub fun φ₁ φ₂ hφ ↦ ?_
    change p.hom (preTop (resGhostPrecompEquiv H ⊤ φ₁)) = p.hom φ₂
    congr 1
    ext x
    exact hφ x.1 ⟨x, trivial, rfl⟩ x.2
  have hlhs :
      speciesRingHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
        speciesAlgHom K H A pTop
          (resAlgHom K H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q))) := by
    rw [speciesRingHom_basis, speciesAlgHom_resAlgHom, hp_eq]
  change speciesRingHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
    (MonoidAlgebra.lift ℤ K (H →* A) ((Units.coeHom K).comp p.hom))
      (truncHomMap ℤ H A
        (resAlgHom ℤ H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q))))
  rw [hlhs, resAlgHom_basis, resAlgHom_basis, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  induction d using Quotient.inductionOn' with | h g =>
  change speciesAlgHom K H A pTop (resDoubleCosetTerm K H q (DoubleCoset.mk H q.subgroup g)) =
    (MonoidAlgebra.lift ℤ K (H →* A) ((Units.coeHom K).comp p.hom))
      (truncHomMap ℤ H A (resDoubleCosetTerm ℤ H q (DoubleCoset.mk H q.subgroup g)))
  rw [resDoubleCosetTerm_mk, resDoubleCosetTerm_mk]
  exact hpTop_basis _

private lemma exponent_multiplicative_zmod_three :
    Monoid.exponent (Multiplicative (ZMod 3)) = 3 := by
  refine Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ by revert x; decide) ?_
  have ho : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 :=
    (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, fun m hm3 hm0 ↦ by
      rcases m with _ | _ | _ | m
      · exact absurd rfl hm0.ne'
      · decide
      · decide
      · omega⟩
  have hdvd := Monoid.order_dvd_exponent (Multiplicative.ofAdd (1 : ZMod 3))
  rwa [ho] at hdvd

private lemma exponent_nTorsion_multiplicative_zmod_three :
    Monoid.exponent ↥(Subgroup.nTorsion (Multiplicative (ZMod 3))
      (Monoid.exponent (Multiplicative (ZMod 3)))) = 3 := by
  have htop : Subgroup.nTorsion (Multiplicative (ZMod 3))
      (Monoid.exponent (Multiplicative (ZMod 3))) = ⊤ := by
    rw [exponent_multiplicative_zmod_three, Subgroup.nTorsion_eq_top_iff]
    intro a; revert a; decide
  let e : ↥(Subgroup.nTorsion (Multiplicative (ZMod 3))
      (Monoid.exponent (Multiplicative (ZMod 3)))) ≃* Multiplicative (ZMod 3) :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  rw [Monoid.exponent_eq_of_mulEquiv e, exponent_multiplicative_zmod_three]

private def zmodThreeToUnits {K : Type*} [Field K] (u : Kˣ) (hu : u ^ 3 = 1) :
    Multiplicative (ZMod 3) →* Kˣ where
  toFun x := u ^ ZMod.val (Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by
    change u ^ ZMod.val (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      u ^ ZMod.val (Multiplicative.toAdd x) * u ^ ZMod.val (Multiplicative.toAdd y)
    rw [ZMod.val_add, ← pow_add]
    conv_rhs =>
      rw [← Nat.div_add_mod
        (ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)) 3,
        pow_add, pow_mul, hu, one_pow, one_mul]

/-- **Counterexample to the literal inverted-character print in `main.tex` line 246**:
on $G = C_3$ and $A = C_3$ over any field $K$ containing a root of unity of order
$\mathrm{exp}(A_{\mathrm{exp}(G)})$ (in particular any characteristic-zero field satisfying the
standing hypotheses of `\S 3`, line 238), there exist $(H, \Phi) \in \mathcal{D}_G^A$ and
$(L, \phi) \in \mathcal{M}_G^A$ for which $(\Phi \circ \pi_H \circ \mathrm{res}^G_H)([L, \phi]_G)$
(`main.tex`, line 240) differs from the inverted-character sum
$\sum_{gL \in G/L,\, H \le {}^g L} \Phi(({}^g\phi|_H)^{-1})$ printed on `main.tex` line 246. -/
theorem speciesRingHom_inv_formula_counterexample (K : Type*) [Field K]
    [hK : HasEnoughRootsOfUnity K
      (Monoid.exponent ↥(Subgroup.nTorsion (Multiplicative (ZMod 3))
        (Monoid.exponent (Multiplicative (ZMod 3)))))] :
    let G := Multiplicative (ZMod 3)
    let A := Multiplicative (ZMod 3)
    let _ := Classical.decPred fun c : G ⧸ (⊤ : Subgroup G) ↦
      (⊤ : Subgroup G) ≤ MulAut.conj c.out • (⊤ : Subgroup G)
    ∃ (p : DualSubcharacter G A K) (q : Subcharacter G A),
      speciesRingHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) ≠
        let _ := Fintype.ofFinite (G ⧸ q.subgroup)
        let _ := Classical.decPred fun c : G ⧸ q.subgroup ↦
          p.subgroup ≤ MulAut.conj c.out • q.subgroup
        ∑ c : G ⧸ q.subgroup,
          if h : p.subgroup ≤ MulAut.conj c.out • q.subgroup then
            ((p.hom (((Subcharacter.conjHom c.out q.hom).comp (Subgroup.inclusion h))⁻¹) : Kˣ) : K)
          else 0 := by
  classical
  let G := Multiplicative (ZMod 3)
  let A := Multiplicative (ZMod 3)
  have hK3 : HasEnoughRootsOfUnity K 3 := by
    rwa [exponent_nTorsion_multiplicative_zmod_three] at hK
  obtain ⟨ζ, hζ⟩ := @HasEnoughRootsOfUnity.exists_isPrimitiveRoot K _ 3 hK3
  let uζ : Kˣ := (hζ.isUnit (by decide : 3 ≠ 0)).unit
  have huζ_val : (uζ : K) = ζ := IsUnit.unit_spec _
  have huζ_pow : uζ ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, huζ_val, hζ.pow_eq_one,
    Units.val_one])
  let g₁ : (⊤ : Subgroup G) := ⟨Multiplicative.ofAdd (1 : ZMod 3), trivial⟩
  let evalG₁ : ((⊤ : Subgroup G) →* A) →* A :=
    { toFun := fun ψ ↦ ψ g₁
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let p : DualSubcharacter G A K := ⟨⊤, (zmodThreeToUnits uζ huζ_pow).comp evalG₁⟩
  let q : Subcharacter G A := ⟨⊤, Subgroup.topEquiv.toMonoidHom⟩
  refine ⟨p, q, ?_⟩
  let _ := Fintype.ofFinite (G ⧸ q.subgroup)
  have huniv : (Finset.univ : Finset (G ⧸ q.subgroup)) = {QuotientGroup.mk 1} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    induction c using QuotientGroup.induction_on with | H g =>
    exact QuotientGroup.eq.mpr trivial
  have hlhs :
      speciesRingHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) = ζ := by
    rw [speciesRingHom_basis, speciesAlgHom_basis]
    change (∑ c ∈ (Finset.univ : Finset (G ⧸ q.subgroup)), cosetSpeciesTerm p q c) = ζ
    rw [huniv, Finset.sum_singleton, cosetSpeciesTerm_mk]
    have hle : p.subgroup ≤ MulAut.conj (1 : G) • q.subgroup := fun _ _ ↦ by
      rw [map_one, one_smul]; trivial
    simp only [hle, ↓reduceDIte]
    change (((zmodThreeToUnits uζ huζ_pow) (((Subcharacter.conjHom 1 q.hom).comp
      (Subgroup.inclusion hle)) g₁) : Kˣ) : K) = ζ
    have hval1 : ((Subcharacter.conjHom (1 : G) q.hom).comp (Subgroup.inclusion hle)) g₁ =
        Multiplicative.ofAdd (1 : ZMod 3) := by
      change (1 : G)⁻¹ * Multiplicative.ofAdd (1 : ZMod 3) * 1 = Multiplicative.ofAdd (1 : ZMod 3)
      group
    rw [hval1]
    change ((uζ ^ ZMod.val (1 : ZMod 3) : Kˣ) : K) = ζ
    rw [ZMod.val_one, pow_one, huζ_val]
  have hrhs :
      (∑ c : G ⧸ q.subgroup,
        if h : p.subgroup ≤ MulAut.conj c.out • q.subgroup then
          ((p.hom (((Subcharacter.conjHom c.out q.hom).comp (Subgroup.inclusion h))⁻¹) : Kˣ) : K)
        else 0) = ζ⁻¹ := by
    rw [huniv, Finset.sum_singleton]
    set c₀ : G ⧸ q.subgroup := QuotientGroup.mk 1
    have hle : p.subgroup ≤ MulAut.conj c₀.out • q.subgroup := fun _ _ ↦
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr trivial
    simp only [hle, ↓reduceDIte]
    have hcomm_out : c₀.out⁻¹ * (g₁ : G) * c₀.out = (g₁ : G) := by
      rw [mul_assoc, mul_comm (g₁ : G) c₀.out, inv_mul_cancel_left]
    rw [map_inv, Units.val_inv_eq_inv_val]
    congr 1
    change (((zmodThreeToUnits uζ huζ_pow)
      (((Subcharacter.conjHom c₀.out q.hom).comp (Subgroup.inclusion hle)) g₁) : Kˣ) : K) = ζ
    have hval1 : ((Subcharacter.conjHom c₀.out q.hom).comp (Subgroup.inclusion hle)) g₁ =
        Multiplicative.ofAdd (1 : ZMod 3) := hcomm_out
    rw [hval1]
    change ((uζ ^ ZMod.val (1 : ZMod 3) : Kˣ) : K) = ζ
    rw [ZMod.val_one, pow_one, huζ_val]
  have hne : ζ ≠ ζ⁻¹ := fun heq ↦ by
    have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero (by decide)
    have hζ2 : ζ ^ 2 = 1 := by
      calc ζ ^ 2 = ζ * ζ := sq ζ
        _ = ζ * ζ⁻¹ := congrArg (ζ * ·) heq
        _ = 1 := mul_inv_cancel₀ hζ_ne0
    have hdvd : 3 ∣ 2 := hζ.dvd_of_pow_eq_one 2 hζ2
    omega
  intro hsum
  have hrhs' :
      (let _ := Fintype.ofFinite (G ⧸ q.subgroup)
       let _ := Classical.decPred fun c : G ⧸ q.subgroup ↦
         p.subgroup ≤ MulAut.conj c.out • q.subgroup
       ∑ c : G ⧸ q.subgroup,
         if h : p.subgroup ≤ MulAut.conj c.out • q.subgroup then
           ((p.hom (((Subcharacter.conjHom c.out q.hom).comp (Subgroup.inclusion h))⁻¹) : Kˣ) : K)
         else 0) = ζ⁻¹ := by
    convert hrhs using 2
  exact hne (hlhs.symm.trans (hsum.trans hrhs'))

/-- Concrete non-vacuity witness for `speciesRingHom_inv_formula_counterexample` over
$\mathbb{Q}(\zeta_3)$ (`CyclotomicField 3 ℚ`), $G = C_3$, and $A = C_3$: all standing
hypotheses of `main.tex` line 238 hold jointly and the counterexample is inhabited. -/
theorem speciesRingHom_inv_formula_nonvacuous :
    let G := Multiplicative (ZMod 3)
    let A := Multiplicative (ZMod 3)
    CharZero (CyclotomicField 3 ℚ) ∧
      Finite ↥(Subgroup.nTorsion A (Monoid.exponent G)) ∧
      ∃ (_ : HasEnoughRootsOfUnity (CyclotomicField 3 ℚ)
          (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))))
        (p : DualSubcharacter G A (CyclotomicField 3 ℚ)) (q : Subcharacter G A),
        speciesRingHom (CyclotomicField 3 ℚ) G A p
            (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) ≠
          let _ := Fintype.ofFinite (G ⧸ q.subgroup)
          let _ := Classical.decPred fun c : G ⧸ q.subgroup ↦
            p.subgroup ≤ MulAut.conj c.out • q.subgroup
          ∑ c : G ⧸ q.subgroup,
            if h : p.subgroup ≤ MulAut.conj c.out • q.subgroup then
              ((p.hom (((Subcharacter.conjHom c.out q.hom).comp (Subgroup.inclusion h))⁻¹) :
                (CyclotomicField 3 ℚ)ˣ) : CyclotomicField 3 ℚ)
            else 0 := by
  let G := Multiplicative (ZMod 3)
  let A := Multiplicative (ZMod 3)
  let _ : NeZero (3 : ℚ) := ⟨by norm_num⟩
  have hK3 : HasEnoughRootsOfUnity (CyclotomicField 3 ℚ) 3 :=
    (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity (CyclotomicField 3 ℚ) 3).mp
      ((CyclotomicField.isCyclotomicExtension 3 ℚ).exists_isPrimitiveRoot
        (Set.mem_singleton 3) (by decide))
  have hK_exp : HasEnoughRootsOfUnity (CyclotomicField 3 ℚ)
      (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))) := by
    rwa [exponent_nTorsion_multiplicative_zmod_three]
  obtain ⟨p, q, hpq⟩ := @speciesRingHom_inv_formula_counterexample (CyclotomicField 3 ℚ) _ hK_exp
  exact ⟨inferInstance, Subtype.finite, hK_exp, p, q, hpq⟩

end SpeciesBasisErratum

end Papers.arxiv_2406_14513
