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

public import Papers.arxiv_2406_14513.Section2Example
public import Papers.arxiv_2406_14513.Section4Maps
public import Papers.arxiv_2406_14513.Section5Conductors
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Section 5 (Part 4): Field-Extension Invariance, Main Theorem 5.1, Extreme Cases, and Example 5.7

This module completes the formalization of Section 5 of Benjamín García and Alberto G.
Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 455–470 and 599–607):

1. **Field-extension invariance and $\mathbb{Q}[\zeta]$-rationality (`\S 5`, line 455)**:
   - `hasEnoughRootsOfUnity_of_algebra`: enough roots of unity descend along field extensions.
   - `mapDualSubcharacter`: base change
     $\mathcal{D}_G^A(\mathbb{K}) \to \mathcal{D}_G^A(\mathbb{L})$
     along $\mathbb{K} \hookrightarrow \mathbb{L}$, preserving stabilizers.
   - `primitiveIdempotent_coeff_mem_adjoin`: every monomial-basis coefficient of
     $e^{G,A}_{H,\Phi}$ lies in $\mathbb{Q}[\zeta]$.
   - `primitiveIdempotent_coeff_map` and `conductor_fieldExtension`: conductors $c^{G,A}_{H,\Phi}$
     are invariant under field extensions $\mathbb{L}/\mathbb{K}$.
   - `nTorsionUnitsEquiv`, `cyclicConductor_fieldExtension`, and
     `cyclicConductor_eq_of_hasEnoughRootsOfUnity`: cyclic conductors $c^{G,n}_{H,h}$ do not depend
     on the characteristic-zero field $\mathbb{K}$ containing enough $n$-th roots of unity.
2. **Main Theorem 5.1 (`cyclicConductor_eq`, `\thlabel{GRThm}`, lines 459–464)**:
   $$c^{G,n}_{H,h} = [N_G(H, h H^{[n]}) : H^{[n]}] \, [H^{[n]} : H']_0$$
   whenever $n \mid \mathrm{exp}(G)$ and $\gcd(n, \mathrm{exp}(G)/n) = 1$.
3. **Extreme cases (`main.tex`, lines 466–470)**:
   - `cyclicConductor_one` and `cyclicConductor_one_one`: $n = 1$ (Burnside ring), giving
     $c^{G,1}_{H,h} = [N_G(H) : H] \, [H : H']_0$.
   - `exponentResidual_exponent_eq_commutator` and `cyclicConductor_exponent`: $n = \mathrm{exp}(G)$
     (monomial representation ring, Müller's theorem), giving
     $c^{G,\mathrm{exp}(G)}_{H,h} = [N_G(H, h H') : H']$.
   - `perm_fin_three_cyclicConductor_witness`: concrete non-abelian check on $S_3$ at $n = 2$
     over $\mathbb{Q}$.
4. **Example 5.7 (`main.tex`, lines 605–607)**:
   - `exists_exponent_eq_prime_pow_mul_coprime`: $p$-primary factorization
     $\mathrm{exp}(G) = p^m n$ with $m \ge 1$ and $\gcd(p, n) = 1$ when $\mathrm{char}(F) = p > 0$
     divides $|G|$.
   - `hasEnoughRootsOfUnity_of_charP_splits` and `nTorsion_units_exponent_eq_of_charP`: in a field
     $F$ of characteristic $p > 0$ where $X^{\mathrm{exp}(G)} - 1$ splits and
     $\mathrm{exp}(G) = p^m n$ with $\gcd(p, n) = 1$, $(F^\times)_{\mathrm{exp}(G)} = (F^\times)_n$
     is cyclic of order $n$.
   - `monomialRepRingEquivCyclic` and `monomialRepRingEquivNTorsionUnits`: ring isomorphism
     $D^F(G) \simeq+* B^{C_n}(G)$.
   - `cyclicConductor_of_not_dvd_index_commutator` and
     `cyclicConductor_of_index_commutator_eq_prime_pow_mul`: the two conductor cases
     $p \nmid [H : H']$ ($H^{[n]} = H'$, $c^{G,n}_{H,h} = [N_G(H, h H') : H']$) and
     $[H : H'] = p^a t$ ($a \ge 1$, $\gcd(p, t) = 1$, giving $[H : H^{[n]}] = t$,
     $[H^{[n]} : H'] = p^a$, and $c^{G,n}_{H,h} = [N_G(H, h H^{[n]}) : H] \, t \, p$), together
     with the concrete $S_3$ witness `perm_fin_three_example57_witness` over $\mathbb{F}_3$.

## Source correspondence

- `main.tex` (`\S 5`, lines 455–470 and 599–607):
  - `hasEnoughRootsOfUnity_of_algebra`, `mapDualSubcharacter`,
    `primitiveIdempotent_coeff_mem_adjoin`, `primitiveIdempotent_coeff_map`,
    `conductor_fieldExtension`, `nTorsionUnitsEquiv`, `cyclicConductor_fieldExtension`,
    `cyclicConductor_eq_of_hasEnoughRootsOfUnity`: `\S 5`, line 455.
  - `cyclicConductor_eq`: Theorem 5.1 (`\thlabel{GRThm}`, lines 459–464, proof lines 601–603).
  - `cyclicConductor_one`, `cyclicConductor_one_one`, `cyclicConductor_exponent`: `\S 5`,
    lines 466–470.
  - `exists_exponent_eq_prime_pow_mul_coprime`, `hasEnoughRootsOfUnity_of_charP_splits`,
    `nTorsion_units_exponent_eq_of_charP`, `monomialRepRingEquivCyclic`,
    `monomialRepRingEquivNTorsionUnits`, `cyclicConductor_of_not_dvd_index_commutator`,
    `cyclicConductor_of_index_commutator_eq_prime_pow_mul`: Example 5.7 (`\S 5`, lines 605–607).

## Formalization Notes

None.
-/

public section

open scoped Pointwise BigOperators
open UniqueFactorizationMonoid

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Field-Extension Invariance and $\mathbb{Q}[\zeta]$-Rationality -/

section FieldInvariance

private lemma incidenceAlgebra_mu_eq_intCast (K : Type*) [Field K] {α : Type*}
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] (a b : α) :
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

/-- If `K` has enough `m`-th roots of unity ($m \ne 0$), then any field extension `L` of `K`
also has enough `m`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_of_algebra (K L : Type*) [Field K] [Field L] [Algebra K L]
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity K m] :
    HasEnoughRootsOfUnity L m := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  exact (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity L m).mp
    ⟨algebraMap K L ζ, hζ.map_of_injective (algebraMap K L).injective⟩

/-- Base change of a dual subcharacter $(H, \Phi) \in \mathcal{D}_G^A(\mathbb{K})$ along a field
extension $\mathbb{K} \hookrightarrow \mathbb{L}$. -/
@[expose] def mapDualSubcharacter {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L]
    (p : DualSubcharacter G A K) : DualSubcharacter G A L where
  subgroup := p.subgroup
  hom := (Units.map (algebraMap K L).toMonoidHom).comp p.hom

/-- Unfolding lemma for `mapDualSubcharacter`. -/
theorem mapDualSubcharacter_def {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L] (p : DualSubcharacter G A K) :
    mapDualSubcharacter L p =
      ⟨p.subgroup, (Units.map (algebraMap K L).toMonoidHom).comp p.hom⟩ := rfl

/-- The underlying subgroup of `mapDualSubcharacter L p` is `p.subgroup`. -/
@[simp] theorem mapDualSubcharacter_subgroup {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L] (p : DualSubcharacter G A K) :
    (mapDualSubcharacter L p).subgroup = p.subgroup := rfl

/-- The dual character of `mapDualSubcharacter L p` is post-composition with `algebraMap K L`. -/
@[simp] theorem mapDualSubcharacter_hom {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L] (p : DualSubcharacter G A K) :
    (mapDualSubcharacter L p).hom = (Units.map (algebraMap K L).toMonoidHom).comp p.hom := rfl

/-- `mapDualSubcharacter L` is injective since `algebraMap K L` is injective. -/
theorem mapDualSubcharacter_injective {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L] :
    Function.Injective (mapDualSubcharacter (G := G) (A := A) (K := K) L) := by
  intro p q hpq
  have h1 := DualSubcharacter.eq_iff.mp hpq
  refine DualSubcharacter.ext h1.1 fun ψ ψ' hψ ↦ ?_
  have hmap := h1.2 ψ ψ' hψ
  exact Units.map_injective (algebraMap K L).injective hmap

/-- `mapDualSubcharacter L` is $G$-equivariant. -/
theorem mapDualSubcharacter_smul {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L]
    (g : G) (p : DualSubcharacter G A K) :
    mapDualSubcharacter L (g • p) = g • mapDualSubcharacter L p := by
  refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
  let ψ₀ : ↥(g • p).subgroup →* A := ψ
  have h1 : (mapDualSubcharacter L (g • p)).hom ψ =
      Units.map (algebraMap K L).toMonoidHom ((g • p).hom ψ₀) := rfl
  have h2 : (g • mapDualSubcharacter L p).hom ψ' =
      Units.map (algebraMap K L).toMonoidHom
        (p.hom ((conjHomMulEquiv g p.subgroup).symm ψ')) := by
    rw [DualSubcharacter.smul_hom_apply]
    rfl
  rw [h1, h2, DualSubcharacter.smul_hom_apply]
  congr 2
  refine MonoidHom.ext fun ⟨x, hx⟩ ↦ ?_
  simp only [conjHomMulEquiv_symm_apply]
  exact hψ (g * x * g⁻¹) _ _

/-- Base change preserves stabilizers: $N_G(H, \iota \circ \Phi) = N_G(H, \Phi)$. -/
@[simp] theorem mapDualSubcharacter_stabilizer {G : Type u} {A : Type v} {K : Type*} (L : Type*)
    [Group G] [CommGroup A] [Field K] [Field L] [Algebra K L] (p : DualSubcharacter G A K) :
    (mapDualSubcharacter L p).stabilizer = p.stabilizer := by
  ext g
  simp only [DualSubcharacter.mem_stabilizer_iff, ← mapDualSubcharacter_smul]
  exact (mapDualSubcharacter_injective L).eq_iff

/-- Every monomial-basis coefficient of $e^{G,A}_{H,\Phi}$ lies in $\mathbb{Q}[\zeta]$ when
$\zeta$ is a primitive $\mathrm{exp}(A_{\mathrm{exp}(G)})$-th root of unity (`\S 5`, line 455). -/
theorem primitiveIdempotent_coeff_mem_adjoin {K : Type*} {G : Type u} {A : Type v}
    [Field K] [CharZero K] [Group G] [Finite G] [CommGroup A]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))))
    (p : DualSubcharacter G A K) (o : SubcharacterOrbit G A) :
    (primitiveIdempotent K G A p).coeff o ∈ Algebra.adjoin ℚ ({ζ} : Set K) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
  let _ := Fintype.ofFinite (p.subgroup →* A)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let S := Algebra.adjoin ℚ ({ζ} : Set K)
  let m := Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))
  have _ : NeZero m := ⟨Monoid.ExponentExists.of_finite.exponent_pos.ne'⟩
  rw [primitiveIdempotent_eq_sum]
  dsimp only
  rw [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_sum]
  refine S.mul_mem ?_ (S.sum_mem fun L _ ↦ ?_)
  · have hq : (((Nat.card p.stabilizer : K) * (Nat.card (p.subgroup →* A) : K))⁻¹) =
        algebraMap ℚ K ((Nat.card p.stabilizer : ℚ) * (Nat.card (p.subgroup →* A) : ℚ))⁻¹ := by
      simp
    rw [hq]
    exact S.algebraMap_mem _
  · rw [FiberedBurnsideAlgebra.coeff_sum]
    refine S.sum_mem fun φ _ ↦ ?_
    rw [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_basis]
    refine S.mul_mem (S.mul_mem (S.mul_mem ?_ ?_) ?_) ?_
    · simp
    · rw [incidenceAlgebra_mu_eq_intCast]
      simp
    · obtain ⟨k, hk⟩ := exponent_monoidHom_subgroup_dvd (G := G) (A := A) p.subgroup
      have hpow_hom : φ⁻¹ ^ m = 1 := by
        dsimp only [m]
        rw [hk, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
      have hpow_val : (((p.hom φ⁻¹ : Kˣ) : K)) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hpow_hom, map_one, Units.val_one]
      obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hpow_val
      rw [← hi]
      exact S.pow_mem (Algebra.subset_adjoin rfl) i
    · split_ifs
      · exact S.one_mem
      · exact S.zero_mem

/-- Base change along `K ↪ L` maps the monomial-basis coefficients of $e^{G,A}_{H,\Phi}$ via
`algebraMap K L`. -/
theorem primitiveIdempotent_coeff_map {K : Type*} (L : Type*) {G : Type u} {A : Type v}
    [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [Group G] [Finite G] [CommGroup A] [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) (o : SubcharacterOrbit G A) :
    let _ : NeZero (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))) :=
      ⟨Monoid.ExponentExists.of_finite.exponent_pos.ne'⟩
    let _ := hasEnoughRootsOfUnity_of_algebra K L
      (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))
    (primitiveIdempotent L G A (mapDualSubcharacter L p)).coeff o =
      algebraMap K L ((primitiveIdempotent K G A p).coeff o) := by
  classical
  dsimp only
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
  let _ := Fintype.ofFinite (p.subgroup →* A)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let _ : NeZero (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))) :=
    ⟨Monoid.ExponentExists.of_finite.exponent_pos.ne'⟩
  let _ := hasEnoughRootsOfUnity_of_algebra K L
    (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))
  have hstab :
      (⟨p.subgroup, (Units.map (algebraMap K L).toMonoidHom).comp p.hom⟩ :
        DualSubcharacter G A L).stabilizer = p.stabilizer :=
    mapDualSubcharacter_stabilizer L p
  rw [mapDualSubcharacter_def L p, primitiveIdempotent_eq_sum, primitiveIdempotent_eq_sum]
  dsimp only
  simp only [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_sum,
    FiberedBurnsideAlgebra.coeff_basis, hstab]
  rw [map_mul, map_inv₀, map_mul, map_natCast, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hhom : ((((Units.map (algebraMap K L).toMonoidHom).comp p.hom) φ⁻¹ : Lˣ) : L) =
      algebraMap K L (((p.hom φ⁻¹ : Kˣ) : K)) := rfl
  rw [hhom, map_mul, map_mul, map_mul, map_natCast, incidenceAlgebra_mu_eq_intCast K,
    incidenceAlgebra_mu_eq_intCast L, map_intCast]
  congr 1
  split_ifs <;> simp

/-- Field-extension invariance of the conductor $c^{G,A}_{H,\Phi}$ (`\S 5`, line 455). -/
theorem conductor_fieldExtension {K : Type*} (L : Type*) {G : Type u} {A : Type v}
    [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [Group G] [Finite G] [CommGroup A] [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p : DualSubcharacter G A K) :
    let _ : NeZero (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))) :=
      ⟨Monoid.ExponentExists.of_finite.exponent_pos.ne'⟩
    let _ := hasEnoughRootsOfUnity_of_algebra K L
      (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))
    conductor L G A (mapDualSubcharacter L p) = conductor K G A p := by
  dsimp only
  let _ : NeZero (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))) :=
    ⟨Monoid.ExponentExists.of_finite.exponent_pos.ne'⟩
  let _ := hasEnoughRootsOfUnity_of_algebra K L
    (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))
  rw [conductor_def, conductor_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, mem_integralBurnsideSubring_iff,
    FiberedBurnsideAlgebra.coeff_smul]
  refine and_congr_right fun _ ↦ forall_congr' fun o ↦ ?_
  rw [primitiveIdempotent_coeff_map L p o, ← map_natCast (algebraMap K L) t, ← map_mul]
  exact isIntegral_algebraMap_iff

private lemma nTorsionUnitsHom_bijective (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    let toHom : ↥(Subgroup.nTorsion Kˣ n) →* ↥(Subgroup.nTorsion Lˣ n) :=
      { toFun := fun u ↦ ⟨Units.map (algebraMap K L).toMonoidHom u.1, by
          rw [Subgroup.mem_nTorsion_iff, ← map_pow, Subgroup.mem_nTorsion_iff.mp u.2, map_one]⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
    Function.Bijective toHom := by
  intro toHom
  have hinj : Function.Injective toHom := fun u v h ↦
    Subtype.ext (Units.map_injective (algebraMap K L).injective (congrArg Subtype.val h))
  have _ : HasEnoughRootsOfUnity L n := hasEnoughRootsOfUnity_of_algebra K L n
  have _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  have _ : Finite ↥(Subgroup.nTorsion Lˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity L n
  have _ := Fintype.ofFinite ↥(Subgroup.nTorsion Kˣ n)
  have _ := Fintype.ofFinite ↥(Subgroup.nTorsion Lˣ n)
  have hcard : Fintype.card ↥(Subgroup.nTorsion Kˣ n) = Fintype.card ↥(Subgroup.nTorsion Lˣ n) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity K n,
      Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity L n]
  exact (Fintype.bijective_iff_injective_and_card toHom).mpr ⟨hinj, hcard⟩

/-- Group isomorphism $(K^\times)_n \simeq^* (L^\times)_n$ induced by a field extension `K ↪ L`
when `K` has enough `n`-th roots of unity ($n \ne 0$). -/
noncomputable def nTorsionUnitsEquiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    ↥(Subgroup.nTorsion Kˣ n) ≃* ↥(Subgroup.nTorsion Lˣ n) :=
  MulEquiv.ofBijective
    ({ toFun := fun u ↦ ⟨Units.map (algebraMap K L).toMonoidHom u.1, by
        rw [Subgroup.mem_nTorsion_iff, ← map_pow, Subgroup.mem_nTorsion_iff.mp u.2, map_one]⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) } :
      ↥(Subgroup.nTorsion Kˣ n) →* ↥(Subgroup.nTorsion Lˣ n))
    (nTorsionUnitsHom_bijective K L n)

/-- Underlying field element of `nTorsionUnitsEquiv K L n u`. -/
@[simp] theorem coe_nTorsionUnitsEquiv_apply (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (u : ↥(Subgroup.nTorsion Kˣ n)) :
    (((nTorsionUnitsEquiv K L n u : ↥(Subgroup.nTorsion Lˣ n)) : Lˣ) : L) =
      algebraMap K L (((u : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ) : K) := by
  rfl

/-- Underlying field element identity for `(nTorsionUnitsEquiv K L n).symm v`. -/
@[simp] theorem algebraMap_coe_nTorsionUnitsEquiv_symm (K L : Type*) [Field K] [Field L]
    [Algebra K L] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (v : ↥(Subgroup.nTorsion Lˣ n)) :
    algebraMap K L ((((nTorsionUnitsEquiv K L n).symm v : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ) : K) =
      (((v : ↥(Subgroup.nTorsion Lˣ n)) : Lˣ) : L) := by
  rw [← coe_nTorsionUnitsEquiv_apply K L n ((nTorsionUnitsEquiv K L n).symm v),
    (nTorsionUnitsEquiv K L n).apply_symm_apply v]

private def mapSubcharacter {G : Type u} {A B : Type*} [Group G] [Group A] [Group B]
    (e : A ≃* B) (q : Subcharacter G A) : Subcharacter G B where
  subgroup := q.subgroup
  hom := (e : A →* B).comp q.hom

private lemma mapSubcharacter_smul {G : Type u} {A B : Type*} [Group G] [Group A] [Group B]
    (e : A ≃* B) (g : G) (q : Subcharacter G A) :
    mapSubcharacter e (g • q) = g • mapSubcharacter e q := by
  refine Subcharacter.ext rfl fun x _ _ ↦ ?_
  change e (q.hom _) = e (q.hom _)
  congr 2

private def mapSubcharacterOrbitEquiv {G : Type u} {A B : Type*} [Group G] [Group A] [Group B]
    (e : A ≃* B) : SubcharacterOrbit G A ≃ SubcharacterOrbit G B :=
  let eqv : Subcharacter G A ≃ Subcharacter G B :=
    { toFun := mapSubcharacter e
      invFun := mapSubcharacter e.symm
      left_inv := fun q ↦ Subcharacter.ext rfl fun x _ _ ↦ e.symm_apply_apply _
      right_inv := fun q ↦ Subcharacter.ext rfl fun x _ _ ↦ e.apply_symm_apply _ }
  Quotient.congr eqv fun q₁ q₂ ↦ by
    rw [Subcharacter.subcharacterSetoid_def, Subcharacter.subcharacterSetoid_def]
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (mapSubcharacter_smul e g q₂).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply eqv.injective
      change mapSubcharacter e (g • q₂) = mapSubcharacter e q₁
      change g • mapSubcharacter e q₂ = mapSubcharacter e q₁ at hg
      rw [mapSubcharacter_smul, hg]

private lemma mapSubcharacterOrbitEquiv_mk {G : Type u} {A B : Type*} [Group G] [Group A] [Group B]
    (e : A ≃* B) (q : Subcharacter G A) :
    mapSubcharacterOrbitEquiv e (SubcharacterOrbit.mk q) =
      SubcharacterOrbit.mk (mapSubcharacter e q) := rfl

/-- Field-extension invariance of cyclic conductors $c^{G,n}_{H,h}$ (`\S 5`, line 455). -/
theorem cyclicConductor_fieldExtension (K L : Type*) (G : Type u) [Field K] [CharZero K]
    [Field L] [CharZero L] [Algebra K L] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let _ := hasEnoughRootsOfUnity_of_algebra K L n
    cyclicConductor L G n H h = cyclicConductor K G n H h := by
  classical
  dsimp only
  let _ := hasEnoughRootsOfUnity_of_algebra K L n
  let AK := ↥(Subgroup.nTorsion Kˣ n)
  let AL := ↥(Subgroup.nTorsion Lˣ n)
  let e : AK ≃* AL := nTorsionUnitsEquiv K L n
  let orbEquiv : SubcharacterOrbit G AK ≃ SubcharacterOrbit G AL := mapSubcharacterOrbitEquiv e
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite AK := Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite AL := Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity L n
  let _ : Finite (H →* AK) :=
    Finite.of_injective (DFunLike.coe : (H →* AK) → _) DFunLike.coe_injective
  let _ : Finite (H →* AL) :=
    Finite.of_injective (DFunLike.coe : (H →* AL) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (H →* AK)
  let _ := Fintype.ofFinite (H →* AL)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  have hcoeff : ∀ oK : SubcharacterOrbit G AK,
      (cyclicPrimitiveIdempotent L G n H h).coeff (orbEquiv oK) =
        algebraMap K L ((cyclicPrimitiveIdempotent K G n H h).coeff oK) := by
    intro oK
    rw [cyclicPrimitiveIdempotent_eq_sum, cyclicPrimitiveIdempotent_eq_sum]
    dsimp only
    simp only [FiberedBurnsideAlgebra.coeff_smul, FiberedBurnsideAlgebra.coeff_sum,
      FiberedBurnsideAlgebra.coeff_basis]
    rw [map_mul, map_div₀, map_mul, map_natCast, map_natCast, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [map_sum]
    refine (Fintype.sum_equiv (e.monoidHomCongrRight (M := H)).toEquiv _ _ fun φ ↦ ?_).symm
    rw [map_mul, map_mul, map_mul, map_natCast, incidenceAlgebra_mu_eq_intCast K,
      incidenceAlgebra_mu_eq_intCast L, map_intCast]
    have hval : (((((e.monoidHomCongrRight.toEquiv φ : H →* AL) h : AL) : Lˣ) : L)⁻¹) =
        algebraMap K L ((((φ h : AK) : Kˣ) : K)⁻¹) := by
      rw [map_inv₀]
      congr 1
    have horb :
        (SubcharacterOrbit.mk
            ⟨M.1, (e.monoidHomCongrRight.toEquiv φ).comp
              (Subgroup.inclusion (Finset.mem_Iic.mp M.2))⟩ = orbEquiv oK) ↔
          (SubcharacterOrbit.mk
            ⟨M.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp M.2))⟩ = oK) := by
      have hlhs : SubcharacterOrbit.mk
            ⟨M.1, (e.monoidHomCongrRight.toEquiv φ).comp
              (Subgroup.inclusion (Finset.mem_Iic.mp M.2))⟩ =
          orbEquiv (SubcharacterOrbit.mk
            ⟨M.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp M.2))⟩) := by
        rw [mapSubcharacterOrbitEquiv_mk]
        congr 1
      rw [hlhs]
      exact orbEquiv.injective.eq_iff
    rw [hval]
    by_cases hcond :
        SubcharacterOrbit.mk ⟨M.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp M.2))⟩ = oK
    · have hcondL := horb.mpr hcond
      simp only [hcond, hcondL, ↓reduceIte, map_one]
    · have hcondL :
          SubcharacterOrbit.mk ⟨M.1, (e.monoidHomCongrRight.toEquiv φ).comp
            (Subgroup.inclusion (Finset.mem_Iic.mp M.2))⟩ ≠ orbEquiv oK :=
        mt horb.mp hcond
      simp only [hcond, hcondL, ↓reduceIte, map_zero]
  rw [cyclicConductor_def, cyclicConductor_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, mem_integralBurnsideSubring_iff,
    FiberedBurnsideAlgebra.coeff_smul]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hL oK
    have hL_oK := hL (orbEquiv oK)
    rw [hcoeff oK, ← map_natCast (algebraMap K L) t, ← map_mul] at hL_oK
    exact isIntegral_algebraMap_iff.mp hL_oK
  · intro hK oL
    have hK_oL := hK (orbEquiv.symm oL)
    have hcoeff_symm :
        (cyclicPrimitiveIdempotent L G n H h).coeff oL =
          algebraMap K L ((cyclicPrimitiveIdempotent K G n H h).coeff (orbEquiv.symm oL)) := by
      conv_lhs => rw [← orbEquiv.apply_symm_apply oL]
      exact hcoeff (orbEquiv.symm oL)
    rw [hcoeff_symm, ← map_natCast (algebraMap K L) t, ← map_mul]
    exact isIntegral_algebraMap_iff.mpr hK_oL

section CyclotomicReduction

open scoped Cyclotomic

private lemma cyclicConductor_eq_cyclotomicField (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    let _ : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
    let _ : HasEnoughRootsOfUnity (CyclotomicField n ℚ) n :=
      (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity (CyclotomicField n ℚ) n).mp
        ((CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
          (Set.mem_singleton n) (NeZero.ne n))
    cyclicConductor K G n H h = cyclicConductor (CyclotomicField n ℚ) G n H h := by
  let _ : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  let _ : HasEnoughRootsOfUnity (CyclotomicField n ℚ) n :=
    (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity (CyclotomicField n ℚ) n).mp
      ((CyclotomicField.isCyclotomicExtension n ℚ).exists_isPrimitiveRoot
        (Set.mem_singleton n) (NeZero.ne n))
  let _ : Polynomial.IsSplittingField ℚ (CyclotomicField n ℚ) (Polynomial.X ^ n - 1) :=
    @IsCyclotomicExtension.isSplittingField_X_pow_sub_one n _ ℚ (CyclotomicField n ℚ) _ _ _
      (CyclotomicField.isCyclotomicExtension n ℚ)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hsplits : Polynomial.Splits
      ((Polynomial.X ^ n - 1 : Polynomial ℚ).map (algebraMap ℚ K)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    exact Polynomial.X_pow_sub_one_splits hζ
  let f : CyclotomicField n ℚ →ₐ[ℚ] K :=
    Polynomial.IsSplittingField.lift (CyclotomicField n ℚ)
      (Polynomial.X ^ n - 1 : Polynomial ℚ) hsplits
  let _ : Algebra (CyclotomicField n ℚ) K := f.toRingHom.toAlgebra
  exact cyclicConductor_fieldExtension (CyclotomicField n ℚ) K G n H h

end CyclotomicReduction

/-- Independence of the base field (`\S 5`, line 455): for any two characteristic-zero fields
$\mathbb{K}_1, \mathbb{K}_2$ containing enough $n$-th roots of unity,
$c^{G,n}_{H,h}(\mathbb{K}_1) = c^{G,n}_{H,h}(\mathbb{K}_2)$. -/
theorem cyclicConductor_eq_of_hasEnoughRootsOfUnity (K₁ K₂ : Type*) (G : Type u)
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂] [Group G] [Finite G]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K₁ n] [HasEnoughRootsOfUnity K₂ n]
    (H : Subgroup G) (h : H) :
    cyclicConductor K₁ G n H h = cyclicConductor K₂ G n H h :=
  (cyclicConductor_eq_cyclotomicField K₁ G n H h).trans
    (cyclicConductor_eq_cyclotomicField K₂ G n H h).symm

end FieldInvariance

/-! ### 2. Main Theorem 5.1 (`\thlabel{GRThm}`) -/

section MainTheorem

/-- **Main Theorem 5.1 (`\thlabel{GRThm}`, `main.tex`, lines 459–464)**: let $G$ be a finite group
and let $n \mid \mathrm{exp}(G)$ be a positive divisor such that $\gcd(n, \mathrm{exp}(G)/n) = 1$.
Then for every $(H, h H^{[n]}) \in \mathcal{D}_G^{C_n}$,
$$c^{G,n}_{H,h} = [N_G(H, h H^{[n]}) : H^{[n]}] \, [H^{[n]} : H']_0.$$ -/
theorem cyclicConductor_eq (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    (hn : n ∣ Monoid.exponent G) (hcop : n.Coprime (Monoid.exponent G / n))
    (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    cyclicConductor K G n H h =
      ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer *
        UniqueFactorizationMonoid.radical
          ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) :=
  Nat.dvd_antisymm
    (cyclicConductor_dvd_index_mul_radical K G n H h)
    (index_mul_radical_dvd_cyclicConductor K G hn hcop H h)

end MainTheorem

/-! ### 3. Extreme Cases ($n = 1$, $n = \mathrm{exp}(G)$) and Concrete Check -/

section ExtremeCases

/-- **Extreme case $n = 1$ (Burnside ring, `main.tex`, lines 466–468)**: since $H^{[1]} = H$,
$c^{G,1}_{H,h} = [N_G(H) : H] \, [H : H']_0$. -/
theorem cyclicConductor_one (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (H : Subgroup G) (h : H) :
    cyclicConductor K G 1 H h =
      H.relIndex (Subgroup.normalizer (H : Set G)) *
        UniqueFactorizationMonoid.radical (_root_.commutator H).index := by
  let p : CyclicDualPair G 1 := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H 1) h⟩
  have hmain := cyclicConductor_eq K G (one_dvd (Monoid.exponent G))
    (Nat.coprime_one_left _) H h
  dsimp only at hmain
  have hstab : p.stabilizer = Subgroup.normalizer (H : Set G) := by
    refine le_antisymm (CyclicDualPair.stabilizer_le_normalizer p) fun g hg ↦ ?_
    have hconj : MulAut.conj g • H = H := Subgroup.conjAct_pointwise_smul_iff.mpr hg
    rw [CyclicDualPair.mem_stabilizer_iff, CyclicDualPair.smul_def]
    refine CyclicDualPair.ext hconj fun h₁ h₂ _ _ ↦ ?_
    apply QuotientGroup.eq.mpr
    rw [Subgroup.exponentResidual_one]
    exact Subgroup.mem_top _
  have hmap : (Subgroup.exponentResidual H 1).map H.subtype = H := by
    rw [Subgroup.exponentResidual_one]
    ext x
    simp [Subgroup.mem_map]
  have hrad : (_root_.commutator H).relIndex (Subgroup.exponentResidual H 1) =
      (_root_.commutator H).index := by
    rw [Subgroup.exponentResidual_one, Subgroup.relIndex_top_right]
  rw [hmain, hmap, hstab, hrad]

/-- Specialized Burnside-ring formula $c^{G,1}_{H,1} = [N_G(H) : H] \, [H : H']_0$
(`main.tex`, line 467). -/
theorem cyclicConductor_one_one (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (H : Subgroup G) :
    cyclicConductor K G 1 H (1 : H) =
      H.relIndex (Subgroup.normalizer (H : Set G)) *
        UniqueFactorizationMonoid.radical (_root_.commutator H).index :=
  cyclicConductor_one K G H 1

/-- For every subgroup $H \le G$ of a group $G$, $H^{[\mathrm{exp}(G)]} = [H, H]$. -/
theorem exponentResidual_exponent_eq_commutator {G : Type u} [Group G]
    (H : Subgroup G) :
    Subgroup.exponentResidual H (Monoid.exponent G) = _root_.commutator H := by
  refine le_antisymm ?_ (Subgroup.commutator_le_exponentResidual H (Monoid.exponent G))
  calc Subgroup.exponentResidual H (Monoid.exponent G)
      ≤ Subgroup.exponentResidual H (Monoid.exponent H) :=
        Subgroup.exponentResidual_antitone_dvd H (Monoid.exponent_submonoid_dvd H.toSubmonoid)
    _ = _root_.commutator H := Subgroup.exponentResidual_exponent H

/-- **Extreme case $n = \mathrm{exp}(G)$ (monomial representation ring, Müller's theorem,
`main.tex`, lines 469–470)**: since $H^{[\mathrm{exp}(G)]} = H'$,
$c^{G,\mathrm{exp}(G)}_{H,h} = [N_G(H, h H') : H']$. -/
theorem cyclicConductor_exponent (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G (Monoid.exponent G) :=
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H (Monoid.exponent G)) h⟩
    cyclicConductor K G (Monoid.exponent G) H h =
      ((_root_.commutator H).map H.subtype).relIndex p.stabilizer := by
  have hpos : 0 < Monoid.exponent G := Monoid.ExponentExists.of_finite.exponent_pos
  have hcop : (Monoid.exponent G).Coprime (Monoid.exponent G / Monoid.exponent G) := by
    rw [Nat.div_self hpos]
    exact Nat.coprime_one_right _
  have hmain := cyclicConductor_eq K G dvd_rfl hcop H h
  dsimp only at hmain
  have hR : Subgroup.exponentResidual H (Monoid.exponent G) = _root_.commutator H :=
    exponentResidual_exponent_eq_commutator H
  have hmap : (Subgroup.exponentResidual H (Monoid.exponent G)).map H.subtype =
      (_root_.commutator H).map H.subtype :=
    congrArg (Subgroup.map H.subtype) hR
  have hrad : UniqueFactorizationMonoid.radical
      ((_root_.commutator H).relIndex (Subgroup.exponentResidual H (Monoid.exponent G))) = 1 := by
    rw [hR, Subgroup.relIndex_self, UniqueFactorizationMonoid.radical_one]
  rw [hmain, hmap, hrad, mul_one]

/-- `-1 : ℚ` is a primitive `2`-nd root of unity. -/
theorem isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℚ) 2 := by
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · exact dvd_mul_right 2 k
  · exfalso
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl
    norm_num at hl

/-- Non-vacuity witness on $G = S_3$ (`Equiv.Perm (Fin 3)`) at $n = 2$ over $K = \mathbb{Q}$:
the hypotheses of Theorem 5.1 (`cyclicConductor_eq`) hold jointly on a non-abelian finite group,
and $c^{S_3, 2}_{S_3, 1} = 2$. -/
theorem perm_fin_three_cyclicConductor_witness :
    let _ : HasEnoughRootsOfUnity ℚ 2 :=
      (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity ℚ 2).mp
        ⟨(-1 : ℚ), isPrimitiveRoot_neg_one_two⟩
    2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) ∧
      (2 : ℕ).Coprime (Monoid.exponent (Equiv.Perm (Fin 3)) / 2) ∧
      cyclicConductor ℚ (Equiv.Perm (Fin 3)) 2 ⊤ 1 = 2 := by
  let _ : HasEnoughRootsOfUnity ℚ 2 :=
    (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity ℚ 2).mp
      ⟨(-1 : ℚ), isPrimitiveRoot_neg_one_two⟩
  have hexp : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
    refine Nat.dvd_antisymm
      (Monoid.exponent_dvd_of_forall_pow_eq_one fun σ ↦ by revert σ; decide) ?_
    have h3 : orderOf (finRotate 3) ∣ Monoid.exponent (Equiv.Perm (Fin 3)) :=
      Monoid.order_dvd_exponent _
    have h2 : orderOf (Equiv.swap (0 : Fin 3) 1) ∣ Monoid.exponent (Equiv.Perm (Fin 3)) :=
      Monoid.order_dvd_exponent _
    have ho3 : orderOf (finRotate 3) = 3 :=
      (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, fun m hm3 hm0 ↦ by
        rcases m with _ | _ | _ | m
        · exact absurd rfl hm0.ne'
        · decide
        · decide
        · omega⟩
    have ho2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, fun m hm2 hm0 ↦ by
        rcases m with _ | _ | m
        · exact absurd rfl hm0.ne'
        · decide
        · omega⟩
    rw [ho3] at h3
    rw [ho2] at h2
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
  have hn : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by rw [hexp]; norm_num
  have hcop : (2 : ℕ).Coprime (Monoid.exponent (Equiv.Perm (Fin 3)) / 2) := by
    rw [hexp]; norm_num
  have hcond := cyclicConductor_eq ℚ (Equiv.Perm (Fin 3)) hn hcop ⊤ (1 : (⊤ : Subgroup _))
  dsimp only at hcond
  refine ⟨hn, hcop, ?_⟩
  rw [hcond]
  let p : CyclicDualPair (Equiv.Perm (Fin 3)) 2 :=
    ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup (Equiv.Perm (Fin 3))) 2) 1⟩
  have hp_stab : p.stabilizer = ⊤ :=
    top_le_iff.mp (CyclicDualPair.subgroup_le_stabilizer p)
  have hmap :
      (Subgroup.exponentResidual (⊤ : Subgroup (Equiv.Perm (Fin 3))) 2).map
        (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype = alternatingGroup (Fin 3) := by
    let eTop : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃* Equiv.Perm (Fin 3) := Subgroup.topEquiv
    have h1 :
        (Subgroup.exponentResidual (⊤ : Subgroup (Equiv.Perm (Fin 3))) 2).map eTop.toMonoidHom =
          Subgroup.exponentResidual (Equiv.Perm (Fin 3)) 2 :=
      Subgroup.map_exponentResidual_of_surjective eTop.surjective 2
    have heq : (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype = eTop.toMonoidHom := rfl
    rw [heq, h1, Subgroup.exponentResidual_two_perm_fin_three]
  have hrel1 :
      ((Subgroup.exponentResidual (⊤ : Subgroup (Equiv.Perm (Fin 3))) 2).map
        (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype).relIndex p.stabilizer = 2 := by
    rw [hp_stab, Subgroup.relIndex_top_right, hmap, alternatingGroup.index_eq_two]
  have hcomm_top :
      (_root_.commutator (⊤ : Subgroup (Equiv.Perm (Fin 3)))).map
        (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype = alternatingGroup (Fin 3) := by
    rw [map_commutator_eq, Subgroup.subtype_range, ← _root_.commutator_def,
      TauCeti.commutator_perm_fin_three_eq_alternatingGroup]
  have hres_eq_comm :
      Subgroup.exponentResidual (⊤ : Subgroup (Equiv.Perm (Fin 3))) 2 =
        _root_.commutator (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    Subgroup.map_injective (⊤ : Subgroup _).subtype_injective (hmap.trans hcomm_top.symm)
  have hrel2 :
      (_root_.commutator (⊤ : Subgroup (Equiv.Perm (Fin 3)))).relIndex
        (Subgroup.exponentResidual (⊤ : Subgroup (Equiv.Perm (Fin 3))) 2) = 1 := by
    rw [hres_eq_comm, Subgroup.relIndex_self]
  rw [hrel1, hrel2, UniqueFactorizationMonoid.radical_one, mul_one]

end ExtremeCases

/-! ### 4. Example 5.7 (`main.tex`, lines 605–607): Positive-Characteristic Monomial Rings -/

section Example57

private lemma units_pow_prime_pow_eq_one {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : p.Prime) : ∀ (m : ℕ) {v : Fˣ}, v ^ (p ^ m) = 1 → v = 1
  | 0, v, hv => by simpa using hv
  | m + 1, v, hv => by
    let _ : Fact p.Prime := ⟨hp⟩
    have hv' : (v ^ (p ^ m)) ^ p = 1 := by
      rwa [pow_succ, pow_mul] at hv
    have hfrob : frobenius F p (((v ^ (p ^ m) : Fˣ) : F)) = frobenius F p 1 := by
      simp only [frobenius_def, map_one]
      exact (Units.val_pow_eq_pow_val (v ^ (p ^ m)) p).symm.trans (congrArg Units.val hv')
    have hval1 : ((v ^ (p ^ m) : Fˣ) : F) = 1 := frobenius_inj F p hfrob
    exact units_pow_prime_pow_eq_one hp m (Units.ext hval1)

/-- **Example 5.7 ($p$-primary factorization of $\mathrm{exp}(G)$, `main.tex`, line 606)**:
if $\mathrm{char}(F) = p > 0$ divides $|G|$, then $p$ is prime and $\mathrm{exp}(G) = p^m n$
for integers $m \ge 1$ and $n \ge 1$ with $\gcd(p, n) = 1$. -/
theorem exists_exponent_eq_prime_pow_mul_coprime (F : Type*) (G : Type u)
    [Field F] [Group G] [Finite G] {p : ℕ} [CharP F p] (hp_pos : 0 < p)
    (hpG : p ∣ Nat.card G) :
    p.Prime ∧ ∃ m n : ℕ, 1 ≤ m ∧ 0 < n ∧ p.Coprime n ∧ Monoid.exponent G = p ^ m * n := by
  let _ : NeZero p := ⟨hp_pos.ne'⟩
  have hp : p.Prime := (CharP.char_is_prime_of_pos F p).out
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite G
  have hp_card : p ∣ Fintype.card G := (Nat.card_eq_fintype_card (α := G)) ▸ hpG
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hp_card
  have hp_exp : p ∣ Monoid.exponent G := hg ▸ Monoid.order_dvd_exponent g
  have hexp_pos : 0 < Monoid.exponent G := Monoid.ExponentExists.of_finite.exponent_pos
  let m := (Monoid.exponent G).factorization p
  let n := ordCompl[p] (Monoid.exponent G)
  have hm : 1 ≤ m := hp.factorization_pos_of_dvd hexp_pos.ne' hp_exp
  have hcop : p.Coprime n := Nat.coprime_ordCompl hp hexp_pos.ne'
  have hmul : p ^ m * n = Monoid.exponent G :=
    Nat.ordProj_mul_ordCompl_eq_self (Monoid.exponent G) p
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    exact hexp_pos.ne' hmul.symm
  exact ⟨hp, m, n, hm, hn_pos, hcop, hmul.symm⟩

/-- **Example 5.7 (roots of unity in positive characteristic, `main.tex`, line 606)**:
if $F$ is a field of characteristic $p > 0$ in which $X^{\mathrm{exp}(G)} - 1$ splits and
$\mathrm{exp}(G) = p^m n$ with $\gcd(p, n) = 1$, then $F$ has enough $n$-th roots of unity. -/
theorem hasEnoughRootsOfUnity_of_charP_splits (F : Type*) (G : Type u)
    [Field F] [Group G] [Finite G] {p m n : ℕ} [CharP F p] (hp_pos : 0 < p)
    (hexp : Monoid.exponent G = p ^ m * n) (hcop : p.Coprime n)
    (hsplit : (Polynomial.X ^ Monoid.exponent G - 1 : Polynomial F).Splits) :
    HasEnoughRootsOfUnity F n := by
  let _ : NeZero p := ⟨hp_pos.ne'⟩
  have hp : p.Prime := (CharP.char_is_prime_of_pos F p).out
  have hexp_pos : 0 < Monoid.exponent G := Monoid.ExponentExists.of_finite.exponent_pos
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hexp
    exact hexp_pos.ne' hexp
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  have hf_ne : (Polynomial.X ^ Monoid.exponent G - 1 : Polynomial F) ≠ 0 := fun h ↦ by
    have hev := congrArg (Polynomial.eval 0) h
    simp [zero_pow hexp_pos.ne'] at hev
  have hdvd : (Polynomial.X ^ n - 1 : Polynomial F) ∣ Polynomial.X ^ Monoid.exponent G - 1 :=
    ⟨∑ i ∈ Finset.range (p ^ m), (Polynomial.X ^ n) ^ i, by
      rw [hexp, mul_comm (p ^ m) n, pow_mul, mul_comm (Polynomial.X ^ n - 1), geom_sum_mul]⟩
  have hsplit_n : (Polynomial.X ^ n - 1 : Polynomial F).Splits :=
    Polynomial.Splits.of_dvd hsplit hf_ne hdvd
  have hp_not_dvd : ¬ p ∣ n := fun h ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl h)
  have hsep_n : (Polynomial.X ^ n - 1 : Polynomial F).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C' p n (1 : F) hp_not_dvd one_ne_zero
  have hmap_id : (Polynomial.X ^ n - 1 : Polynomial F).map (algebraMap F F) =
      Polynomial.X ^ n - 1 := Polynomial.map_id
  have hcard_rs : Fintype.card ((Polynomial.X ^ n - 1 : Polynomial F).rootSet F) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep_n (hmap_id.symm ▸ hsplit_n),
      show (1 : Polynomial F) = Polynomial.C 1 from Polynomial.C_1.symm,
      Polynomial.natDegree_X_pow_sub_C]
  have hfn_ne : (Polynomial.X ^ n - 1 : Polynomial F) ≠ 0 := fun h ↦ by
    have hev := congrArg (Polynomial.eval 0) h
    simp [zero_pow hn_pos.ne'] at hev
  let toRoot : (Polynomial.X ^ n - 1 : Polynomial F).rootSet F → rootsOfUnity n F := fun x ↦
    have hx_eval : x.1 ^ n - 1 = 0 := by
      have hm := (Polynomial.mem_rootSet_of_ne hfn_ne).mp x.2
      simpa using hm
    have hx_pow : x.1 ^ n = 1 := sub_eq_zero.mp hx_eval
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hx_pow, h0, zero_pow hn_pos.ne'])
    ⟨Units.mk0 x.1 hx_ne, by
      rw [mem_rootsOfUnity, ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_mk0, hx_pow,
        Units.val_one]⟩
  have htoRoot_inj : Function.Injective toRoot := fun x y hxy ↦
    Subtype.ext (congrArg (fun u : rootsOfUnity n F ↦ ((u : Fˣ) : F)) hxy)
  let _ : Finite (rootsOfUnity n F) :=
    Finite.of_equiv _ (Subgroup.nTorsionUnitsEquivRootsOfUnity F n).toEquiv
  let _ := Fintype.ofFinite (rootsOfUnity n F)
  have hle' : Fintype.card ((Polynomial.X ^ n - 1 : Polynomial F).rootSet F) ≤
      Nat.card (rootsOfUnity n F) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective toRoot htoRoot_inj
  have hle : n ≤ Nat.card (rootsOfUnity n F) := by rwa [hcard_rs] at hle'
  exact HasEnoughRootsOfUnity.of_card_le hle

/-- In a field $F$ of characteristic $p > 0$ with $\mathrm{exp}(G) = p^m n$,
$(F^\times)_{\mathrm{exp}(G)} = (F^\times)_n$. -/
theorem nTorsion_units_exponent_eq_of_charP (F : Type*) (G : Type u)
    [Field F] [Group G] {p m n : ℕ} [CharP F p] (hp_pos : 0 < p)
    (hexp : Monoid.exponent G = p ^ m * n) :
    Subgroup.nTorsion Fˣ (Monoid.exponent G) = Subgroup.nTorsion Fˣ n := by
  let _ : NeZero p := ⟨hp_pos.ne'⟩
  have hp : p.Prime := (CharP.char_is_prime_of_pos F p).out
  refine le_antisymm ?_ (Subgroup.nTorsion_dvd ⟨p ^ m, by rw [hexp, mul_comm]⟩)
  intro u hu
  rw [Subgroup.mem_nTorsion_iff, hexp, mul_comm, pow_mul] at hu
  exact Subgroup.mem_nTorsion_iff.mpr (units_pow_prime_pow_eq_one hp m hu)

/-- Ring isomorphism $D^F(G) \simeq+* B^C(G)$ for any finite cyclic group $C$ of order $n$ when
$\mathrm{char}(F) = p > 0$, $\mathrm{exp}(G) = p^m n$ with $\gcd(p, n) = 1$, and
$X^{\mathrm{exp}(G)} - 1$ splits in $F$. -/
noncomputable def monomialRepRingEquivOfCyclic (F : Type*) (G : Type u) (C : Type*)
    [Field F] [Group G] [Finite G] [CommGroup C] [IsCyclic C]
    {p m n : ℕ} [CharP F p] (hp_pos : 0 < p)
    (hexp : Monoid.exponent G = p ^ m * n) (hcop : p.Coprime n)
    (hsplit : (Polynomial.X ^ Monoid.exponent G - 1 : Polynomial F).Splits)
    (hC : Nat.card C = n) :
    MonomialRepRing F G ≃+* FiberedBurnsideRing G C := by
  have hexp_pos : 0 < Monoid.exponent G := Monoid.ExponentExists.of_finite.exponent_pos
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hexp
    exact hexp_pos.ne' hexp
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  let _ : Finite C := Nat.finite_of_card_ne_zero (hC ▸ hn_pos.ne')
  let _ : HasEnoughRootsOfUnity F n :=
    hasEnoughRootsOfUnity_of_charP_splits F G hp_pos hexp hcop hsplit
  have hnt_eq : Subgroup.nTorsion Fˣ (Monoid.exponent G) = Subgroup.nTorsion Fˣ n :=
    nTorsion_units_exponent_eq_of_charP F G hp_pos hexp
  have hcard_F : Nat.card ↥(Subgroup.nTorsion Fˣ n) = n :=
    Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity F n
  let _ : IsCyclic ↥(Subgroup.nTorsion Fˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity F n
  let eCn : C ≃* ↥(Subgroup.nTorsion Fˣ n) := mulEquivOfCyclicCardEq (hC.trans hcard_F.symm)
  let eCF : C ≃* ↥(Subgroup.nTorsion Fˣ (Monoid.exponent G)) :=
    eCn.trans (MulEquiv.subgroupCongr hnt_eq.symm)
  let f : C →* Fˣ := (Subgroup.nTorsion Fˣ (Monoid.exponent G)).subtype.comp eCF.toMonoidHom
  have hC_top : Subgroup.nTorsion C (Monoid.exponent G) = ⊤ := by
    let _ := Fintype.ofFinite C
    rw [Subgroup.nTorsion_eq_top_iff]
    intro c
    have hc_n : c ^ n = 1 := by
      rw [← hC, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [hexp, mul_comm, pow_mul, hc_n, one_pow]
  have hbij_nt : Function.Bijective (nTorsionMap f (Monoid.exponent G)) := by
    have heq : nTorsionMap f (Monoid.exponent G) =
        eCF.toMonoidHom.comp
          (Subgroup.topEquiv.toMonoidHom.comp (MulEquiv.subgroupCongr hC_top).toMonoidHom) :=
      MonoidHom.ext fun _ ↦ rfl
    rw [heq, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact eCF.bijective.comp (Subgroup.topEquiv.bijective.comp
      (MulEquiv.subgroupCongr hC_top).bijective)
  exact (monomialRepRingEquiv F G).trans
    (RingEquiv.ofBijective (fiberChangeRingHom G f)
      (fiberChangeAlgHom_bijective_of_bijective_nTorsion ℤ hbij_nt)).symm

/-- **Example 5.7 ($D^F(G) \cong B^{C_n}(G)$, cyclic model, `main.tex`, line 606)**:
when $\mathrm{char}(F) = p > 0$, $\mathrm{exp}(G) = p^m n$ with $\gcd(p, n) = 1$, and
$X^{\mathrm{exp}(G)} - 1$ splits in $F$, $D^F(G) \simeq+* B^{C_n}(G)$ with
$C_n = \mathrm{Multiplicative}(\mathrm{ZMod}\,n)$. -/
noncomputable def monomialRepRingEquivCyclic (F : Type*) (G : Type u)
    [Field F] [Group G] [Finite G] {p m n : ℕ} [CharP F p] (hp_pos : 0 < p)
    (hexp : Monoid.exponent G = p ^ m * n) (hcop : p.Coprime n)
    (hsplit : (Polynomial.X ^ Monoid.exponent G - 1 : Polynomial F).Splits) :
    MonomialRepRing F G ≃+* FiberedBurnsideRing G (Multiplicative (ZMod n)) := by
  have hexp_pos : 0 < Monoid.exponent G := Monoid.ExponentExists.of_finite.exponent_pos
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hexp
    exact hexp_pos.ne' hexp
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  refine monomialRepRingEquivOfCyclic F G (Multiplicative (ZMod n)) hp_pos hexp hcop hsplit ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- **Example 5.7 ($D^F(G) \cong B^{C_n}(G)$, unit-torsion model, `main.tex`, line 606)**:
for any field $K$ with enough $n$-th roots of unity,
$D^F(G) \simeq+* B^{(K^\times)_n}(G)$. -/
noncomputable def monomialRepRingEquivNTorsionUnits (F K : Type*) (G : Type u)
    [Field F] [Field K] [Group G] [Finite G] {p m n : ℕ} [NeZero n]
    [CharP F p] [HasEnoughRootsOfUnity K n] (hp_pos : 0 < p)
    (hexp : Monoid.exponent G = p ^ m * n) (hcop : p.Coprime n)
    (hsplit : (Polynomial.X ^ Monoid.exponent G - 1 : Polynomial F).Splits) :
    MonomialRepRing F G ≃+* FiberedBurnsideRing G ↥(Subgroup.nTorsion Kˣ n) := by
  let _ : IsCyclic ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity K n
  exact monomialRepRingEquivOfCyclic F G ↥(Subgroup.nTorsion Kˣ n) hp_pos hexp hcop hsplit
    (Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity K n)

private lemma prime_eq_of_dvd_relIndex_commutator {G : Type u} [Group G] [Finite G]
    {p m n q : ℕ} (hp : p.Prime) (hq : q.Prime) (hexp : Monoid.exponent G = p ^ m * n)
    (H : Subgroup G)
    (hdvd : q ∣ (_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) :
    q = p := by
  set e := Monoid.exponent (Group.Abelianization H)
  have he_dvd : e ∣ Monoid.exponent G :=
    (MonoidHom.exponent_dvd (QuotientGroup.mk'_surjective _)).trans
      (Monoid.exponent_submonoid_dvd H.toSubmonoid)
  have he_pos : 0 < e := Monoid.ExponentExists.of_finite.exponent_pos
  have ha_pos : 0 < e.gcd n := Nat.gcd_pos_of_pos_left n he_pos
  have hqed : q ∣ e / e.gcd n := Subgroup.prime_dvd_relIndex_commutator_exponentResidual hq hdvd
  have hq_not_na : ¬ q ∣ n / e.gcd n := fun hdiv ↦
    hq.not_dvd_one ((Nat.coprime_div_gcd_div_gcd ha_pos) ▸ Nat.dvd_gcd hqed hdiv)
  have hmul_e : q * e.gcd n ∣ e := by
    obtain ⟨k, hk⟩ := hqed
    refine ⟨k, ?_⟩
    calc e = e.gcd n * (e / e.gcd n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left e n)).symm
      _ = e.gcd n * (q * k) := by rw [hk]
      _ = q * e.gcd n * k := by ring
  have hmul_G : q * e.gcd n ∣ (n / e.gcd n * p ^ m) * e.gcd n := by
    have hEq : (n / e.gcd n * p ^ m) * e.gcd n = Monoid.exponent G := by
      calc (n / e.gcd n * p ^ m) * e.gcd n
          = (e.gcd n * (n / e.gcd n)) * p ^ m := by ring
        _ = n * p ^ m := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right e n)]
        _ = p ^ m * n := mul_comm n (p ^ m)
        _ = Monoid.exponent G := hexp.symm
    rw [hEq]
    exact hmul_e.trans he_dvd
  have hq_prod : q ∣ n / e.gcd n * p ^ m := (Nat.mul_dvd_mul_iff_right ha_pos).mp hmul_G
  have hq_pow : q ∣ p ^ m := (hq.dvd_mul.mp hq_prod).resolve_left hq_not_na
  exact (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_pow) |>.resolve_left hq.ne_one

private lemma cyclicDualPair_coset_eq' {G : Type u} [Group G] {m : ℕ}
    {p q : CyclicDualPair G m} (hpq : p = q) (hsub : p.subgroup = q.subgroup) :
    QuotientGroup.mapExponentResidual (MulEquiv.subgroupCongr hsub).toMonoidHom m p.coset =
      q.coset := by
  subst hpq
  induction p.coset using QuotientGroup.induction_on with | H k =>
  exact QuotientGroup.mapExponentResidual_mk _ _ _

private lemma cyclicDualPair_stabilizer_le_of_exponentResidual_le {G : Type u} [Group G]
    {m₁ m₂ : ℕ} (H : Subgroup G) (h : H)
    (hle : Subgroup.exponentResidual H m₁ ≤ Subgroup.exponentResidual H m₂) :
    (⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H m₁) h⟩ :
      CyclicDualPair G m₁).stabilizer ≤
      (⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H m₂) h⟩ :
        CyclicDualPair G m₂).stabilizer := by
  intro g hg
  rw [CyclicDualPair.mem_stabilizer_iff] at hg ⊢
  have hsub : MulAut.conj g • H = H := congrArg CyclicDualPair.subgroup hg
  have hcos := cyclicDualPair_coset_eq' hg hsub
  dsimp only [CyclicDualPair.smul_subgroup, CyclicDualPair.smul_coset] at hcos
  rw [conjExponentResidualMulEquiv_mk, QuotientGroup.mapExponentResidual_def,
    QuotientGroup.map_mk'] at hcos
  have hmem₁ : ((MulEquiv.subgroupCongr hsub) (conjSubgroupMulEquiv H g h))⁻¹ * h ∈
      Subgroup.exponentResidual H m₁ := QuotientGroup.eq.mp hcos
  have hmem₂ : ((MulEquiv.subgroupCongr hsub) (conjSubgroupMulEquiv H g h))⁻¹ * h ∈
      Subgroup.exponentResidual H m₂ := hle hmem₁
  refine CyclicDualPair.ext hsub fun x₁ x₂ hx h1 ↦ ?_
  dsimp only [CyclicDualPair.smul_subgroup, CyclicDualPair.smul_coset] at h1
  rw [conjExponentResidualMulEquiv_mk] at h1
  have hmap := congrArg (QuotientGroup.mapExponentResidual
    (MulEquiv.subgroupCongr hsub).toMonoidHom m₂) h1
  rw [QuotientGroup.mapExponentResidual_def, QuotientGroup.map_mk',
    QuotientGroup.map_mk'] at hmap
  have hx_eq : (MulEquiv.subgroupCongr hsub).toMonoidHom x₁ = x₂ := Subtype.ext hx
  rw [hx_eq] at hmap
  exact hmap.trans (QuotientGroup.eq.mpr hmem₂)

/-- **Example 5.7, Case 1 ($p \nmid [H : H']$, `main.tex`, line 606)**:
when $\mathrm{exp}(G) = p^m n$ with $p$ prime and $\gcd(p, n) = 1$, if $p \nmid [H : H']$, then
$H^{[n]} = H'$ and $c^{G,n}_{H,h} = [N_G(H, h H') : H']$. -/
theorem cyclicConductor_of_not_dvd_index_commutator (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] {p m n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (hp : p.Prime)
    (hexp : Monoid.exponent G = p ^ m * n) (hcop : p.Coprime n)
    (H : Subgroup G) (h : H) (hp_not_dvd : ¬ p ∣ (_root_.commutator H).index) :
    let pairN : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    let pairExp : CyclicDualPair G (Monoid.exponent G) :=
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H (Monoid.exponent G)) h⟩
    Subgroup.exponentResidual H n = _root_.commutator H ∧
      pairN.stabilizer = pairExp.stabilizer ∧
      cyclicConductor K G n H h =
        ((_root_.commutator H).map H.subtype).relIndex pairExp.stabilizer := by
  let _ : Finite H := Subtype.finite
  let pairN : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let pairExp : CyclicDualPair G (Monoid.exponent G) :=
    ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H (Monoid.exponent G)) h⟩
  have hn_dvd : n ∣ Monoid.exponent G := ⟨p ^ m, by rw [hexp, mul_comm]⟩
  have hexp_div : Monoid.exponent G / n = p ^ m := by
    rw [hexp, mul_comm, Nat.mul_div_cancel_left _ (NeZero.pos n)]
  have hcop_div : n.Coprime (Monoid.exponent G / n) := by
    rw [hexp_div]
    exact hcop.symm.pow_right m
  have hrel1 : (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) = 1 := by
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hqp : q = p := prime_eq_of_dvd_relIndex_commutator hp hq_prime hexp H hq_dvd
    rw [hqp] at hq_dvd
    have hmul := Subgroup.relIndex_mul_index (Subgroup.commutator_le_exponentResidual H n)
    exact hp_not_dvd (hmul ▸ dvd_mul_of_dvd_left hq_dvd _)
  have hres_eq : Subgroup.exponentResidual H n = _root_.commutator H :=
    le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) (Subgroup.commutator_le_exponentResidual H n)
  have hres_exp : Subgroup.exponentResidual H n =
      Subgroup.exponentResidual H (Monoid.exponent G) :=
    hres_eq.trans (exponentResidual_exponent_eq_commutator H).symm
  have hstab : pairN.stabilizer = pairExp.stabilizer :=
    le_antisymm
      (cyclicDualPair_stabilizer_le_of_exponentResidual_le H h hres_exp.le)
      (cyclicDualPair_stabilizer_le_of_exponentResidual_le H h hres_exp.ge)
  have hmain := cyclicConductor_eq K G hn_dvd hcop_div H h
  have hmap_eq : (Subgroup.exponentResidual H n).map H.subtype =
      (_root_.commutator H).map H.subtype :=
    congrArg (Subgroup.map H.subtype) hres_eq
  dsimp only at hmain ⊢
  refine ⟨hres_eq, hstab, ?_⟩
  rw [hmain, hrel1, UniqueFactorizationMonoid.radical_one, mul_one, hmap_eq]
  exact congrArg (((_root_.commutator H).map H.subtype).relIndex) hstab

/-- **Example 5.7, Case 2 ($[H : H'] = p^a t$, `main.tex`, line 606)**:
when $\mathrm{exp}(G) = p^m n$ with $p$ prime and $\gcd(p, n) = 1$, if $[H : H'] = p^a t$ with
$a \ge 1$ and $\gcd(p, t) = 1$, then $[H : H^{[n]}] = t$, $[H^{[n]} : H'] = p^a$, and
$c^{G,n}_{H,h} = [N_G(H, h H^{[n]}) : H] \, t \, p$. -/
theorem cyclicConductor_of_index_commutator_eq_prime_pow_mul (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] {p m n a t : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (hp : p.Prime)
    (hexp : Monoid.exponent G = p ^ m * n) (hcop : p.Coprime n)
    (H : Subgroup G) (h : H) (ha : 1 ≤ a) (hpt : p.Coprime t)
    (hidx : (_root_.commutator H).index = p ^ a * t) :
    let pairN : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    (Subgroup.exponentResidual H n).index = t ∧
      (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) = p ^ a ∧
      cyclicConductor K G n H h = H.relIndex pairN.stabilizer * t * p := by
  let _ : Finite H := Subtype.finite
  let pairN : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  have hn_dvd : n ∣ Monoid.exponent G := ⟨p ^ m, by rw [hexp, mul_comm]⟩
  have hexp_div : Monoid.exponent G / n = p ^ m := by
    rw [hexp, mul_comm, Nat.mul_div_cancel_left _ (NeZero.pos n)]
  have hcop_div : n.Coprime (Monoid.exponent G / n) := by
    rw [hexp_div]
    exact hcop.symm.pow_right m
  have hmul : (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) *
      (Subgroup.exponentResidual H n).index = p ^ a * t :=
    (Subgroup.relIndex_mul_index (Subgroup.commutator_le_exponentResidual H n)).trans hidx
  have hcop_idx_p : ((Subgroup.exponentResidual H n).index).Coprime p := by
    refine Nat.coprime_of_dvd fun q hq hqd1 hqd2 ↦ ?_
    have hqn : q ∣ n := Subgroup.prime_dvd_index_exponentResidual hq hqd1
    have hqp : q = p := (Nat.dvd_prime hp).mp hqd2 |>.resolve_left hq.ne_one
    rw [hqp] at hqn
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hqn)
  have hcop_rel_t : ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)).Coprime t := by
    refine Nat.coprime_of_dvd fun q hq hqd1 hqd2 ↦ ?_
    have hqp : q = p := prime_eq_of_dvd_relIndex_commutator hp hq hexp H hqd1
    rw [hqp] at hqd2
    exact hp.not_dvd_one (hpt ▸ Nat.dvd_gcd dvd_rfl hqd2)
  have hidx_dvd_t : (Subgroup.exponentResidual H n).index ∣ t :=
    (hcop_idx_p.pow_right a).dvd_of_dvd_mul_left
      ⟨(_root_.commutator H).relIndex (Subgroup.exponentResidual H n), by rw [← hmul]; ring⟩
  have ht_dvd_idx : t ∣ (Subgroup.exponentResidual H n).index :=
    hcop_rel_t.symm.dvd_of_dvd_mul_left
      ⟨p ^ a, by rw [hmul]; ring⟩
  have hidx_eq : (Subgroup.exponentResidual H n).index = t :=
    Nat.dvd_antisymm hidx_dvd_t ht_dvd_idx
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hidx
    exact Subgroup.index_ne_zero_of_finite hidx
  have hrel_eq : (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) = p ^ a := by
    rw [hidx_eq] at hmul
    exact Nat.mul_right_cancel ht_pos hmul
  have hrad_pa : UniqueFactorizationMonoid.radical (p ^ a) = p := by
    rw [UniqueFactorizationMonoid.radical_pow p (by omega : a ≠ 0),
      Nat.radical_eq_prod_primeFactors, hp.primeFactors, Finset.prod_singleton]
  have hmain := cyclicConductor_eq K G hn_dvd hcop_div H h
  have hrel_mul := (relIndex_map_exponentResidual n H h).1
  dsimp only at hmain hrel_mul ⊢
  refine ⟨hidx_eq, hrel_eq, ?_⟩
  rw [hmain, ← hrel_mul, hidx_eq, hrel_eq, hrad_pa]
  ring

/-- Non-vacuity witness for Example 5.7 on $G = S_3$ and $F = \mathbb{F}_3$ (`ZMod 3`):
$\mathrm{char}(\mathbb{F}_3) = 3 \mid |S_3| = 6$, $\mathrm{exp}(S_3) = 3^1 \cdot 2$ with
$\gcd(3, 2) = 1$, $X^6 - 1$ splits in $\mathbb{F}_3[X]$, so $D^{\mathbb{F}_3}(S_3) \simeq+*
B^{C_2}(S_3)$, with Case 1 realized on $\langle (0\;1) \rangle$ ($c^{S_3, 2}_{H, 1} = 2$) and
Case 2 realized on $A_3$ ($c^{S_3, 2}_{A_3, 1} = 6$). -/
theorem perm_fin_three_example57_witness :
    let _ : HasEnoughRootsOfUnity ℚ 2 :=
      (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity ℚ 2).mp
        ⟨(-1 : ℚ), isPrimitiveRoot_neg_one_two⟩
    3 ∣ Nat.card (Equiv.Perm (Fin 3)) ∧
      Monoid.exponent (Equiv.Perm (Fin 3)) = 3 ^ 1 * 2 ∧
      (Polynomial.X ^ Monoid.exponent (Equiv.Perm (Fin 3)) - 1 : Polynomial (ZMod 3)).Splits ∧
      Nonempty (MonomialRepRing (ZMod 3) (Equiv.Perm (Fin 3)) ≃+*
        FiberedBurnsideRing (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))) ∧
      cyclicConductor ℚ (Equiv.Perm (Fin 3)) 2
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 1 = 2 ∧
      cyclicConductor ℚ (Equiv.Perm (Fin 3)) 2 (alternatingGroup (Fin 3)) 1 = 6 := by
  let _ : HasEnoughRootsOfUnity ℚ 2 :=
    (IsPrimitiveRoot.exists_iff_hasEnoughRootsOfUnity ℚ 2).mp
      ⟨(-1 : ℚ), isPrimitiveRoot_neg_one_two⟩
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h3G : 3 ∣ Nat.card (Equiv.Perm (Fin 3)) := by rw [hcardG]; decide
  have hexp : Monoid.exponent (Equiv.Perm (Fin 3)) = 3 ^ 1 * 2 := by
    obtain ⟨hn, _, _⟩ := perm_fin_three_cyclicConductor_witness
    refine Nat.dvd_antisymm
      (Monoid.exponent_dvd_of_forall_pow_eq_one fun σ ↦ by revert σ; decide) ?_
    have ho3 : orderOf (finRotate 3) = 3 :=
      (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, fun m hm3 hm0 ↦ by
        rcases m with _ | _ | _ | m
        · exact absurd rfl hm0.ne'
        · decide
        · decide
        · omega⟩
    have hdvd3 := Monoid.order_dvd_exponent (finRotate 3)
    rw [ho3] at hdvd3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd3 hn
  have hsplit :
      (Polynomial.X ^ Monoid.exponent (Equiv.Perm (Fin 3)) - 1 : Polynomial (ZMod 3)).Splits := by
    rw [hexp]
    have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
      simpa using CharP.cast_eq_zero (Polynomial (ZMod 3)) 3
    have hfac : (Polynomial.X ^ (3 ^ 1 * 2) - 1 : Polynomial (ZMod 3)) =
        (Polynomial.X - Polynomial.C 1) ^ 3 * (Polynomial.X - Polynomial.C (-1)) ^ 3 := by
      calc (Polynomial.X ^ (3 ^ 1 * 2) - 1 : Polynomial (ZMod 3))
          = Polynomial.X ^ 6 - 3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 - 1 := by
            rw [h3]; ring
        _ = (Polynomial.X - 1) ^ 3 * (Polynomial.X + 1) ^ 3 := by ring
        _ = (Polynomial.X - Polynomial.C 1) ^ 3 * (Polynomial.X - Polynomial.C (-1)) ^ 3 := by
            simp
    rw [hfac]
    exact ((Polynomial.Splits.X_sub_C 1).pow 3).mul ((Polynomial.Splits.X_sub_C (-1)).pow 3)
  let eRing := monomialRepRingEquivCyclic (ZMod 3) (Equiv.Perm (Fin 3)) (by decide : 0 < 3)
    hexp (by decide : (3 : ℕ).Coprime 2) hsplit
  let H₁ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hH₁_card : Nat.card H₁ = 2 := by
    rw [Nat.card_zpowers]
    exact (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, fun m hm2 hm0 ↦ by
      rcases m with _ | _ | m
      · exact absurd rfl hm0.ne'
      · decide
      · omega⟩
  have hH₁_comm : _root_.commutator H₁ = ⊥ := commutator_eq_bot H₁
  have hH₁_idx : (_root_.commutator H₁).index = 2 := by
    rw [hH₁_comm, Subgroup.index_bot, hH₁_card]
  have hc₁ := cyclicConductor_of_not_dvd_index_commutator ℚ (Equiv.Perm (Fin 3))
    (by decide : Nat.Prime 3) hexp (by decide : (3 : ℕ).Coprime 2) H₁ 1
    (by rw [hH₁_idx]; decide)
  dsimp only at hc₁
  have hstab₁ : (⟨H₁, QuotientGroup.mk' (Subgroup.exponentResidual H₁
      (Monoid.exponent (Equiv.Perm (Fin 3)))) 1⟩ :
        CyclicDualPair (Equiv.Perm (Fin 3)) (Monoid.exponent (Equiv.Perm (Fin 3)))).stabilizer =
      H₁ := by
    set p₁ : CyclicDualPair (Equiv.Perm (Fin 3)) (Monoid.exponent (Equiv.Perm (Fin 3))) :=
      ⟨H₁, QuotientGroup.mk' (Subgroup.exponentResidual H₁
        (Monoid.exponent (Equiv.Perm (Fin 3)))) 1⟩
    have hle1 : H₁ ≤ p₁.stabilizer := CyclicDualPair.subgroup_le_stabilizer p₁
    have hle2 : p₁.stabilizer ≤ Subgroup.normalizer (H₁ : Set (Equiv.Perm (Fin 3))) :=
      CyclicDualPair.stabilizer_le_normalizer p₁
    have hnorm : Subgroup.normalizer (H₁ : Set (Equiv.Perm (Fin 3))) = H₁ := by
      refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
      have hconj : g * Equiv.swap 0 1 * g⁻¹ ∈ H₁ :=
        (Subgroup.mem_normalizer_iff.mp hg (Equiv.swap 0 1)).mp (Subgroup.mem_zpowers _)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
      have hmod : (Equiv.swap (0 : Fin 3) 1) ^ k = (Equiv.swap (0 : Fin 3) 1) ^ (k % 2) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
        rw [zpow_add, zpow_mul]
        have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rw [hsq, one_zpow, mul_one]
      rw [hmod] at hk
      clear hg hconj hmod
      have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hcases with hk0 | hk1
      · rw [hk0, zpow_zero] at hk
        exfalso
        revert g hk
        decide
      · rw [hk1, zpow_one] at hk
        have hg_cases : g = 1 ∨ g = Equiv.swap 0 1 := by
          revert g hk
          decide
        rcases hg_cases with rfl | rfl
        · exact H₁.one_mem
        · exact Subgroup.mem_zpowers _
    exact le_antisymm (hle2.trans hnorm.le) hle1
  have hcond₁ : cyclicConductor ℚ (Equiv.Perm (Fin 3)) 2 H₁ 1 = 2 := by
    rw [hc₁.2.2, hH₁_comm, Subgroup.map_bot, hstab₁, Subgroup.relIndex,
      Subgroup.bot_subgroupOf, Subgroup.index_bot, hH₁_card]
  let H₂ : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hH₂_card : Nat.card H₂ = 3 := by
    have hmul := Subgroup.index_mul_card H₂
    rw [alternatingGroup.index_eq_two, hcardG] at hmul
    omega
  let _ : IsCyclic H₂ := isCyclic_of_prime_card (p := 3) hH₂_card
  have hH₂_comm : _root_.commutator H₂ = ⊥ := commutator_eq_bot H₂
  have hH₂_idx : (_root_.commutator H₂).index = 3 ^ 1 * 1 := by
    rw [hH₂_comm, Subgroup.index_bot, hH₂_card]
    norm_num
  have hc₂ := cyclicConductor_of_index_commutator_eq_prime_pow_mul ℚ (Equiv.Perm (Fin 3))
    (by decide : Nat.Prime 3) hexp (by decide : (3 : ℕ).Coprime 2) H₂ 1
    (le_refl 1) (Nat.coprime_one_right 3) hH₂_idx
  dsimp only at hc₂
  have hH₂_norm : H₂.Normal := inferInstance
  have hstab₂ : (⟨H₂, QuotientGroup.mk' (Subgroup.exponentResidual H₂ 2) 1⟩ :
      CyclicDualPair (Equiv.Perm (Fin 3)) 2).stabilizer = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [CyclicDualPair.mem_stabilizer_iff, CyclicDualPair.smul_def]
    have hnorm : MulAut.conj g • H₂ = H₂ := by
      ext x
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      exact ⟨fun hx ↦ by
          have hc := hH₂_norm.conj_mem _ hx g
          simpa [mul_assoc] using hc,
        fun hx ↦ by
          have hc := hH₂_norm.conj_mem _ hx g⁻¹
          simpa [mul_assoc] using hc⟩
    refine CyclicDualPair.ext hnorm fun x₁ x₂ hx h1 ↦ ?_
    change QuotientGroup.mk' (Subgroup.exponentResidual ↥(MulAut.conj g • H₂) 2) x₁ =
      conjExponentResidualMulEquiv g H₂ 2
        (QuotientGroup.mk' (Subgroup.exponentResidual H₂ 2) 1) at h1
    change QuotientGroup.mk' (Subgroup.exponentResidual H₂ 2) x₂ =
      QuotientGroup.mk' (Subgroup.exponentResidual H₂ 2) 1
    rw [map_one, map_one] at h1
    rw [map_one]
    have hmem₁ : x₁ ∈ Subgroup.exponentResidual ↥(MulAut.conj g • H₂) 2 :=
      (QuotientGroup.eq_one_iff x₁).mp h1
    have hmem₂ : (MulEquiv.subgroupCongr hnorm).toMonoidHom x₁ ∈
        Subgroup.exponentResidual H₂ 2 :=
      Subgroup.map_exponentResidual_le (MulEquiv.subgroupCongr hnorm).toMonoidHom 2
        ⟨x₁, hmem₁, rfl⟩
    have hx_eq : (MulEquiv.subgroupCongr hnorm).toMonoidHom x₁ = x₂ := Subtype.ext hx
    rw [hx_eq] at hmem₂
    exact (QuotientGroup.eq_one_iff x₂).mpr hmem₂
  have hcond₂ : cyclicConductor ℚ (Equiv.Perm (Fin 3)) 2 H₂ 1 = 6 := by
    rw [hc₂.2.2, hstab₂, Subgroup.relIndex_top_right, alternatingGroup.index_eq_two]
  exact ⟨h3G, hexp, hsplit, ⟨eRing⟩, hcond₁, hcond₂⟩

end Example57

end Papers.arxiv_2406_14513
