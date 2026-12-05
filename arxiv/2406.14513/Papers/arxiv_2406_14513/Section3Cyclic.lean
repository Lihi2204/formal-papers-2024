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
public import Papers.arxiv_2406_14513.Section3Species
public import PaperLib.GroupTheory.Abelianization.ExponentResidual
public import PaperLib.GroupTheory.Abelianization.TorsionDuality

import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Section 3 (Part 2): Splitting Fields and Cyclic Fiber Groups $A = C_n$

This module formalizes the splitting-field property from Section 2 (`main.tex`, line 194) and the
cyclic-fiber specialization $A = C_n = (\mathbb{K}^\times)_n$ from Section 3 (`main.tex`,
lines 283–325) of Benjamín García and Alberto G. Raggi-Cárdenas,
*On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`):

1. **Splitting fields (`IsSplittingField`, `IsSplittingField.of_fieldExtension`)**: $\mathbb{K}$ is
   a splitting field for $B^A(G)$ if $B_{\mathbb{K}}^A(G) \simeq_{\mathbb{K}\text{-alg}}
   \mathbb{K}^N$ for some $N \ge 1$; any field extension $\mathbb{L} / \mathbb{K}$ of a
   splitting field is again a splitting field (`\S 2`, line 194).
2. **Cyclic dual pairs $\mathcal{D}_G^{C_n}$ (`CyclicDualPair`, `CyclicDualPairOrbit`)**:
   pairs $(H, h H^{[n]})$ with $H \le G$ and $h H^{[n]} \in H / H^{[n]}$, $G$-conjugation,
   stabilizers $N_G(H, h H^{[n]})$, and the canonical $G$-equivariant identification
   $H / H^{[n]} \simeq^* \mathrm{Hom}(\mathrm{Hom}(H, C_n), \mathbb{K}^\times)$
   (`cyclicDualPairEquivDualSubcharacter`).
3. **Cyclic species and Corollary 3.4 (`\thlabel{Species}`)**: $s^{G,n}_{H,h}$
   (`cyclicSpeciesAlgHom`, `cyclicSpeciesRingHom`) and the bijection
   $G \backslash \mathcal{D}_G^{C_n} \leftrightarrow \mathrm{Sp}(B^{C_n}(G))$
   (`cyclicSpeciesRingHom_bijective`).
4. **Cyclic primitive idempotents and Corollary 3.5 (`\thlabel{Idempotents}`)**:
   $e^{G,n}_{H,h}$ (`cyclicPrimitiveIdempotent`) and both basis expansions
   (`cyclicPrimitiveIdempotent_eq_sum`, `cyclicPrimitiveIdempotent_eq_sum_perp`, Equations 4–5).

Lemma 3.6 (`\thlabel{indresids}`, restriction and induction on cyclic primitive idempotents) is
formalized in `Papers.arxiv_2406_14513.Section3IndRes`.

## Source correspondence

- `main.tex` (`\S 2` line 194 and `\S 3` lines 283–306):
  - `IsSplittingField`, `IsSplittingField.of_fieldExtension`: `\S 2`, line 194.
  - `CyclicDualPair`, `CyclicDualPairOrbit`,
    `cyclicDualPairEquivDualSubcharacter`: `\S 3`, line 283.
  - `cyclicSpeciesAlgHom`, `cyclicSpeciesRingHom`, `cyclicSpeciesRingHom_bijective`:
    Corollary 3.4 (`\thlabel{Species}`, lines 285–289).
  - `cyclicPrimitiveIdempotent`, `cyclicPrimitiveIdempotent_eq_sum`,
    `cyclicPrimitiveIdempotent_eq_sum_perp`: Corollary 3.5 (`\thlabel{Idempotents}`, lines 293–306).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Splitting Fields of Fibered Burnside Algebras (`\S 2`, line 194) -/

section SplittingField

/-- A field $\mathbb{K}$ is a *splitting field* for $B^A(G)$ if $B_{\mathbb{K}}^A(G)$ is
$\mathbb{K}$-algebra isomorphic to $\mathbb{K}^N$ for some positive integer $N$. -/
def IsSplittingField (K : Type*) (G : Type u) (A : Type v)
    [Field K] [Group G] [Finite G] [CommGroup A] : Prop :=
  ∃ N : ℕ, 0 < N ∧ Nonempty (FiberedBurnsideAlgebra K G A ≃ₐ[K] (Fin N → K))

/-- Any field with enough $\mathrm{exp}(A_{\mathrm{exp}(G)})$-th roots of unity in characteristic
zero is a splitting field for $B^A(G)$. -/
theorem isSplittingField_of_hasEnoughRootsOfUnity (K : Type*) (G : Type u) (A : Type v)
    [Field K] [CharZero K] [Group G] [Finite G] [CommGroup A]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))] :
    IsSplittingField K G A := by
  let _ : Finite (DualSubcharacterOrbit G A K) := finite_dualSubcharacterOrbit K
  let _ := Fintype.ofFinite (DualSubcharacterOrbit G A K)
  have hne : Nonempty (DualSubcharacterOrbit G A K) :=
    ⟨DualSubcharacterOrbit.mk ⟨⊤, 1⟩⟩
  have hpos : 0 < Fintype.card (DualSubcharacterOrbit G A K) := Fintype.card_pos
  let eIdx : DualSubcharacterOrbit G A K ≃ Fin (Fintype.card (DualSubcharacterOrbit G A K)) :=
    Fintype.equivFin (DualSubcharacterOrbit G A K)
  refine ⟨Fintype.card (DualSubcharacterOrbit G A K), hpos,
    ⟨(boltjeYilmaz_speciesAlgEquiv K G A).trans (AlgEquiv.piCongrLeft K (fun _ ↦ K) eIdx)⟩⟩

/-- **Splitting-field extension stability** (`\S 2`, line 194): any field extension $\mathbb{L}$
of a splitting field $\mathbb{K}$ of $B^A(G)$ is again a splitting field. -/
theorem IsSplittingField.of_fieldExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    {G : Type u} {A : Type v} [Group G] [Finite G] [CommGroup A]
    (hK : IsSplittingField K G A) : IsSplittingField L G A := by
  classical
  obtain ⟨N, hN, ⟨e⟩⟩ := hK
  let toFun : FiberedBurnsideAlgebra L G A → (Fin N → L) := fun a i ↦
    ∑ o ∈ a.support, a.coeff o * algebraMap K L (e (FiberedBurnsideAlgebra.basis o) i)
  let vec (i : Fin N) : FiberedBurnsideAlgebra L G A :=
    ∑ o ∈ (e.symm (Pi.single i 1)).support,
      algebraMap K L ((e.symm (Pi.single i 1)).coeff o) • FiberedBurnsideAlgebra.basis o
  let invFun : (Fin N → L) → FiberedBurnsideAlgebra L G A := fun f ↦
    ∑ i : Fin N, f i • vec i
  have hto_basis : ∀ (o : SubcharacterOrbit G A) (i : Fin N),
      toFun (FiberedBurnsideAlgebra.basis o) i =
        algebraMap K L (e (FiberedBurnsideAlgebra.basis o) i) := by
    intro o i
    dsimp only [toFun]
    rw [FiberedBurnsideAlgebra.support_basis, Finset.sum_singleton,
      FiberedBurnsideAlgebra.coeff_basis_self, one_mul]
  have hsum_sub : ∀ (a : FiberedBurnsideAlgebra L G A) {s : Finset (SubcharacterOrbit G A)},
      a.support ⊆ s → ∀ (f : SubcharacterOrbit G A → L),
        (∑ o ∈ s, a.coeff o * f o) = ∑ o ∈ a.support, a.coeff o * f o := by
    intro a s hs f
    exact (Finset.sum_subset hs fun o _ ho ↦ by
      rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr ho), zero_mul]).symm
  have hto_add : ∀ a b : FiberedBurnsideAlgebra L G A, toFun (a + b) = toFun a + toFun b := by
    intro a b
    ext i
    dsimp only [toFun, Pi.add_apply]
    have hsub_a : (a + b).support ⊆ a.support ∪ b.support := fun o ho ↦ by
      rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_add] at ho
      rw [Finset.mem_union, FiberedBurnsideAlgebra.mem_support_iff,
        FiberedBurnsideAlgebra.mem_support_iff]
      by_contra h
      push Not at h
      exact ho (by rw [h.1, h.2, add_zero])
    rw [← hsum_sub (a + b) hsub_a, ← hsum_sub a Finset.subset_union_left,
      ← hsum_sub b Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [FiberedBurnsideAlgebra.coeff_add, add_mul]
  have hto_smul : ∀ (r : L) (a : FiberedBurnsideAlgebra L G A),
      toFun (r • a) = r • toFun a := by
    intro r a
    ext i
    dsimp only [toFun, Pi.smul_apply, smul_eq_mul]
    have hsub : (r • a).support ⊆ a.support := fun o ho ↦ by
      rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_smul] at ho
      rw [FiberedBurnsideAlgebra.mem_support_iff]
      intro ha0
      exact ho (by rw [ha0, mul_zero])
    rw [← hsum_sub (r • a) hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [FiberedBurnsideAlgebra.coeff_smul, mul_assoc]
  have hto_one : toFun 1 = 1 := by
    ext i
    rw [FiberedBurnsideAlgebra.one_def, hto_basis, ← FiberedBurnsideAlgebra.one_def,
      map_one, Pi.one_apply, map_one, Pi.one_apply]
  have hto_mul : ∀ a b : FiberedBurnsideAlgebra L G A, toFun (a * b) = toFun a * toFun b := by
    intro a b
    have hlin_sum : ∀ (s : Finset (SubcharacterOrbit G A))
        (f : SubcharacterOrbit G A → FiberedBurnsideAlgebra L G A),
        toFun (∑ x ∈ s, f x) = ∑ x ∈ s, toFun (f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => ext i; simp [toFun]
      | insert o s ho ih => rw [Finset.sum_insert ho, hto_add, ih, Finset.sum_insert ho]
    have hlin : ∀ (s : Finset (SubcharacterOrbit G A)) (c : SubcharacterOrbit G A → L)
        (f : SubcharacterOrbit G A → FiberedBurnsideAlgebra L G A),
        toFun (∑ x ∈ s, c x • f x) = ∑ x ∈ s, c x • toFun (f x) := by
      intro s c f
      rw [hlin_sum]
      exact Finset.sum_congr rfl fun x _ ↦ hto_smul (c x) (f x)
    conv_lhs =>
      rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
        ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_smul]
    rw [hlin_sum]
    ext i
    simp only [Finset.sum_apply]
    have hinner : ∀ o₁ ∈ a.support,
        toFun (∑ o₂ ∈ b.support, (a.coeff o₁ * b.coeff o₂) •
          (FiberedBurnsideAlgebra.basis o₁ * FiberedBurnsideAlgebra.basis o₂)) i =
        ∑ o₂ ∈ b.support, (a.coeff o₁ * b.coeff o₂) *
          (algebraMap K L (e (FiberedBurnsideAlgebra.basis o₁) i) *
            algebraMap K L (e (FiberedBurnsideAlgebra.basis o₂) i)) := by
      intro o₁ _
      rw [hlin, Finset.sum_apply]
      refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, FiberedBurnsideAlgebra.basis_mul_basis,
        ← FiberedBurnsideAlgebra.basis_mul_basis (R := L) o₁ o₂]
      have hbasis_mul : toFun (FiberedBurnsideAlgebra.basis o₁ *
          FiberedBurnsideAlgebra.basis o₂) i =
          algebraMap K L (e (FiberedBurnsideAlgebra.basis o₁ *
            FiberedBurnsideAlgebra.basis o₂) i) := by
        have hmulK : (FiberedBurnsideAlgebra.basis (R := K) o₁ *
            FiberedBurnsideAlgebra.basis o₂) =
            FiberedBurnsideAlgebra.basisMul o₁ o₂ :=
          FiberedBurnsideAlgebra.basis_mul_basis o₁ o₂
        rw [hmulK, FiberedBurnsideAlgebra.basis_mul_basis]
        induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
        induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
        change toFun (FiberedBurnsideAlgebra.pairBasisMul p₁ p₂) i =
          algebraMap K L (e (FiberedBurnsideAlgebra.pairBasisMul p₁ p₂) i)
        rw [FiberedBurnsideAlgebra.pairBasisMul_def, FiberedBurnsideAlgebra.pairBasisMul_def]
        dsimp only
        have hsum_dc : ∀ (inst : Fintype (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup))
            (s : Finset (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)),
            toFun (∑ d ∈ s, FiberedBurnsideAlgebra.basis
              (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d)) i =
            ∑ d ∈ s, algebraMap K L (e (FiberedBurnsideAlgebra.basis
              (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d)) i) := by
          intro inst s
          induction s using Finset.induction_on with
          | empty => simp [toFun]
          | insert d s hd ih =>
            simp only [Finset.sum_insert hd, hto_add, Pi.add_apply]
            rw [ih, hto_basis]
        rw [hsum_dc (Fintype.ofFinite _)]
        conv_rhs => rw [map_sum, Finset.sum_apply, map_sum]
      rw [hbasis_mul, map_mul, Pi.mul_apply, map_mul]
    rw [Finset.sum_congr rfl hinner]
    dsimp only [toFun]
    rw [Pi.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
    ring
  have hto_vec : ∀ i : Fin N, toFun (vec i) = Pi.single i 1 := by
    intro i
    dsimp only [vec]
    have hlin : ∀ s : Finset (SubcharacterOrbit G A),
        toFun (∑ o ∈ s, algebraMap K L ((e.symm (Pi.single i 1)).coeff o) •
          FiberedBurnsideAlgebra.basis o) =
        ∑ o ∈ s, algebraMap K L ((e.symm (Pi.single i 1)).coeff o) •
          toFun (FiberedBurnsideAlgebra.basis o) := fun s ↦
      Finset.induction_on s (by ext j; simp [toFun]) fun o s ho ih ↦ by
        rw [Finset.sum_insert ho, hto_add, hto_smul, ih, Finset.sum_insert ho]
    rw [hlin]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hto_basis, ← map_mul, ← map_sum]
    have he_eq :
        (∑ o ∈ (e.symm (Pi.single i 1)).support,
          (e.symm (Pi.single i 1)).coeff o * e (FiberedBurnsideAlgebra.basis o) j) =
        e (e.symm (Pi.single i 1)) j := by
      conv_rhs =>
        rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis (e.symm (Pi.single i 1)),
          map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [he_eq, e.apply_symm_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hleft : ∀ a : FiberedBurnsideAlgebra L G A, invFun (toFun a) = a := by
    intro a
    dsimp only [invFun]
    have hlin : ∀ s : Finset (SubcharacterOrbit G A),
        (∑ i : Fin N, toFun (∑ o ∈ s, a.coeff o • FiberedBurnsideAlgebra.basis o) i • vec i) =
        ∑ o ∈ s, a.coeff o •
          (∑ i : Fin N, toFun (FiberedBurnsideAlgebra.basis o) i • vec i) := fun s ↦
      Finset.induction_on s (by simp [toFun]) fun o s ho ih ↦ by
        rw [Finset.sum_insert ho, hto_add, hto_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [ih, Finset.sum_insert ho]
    conv_lhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, hlin]
    conv_rhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    congr 1
    have hbasis_vec :
        (∑ i : Fin N, algebraMap K L (e (FiberedBurnsideAlgebra.basis o) i) • vec i) =
        FiberedBurnsideAlgebra.basis o := by
      apply FiberedBurnsideAlgebra.ext_coeff
      intro o'
      dsimp only [vec]
      simp only [FiberedBurnsideAlgebra.coeff_sum, FiberedBurnsideAlgebra.coeff_smul]
      have hterm_rw : ∀ i : Fin N,
          (∑ x ∈ (e.symm (Pi.single i 1)).support,
            algebraMap K L ((e.symm (Pi.single i 1)).coeff x) *
              (FiberedBurnsideAlgebra.basis (R := L) x).coeff o') =
          algebraMap K L ((e.symm (Pi.single i 1)).coeff o') := fun i ↦ by
        simp only [FiberedBurnsideAlgebra.coeff_basis]
        by_cases ho' : o' ∈ (e.symm (Pi.single i 1)).support
        · rw [Finset.sum_eq_single o' (fun x _ hxo ↦ by simp [hxo])
            (fun hnot ↦ absurd ho' hnot)]
          simp
        · rw [Finset.sum_eq_zero fun x hx ↦ by
            have hne : x ≠ o' := fun h ↦ ho' (h ▸ hx)
            simp [hne]]
          have h0 : (e.symm (Pi.single i 1)).coeff o' = 0 :=
            not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr ho')
          rw [h0, map_zero]
      have hterm_rw' : ∀ i : Fin N,
          algebraMap K L (e (FiberedBurnsideAlgebra.basis o) i) *
            (∑ x ∈ (e.symm (Pi.single i 1)).support,
              algebraMap K L ((e.symm (Pi.single i 1)).coeff x) *
                (FiberedBurnsideAlgebra.basis (R := L) x).coeff o') =
          algebraMap K L (e (FiberedBurnsideAlgebra.basis o) i *
            (e.symm (Pi.single i 1)).coeff o') := fun i ↦ by
        rw [hterm_rw i, map_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm_rw' i, ← map_sum]
      have hK_coeff :
          (∑ i : Fin N, e (FiberedBurnsideAlgebra.basis o) i *
            (e.symm (Pi.single i 1)).coeff o') =
          (FiberedBurnsideAlgebra.basis (R := K) o).coeff o' := by
        have hsum_e :
            (∑ i : Fin N, e (FiberedBurnsideAlgebra.basis o) i • e.symm (Pi.single i 1)) =
            FiberedBurnsideAlgebra.basis (R := K) o := by
          apply e.injective
          rw [map_sum]
          ext j
          simp only [Finset.sum_apply, map_smul, e.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
            (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
          simp
        conv_rhs => rw [← hsum_e]
        rw [FiberedBurnsideAlgebra.coeff_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [FiberedBurnsideAlgebra.coeff_smul]
      rw [hK_coeff]
      simp only [FiberedBurnsideAlgebra.coeff_basis]
      split_ifs <;> simp
    simp_rw [hto_basis]
    exact hbasis_vec
  have hright : ∀ f : Fin N → L, toFun (invFun f) = f := by
    intro f
    dsimp only [invFun]
    have hlin : ∀ s : Finset (Fin N),
        toFun (∑ i ∈ s, f i • vec i) = ∑ i ∈ s, f i • toFun (vec i) := fun s ↦
      Finset.induction_on s (by ext j; simp [toFun]) fun i s hi ih ↦ by
        rw [Finset.sum_insert hi, hto_add, hto_smul, ih, Finset.sum_insert hi]
    rw [hlin]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hto_vec]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    simp
  refine ⟨N, hN, ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_mul' := hto_mul
    map_add' := hto_add
    commutes' := fun r ↦ by
      change toFun (r • 1) = algebraMap L (Fin N → L) r
      rw [hto_smul, hto_one]
      ext i
      simp
  }⟩⟩

end SplittingField

/-! ### 2. Cyclic Fiber $C_n = (\mathbb{K}^\times)_n$ and Dual Pairs $\mathcal{D}_G^{C_n}$ -/

section CyclicDualPairs

/-- The cyclic fiber subgroup $C_n = (K^\times)_n = \{u \in K^\times \mid u^n = 1\}$. -/
abbrev CyclicFiber (K : Type*) [CommMonoid K] (n : ℕ) := ↥(Subgroup.nTorsion Kˣ n)

/-- An element of $\mathcal{D}_G^{C_n}$ (`\S 3`, line 283): a pair $(H, h H^{[n]})$ with
$H \le G$ and $h H^{[n]} \in H / H^{[n]}$. -/
structure CyclicDualPair (G : Type u) (n : ℕ) [Group G] where
  /-- The underlying subgroup $H \le G$. -/
  subgroup : Subgroup G
  /-- The coset $h H^{[n]} \in H / H^{[n]}$. -/
  coset : subgroup ⧸ Subgroup.exponentResidual subgroup n

/-- Conjugation isomorphism $H / H^{[n]} \simeq^* ({}^g H) / ({}^g H)^{[n]}$ sending
$h H^{[n]} \mapsto (g h g^{-1}) ({}^g H)^{[n]}$. -/
def conjExponentResidualMulEquiv {G : Type u} [Group G] (g : G) (H : Subgroup G) (n : ℕ) :
    (H ⧸ Subgroup.exponentResidual H n) ≃*
      ((MulAut.conj g • H : Subgroup G) ⧸
        Subgroup.exponentResidual (MulAut.conj g • H : Subgroup G) n) where
  toFun := QuotientGroup.mapExponentResidual (conjSubgroupMulEquiv H g).toMonoidHom n
  invFun := QuotientGroup.mapExponentResidual (conjSubgroupMulEquiv H g).symm.toMonoidHom n
  left_inv c := QuotientGroup.induction_on c fun h ↦ by
    rw [QuotientGroup.mapExponentResidual_mk, QuotientGroup.mapExponentResidual_mk]
    congr 1
    exact (conjSubgroupMulEquiv H g).symm_apply_apply h
  right_inv c := QuotientGroup.induction_on c fun h ↦ by
    rw [QuotientGroup.mapExponentResidual_mk, QuotientGroup.mapExponentResidual_mk]
    congr 1
    exact (conjSubgroupMulEquiv H g).apply_symm_apply h
  map_mul' _ _ := map_mul _ _ _

lemma conjExponentResidualMulEquiv_mk {G : Type u} [Group G] (g : G) (H : Subgroup G)
    (n : ℕ) (h : H) :
    conjExponentResidualMulEquiv g H n (QuotientGroup.mk' (Subgroup.exponentResidual H n) h) =
      QuotientGroup.mk' (Subgroup.exponentResidual (MulAut.conj g • H : Subgroup G) n)
        (conjSubgroupMulEquiv H g h) := rfl

@[simp] lemma conjExponentResidualMulEquiv_coe {G : Type u} [Group G] (g : G) (H : Subgroup G)
    (n : ℕ) (h : H) :
    conjExponentResidualMulEquiv g H n (h : H ⧸ Subgroup.exponentResidual H n) =
      (conjSubgroupMulEquiv H g h :
        (MulAut.conj g • H : Subgroup G) ⧸
          Subgroup.exponentResidual (MulAut.conj g • H : Subgroup G) n) := rfl

namespace CyclicDualPair

variable {G : Type u} [Group G] {n : ℕ}

/-- Extensionality for `CyclicDualPair`. -/
lemma ext {p q : CyclicDualPair G n} (hsub : p.subgroup = q.subgroup)
    (hcos : ∀ (h₁ : p.subgroup) (h₂ : q.subgroup), (h₁ : G) = (h₂ : G) →
      QuotientGroup.mk' (Subgroup.exponentResidual p.subgroup n) h₁ = p.coset →
      QuotientGroup.mk' (Subgroup.exponentResidual q.subgroup n) h₂ = q.coset) :
    p = q := by
  rcases p with ⟨H₁, c₁⟩
  rcases q with ⟨H₂, c₂⟩
  dsimp only at hsub hcos
  subst hsub
  congr 1
  induction c₁ using QuotientGroup.induction_on with | H h₁ =>
  exact hcos h₁ h₁ rfl rfl

/-- Left $G$-conjugation action on $\mathcal{D}_G^{C_n}$:
$g \cdot (H, h H^{[n]}) = ({}^g H, (g h g^{-1}) ({}^g H)^{[n]})$. -/
instance instMulAction : MulAction G (CyclicDualPair G n) where
  smul g p := ⟨MulAut.conj g • p.subgroup, conjExponentResidualMulEquiv g p.subgroup n p.coset⟩
  one_smul p := by
    let H₁ : Subgroup G := MulAut.conj (1 : G) • p.subgroup
    have hsub1 : H₁ = p.subgroup := by simp [H₁]
    refine ext hsub1 fun h₁ h₂ hh h1 ↦ ?_
    obtain ⟨h₀', h₀⟩ :=
      QuotientGroup.mk'_surjective (Subgroup.exponentResidual p.subgroup n) p.coset
    change QuotientGroup.mk' (Subgroup.exponentResidual H₁ n) h₁ =
        conjExponentResidualMulEquiv 1 p.subgroup n p.coset at h1
    rw [← h₀, conjExponentResidualMulEquiv_mk] at h1
    let e : ↥H₁ ≃* p.subgroup := MulEquiv.subgroupCongr hsub1
    have hrel1 : (conjSubgroupMulEquiv p.subgroup 1 h₀')⁻¹ * h₁ ∈
        Subgroup.exponentResidual H₁ n :=
      QuotientGroup.eq.mp h1.symm
    have hmap : e ((conjSubgroupMulEquiv p.subgroup 1 h₀')⁻¹ * h₁) ∈
        Subgroup.exponentResidual p.subgroup n :=
      Subgroup.map_exponentResidual_le e.toMonoidHom n ⟨_, hrel1, rfl⟩
    have hval : e ((conjSubgroupMulEquiv p.subgroup 1 h₀')⁻¹ * h₁) = h₀'⁻¹ * h₂ := by
      ext; simp [e, ← hh]
    rw [hval] at hmap
    have heq2 : QuotientGroup.mk' (Subgroup.exponentResidual p.subgroup n) h₀' =
        QuotientGroup.mk' (Subgroup.exponentResidual p.subgroup n) h₂ :=
      QuotientGroup.eq.mpr hmap
    exact heq2.symm.trans h₀
  mul_smul g₁ g₂ p := by
    let H₁ : Subgroup G := MulAut.conj (g₁ * g₂) • p.subgroup
    let H₂ : Subgroup G := MulAut.conj g₂ • p.subgroup
    let H₁₂ : Subgroup G := MulAut.conj g₁ • H₂
    have hsub_eq : H₁ = H₁₂ := by
      change MulAut.conj (g₁ * g₂) • p.subgroup =
        MulAut.conj g₁ • (MulAut.conj g₂ • p.subgroup)
      rw [map_mul, mul_smul]
    refine ext hsub_eq fun h₁ h₂ hh h1 ↦ ?_
    obtain ⟨h₀', h₀⟩ :=
      QuotientGroup.mk'_surjective (Subgroup.exponentResidual p.subgroup n) p.coset
    change QuotientGroup.mk' (Subgroup.exponentResidual H₁ n) h₁ =
        conjExponentResidualMulEquiv (g₁ * g₂) p.subgroup n p.coset at h1
    rw [← h₀, conjExponentResidualMulEquiv_mk] at h1
    have hrel1 : (conjSubgroupMulEquiv p.subgroup (g₁ * g₂) h₀')⁻¹ * h₁ ∈
        Subgroup.exponentResidual H₁ n :=
      QuotientGroup.eq.mp h1.symm
    let e : ↥H₁ ≃* ↥H₁₂ := MulEquiv.subgroupCongr hsub_eq
    have hmap : e ((conjSubgroupMulEquiv p.subgroup (g₁ * g₂) h₀')⁻¹ * h₁) ∈
        Subgroup.exponentResidual H₁₂ n :=
      Subgroup.map_exponentResidual_le e.toMonoidHom n ⟨_, hrel1, rfl⟩
    have hval : e ((conjSubgroupMulEquiv p.subgroup (g₁ * g₂) h₀')⁻¹ * h₁) =
        (conjSubgroupMulEquiv H₂ g₁ (conjSubgroupMulEquiv p.subgroup g₂ h₀'))⁻¹ * h₂ := by
      ext; simp [e, ← hh, mul_assoc]
    rw [hval] at hmap
    change QuotientGroup.mk' (Subgroup.exponentResidual H₁₂ n) h₂ =
      conjExponentResidualMulEquiv g₁ H₂ n (conjExponentResidualMulEquiv g₂ p.subgroup n p.coset)
    rw [← h₀, conjExponentResidualMulEquiv_mk, conjExponentResidualMulEquiv_mk]
    have heq2 : QuotientGroup.mk' (Subgroup.exponentResidual H₁₂ n)
        (conjSubgroupMulEquiv H₂ g₁ (conjSubgroupMulEquiv p.subgroup g₂ h₀')) =
        QuotientGroup.mk' (Subgroup.exponentResidual H₁₂ n) h₂ :=
      QuotientGroup.eq.mpr hmap
    exact heq2.symm

lemma smul_def (g : G) (p : CyclicDualPair G n) : g • p =
    ⟨MulAut.conj g • p.subgroup, conjExponentResidualMulEquiv g p.subgroup n p.coset⟩ := rfl

@[simp, grind =] lemma smul_subgroup (g : G) (p : CyclicDualPair G n) :
    (g • p).subgroup = MulAut.conj g • p.subgroup := rfl

@[simp, grind =] lemma smul_coset (g : G) (p : CyclicDualPair G n) :
    (g • p).coset = conjExponentResidualMulEquiv g p.subgroup n p.coset := rfl

/-- Stabilizer $N_G(H, h H^{[n]}) = \{g \in G \mid g \cdot (H, h H^{[n]}) = (H, h H^{[n]})\}$. -/
def stabilizer (p : CyclicDualPair G n) : Subgroup G := MulAction.stabilizer G p

@[simp] lemma mem_stabilizer_iff {p : CyclicDualPair G n} {g : G} :
    g ∈ p.stabilizer ↔ g • p = p := Iff.rfl

lemma subgroup_le_stabilizer (p : CyclicDualPair G n) : p.subgroup ≤ p.stabilizer := by
  intro x hx
  let Hx : Subgroup G := MulAut.conj x • p.subgroup
  have hsub_eq : Hx = p.subgroup := by
    ext y; change y ∈ MulAut.conj x • p.subgroup ↔ y ∈ p.subgroup
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by
      simpa [mul_assoc] using p.subgroup.mul_mem (p.subgroup.mul_mem (p.subgroup.inv_mem hx) hy) hx⟩
    have hy_eq : y = x * (x⁻¹ * y * x) * x⁻¹ := by group
    rw [hy_eq]
    exact p.subgroup.mul_mem
      (p.subgroup.mul_mem hx (by simpa [mul_assoc] using hy)) (p.subgroup.inv_mem hx)
  change (⟨Hx, conjExponentResidualMulEquiv x p.subgroup n p.coset⟩ : CyclicDualPair G n) = p
  refine ext hsub_eq fun h₁ h₂ hh h1 ↦ ?_
  obtain ⟨h₀', h₀⟩ := QuotientGroup.mk'_surjective (Subgroup.exponentResidual p.subgroup n) p.coset
  change QuotientGroup.mk' (Subgroup.exponentResidual Hx n) h₁ =
      conjExponentResidualMulEquiv x p.subgroup n p.coset at h1
  rw [← h₀, conjExponentResidualMulEquiv_mk] at h1
  have hrel1 : (conjSubgroupMulEquiv p.subgroup x h₀')⁻¹ * h₁ ∈
      Subgroup.exponentResidual Hx n :=
    QuotientGroup.eq.mp h1.symm
  let e : ↥Hx ≃* p.subgroup := MulEquiv.subgroupCongr hsub_eq
  have hconj_mem : (⟨x, hx⟩ * h₀' * ⟨x, hx⟩⁻¹)⁻¹ * h₂ ∈ Subgroup.exponentResidual p.subgroup n := by
    have hmap : e ((conjSubgroupMulEquiv p.subgroup x h₀')⁻¹ * h₁) ∈
        Subgroup.exponentResidual p.subgroup n :=
      Subgroup.map_exponentResidual_le e.toMonoidHom n ⟨_, hrel1, rfl⟩
    have hval : e ((conjSubgroupMulEquiv p.subgroup x h₀')⁻¹ * h₁) =
        (⟨x, hx⟩ * h₀' * ⟨x, hx⟩⁻¹)⁻¹ * h₂ := by
      ext; simp [e, ← hh, mul_assoc]
    rwa [hval] at hmap
  have hcomm : h₀'⁻¹ * (⟨x, hx⟩ * h₀' * ⟨x, hx⟩⁻¹) ∈ Subgroup.exponentResidual p.subgroup n := by
    let ab := QuotientGroup.mk' (_root_.commutator p.subgroup)
    have hmem_comm : h₀'⁻¹ * (⟨x, hx⟩ * h₀' * ⟨x, hx⟩⁻¹) ∈ _root_.commutator p.subgroup := by
      rw [← QuotientGroup.eq_one_iff]
      change ab (h₀'⁻¹ * (⟨x, hx⟩ * h₀' * ⟨x, hx⟩⁻¹)) = 1
      have hcomm_ab : Commute (ab ⟨x, hx⟩) (ab h₀') := by
        change Commute (Group.Abelianization.of ⟨x, hx⟩) (Group.Abelianization.of h₀')
        exact Commute.all _ _
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm_ab.eq]
      group
    exact Subgroup.commutator_le_exponentResidual p.subgroup n hmem_comm
  have hprod : h₀'⁻¹ * h₂ ∈ Subgroup.exponentResidual p.subgroup n := by
    have hmul := (Subgroup.exponentResidual p.subgroup n).mul_mem hcomm hconj_mem
    simpa [mul_assoc] using hmul
  have heq2 : QuotientGroup.mk' (Subgroup.exponentResidual p.subgroup n) h₀' =
      QuotientGroup.mk' (Subgroup.exponentResidual p.subgroup n) h₂ :=
    QuotientGroup.eq.mpr hprod
  exact heq2.symm.trans h₀

lemma stabilizer_le_normalizer (p : CyclicDualPair G n) :
    p.stabilizer ≤ Subgroup.normalizer (p.subgroup : Set G) := by
  intro g hg
  have hsub : (MulAut.conj g • p.subgroup : Subgroup G) = p.subgroup :=
    congrArg CyclicDualPair.subgroup (mem_stabilizer_iff.mp hg)
  rw [Subgroup.mem_normalizer_iff]; intro x
  have hmem : g * x * g⁻¹ ∈ MulAut.conj g • p.subgroup ↔ x ∈ p.subgroup := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    change (MulAut.conj g⁻¹) (g * x * g⁻¹) ∈ p.subgroup ↔ _
    simp only [MulAut.conj_apply, inv_inv]; group
  rw [← hmem, hsub]

end CyclicDualPair

/-- The $G$-conjugation equivalence setoid on `CyclicDualPair G n`. -/
def CyclicDualPair.cyclicDualPairSetoid (G : Type u) [Group G] (n : ℕ) :
    Setoid (CyclicDualPair G n) :=
  MulAction.orbitRel G (CyclicDualPair G n)

/-- The orbit quotient $G \backslash \mathcal{D}_G^{C_n}$ of $G$-conjugacy classes of cyclic
dual pairs $(H, h H^{[n]})$. -/
def CyclicDualPairOrbit (G : Type u) [Group G] (n : ℕ) : Type _ :=
  Quotient (CyclicDualPair.cyclicDualPairSetoid G n)

namespace CyclicDualPairOrbit

variable {G : Type u} [Group G] {n : ℕ}

/-- Quotient projection sending $(H, h H^{[n]})$ to its $G$-orbit $[H, h H^{[n]}]_G$. -/
def mk (p : CyclicDualPair G n) : CyclicDualPairOrbit G n :=
  Quotient.mk (CyclicDualPair.cyclicDualPairSetoid G n) p

/-- Quotient induction principle for `CyclicDualPairOrbit G n`. -/
@[elab_as_elim] lemma ind {motive : CyclicDualPairOrbit G n → Prop}
    (h : ∀ p : CyclicDualPair G n, motive (mk p)) (o : CyclicDualPairOrbit G n) :
    motive o := Quotient.ind h o

/-- Two cyclic dual pairs represent the same orbit iff some $g \in G$ conjugates one to the
other. -/
@[simp, grind =] lemma mk_eq_mk_iff {p q : CyclicDualPair G n} :
    mk p = mk q ↔ ∃ g : G, g • p = q :=
  (Quotient.eq (r := CyclicDualPair.cyclicDualPairSetoid G n)).trans <|
    MulAction.orbitRel_apply.trans
      ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g q⟩,
       fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g p⟩⟩

@[simp] lemma mk_out (o : CyclicDualPairOrbit G n) : mk o.out = o := Quotient.out_eq o

@[simp, grind =] lemma conj_smul_mk (g : G) (p : CyclicDualPair G n) : mk (g • p) = mk p :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, inv_smul_smul g p⟩

end CyclicDualPairOrbit

/-!
### 3. Dual Equivalence
$H / H^{[n]} \simeq^* \mathrm{Hom}(\mathrm{Hom}(H, C_n), \mathbb{K}^\times)$
-/

/-- Canonical $G$-equivariant bijection
$\mathcal{D}_G^{C_n} \simeq \mathcal{D}_G^{(\mathbb{K}^\times)_n}$
sending $(H, h H^{[n]}) \mapsto (H, \mathrm{ev}_h)$ (`\S 3`, line 283). -/
noncomputable def cyclicDualPairEquivDualSubcharacter (G K : Type*) [Group G] [Finite G]
    [CommMonoid K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    CyclicDualPair G n ≃ DualSubcharacter G ↥(Subgroup.nTorsion Kˣ n) K where
  toFun p := ⟨p.subgroup, (QuotientGroup.evalNTorsionDualMulEquiv p.subgroup K n p.coset)⟩
  invFun q := ⟨q.subgroup, (QuotientGroup.evalNTorsionDualMulEquiv q.subgroup K n).symm q.hom⟩
  left_inv p := by rcases p with ⟨H, c⟩; simp
  right_inv q := by rcases q with ⟨H, Φ⟩; simp

@[simp] lemma cyclicDualPairEquivDualSubcharacter_subgroup (G K : Type*) [Group G] [Finite G]
    [CommMonoid K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (p : CyclicDualPair G n) :
    (cyclicDualPairEquivDualSubcharacter G K n p).subgroup = p.subgroup := rfl

@[simp] lemma cyclicDualPairEquivDualSubcharacter_hom (G K : Type*) [Group G] [Finite G]
    [CommMonoid K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (p : CyclicDualPair G n) :
    (cyclicDualPairEquivDualSubcharacter G K n p).hom =
      QuotientGroup.evalNTorsionDualMulEquiv p.subgroup K n p.coset := rfl

lemma cyclicDualPairEquivDualSubcharacter_smul {G K : Type*} [Group G] [Finite G]
    [CommMonoid K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (g : G) (p : CyclicDualPair G n) :
    cyclicDualPairEquivDualSubcharacter G K n (g • p) =
      g • cyclicDualPairEquivDualSubcharacter G K n p := by
  refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
  have hnat := QuotientGroup.evalNTorsionDualMulEquiv_naturality K n
    (conjSubgroupMulEquiv p.subgroup g).toMonoidHom p.coset ψ
  have h1 : (cyclicDualPairEquivDualSubcharacter G K n (g • p)).hom ψ =
      QuotientGroup.evalNTorsionDualMulEquiv p.subgroup K n p.coset
        (ψ.comp (conjSubgroupMulEquiv p.subgroup g).toMonoidHom) := by
    rw [cyclicDualPairEquivDualSubcharacter_hom]
    exact hnat
  have h2 : ψ.comp (conjSubgroupMulEquiv p.subgroup g).toMonoidHom =
      (conjHomMulEquiv g p.subgroup).symm ψ' := by
    refine MonoidHom.ext fun ⟨x, hx⟩ ↦ ?_
    exact hψ (g * x * g⁻¹) (conjSubgroupMulEquiv p.subgroup g ⟨x, hx⟩).2
      (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc, hx]))
  rw [h1, h2]
  rfl

lemma CyclicDualPair.stabilizer_toDualSubcharacter {G K : Type*} [Group G] [Finite G]
    [CommMonoid K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (p : CyclicDualPair G n) :
    (cyclicDualPairEquivDualSubcharacter G K n p).stabilizer = p.stabilizer := by
  ext g
  simp only [DualSubcharacter.mem_stabilizer_iff, CyclicDualPair.mem_stabilizer_iff,
    ← cyclicDualPairEquivDualSubcharacter_smul]
  exact (cyclicDualPairEquivDualSubcharacter G K n).injective.eq_iff

/-- Induced bijection $G \backslash \mathcal{D}_G^{C_n} \simeq G \backslash
\mathcal{D}_G^{(\mathbb{K}^\times)_n}$. -/
noncomputable def cyclicDualPairOrbitEquivDualSubcharacterOrbit (G K : Type*) [Group G] [Finite G]
    [CommMonoid K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    CyclicDualPairOrbit G n ≃ DualSubcharacterOrbit G ↥(Subgroup.nTorsion Kˣ n) K :=
  Quotient.congr (cyclicDualPairEquivDualSubcharacter G K n) fun p q ↦ by
    rw [CyclicDualPair.cyclicDualPairSetoid, DualSubcharacter.dualSubcharacterSetoid_def]
    simp only [MulAction.orbitRel_apply]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
    · have h1 : g • cyclicDualPairEquivDualSubcharacter G K n q =
          cyclicDualPairEquivDualSubcharacter G K n p := by
        rw [← cyclicDualPairEquivDualSubcharacter_smul]
        exact congrArg (cyclicDualPairEquivDualSubcharacter G K n) hg
      exact h1
    · apply (cyclicDualPairEquivDualSubcharacter G K n).injective
      change cyclicDualPairEquivDualSubcharacter G K n (g • q) =
        cyclicDualPairEquivDualSubcharacter G K n p
      rw [cyclicDualPairEquivDualSubcharacter_smul]
      exact hg

end CyclicDualPairs

/-! ### 4. Cyclic Species and Corollary 3.4 (`\thlabel{Species}`) -/

section CyclicSpecies

/-- Helper: if $K$ has enough $n$-th roots of unity, it also has enough roots of unity of order
$\mathrm{exp}((K^\times)_n)_{\mathrm{exp}(G)})$. -/
lemma hasEnoughRootsOfUnity_nTorsion_units (K : Type*) (G : Type u) [CommMonoid K] [Group G]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    HasEnoughRootsOfUnity K
      (Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G))) := by
  have hdvd : Monoid.exponent
      ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G)) ∣ n := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    rintro ⟨⟨u, hu⟩, _⟩
    exact Subtype.ext (Subtype.ext (Subgroup.mem_nTorsion_iff.mp hu))
  exact HasEnoughRootsOfUnity.of_dvd K hdvd

local instance instFiniteNTorsionUnits (K : Type*) [CommMonoid K] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity K n] : Finite ↥(Subgroup.nTorsion Kˣ n) :=
  Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n

local instance instHasEnoughRootsOfUnityNTorsionUnitsExp (K : Type*) (G : Type u)
    [CommMonoid K] [Group G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    HasEnoughRootsOfUnity K
      (Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G))) :=
  hasEnoughRootsOfUnity_nTorsion_units K G n

/-- The cyclic species $\mathbb{K}$-algebra homomorphism
$s^{G,n}_{H,h} : B_{\mathbb{K}}^{C_n}(G) \to_{\mathbb{K}\text{-alg}} \mathbb{K}$
associated to $(H, h H^{[n]}) \in \mathcal{D}_G^{C_n}$ (`\S 3`, line 283). -/
noncomputable def cyclicSpeciesAlgHom (K : Type*) (G : Type u) [Field K] [Group G] [Finite G]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n) →ₐ[K] K :=
  speciesAlgHom K G ↥(Subgroup.nTorsion Kˣ n)
    (cyclicDualPairEquivDualSubcharacter G K n
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩)

/-- Unfolding lemma for `cyclicSpeciesAlgHom`. -/
lemma cyclicSpeciesAlgHom_def (K : Type*) (G : Type u) [Field K] [Group G] [Finite G]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    cyclicSpeciesAlgHom K G n H h =
      speciesAlgHom K G ↥(Subgroup.nTorsion Kˣ n)
        (cyclicDualPairEquivDualSubcharacter G K n
          ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩) := rfl

/-- The cyclic species ring homomorphism
$s^{G,n}_{H,h} : B^{C_n}(G) \to_{+*} \mathbb{K}$ on the integral fibered Burnside ring. -/
noncomputable def cyclicSpeciesRingHom (K : Type*) (G : Type u) [Field K] [Group G] [Finite G]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    FiberedBurnsideRing G ↥(Subgroup.nTorsion Kˣ n) →+* K :=
  speciesRingHom K G ↥(Subgroup.nTorsion Kˣ n)
    (cyclicDualPairEquivDualSubcharacter G K n
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩)

lemma cyclicSpeciesAlgHom_eq_iff (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H₁ H₂ : Subgroup G) (h₁ : H₁) (h₂ : H₂) :
    cyclicSpeciesAlgHom K G n H₁ h₁ = cyclicSpeciesAlgHom K G n H₂ h₂ ↔
      CyclicDualPairOrbit.mk ⟨H₁, QuotientGroup.mk' (Subgroup.exponentResidual H₁ n) h₁⟩ =
        CyclicDualPairOrbit.mk ⟨H₂, QuotientGroup.mk' (Subgroup.exponentResidual H₂ n) h₂⟩ := by
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  unfold cyclicSpeciesAlgHom
  rw [speciesAlgHom_eq_iff]
  change (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n)
        (CyclicDualPairOrbit.mk
          ⟨H₁, QuotientGroup.mk' (Subgroup.exponentResidual H₁ n) h₁⟩) =
      (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n)
        (CyclicDualPairOrbit.mk
          ⟨H₂, QuotientGroup.mk' (Subgroup.exponentResidual H₂ n) h₂⟩) ↔ _
  exact (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n).injective.eq_iff

/-- Product decomposition $s^{G,n} : B_{\mathbb{K}}^{C_n}(G) \xrightarrow{\sim}
\prod_{[H, h H^{[n]}]_G \in G \backslash \mathcal{D}_G^{C_n}} \mathbb{K}$ for $A = C_n$. -/
noncomputable def cyclicSpeciesAlgEquiv (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n) ≃ₐ[K]
      (CyclicDualPairOrbit G n → K) :=
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  (boltjeYilmaz_speciesAlgEquiv K G ↥(Subgroup.nTorsion Kˣ n)).trans
    (AlgEquiv.piCongrLeft K (fun _ ↦ K)
      (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n).symm)

/-- **Corollary 3.4 (`\thlabel{Species}`)**: there is a bijection
$$G \backslash \mathcal{D}_G^{C_n} \longleftrightarrow
\mathrm{Hom}_{\mathbb{K}\text{-alg}}(B_{\mathbb{K}}^{C_n}(G), \mathbb{K})$$
sending $[H, h H^{[n]}]_G$ to the species $s^{G,n}_{H,h}$. -/
theorem cyclicSpeciesAlgHom_bijective (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    Function.Bijective (fun o : CyclicDualPairOrbit G n ↦
      cyclicSpeciesAlgHom K G n o.out.subgroup (Quotient.out o.out.coset)) := by
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  constructor
  · intro o₁ o₂ h
    rw [cyclicSpeciesAlgHom_eq_iff] at h
    have hm1 : (⟨o₁.out.subgroup, QuotientGroup.mk' (Subgroup.exponentResidual o₁.out.subgroup n)
        (Quotient.out o₁.out.coset)⟩ : CyclicDualPair G n) = o₁.out := by
      rcases o₁.out with ⟨H, c⟩; dsimp only; exact congrArg (CyclicDualPair.mk H) c.out_eq'
    have hm2 : (⟨o₂.out.subgroup, QuotientGroup.mk' (Subgroup.exponentResidual o₂.out.subgroup n)
        (Quotient.out o₂.out.coset)⟩ : CyclicDualPair G n) = o₂.out := by
      rcases o₂.out with ⟨H, c⟩; dsimp only; exact congrArg (CyclicDualPair.mk H) c.out_eq'
    rw [hm1, hm2, CyclicDualPairOrbit.mk_out, CyclicDualPairOrbit.mk_out] at h
    exact h
  · intro s
    obtain ⟨q, rfl⟩ := exists_speciesAlgHom s
    let p : CyclicDualPair G n := (cyclicDualPairEquivDualSubcharacter G K n).symm q
    let o : CyclicDualPairOrbit G n := CyclicDualPairOrbit.mk p
    refine ⟨o, ?_⟩
    have hq : cyclicDualPairEquivDualSubcharacter G K n p = q :=
      (cyclicDualPairEquivDualSubcharacter G K n).apply_symm_apply q
    have hout : (⟨o.out.subgroup,
        QuotientGroup.mk' (Subgroup.exponentResidual o.out.subgroup n)
          (Quotient.out o.out.coset)⟩ : CyclicDualPair G n) = o.out := by
      rcases o.out with ⟨H, c⟩
      dsimp only
      exact congrArg (CyclicDualPair.mk H) c.out_eq'
    change cyclicSpeciesAlgHom K G n o.out.subgroup (Quotient.out o.out.coset) =
      speciesAlgHom K G ↥(Subgroup.nTorsion Kˣ n) q
    unfold cyclicSpeciesAlgHom
    rw [hout, speciesAlgHom_eq_iff, ← hq]
    exact congrArg (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n)
      (CyclicDualPairOrbit.mk_out o)

/-- **Corollary 3.4 (`\thlabel{Species}`, integral species form)**: the map
$[H, h H^{[n]}]_G \mapsto s^{G,n}_{H,h}|_{B^{C_n}(G)}$ is a bijection from
$G \backslash \mathcal{D}_G^{C_n}$ to $\mathrm{Sp}(B^{C_n}(G)) =
\mathrm{Hom}_{\mathrm{ring}}(B^{C_n}(G), \mathbb{K})$. -/
theorem cyclicSpeciesRingHom_bijective (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    Function.Bijective (fun o : CyclicDualPairOrbit G n ↦
      cyclicSpeciesRingHom K G n o.out.subgroup (Quotient.out o.out.coset)) := by
  classical
  have hbij := cyclicSpeciesAlgHom_bijective K G n
  constructor
  · intro o₁ o₂ h
    apply hbij.1
    apply AlgHom.ext; intro x
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    have hb := DFunLike.congr_fun h (FiberedBurnsideAlgebra.basis (R := ℤ) b)
    induction b using SubcharacterOrbit.ind with | h p =>
    dsimp only at hb ⊢
    change (cyclicSpeciesRingHom K G n o₁.out.subgroup (Quotient.out o₁.out.coset))
        (FiberedBurnsideAlgebra.basis (R := ℤ) (SubcharacterOrbit.mk p)) =
      (cyclicSpeciesRingHom K G n o₂.out.subgroup (Quotient.out o₂.out.coset))
        (FiberedBurnsideAlgebra.basis (R := ℤ) (SubcharacterOrbit.mk p)) at hb
    simp only [cyclicSpeciesRingHom, speciesRingHom_basis] at hb
    exact hb
  · intro r
    let C := ↥(Subgroup.nTorsion Kˣ n)
    let toFun : FiberedBurnsideAlgebra K G C → K := fun x ↦
      ∑ b ∈ x.support, x.coeff b * r (FiberedBurnsideAlgebra.basis (R := ℤ) b)
    have hsum_sub : ∀ (a : FiberedBurnsideAlgebra K G C) {u : Finset (SubcharacterOrbit G C)},
        a.support ⊆ u →
        (∑ b ∈ u, a.coeff b * r (FiberedBurnsideAlgebra.basis (R := ℤ) b)) = toFun a :=
      fun a u hu ↦ (Finset.sum_subset hu fun b _ hb ↦ by
        rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hb), zero_mul]).symm
    have hto_add : ∀ x y : FiberedBurnsideAlgebra K G C, toFun (x + y) = toFun x + toFun y := by
      intro x y
      have hsupp : (x + y).support ⊆ x.support ∪ y.support := fun b hb ↦ by
        rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_add] at hb
        rw [Finset.mem_union, FiberedBurnsideAlgebra.mem_support_iff,
          FiberedBurnsideAlgebra.mem_support_iff]
        by_contra hnot; push Not at hnot
        exact hb (by rw [hnot.1, hnot.2, add_zero])
      rw [← hsum_sub (x + y) hsupp, ← hsum_sub x Finset.subset_union_left,
        ← hsum_sub y Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [FiberedBurnsideAlgebra.coeff_add, add_mul]
    have hto_smul : ∀ (c : K) (x : FiberedBurnsideAlgebra K G C), toFun (c • x) = c * toFun x := by
      intro c x
      have hsupp : (c • x).support ⊆ x.support := fun b hb ↦ by
        rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_smul] at hb
        rw [FiberedBurnsideAlgebra.mem_support_iff]
        intro hx0; exact hb (by rw [hx0, mul_zero])
      rw [← hsum_sub (c • x) hsupp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [FiberedBurnsideAlgebra.coeff_smul, mul_assoc]
    have hlin_sum_orb : ∀ (t : Finset (SubcharacterOrbit G C))
        (f : SubcharacterOrbit G C → FiberedBurnsideAlgebra K G C),
        toFun (∑ i ∈ t, f i) = ∑ i ∈ t, toFun (f i) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp [toFun]
      | insert a t ha ih => rw [Finset.sum_insert ha, hto_add, ih, Finset.sum_insert ha]
    have hlin_orb : ∀ (t : Finset (SubcharacterOrbit G C)) (c : SubcharacterOrbit G C → K)
        (f : SubcharacterOrbit G C → FiberedBurnsideAlgebra K G C),
        toFun (∑ i ∈ t, c i • f i) = ∑ i ∈ t, c i * toFun (f i) := by
      intro t c f
      rw [hlin_sum_orb]
      exact Finset.sum_congr rfl fun i _ ↦ hto_smul (c i) (f i)
    have hlin1_dc : ∀ {p₁ p₂ : Subcharacter G C}
        (inst : Fintype (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup))
        (t : Finset (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup))
        (f : DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup →
          FiberedBurnsideAlgebra K G C),
        toFun (∑ i ∈ t, f i) = ∑ i ∈ t, toFun (f i) := by
      intro p₁ p₂ inst t f
      induction t using Finset.induction_on with
      | empty => simp [toFun]
      | insert a t ha ih => rw [Finset.sum_insert ha, hto_add, ih, Finset.sum_insert ha]
    have hto_basis : ∀ b : SubcharacterOrbit G C,
        toFun (FiberedBurnsideAlgebra.basis b) = r (FiberedBurnsideAlgebra.basis (R := ℤ) b) := by
      intro b
      dsimp only [toFun]
      rw [FiberedBurnsideAlgebra.support_basis, Finset.sum_singleton,
        FiberedBurnsideAlgebra.coeff_basis_self, one_mul]
    let s : FiberedBurnsideAlgebra K G C →ₐ[K] K :=
      { toFun := toFun
        map_one' := by
          rw [FiberedBurnsideAlgebra.one_def, hto_basis, ← FiberedBurnsideAlgebra.one_def, map_one]
        map_mul' := fun x y ↦ by
          have hmul_xy : x * y = ∑ b₁ ∈ x.support, ∑ b₂ ∈ y.support,
              (x.coeff b₁ * y.coeff b₂) •
                (FiberedBurnsideAlgebra.basis b₁ * FiberedBurnsideAlgebra.basis b₂) := by
            conv_lhs =>
              rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x,
                ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis y, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
            rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
          have hmul_lhs :
              toFun (x * y) =
              ∑ o₁ ∈ x.support, ∑ o₂ ∈ y.support, (x.coeff o₁ * y.coeff o₂) *
                toFun (FiberedBurnsideAlgebra.basis o₁ * FiberedBurnsideAlgebra.basis o₂) := by
            rw [hmul_xy, hlin_sum_orb]
            refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
            rw [hlin_orb]
          have hmul_step : ∀ o₁ ∈ x.support, ∀ o₂ ∈ y.support,
              toFun (FiberedBurnsideAlgebra.basis o₁ * FiberedBurnsideAlgebra.basis o₂) =
                r (FiberedBurnsideAlgebra.basis (R := ℤ) o₁ *
                  FiberedBurnsideAlgebra.basis (R := ℤ) o₂) := by
            intro b₁ _ b₂ _
            rw [FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.basis_mul_basis]
            induction b₁ using SubcharacterOrbit.ind with | h p₁ =>
            induction b₂ using SubcharacterOrbit.ind with | h p₂ =>
            change toFun (FiberedBurnsideAlgebra.pairBasisMul p₁ p₂) =
              r (FiberedBurnsideAlgebra.pairBasisMul p₁ p₂)
            rw [FiberedBurnsideAlgebra.pairBasisMul_def, FiberedBurnsideAlgebra.pairBasisMul_def]
            dsimp only
            rw [map_sum, hlin1_dc (Fintype.ofFinite _)]
            let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
            exact Fintype.sum_congr _ _ fun d ↦ hto_basis _
          rw [hmul_lhs]
          have hx_eq :
              toFun x = ∑ b ∈ x.support, x.coeff b * toFun (FiberedBurnsideAlgebra.basis b) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [hto_basis]
          have hy_eq :
              toFun y = ∑ b ∈ y.support, y.coeff b * toFun (FiberedBurnsideAlgebra.basis b) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [hto_basis]
          conv_rhs => rw [hx_eq, hy_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
          rw [hmul_step b₁ hb₁ b₂ hb₂, hto_basis, hto_basis, map_mul]
          ring
        map_zero' := by simp [toFun]
        map_add' := hto_add
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, hto_smul, FiberedBurnsideAlgebra.one_def, hto_basis,
            ← FiberedBurnsideAlgebra.one_def, map_one, mul_one]
          rfl }
    obtain ⟨o, ho⟩ := hbij.2 s
    refine ⟨o, RingHom.ext fun z ↦ ?_⟩
    have hz : s (∑ b ∈ z.support, (z.coeff b : K) • FiberedBurnsideAlgebra.basis (R := K) b) =
        r z := by
      have hlin_int :
          s (∑ b ∈ z.support, (z.coeff b : K) • FiberedBurnsideAlgebra.basis (R := K) b) =
          ∑ b ∈ z.support, (z.coeff b : K) * r (FiberedBurnsideAlgebra.basis (R := ℤ) b) := by
        change toFun (∑ b ∈ z.support,
            (z.coeff b : K) • FiberedBurnsideAlgebra.basis (R := K) b) =
          ∑ b ∈ z.support, (z.coeff b : K) * r (FiberedBurnsideAlgebra.basis (R := ℤ) b)
        rw [hlin_orb]
        refine Finset.sum_congr rfl fun b _ ↦ by rw [hto_basis]
      rw [hlin_int]
      conv_rhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis z, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
    have ho_sum :
        cyclicSpeciesAlgHom K G n o.out.subgroup (Quotient.out o.out.coset)
          (∑ b ∈ z.support, (z.coeff b : K) • FiberedBurnsideAlgebra.basis (R := K) b) =
        ∑ b ∈ z.support, (z.coeff b : K) *
          cyclicSpeciesAlgHom K G n o.out.subgroup (Quotient.out o.out.coset)
            (FiberedBurnsideAlgebra.basis (R := K) b) := by
      have h1 := map_sum (cyclicSpeciesAlgHom K G n o.out.subgroup (Quotient.out o.out.coset))
        (fun b ↦ (z.coeff b : K) • FiberedBurnsideAlgebra.basis (R := K) b) z.support
      rw [h1]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hlhs_eq :
        (cyclicSpeciesRingHom K G n o.out.subgroup (Quotient.out o.out.coset)) z =
          ∑ b ∈ z.support, (z.coeff b : K) *
            cyclicSpeciesAlgHom K G n o.out.subgroup (Quotient.out o.out.coset)
              (FiberedBurnsideAlgebra.basis (R := K) b) := by
      conv_lhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis z, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      induction b using SubcharacterOrbit.ind with | h q =>
      rw [map_zsmul, zsmul_eq_mul]
      congr 1
      rw [cyclicSpeciesRingHom, speciesRingHom_basis, cyclicSpeciesAlgHom]
    have ho_z := congrArg (fun f : FiberedBurnsideAlgebra K G C →ₐ[K] K ↦
      f (∑ b ∈ z.support, (z.coeff b : K) • FiberedBurnsideAlgebra.basis (R := K) b)) ho
    exact hlhs_eq.trans (ho_sum.symm.trans (ho_z.trans hz))

end CyclicSpecies

/-! ### 5. Cyclic Primitive Idempotents and Corollary 3.5 (`\thlabel{Idempotents}`) -/

section CyclicPrimitiveIdempotents

local instance instFiniteNTorsionUnits' (K : Type*) [CommMonoid K] (n : ℕ)
    [NeZero n] [HasEnoughRootsOfUnity K n] : Finite ↥(Subgroup.nTorsion Kˣ n) :=
  Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n

local instance instHasEnoughRootsOfUnityNTorsionUnitsExp' (K : Type*) (G : Type u)
    [CommMonoid K] [Group G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    HasEnoughRootsOfUnity K
      (Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G))) :=
  hasEnoughRootsOfUnity_nTorsion_units K G n

/-- The cyclic primitive idempotent
$e^{G,n}_{H,h} \in B_{\mathbb{K}}^{C_n}(G)$ corresponding to
$(H, h H^{[n]}) \in \mathcal{D}_G^{C_n}$ (Corollary 3.5, `\thlabel{Idempotents}`). -/
noncomputable def cyclicPrimitiveIdempotent (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n) :=
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  primitiveIdempotent K G ↥(Subgroup.nTorsion Kˣ n)
    (cyclicDualPairEquivDualSubcharacter G K n
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩)

/-- Unfolding lemma for `cyclicPrimitiveIdempotent`. -/
lemma cyclicPrimitiveIdempotent_def (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    cyclicPrimitiveIdempotent K G n H h =
      let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
        Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
      let _ : HasEnoughRootsOfUnity K
          (Monoid.exponent ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G))) :=
        hasEnoughRootsOfUnity_nTorsion_units K G n
      primitiveIdempotent K G ↥(Subgroup.nTorsion Kˣ n)
        (cyclicDualPairEquivDualSubcharacter G K n
          ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩) := rfl

@[simp] theorem cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    [DecidableEq (CyclicDualPairOrbit G n)] (L H : Subgroup G) (l : L) (h : H) :
    cyclicSpeciesAlgHom K G n L l (cyclicPrimitiveIdempotent K G n H h) =
      if CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩ =
          CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ then
        1
      else 0 := by
  classical
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  unfold cyclicSpeciesAlgHom cyclicPrimitiveIdempotent
  rw [speciesAlgHom_primitiveIdempotent]
  have hiff : DualSubcharacterOrbit.mk (cyclicDualPairEquivDualSubcharacter G K n
        ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩) =
      DualSubcharacterOrbit.mk (cyclicDualPairEquivDualSubcharacter G K n
        ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩) ↔
      CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩ =
        CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ := by
    let pL : CyclicDualPair G n := ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩
    let pH : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    change (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n) (CyclicDualPairOrbit.mk pL) =
        (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n) (CyclicDualPairOrbit.mk pH) ↔
      CyclicDualPairOrbit.mk pL = CyclicDualPairOrbit.mk pH
    exact (cyclicDualPairOrbitEquivDualSubcharacterOrbit G K n).injective.eq_iff
  by_cases h1 : DualSubcharacterOrbit.mk (cyclicDualPairEquivDualSubcharacter G K n
      ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩) =
    DualSubcharacterOrbit.mk (cyclicDualPairEquivDualSubcharacter G K n
      ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩)
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

lemma card_stabilizer_cyclicDualPair_eq (G K : Type*) [Group G] [Finite G] [CommMonoid K]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    Nat.card (cyclicDualPairEquivDualSubcharacter G K n
        ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩).stabilizer =
      Nat.card (⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ :
        CyclicDualPair G n).stabilizer := by
  rw [CyclicDualPair.stabilizer_toDualSubcharacter]

lemma card_monoidHom_nTorsion_units_eq (G K : Type*) [Group G] [Finite G] [Field K] [CharZero K]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (H : Subgroup G) :
    (Nat.card (H →* ↥(Subgroup.nTorsion Kˣ n)) : K) =
      (Nat.card H : K) * (Nat.card ↥(Subgroup.exponentResidual H n) : K)⁻¹ := by
  let _ : IsCyclic ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.isCyclic_nTorsion_units_of_hasEnoughRootsOfUnity K n
  have hcard : Nat.card (H →* ↥(Subgroup.nTorsion Kˣ n)) =
      (Subgroup.exponentResidual H n).index :=
    MonoidHom.card_monoidHom_cyclic_eq_index_exponentResidual H
      ↥(Subgroup.nTorsion Kˣ n) (Subgroup.natCard_nTorsion_units_of_hasEnoughRootsOfUnity K n)
  have hmul : (Subgroup.exponentResidual H n).index *
      Nat.card ↥(Subgroup.exponentResidual H n) = Nat.card H :=
    Subgroup.index_mul_card (Subgroup.exponentResidual H n)
  have hmulK : ((Subgroup.exponentResidual H n).index : K) *
      (Nat.card ↥(Subgroup.exponentResidual H n) : K) = (Nat.card H : K) := by
    exact_mod_cast hmul
  rw [hcard, eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact hmulK

/-- **Corollary 3.5 (`\thlabel{Idempotents}`, Equation 4)**: for each $(H, h H^{[n]}) \in
\mathcal{D}_G^{C_n}$,
$$e^{G,n}_{H,h} = \frac{\lvert H^{[n]} \rvert}{\lvert N_G(H, h H^{[n]}) \rvert \lvert H \rvert}
\sum_{K \le H} \sum_{\phi \in \mathrm{Hom}(H, C_n)} \lvert K \rvert \mu(K, H) (\phi(h))^{-1}
[K, \phi|_K]_G.$$ -/
theorem cyclicPrimitiveIdempotent_eq_sum (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    cyclicPrimitiveIdempotent K G n H h =
      let _ := Classical.decEq (Subgroup G); let _ := Fintype.ofFinite (Subgroup G)
      let _ : DecidableRel (α := Subgroup G) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
      let _ : DecidableLT (Subgroup G) := fun _ _ ↦ Classical.propDecidable _
      let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
        Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
      let _ : Finite (H →* ↥(Subgroup.nTorsion Kˣ n)) :=
        Finite.of_injective (DFunLike.coe : (H →* ↥(Subgroup.nTorsion Kˣ n)) → _)
          DFunLike.coe_injective
      let _ := Fintype.ofFinite (H →* ↥(Subgroup.nTorsion Kˣ n))
      let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
      let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
      ((Nat.card ↥(Subgroup.exponentResidual H n) : K) /
          ((Nat.card p.stabilizer : K) * (Nat.card H : K))) •
        ∑ L ∈ (Finset.Iic H).attach, ∑ φ : H →* ↥(Subgroup.nTorsion Kˣ n),
          ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H *
            (((φ h : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ)⁻¹ : K)) •
              FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
                ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩) := by
  classical
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite (H →* ↥(Subgroup.nTorsion Kˣ n)) :=
    Finite.of_injective (DFunLike.coe : (H →* ↥(Subgroup.nTorsion Kˣ n)) → _)
      DFunLike.coe_injective
  let _ := Fintype.ofFinite (H →* ↥(Subgroup.nTorsion Kˣ n))
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  unfold cyclicPrimitiveIdempotent
  rw [primitiveIdempotent_eq_sum]
  dsimp only
  congr 1
  · change ((Nat.card (cyclicDualPairEquivDualSubcharacter G K n
        ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩).stabilizer : K) *
        (Nat.card (H →* ↥(Subgroup.nTorsion Kˣ n)) : K))⁻¹ =
      (Nat.card ↥(Subgroup.exponentResidual H n) : K) /
        ((Nat.card (⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ :
          CyclicDualPair G n).stabilizer : K) * (Nat.card H : K))
    rw [card_stabilizer_cyclicDualPair_eq, card_monoidHom_nTorsion_units_eq, div_eq_mul_inv,
      mul_inv, mul_inv, inv_inv]
    ring
  · refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
    congr 2
    let ψ : H →* ↥(Subgroup.nTorsion Kˣ n) := φ
    have hev := QuotientGroup.evalNTorsionDualMulEquiv_def H K n h ψ⁻¹
    have hval1 : (((cyclicDualPairEquivDualSubcharacter G K n
        ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩).hom ψ⁻¹ : Kˣ) : K) =
        (((ψ⁻¹ h : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ) : K) := by
      rw [cyclicDualPairEquivDualSubcharacter_hom]
      exact congrArg Units.val hev
    change (((cyclicDualPairEquivDualSubcharacter G K n
        ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩).hom ψ⁻¹ : Kˣ) : K) =
      (((ψ h : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ)⁻¹ : K)
    rw [hval1, MonoidHom.inv_apply, Subgroup.coe_inv, Units.val_inv_eq_inv_val]

/-- **Corollary 3.5 (`\thlabel{Idempotents}`, Equation 5)**: restricted sum over $K \le H$ with
$K^\perp = \ker(\mathrm{res}^H_K) \le \ker(\mathrm{ev}_h)$. -/
theorem cyclicPrimitiveIdempotent_eq_sum_perp (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    cyclicPrimitiveIdempotent K G n H h =
      let _ := Classical.decEq (Subgroup G); let _ := Fintype.ofFinite (Subgroup G)
      let _ : DecidableRel (α := Subgroup G) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
      let _ : DecidableLT (Subgroup G) := fun _ _ ↦ Classical.propDecidable _
      let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
        Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
      let _ : Finite (H →* ↥(Subgroup.nTorsion Kˣ n)) :=
        Finite.of_injective (DFunLike.coe : (H →* ↥(Subgroup.nTorsion Kˣ n)) → _)
          DFunLike.coe_injective
      let _ := Fintype.ofFinite (H →* ↥(Subgroup.nTorsion Kˣ n))
      let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
      let _ := Classical.decPred fun L : {L : Subgroup G // L ∈ Finset.Iic H} ↦
        ∀ φ : H →* ↥(Subgroup.nTorsion Kˣ n),
          φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) = 1 → φ h = 1
      let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
      ((Nat.card ↥(Subgroup.exponentResidual H n) : K) /
          ((Nat.card p.stabilizer : K) * (Nat.card H : K))) •
        ∑ L ∈ (Finset.Iic H).attach.filter (fun L ↦
          ∀ φ : H →* ↥(Subgroup.nTorsion Kˣ n),
            φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) = 1 → φ h = 1),
          ∑ φ : H →* ↥(Subgroup.nTorsion Kˣ n),
            ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H *
              (((φ h : ↥(Subgroup.nTorsion Kˣ n)) : Kˣ)⁻¹ : K)) •
                FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
                  ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : Finite (H →* ↥(Subgroup.nTorsion Kˣ n)) :=
    Finite.of_injective (DFunLike.coe : (H →* ↥(Subgroup.nTorsion Kˣ n)) → _)
      DFunLike.coe_injective
  let _ := Fintype.ofFinite (H →* ↥(Subgroup.nTorsion Kˣ n))
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  rw [cyclicPrimitiveIdempotent_eq_sum]
  dsimp only
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  split_ifs with hperp
  · exact Finset.sum_congr rfl fun φ _ ↦ by
      congr 1
  · push Not at hperp
    obtain ⟨χ₀, hχ₀_res, hχ₀_ne⟩ := hperp
    let C := ↥(Subgroup.nTorsion Kˣ n)
    set S : FiberedBurnsideAlgebra K G C := ∑ φ : H →* C,
      ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H * (((φ h : C) : Kˣ)⁻¹ : K)) •
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
          ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩)
    have hshift : (((χ₀ h : C) : Kˣ)⁻¹ : K) • S = S := by
      dsimp only [S]
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun φ ↦ ?_
      rw [Equiv.coe_mulLeft, smul_smul]
      have hres_eq : (χ₀ * φ).comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) =
          φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) := by
        ext ⟨x, hx⟩
        simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]
        rw [show χ₀ ((Subgroup.inclusion (Finset.mem_Iic.mp L.2)) ⟨x, hx⟩) = 1 from
          DFunLike.congr_fun hχ₀_res ⟨x, hx⟩, one_mul]
      rw [show (((χ₀ h : C) : Kˣ)⁻¹ : K) * ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H *
            (((φ h : C) : Kˣ)⁻¹ : K)) =
            (Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 H *
              ((((χ₀ * φ) h : C) : Kˣ)⁻¹ : K) by
          rw [MonoidHom.mul_apply, Subgroup.coe_mul, Units.val_mul, mul_inv_rev]; ring, hres_eq]
    exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, hshift, sub_self] :
      (1 - (((χ₀ h : C) : Kˣ)⁻¹ : K)) • S = 0)).resolve_left fun h0 ↦
      hχ₀_ne (Subtype.ext (Units.ext (inv_eq_one.mp (sub_eq_zero.mp h0).symm)))

end CyclicPrimitiveIdempotents

end Papers.arxiv_2406_14513
