module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Papers.arxiv_2407_21129.DirichletFunctors
public import Papers.arxiv_2407_21129.StarLattice
public import Papers.arxiv_2407_21129.TautFunctors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Papers.arxiv_2407_21129.ConfluentCategories
import Papers.arxiv_2407_21129.TautColimits

/-!
# Sequential Dirichlet Functors, the Zeta Functor, and Euler Products

Formalization of the second part of Section 2.6 of Robert Paré, *Taut functors and the difference
operator* (`arXiv:2407.21129`, `Section2.tex`, lines 1770–2008):
`sequentialDirichletFunctor`, `sequentialDirichletProdIso`, `zetaFunctor`,
`eulerProductFactorIso`, `zetaFunctorEulerColimitIso`, and
`zetaFunctorEulerInitialSegmentColimitIso`.

## Formalization Notes

None on the statements formalized; note that `\label{Rem-Euler}` (`Section2.tex`, line 2003)
omits the inner coproduct sign $\sum_{k \in \mathbb{N}}$ in the display
$\prod_{p \leq p_n} p^{k[X]}_*$.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Limits

universe u w

section SequentialDirichlet

/-- A sequential Dirichlet functor `∑_{n ≥ 1} C_n n_*^{[X]}` on `Type u`. -/
noncomputable def sequentialDirichletFunctor (C : ℕ+ → Type w) : Type u ⥤ Type (max u w) where
  obj X := Σ n : ℕ+, C n × (normExpFunctor.{u, 0} (NatStar n)).obj X
  map f := ↾fun p ↦ ⟨p.1, p.2.1, (normExpFunctor.{u, 0} (NatStar p.1)).map f p.2.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨n, c, φ⟩
    have hid := ConcreteCategory.congr_hom ((normExpFunctor.{u, 0} (NatStar n)).map_id _) φ
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl hid))
  map_comp f g := by
    apply ConcreteCategory.hom_ext; rintro ⟨n, c, φ⟩
    have hc := ConcreteCategory.congr_hom ((normExpFunctor.{u, 0} (NatStar n)).map_comp f g) φ
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl hc))

theorem sequentialDirichletFunctor_obj (C : ℕ+ → Type w) (X : Type u) :
    (sequentialDirichletFunctor.{u, w} C).obj X =
      Σ n : ℕ+, C n × (normExpFunctor.{u, 0} (NatStar n)).obj X := rfl
@[simp, grind =] lemma sequentialDirichletFunctor_map_apply {C : ℕ+ → Type w} {X Y : Type u}
    (f : X ⟶ Y) (p : (sequentialDirichletFunctor.{u, w} C).obj X) :
    (sequentialDirichletFunctor.{u, w} C).map f p =
      ⟨p.1, p.2.1, (normExpFunctor.{u, 0} (NatStar p.1)).map f p.2.2⟩ := rfl

/-- Every sequential Dirichlet functor is naturally isomorphic to a Dirichlet functor indexed by
`Σ n : ℕ+, C n`. -/
noncomputable def sequentialDirichletFunctorIsoDirichlet (C : ℕ+ → Type w) :
    sequentialDirichletFunctor.{u, w} C ≅
      dirichletFunctor.{u, w, 0} (fun p : Σ n : ℕ+, C n ↦ NatStar p.1) :=
  NatIso.ofComponents (fun X ↦
    ({ toFun := fun ⟨n, c, φ⟩ ↦ ⟨⟨n, c⟩, φ⟩
       invFun := fun ⟨⟨n, c⟩, φ⟩ ↦ ⟨n, c, φ⟩
       left_inv := fun ⟨_, _, _⟩ ↦ rfl
       right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl } :
      (sequentialDirichletFunctor.{u, w} C).obj X ≃
        (dirichletFunctor.{u, w, 0} (fun p : Σ n : ℕ+, C n ↦ NatStar p.1)).obj X).toIso)
    (fun _ ↦ rfl)

/-- Every sequential Dirichlet functor is taut. -/
theorem isTaut_sequentialDirichletFunctor (C : ℕ+ → Type w) :
    IsTaut (sequentialDirichletFunctor.{u, w} C) :=
  IsTaut.of_iso (sequentialDirichletFunctorIsoDirichlet.{u, w} C)
instance instIsTautSequentialDirichletFunctor (C : ℕ+ → Type w) :
    IsTaut (sequentialDirichletFunctor.{u, w} C) := isTaut_sequentialDirichletFunctor C

/-- Normalized exponentials of `NatStar m` and `NatStar n` are isomorphic iff `m = n`. -/
theorem normExp_natStar_iso_iff (m n : ℕ+) :
    Nonempty (normExpFunctor.{u, 0} (NatStar m) ≅ normExpFunctor.{u, 0} (NatStar n)) ↔ m = n :=
  ⟨fun ⟨e⟩ ↦ (natStar_orderIso_iff m n).1 (nonempty_orderIso_of_normExp_iso.{u, 0} e),
    fun h ↦ h ▸ ⟨Iso.refl _⟩⟩

/-- Dirichlet convolution of coefficient families: `(C * D)_n = ∑_{rs = n} C_r × D_s`. -/
def dirichletMulCoeff (C D : ℕ+ → Type w) (n : ℕ+) : Type w :=
  Σ p : { rs : ℕ+ × ℕ+ // rs.1 * rs.2 = n }, C p.1.1 × D p.1.2

/-- Equivalence `(r_*^{[X]}) × (s_*^{[X]}) ≃ (r * s)_*^{[X]}` induced by `natStarMulIso`. -/
noncomputable def mulNormExpEquiv (r s : ℕ+) (X : Type u) :
    (normExpFunctor.{u, 0} (NatStar r)).obj X × (normExpFunctor.{u, 0} (NatStar s)).obj X ≃
      (normExpFunctor.{u, 0} (NatStar (r * s))).obj X where
  toFun p := (normExpFunctorIsoOfOrderIso.{u, 0} (natStarMulIso r s)).inv.app X
    ⟨fun x ↦ (p.1.1 x, p.2.1 x), Prod.ext
      (by simpa [Prod.fst_iSup] using p.1.2) (by simpa [Prod.snd_iSup] using p.2.2)⟩
  invFun η :=
    let ζ := (normExpFunctorIsoOfOrderIso.{u, 0} (natStarMulIso r s)).hom.app X η
    (⟨fun x ↦ (ζ.1 x).1, by simpa [Prod.fst_iSup] using congrArg Prod.fst ζ.2⟩,
     ⟨fun x ↦ (ζ.1 x).2, by simpa [Prod.snd_iSup] using congrArg Prod.snd ζ.2⟩)
  left_inv := fun ⟨φ, ψ⟩ ↦ by
    have h := ConcreteCategory.congr_hom
      (congr_app (normExpFunctorIsoOfOrderIso.{u, 0} (natStarMulIso r s)).inv_hom_id X)
      ⟨fun x ↦ (φ.1 x, ψ.1 x), Prod.ext
        (by simpa [Prod.fst_iSup] using φ.2) (by simpa [Prod.snd_iSup] using ψ.2)⟩
    exact Prod.ext (Subtype.ext (funext fun x ↦ congrArg (fun z ↦ (z.1 x).1) h))
      (Subtype.ext (funext fun x ↦ congrArg (fun z ↦ (z.1 x).2) h))
  right_inv η := ConcreteCategory.congr_hom
    (congr_app (normExpFunctorIsoOfOrderIso.{u, 0} (natStarMulIso r s)).hom_inv_id X) η

private lemma mulNormExpEquiv_naturality (r s : ℕ+) {X Y : Type u} (f : X ⟶ Y)
    (φ : (normExpFunctor.{u, 0} (NatStar r)).obj X)
    (ψ : (normExpFunctor.{u, 0} (NatStar s)).obj X) :
    mulNormExpEquiv r s Y
      ((normExpFunctor.{u, 0} (NatStar r)).map f φ,
       (normExpFunctor.{u, 0} (NatStar s)).map f ψ) =
      (normExpFunctor.{u, 0} (NatStar (r * s))).map f (mulNormExpEquiv r s X (φ, ψ)) := by
  apply Subtype.ext; funext b
  change (natStarMulIso r s).symm
    (⨆ a : {a // f a = b}, φ.1 a.1, ⨆ a : {a // f a = b}, ψ.1 a.1) =
    ⨆ a : {a // f a = b}, (natStarMulIso r s).symm (φ.1 a.1, ψ.1 a.1)
  rw [← (natStarMulIso r s).symm.map_iSup]
  congr 1
  exact Prod.ext (Prod.fst_iSup fun a : {a // f a = b} ↦ (φ.1 a.1, ψ.1 a.1)).symm
    (Prod.snd_iSup fun a : {a // f a = b} ↦ (φ.1 a.1, ψ.1 a.1)).symm

/-- First product projection from `sequentialDirichletFunctor (dirichletMulCoeff C D)`. -/
noncomputable def seqDirFst (C D : ℕ+ → Type w) :
    sequentialDirichletFunctor.{u, w} (dirichletMulCoeff C D) ⟶
      sequentialDirichletFunctor.{u, w} C where
  app X := ↾fun q ↦ ⟨q.2.1.1.1.1, q.2.1.2.1,
    ((mulNormExpEquiv q.2.1.1.1.1 q.2.1.1.1.2 X).symm (q.2.1.1.2.symm ▸ q.2.2)).1⟩
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext; rintro ⟨n, ⟨⟨⟨r, s⟩, hrs⟩, c, d⟩, φ⟩
    subst hrs
    have hnat := mulNormExpEquiv_naturality.{u} r s f
      ((mulNormExpEquiv.{u} r s X).symm φ).1 ((mulNormExpEquiv.{u} r s X).symm φ).2
    rw [Equiv.apply_symm_apply] at hnat
    have hsymm := congrArg (mulNormExpEquiv.{u} r s Y).symm hnat
    rw [Equiv.symm_apply_apply] at hsymm
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (congrArg Prod.fst hsymm).symm))

/-- Second product projection from `sequentialDirichletFunctor (dirichletMulCoeff C D)`. -/
noncomputable def seqDirSnd (C D : ℕ+ → Type w) :
    sequentialDirichletFunctor.{u, w} (dirichletMulCoeff C D) ⟶
      sequentialDirichletFunctor.{u, w} D where
  app X := ↾fun q ↦ ⟨q.2.1.1.1.2, q.2.1.2.2,
    ((mulNormExpEquiv q.2.1.1.1.1 q.2.1.1.1.2 X).symm (q.2.1.1.2.symm ▸ q.2.2)).2⟩
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext; rintro ⟨n, ⟨⟨⟨r, s⟩, hrs⟩, c, d⟩, φ⟩
    subst hrs
    have hnat := mulNormExpEquiv_naturality.{u} r s f
      ((mulNormExpEquiv.{u} r s X).symm φ).1 ((mulNormExpEquiv.{u} r s X).symm φ).2
    rw [Equiv.apply_symm_apply] at hnat
    have hsymm := congrArg (mulNormExpEquiv.{u} r s Y).symm hnat
    rw [Equiv.symm_apply_apply] at hsymm
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (congrArg Prod.snd hsymm).symm))

/-- Pointwise pairing of elements for the binary product of sequential Dirichlet functors. -/
noncomputable def seqDirLiftElem (C D : ℕ+ → Type w) {X : Type u}
    (p : Σ n : ℕ+, C n × (normExpFunctor.{u, 0} (NatStar n)).obj X)
    (q : Σ n : ℕ+, D n × (normExpFunctor.{u, 0} (NatStar n)).obj X) :
    Σ n : ℕ+, dirichletMulCoeff C D n × (normExpFunctor.{u, 0} (NatStar n)).obj X :=
  ⟨p.1 * q.1, ⟨⟨⟨p.1, q.1⟩, rfl⟩, p.2.1, q.2.1⟩,
    mulNormExpEquiv.{u} p.1 q.1 X (p.2.2, q.2.2)⟩

private lemma seqDirLiftElem_map (C D : ℕ+ → Type w) {X Y : Type u} (h : X ⟶ Y)
    (r s' : ℕ+) (c : C r) (d : D s')
    (φ : (normExpFunctor.{u, 0} (NatStar r)).obj X)
    (ψ : (normExpFunctor.{u, 0} (NatStar s')).obj X) :
    seqDirLiftElem.{u, w} C D
      ((sequentialDirichletFunctor.{u, w} C).map h ⟨r, c, φ⟩)
      ((sequentialDirichletFunctor.{u, w} D).map h ⟨s', d, ψ⟩) =
      (sequentialDirichletFunctor.{u, w} (dirichletMulCoeff C D)).map h
        (seqDirLiftElem.{u, w} C D ⟨r, c, φ⟩ ⟨s', d, ψ⟩) :=
  Sigma.ext rfl (heq_of_eq (Prod.ext rfl (mulNormExpEquiv_naturality.{u} r s' h φ ψ)))

/-- Universal pairing morphism into `sequentialDirichletFunctor (dirichletMulCoeff C D)`. -/
noncomputable def seqDirProdLift (C D : ℕ+ → Type w) {T : Type u ⥤ Type (max u w)}
    (f : T ⟶ sequentialDirichletFunctor.{u, w} C)
    (g : T ⟶ sequentialDirichletFunctor.{u, w} D) :
    T ⟶ sequentialDirichletFunctor.{u, w} (dirichletMulCoeff C D) where
  app X := ↾fun z ↦ seqDirLiftElem.{u, w} C D (f.app X z) (g.app X z)
  naturality {X Y} h := by
    apply ConcreteCategory.hom_ext; intro z
    have hf : (sequentialDirichletFunctor.{u, w} C).map h (f.app X z) = f.app Y (T.map h z) :=
      (ConcreteCategory.congr_hom (f.naturality h) z).symm
    have hg : (sequentialDirichletFunctor.{u, w} D).map h (g.app X z) = g.app Y (T.map h z) :=
      (ConcreteCategory.congr_hom (g.naturality h) z).symm
    change seqDirLiftElem.{u, w} C D (f.app Y (T.map h z)) (g.app Y (T.map h z)) =
      (sequentialDirichletFunctor.{u, w} (dirichletMulCoeff C D)).map h
        (seqDirLiftElem.{u, w} C D (f.app X z) (g.app X z))
    rw [← hf, ← hg]
    rcases f.app X z with ⟨r, c, φ⟩
    rcases g.app X z with ⟨s', d, ψ⟩
    exact seqDirLiftElem_map C D h r s' c d φ ψ

/-- Limit cone witnessing `sequentialDirichletFunctor (dirichletMulCoeff C D)` as the binary
product of `sequentialDirichletFunctor C` and `sequentialDirichletFunctor D`. -/
noncomputable def seqDirProdFanIsLimit (C D : ℕ+ → Type w) :
    IsLimit (BinaryFan.mk (seqDirFst.{u, w} C D) (seqDirSnd.{u, w} C D)) :=
  BinaryFan.IsLimit.mk (BinaryFan.mk (seqDirFst.{u, w} C D) (seqDirSnd.{u, w} C D))
    (fun {T} f g ↦ seqDirProdLift.{u, w} C D f g)
    (fun {T} f g ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro z
      change (seqDirFst.{u, w} C D).app X
        (seqDirLiftElem.{u, w} C D (f.app X z) (g.app X z)) = f.app X z
      rcases f.app X z with ⟨r, c, φ⟩
      rcases g.app X z with ⟨s', d, ψ⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl
        (congrArg Prod.fst ((mulNormExpEquiv.{u} r s' X).symm_apply_apply (φ, ψ))))))
    (fun {T} f g ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro z
      change (seqDirSnd.{u, w} C D).app X
        (seqDirLiftElem.{u, w} C D (f.app X z) (g.app X z)) = g.app X z
      rcases f.app X z with ⟨r, c, φ⟩
      rcases g.app X z with ⟨s', d, ψ⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl
        (congrArg (@Prod.snd ((normExpFunctor.{u, 0} (NatStar r)).obj X)
          ((normExpFunctor.{u, 0} (NatStar s')).obj X))
          ((mulNormExpEquiv.{u} r s' X).symm_apply_apply (φ, ψ))))))
    (fun {T} f g m h₁ h₂ ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro z
      have h1 : (seqDirFst.{u, w} C D).app X (m.app X z) = f.app X z :=
        ConcreteCategory.congr_hom (congr_app h₁ X) z
      have h2 : (seqDirSnd.{u, w} C D).app X (m.app X z) = g.app X z :=
        ConcreteCategory.congr_hom (congr_app h₂ X) z
      change m.app X z = seqDirLiftElem.{u, w} C D (f.app X z) (g.app X z)
      rcases hmz : m.app X z with ⟨n, ⟨⟨⟨r, s'⟩, hrs⟩, c, d⟩, φ⟩
      rw [hmz] at h1 h2
      subst hrs
      rw [← h1, ← h2]
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl
        ((mulNormExpEquiv.{u} r s' X).apply_symm_apply φ).symm)))

/-- Binary product of sequential Dirichlet functors is given by Dirichlet convolution of
coefficients (`Prop-SeqDir`). -/
noncomputable def sequentialDirichletProdIso (C D : ℕ+ → Type w) :
    sequentialDirichletFunctor.{u, w} C ⨯ sequentialDirichletFunctor.{u, w} D ≅
      sequentialDirichletFunctor.{u, w} (dirichletMulCoeff C D) :=
  (limit.isLimit _).conePointUniqueUpToIso (seqDirProdFanIsLimit.{u, w} C D)

end SequentialDirichlet

section ZetaAndEuler

/-- The zeta functor `Z(X) = ∑_{n ≥ 1} n_*^{[X]}` on `Type u`. -/
noncomputable def zetaFunctor : Type u ⥤ Type u :=
  sequentialDirichletFunctor.{u, u} (fun _ ↦ PUnit.{u + 1})

theorem zetaFunctor_obj (X : Type u) :
    zetaFunctor.{u}.obj X = Σ n : ℕ+, PUnit.{u + 1} × (normExpFunctor.{u, 0} (NatStar n)).obj X :=
  rfl
@[simp, grind =] lemma zetaFunctor_map_apply {X Y : Type u} (f : X ⟶ Y)
    (p : zetaFunctor.{u}.obj X) :
    zetaFunctor.{u}.map f p = ⟨p.1, p.2.1, (normExpFunctor.{u, 0} (NatStar p.1)).map f p.2.2⟩ :=
  rfl

/-- The zeta functor is taut. -/
theorem isTaut_zetaFunctor : IsTaut zetaFunctor.{u} :=
  isTaut_sequentialDirichletFunctor _
instance instIsTautZetaFunctor : IsTaut zetaFunctor.{u} := isTaut_zetaFunctor

/-- A finite set of prime numbers. -/
@[ext] structure FinsetPrimes where
  /-- The underlying finite set of primes. -/
  primes : Finset ℕ
  /-- Every member of `primes` is prime. -/
  all_prime : ∀ p ∈ primes, p.Prime

instance instPartialOrderFinsetPrimes : PartialOrder FinsetPrimes where
  le P Q := P.primes ⊆ Q.primes
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := FinsetPrimes.ext (Finset.Subset.antisymm h₁ h₂)

instance instSemilatticeSupFinsetPrimes : SemilatticeSup FinsetPrimes where
  sup P Q := ⟨P.primes ∪ Q.primes, fun p hp ↦ (Finset.mem_union.mp hp).elim
    (P.all_prime p) (Q.all_prime p)⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

instance instOrderBotFinsetPrimes : OrderBot FinsetPrimes where
  bot := ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  bot_le _ := Finset.empty_subset _

instance instNonemptyFinsetPrimes : Nonempty FinsetPrimes := ⟨⊥⟩
instance instIsFilteredFinsetPrimes : IsFiltered FinsetPrimes :=
  isFiltered_of_semilatticeSup_nonempty FinsetPrimes

/-- The set `P^*` of positive integers whose prime factors lie in `P`. -/
def smoothSet (P : FinsetPrimes) : Set ℕ+ :=
  { n : ℕ+ | ∀ p : ℕ, p ∈ (n : ℕ).primeFactorsList → p ∈ P.primes }

@[simp, grind =] lemma mem_smoothSet_iff (P : FinsetPrimes) (n : ℕ+) :
    n ∈ smoothSet P ↔ ∀ p : ℕ, p ∈ (n : ℕ).primeFactorsList → p ∈ P.primes := Iff.rfl

lemma smoothSet.mono {P Q : FinsetPrimes} (h : P ≤ Q) : smoothSet P ⊆ smoothSet Q :=
  fun _ hn p hp ↦ h (hn p hp)

/-- The finite set of prime factors of `n : ℕ+`. -/
def primeSupport (n : ℕ+) : FinsetPrimes where
  primes := (n : ℕ).primeFactorsList.toFinset
  all_prime _ hp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp)

lemma mem_smoothSet_primeSupport (n : ℕ+) : n ∈ smoothSet (primeSupport n) :=
  fun _ hp ↦ List.mem_toFinset.mpr hp

lemma primeSupport_le_of_mem_smoothSet {P : FinsetPrimes} {n : ℕ+} (hn : n ∈ smoothSet P) :
    primeSupport n ≤ P := fun p hp ↦ hn p (List.mem_toFinset.mp hp)

/-- The prime power `p ^ k` as a positive integer when `p.Prime`. -/
def primePowPNat (p : ℕ) (hp : p.Prime) (k : ℕ) : ℕ+ := ⟨p ^ k, pow_pos hp.pos k⟩

private lemma prime_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd hdvd hq.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨i, his, hqi⟩ := ih hqs
      exact ⟨i, Finset.mem_insert_of_mem his, hqi⟩

/-- Prime factorization equivalence `P^* ≃ (P → ℕ)`. -/
noncomputable def smoothSetEquivPiNat (P : FinsetPrimes) : smoothSet P ≃ (P.primes → ℕ) where
  toFun n p := (n.1 : ℕ).factorization p.1
  invFun e := ⟨⟨∏ p ∈ P.primes.attach, p.1 ^ e p,
    Finset.prod_pos fun p _ ↦ pow_pos (P.all_prime p.1 p.2).pos _⟩, fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactorsList hq
      obtain ⟨p, _, hpq⟩ := prime_dvd_finset_prod P.primes.attach (fun p ↦ p.1 ^ e p) hqp
        (Nat.dvd_of_mem_primeFactorsList hq)
      have hqeq : q = p.1 :=
        ((P.all_prime p.1 p.2).eq_one_or_self_of_dvd q (hqp.dvd_of_dvd_pow hpq)).resolve_left
          hqp.ne_one
      exact hqeq ▸ p.2⟩
  left_inv n := by
    apply Subtype.ext; apply PNat.coe_inj.mp
    change (∏ p ∈ P.primes.attach, p.1 ^ (n.1 : ℕ).factorization p.1) = (n.1 : ℕ)
    rw [Finset.prod_attach P.primes (fun p ↦ p ^ (n.1 : ℕ).factorization p)]
    have hsub : ((n.1 : ℕ).factorization.prod fun p k ↦ p ^ k) =
        ∏ p ∈ P.primes, p ^ (n.1 : ℕ).factorization p :=
      Finset.prod_subset
        (fun p hp ↦ by
          rw [Nat.support_factorization] at hp
          exact n.2 p ((Nat.mem_primeFactorsList n.1.ne_zero).mpr
            ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩))
        (fun p _ hpnot ↦ by dsimp only; rw [Finsupp.notMem_support_iff.mp hpnot, pow_zero])
    exact hsub.symm.trans (Nat.prod_factorization_pow_eq_self n.1.ne_zero)
  right_inv e := funext fun p ↦ by
    change (∏ q ∈ P.primes.attach, q.1 ^ e q).factorization p.1 = e p
    rw [Nat.factorization_prod_apply (fun q _ ↦ (pow_pos (P.all_prime q.1 q.2).pos _).ne')]
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · rw [(P.all_prime p.1 p.2).factorization_self, mul_one]
    · intro q _ hqp
      have hne' : q.1 ≠ p.1 := fun h ↦ hqp (Subtype.ext h)
      have hndvd : ¬ p.1 ∣ q.1 := fun hdvd ↦ hne'
        (((P.all_prime q.1 q.2).eq_one_or_self_of_dvd p.1 hdvd).resolve_left
          (P.all_prime p.1 p.2).ne_one).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
    · intro hp; exact absurd (Finset.mem_attach _ p) hp

@[simp] lemma smoothSetEquivPiNat_symm_factorization (P : FinsetPrimes) (e : P.primes → ℕ)
    (p : P.primes) : (((smoothSetEquivPiNat P).symm e).1 : ℕ).factorization p.1 = e p := by
  dsimp [smoothSetEquivPiNat]
  exact congrFun ((smoothSetEquivPiNat P).apply_symm_apply e) p

private lemma list_count_eq_card_fin (l : List ℕ) (p : ℕ) :
    l.count p = (Finset.univ.filter fun i : Fin l.length ↦ l[i] = p).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    dsimp only [List.length_cons]; rw [Fin.sum_univ_succ, add_comm]; simp only [beq_iff_eq]
    by_cases hxa : x = p <;> simp [hxa]

private lemma primePow_primeFactorsList_getElem {p : ℕ} (hp : p.Prime) (k : ℕ)
    (j : Fin ((primePowPNat p hp k : ℕ).primeFactorsList.length)) :
    (primePowPNat p hp k : ℕ).primeFactorsList[j] = p := by
  have hm : (primePowPNat p hp k : ℕ).primeFactorsList[j] ∈ List.replicate k p := by
    convert List.getElem_mem j.isLt; exact (hp.primeFactorsList_pow k).symm
  exact List.eq_of_mem_replicate hm

/-- Canonical product decomposition `m_* ≃o ∏_{p ∈ P} (p^{v_p(m)})_*` for `m ∈ P^*`. -/
noncomputable def natStarSmoothIsoOfMem (P : FinsetPrimes) (m : ℕ+)
    (hm : m ∈ smoothSet P) : NatStar m ≃o ∀ p : P.primes,
      NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) ((m : ℕ).factorization p.1)) :=
  let primeIdx (p : ℕ) : Finset (Fin (m : ℕ).primeFactorsList.length) :=
    Finset.univ.filter fun i ↦ (m : ℕ).primeFactorsList[i] = p
  let cardPrimeIdx (p : ℕ) : (primeIdx p).card = (m : ℕ).factorization p := by
    rw [← Nat.primeFactorsList_count_eq]; exact (list_count_eq_card_fin _ p).symm
  let primeIdxIso (p : ℕ) : Fin ((m : ℕ).factorization p) ≃o primeIdx p :=
    (primeIdx p).orderIsoOfFin (cardPrimeIdx p)
  let primePowIso {p : ℕ} (hp : p.Prime) (k : ℕ) :
      Fin ((primePowPNat p hp k : ℕ).primeFactorsList.length) ≃o Fin k :=
    Fin.castOrderIso (by
      change (p ^ k).primeFactorsList.length = k
      rw [hp.primeFactorsList_pow, List.length_replicate])
  let eIdx : Fin (m : ℕ).primeFactorsList.length ≃
      Σ p : P.primes, Fin ((primePowPNat p.1 (P.all_prime p.1 p.2)
        ((m : ℕ).factorization p.1) : ℕ).primeFactorsList.length) :=
    { toFun := fun i ↦
        let p : P.primes := ⟨(m : ℕ).primeFactorsList[i], hm _ (List.getElem_mem i.isLt)⟩
        ⟨p, (primePowIso (P.all_prime p.1 p.2) ((m : ℕ).factorization p.1)).symm
          ((primeIdxIso p.1).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)⟩
      invFun := fun ⟨p, j⟩ ↦
        (primeIdxIso p.1 (primePowIso (P.all_prime p.1 p.2) ((m : ℕ).factorization p.1) j)).1
      left_inv := fun i ↦ by
        dsimp only; rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      right_inv := fun ⟨⟨p_val, hp_mem⟩, j⟩ ↦ by
        let idx := primeIdxIso p_val
          (primePowIso (P.all_prime p_val hp_mem) ((m : ℕ).factorization p_val) j)
        have hi₀ : (m : ℕ).primeFactorsList[idx.1] = p_val := (Finset.mem_filter.mp idx.2).2
        refine Sigma.ext (Subtype.ext hi₀) ?_
        have hlen_eq : ((primePowPNat (m : ℕ).primeFactorsList[idx.1]
            (P.all_prime _ (hm _ (List.getElem_mem idx.1.isLt)))
            ((m : ℕ).factorization (m : ℕ).primeFactorsList[idx.1]) : ℕ).primeFactorsList.length) =
            ((primePowPNat p_val (P.all_prime p_val hp_mem)
              ((m : ℕ).factorization p_val) : ℕ).primeFactorsList.length) := by
          have hp_eq : primePowPNat (m : ℕ).primeFactorsList[idx.1]
              (P.all_prime _ (hm _ (List.getElem_mem idx.1.isLt)))
              ((m : ℕ).factorization (m : ℕ).primeFactorsList[idx.1]) =
              primePowPNat p_val (P.all_prime p_val hp_mem) ((m : ℕ).factorization p_val) :=
            PNat.coe_inj.mp (by change _ ^ _ = _ ^ _; rw [hi₀])
          rw [hp_eq]
        refine (Fin.heq_ext_iff hlen_eq).2 ?_
        have hval : ∀ (q : ℕ) (hq : q = p_val) (hmem' : idx.1 ∈ primeIdx q),
            ((primeIdxIso q).symm ⟨idx.1, hmem'⟩ : ℕ) = (j : ℕ) := by
          rintro q rfl hmem'
          have heq_sub : (⟨idx.1, hmem'⟩ : primeIdx q) = idx := Subtype.ext rfl
          rw [heq_sub]; dsimp only [idx]
          rw [OrderIso.symm_apply_apply]; rfl
        exact hval _ hi₀ _ }
  have hlen : ∀ i, Nat.primeCounting ((m : ℕ).primeFactorsList[i]) + 1 =
      Nat.primeCounting ((primePowPNat (eIdx i).1.1
        (P.all_prime (eIdx i).1.1 (eIdx i).1.2)
        ((m : ℕ).factorization (eIdx i).1.1) : ℕ).primeFactorsList[(eIdx i).2]) + 1 := by
    intro i
    rw [primePow_primeFactorsList_getElem (P.all_prime (eIdx i).1.1 (eIdx i).1.2)
      ((m : ℕ).factorization (eIdx i).1.1) (eIdx i).2]
    rfl
  (piFinOrderIsoOfEquiv eIdx hlen).trans
    { toEquiv := Equiv.piCurry (fun (p : P.primes) j ↦
        Fin (Nat.primeCounting ((primePowPNat p.1 (P.all_prime p.1 p.2)
          ((m : ℕ).factorization p.1) : ℕ).primeFactorsList[j]) + 1))
      map_rel_iff' := by intro _ _; simp only [Pi.le_def, Sigma.forall]; rfl }

private lemma natStarSmoothIsoOfMem_val (P : FinsetPrimes) (m : ℕ+) (hm : m ∈ smoothSet P)
    (v : NatStar m) (p : P.primes)
    (j : Fin ((primePowPNat p.1 (P.all_prime p.1 p.2)
      ((m : ℕ).factorization p.1) : ℕ).primeFactorsList.length)) :
    ((natStarSmoothIsoOfMem P m hm v p j) : ℕ) =
      (v (((Finset.univ.filter fun i : Fin (m : ℕ).primeFactorsList.length ↦
        (m : ℕ).primeFactorsList[i] = p.1).orderIsoOfFin
          (show (Finset.univ.filter fun i : Fin (m : ℕ).primeFactorsList.length ↦
            (m : ℕ).primeFactorsList[i] = p.1).card = (m : ℕ).factorization p.1 by
              rw [← Nat.primeFactorsList_count_eq]; exact (list_count_eq_card_fin _ p.1).symm))
        (Fin.cast (by change (p.1 ^ _).primeFactorsList.length = _
                      rw [(P.all_prime p.1 p.2).primeFactorsList_pow, List.length_replicate])
          j)).1 : ℕ) := rfl

/-- Equivalence `(∐ G).obj X ≃ Σ i : ι, (G i).obj X` for functors into `Type u`. -/
noncomputable def sigmaAppEquiv {ι : Type} (G : ι → Type u ⥤ Type u) (X : Type u) :
    (∐ G).obj X ≃ Σ i : ι, (G i).obj X :=
  (sigmaObjIso.{0, u} G X).toEquiv.trans (Types.coproductIso (fun i ↦ (G i).obj X)).toEquiv

private lemma sigmaAppEquiv_symm_apply {ι : Type} (G : ι → Type u ⥤ Type u) (X : Type u)
    (i : ι) (x : (G i).obj X) :
    (sigmaAppEquiv.{u} G X).symm ⟨i, x⟩ = (Sigma.ι G i).app X x :=
  (congrArg (sigmaObjIso.{0, u} G X).inv (ConcreteCategory.congr_hom
    (Types.coproductIso_mk_comp_inv _ i) x)).trans
    (ConcreteCategory.congr_hom (ι_comp_sigmaObjIso_inv.{0, u} G X i) x)

private lemma sigmaAppEquiv_ι {ι : Type} (G : ι → Type u ⥤ Type u) (X : Type u)
    (i : ι) (x : (G i).obj X) :
    sigmaAppEquiv.{u} G X ((Sigma.ι G i).app X x) = ⟨i, x⟩ :=
  (sigmaAppEquiv.{u} G X).apply_symm_apply ⟨i, x⟩ ▸
    congrArg (sigmaAppEquiv.{u} G X) (sigmaAppEquiv_symm_apply G X i x).symm

private lemma sigmaAppEquiv_naturality {ι : Type} (G : ι → Type u ⥤ Type u) {X Y : Type u}
    (f : X ⟶ Y) (w : (∐ G).obj X) :
    sigmaAppEquiv.{u} G Y ((∐ G).map f w) =
      ⟨(sigmaAppEquiv.{u} G X w).1, (G (sigmaAppEquiv.{u} G X w).1).map f
        (sigmaAppEquiv.{u} G X w).2⟩ := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (sigmaAppEquiv.{u} G X).symm.surjective w
  rw [sigmaAppEquiv_symm_apply, ← NatTrans.naturality_apply (Sigma.ι G i) f x,
    sigmaAppEquiv_ι, sigmaAppEquiv_ι]

/-- Projection from `∑_{n ∈ P^*} n_*^{[X]}` to the `p`-th Euler factor `∑_{k ∈ ℕ} p^{k[X]}_*`. -/
noncomputable def eulerProj (P : FinsetPrimes) (p : P.primes) :
    (∐ fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)) ⟶
      ∐ fun k : ℕ ↦ normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k)) :=
  Sigma.desc fun n : smoothSet P ↦
    (normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P n.1 n.2)).hom ≫
      (normExpPiIso.{u, 0} _).inv ≫ Pi.π _ p ≫
      Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
        (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k))) ((n.1 : ℕ).factorization p.1)

private lemma eqToIso_hom_comp_sigma_ι (F : ℕ → Type u ⥤ Type u) {i j : ℕ} (h : i = j) :
    (eqToIso (congrArg F h)).hom ≫ Sigma.ι F j = Sigma.ι F i := by
  subst h; simp

/-- Canonical isomorphism identifying `p^{e p}` and `p^{v_p(symm e)}` factors. -/
noncomputable def eulerFactorCast (P : FinsetPrimes) (e : P.primes → ℕ) (p : P.primes) :
    normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p))) ≅
      normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2)
        ((((smoothSetEquivPiNat P).symm e).1 : ℕ).factorization p.1))) :=
  eqToIso (congrArg (fun k ↦ normExpFunctor.{u, 0}
    (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k)))
    (smoothSetEquivPiNat_symm_factorization P e p).symm)

private lemma eulerFactorCast_comp_ι (P : FinsetPrimes) (e : P.primes → ℕ) (p : P.primes) :
    (eulerFactorCast.{u} P e p).hom ≫
      Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
        (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k)))
        ((((smoothSetEquivPiNat P).symm e).1 : ℕ).factorization p.1) =
      Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
        (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k))) (e p) := by
  dsimp only [eulerFactorCast]
  exact eqToIso_hom_comp_sigma_ι _ (smoothSetEquivPiNat_symm_factorization P e p).symm

/-- Tuple of prime-power normalized-exponential components for `eulerLiftElem`. -/
noncomputable def eulerLiftTuple (P : FinsetPrimes) (X : Type u) (e : P.primes → ℕ)
    (ψ : ∀ p : P.primes, (normExpFunctor.{u, 0}
      (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p)))).obj X) :
    (normExpFunctor.{u, 0} (∀ p : P.primes, NatStar (primePowPNat p.1 (P.all_prime p.1 p.2)
      ((((smoothSetEquivPiNat P).symm e).1 : ℕ).factorization p.1)))).obj X :=
  ⟨fun x p ↦ ((eulerFactorCast.{u} P e p).hom.app X (ψ p)).1 x, funext fun p ↦ by
    simpa [iSup_apply] using ((eulerFactorCast.{u} P e p).hom.app X (ψ p)).2⟩

/-- Element of `(∐_{m ∈ P^*} m_*^{[X]})(X)` assembled from prime-power components. -/
noncomputable def eulerLiftElem (P : FinsetPrimes) (X : Type u) (e : P.primes → ℕ)
    (ψ : ∀ p : P.primes, (normExpFunctor.{u, 0}
      (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p)))).obj X) :
    (∐ fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)).obj X :=
  let n : smoothSet P := (smoothSetEquivPiNat P).symm e
  (Sigma.ι (fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)) n).app X
    ((normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P n.1 n.2)).inv.app X
      (eulerLiftTuple.{u} P X e ψ))

private lemma eulerLiftElem_naturality (P : FinsetPrimes) {X Y : Type u} (f : X ⟶ Y)
    (e : P.primes → ℕ)
    (ψ : ∀ p : P.primes, (normExpFunctor.{u, 0}
      (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p)))).obj X) :
    eulerLiftElem.{u} P Y e (fun p ↦ (normExpFunctor.{u, 0}
      (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p)))).map f (ψ p)) =
      (∐ fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)).map f
        (eulerLiftElem.{u} P X e ψ) := by
  let n : smoothSet P := (smoothSetEquivPiNat P).symm e
  let ψY := fun p : P.primes ↦ (normExpFunctor.{u, 0}
    (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p)))).map f (ψ p)
  have h1 : eulerLiftTuple.{u} P Y e ψY =
      (normExpFunctor.{u, 0} (∀ p : P.primes, NatStar (primePowPNat p.1 (P.all_prime p.1 p.2)
        ((n.1 : ℕ).factorization p.1)))).map f (eulerLiftTuple.{u} P X e ψ) := by
    apply Subtype.ext; funext b; funext p
    rw [normExpFunctor_map_apply, iSup_apply]
    exact (congrArg (fun g : (normExpFunctor.{u, 0} _).obj Y ↦ g.1 b)
      (ConcreteCategory.congr_hom ((eulerFactorCast.{u} P e p).hom.naturality f) (ψ p))).trans
      (normExpFunctor_map_apply f ((eulerFactorCast.{u} P e p).hom.app X (ψ p)) b)
  have h2 := ConcreteCategory.congr_hom
    ((normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P n.1 n.2)).inv.naturality f)
    (eulerLiftTuple.{u} P X e ψ)
  have h3 := ConcreteCategory.congr_hom
    ((Sigma.ι (fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)) n).naturality f)
    ((normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P n.1 n.2)).inv.app X
      (eulerLiftTuple.{u} P X e ψ))
  dsimp only [eulerLiftElem]
  exact (congrArg ((Sigma.ι (fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)) n).app Y)
    ((congrArg ((normExpFunctorIsoOfOrderIso.{u, 0}
      (natStarSmoothIsoOfMem P n.1 n.2)).inv.app Y) h1).trans h2)).trans h3

private lemma eulerLiftElem_proj (P : FinsetPrimes) (X : Type u) (e : P.primes → ℕ)
    (ψ : ∀ p : P.primes, (normExpFunctor.{u, 0}
      (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) (e p)))).obj X) (p : P.primes) :
    (eulerProj.{u} P p).app X (eulerLiftElem.{u} P X e ψ) =
      (Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
        (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k))) (e p)).app X (ψ p) := by
  dsimp only [eulerLiftElem, eulerProj]
  rw [← types_comp_apply ((Sigma.ι (fun m : smoothSet P ↦
      normExpFunctor.{u, 0} (NatStar m.1)) ((smoothSetEquivPiNat P).symm e)).app X) _,
    ← NatTrans.comp_app, Sigma.ι_comp_desc]
  simp only [NatTrans.comp_app, types_comp_apply]
  have hpi : (Pi.π (fun j : P.primes ↦ normExpFunctor.{u, 0}
      (NatStar (primePowPNat j.1 (P.all_prime j.1 j.2)
        ((((smoothSetEquivPiNat P).symm e).1 : ℕ).factorization j.1)))) p).app X
      ((normExpPiIso.{u, 0} _).inv.app X
        ((normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P
          ((smoothSetEquivPiNat P).symm e).1 ((smoothSetEquivPiNat P).symm e).2)).hom.app X
          ((normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P
            ((smoothSetEquivPiNat P).symm e).1 ((smoothSetEquivPiNat P).symm e).2)).inv.app X
              (eulerLiftTuple.{u} P X e ψ)))) =
      (eulerFactorCast.{u} P e p).hom.app X (ψ p) := by
    apply Subtype.ext; funext x
    rw [normExpPiIso_inv_app_apply, ← types_comp_apply
      ((normExpFunctorIsoOfOrderIso.{u, 0} _).inv.app X) _, ← NatTrans.comp_app,
      Iso.inv_hom_id, NatTrans.id_app, types_id_apply]
    rfl
  rw [hpi, ← types_comp_apply ((eulerFactorCast.{u} P e p).hom.app X) _, ← NatTrans.comp_app,
    eulerFactorCast_comp_ι]

/-- Limit fan witnessing the finite Euler product factorization over `P : FinsetPrimes`. -/
noncomputable def eulerFactorFanIsLimit (P : FinsetPrimes) :
    IsLimit (Fan.mk (∐ fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1))
      (eulerProj.{u} P)) :=
  let Fp (p : P.primes) (k : ℕ) :=
    normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k))
  Fan.IsLimit.mk (Fan.mk _ (eulerProj.{u} P))
    (fun s ↦
      { app X := ↾fun z ↦
          eulerLiftElem.{u} P X
            (fun p ↦ (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).1)
            (fun p ↦ (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).2)
        naturality {X Y} f := by
          apply ConcreteCategory.hom_ext; intro z
          have hpr (p : P.primes) : sigmaAppEquiv.{u} (Fp p) Y ((s.proj p).app Y (s.pt.map f z)) =
              ⟨(sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).1,
               (Fp p (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).1).map f
                 (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).2⟩ := by
            rw [NatTrans.naturality_apply (s.proj p) f z]
            exact sigmaAppEquiv_naturality (Fp p) f ((s.proj p).app X z)
          let e : P.primes → ℕ := fun p ↦ (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).1
          let ψX : ∀ p : P.primes, (Fp p (e p)).obj X :=
            fun p ↦ (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).2
          have heY : (fun p ↦ (sigmaAppEquiv.{u} (Fp p) Y
              ((s.proj p).app Y (s.pt.map f z))).1) = e :=
            funext fun p ↦ congrArg Sigma.fst (hpr p)
          have hψY : ∀ (e' : P.primes → ℕ) (he' : e' = e)
              (ψ' : ∀ p : P.primes, (Fp p (e' p)).obj Y)
              (hψ' : ∀ p : P.primes, ψ' p ≍ (Fp p (e p)).map f (ψX p)),
              eulerLiftElem.{u} P Y e' ψ' =
                eulerLiftElem.{u} P Y e (fun p ↦ (Fp p (e p)).map f (ψX p)) := by
            rintro _ rfl ψ' hψ'; congr 1; exact funext fun p ↦ eq_of_heq (hψ' p)
          change eulerLiftElem.{u} P Y
              (fun p ↦ (sigmaAppEquiv.{u} (Fp p) Y ((s.proj p).app Y (s.pt.map f z))).1)
              (fun p ↦ (sigmaAppEquiv.{u} (Fp p) Y ((s.proj p).app Y (s.pt.map f z))).2) =
            (∐ fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)).map f
              (eulerLiftElem.{u} P X e ψX)
          rw [hψY _ heY _ (fun p ↦ (Sigma.ext_iff.mp (hpr p)).2)]
          exact eulerLiftElem_naturality.{u} P f e ψX })
    (fun s p ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro z
      change (eulerProj.{u} P p).app X (eulerLiftElem.{u} P X _ _) = (s.proj p).app X z
      rw [eulerLiftElem_proj, ← sigmaAppEquiv_symm_apply, Equiv.symm_apply_apply])
    (fun s m hm ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro z
      obtain ⟨⟨n₀, φ₀⟩, hm₀⟩ :=
        (sigmaAppEquiv.{u}
          (fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)) X).symm.surjective
          (m.app X z)
      rw [sigmaAppEquiv_symm_apply] at hm₀
      have hproj (p : P.primes) : sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z) =
          ⟨(n₀.1 : ℕ).factorization p.1,
           (Pi.π (fun j : P.primes ↦ normExpFunctor.{u, 0}
             (NatStar (primePowPNat j.1 (P.all_prime j.1 j.2)
               ((n₀.1 : ℕ).factorization j.1)))) p).app X
             ((normExpPiIso.{u, 0} _).inv.app X
               ((normExpFunctorIsoOfOrderIso.{u, 0}
                 (natStarSmoothIsoOfMem P n₀.1 n₀.2)).hom.app X φ₀))⟩ := by
        have hmp : (eulerProj.{u} P p).app X (m.app X z) = (s.proj p).app X z :=
          ConcreteCategory.congr_hom (congr_app (hm p) X) z
        rw [← hmp, ← hm₀]
        dsimp only [eulerProj]
        rw [← types_comp_apply
          ((Sigma.ι (fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)) n₀).app X) _,
          ← NatTrans.comp_app, Sigma.ι_comp_desc]
        simp only [NatTrans.comp_app, types_comp_apply]
        exact sigmaAppEquiv_ι (Fp p) X _ _
      have he0 : (fun p ↦ (sigmaAppEquiv.{u} (Fp p) X ((s.proj p).app X z)).1) =
          smoothSetEquivPiNat P n₀ := funext fun p ↦ congrArg Sigma.fst (hproj p)
      have hlift : ∀ (e' : P.primes → ℕ) (he' : e' = smoothSetEquivPiNat P n₀)
          (ψ' : ∀ p : P.primes, (Fp p (e' p)).obj X)
          (hψ' : ∀ p : P.primes, ψ' p ≍
            (Pi.π (fun j : P.primes ↦ normExpFunctor.{u, 0}
              (NatStar (primePowPNat j.1 (P.all_prime j.1 j.2)
                ((n₀.1 : ℕ).factorization j.1)))) p).app X
              ((normExpPiIso.{u, 0} _).inv.app X
                ((normExpFunctorIsoOfOrderIso.{u, 0}
                  (natStarSmoothIsoOfMem P n₀.1 n₀.2)).hom.app X φ₀))),
          eulerLiftElem.{u} P X e' ψ' =
            (Sigma.ι (fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)) n₀).app X φ₀ := by
        rintro _ rfl ψ' hψ'
        dsimp only [eulerLiftElem]
        have hn0 : (smoothSetEquivPiNat P).symm (smoothSetEquivPiNat P n₀) = n₀ :=
          (smoothSetEquivPiNat P).symm_apply_apply n₀
        have hcast : ∀ (n : smoothSet P) (hn : n = n₀)
            (Φ : (normExpFunctor.{u, 0} (∀ p : P.primes, NatStar (primePowPNat p.1
              (P.all_prime p.1 p.2) ((n.1 : ℕ).factorization p.1)))).obj X)
            (hΦ : ∀ x p, (Φ.1 x p : NatStar (primePowPNat p.1 (P.all_prime p.1 p.2)
              ((n.1 : ℕ).factorization p.1))) ≍
              ((normExpFunctorIsoOfOrderIso.{u, 0}
                (natStarSmoothIsoOfMem P n₀.1 n₀.2)).hom.app X φ₀).1 x p),
            (Sigma.ι (fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)) n).app X
              ((normExpFunctorIsoOfOrderIso.{u, 0} (natStarSmoothIsoOfMem P n.1 n.2)).inv.app X Φ) =
              (Sigma.ι (fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)) n₀).app X
                φ₀ := by
          rintro n rfl Φ hΦ
          congr 1
          have hid : (normExpFunctorIsoOfOrderIso.{u, 0}
              (natStarSmoothIsoOfMem P n.1 n.2)).inv.app X
              ((normExpFunctorIsoOfOrderIso.{u, 0}
                (natStarSmoothIsoOfMem P n.1 n.2)).hom.app X φ₀) = φ₀ :=
            ConcreteCategory.congr_hom (congr_app
              (normExpFunctorIsoOfOrderIso.{u, 0}
                (natStarSmoothIsoOfMem P n.1 n.2)).hom_inv_id X) φ₀
          rw [← hid]
          congr 1; exact Subtype.ext (funext fun x ↦ funext fun p ↦ eq_of_heq (hΦ x p))
        refine hcast _ hn0 _ fun x p ↦ ?_
        have he1 : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (w : (Fp p k₁).obj X),
            (eqToIso (congrArg (Fp p) hk)).hom.app X w ≍ w := by
          rintro k _ rfl w; simp
        have hpair := (he1 _ _
          (smoothSetEquivPiNat_symm_factorization P (smoothSetEquivPiNat P n₀) p).symm
          (ψ' p)).trans (hψ' p)
        have hp' : ((eulerFactorCast.{u} P (smoothSetEquivPiNat P n₀) p).hom.app X (ψ' p)).1 x ≍
            ((Pi.π (fun j : P.primes ↦ normExpFunctor.{u, 0}
              (NatStar (primePowPNat j.1 (P.all_prime j.1 j.2)
                ((n₀.1 : ℕ).factorization j.1)))) p).app X
              ((normExpPiIso.{u, 0} _).inv.app X
                ((normExpFunctorIsoOfOrderIso.{u, 0}
                  (natStarSmoothIsoOfMem P n₀.1 n₀.2)).hom.app X φ₀))).1 x := by
          have hsub : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (u : (Fp p k₁).obj X) (v : (Fp p k₂).obj X),
              u ≍ v → u.1 x ≍ v.1 x := by
            rintro k _ rfl u v huv; cases eq_of_heq huv; rfl
          exact hsub
            (smoothSetEquivPiNat_symm_factorization P (smoothSetEquivPiNat P n₀) p) _ _ hpair
        simpa [eulerLiftTuple, normExpPiIso_inv_app_apply] using hp'
      rw [← hm₀]
      exact (hlift _ he0 _ (fun p ↦ (Sigma.ext_iff.mp (hproj p)).2)).symm)

/-- Finite Euler product factorization for a finite set of primes `P` (`Prop-Euler`(1)). -/
noncomputable def eulerProductFactorIso (P : FinsetPrimes) :
    (∐ fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)) ≅
      ∏ᶜ fun p : P.primes ↦ ∐ fun k : ℕ ↦
        normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k)) :=
  (eulerFactorFanIsLimit.{u} P).conePointUniqueUpToIso (limit.isLimit _)

/-- Diagram `P ↦ ∑_{n ∈ P^*} n_*^{[X]}` over finite sets of primes `P`. -/
noncomputable def smoothZetaDiagram : FinsetPrimes ⥤ (Type u ⥤ Type u) where
  obj P := ∐ fun n : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar n.1)
  map {P Q} h := Sigma.desc fun n : smoothSet P ↦
    Sigma.ι (fun m : smoothSet Q ↦ normExpFunctor.{u, 0} (NatStar m.1))
      ⟨n.1, smoothSet.mono (leOfHom h) n.2⟩
  map_id P := Sigma.hom_ext _ _ fun n ↦ by simp
  map_comp {P Q R} h₁ h₂ := Sigma.hom_ext _ _ fun n ↦ by simp

private noncomputable def zeroPrimePowTerminalIso {p : ℕ} (hp : p.Prime) :
    normExpFunctor.{u, 0} (NatStar (primePowPNat p hp 0)) ≅
      normExpFunctor.{u, 0} (Fin 1) :=
  normExpFunctorIsoOfOrderIso.{u, 0} (by
    have h1 : primePowPNat p hp 0 = 1 := PNat.coe_inj.mp (pow_zero p)
    exact h1 ▸ natStarOneIso)

private lemma subsingleton_normExp_zeroPrimePow {p : ℕ} (hp : p.Prime) (X : Type u) :
    Subsingleton ((normExpFunctor.{u, 0} (NatStar (primePowPNat p hp 0))).obj X) :=
  ⟨fun _ _ ↦ ((zeroPrimePowTerminalIso.{u} hp).app X).toEquiv.injective
    (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩

/-- Constant natural transformation into the trivial `p^0` normalized exponential. -/
noncomputable def zeroPrimePowConst {F : Type u ⥤ Type u} {p : ℕ} (hp : p.Prime) :
    F ⟶ normExpFunctor.{u, 0} (NatStar (primePowPNat p hp 0)) where
  app X := ↾fun _ ↦ (⟨fun _ ↦ ⊤, by
    have h1 : primePowPNat p hp 0 = 1 := PNat.coe_inj.mp (pow_zero p)
    have hsub : Subsingleton (NatStar (primePowPNat p hp 0)) :=
      (h1 ▸ natStarOneIso).toEquiv.subsingleton
    exact @Subsingleton.elim _ hsub _ _⟩ :
    { f : X → NatStar (primePowPNat p hp 0) // iSup f = ⊤ })
  naturality {_ Y} _ := by
    apply ConcreteCategory.hom_ext; intro _
    have hsub := subsingleton_normExp_zeroPrimePow.{u} hp Y
    exact @Subsingleton.elim _ hsub _ _

/-- Diagram `P ↦ ∏_{p ∈ P} ∑_{k ∈ ℕ} p^{k[X]}_*` over finite sets of primes `P`. -/
noncomputable def eulerProductDiagram : FinsetPrimes ⥤ (Type u ⥤ Type u) where
  obj P := ∏ᶜ fun p : P.primes ↦ ∐ fun k : ℕ ↦
    normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k))
  map {P Q} h := Pi.lift fun q : Q.primes ↦
    if hq : q.1 ∈ P.primes then
      Pi.π (fun p : P.primes ↦ ∐ fun k : ℕ ↦
        normExpFunctor.{u, 0} (NatStar (primePowPNat p.1 (P.all_prime p.1 p.2) k))) ⟨q.1, hq⟩
    else zeroPrimePowConst.{u} (Q.all_prime q.1 q.2) ≫
      Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
        (NatStar (primePowPNat q.1 (Q.all_prime q.1 q.2) k))) 0
  map_id P := limit.hom_ext fun j ↦ by
    rcases j with ⟨p⟩
    change (Pi.lift _ ≫ Pi.π _ p) = 𝟙 _ ≫ Pi.π _ p
    simp
  map_comp {P Q R} h₁ h₂ := limit.hom_ext fun j ↦ by
    rcases j with ⟨r⟩
    change (Pi.lift _ ≫ Pi.π _ r) = (Pi.lift _ ≫ Pi.lift _) ≫ Pi.π _ r
    by_cases hrP : r.1 ∈ P.primes
    · have hrQ : r.1 ∈ Q.primes := leOfHom h₁ hrP
      simp [hrP, hrQ]
    · by_cases hrQ : r.1 ∈ Q.primes
      · simp [hrP, hrQ]
      · simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, hrP, hrQ, ↓reduceDIte]
        rw [← Category.assoc]
        rfl

/-- Natural isomorphism between `smoothZetaDiagram` and `eulerProductDiagram`
(`Prop-Euler`(1)). -/
noncomputable def smoothZetaDiagramIsoEulerProductDiagram :
    smoothZetaDiagram.{u} ≅ eulerProductDiagram.{u} :=
  NatIso.ofComponents
    (fun P ↦ show smoothZetaDiagram.{u}.obj P ≅ eulerProductDiagram.{u}.obj P from
      eulerProductFactorIso.{u} P)
    fun {P Q} h ↦ by
      apply limit.hom_ext; intro j; rcases j with ⟨q⟩; apply Sigma.hom_ext; intro n
      change (Sigma.ι _ n ≫ smoothZetaDiagram.{u}.map h ≫ (eulerProductFactorIso.{u} Q).hom) ≫
          Pi.π _ q =
        (Sigma.ι _ n ≫ (eulerProductFactorIso.{u} P).hom ≫ eulerProductDiagram.{u}.map h) ≫
          Pi.π _ q
      dsimp only [smoothZetaDiagram, eulerProductDiagram, eulerProductFactorIso, Pi.π]
      simp only [Category.assoc]
      change _ ≫ _ ≫ ((eulerFactorFanIsLimit.{u} Q).conePointUniqueUpToIso (limit.isLimit _)).hom ≫
        (limit.cone _).π.app ⟨q⟩ = _
      rw [IsLimit.conePointUniqueUpToIso_hom_comp
        (eulerFactorFanIsLimit.{u} Q) (limit.isLimit _) ⟨q⟩]
      dsimp only [Fan.mk, Fan.proj]
      simp only [Sigma.ι_comp_desc_assoc, eulerProj, limit.lift_π, Discrete.natTrans_app]
      dsimp only [Fan.mk, Fan.proj]
      by_cases hq : q.1 ∈ P.primes
      · simp only [Sigma.ι_comp_desc, Discrete.natTrans_app, hq, ↓reduceDIte]
        change _ = _ ≫
          ((eulerFactorFanIsLimit.{u} P).conePointUniqueUpToIso (limit.isLimit _)).hom ≫
          (limit.cone _).π.app ⟨⟨q.1, hq⟩⟩
        rw [IsLimit.conePointUniqueUpToIso_hom_comp (eulerFactorFanIsLimit.{u} P)
          (limit.isLimit _) ⟨⟨q.1, hq⟩⟩]
        dsimp only [eulerProj, Fan.mk, Fan.proj]
        simp only [Discrete.natTrans_app]
        rw [Sigma.ι_comp_desc]
        apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro φ
        simp only [NatTrans.comp_app, types_comp_apply]
        congr 1; apply Subtype.ext; funext x
        rw [normExpPiIso_inv_app_apply, normExpPiIso_inv_app_apply,
          normExpFunctorIsoOfOrderIso_hom_app_apply, normExpFunctorIsoOfOrderIso_hom_app_apply]
        funext j; apply Fin.ext
        rw [natStarSmoothIsoOfMem_val, natStarSmoothIsoOfMem_val]
      · simp only [Sigma.ι_comp_desc, Discrete.natTrans_app, hq, ↓reduceDIte]
        have hk0 : (n.1 : ℕ).factorization q.1 = 0 :=
          Finsupp.notMem_support_iff.mp fun hmem ↦ hq (n.2 q.1
            ((Nat.mem_primeFactorsList n.1.ne_zero).mpr ⟨Nat.prime_of_mem_primeFactors hmem,
              Nat.dvd_of_mem_primeFactors hmem⟩))
        apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro φ
        let e0 : normExpFunctor.{u, 0} (NatStar (primePowPNat q.1 (Q.all_prime q.1 q.2)
            ((n.1 : ℕ).factorization q.1))) ≅
            normExpFunctor.{u, 0} (NatStar (primePowPNat q.1 (Q.all_prime q.1 q.2) 0)) :=
          eqToIso (congrArg (fun k ↦ normExpFunctor.{u, 0}
            (NatStar (primePowPNat q.1 (Q.all_prime q.1 q.2) k))) hk0)
        have hcomm : e0.hom ≫ Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
            (NatStar (primePowPNat q.1 (Q.all_prime q.1 q.2) k))) 0 =
            Sigma.ι (fun k : ℕ ↦ normExpFunctor.{u, 0}
              (NatStar (primePowPNat q.1 (Q.all_prime q.1 q.2) k)))
              ((n.1 : ℕ).factorization q.1) := by
          dsimp only [e0]; exact eqToIso_hom_comp_sigma_ι _ hk0
        simp only [NatTrans.comp_app, types_comp_apply]
        rw [← hcomm, NatTrans.comp_app, types_comp_apply]
        congr 1
        have hsub := subsingleton_normExp_zeroPrimePow.{u} (Q.all_prime q.1 q.2) X
        exact @Subsingleton.elim _ hsub _ _

/-- Universal cocone over `smoothZetaDiagram` with vertex `∐ n : ℕ+, n_*^{[X]}`. -/
noncomputable def smoothZetaCocone : Cocone smoothZetaDiagram.{u} where
  pt := ∐ fun n : ℕ+ ↦ normExpFunctor.{u, 0} (NatStar n)
  ι :=
    { app P := Sigma.desc fun n : smoothSet P ↦
        Sigma.ι (fun k : ℕ+ ↦ normExpFunctor.{u, 0} (NatStar k)) n.1
      naturality {P Q} h := Sigma.hom_ext _ _ fun n ↦ by
        simp [smoothZetaDiagram] }

/-- Colimit cocone witnessing `zetaFunctor` as the colimit of `smoothZetaDiagram`. -/
noncomputable def isColimitSmoothZetaCocone : IsColimit smoothZetaCocone.{u} where
  desc s := Sigma.desc fun n : ℕ+ ↦
    Sigma.ι (fun m : smoothSet (primeSupport n) ↦ normExpFunctor.{u, 0} (NatStar m.1))
      ⟨n, mem_smoothSet_primeSupport n⟩ ≫ s.ι.app (primeSupport n)
  fac s P := Sigma.hom_ext _ _ fun n ↦ by
    dsimp only [smoothZetaCocone, Functor.const_obj_obj]
    change (Sigma.ι (fun m : smoothSet P ↦ normExpFunctor.{u, 0} (NatStar m.1)) n ≫
      Sigma.desc fun m : smoothSet P ↦
        Sigma.ι (fun k : ℕ+ ↦ normExpFunctor.{u, 0} (NatStar k)) m.1) ≫
      (Sigma.desc fun k : ℕ+ ↦
        Sigma.ι (fun m : smoothSet (primeSupport k) ↦ normExpFunctor.{u, 0} (NatStar m.1))
          ⟨k, mem_smoothSet_primeSupport k⟩ ≫ s.ι.app (primeSupport k)) = _
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc,
      ← s.w (homOfLE (primeSupport_le_of_mem_smoothSet n.2))]
    dsimp only [smoothZetaDiagram]
    rw [← Category.assoc, Sigma.ι_comp_desc]
  uniq s m hm := Sigma.hom_ext _ _ fun n ↦ by
    change Sigma.ι (fun k : ℕ+ ↦ normExpFunctor.{u, 0} (NatStar k)) n ≫ m = _
    rw [Sigma.ι_comp_desc]
    have hmn := hm (primeSupport n)
    dsimp only [smoothZetaCocone, smoothZetaDiagram, Functor.const_obj_obj] at hmn
    have hmn' := Sigma.ι (fun m : smoothSet (primeSupport n) ↦
      normExpFunctor.{u, 0} (NatStar m.1)) ⟨n, mem_smoothSet_primeSupport n⟩ ≫= hmn
    change (Sigma.ι (fun m : smoothSet (primeSupport n) ↦
      normExpFunctor.{u, 0} (NatStar m.1)) ⟨n, mem_smoothSet_primeSupport n⟩ ≫
        Sigma.desc fun n₁ : smoothSet (primeSupport n) ↦
          Sigma.ι (fun k : ℕ+ ↦ normExpFunctor.{u, 0} (NatStar k)) n₁.1) ≫ m = _ at hmn'
    rw [Sigma.ι_comp_desc] at hmn'
    exact hmn'

/-- `zetaFunctor` is the colimit of `smoothZetaDiagram` over all finite sets of primes. -/
noncomputable def zetaFunctorIsoColimitSmooth :
    zetaFunctor.{u} ≅ colimit smoothZetaDiagram.{u} :=
  NatIso.ofComponents (fun X ↦
    ({ toFun := fun ⟨n, _, φ⟩ ↦ ⟨n, φ⟩
       invFun := fun ⟨n, φ⟩ ↦ ⟨n, PUnit.unit, φ⟩
       left_inv := fun ⟨_, ⟨⟩, _⟩ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      zetaFunctor.{u}.obj X ≃ (dirichletFunctor.{u, 0, 0} (fun n : ℕ+ ↦ NatStar n)).obj X).toIso)
    (fun _ ↦ rfl) ≪≫
    dirichletFunctorIsoSigma.{u, 0} (fun n : ℕ+ ↦ NatStar n) ≪≫
    (isColimitSmoothZetaCocone.{u}.coconePointUniqueUpToIso (colimit.isColimit _))

/-- Euler product formula for the zeta functor (`Prop-Euler`(2)):
`Z(X) ≅ colim_P ∏_{p ∈ P} ∑_{k ∈ ℕ} p^{k[X]}_*`. -/
noncomputable def zetaFunctorEulerColimitIso :
    zetaFunctor.{u} ≅ colimit eulerProductDiagram.{u} :=
  zetaFunctorIsoColimitSmooth.{u} ≪≫
    HasColimit.isoOfNatIso smoothZetaDiagramIsoEulerProductDiagram

/-- The finite set of primes `p ≤ p_n` (where `p_n = Nat.nth Nat.Prime n`). -/
noncomputable def initialSegmentPrimes (n : ℕ) : FinsetPrimes where
  primes := (Finset.range (Nat.nth Nat.Prime n + 1)).filter Nat.Prime
  all_prime _ hp := (Finset.mem_filter.mp hp).2

lemma monotone_initialSegmentPrimes : Monotone initialSegmentPrimes := by
  intro m n hmn p hp
  simp only [initialSegmentPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
  exact ⟨hp.1.trans (Nat.nth_monotone Nat.infinite_setOfPred_prime hmn), hp.2⟩

/-- The chain `n ↦ {p ≤ p_n | p.Prime}` from `ℕ` into `FinsetPrimes`. -/
noncomputable def primeInitialSegmentFunctor : ℕ ⥤ FinsetPrimes :=
  monotone_initialSegmentPrimes.functor

/-- The initial segments `{p ≤ p_n}` are final in `FinsetPrimes` (`Rem-Euler`). -/
instance instFinalPrimeInitialSegmentFunctor : Functor.Final primeInitialSegmentFunctor := by
  refine Functor.final_of_exists_of_isFiltered primeInitialSegmentFunctor
    (fun P ↦ ⟨P.primes.sup id, ⟨homOfLE fun p hp ↦ ?_⟩⟩)
    (fun s s' ↦ ⟨_, 𝟙 _, by rw [Subsingleton.elim s s']⟩)
  simp only [primeInitialSegmentFunctor, Monotone.functor_obj, initialSegmentPrimes,
    Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hle : p ≤ P.primes.sup id := Finset.le_sup (f := id) hp
  exact ⟨hle.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _), P.all_prime p hp⟩

/-- Sequential Euler product over initial segments of primes (`Rem-Euler`):
`Z(X) ≅ colim_n ∏_{p ≤ p_n} ∑_{k ∈ ℕ} p^{k[X]}_*`. -/
noncomputable def zetaFunctorEulerInitialSegmentColimitIso :
    zetaFunctor.{u} ≅ colimit (primeInitialSegmentFunctor ⋙ eulerProductDiagram.{u}) :=
  zetaFunctorEulerColimitIso.{u} ≪≫
    (Functor.Final.colimitIso primeInitialSegmentFunctor eulerProductDiagram.{u}).symm

end ZetaAndEuler

end Papers.arxiv_2407_21129
