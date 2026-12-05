module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Filter
public import Papers.arxiv_2408_04757.MonadicMVAlgebra

/-!
# Maximal MV-Filters and Finite-Domain Functional Monadic MV-Algebras

Re-exports the canonical deductive MV-filter API `MVAlgebra.Filter` from
`PaperLib.Algebra.MVAlgebra.Filter` together with the bundled maximal-filter space `MaxMVFilter`
and develops finite-domain functional monadic MV-algebras `⟨V^X, ∃_∨, ∀_∧⟩` over arbitrary
MV-chains used throughout Sections 2.4 and 3 of Castaño, Díaz Varela, and Savoy
(`arXiv:2408.04757v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.MaxMVFilter`: bundled maximal-filter space
  `{M : MVAlgebra.Filter A // M.IsMaximal}`.
- `Papers.arxiv_2408_04757.MonadicMVAlgebra.ext_inst`: extensionality for `MonadicMVAlgebra`
  instances sharing an underlying `MVAlgebra` carrier.
- `FunctionalMMV.exists_mem_eq_finset_sup_of_isMVChain`,
  `FunctionalMMV.exists_mem_eq_finset_inf_of_isMVChain`, `FunctionalMMV.ofFintypeMVChain`,
  `FunctionalMMV.ofUnitInterval`, `FunctionalMMV.ofFintypeMVChain_unitInterval_eq`: attained finite
  suprema and infima over MV-chains, the `⟨V^X, ∃_∨, ∀_∧⟩` and transparent `[0, 1]_Ł^X` monadic
  MV-algebra structures, and their equality on finite domains.

## Source correspondence

- Deductive MV-filters, prime and maximal MV-filters, and filter quotients `A / P` (`main.tex`
  lines 338–383 and 560–621, `arXiv:2408.04757v1`): `MVAlgebra.Filter`, `MaxMVFilter`.
- Finite-domain functional monadic MV-algebras `⟨V^X, ∃_∨, ∀_∧⟩` over MV-chains (`main.tex` lines
  115–119,  lines 374–383, and
   lines
  618–621): `FunctionalMMV.ofFintypeMVChain`, `FunctionalMMV.mExists_ofFintypeMVChain_apply`,
  `FunctionalMMV.mForall_ofFintypeMVChain_apply`, `FunctionalMMV.ofUnitInterval`,
  `FunctionalMMV.ofFintypeMVChain_unitInterval_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra

/-! ### Section 1: Bundled Maximal Deductive MV-Filters -/

/-- Bundled type of maximal deductive filters of an MV-algebra `A`. -/
abbrev MaxMVFilter (A : Type*) [MVAlgebra A] : Type _ :=
  {M : MVAlgebra.Filter A // M.IsMaximal}

/-! ### Section 2: Finite-Domain Functional Monadic MV-Algebras over Arbitrary MV-Chains -/

/-- Extensionality for `MonadicMVAlgebra` instances on the same carrier `A`. -/
theorem MonadicMVAlgebra.ext_inst {A : Type*} {M₁ M₂ : MonadicMVAlgebra A}
    (hMV : M₁.toMVAlgebra = M₂.toMVAlgebra)
    (hE : @mExists A M₁ = @mExists A M₂)
    (hA : @mForall A M₁ = @mForall A M₂) : M₁ = M₂ := by
  cases M₁
  cases M₂
  dsimp only at hMV hE hA
  subst hMV hE hA
  rfl

namespace FunctionalMMV

/-- Every nonempty finite supremum in an MV-chain `V` is attained at an element of the finset. -/
theorem exists_mem_eq_finset_sup_of_isMVChain {α V : Type*} [MVAlgebra V]
    (hV : IsMVChain V) {s : Finset α} (hs : s.Nonempty) (g : α → V) :
    ∃ a ∈ s, ofAsResiduatedLattice (s.sup fun y ↦ toAsResiduatedLattice (g y)) = g a ∧
      ∀ b ∈ s, mvLe (g b) (g a) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, by simp, fun b hb ↦ by
      rw [Finset.mem_singleton.mp hb]; exact mvLe_refl _⟩
  | cons a t hat _ ih =>
    obtain ⟨m, hm, hsup, hle⟩ := ih
    have hstep : ofAsResiduatedLattice
        ((Finset.cons a t hat).sup fun y ↦ toAsResiduatedLattice (g y)) = mvSup (g a) (g m) := by
      rw [Finset.sup_cons, ofAsResiduatedLattice_sup, ofAsResiduatedLattice_toAsResiduatedLattice,
        hsup]
    rcases (isMVChain_iff.mp hV).2 (g a) (g m) with ham | hma
    · exact ⟨m, Finset.mem_cons_of_mem hm, hstep.trans (mvSup_eq_right_of_mvLe ham),
        fun b hb ↦ (Finset.mem_cons.mp hb).elim (fun h ↦ h ▸ ham) (hle b)⟩
    · exact ⟨a, Finset.mem_cons_self a t,
        hstep.trans (mvSup_comm (g a) (g m) ▸ mvSup_eq_right_of_mvLe hma),
        fun b hb ↦ (Finset.mem_cons.mp hb).elim (fun h ↦ h ▸ mvLe_refl _)
          fun hbt ↦ mvLe_trans (hle b hbt) hma⟩

/-- Every nonempty finite infimum in an MV-chain `V` is attained at an element of the finset. -/
theorem exists_mem_eq_finset_inf_of_isMVChain {α V : Type*} [MVAlgebra V]
    (hV : IsMVChain V) {s : Finset α} (hs : s.Nonempty) (g : α → V) :
    ∃ a ∈ s, ofAsResiduatedLattice (s.inf fun y ↦ toAsResiduatedLattice (g y)) = g a ∧
      ∀ b ∈ s, mvLe (g a) (g b) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, by simp, fun b hb ↦ by
      rw [Finset.mem_singleton.mp hb]; exact mvLe_refl _⟩
  | cons a t hat _ ih =>
    obtain ⟨m, hm, hinf, hle⟩ := ih
    have hstep : ofAsResiduatedLattice
        ((Finset.cons a t hat).inf fun y ↦ toAsResiduatedLattice (g y)) = mvInf (g a) (g m) := by
      rw [Finset.inf_cons, ofAsResiduatedLattice_inf, ofAsResiduatedLattice_toAsResiduatedLattice,
        hinf]
    have hinf_eq {u v : V} (huv : mvLe u v) : mvInf u v = u :=
      mvLe_antisymm (mvInf_le_left u v) (le_mvInf (mvLe_refl u) huv)
    rcases (isMVChain_iff.mp hV).2 (g a) (g m) with ham | hma
    · exact ⟨a, Finset.mem_cons_self a t, hstep.trans (hinf_eq ham),
        fun b hb ↦ (Finset.mem_cons.mp hb).elim (fun h ↦ h ▸ mvLe_refl _)
          fun hbt ↦ mvLe_trans ham (hle b hbt)⟩
    · exact ⟨m, Finset.mem_cons_of_mem hm, hstep.trans (mvInf_comm (g a) (g m) ▸ hinf_eq hma),
        fun b hb ↦ (Finset.mem_cons.mp hb).elim (fun h ↦ h ▸ hma) (hle b)⟩

private noncomputable abbrev fSup {X V : Type*} [Fintype X] [MVAlgebra V]
    (f : FunctionalMMV X V) : FunctionalMMV X V :=
  ⟨fun _ ↦ ofAsResiduatedLattice (Finset.univ.sup fun y : X ↦ toAsResiduatedLattice (f y))⟩

private noncomputable abbrev fInf {X V : Type*} [Fintype X] [MVAlgebra V]
    (f : FunctionalMMV X V) : FunctionalMMV X V :=
  ⟨fun _ ↦ ofAsResiduatedLattice (Finset.univ.inf fun y : X ↦ toAsResiduatedLattice (f y))⟩

private theorem ofFintypeMVChain_m1 {X V : Type*} [Fintype X] [MVAlgebra V]
    (f : FunctionalMMV X V) : mvImp (fInf f) f = mvOne := ext fun x ↦ by
  rw [mvImp_apply, mvOne_apply, ← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff]
  change toAsResiduatedLattice (ofAsResiduatedLattice _) ≤ _
  rw [toAsResiduatedLattice_ofAsResiduatedLattice]; exact Finset.inf_le (Finset.mem_univ x)

private theorem ofFintypeMVChain_m2 {X V : Type*} [Fintype X] [MVAlgebra V] (hV : IsMVChain V)
    (f g : FunctionalMMV X V) : fInf (mvImp f (fInf g)) = mvImp (fSup f) (fInf g) := ext fun x ↦ by
  let c : V := ofAsResiduatedLattice (Finset.univ.inf fun y : X ↦ toAsResiduatedLattice (g y))
  obtain ⟨z₀, hz₀, hsup, hle⟩ := exists_mem_eq_finset_sup_of_isMVChain hV ⟨x, Finset.mem_univ x⟩ f
  change ofAsResiduatedLattice (Finset.univ.inf fun z ↦ toAsResiduatedLattice (mvImp (f z) c)) =
    mvImp (ofAsResiduatedLattice (Finset.univ.sup fun z ↦ toAsResiduatedLattice (f z))) c
  rw [hsup, ← toAsResiduatedLattice.injective.eq_iff, toAsResiduatedLattice_ofAsResiduatedLattice]
  exact le_antisymm (Finset.inf_le hz₀) (Finset.le_inf fun z hz ↦ toAsResiduatedLattice_le_iff.mpr
    (mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr (hle z hz)) (mvLe_refl c)))

private theorem ofFintypeMVChain_m3 {X V : Type*} [Fintype X] [MVAlgebra V] (hV : IsMVChain V)
    (f g : FunctionalMMV X V) : fInf (mvImp (fInf f) g) = mvImp (fInf f) (fInf g) := ext fun x ↦ by
  let c : V := ofAsResiduatedLattice (Finset.univ.inf fun y : X ↦ toAsResiduatedLattice (f y))
  obtain ⟨z₀, hz₀, hinf, hle⟩ := exists_mem_eq_finset_inf_of_isMVChain hV ⟨x, Finset.mem_univ x⟩ g
  change ofAsResiduatedLattice (Finset.univ.inf fun z ↦ toAsResiduatedLattice (mvImp c (g z))) =
    mvImp c (ofAsResiduatedLattice (Finset.univ.inf fun z ↦ toAsResiduatedLattice (g z)))
  rw [hinf, ← toAsResiduatedLattice.injective.eq_iff, toAsResiduatedLattice_ofAsResiduatedLattice]
  exact le_antisymm (Finset.inf_le hz₀) (Finset.le_inf fun z hz ↦
    toAsResiduatedLattice_le_iff.mpr (mvAdd_mono (mvLe_refl _) (hle z hz)))

private theorem ofFintypeMVChain_m4 {X V : Type*} [Fintype X] [MVAlgebra V] (hV : IsMVChain V)
    (f g : FunctionalMMV X V) : fInf (mvSup (fSup f) g) = mvSup (fSup f) (fInf g) := ext fun x ↦ by
  let c : V := ofAsResiduatedLattice (Finset.univ.sup fun y : X ↦ toAsResiduatedLattice (f y))
  obtain ⟨z₀, hz₀, hinf, hle⟩ := exists_mem_eq_finset_inf_of_isMVChain hV ⟨x, Finset.mem_univ x⟩ g
  change ofAsResiduatedLattice (Finset.univ.inf fun z ↦ toAsResiduatedLattice (mvSup c (g z))) =
    mvSup c (ofAsResiduatedLattice (Finset.univ.inf fun z ↦ toAsResiduatedLattice (g z)))
  rw [hinf, ← toAsResiduatedLattice.injective.eq_iff, toAsResiduatedLattice_ofAsResiduatedLattice]
  exact le_antisymm (Finset.inf_le hz₀) (Finset.le_inf fun z hz ↦ toAsResiduatedLattice_le_iff.mpr
    (mvSup_le (mvLe_mvSup_left c (g z)) (mvLe_trans (hle z hz) (mvLe_mvSup_right c (g z)))))

private theorem ofFintypeMVChain_m5 {X V : Type*} [Fintype X] [MVAlgebra V] (hV : IsMVChain V)
    (f : FunctionalMMV X V) : fSup (mvMul f f) = mvMul (fSup f) (fSup f) := ext fun x ↦ by
  obtain ⟨z₀, hz₀, hsup, hle⟩ := exists_mem_eq_finset_sup_of_isMVChain hV ⟨x, Finset.mem_univ x⟩ f
  change ofAsResiduatedLattice (Finset.univ.sup fun z ↦ toAsResiduatedLattice (mvMul (f z) (f z))) =
    mvMul (ofAsResiduatedLattice (Finset.univ.sup fun y ↦ toAsResiduatedLattice (f y)))
      (ofAsResiduatedLattice (Finset.univ.sup fun z ↦ toAsResiduatedLattice (f z)))
  rw [hsup, ← toAsResiduatedLattice.injective.eq_iff, toAsResiduatedLattice_ofAsResiduatedLattice]
  exact le_antisymm
    (Finset.sup_le fun z hz ↦ toAsResiduatedLattice_le_iff.mpr (mvMul_mono (hle z hz) (hle z hz)))
    (Finset.le_sup (f := fun z : X ↦ toAsResiduatedLattice (mvMul (f z) (f z))) hz₀)

/-- Finite lattice suprema and infima over an MV-chain `V` satisfy the monadic MV-algebra axioms on
`FunctionalMMV X V`. -/
theorem ofFintypeMVChain_axioms (X V : Type*) [Fintype X] [MVAlgebra V] (hV : IsMVChain V) :
    let mE : FunctionalMMV X V → FunctionalMMV X V := fun f ↦
      ⟨fun _ ↦ ofAsResiduatedLattice (Finset.univ.sup fun y : X ↦ toAsResiduatedLattice (f y))⟩
    let mA : FunctionalMMV X V → FunctionalMMV X V := fun f ↦
      ⟨fun _ ↦ ofAsResiduatedLattice (Finset.univ.inf fun y : X ↦ toAsResiduatedLattice (f y))⟩
    (∀ f, mvImp (mA f) f = mvOne) ∧ (∀ f g, mA (mvImp f (mA g)) = mvImp (mE f) (mA g)) ∧
    (∀ f g, mA (mvImp (mA f) g) = mvImp (mA f) (mA g)) ∧
    (∀ f g, mA (mvSup (mE f) g) = mvSup (mE f) (mA g)) ∧
    (∀ f, mE (mvMul f f) = mvMul (mE f) (mE f)) :=
  ⟨ofFintypeMVChain_m1, ofFintypeMVChain_m2 hV, ofFintypeMVChain_m3 hV, ofFintypeMVChain_m4 hV,
   ofFintypeMVChain_m5 hV⟩

/-- Canonical `MonadicMVAlgebra` structure on `FunctionalMMV X V` (`⟨V^X, ∃_∨, ∀_∧⟩`) for any
finite domain `X` and MV-chain `V`, defined via finite lattice suprema and infima. -/
@[expose, instance_reducible]
noncomputable def ofFintypeMVChain (X V : Type*) [Fintype X] [MVAlgebra V] (hV : IsMVChain V) :
    MonadicMVAlgebra (FunctionalMMV X V) where
  toMVAlgebra := instMVAlgebra
  mExists f := ⟨fun _ ↦
    ofAsResiduatedLattice (Finset.univ.sup fun y : X ↦ toAsResiduatedLattice (f y))⟩
  mForall f := ⟨fun _ ↦
    ofAsResiduatedLattice (Finset.univ.inf fun y : X ↦ toAsResiduatedLattice (f y))⟩
  mForall_imp_self := (ofFintypeMVChain_axioms X V hV).1
  mForall_imp_mForall := (ofFintypeMVChain_axioms X V hV).2.1
  mForall_mForall_imp := (ofFintypeMVChain_axioms X V hV).2.2.1
  mForall_mExists_sup := (ofFintypeMVChain_axioms X V hV).2.2.2.1
  mExists_mvMul_self := (ofFintypeMVChain_axioms X V hV).2.2.2.2

@[simp, grind =] theorem mExists_ofFintypeMVChain_apply {X V : Type*} [Fintype X] [MVAlgebra V]
    (hV : IsMVChain V) (f : FunctionalMMV X V) (x : X) :
    (@mExists (FunctionalMMV X V) (ofFintypeMVChain X V hV) f) x =
      ofAsResiduatedLattice (Finset.univ.sup fun y : X ↦ toAsResiduatedLattice (f y)) := by rfl

@[simp, grind =] theorem mForall_ofFintypeMVChain_apply {X V : Type*} [Fintype X] [MVAlgebra V]
    (hV : IsMVChain V) (f : FunctionalMMV X V) (x : X) :
    (@mForall (FunctionalMMV X V) (ofFintypeMVChain X V hV) f) x =
      ofAsResiduatedLattice (Finset.univ.inf fun y : X ↦ toAsResiduatedLattice (f y)) := by rfl

/-- The standard Łukasiewicz algebra on `unitInterval` is totally ordered (`IsMVChain`). -/
theorem isMVChain_unitInterval : IsMVChain unitInterval := by
  rw [isMVChain_iff]
  exact ⟨⟨⟨(0 : unitInterval), (1 : unitInterval), fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩,
    fun x y ↦ by rw [mvLe_icc_iff, mvLe_icc_iff]; exact le_total x y⟩

/-- Existential quantifier of `ofFintypeMVChain X unitInterval` agrees with
`StandardFunctionalMMV X`. -/
theorem mExists_ofFintypeMVChain_unitInterval_eq (X : Type*) [Fintype X] :
    @mExists (FunctionalMMV X unitInterval)
        (ofFintypeMVChain X unitInterval isMVChain_unitInterval) =
      @mExists (StandardFunctionalMMV X) instMonadicMVAlgebraUnitInterval := by
  funext f; refine ext fun x ↦ ?_
  obtain ⟨z₀, _, hsup, hle⟩ :=
    exists_mem_eq_finset_sup_of_isMVChain isMVChain_unitInterval ⟨x, Finset.mem_univ x⟩ f
  rw [mExists_ofFintypeMVChain_apply, mExists_unitInterval_apply, hsup]
  exact le_antisymm (le_iSup f z₀) (iSup_le fun y ↦ mvLe_icc_iff.mp (hle y (Finset.mem_univ y)))

/-- Universal quantifier of `ofFintypeMVChain X unitInterval` agrees with
`StandardFunctionalMMV X`. -/
theorem mForall_ofFintypeMVChain_unitInterval_eq (X : Type*) [Fintype X] :
    @mForall (FunctionalMMV X unitInterval)
        (ofFintypeMVChain X unitInterval isMVChain_unitInterval) =
      @mForall (StandardFunctionalMMV X) instMonadicMVAlgebraUnitInterval := by
  funext f; refine ext fun x ↦ ?_
  obtain ⟨z₀, _, hinf, hle⟩ :=
    exists_mem_eq_finset_inf_of_isMVChain isMVChain_unitInterval ⟨x, Finset.mem_univ x⟩ f
  rw [mForall_ofFintypeMVChain_apply, mForall_unitInterval_apply, hinf]
  exact le_antisymm (le_iInf fun y ↦ mvLe_icc_iff.mp (hle y (Finset.mem_univ y))) (iInf_le f z₀)

/-- Pointwise complete-lattice suprema and infima over `unitInterval` satisfy the five monadic
MV-algebra axioms on `StandardFunctionalMMV X`. -/
theorem unitInterval_axioms (X : Type*) :
    let mE : StandardFunctionalMMV X → StandardFunctionalMMV X := fun f ↦ ⟨fun _ ↦ ⨆ y : X, f y⟩
    let mA : StandardFunctionalMMV X → StandardFunctionalMMV X := fun f ↦ ⟨fun _ ↦ ⨅ y : X, f y⟩
    (∀ f, mvImp (mA f) f = mvOne) ∧ (∀ f g, mA (mvImp f (mA g)) = mvImp (mE f) (mA g)) ∧
    (∀ f g, mA (mvImp (mA f) g) = mvImp (mA f) (mA g)) ∧
    (∀ f g, mA (mvSup (mE f) g) = mvSup (mE f) (mA g)) ∧
    (∀ f, mE (mvMul f f) = mvMul (mE f) (mE f)) := by
  have himp_adj (u v w : unitInterval) : u ≤ mvImp v w ↔ v ≤ mvImp u w := by
    rw [← mvLe_icc_iff, ← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp,
      mvLe_icc_iff]
  have hmul_adj (u v w : unitInterval) : mvMul u v ≤ w ↔ v ≤ mvImp u w := by
    rw [← mvLe_icc_iff, mvLe_mvMul_iff_mvLe_mvImp, mvLe_icc_iff]
  have hsup (a b : unitInterval) : mvSup a b = a ⊔ b := le_antisymm
    (by rw [← mvLe_icc_iff, mvSup_le_iff, mvLe_icc_iff, mvLe_icc_iff]
        exact ⟨le_sup_left, le_sup_right⟩)
    (sup_le (mvLe_icc_iff.mp (mvLe_mvSup_left a b)) (mvLe_icc_iff.mp (mvLe_mvSup_right a b)))
  refine ⟨fun f ↦ ext fun x ↦ ?_, fun f g ↦ ext fun _ ↦ ?_, fun f g ↦ ext fun _ ↦ ?_,
    fun f g ↦ ext fun _ ↦ ?_, fun f ↦ ext fun _ ↦ ?_⟩
  · rw [mvImp_apply, mvOne_apply, ← mvLe_iff_mvImp_eq_one, mvLe_icc_iff]; exact iInf_le f x
  · let c : unitInterval := ⨅ y : X, g y
    change (⨅ z : X, mvImp (f z) c) = mvImp (⨆ z : X, f z) c
    refine le_antisymm ?_ (le_iInf fun z ↦ mvLe_icc_iff.mp
      (mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr (mvLe_icc_iff.mpr (le_iSup f z))) (mvLe_refl c)))
    rw [himp_adj, iSup_le_iff]; intro z; rw [← himp_adj]; exact iInf_le (fun w ↦ mvImp (f w) c) z
  · let c : unitInterval := ⨅ y : X, f y
    change (⨅ z : X, mvImp c (g z)) = mvImp c (⨅ z : X, g z)
    refine le_antisymm ?_ (le_iInf fun z ↦ mvLe_icc_iff.mp
      (mvAdd_mono (mvLe_refl _) (mvLe_icc_iff.mpr (iInf_le g z))))
    rw [← hmul_adj, le_iInf_iff]; intro z; rw [hmul_adj]; exact iInf_le (fun w ↦ mvImp c (g w)) z
  · let c : unitInterval := ⨆ y : X, f y
    change (⨅ z : X, mvSup c (g z)) = mvSup c (⨅ z : X, g z)
    rw [iInf_congr fun z ↦ hsup c (g z), hsup]
    refine le_antisymm ?_ (le_iInf fun z ↦ sup_le_sup_left (iInf_le g z) c)
    by_cases hall : ∀ z : X, c ≤ g z
    · exact (le_iInf fun z ↦ (iInf_le (fun w ↦ c ⊔ g w) z).trans
        (sup_eq_right.mpr (hall z)).le).trans le_sup_right
    · push Not at hall; obtain ⟨z₀, hz₀⟩ := hall
      exact (iInf_le (fun w ↦ c ⊔ g w) z₀).trans ((sup_eq_left.mpr hz₀.le).le.trans le_sup_left)
  · change (⨆ z : X, mvMul (f z) (f z)) = mvMul (⨆ y : X, f y) (⨆ z : X, f z)
    refine le_antisymm (iSup_le fun z ↦ mvLe_icc_iff.mp
      (mvMul_mono (mvLe_icc_iff.mpr (le_iSup f z)) (mvLe_icc_iff.mpr (le_iSup f z)))) ?_
    rw [hmul_adj, iSup_le_iff]; intro z
    rw [← hmul_adj, mvMul_comm, hmul_adj, iSup_le_iff]; intro y; rw [← hmul_adj]
    rcases le_total (f z) (f y) with hzy | hyz
    · exact (mvLe_icc_iff.mp (mvMul_mono (mvLe_icc_iff.mpr hzy) (mvLe_refl _))).trans
        (le_iSup (fun w ↦ mvMul (f w) (f w)) y)
    · exact (mvLe_icc_iff.mp (mvMul_mono (mvLe_refl _) (mvLe_icc_iff.mpr hyz))).trans
        (le_iSup (fun w ↦ mvMul (f w) (f w)) z)

/-- Transparent `MonadicMVAlgebra` structure on `StandardFunctionalMMV X` (`[0, 1]_Ł^X`) with
coordinatewise `FunctionalMMV.instMVAlgebra` operations and supremum/infimum quantifiers
`(∃ f)(x) = ⨆ y, f y` and `(∀ f)(x) = ⨅ y, f y`. -/
@[expose, instance_reducible]
noncomputable def ofUnitInterval (X : Type*) : MonadicMVAlgebra (StandardFunctionalMMV X) where
  toMVAlgebra := instMVAlgebra
  mExists f := ⟨fun _ ↦ ⨆ y : X, f y⟩
  mForall f := ⟨fun _ ↦ ⨅ y : X, f y⟩
  mForall_imp_self := (unitInterval_axioms X).1
  mForall_imp_mForall := (unitInterval_axioms X).2.1
  mForall_mForall_imp := (unitInterval_axioms X).2.2.1
  mForall_mExists_sup := (unitInterval_axioms X).2.2.2.1
  mExists_mvMul_self := (unitInterval_axioms X).2.2.2.2

@[grind =] theorem mExists_ofUnitInterval_apply {X : Type*}
    (f : StandardFunctionalMMV X) (x : X) :
    (@mExists (StandardFunctionalMMV X) (ofUnitInterval X) f) x = ⨆ y : X, f y := by rfl

@[grind =] theorem mForall_ofUnitInterval_apply {X : Type*}
    (f : StandardFunctionalMMV X) (x : X) :
    (@mForall (StandardFunctionalMMV X) (ofUnitInterval X) f) x = ⨅ y : X, f y := by rfl

/-- Existential quantifier of `ofUnitInterval X` agrees with `instMonadicMVAlgebraUnitInterval`. -/
theorem mExists_ofUnitInterval_eq (X : Type*) :
    @mExists (StandardFunctionalMMV X) (ofUnitInterval X) =
      @mExists (StandardFunctionalMMV X) instMonadicMVAlgebraUnitInterval := by
  funext f; exact ext fun x ↦ (mExists_unitInterval_apply f x).symm

/-- Universal quantifier of `ofUnitInterval X` agrees with `instMonadicMVAlgebraUnitInterval`. -/
theorem mForall_ofUnitInterval_eq (X : Type*) :
    @mForall (StandardFunctionalMMV X) (ofUnitInterval X) =
      @mForall (StandardFunctionalMMV X) instMonadicMVAlgebraUnitInterval := by
  funext f; exact ext fun x ↦ (mForall_unitInterval_apply f x).symm

/-- Over any finite domain `X`, the finite-sup/inf monadic MV-algebra structure
`ofFintypeMVChain X unitInterval isMVChain_unitInterval` equals `ofUnitInterval X` on
`StandardFunctionalMMV X`. -/
theorem ofFintypeMVChain_unitInterval_eq (X : Type*) [Fintype X] :
    ofFintypeMVChain X unitInterval isMVChain_unitInterval = ofUnitInterval X :=
  MonadicMVAlgebra.ext_inst rfl
    ((mExists_ofFintypeMVChain_unitInterval_eq X).trans (mExists_ofUnitInterval_eq X).symm)
    ((mForall_ofFintypeMVChain_unitInterval_eq X).trans (mForall_ofUnitInterval_eq X).symm)

end FunctionalMMV

end Papers.arxiv_2408_04757
