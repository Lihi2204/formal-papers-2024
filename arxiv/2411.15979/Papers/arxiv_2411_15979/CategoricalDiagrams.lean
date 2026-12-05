module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.FiniteTerms

/-!
# Regular-Language Universal Properties, Adjunctions, and Figure 1 Diagrams

This module completes the categorical and universal-algebraic constructions of Section 2
(`sec:preliminaries`, Figure 1, and `main.tex:382–522, 608–616`) of `arXiv:2411.15979v1` under
standard Lean axioms:

* Characterization of `RegMonoidLang M` (`\mathcal{L}'M`) as the smallest subalgebra of
  `MonoidLang M` (`\mathcal{P}M`) containing the singletons
  (`isRegularMonoidLang_iff_mem_all_subalgebras`).
* Universal factorization through `monoidLangHom : FreePreKAMonoid M →ₚₖ RegMonoidLang M`
  (`exists_unique_factor_through_monoidLangHom`) and universal lifts `RegMonoidLang.lift` and
  `RegLang.lift`, plus `RegLang.of_injective` and explicit `factorThroughLangHom`.
* Bundled functors `regMonoidLangFunctor : MonCat ⥤ StarContKACat`,
  `regLangFunctor : CommSetCat ⥤ StarContKACat`, and adjunctions `regMonoidLangAdj`,
  `regLangAdj`.
* Commutativity of the forgetful and free triangles in Figure 1 (`fig:comm-set-diagram`), the
  embedding diagram `X ↪ \mathcal{S}X ↪ \mathcal{T}X → \mathcal{K}X → \mathcal{L}X`
  (`embedding_diagram_comm`), and non-commutativity of the dashed inclusion `kaToPreKA`
  (`isEmpty_kaToPreKA_freeKA_iso_freePreKA`, `isEmpty_kaToPreKA_freeKAMonoid_iso_freePreKAMonoid`).

## Main declarations

* `Papers.arxiv_2411_15979.RegMonoidLang.toMonoidLangHom`,
  `Papers.arxiv_2411_15979.IsRegMonoidSubalgebra`,
  `Papers.arxiv_2411_15979.isRegularMonoidLang_iff_mem_all_subalgebras`: smallest-subalgebra
  characterization of `\mathcal{L}'M` inside `\mathcal{P}M`.
* `Papers.arxiv_2411_15979.monoidLangHom`,
  `Papers.arxiv_2411_15979.exists_unique_factor_through_monoidLangHom`,
  `Papers.arxiv_2411_15979.RegMonoidLang.lift`,
  `Papers.arxiv_2411_15979.RegLang.lift`,
  `Papers.arxiv_2411_15979.factorThroughLangHom`: universal properties of `\mathcal{L}'M` and
  `\mathcal{L}X` (`main.tex:424–429, 608–616`).
* `Papers.arxiv_2411_15979.regMonoidLangFunctor`, `Papers.arxiv_2411_15979.regLangFunctor`,
  `Papers.arxiv_2411_15979.regMonoidLangAdj`, `Papers.arxiv_2411_15979.regLangAdj`: left
  adjoints to the forgetful functors out of `StarContKACat`.
* `Papers.arxiv_2411_15979.traceMonoidCompFreePreKAMonoidIso`,
  `Papers.arxiv_2411_15979.traceMonoidCompFreeKAMonoidIso`,
  `Papers.arxiv_2411_15979.traceMonoidCompRegMonoidLangIso`,
  `Papers.arxiv_2411_15979.embedding_diagram_comm`,
  `Papers.arxiv_2411_15979.isEmpty_kaToPreKA_freeKA_iso_freePreKA`: Figure 1 and Section 2.1
  diagrammatic theorems.

## Source correspondence

* `arXiv:2411.15979v1`, Section 2.1 (`\label{fig:comm-set-diagram}`, `main.tex:381–488`) and
  Section 2.2 (`main.tex:513–520, 608–616`).
-/

public section

namespace Papers.arxiv_2411_15979

open CategoryTheory
open scoped Computability

universe u v

/-! ### `RegMonoidLang` as Smallest Subalgebra of `MonoidLang` (`main.tex:513–515`) -/

section SubalgebraCharacterization

variable {M : Type u} [Monoid M]

/-- Canonical pre-Kleene algebra embedding `RegMonoidLang M →ₚₖ MonoidLang M`. -/
def RegMonoidLang.toMonoidLangHom : RegMonoidLang M →ₚₖ MonoidLang M where
  toFun L := L.toMonoidLang
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_kstar' _ := rfl

@[simp] theorem RegMonoidLang.toMonoidLangHom_apply (L : RegMonoidLang M) :
    RegMonoidLang.toMonoidLangHom L = L.toMonoidLang := by rfl

/-- `RegMonoidLang.toMonoidLangHom` is injective. -/
theorem RegMonoidLang.toMonoidLangHom_injective :
    Function.Injective (RegMonoidLang.toMonoidLangHom (M := M)) := fun L₁ L₂ h ↦ by
  cases L₁; cases L₂; cases h; rfl

/-- Closure predicate for a subset `S : Set (MonoidLang M)` to be a pre-Kleene subalgebra of
`MonoidLang M` containing all singleton languages `{m}`. -/
def IsRegMonoidSubalgebra (S : Set (MonoidLang M)) : Prop :=
  (0 : MonoidLang M) ∈ S ∧
    (1 : MonoidLang M) ∈ S ∧
    (∀ m : M, (⟨{m}⟩ : MonoidLang M) ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
    (∀ a ∈ S, a∗ ∈ S)

/-- Definitional unfolding of `IsRegMonoidSubalgebra`. -/
theorem isRegMonoidSubalgebra_def (S : Set (MonoidLang M)) :
    IsRegMonoidSubalgebra S =
      ((0 : MonoidLang M) ∈ S ∧ (1 : MonoidLang M) ∈ S ∧
        (∀ m : M, (⟨{m}⟩ : MonoidLang M) ∈ S) ∧
        (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
        (∀ a ∈ S, a∗ ∈ S)) := by rfl

/-- Characterization of `IsRegMonoidSubalgebra`. -/
theorem isRegMonoidSubalgebra_iff {S : Set (MonoidLang M)} :
    IsRegMonoidSubalgebra S ↔
      (0 : MonoidLang M) ∈ S ∧ (1 : MonoidLang M) ∈ S ∧
        (∀ m : M, (⟨{m}⟩ : MonoidLang M) ∈ S) ∧
        (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
        (∀ a ∈ S, a∗ ∈ S) := Iff.rfl

/-- The image of `RegMonoidLang M` in `MonoidLang M` is closed under all operations and contains
all singletons. -/
theorem isRegMonoidSubalgebra_regMonoidLang :
    IsRegMonoidSubalgebra (Set.range (RegMonoidLang.toMonoidLang (M := M))) := by
  refine ⟨⟨0, rfl⟩, ⟨1, rfl⟩, fun m ↦ ⟨RegMonoidLang.ofMonoid m, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨a∗, rfl⟩

/-- Every regular monoid language belongs to every subalgebra `S ⊆ MonoidLang M` containing the
singletons (`main.tex:514–515`). -/
theorem regMonoidLang_mem_subalgebra {S : Set (MonoidLang M)} (hS : IsRegMonoidSubalgebra S)
    (L : RegMonoidLang M) : L.toMonoidLang ∈ S := by
  rcases hS with ⟨h0, h1, hs, hadd, hmul, hstar⟩
  induction L using RegMonoidLang.induction_on with
  | h0 => exact h0
  | h1 => exact h1
  | hs m => exact hs m
  | hadd ihA ihB => exact hadd _ ihA _ ihB
  | hmul ihA ihB => exact hmul _ ihA _ ihB
  | hstar ihA => exact hstar _ ihA

/-- A language `A : MonoidLang M` is regular iff it belongs to every subalgebra of `MonoidLang M`
containing the singletons (`main.tex:514–515`). -/
theorem isRegularMonoidLang_iff_mem_all_subalgebras {A : MonoidLang M} :
    IsRegularMonoidLang A ↔ ∀ S : Set (MonoidLang M), IsRegMonoidSubalgebra S → A ∈ S := by
  refine ⟨fun hA S hS ↦ regMonoidLang_mem_subalgebra hS ⟨A, hA⟩, fun hmem ↦ ?_⟩
  obtain ⟨L, hL⟩ := hmem _ isRegMonoidSubalgebra_regMonoidLang
  exact hL ▸ L.isRegular

end SubalgebraCharacterization

/-! ### Universal Property of `RegMonoidLang M` and `RegLang X` (`main.tex:424–429, 608–616`) -/

section RegularUniversal

private abbrev mkMonoidAlg {M : Type u} [Monoid M] (r : RegularExpression M) :
    FreePreKAMonoid M :=
  PresentedAlg.mk false (MonoidCharRel M) r

/-- Language interpretation `monoidLangHom : FreePreKAMonoid M →ₚₖ RegMonoidLang M`. -/
def monoidLangHom {M : Type u} [Monoid M] : FreePreKAMonoid M →ₚₖ RegMonoidLang M :=
  FreePreKAMonoid.lift RegMonoidLang.ofMonoid

@[simp] theorem monoidLangHom_of {M : Type u} [Monoid M] (m : M) :
    monoidLangHom (FreePreKAMonoid.of m) = RegMonoidLang.ofMonoid m :=
  FreePreKAMonoid.lift_of RegMonoidLang.ofMonoid m

/-- `monoidLangHom` is surjective onto `RegMonoidLang M`. -/
theorem monoidLangHom_surjective {M : Type u} [Monoid M] :
    Function.Surjective (@monoidLangHom M _) := by
  intro L
  induction L using RegMonoidLang.induction_on with
  | h0 => exact ⟨0, map_zero monoidLangHom⟩
  | h1 => exact ⟨1, map_one monoidLangHom⟩
  | hs m => exact ⟨FreePreKAMonoid.of m, monoidLangHom_of m⟩
  | hadd ihA ihB =>
      obtain ⟨a, rfl⟩ := ihA; obtain ⟨b, rfl⟩ := ihB; exact ⟨a + b, map_add monoidLangHom a b⟩
  | hmul ihA ihB =>
      obtain ⟨a, rfl⟩ := ihA; obtain ⟨b, rfl⟩ := ihB; exact ⟨a * b, map_mul monoidLangHom a b⟩
  | hstar ihA =>
      obtain ⟨a, rfl⟩ := ihA; exact ⟨a∗, monoidLangHom.map_kstar a⟩

/-- Two pre-Kleene morphisms out of `RegMonoidLang M` are equal iff they agree on singletons. -/
@[ext] theorem RegMonoidLang.hom_ext {M : Type u} [Monoid M] {Y : Type v} [PreKleeneAlgebra Y]
    {φ ψ : RegMonoidLang M →ₚₖ Y} (h : ∀ m : M, φ (ofMonoid m) = ψ (ofMonoid m)) : φ = ψ := by
  refine DFunLike.ext _ _ fun L ↦ ?_
  induction L using RegMonoidLang.induction_on with
  | h0 => exact (map_zero φ).trans (map_zero ψ).symm
  | h1 => exact (map_one φ).trans (map_one ψ).symm
  | hs m => exact h m
  | hadd ihA ihB => rw [map_add, map_add, ihA, ihB]
  | hmul ihA ihB => rw [map_mul, map_mul, ihA, ihB]
  | hstar ihA => rw [φ.map_kstar, ψ.map_kstar, ihA]

private theorem ofMonoid_le_of_mem_monoidLangHom_reg {M : Type u} [Monoid M] (m : M)
    (r : RegularExpression M) (hm : m ∈ monoidLangHom (mkMonoidAlg r)) :
    FreePreKAMonoid.of m ≤ mkMonoidAlg r := by
  induction r generalizing m with
  | zero =>
      change m ∈ monoidLangHom (0 : FreePreKAMonoid M) at hm
      rw [map_zero] at hm
      exact (RegMonoidLang.notMem_zero m hm).elim
  | epsilon =>
      change m ∈ monoidLangHom (1 : FreePreKAMonoid M) at hm
      rw [map_one, RegMonoidLang.mem_one] at hm
      change FreePreKAMonoid.of m ≤ 1
      rw [hm, map_one]
  | char x =>
      change m ∈ monoidLangHom (FreePreKAMonoid.of x) at hm
      rw [monoidLangHom_of, RegMonoidLang.mem_ofMonoid] at hm
      change FreePreKAMonoid.of m ≤ FreePreKAMonoid.of x
      rw [hm]
  | plus p q ihp ihq =>
      change m ∈ monoidLangHom (mkMonoidAlg p + mkMonoidAlg q) at hm
      rw [map_add, RegMonoidLang.mem_add] at hm
      change FreePreKAMonoid.of m ≤ mkMonoidAlg p + mkMonoidAlg q
      rcases hm with hp | hq
      · exact (ihp m hp).trans le_sup_left
      · exact (ihq m hq).trans le_sup_right
  | comp p q ihp ihq =>
      change m ∈ monoidLangHom (mkMonoidAlg p * mkMonoidAlg q) at hm
      rw [map_mul, RegMonoidLang.mem_mul] at hm
      obtain ⟨a, ha, b, hb, rfl⟩ := hm
      change FreePreKAMonoid.of (a * b) ≤ mkMonoidAlg p * mkMonoidAlg q
      rw [map_mul]
      exact mul_le_mul' (ihp a ha) (ihq b hb)
  | star p ihp =>
      change m ∈ monoidLangHom ((mkMonoidAlg p)∗) at hm
      rw [monoidLangHom.map_kstar, RegMonoidLang.mem_kstar] at hm
      obtain ⟨n, hn⟩ := hm
      have hpow : FreePreKAMonoid.of m ≤ (mkMonoidAlg p) ^ n := by
        induction n generalizing m with
        | zero =>
            rw [pow_zero, RegMonoidLang.mem_one] at hn
            rw [hn, map_one, pow_zero]
        | succ n ihn =>
            rw [pow_succ, RegMonoidLang.mem_mul] at hn
            obtain ⟨a, ha, b, hb, rfl⟩ := hn
            rw [map_mul, pow_succ]
            exact mul_le_mul' (ihn a ha) (ihp b hb)
      exact hpow.trans (pow_le_preKstar (mkMonoidAlg p) n)

private theorem monoid_starCont_context_le_of_reg {M : Type u} [Monoid M] {Y : Type v}
    [PreKleeneAlgebra Y] [IsStarContinuousKleeneAlgebra Y]
    (f : FreePreKAMonoid M →ₚₖ Y) (r : RegularExpression M) :
    ∀ (a b c : Y),
      (∀ m ∈ monoidLangHom (mkMonoidAlg r), a * f (FreePreKAMonoid.of m) * b ≤ c) →
        a * f (mkMonoidAlg r) * b ≤ c := by
  induction r with
  | zero =>
      intro a b c _
      change a * f (0 : FreePreKAMonoid M) * b ≤ c
      rw [map_zero, mul_zero, zero_mul]
      exact zero_le
  | epsilon =>
      intro a b c hc
      have h1 : (1 : M) ∈ monoidLangHom (mkMonoidAlg 1) := by
        change (1 : M) ∈ monoidLangHom (1 : FreePreKAMonoid M)
        rw [map_one]
        exact RegMonoidLang.mem_one.mpr rfl
      have hle := hc 1 h1
      rw [map_one, map_one] at hle
      change a * f (1 : FreePreKAMonoid M) * b ≤ c
      rw [map_one]
      exact hle
  | char x =>
      intro a b c hc
      have hx : x ∈ monoidLangHom (mkMonoidAlg (.char x)) := by
        change x ∈ monoidLangHom (FreePreKAMonoid.of x)
        rw [monoidLangHom_of, RegMonoidLang.mem_ofMonoid]
      exact hc x hx
  | plus p q ihp ihq =>
      intro a b c hc
      change a * f (mkMonoidAlg p + mkMonoidAlg q) * b ≤ c
      rw [map_add, mul_add, add_mul]
      refine add_le_iff.mpr ⟨?_, ?_⟩
      · exact ihp a b c fun m hm ↦ hc m <| by
          change m ∈ monoidLangHom (mkMonoidAlg p + mkMonoidAlg q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inl hm
      · exact ihq a b c fun m hm ↦ hc m <| by
          change m ∈ monoidLangHom (mkMonoidAlg p + mkMonoidAlg q)
          rw [map_add, RegMonoidLang.mem_add]
          exact Or.inr hm
  | comp p q ihp ihq =>
      intro a b c hc
      change a * f (mkMonoidAlg p * mkMonoidAlg q) * b ≤ c
      rw [map_mul, ← mul_assoc a (f (mkMonoidAlg p)) (f (mkMonoidAlg q)),
        mul_assoc (a * f (mkMonoidAlg p)) (f (mkMonoidAlg q)) b]
      refine ihp a (f (mkMonoidAlg q) * b) c fun m₁ hm₁ ↦ ?_
      rw [← mul_assoc (a * f (FreePreKAMonoid.of m₁)) (f (mkMonoidAlg q)) b]
      refine ihq (a * f (FreePreKAMonoid.of m₁)) b c fun m₂ hm₂ ↦ ?_
      have hmul : a * f (FreePreKAMonoid.of m₁) * f (FreePreKAMonoid.of m₂) * b =
          a * f (FreePreKAMonoid.of (m₁ * m₂)) * b := by
        rw [mul_assoc a (f (FreePreKAMonoid.of m₁)), ← map_mul f,
          ← map_mul FreePreKAMonoid.of]
      rw [hmul]
      exact hc (m₁ * m₂) <| by
        change m₁ * m₂ ∈ monoidLangHom (mkMonoidAlg p * mkMonoidAlg q)
        rw [map_mul, RegMonoidLang.mem_mul]
        exact ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  | star p ihp =>
      intro a b c hc
      change a * f ((mkMonoidAlg p)∗) * b ≤ c
      rw [f.map_kstar, mul_preKstar_mul_le_iff]
      intro n
      have hpow : ∀ (k : ℕ) (a' b' : Y),
          (∀ m ∈ (monoidLangHom (mkMonoidAlg p) : RegMonoidLang M) ^ k,
            a' * f (FreePreKAMonoid.of m) * b' ≤ c) →
            a' * (f (mkMonoidAlg p)) ^ k * b' ≤ c := by
        intro k
        induction k with
        | zero =>
            intro a' b' hc'
            have hle := hc' 1 (by rw [pow_zero]; exact RegMonoidLang.mem_one.mpr rfl)
            rw [map_one, map_one] at hle
            rw [pow_zero]
            exact hle
        | succ k ihk =>
            intro a' b' hc'
            rw [pow_succ, ← mul_assoc a' (f (mkMonoidAlg p) ^ k) (f (mkMonoidAlg p)),
              mul_assoc (a' * f (mkMonoidAlg p) ^ k) (f (mkMonoidAlg p)) b']
            refine ihk a' (f (mkMonoidAlg p) * b') fun m₁ hm₁ ↦ ?_
            rw [← mul_assoc (a' * f (FreePreKAMonoid.of m₁)) (f (mkMonoidAlg p)) b']
            refine ihp (a' * f (FreePreKAMonoid.of m₁)) b' c fun m₂ hm₂ ↦ ?_
            have hmul : a' * f (FreePreKAMonoid.of m₁) * f (FreePreKAMonoid.of m₂) * b' =
                a' * f (FreePreKAMonoid.of (m₁ * m₂)) * b' := by
              rw [mul_assoc a' (f (FreePreKAMonoid.of m₁)), ← map_mul f,
                ← map_mul FreePreKAMonoid.of]
            rw [hmul]
            exact hc' (m₁ * m₂) <| by
              rw [pow_succ, RegMonoidLang.mem_mul]
              exact ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      refine hpow n a b fun m hm ↦ hc m ?_
      change m ∈ monoidLangHom ((mkMonoidAlg p)∗)
      rw [monoidLangHom.map_kstar, RegMonoidLang.mem_kstar]
      exact ⟨n, hm⟩

/-- Every morphism `f : FreePreKAMonoid M →ₚₖ Y` into a star-continuous Kleene algebra `Y`
factors uniquely through `monoidLangHom : FreePreKAMonoid M →ₚₖ RegMonoidLang M`. -/
theorem exists_unique_factor_through_monoidLangHom {M : Type u} [Monoid M] {Y : Type v}
    [PreKleeneAlgebra Y] [IsStarContinuousKleeneAlgebra Y] (f : FreePreKAMonoid M →ₚₖ Y) :
    ∃! g : RegMonoidLang M →ₚₖ Y, g.comp monoidLangHom = f := by
  have hle : ∀ e₁ e₂ : FreePreKAMonoid M, monoidLangHom e₁ ≤ monoidLangHom e₂ → f e₁ ≤ f e₂ := by
    intro e₁ e₂ h12
    obtain ⟨r₁, rfl⟩ := PresentedAlg.mk_surjective e₁
    simpa using monoid_starCont_context_le_of_reg f r₁ 1 1 (f e₂) fun m hm ↦ by
      have hm₂ : m ∈ monoidLangHom e₂ := RegMonoidLang.le_iff_subset.mp h12 hm
      obtain ⟨r₂, rfl⟩ := PresentedAlg.mk_surjective e₂
      simpa using f.mono (ofMonoid_le_of_mem_monoidLangHom_reg m r₂ hm₂)
  have hcompat : ∀ e₁ e₂ : FreePreKAMonoid M,
      monoidLangHom e₁ = monoidLangHom e₂ → f e₁ = f e₂ :=
    fun e₁ e₂ h ↦ le_antisymm (hle e₁ e₂ h.le) (hle e₂ e₁ h.symm.le)
  let liftFn (L : RegMonoidLang M) : Y := f (monoidLangHom_surjective L).choose
  have hspec (e : FreePreKAMonoid M) : liftFn (monoidLangHom e) = f e :=
    hcompat _ _ (monoidLangHom_surjective (monoidLangHom e)).choose_spec
  let g : RegMonoidLang M →ₚₖ Y :=
    { toFun := liftFn
      map_one' := by rw [← map_one monoidLangHom, hspec, map_one]
      map_mul' := fun A B ↦ by
        obtain ⟨a, rfl⟩ := monoidLangHom_surjective A
        obtain ⟨b, rfl⟩ := monoidLangHom_surjective B
        rw [← map_mul, hspec, hspec, hspec, map_mul]
      map_zero' := by rw [← map_zero monoidLangHom, hspec, map_zero]
      map_add' := fun A B ↦ by
        obtain ⟨a, rfl⟩ := monoidLangHom_surjective A
        obtain ⟨b, rfl⟩ := monoidLangHom_surjective B
        rw [← map_add, hspec, hspec, hspec, map_add]
      map_kstar' := fun A ↦ by
        obtain ⟨a, rfl⟩ := monoidLangHom_surjective A
        rw [← monoidLangHom.map_kstar, hspec, hspec, f.map_kstar] }
  refine ⟨g, PresentedAlg.hom_ext fun m ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [PreKleeneHom.comp_apply]; exact hspec (FreePreKAMonoid.of m)
  · refine DFunLike.ext _ _ fun L ↦ ?_
    obtain ⟨e, rfl⟩ := monoidLangHom_surjective L
    calc
      g' (monoidLangHom e) = g'.comp monoidLangHom e :=
        (PreKleeneHom.comp_apply g' monoidLangHom e).symm
      _ = f e := DFunLike.congr_fun hg' e
      _ = g (monoidLangHom e) := (hspec e).symm

/-- Universal lift out of `RegMonoidLang M` (`\mathcal{L}'M`) into any star-continuous Kleene
algebra `Y` along a monoid homomorphism `M →* Y`. -/
noncomputable def RegMonoidLang.lift {M : Type u} [Monoid M] {Y : Type v} [PreKleeneAlgebra Y]
    [IsStarContinuousKleeneAlgebra Y] (f : M →* Y) : RegMonoidLang M →ₚₖ Y :=
  (exists_unique_factor_through_monoidLangHom (FreePreKAMonoid.lift f)).choose

@[simp] theorem RegMonoidLang.lift_ofMonoid {M : Type u} [Monoid M] {Y : Type v}
    [PreKleeneAlgebra Y] [IsStarContinuousKleeneAlgebra Y] (f : M →* Y) (m : M) :
    RegMonoidLang.lift f (RegMonoidLang.ofMonoid m) = f m := by
  have hspec :=
    (exists_unique_factor_through_monoidLangHom (FreePreKAMonoid.lift f)).choose_spec.1
  have hm := DFunLike.congr_fun hspec (FreePreKAMonoid.of m)
  rw [PreKleeneHom.comp_apply, monoidLangHom_of, FreePreKAMonoid.lift_of] at hm
  exact hm

/-- Two pre-Kleene morphisms out of `RegLang X` are equal iff they agree on generators
`RegLang.of x`. -/
@[ext] theorem RegLang.hom_ext {X : CommSet.{u}} {Y : Type v} [PreKleeneAlgebra Y]
    {φ ψ : RegLang X →ₚₖ Y} (h : ∀ x : X, φ (RegLang.of x) = ψ (RegLang.of x)) : φ = ψ := by
  refine RegMonoidLang.hom_ext fun s ↦ ?_
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one =>
      rw [map_one (TraceMonoid.mk X), map_one RegMonoidLang.ofMonoid, map_one, map_one]
  | of_mul x w ih =>
      rw [map_mul (TraceMonoid.mk X), TraceMonoid.mk_of, map_mul RegMonoidLang.ofMonoid,
        map_mul φ, map_mul ψ]
      have hx : RegMonoidLang.ofMonoid (TraceMonoid.of x) = RegLang.of x := rfl
      rw [hx, h x, ih]

/-- Explicit factorization of `f : FreePreKA X →ₚₖ Y` through `langHom : FreePreKA X →ₚₖ RegLang X`
when `Y` is star-continuous (`main.tex:608–616`). -/
noncomputable def factorThroughLangHom {X : CommSet.{u}} {Y : Type v} [PreKleeneAlgebra Y]
    [IsStarContinuousKleeneAlgebra Y] (f : FreePreKA X →ₚₖ Y) : RegLang X →ₚₖ Y :=
  (exists_unique_factor_through_langHom f).choose

@[simp] theorem factorThroughLangHom_comp_langHom {X : CommSet.{u}} {Y : Type v}
    [PreKleeneAlgebra Y] [IsStarContinuousKleeneAlgebra Y] (f : FreePreKA X →ₚₖ Y) :
    (factorThroughLangHom f).comp langHom = f :=
  (exists_unique_factor_through_langHom f).choose_spec.1

@[simp] theorem factorThroughLangHom_of {X : CommSet.{u}} {Y : Type v} [PreKleeneAlgebra Y]
    [IsStarContinuousKleeneAlgebra Y] (f : FreePreKA X →ₚₖ Y) (x : X) :
    factorThroughLangHom f (RegLang.of x) = f (FreePreKA.of x) := by
  have h := DFunLike.congr_fun (factorThroughLangHom_comp_langHom f) (FreePreKA.of x)
  rwa [PreKleeneHom.comp_apply, langHom_of] at h

/-- Universal lift out of `RegLang X` (`\mathcal{L}X`) into any star-continuous Kleene algebra `Y`
along a `CommHom X (monoidToCommSet Y)`. -/
noncomputable def RegLang.lift {X : CommSet.{u}} {Y : Type v} [PreKleeneAlgebra Y]
    [IsStarContinuousKleeneAlgebra Y] (f : CommHom X (monoidToCommSet Y)) : RegLang X →ₚₖ Y :=
  factorThroughLangHom (FreePreKA.lift f)

@[simp] theorem RegLang.lift_of {X : CommSet.{u}} {Y : Type v} [PreKleeneAlgebra Y]
    [IsStarContinuousKleeneAlgebra Y] (f : CommHom X (monoidToCommSet Y)) (x : X) :
    RegLang.lift f (RegLang.of x) = f x := by
  rw [RegLang.lift, factorThroughLangHom_of, FreePreKA.lift_of]

/-- Canonical symbol embedding `RegLang.of : X → RegLang X` is injective. -/
theorem RegLang.of_injective {X : CommSet.{u}} : Function.Injective (@RegLang.of X) :=
  fun _ _ h ↦ TraceMonoid.of_injective (RegLang.ofS_injective h)

end RegularUniversal

/-! ### Star-Continuous Functors, Adjunctions, and Figure 1 Diagrams -/

section CategoricalDiagrams

/-- Forgetful functor from `StarContKACat` to `MonCat`. -/
@[expose] def starContKAToMonFunctor : StarContKACat.{u} ⥤ MonCat.{u} where
  obj A := MonCat.of A.carrier
  map f := MonCat.ofHom f.toMonoidHom
  map_id _ := MonCat.hom_ext (MonoidHom.ext fun _ ↦ PreKleeneHom.id_apply _)
  map_comp _ _ := MonCat.hom_ext (MonoidHom.ext fun _ ↦ PreKleeneHom.comp_apply _ _ _)

/-- Forgetful functor from `StarContKACat` to `CommSetCat`. -/
@[expose] def starContKAToCommFunctor : StarContKACat.{u} ⥤ CommSetCat.{u} where
  obj A := CommSetCat.of (monoidToCommSet A.carrier)
  map f := CommHom.ofMonoidHom f.toMonoidHom
  map_id A := CommHom.ext (funext fun (x : A.carrier) ↦ by
    have h1 : CommHom.ofMonoidHom (PreKleeneHom.id A.carrier).toMonoidHom x =
        (PreKleeneHom.id A.carrier).toMonoidHom x :=
      CommHom.ofMonoidHom_apply (PreKleeneHom.id A.carrier).toMonoidHom x
    have h2 : (PreKleeneHom.id A.carrier).toMonoidHom x = x := PreKleeneHom.id_apply x
    have h3 : CommHom.id (monoidToCommSet A.carrier) x = x :=
      CommHom.id_apply (X := monoidToCommSet A.carrier) x
    exact h1.trans (h2.trans h3.symm))
  map_comp {X Y Z} f g := CommHom.ext (funext fun (x : X.carrier) ↦ by
    let f' : X.carrier →ₚₖ Y.carrier := f
    let g' : Y.carrier →ₚₖ Z.carrier := g
    have h1 : CommHom.ofMonoidHom (g'.comp f').toMonoidHom x = g' (f' x) :=
      (CommHom.ofMonoidHom_apply (g'.comp f').toMonoidHom x).trans
        (PreKleeneHom.comp_apply g' f' x)
    have h2 : (CommHom.ofMonoidHom g'.toMonoidHom).comp
        (CommHom.ofMonoidHom f'.toMonoidHom) x =
        CommHom.ofMonoidHom g'.toMonoidHom (CommHom.ofMonoidHom f'.toMonoidHom x) :=
      CommHom.comp_apply (CommHom.ofMonoidHom g'.toMonoidHom)
        (CommHom.ofMonoidHom f'.toMonoidHom) x
    have h3 : CommHom.ofMonoidHom f'.toMonoidHom x = f' x :=
      CommHom.ofMonoidHom_apply f'.toMonoidHom x
    have h4 : CommHom.ofMonoidHom g'.toMonoidHom (f' x) = g' (f' x) :=
      CommHom.ofMonoidHom_apply g'.toMonoidHom (f' x)
    exact h1.trans (h2.trans ((congrArg (CommHom.ofMonoidHom g'.toMonoidHom) h3).trans h4)).symm)

/-- Free functor `\mathcal{L}' : MonCat ⥤ StarContKACat` sending `M` to `RegMonoidLang M`. -/
@[expose] def regMonoidLangFunctor : MonCat.{u} ⥤ StarContKACat.{u} where
  obj M := StarContKACat.of (RegMonoidLang M)
  map f := RegMonoidLang.map f.hom
  map_id _ := RegMonoidLang.map_id
  map_comp f g := RegMonoidLang.map_comp g.hom f.hom

/-- Free functor `\mathcal{L} : CommSetCat ⥤ StarContKACat` sending `X` to `RegLang X`. -/
@[expose] def regLangFunctor : CommSetCat.{u} ⥤ StarContKACat.{u} where
  obj X := StarContKACat.of (RegLang X.toCommSet)
  map f := RegMonoidLang.map (TraceMonoid.map f)
  map_id X := by
    change RegMonoidLang.map (TraceMonoid.map (CommHom.id X.toCommSet)) =
      PreKleeneHom.id (RegLang X.toCommSet)
    rw [TraceMonoid.map_id, RegMonoidLang.map_id]
  map_comp f g := by
    change RegMonoidLang.map (TraceMonoid.map (g.comp f)) =
      (RegMonoidLang.map (TraceMonoid.map g)).comp (RegMonoidLang.map (TraceMonoid.map f))
    rw [TraceMonoid.map_comp, RegMonoidLang.map_comp]

/-- Adjunction `regMonoidLangFunctor ⊣ starContKAToMonFunctor` (`\mathcal{L}' ⊣ forget`). -/
noncomputable def regMonoidLangAdj :
    regMonoidLangFunctor.{u} ⊣ starContKAToMonFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M Y ↦
        { toFun := fun f ↦ MonCat.ofHom
            ((f : RegMonoidLang M →ₚₖ Y.carrier).toMonoidHom.comp RegMonoidLang.ofMonoid)
          invFun := fun g ↦ RegMonoidLang.lift (Y := Y.carrier) g.hom
          left_inv := fun f ↦ RegMonoidLang.hom_ext fun m ↦ by
            have hl := RegMonoidLang.lift_ofMonoid (Y := Y.carrier)
              ((f : RegMonoidLang M →ₚₖ Y.carrier).toMonoidHom.comp RegMonoidLang.ofMonoid) m
            exact hl
          right_inv := fun g ↦ MonCat.hom_ext (MonoidHom.ext fun m ↦ by
            exact RegMonoidLang.lift_ofMonoid (Y := Y.carrier) g.hom m) }
      homEquiv_naturality_left_symm := fun {M₁ M₂ Y} f g ↦ RegMonoidLang.hom_ext fun m ↦ by
        let f' : M₁ →* M₂ := f.hom
        let g' : M₂ →* Y.carrier := g.hom
        have hL : RegMonoidLang.lift (Y := Y.carrier) (g'.comp f')
            (RegMonoidLang.ofMonoid m) = g' (f' m) :=
          (RegMonoidLang.lift_ofMonoid (Y := Y.carrier) (g'.comp f') m).trans
            (MonoidHom.comp_apply g' f' m)
        have hR : ((RegMonoidLang.lift (Y := Y.carrier) g').comp
            (RegMonoidLang.map f')) (RegMonoidLang.ofMonoid m) = g' (f' m) := by
          rw [PreKleeneHom.comp_apply, RegMonoidLang.map_ofMonoid]
          exact RegMonoidLang.lift_ofMonoid (Y := Y.carrier) g' (f' m)
        exact hL.trans hR.symm
      homEquiv_naturality_right := fun {M Y₁ Y₂} f g ↦ MonCat.hom_ext (MonoidHom.ext fun m ↦ by
        let f' : RegMonoidLang M →ₚₖ Y₁.carrier := f
        let g' : Y₁.carrier →ₚₖ Y₂.carrier := g
        change (g'.comp f') (RegMonoidLang.ofMonoid m) = g' (f' (RegMonoidLang.ofMonoid m))
        exact PreKleeneHom.comp_apply g' f' (RegMonoidLang.ofMonoid m)) }

/-- Adjunction `regLangFunctor ⊣ starContKAToCommFunctor` (`\mathcal{L} ⊣ forget`). -/
noncomputable def regLangAdj : regLangFunctor.{u} ⊣ starContKAToCommFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            (CommHom.ofMonoidHom (f : RegLang X.toCommSet →ₚₖ Y.carrier).toMonoidHom).comp
              RegLang.ofHom
          invFun := fun g ↦
            RegLang.lift (Y := Y.carrier)
              (g : CommHom X.toCommSet (monoidToCommSet Y.carrier))
          left_inv := fun f ↦ RegLang.hom_ext fun x ↦ by
            let f' : RegLang X.toCommSet →ₚₖ Y.carrier := f
            have h0 : RegLang.lift (Y := Y.carrier)
                ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) (RegLang.of x) =
                ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x :=
              RegLang.lift_of _ x
            have h1 : ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x =
                CommHom.ofMonoidHom f'.toMonoidHom (RegLang.ofHom x) :=
              CommHom.comp_apply _ _ x
            have h2 : CommHom.ofMonoidHom f'.toMonoidHom (RegLang.ofHom x) =
                f'.toMonoidHom (RegLang.ofHom x) :=
              CommHom.ofMonoidHom_apply (M := RegLang X.toCommSet) (N := Y.carrier)
                f'.toMonoidHom (RegLang.ofHom x)
            exact h0.trans (h1.trans (h2.trans (congrArg f' (RegLang.ofHom_apply x))))
          right_inv := fun g ↦ CommHom.ext (funext fun x ↦ by
            let g' : CommHom X.toCommSet (monoidToCommSet Y.carrier) := g
            let fg : RegLang X.toCommSet →ₚₖ Y.carrier := RegLang.lift (Y := Y.carrier) g'
            have h1 : ((CommHom.ofMonoidHom fg.toMonoidHom).comp RegLang.ofHom) x =
                CommHom.ofMonoidHom fg.toMonoidHom (RegLang.ofHom x) :=
              CommHom.comp_apply _ _ x
            have h2 : CommHom.ofMonoidHom fg.toMonoidHom (RegLang.ofHom x) =
                fg (RegLang.ofHom x) :=
              CommHom.ofMonoidHom_apply (M := RegLang X.toCommSet) (N := Y.carrier)
                fg.toMonoidHom (RegLang.ofHom x)
            have h3 : fg (RegLang.ofHom x) = g' x := by
              rw [RegLang.ofHom_apply]
              exact RegLang.lift_of g' x
            exact h1.trans (h2.trans h3)) }
      homEquiv_naturality_left_symm := fun {X₁ X₂ Y} f g ↦ RegLang.hom_ext fun x ↦ by
        let f' : CommHom X₁.toCommSet X₂.toCommSet := f
        let g' : CommHom X₂.toCommSet (monoidToCommSet Y.carrier) := g
        have hL : RegLang.lift (Y := Y.carrier) (g'.comp f') (RegLang.of x) = g' (f' x) := by
          rw [RegLang.lift_of, CommHom.comp_apply]
        have hR : ((RegLang.lift (Y := Y.carrier) g').comp
            (RegMonoidLang.map (TraceMonoid.map f'))) (RegLang.of x) = g' (f' x) := by
          rw [PreKleeneHom.comp_apply]
          have hm : RegMonoidLang.map (TraceMonoid.map f') (RegLang.of x) = RegLang.of (f' x) := by
            change RegMonoidLang.map (TraceMonoid.map f')
              (RegMonoidLang.ofMonoid (TraceMonoid.of x)) =
              RegMonoidLang.ofMonoid (TraceMonoid.of (f' x))
            rw [RegMonoidLang.map_ofMonoid, TraceMonoid.map_of]
          rw [hm]
          exact RegLang.lift_of g' (f' x)
        exact hL.trans hR.symm
      homEquiv_naturality_right := fun {X Y₁ Y₂} f g ↦ CommHom.ext (funext fun x ↦ by
        let f' : RegLang X.toCommSet →ₚₖ Y₁.carrier := f
        let g' : Y₁.carrier →ₚₖ Y₂.carrier := g
        have hL : ((CommHom.ofMonoidHom (g'.comp f').toMonoidHom).comp RegLang.ofHom) x =
            g' (f' (RegLang.of x)) := by
          have ha : ((CommHom.ofMonoidHom (g'.comp f').toMonoidHom).comp RegLang.ofHom) x =
              CommHom.ofMonoidHom (g'.comp f').toMonoidHom (RegLang.ofHom x) :=
            CommHom.comp_apply _ _ x
          have hb : CommHom.ofMonoidHom (g'.comp f').toMonoidHom (RegLang.ofHom x) =
              (g'.comp f') (RegLang.ofHom x) :=
            CommHom.ofMonoidHom_apply (M := RegLang X.toCommSet) (N := Y₂.carrier)
              (g'.comp f').toMonoidHom (RegLang.ofHom x)
          exact ha.trans (hb.trans ((congrArg (g'.comp f') (RegLang.ofHom_apply x)).trans
            (PreKleeneHom.comp_apply g' f' (RegLang.of x))))
        have hR : ((CommHom.ofMonoidHom g'.toMonoidHom).comp
            ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom)) x =
            g' (f' (RegLang.of x)) := by
          have ha : ((CommHom.ofMonoidHom g'.toMonoidHom).comp
              ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom)) x =
              CommHom.ofMonoidHom g'.toMonoidHom
                (((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x) :=
            CommHom.comp_apply (CommHom.ofMonoidHom g'.toMonoidHom)
              ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x
          have hb0 : CommHom.ofMonoidHom g'.toMonoidHom
              (((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x) =
              g' (((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x) :=
            CommHom.ofMonoidHom_apply (M := Y₁.carrier) (N := Y₂.carrier) g'.toMonoidHom _
          have hc1 : ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x =
              CommHom.ofMonoidHom f'.toMonoidHom (RegLang.ofHom x) :=
            CommHom.comp_apply _ _ x
          have hc2 : CommHom.ofMonoidHom f'.toMonoidHom (RegLang.ofHom x) =
              f' (RegLang.ofHom x) :=
            CommHom.ofMonoidHom_apply (M := RegLang X.toCommSet) (N := Y₁.carrier)
              f'.toMonoidHom _
          have hc : ((CommHom.ofMonoidHom f'.toMonoidHom).comp RegLang.ofHom) x =
              f' (RegLang.of x) :=
            hc1.trans (hc2.trans (congrArg f' (RegLang.ofHom_apply x)))
          exact ha.trans (hb0.trans (congrArg g' hc))
        exact hL.trans hR.symm) }

/-! #### Commutative Forgetful and Free Triangles of Figure 1 (`main.tex:382–430`) -/

theorem starContKAToKA_comp_kaToMonFunctor :
    starContKAToKA.{u} ⋙ kaToMonFunctor.{u} = starContKAToMonFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

theorem starContKAToKA_comp_kaToCommFunctor :
    starContKAToKA.{u} ⋙ kaToCommFunctor.{u} = starContKAToCommFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

theorem kaToPreKA_comp_preKAToMonFunctor :
    kaToPreKA.{u} ⋙ preKAToMonFunctor.{u} = kaToMonFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

theorem kaToPreKA_comp_preKAToCommFunctor :
    kaToPreKA.{u} ⋙ preKAToCommFunctor.{u} = kaToCommFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

theorem preKAToMonFunctor_comp_monoidToCommFunctor :
    preKAToMonFunctor.{u} ⋙ monoidToCommFunctor.{u} = preKAToCommFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

theorem kaToMonFunctor_comp_monoidToCommFunctor :
    kaToMonFunctor.{u} ⋙ monoidToCommFunctor.{u} = kaToCommFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

theorem starContKAToMonFunctor_comp_monoidToCommFunctor :
    starContKAToMonFunctor.{u} ⋙ monoidToCommFunctor.{u} = starContKAToCommFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Exact functor identity `\mathcal{S} ⋙ \mathcal{L}' = \mathcal{L}` (`fig:comm-set-diagram`).
-/
theorem traceMonoidFunctor_comp_regMonoidLangFunctor :
    traceMonoidFunctor.{u} ⋙ regMonoidLangFunctor.{u} = regLangFunctor.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Natural isomorphism `\mathcal{T} ≅ \mathcal{S} ⋙ \mathcal{T}'` in Figure 1. -/
def traceMonoidCompFreePreKAMonoidIso :
    freePreKAFunctor.{u} ≅ traceMonoidFunctor.{u} ⋙ freePreKAMonoidFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := (freePreKAEquivMonoid X.toCommSet).toPreKleeneHom
        inv := (freePreKAEquivMonoid X.toCommSet).symm.toPreKleeneHom
        hom_inv_id := FreePreKA.hom_ext fun x ↦ by
          change ((freePreKAEquivMonoid X.toCommSet).symm.toPreKleeneHom.comp
              (freePreKAEquivMonoid X.toCommSet).toPreKleeneHom) (FreePreKA.of x) =
            (PreKleeneHom.id _) (FreePreKA.of x)
          simp
        inv_hom_id := PresentedAlg.hom_ext fun s ↦ by
          change ((freePreKAEquivMonoid X.toCommSet).toPreKleeneHom.comp
              (freePreKAEquivMonoid X.toCommSet).symm.toPreKleeneHom) (FreePreKAMonoid.of s) =
            (PreKleeneHom.id _) (FreePreKAMonoid.of s)
          simp; rfl })
    (fun {X Y} f ↦ FreePreKA.hom_ext fun x ↦ by
      let f' : CommHom X.toCommSet Y.toCommSet := f
      change ((freePreKAEquivMonoid Y.toCommSet).toPreKleeneHom.comp (FreePreKA.map f'))
          (FreePreKA.of x) =
        ((FreePreKAMonoid.lift (FreePreKAMonoid.of.comp (TraceMonoid.map f'))).comp
          (freePreKAEquivMonoid X.toCommSet).toPreKleeneHom) (FreePreKA.of x)
      simp)

/-- Natural isomorphism `\mathcal{K} ≅ \mathcal{S} ⋙ \mathcal{K}'` in Figure 1. -/
def traceMonoidCompFreeKAMonoidIso :
    freeKAFunctor.{u} ≅ traceMonoidFunctor.{u} ⋙ freeKAMonoidFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := (freeKAEquivMonoid X.toCommSet).toPreKleeneHom
        inv := (freeKAEquivMonoid X.toCommSet).symm.toPreKleeneHom
        hom_inv_id := FreeKA.hom_ext fun x ↦ by
          change ((freeKAEquivMonoid X.toCommSet).symm.toPreKleeneHom.comp
              (freeKAEquivMonoid X.toCommSet).toPreKleeneHom) (FreeKA.of x) =
            (PreKleeneHom.id _) (FreeKA.of x)
          simp
        inv_hom_id := PresentedAlg.hom_ext fun s ↦ by
          change ((freeKAEquivMonoid X.toCommSet).toPreKleeneHom.comp
              (freeKAEquivMonoid X.toCommSet).symm.toPreKleeneHom) (FreeKAMonoid.of s) =
            (PreKleeneHom.id _) (FreeKAMonoid.of s)
          simp; rfl })
    (fun {X Y} f ↦ FreeKA.hom_ext fun x ↦ by
      let f' : CommHom X.toCommSet Y.toCommSet := f
      change ((freeKAEquivMonoid Y.toCommSet).toPreKleeneHom.comp (FreeKA.map f'))
          (FreeKA.of x) =
        ((FreeKAMonoid.lift (FreeKAMonoid.of.comp (TraceMonoid.map f'))).comp
          (freeKAEquivMonoid X.toCommSet).toPreKleeneHom) (FreeKA.of x)
      simp)

/-- Natural isomorphism `\mathcal{L} ≅ \mathcal{S} ⋙ \mathcal{L}'` in Figure 1. -/
def traceMonoidCompRegMonoidLangIso :
    regLangFunctor.{u} ≅ traceMonoidFunctor.{u} ⋙ regMonoidLangFunctor.{u} :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := PreKleeneHom.id _
        inv := PreKleeneHom.id _
        hom_inv_id := by
          change (PreKleeneHom.id _).comp (PreKleeneHom.id _) = PreKleeneHom.id _
          simp
        inv_hom_id := by
          change (PreKleeneHom.id _).comp (PreKleeneHom.id _) = PreKleeneHom.id _
          simp })
    fun {X Y} f ↦ by
      change (PreKleeneHom.id _).comp (RegMonoidLang.map (TraceMonoid.map f)) =
        (RegMonoidLang.map (TraceMonoid.map f)).comp (PreKleeneHom.id _)
      simp

/-! #### Embedding Diagram (`main.tex:443–457`) and Non-Commuting Dashed Arrows -/

/-- Commutativity and injectivity of the canonical embedding diagram
`X ↪ \mathcal{S}X ↪ \mathcal{T}X → \mathcal{K}X → \mathcal{L}X` (`main.tex:443–457`). -/
theorem embedding_diagram_comm (X : CommSet.{u}) :
    (∀ x : X, FreePreKA.ofS (TraceMonoid.of x) = FreePreKA.of x) ∧
      (∀ x : X, FreeKA.ofS (TraceMonoid.of x) = FreeKA.of x) ∧
      (∀ x : X, RegLang.ofS (TraceMonoid.of x) = RegLang.of x) ∧
      (∀ s : TraceMonoid X, FreePreKA.toFreeKA (FreePreKA.ofS s) = FreeKA.ofS s) ∧
      (∀ s : TraceMonoid X, freeKAToRegLang (FreeKA.ofS s) = RegLang.ofS s) ∧
      (∀ e : FreePreKA X, freeKAToRegLang (FreePreKA.toFreeKA e) = langHom e) ∧
      (Function.Injective (@TraceMonoid.of X) ∧
        Function.Injective (@FreePreKA.ofS X) ∧
        Function.Injective (@FreeKA.ofS X) ∧
        Function.Injective (@RegLang.ofS X)) :=
  ⟨FreePreKA.ofS_of, FreeKA.ofS_of, fun _ ↦ rfl, FreePreKA.toFreeKA_ofS, freeKAToRegLang_ofS,
    fun e ↦ (PreKleeneHom.comp_apply freeKAToRegLang FreePreKA.toFreeKA e).symm.trans
      (DFunLike.congr_fun freeKAToRegLang_comp_toFreeKA e),
    TraceMonoid.of_injective, FreePreKA.ofS_injective, FreeKA.ofS_injective,
    RegLang.ofS_injective⟩

/-- `1∗ ≠ 1` in `FreePreKAMonoid M` for every monoid `M`, via the morphism into `KozenPreKA`. -/
theorem kstar_one_freePreKAMonoid_ne_one (M : Type u) [Monoid M] :
    ((1 : FreePreKAMonoid M)∗) ≠ 1 := by
  let f : M →* KozenPreKA :=
    { toFun := fun _ ↦ 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ (mul_one (1 : KozenPreKA)).symm }
  let φ : FreePreKAMonoid M →ₚₖ KozenPreKA := FreePreKAMonoid.lift f
  intro h
  have h1 := congrArg φ h
  rw [φ.map_kstar, map_one] at h1
  exact KozenPreKA.kstar_one_ne_one h1

/-- Non-commutativity of the dashed inclusion `kaToPreKA` with `freeKA`/`freePreKA`: for every
commutable set `X`, `kaToPreKA.obj (freeKAFunctor.obj X)` is not isomorphic in `PreKACat` to
`freePreKAFunctor.obj X` (`fig:comm-set-diagram`, `main.tex:382–402`). -/
theorem isEmpty_kaToPreKA_freeKA_iso_freePreKA (X : CommSet.{u}) :
    IsEmpty (kaToPreKA.obj (freeKAFunctor.obj (CommSetCat.of X)) ≅
      freePreKAFunctor.obj (CommSetCat.of X)) := by
  refine ⟨fun iso ↦ ?_⟩
  let e : FreeKA X ≃ₚₖ FreePreKA X := PreKACat.isoToEquiv iso
  have hk : ((1 : FreePreKA X)∗) = 1 := by
    calc
      ((1 : FreePreKA X)∗) = (e 1)∗ := by rw [map_one e]
      _ = e ((1 : FreeKA X)∗) := (e.map_kstar 1).symm
      _ = e 1 := by rw [kstar_one]
      _ = 1 := map_one e
  exact kstar_one_freePreKA_ne_one X hk

/-- Functorial form: `freeKAFunctor ⋙ kaToPreKA` is not naturally isomorphic to `freePreKAFunctor`.
-/
theorem not_nonempty_freeKA_comp_kaToPreKA_iso_freePreKA :
    ¬ Nonempty (freeKAFunctor.{u} ⋙ kaToPreKA.{u} ≅ freePreKAFunctor.{u}) := by
  rintro ⟨η⟩
  exact (isEmpty_kaToPreKA_freeKA_iso_freePreKA (CommSet.discrete PEmpty.{u + 1})).false
    (η.app (CommSetCat.of (CommSet.discrete PEmpty.{u + 1})))

/-- Non-commutativity of the dashed inclusion `kaToPreKA` on monoids: `kaToPreKA.obj
(freeKAMonoidFunctor.obj M)` is not isomorphic in `PreKACat` to `freePreKAMonoidFunctor.obj M`. -/
theorem isEmpty_kaToPreKA_freeKAMonoid_iso_freePreKAMonoid (M : Type u) [Monoid M] :
    IsEmpty (kaToPreKA.obj (freeKAMonoidFunctor.obj (MonCat.of M)) ≅
      freePreKAMonoidFunctor.obj (MonCat.of M)) := by
  refine ⟨fun iso ↦ ?_⟩
  let e : FreeKAMonoid M ≃ₚₖ FreePreKAMonoid M := PreKACat.isoToEquiv iso
  have hk : ((1 : FreePreKAMonoid M)∗) = 1 := by
    calc
      ((1 : FreePreKAMonoid M)∗) = (e 1)∗ := by rw [map_one e]
      _ = e ((1 : FreeKAMonoid M)∗) := (e.map_kstar 1).symm
      _ = e 1 := by rw [kstar_one]
      _ = 1 := map_one e
  exact kstar_one_freePreKAMonoid_ne_one M hk

/-- Functorial form: `freeKAMonoidFunctor ⋙ kaToPreKA` is not naturally isomorphic to
`freePreKAMonoidFunctor`. -/
theorem not_nonempty_freeKAMonoid_comp_kaToPreKA_iso_freePreKAMonoid :
    ¬ Nonempty (freeKAMonoidFunctor.{u} ⋙ kaToPreKA.{u} ≅ freePreKAMonoidFunctor.{u}) := by
  rintro ⟨η⟩
  exact (isEmpty_kaToPreKA_freeKAMonoid_iso_freePreKAMonoid PUnit.{u + 1}).false
    (η.app (MonCat.of PUnit.{u + 1}))

end CategoricalDiagrams

end Papers.arxiv_2411_15979
