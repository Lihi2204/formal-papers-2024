module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain theory in univalent
   foundations I: Directed complete posets and Scott's $D_\infty$", arXiv:2407.06952 (v1),
   https://arxiv.org/abs/2407.06952v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06952.ScottContinuous

/-!
# Lifting of Sets and dcpos

Formalizes Section 5 (`sec:lifting`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.NatBot`, `Papers.arxiv_2407_06952.natBotPoset`,
  `Papers.arxiv_2407_06952.IsOmegaComplete`, `Papers.arxiv_2407_06952.LPO`,
  `Papers.arxiv_2407_06952.flat_nat_omegaComplete_implies_LPO`,
  `Papers.arxiv_2407_06952.flat_nat_dcpo_implies_LPO`: constructive taboo showing that
  $\omega$-completeness (or $\mathcal{U}_0$-directed completeness) of the flat poset
  $\mathbb{N}_\bot$ implies Bishop's Limited Principle of Omniscience (`LPO`).
- `Papers.arxiv_2407_06952.Lifting`, `Papers.arxiv_2407_06952.Lifting.eta`,
  `Papers.arxiv_2407_06952.Lifting.bot`: the lifting $\mathcal{L}_{\mathcal{V}}(X)$ of a type
  `X`, its unit $\eta_X$, and its least element $\bot$.
- `Papers.arxiv_2407_06952.LEM`, `Papers.arxiv_2407_06952.Lifting.elimSumUnit`,
  `Papers.arxiv_2407_06952.lem_implies_lifting_bijective`,
  `Papers.arxiv_2407_06952.lifting_bijective_iff_lem`,
  `Papers.arxiv_2407_06952.lifting_equiv_iff_lem`: characterization of excluded middle via the
  canonical map $X + \mathbf{1} \to \mathcal{L}_{\mathcal{V}}(X)$.
- `Papers.arxiv_2407_06952.lifting_eq_iff`: equality characterization for partial elements.
- `Papers.arxiv_2407_06952.Lifting.kleisli`, `Papers.arxiv_2407_06952.Lifting.kleisli_eta`,
  `Papers.arxiv_2407_06952.Lifting.kleisli_comp_eta`,
  `Papers.arxiv_2407_06952.Lifting.kleisli_assoc`, `Papers.arxiv_2407_06952.Lifting.map`,
  `Papers.arxiv_2407_06952.Lifting.map_eq_kleisli`: monad and functor structure on `Lifting`.
- `Papers.arxiv_2407_06952.Lifting.le`, `Papers.arxiv_2407_06952.Lifting.leVerbose`,
  `Papers.arxiv_2407_06952.Lifting.leEquivVerbose`, `Papers.arxiv_2407_06952.Lifting.poset`,
  `Papers.arxiv_2407_06952.Lifting.pointedDCPO`,
  `Papers.arxiv_2407_06952.Lifting.isLocallySmall`,
  `Papers.arxiv_2407_06952.Lifting.kleisliHom`,
  `Papers.arxiv_2407_06952.Lifting.eq_propSup_eta`, `Papers.arxiv_2407_06952.Lifting.liftHom`,
  `Papers.arxiv_2407_06952.Lifting.liftHom_strict`,
  `Papers.arxiv_2407_06952.Lifting.liftHom_eta`,
  `Papers.arxiv_2407_06952.Lifting.liftHom_unique`: the pointed $\mathcal{V}$-dcpo structure
  and freeness of `Lifting` on a set.
- `Papers.arxiv_2407_06952.Lifting.dcpoLe`, `Papers.arxiv_2407_06952.Lifting.dcpoPoset`,
  `Papers.arxiv_2407_06952.Lifting.dcpoPointedDCPO`,
  `Papers.arxiv_2407_06952.Lifting.dcpoPointedDCPO_isLocallySmall`,
  `Papers.arxiv_2407_06952.Lifting.dcpoLiftHom`,
  `Papers.arxiv_2407_06952.Lifting.dcpoLiftHom_strict`,
  `Papers.arxiv_2407_06952.Lifting.dcpoLiftHom_eta`,
  `Papers.arxiv_2407_06952.Lifting.dcpoLiftHom_unique`: the pointed $\mathcal{V}$-dcpo
  structure and freeness of `Lifting` on a $\mathcal{V}$-dcpo.

## Source correspondence

- `part-1.tex`, Section 5:
  - Proposition 5.1: `NatBot`, `natBotPoset`, `IsOmegaComplete`, `LPO`,
    `flat_nat_omegaComplete_implies_LPO`, `flat_nat_dcpo_implies_LPO`
  - Definitions 5.3–5.6: `Lifting`, `Lifting.eta`, `Lifting.bot`
  - Proposition 5.7: `LEM`, `Lifting.elimSumUnit`,
    `lem_implies_lifting_bijective`, `lifting_bijective_iff_lem`, `lifting_equiv_iff_lem`
  - Lemma 5.8: `lifting_eq_iff`
  - Theorem 5.10: `Lifting.kleisli`, `Lifting.kleisli_eta`,
    `Lifting.kleisli_comp_eta`, `Lifting.kleisli_assoc`
  - Definition 5.13: `Lifting.map`, `Lifting.map_eq_kleisli`
  - Proposition 5.14: `Lifting.le`, `Lifting.leVerbose`,
    `Lifting.leEquivVerbose`, `Lifting.poset`
  - Proposition 5.15: `Lifting.pointedDCPO`,
    `Lifting.isLocallySmall`
  - Proposition 5.16: `Lifting.kleisliHom`
  - Lemma 5.17: `Lifting.eq_propSup_eta`
  - Theorem 5.18: `Lifting.liftHom`, `Lifting.liftHom_strict`,
    `Lifting.liftHom_eta`, `Lifting.liftHom_unique`
  - Proposition 5.19: `Lifting.dcpoLe`, `Lifting.dcpoPoset`
  - Proposition 5.20: `Lifting.dcpoPointedDCPO`,
    `Lifting.dcpoPointedDCPO_isLocallySmall`
  - Theorem 5.21: `Lifting.dcpoLiftHom`,
    `Lifting.dcpoLiftHom_strict`, `Lifting.dcpoLiftHom_eta`, `Lifting.dcpoLiftHom_unique`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

universe v u t u₁ u₂ u₃ t₁ t₂ t₃ u' t'

/-! ### Constructive Taboo for the Flat Natural Numbers -/

/-- The flat carrier $\mathbb{N}_\bot = \mathbb{N} + \mathbf{1}$. -/
abbrev NatBot : Type :=
  ℕ ⊕ Unit

/-- The flat partial order on $\mathbb{N}_\bot$ where `Sum.inr ()` is least and distinct natural
numbers are incomparable. -/
def natBotPoset : PosetU.{0, 0} where
  Carrier := NatBot
  le x y :=
    ⟨match x, y with
      | Sum.inr _, _ => True
      | Sum.inl m, Sum.inl n => m = n
      | Sum.inl _, Sum.inr _ => False⟩
  le_refl x := by
    cases x with
    | inl _ => rfl
    | inr _ => trivial
  le_trans {x y z} hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm {x y} hxy hyx := by
    cases x <;> cases y <;> simp_all

/-- A poset is $\omega$-complete if every $\omega$-chain `x : ℕ → P` has a supremum. -/
def IsOmegaComplete (P : PosetU.{u, t}) : Prop :=
  ∀ x : ℕ → P, IsChain x → ∃ s : P, IsSupremum x s

/-- Bishop's Limited Principle of Omniscience (LPO): for every binary sequence `α : ℕ → Bool`,
existence of an index `n` with `α n = true` is decidable. -/
def LPO : Prop :=
  ∀ α : ℕ → Bool, (∃ n : ℕ, α n = true) ∨ ¬ (∃ n : ℕ, α n = true)

private def leastTrue (α : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if α 0 then some 0 else none
  | n + 1 =>
    match leastTrue α n with
    | some k => some k
    | none => if α (n + 1) then some (n + 1) else none

private theorem leastTrue_spec (α : ℕ → Bool) :
    ∀ n : ℕ,
      (∀ k : ℕ, leastTrue α n = some k → k ≤ n ∧ α k = true) ∧
      (leastTrue α n = none → ∀ m ≤ n, α m = false)
  | 0 => by
    dsimp [leastTrue]
    split_ifs with h
    · exact ⟨fun k hk ↦ ⟨Option.some.inj hk ▸ Nat.le_refl 0, Option.some.inj hk ▸ h⟩,
        fun hne ↦ by contradiction⟩
    · refine ⟨fun k hk ↦ by contradiction, fun _ m hm ↦ ?_⟩
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact Bool.eq_false_iff.mpr h
  | n + 1 => by
    have ih := leastTrue_spec α n
    change
      (∀ k : ℕ,
        (match leastTrue α n with
          | some k => some k
          | none => if α (n + 1) then some (n + 1) else none) = some k →
        k ≤ n + 1 ∧ α k = true) ∧
      ((match leastTrue α n with
          | some k => some k
          | none => if α (n + 1) then some (n + 1) else none) = none →
        ∀ m ≤ n + 1, α m = false)
    cases hlt : leastTrue α n with
    | some k₀ =>
      refine ⟨fun k hk ↦ ?_, fun hne ↦ by contradiction⟩
      obtain rfl : k₀ = k := Option.some.inj hk
      exact ⟨Nat.le_succ_of_le (ih.1 k₀ hlt).1, (ih.1 k₀ hlt).2⟩
    | none =>
      split_ifs with h
      · refine ⟨fun k hk ↦ ?_, fun hne ↦ by contradiction⟩
        obtain rfl : n + 1 = k := Option.some.inj hk
        exact ⟨Nat.le_refl _, h⟩
      · refine ⟨fun k hk ↦ by contradiction, fun _ m hm ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hm with rfl | hmn
        · exact Bool.eq_false_iff.mpr h
        · exact ih.2 hlt m (Nat.lt_succ_iff.mp hmn)

private def lpoChain (α : ℕ → Bool) (n : ℕ) : natBotPoset :=
  match leastTrue α n with
  | some k => Sum.inl k
  | none => Sum.inr ()

private theorem isChain_lpoChain (α : ℕ → Bool) : IsChain (lpoChain α) := by
  intro n
  change (natBotPoset.le (lpoChain α n) (lpoChain α (n + 1))).holds
  simp only [lpoChain, leastTrue]
  cases leastTrue α n with
  | none => trivial
  | some k => rfl

/-- If the flat poset $\mathbb{N}_\bot$ is $\omega$-complete, then LPO holds. -/
theorem flat_nat_omegaComplete_implies_LPO (h : IsOmegaComplete natBotPoset) : LPO := by
  intro α
  rcases h (lpoChain α) (isChain_lpoChain α) with ⟨s, hs⟩
  cases s with
  | inl k =>
    left
    refine ⟨k, ?_⟩
    by_cases hk : α k = true
    · exact hk
    · have hk_false : α k = false := Bool.eq_false_iff.mpr hk
      have hbot_ub : IsUpperBound (lpoChain α) (Sum.inr () : natBotPoset) := by
        intro n
        have hn : (natBotPoset.le (lpoChain α n) (Sum.inl k)).holds := hs.1 n
        simp only [lpoChain] at hn ⊢
        cases hlt : leastTrue α n with
        | none => trivial
        | some m =>
          rw [hlt] at hn
          change m = k at hn
          subst hn
          have htrue : α m = true := (leastTrue_spec α n).1 m hlt |>.2
          rw [htrue] at hk_false
          contradiction
      exact False.elim (hs.2 (Sum.inr ()) hbot_ub)
  | inr _ =>
    right
    rintro ⟨n, hn⟩
    have hspec := leastTrue_spec α n
    cases hlt : leastTrue α n with
    | none =>
      have hfalse := hspec.2 hlt n (Nat.le_refl n)
      rw [hn] at hfalse
      contradiction
    | some k =>
      have hle : (natBotPoset.le (lpoChain α n) (Sum.inr ())).holds := hs.1 n
      simp only [lpoChain, hlt] at hle
      exact hle

/-- Every $\mathcal{U}_0$-dcpo is $\omega$-complete. -/
theorem DCPO.isOmegaComplete (D : DCPO.{0, u, t}) : IsOmegaComplete D.toPosetU :=
  fun x hx ↦ ⟨D.chainSup x hx, D.isSupremum_chainSup x hx⟩

/-- If the flat poset $\mathbb{N}_\bot$ is $\mathcal{U}_0$-directed complete, then LPO holds. -/
theorem flat_nat_dcpo_implies_LPO (h : DCPO.DirectedCompleteWitness.{0} natBotPoset) : LPO := by
  let D : DCPO.{0, 0, 0} :=
    { toPosetU := natBotPoset
      sup := fun α hα ↦ (h α hα).1
      le_sup := fun α hα ↦ (h α hα).2.1
      sup_le := fun α hα ↦ (h α hα).2.2 }
  exact flat_nat_omegaComplete_implies_LPO D.isOmegaComplete

/-! ### Lifting of a Type and Characterization of Excluded Middle -/

/-- The lifting $\mathcal{L}_{\mathcal{V}}(X) \equiv \Sigma_{P : \Omega_{\mathcal{V}}} (P \to X)$
of partial elements of `X : Type u` with respect to universe `v`. -/
@[ext]
structure Lifting (X : Type u) : Type (max (v + 1) u) where
  /-- Proposition witnessing that the partial element is defined. -/
  isDefined : PropU.{v}
  /-- Value of the partial element when defined. -/
  value : isDefined.Carrier → X

namespace Lifting

/-- The unit map $\eta_X : X \to \mathcal{L}_{\mathcal{V}}(X)$ embedding total elements as
defined partial elements. -/
def eta {X : Type u} (x : X) : Lifting.{v, u} X where
  isDefined := PropU.top.{v}
  value _ := x

/-- The least (undefined) partial element $\bot : \mathcal{L}_{\mathcal{V}}(X)$. -/
def bot (X : Type u) : Lifting.{v, u} X where
  isDefined := PropU.bot.{v}
  value h := False.elim h.down.down

/-- Canonical map
$[\eta, \mathrm{const}_\bot] : X + \mathbf{1} \to \mathcal{L}_{\mathcal{V}}(X)$. -/
def elimSumUnit {X : Type u} : X ⊕ Unit → Lifting.{v, u} X
  | Sum.inl x => eta x
  | Sum.inr _ => bot X

end Lifting

/-- Equality characterization for partial elements: `l = m` if and only if
`l.isDefined.holds ↔ m.isDefined.holds` and `l.value` agrees with `m.value` on all proofs. -/
theorem lifting_eq_iff {X : Type u} (l m : Lifting.{v, u} X) :
    l = m ↔
      (l.isDefined.holds ↔ m.isDefined.holds) ∧
        ∀ (hl : l.isDefined.Carrier) (hm : m.isDefined.Carrier), l.value hl = m.value hm := by
  constructor
  · rintro rfl
    exact ⟨Iff.rfl, fun hl hm ↦ congrArg l.value (Subsingleton.elim hl hm)⟩
  · rintro ⟨hiff, hval⟩
    cases l with
    | mk dl vl =>
      cases m with
      | mk dm vm =>
        cases dl with
        | mk pl =>
          cases dm with
          | mk pm =>
            obtain rfl : pl = pm := propext hiff
            congr 1
            funext hp
            exact hval hp hp

/-- Excluded middle in universe `v`: every proposition in `PropU.{v}` satisfies `P ∨ ¬ P`. -/
def LEM : Prop :=
  ∀ P : PropU.{v}, P.holds ∨ ¬ P.holds

private theorem lifting_elimSumUnit_injective {X : Type u} :
    Function.Injective (Lifting.elimSumUnit.{v, u} (X := X)) := by
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have h := (lifting_eq_iff _ _).mp hab
      exact congrArg Sum.inl (h.2 ⟨⟨trivial⟩⟩ ⟨⟨trivial⟩⟩)
    | inr _ =>
      have h := ((lifting_eq_iff _ _).mp hab).1.mp trivial
      exact False.elim h
  | inr _ =>
    cases b with
    | inl y =>
      have h := ((lifting_eq_iff _ _).mp hab).1.mpr trivial
      exact False.elim h
    | inr _ => rfl

/-- If excluded middle in universe `v` holds, then `Lifting.elimSumUnit` is bijective. -/
theorem lem_implies_lifting_bijective {X : Type u} (hLEM : LEM.{v}) :
    Function.Bijective (Lifting.elimSumUnit.{v, u} (X := X)) := by
  refine ⟨lifting_elimSumUnit_injective, fun l ↦ ?_⟩
  rcases hLEM l.isDefined with hp | hnp
  · refine ⟨Sum.inl (l.value ⟨⟨hp⟩⟩), (lifting_eq_iff _ _).mpr ?_⟩
    refine ⟨⟨fun _ ↦ hp, fun _ ↦ trivial⟩, fun _ q ↦ ?_⟩
    exact congrArg l.value (Subsingleton.elim ⟨⟨hp⟩⟩ q)
  · refine ⟨Sum.inr (), (lifting_eq_iff _ _).mpr ?_⟩
    refine ⟨⟨False.elim, hnp⟩, fun p _ ↦ False.elim p.down.down⟩

/-- `Lifting.elimSumUnit` is bijective for every `X : Type u` if and only if excluded middle in
universe `v` holds. -/
theorem lifting_bijective_iff_lem :
    (∀ X : Type u, Function.Bijective (Lifting.elimSumUnit.{v, u} (X := X))) ↔ LEM.{v} := by
  constructor
  · intro hbij P
    have hsurj := (hbij PUnit.{u + 1}).2
    let l : Lifting.{v, u} PUnit.{u + 1} := ⟨P, fun _ ↦ PUnit.unit⟩
    rcases hsurj l with ⟨a, ha⟩
    cases a with
    | inl _ =>
      left
      exact ((lifting_eq_iff _ _).mp ha).1.mp trivial
    | inr _ =>
      right
      exact ((lifting_eq_iff _ _).mp ha).1.mpr
  · intro hLEM _
    exact lem_implies_lifting_bijective hLEM

/-- `Lifting.elimSumUnit` is an equivalence for every `X : Type u` if and only if excluded middle
in universe `v` holds. -/
theorem lifting_equiv_iff_lem :
    (∀ X : Type u, ∃ e : X ⊕ Unit ≃ Lifting.{v, u} X, ⇑e = Lifting.elimSumUnit) ↔ LEM.{v} := by
  constructor
  · intro h
    refine lifting_bijective_iff_lem.mp fun X ↦ ?_
    rcases h X with ⟨e, he⟩
    exact he ▸ e.bijective
  · intro hLEM X
    exact ⟨Equiv.ofBijective _ (lem_implies_lifting_bijective hLEM), rfl⟩

/-! ### Monad and Functor Structure on Lifting -/

namespace Lifting

/-- Kleisli extension $f^\# : \mathcal{L}_{\mathcal{V}}(X) \to \mathcal{L}_{\mathcal{V}}(Y)$
of a function $f : X \to \mathcal{L}_{\mathcal{V}}(Y)$. -/
def kleisli {X : Type u₁} {Y : Type u₂}
    (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X) : Lifting.{v, u₂} Y where
  isDefined := ⟨∃ p : l.isDefined.Carrier, (f (l.value p)).isDefined.holds⟩
  value h :=
    let hp : l.isDefined.Carrier := ⟨⟨let ⟨p, _⟩ := h.down.down; p.down.down⟩⟩
    let hq : (f (l.value hp)).isDefined.Carrier :=
      ⟨⟨let ⟨p, hq⟩ := h.down.down; Subsingleton.elim p hp ▸ hq⟩⟩
    (f (l.value hp)).value hq

/-- Left unit law for the lifting monad: $\eta_X^\#(l) = l$. -/
@[simp]
theorem kleisli_eta {X : Type u} (l : Lifting.{v, u} X) :
    kleisli eta l = l := by
  refine (lifting_eq_iff _ _).mpr ⟨?_, fun hl hm ↦ ?_⟩
  · exact ⟨fun ⟨p, _⟩ ↦ p.down.down, fun h ↦ ⟨⟨⟨h⟩⟩, trivial⟩⟩
  · exact congrArg l.value (Subsingleton.elim _ hm)

/-- Right unit law for the lifting monad: $f^\#(\eta_X(x)) = f(x)$. -/
@[simp]
theorem kleisli_comp_eta {X : Type u₁} {Y : Type u₂}
    (f : X → Lifting.{v, u₂} Y) (x : X) :
    kleisli f (eta x) = f x := by
  refine (lifting_eq_iff _ _).mpr ⟨?_, fun hl hm ↦ ?_⟩
  · exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨⟨trivial⟩⟩, h⟩⟩
  · exact congrArg (f x).value (Subsingleton.elim _ hm)

/-- Associativity law for the lifting monad: $(g^\# \circ f)^\#(l) = g^\#(f^\#(l))$. -/
theorem kleisli_assoc {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    (f : X → Lifting.{v, u₂} Y) (g : Y → Lifting.{v, u₃} Z) (l : Lifting.{v, u₁} X) :
    kleisli (kleisli g ∘ f) l = kleisli g (kleisli f l) := by
  refine (lifting_eq_iff _ _).mpr ⟨?_, fun hl hm ↦ ?_⟩
  · constructor
    · rintro ⟨p, q, r⟩
      exact ⟨⟨⟨p, q.down.down⟩⟩, r⟩
    · rintro ⟨⟨⟨p, q⟩⟩, r⟩
      exact ⟨p, ⟨⟨q⟩⟩, r⟩
  · rcases hl.down.down with ⟨p, q, r⟩
    rcases hm.down.down with ⟨⟨⟨p', q'⟩⟩, r'⟩
    obtain rfl : p = p' := Subsingleton.elim p p'
    dsimp [kleisli]

/-- Functorial action $\mathcal{L}_{\mathcal{V}}(f)(P, \varphi) \equiv (P, f \circ \varphi)$ on
functions $f : X \to Y$. -/
def map {X : Type u₁} {Y : Type u₂} (f : X → Y) (l : Lifting.{v, u₁} X) : Lifting.{v, u₂} Y where
  isDefined := l.isDefined
  value p := f (l.value p)

/-- Characterization of functorial action via Kleisli extension:
$\mathcal{L}_{\mathcal{V}}(f) = (\eta_Y \circ f)^\#$. -/
theorem map_eq_kleisli {X : Type u₁} {Y : Type u₂}
    (f : X → Y) (l : Lifting.{v, u₁} X) :
    map f l = kleisli (eta ∘ f) l := by
  refine (lifting_eq_iff _ _).mpr ⟨?_, fun hl hm ↦ ?_⟩
  · exact ⟨fun h ↦ ⟨⟨⟨h⟩⟩, trivial⟩, fun ⟨p, _⟩ ↦ p.down.down⟩
  · exact congrArg (f ∘ l.value) (Subsingleton.elim hl _)

/-! ### Partial Order and Pointed dcpo Structure on Lifting of a Set -/

/-- Partial order relation $l \sqsubseteq m \equiv \mathrm{is\text{-}defined}(l) \to l = m$ on
$\mathcal{L}_{\mathcal{V}}(X)$, taking truth values in `PropU.{max (v + 1) u}`. -/
def le {X : Type u} (l m : Lifting.{v, u} X) : PropU.{max (v + 1) u} :=
  ⟨l.isDefined.holds → l = m⟩

/-- Verbose partial order relation
$(P, \varphi) \sqsubseteq' (Q, \psi) \equiv \Sigma_{f : P \to Q} (\varphi \sim \psi \circ f)$
on $\mathcal{L}_{\mathcal{V}}(X)$, taking values in `Type (max v u)`. -/
def leVerbose {X : Type u} (l m : Lifting.{v, u} X) : Type (max v u) :=
  Σ f : l.isDefined.Carrier → m.isDefined.Carrier,
    ∀ p : l.isDefined.Carrier, ULift.{u} (PLift (l.value p = m.value (f p)))

/-- Equivalence between `(Lifting.le l m).Carrier` and `Lifting.leVerbose l m`. -/
def leEquivVerbose {X : Type u} (l m : Lifting.{v, u} X) :
    (le l m).Carrier ≃ leVerbose l m where
  toFun h :=
    ⟨fun p ↦ ⟨⟨((lifting_eq_iff l m).mp (h.down.down p.down.down)).1.mp p.down.down⟩⟩,
      fun p ↦ ⟨⟨((lifting_eq_iff l m).mp (h.down.down p.down.down)).2 p _⟩⟩⟩
  invFun
    | ⟨f, hf⟩ =>
      ⟨⟨fun hl ↦ (lifting_eq_iff l m).mpr
        ⟨⟨fun h ↦ (f ⟨⟨h⟩⟩).down.down, fun _ ↦ hl⟩,
          fun p q ↦ (hf p).down.down.trans (congrArg m.value (Subsingleton.elim (f p) q))⟩⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv := fun ⟨f, hf⟩ ↦ by
    have hsub : Subsingleton (leVerbose l m) := by
      refine ⟨fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ ↦ ?_⟩
      obtain rfl : f₁ = f₂ := funext fun p ↦ Subsingleton.elim (f₁ p) (f₂ p)
      congr 1
      funext p
      exact Subsingleton.elim (h₁ p) (h₂ p)
    exact @Subsingleton.elim _ hsub _ _

/-- The poset structure on $\mathcal{L}_{\mathcal{V}}(X)$ for a type `X : Type u`. -/
def poset (X : Type u) : PosetU.{max (v + 1) u, max (v + 1) u} where
  Carrier := Lifting.{v, u} X
  le := le
  le_refl _ _ := rfl
  le_trans {l m n} hlm hmn hl :=
    have eq1 : l = m := hlm hl
    eq1.trans (hmn (eq1 ▸ hl))
  le_antisymm {l m} hlm hml := by
    refine (lifting_eq_iff l m).mpr ⟨?_, fun hl hm ↦ ?_⟩
    · exact ⟨fun hl ↦ (hlm hl) ▸ hl, fun hm ↦ (hml hm) ▸ hm⟩
    · obtain rfl : l = m := hlm hl.down.down
      exact congrArg l.value (Subsingleton.elim hl hm)

/-- Directed supremum in `Lifting.poset X`. -/
noncomputable def directedSup {X : Type u} {I : Type v}
    (α : I → poset.{v, u} X) (hα : IsDirected α) : Lifting.{v, u} X where
  isDefined := ⟨∃ i : I, (α i).isDefined.holds⟩
  value h :=
    let Φ : (Σ i : I, (α i).isDefined.Carrier) → X := fun ⟨i, q⟩ ↦ (α i).value q
    have hconst : ∀ x₁ x₂ : (Σ i : I, (α i).isDefined.Carrier), Φ x₁ = Φ x₂ := by
      rintro ⟨i, p⟩ ⟨j, q⟩
      rcases hα.2 i j with ⟨k, hik, hjk⟩
      have eq1 : α i = α k := hik p.down.down
      have eq2 : α j = α k := hjk q.down.down
      have eq12 : α i = α j := eq1.trans eq2.symm
      exact ((lifting_eq_iff (α i) (α j)).mp eq12).2 p q
    let t : Trunc (Σ i : I, (α i).isDefined.Carrier) :=
      Trunc.mk ⟨h.down.down.choose, ⟨⟨h.down.down.choose_spec⟩⟩⟩
    truncRecOfConst (isSet_of_type X) Φ hconst t

/-- For a type `X : Type u`, the lifting $\mathcal{L}_{\mathcal{V}}(X)$ forms a pointed
$\mathcal{V}$-dcpo in `PointedDCPO.{v, max (v + 1) u, max (v + 1) u}`. -/
noncomputable def pointedDCPO (X : Type u) :
    PointedDCPO.{v, max (v + 1) u, max (v + 1) u} where
  toPosetU := poset.{v, u} X
  sup α hα := directedSup α hα
  le_sup {I} α hα j hj := by
    refine (lifting_eq_iff (α j) (directedSup α hα)).mpr ⟨?_, fun q p ↦ ?_⟩
    · exact ⟨fun h ↦ ⟨j, h⟩, fun _ ↦ hj⟩
    · dsimp [directedSup]
      rcases hα.2 j p.down.down.choose with ⟨m, hjm, hkm⟩
      have eq_jk : α j = α p.down.down.choose :=
        (hjm hj).trans (hkm p.down.down.choose_spec).symm
      exact ((lifting_eq_iff (α j) (α p.down.down.choose)).mp eq_jk).2 q _
  sup_le {I} α hα y hy hsup := by
    rcases hsup with ⟨i, hi⟩
    have eq1 : α i = directedSup α hα := by
      refine (lifting_eq_iff (α i) (directedSup α hα)).mpr ⟨?_, fun q p ↦ ?_⟩
      · exact ⟨fun h ↦ ⟨i, h⟩, fun _ ↦ hi⟩
      · dsimp [directedSup]
        rcases hα.2 i p.down.down.choose with ⟨m, him, hkm⟩
        have eq_ik : α i = α p.down.down.choose :=
          (him hi).trans (hkm p.down.down.choose_spec).symm
        exact ((lifting_eq_iff (α i) (α p.down.down.choose)).mp eq_ik).2 q _
    exact eq1.symm.trans (hy i hi)
  bot := bot X
  bot_le _ h := False.elim h

/-- When `X : Type v`, the pointed $\mathcal{V}$-dcpo `Lifting.pointedDCPO.{v, v} X` is locally
small. -/
def isLocallySmall (X : Type v) : (pointedDCPO.{v, v} X).toDCPO.IsLocallySmall :=
  fun l m ↦ ⟨leVerbose.{v, v} l m, (leEquivVerbose.{v, v} l m).symm⟩

/-! ### Scott Continuity of Kleisli Extension and Freeness on Sets -/

private theorem kleisli_monotone {X : Type u₁} {Y : Type u₂}
    (f : X → Lifting.{v, u₂} Y) :
    ∀ ⦃l m : Lifting.{v, u₁} X⦄, (le l m).holds → (le (kleisli f l) (kleisli f m)).holds := by
  intro l m hlm ⟨p, _⟩
  obtain rfl : l = m := hlm p.down.down
  rfl

/-- The Kleisli extension $f^\# : \mathcal{L}_{\mathcal{V}}(X) \to \mathcal{L}_{\mathcal{V}}(Y)$
is Scott continuous for any function $f : X \to \mathcal{L}_{\mathcal{V}}(Y)$. -/
noncomputable def kleisliHom {X : Type u₁} {Y : Type u₂} (f : X → Lifting.{v, u₂} Y) :
    DCPOHom (pointedDCPO.{v, u₁} X).toDCPO (pointedDCPO.{v, u₂} Y).toDCPO where
  toFun := kleisli f
  continuous := by
    have hmono : @Monotone (pointedDCPO.{v, u₁} X).toDCPO (pointedDCPO.{v, u₂} Y).toDCPO
        inferInstance inferInstance (kleisli f) :=
      fun _ _ hlm ↦ kleisli_monotone f hlm
    refine (@isScottContinuous_iff_le_sup
        (pointedDCPO.{v, u₁} X).toDCPO (pointedDCPO.{v, u₂} Y).toDCPO
        (kleisli f) hmono).mpr fun {I} α hα ↦ ?_
    rintro ⟨p, hp⟩
    rcases p.down.down with ⟨i, hi⟩
    have eq_sup : α i = (pointedDCPO.{v, u₁} X).sup α hα :=
      (pointedDCPO.{v, u₁} X).le_sup α hα i hi
    have hki : kleisli f (α i) = kleisli f ((pointedDCPO.{v, u₁} X).sup α hα) :=
      congrArg (kleisli f) eq_sup
    have hdef : (kleisli f (α i)).isDefined.holds := hki ▸ ⟨p, hp⟩
    have hle : kleisli f (α i) =
        (pointedDCPO.{v, u₂} Y).sup (kleisli f ∘ α) (hα.image hmono) :=
      (pointedDCPO.{v, u₂} Y).le_sup (kleisli f ∘ α) (hα.image hmono) i hdef
    exact hki.symm.trans hle

@[simp]
theorem kleisliHom_apply {X : Type u₁} {Y : Type u₂}
    (f : X → Lifting.{v, u₂} Y) (l : Lifting.{v, u₁} X) :
    kleisliHom f l = kleisli f l :=
  rfl

/-- Every partial element $(P, \varphi) : \mathcal{L}_{\mathcal{V}}(X)$ is equal to the
propositional supremum $\bigvee_{p : P} \eta_X(\varphi(p))$ in `Lifting.pointedDCPO X`. -/
theorem eq_propSup_eta {X : Type u} (l : Lifting.{v, u} X) :
    l = (pointedDCPO.{v, u} X).propSup (fun p : l.isDefined.Carrier ↦ eta (l.value p)) := by
  let D := pointedDCPO.{v, u} X
  let α : l.isDefined.Carrier → D := fun p ↦ eta (l.value p)
  let s := D.propSup α
  refine D.le_antisymm (x := l) (y := s) ?_ ?_
  · intro hl
    let p : l.isDefined.Carrier := ⟨⟨hl⟩⟩
    have h1 : (D.le (eta (l.value p)) s).holds := (D.isSupremum_propSup α).1 p
    have h2 : l = eta (l.value p) := by
      refine (lifting_eq_iff l (eta (l.value p))).mpr ⟨?_, fun q _ ↦ ?_⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hl⟩
      · exact congrArg l.value (Subsingleton.elim q p)
    rw [← h2] at h1
    exact h1 hl
  · refine (D.isSupremum_propSup α).2 l fun p ↦ ?_
    have h : eta (l.value p) = l := by
      refine (lifting_eq_iff (eta (l.value p)) l).mpr ⟨?_, fun _ q ↦ ?_⟩
      · exact ⟨fun _ ↦ p.down.down, fun _ ↦ trivial⟩
      · exact congrArg l.value (Subsingleton.elim p q)
    exact h ▸ D.le_refl l

/-- Underlying function of `Lifting.liftHom`. -/
def liftHomFun {X : Type u} (D : PointedDCPO.{v, u', t'}) (f : X → D)
    (l : Lifting.{v, u} X) : D :=
  D.propSup (fun p : l.isDefined.Carrier ↦ f (l.value p))

private theorem liftHomFun_monotone {X : Type u} (D : PointedDCPO.{v, u', t'}) (f : X → D) :
    @Monotone (pointedDCPO.{v, u} X).toDCPO D.toDCPO
      inferInstance inferInstance (liftHomFun D f) := by
  intro l m hlm
  refine (D.isSupremum_propSup (fun p : l.isDefined.Carrier ↦ f (l.value p))).2 _ fun p ↦ ?_
  obtain rfl : l = m := hlm p.down.down
  exact (D.isSupremum_propSup (fun q : l.isDefined.Carrier ↦ f (l.value q))).1 p

/-- Universal extension $\bar{f} : \mathcal{L}_{\mathcal{V}}(X) \to D$ of a function
$f : X \to D$ into a pointed $\mathcal{V}$-dcpo `D`. -/
noncomputable def liftHom {X : Type u} (D : PointedDCPO.{v, u', t'}) (f : X → D) :
    DCPOHom (pointedDCPO.{v, u} X).toDCPO D.toDCPO where
  toFun := liftHomFun D f
  continuous := by
    have hmono : @Monotone (pointedDCPO.{v, u} X).toDCPO D.toDCPO
        inferInstance inferInstance (liftHomFun D f) :=
      liftHomFun_monotone D f
    refine (@isScottContinuous_iff_le_sup
        (pointedDCPO.{v, u} X).toDCPO D.toDCPO (liftHomFun D f) hmono).mpr
      fun {I} α hα ↦ ?_
    let supα := (pointedDCPO.{v, u} X).sup α hα
    refine (D.isSupremum_propSup
      (fun p : supα.isDefined.Carrier ↦ f (supα.value p))).2 _ fun p ↦ ?_
    rcases p.down.down with ⟨i, hi⟩
    let q : (α i).isDefined.Carrier := ⟨⟨hi⟩⟩
    have eq_sup : α i = supα := (pointedDCPO.{v, u} X).le_sup α hα i hi
    have hval : f (supα.value p) = f ((α i).value q) :=
      congrArg f (((lifting_eq_iff _ _).mp eq_sup).2 q p |>.symm)
    exact le_trans (le_of_eq hval)
      (le_trans
        ((D.isSupremum_propSup (fun r : (α i).isDefined.Carrier ↦ f ((α i).value r))).1 q)
        (D.le_sup (liftHomFun D f ∘ α) (hα.image hmono) i))

/-- The universal extension `Lifting.liftHom D f` is strict. -/
theorem liftHom_strict {X : Type u} (D : PointedDCPO.{v, u', t'}) (f : X → D) :
    IsStrict (liftHom D f) := by
  apply le_antisymm _ (D.bot_le _)
  exact (D.isSupremum_propSup (fun p : (bot X).isDefined.Carrier ↦ f ((bot X).value p))).2
    D.bot fun p ↦ False.elim p.down.down

/-- The universal extension `Lifting.liftHom D f` satisfies $\bar{f}(\eta_X(x)) = f(x)$. -/
theorem liftHom_eta {X : Type u} (D : PointedDCPO.{v, u', t'}) (f : X → D) (x : X) :
    liftHom D f (eta x) = f x := by
  let α : (eta.{v, u} x).isDefined.Carrier → D := fun p ↦ f ((eta x).value p)
  apply le_antisymm
  · exact (D.isSupremum_propSup α).2 (f x) fun _ ↦ le_rfl
  · exact (D.isSupremum_propSup α).1 ⟨⟨trivial⟩⟩

/-- Uniqueness of the strict Scott continuous extension `Lifting.liftHom D f`. -/
theorem liftHom_unique {X : Type u} (D : PointedDCPO.{v, u', t'}) (f : X → D)
    (g : DCPOHom (pointedDCPO.{v, u} X).toDCPO D.toDCPO)
    (hg_strict : IsStrict g) (hg_eta : ∀ x : X, g (eta x) = f x) :
    g = liftHom D f := by
  ext l
  have hl : l = (pointedDCPO.{v, u} X).propSup
      (fun p : l.isDefined.Carrier ↦ eta (l.value p)) :=
    eq_propSup_eta l
  have hsup1 : IsSupremum (fun p : l.isDefined.Carrier ↦ g (eta (l.value p))) (g l) := by
    conv_rhs => rw [hl]
    exact hg_strict.preserves_semidirectedSup g.continuous
      (fun p : l.isDefined.Carrier ↦ eta (l.value p))
      (PointedDCPO.isSemidirected_of_subsingleton _)
  have hfun : (fun p : l.isDefined.Carrier ↦ g (eta (l.value p))) =
      (fun p : l.isDefined.Carrier ↦ f (l.value p)) :=
    funext fun p ↦ hg_eta (l.value p)
  rw [hfun] at hsup1
  exact isSupremum_unique hsup1
    (D.isSupremum_propSup (fun p : l.isDefined.Carrier ↦ f (l.value p)))

/-! ### Lifting of a Poset and of a dcpo -/

/-- Partial order on $\mathcal{L}_{\mathcal{V}}(D)$ for a poset `D : PosetU.{u, t}`, defined by
$(P, \varphi) \sqsubseteq (Q, \psi) \equiv \Sigma_{f : P \to Q}
(\Pi_{p : P} \varphi(p) \sqsubseteq_D \psi(f(p)))$. -/
def dcpoLe (D : PosetU.{u, t}) (l m : Lifting.{v, u} D) : PropU.{max v t} :=
  ⟨∃ f : l.isDefined.Carrier → m.isDefined.Carrier,
    ∀ p : l.isDefined.Carrier, (D.le (l.value p) (m.value (f p))).holds⟩

/-- The poset structure on $\mathcal{L}_{\mathcal{V}}(D)$ for a poset `D : PosetU.{u, t}`. -/
def dcpoPoset (D : PosetU.{u, t}) : PosetU.{max (v + 1) u, max v t} where
  Carrier := Lifting.{v, u} D
  le := dcpoLe D
  le_refl _ := ⟨id, fun _ ↦ D.le_refl _⟩
  le_trans {l m n} hlm hmn := by
    rcases hlm with ⟨f, hf⟩
    rcases hmn with ⟨g, hg⟩
    exact ⟨g ∘ f, fun p ↦ D.le_trans (hf p) (hg (f p))⟩
  le_antisymm {l m} hlm hml := by
    rcases hlm with ⟨f, hf⟩
    rcases hml with ⟨g, hg⟩
    refine (lifting_eq_iff l m).mpr ⟨?_, fun hl hm ↦ ?_⟩
    · exact ⟨fun hl ↦ (f ⟨⟨hl⟩⟩).down.down, fun hm ↦ (g ⟨⟨hm⟩⟩).down.down⟩
    · have h1 : (D.le (l.value hl) (m.value (f hl))).holds := hf hl
      have h2 : (D.le (m.value hm) (l.value (g hm))).holds := hg hm
      rw [Subsingleton.elim (f hl) hm] at h1
      rw [Subsingleton.elim (g hm) hl] at h2
      exact D.le_antisymm h1 h2

/-- Semidirectedness of the flattened family used to compute directed suprema in
`Lifting.dcpoPointedDCPO`. -/
theorem dcpoDirectedSup_semidirected {D : DCPO.{v, u, t}} {I : Type v}
    (α : I → dcpoPoset.{v, u, t} D.toPosetU) (hα : IsDirected α) :
    IsSemidirected (fun x : Σ i : I, (α i).isDefined.Carrier ↦ (α x.1).value x.2) := by
  rintro ⟨i, p⟩ ⟨j, q⟩
  rcases hα.2 i j with ⟨k, hik, hjk⟩
  rcases hik with ⟨f, hf⟩
  rcases hjk with ⟨g, hg⟩
  refine ⟨⟨k, f p⟩, hf p, ?_⟩
  rw [Subsingleton.elim (f p) (g q)]
  exact hg q

/-- Directed supremum in `Lifting.dcpoPoset D.toPosetU`. -/
def dcpoDirectedSup (D : DCPO.{v, u, t}) {I : Type v}
    (α : I → dcpoPoset.{v, u, t} D.toPosetU) (hα : IsDirected α) : Lifting.{v, u} D where
  isDefined := ⟨∃ i : I, (α i).isDefined.holds⟩
  value h :=
    let Φ : (Σ i : I, (α i).isDefined.Carrier) → D := fun ⟨i, q⟩ ↦ (α i).value q
    have hnonempty : Nonempty (Σ i : I, (α i).isDefined.Carrier) :=
      let ⟨i, hi⟩ := h.down.down
      ⟨⟨i, ⟨⟨hi⟩⟩⟩⟩
    D.sup Φ ⟨hnonempty, dcpoDirectedSup_semidirected α hα⟩

/-- For a $\mathcal{V}$-dcpo `D : DCPO.{v, u, t}`, the lifting $\mathcal{L}_{\mathcal{V}}(D)$
ordered by `Lifting.dcpoLe` forms a pointed $\mathcal{V}$-dcpo in
`PointedDCPO.{v, max (v + 1) u, max v t}`. -/
def dcpoPointedDCPO (D : DCPO.{v, u, t}) :
    PointedDCPO.{v, max (v + 1) u, max v t} where
  toPosetU := dcpoPoset.{v, u, t} D.toPosetU
  sup α hα := dcpoDirectedSup D α hα
  le_sup {I} α hα j := by
    refine ⟨fun q ↦ ⟨⟨⟨j, q.down.down⟩⟩⟩, fun q ↦ ?_⟩
    dsimp [dcpoDirectedSup]
    exact D.le_sup (fun x : Σ i : I, (α i).isDefined.Carrier ↦ (α x.1).value x.2) _ ⟨j, q⟩
  sup_le {I} α hα y hy := by
    refine ⟨fun p ↦ ⟨⟨let ⟨i, hi⟩ := p.down.down
      let ⟨g, _⟩ := hy i
      (g ⟨⟨hi⟩⟩).down.down⟩⟩, fun p ↦ ?_⟩
    dsimp [dcpoDirectedSup]
    refine D.sup_le (fun x : Σ i : I, (α i).isDefined.Carrier ↦ (α x.1).value x.2) _ _ ?_
    rintro ⟨i, q⟩
    rcases hy i with ⟨g, hg⟩
    have hle := hg q
    have heq : g q = ⟨⟨let ⟨j, hj⟩ := p.down.down
        let ⟨g', _⟩ := hy j
        (g' ⟨⟨hj⟩⟩).down.down⟩⟩ :=
      Subsingleton.elim _ _
    rw [heq] at hle
    exact hle
  bot := bot D
  bot_le _ := ⟨fun h ↦ False.elim h.down.down, fun h ↦ False.elim h.down.down⟩

/-- If `D : DCPO.{v, u, t}` is locally small, then `Lifting.dcpoPointedDCPO D` is also locally
small. -/
noncomputable def dcpoPointedDCPO_isLocallySmall (D : DCPO.{v, u, t}) (hD : D.IsLocallySmall) :
    (dcpoPointedDCPO.{v, u, t} D).toDCPO.IsLocallySmall := by
  intro l m
  let R : Type v :=
    Σ f : l.isDefined.Carrier → m.isDefined.Carrier,
      ∀ p : l.isDefined.Carrier, (hD (l.value p) (m.value (f p))).1
  have hsubR : Subsingleton R := by
    refine ⟨fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ ↦ ?_⟩
    obtain rfl : f₁ = f₂ := funext fun p ↦ Subsingleton.elim (f₁ p) (f₂ p)
    congr 1
    funext p
    have hsub_ij : Subsingleton (hD (l.value p) (m.value (f₁ p))).1 :=
      @Equiv.subsingleton _ _
        (hD (l.value p) (m.value (f₁ p))).2 (PropU.instSubsingletonCarrier _)
    exact @Subsingleton.elim _ hsub_ij (h₁ p) (h₂ p)
  refine ⟨R, ?_⟩
  exact
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨⟨⟨f, fun p ↦ ((hD (l.value p) (m.value (f p))).2 (hf p)).down.down⟩⟩⟩
      invFun := fun h ↦
        @Classical.choice R
          (let ⟨f, hf⟩ := h.down.down
          ⟨⟨f, fun p ↦ (hD (l.value p) (m.value (f p))).2.symm ⟨⟨hf p⟩⟩⟩⟩)
      left_inv := fun x ↦ @Subsingleton.elim _ hsubR _ x
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Underlying function of `Lifting.dcpoLiftHom`. -/
def dcpoLiftHomFun (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'})
    (f : DCPOHom D E.toDCPO) (l : dcpoPointedDCPO.{v, u, t} D) : E :=
  E.propSup (fun p : l.isDefined.Carrier ↦ f (l.value p))

private theorem dcpoLiftHomFun_monotone (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'})
    (f : DCPOHom D E.toDCPO) :
    Monotone (dcpoLiftHomFun D E f : (dcpoPointedDCPO.{v, u, t} D).toDCPO → E.toDCPO) := by
  intro l m ⟨g, hg⟩
  refine (E.isSupremum_propSup (fun p : l.isDefined.Carrier ↦ f (l.value p))).2 _ fun p ↦ ?_
  exact le_trans (f.monotone (hg p))
    ((E.isSupremum_propSup (fun q : m.isDefined.Carrier ↦ f (m.value q))).1 (g p))

/-- Universal extension $\bar{f} : \mathcal{L}_{\mathcal{V}}(D) \to E$ of a Scott continuous map
$f : D \to E$ from a $\mathcal{V}$-dcpo `D` into a pointed $\mathcal{V}$-dcpo `E`. -/
def dcpoLiftHom (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'})
    (f : DCPOHom D E.toDCPO) :
    DCPOHom (dcpoPointedDCPO.{v, u, t} D).toDCPO E.toDCPO where
  toFun := dcpoLiftHomFun D E f
  continuous := by
    let L := (dcpoPointedDCPO.{v, u, t} D).toDCPO
    have hmono : Monotone (dcpoLiftHomFun D E f : L → E.toDCPO) :=
      dcpoLiftHomFun_monotone D E f
    refine (@isScottContinuous_iff_le_sup L E.toDCPO (dcpoLiftHomFun D E f) hmono).mpr
      fun {I} α hα ↦ ?_
    refine (E.isSupremum_propSup
      (fun p : (L.sup α hα).isDefined.Carrier ↦ f ((L.sup α hα).value p))).2 _ fun p ↦ ?_
    dsimp [dcpoDirectedSup]
    let Φ : (Σ i : I, (α i).isDefined.Carrier) → D := fun ⟨i, q⟩ ↦ (α i).value q
    have hnonempty : Nonempty (Σ i : I, (α i).isDefined.Carrier) :=
      let ⟨i, hi⟩ := p.down.down
      ⟨⟨i, ⟨⟨hi⟩⟩⟩⟩
    have hdir : IsDirected Φ := ⟨hnonempty, dcpoDirectedSup_semidirected α hα⟩
    change f (D.sup Φ hdir) ≤ _
    rw [f.map_sup Φ hdir]
    refine E.sup_le (f ∘ Φ) (hdir.image f.monotone) _ ?_
    rintro ⟨i, q⟩
    exact le_trans
      ((E.isSupremum_propSup (fun r : (α i).isDefined.Carrier ↦ f ((α i).value r))).1 q)
      (E.le_sup (dcpoLiftHomFun D E f ∘ α) (hα.image hmono) i)

/-- The universal extension `Lifting.dcpoLiftHom D E f` is strict. -/
theorem dcpoLiftHom_strict (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'})
    (f : DCPOHom D E.toDCPO) :
    IsStrict (dcpoLiftHom D E f) := by
  apply le_antisymm _ (E.bot_le _)
  exact (E.isSupremum_propSup (fun p : (bot D).isDefined.Carrier ↦ f ((bot D).value p))).2
    E.bot fun p ↦ False.elim p.down.down

/-- The universal extension `Lifting.dcpoLiftHom D E f` satisfies $\bar{f}(\eta_D(x)) = f(x)$. -/
theorem dcpoLiftHom_eta (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'})
    (f : DCPOHom D E.toDCPO) (x : D) :
    dcpoLiftHom D E f (eta x) = f x := by
  let α : (eta.{v, u} x).isDefined.Carrier → E := fun p ↦ f ((eta x).value p)
  apply le_antisymm
  · exact (E.isSupremum_propSup α).2 (f x) fun _ ↦ le_rfl
  · exact (E.isSupremum_propSup α).1 ⟨⟨trivial⟩⟩

private theorem dcpo_eq_propSup_eta (D : DCPO.{v, u, t}) (l : dcpoPointedDCPO.{v, u, t} D) :
    l = (dcpoPointedDCPO.{v, u, t} D).propSup
      (fun p : l.isDefined.Carrier ↦ eta (l.value p)) := by
  let L := dcpoPointedDCPO.{v, u, t} D
  let α : l.isDefined.Carrier → L := fun p ↦ eta (l.value p)
  let s := L.propSup α
  refine L.le_antisymm (x := l) (y := s) ?_ ?_
  · refine ⟨fun q ↦ ⟨⟨let ⟨g, _⟩ := (L.isSupremum_propSup α).1 q
      (g ⟨⟨trivial⟩⟩).down.down⟩⟩, fun q ↦ ?_⟩
    rcases (L.isSupremum_propSup α).1 q with ⟨g, hg⟩
    have h2 := hg ⟨⟨trivial⟩⟩
    rwa [Subsingleton.elim (g ⟨⟨trivial⟩⟩) _] at h2
  · refine (L.isSupremum_propSup α).2 l fun p ↦ ?_
    exact ⟨fun _ ↦ p, fun _ ↦ D.le_refl (l.value p)⟩

/-- Uniqueness of the strict Scott continuous extension `Lifting.dcpoLiftHom D E f`. -/
theorem dcpoLiftHom_unique (D : DCPO.{v, u, t}) (E : PointedDCPO.{v, u', t'})
    (f : DCPOHom D E.toDCPO)
    (g : DCPOHom (dcpoPointedDCPO.{v, u, t} D).toDCPO E.toDCPO)
    (hg_strict : IsStrict g) (hg_eta : ∀ x : D, g (eta x) = f x) :
    g = dcpoLiftHom D E f := by
  ext l
  have hl := dcpo_eq_propSup_eta D l
  have hsup1 : IsSupremum (fun p : l.isDefined.Carrier ↦ g (eta (l.value p))) (g l) := by
    conv_rhs => rw [hl]
    exact hg_strict.preserves_semidirectedSup g.continuous
      (fun p : l.isDefined.Carrier ↦ eta (l.value p))
      (PointedDCPO.isSemidirected_of_subsingleton _)
  have hfun : (fun p : l.isDefined.Carrier ↦ g (eta (l.value p))) =
      (fun p : l.isDefined.Carrier ↦ f (l.value p)) :=
    funext fun p ↦ hg_eta (l.value p)
  rw [hfun] at hsup1
  exact isSupremum_unique hsup1
    (E.isSupremum_propSup (fun p : l.isDefined.Carrier ↦ f (l.value p)))

end Lifting

end Papers.arxiv_2407_06952
