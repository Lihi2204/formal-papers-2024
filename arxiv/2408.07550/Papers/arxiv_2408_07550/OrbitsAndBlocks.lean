module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawe{\l} Pielasa, Matou\v{s}
   \v{S}afr\'anek, Anatoli Shatsila, "Exact values of generic subrank", arXiv:2408.07550 (v1),
   https://arxiv.org/abs/2408.07550v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbits, $t$-Blocks, and Greedy Crossing-Out for the Projection Matrix

Combinatorial core of Pielasa–Šafránek–Shatsila, *Exact values of generic subrank*
(`Generic_subrank.tex`): good tuples $P_r^{(k)}$ and $P_r$, the
free $\mathbb{Z}/r\mathbb{Z}$-action and orbit space, $t$-blocks and intersection bounds,
maximal uncrossed $t$-blocks and their union cardinality formula, the symbolic projection matrix
$M$, and the greedy crossing-out algorithm whenever $r^{k-1} + (k - 1) \le \sum_t n_t$.

## Main declarations

- **Good tuples**: `IsGoodTuple`, `isGoodTuple_iff`, `isGoodTuple_finThree_iff`, `GoodTuple`,
  `card_goodTuple_add`, `card_goodTuple`, `card_goodTuple_eq_sub_add`, `card_goodTuple_finThree`.
- **Orbits & $t$-blocks**: `instAddActionGoodTuple`, `eq_zero_of_vadd_eq_self`, `Orbit`,
  `card_orbit_fiber`, `card_mul_orbit_eq_card_goodTuple`, `DifferOnlyAt`, `IsTBlock`,
  `card_inter_le_one_of_isTBlock`, `card_inter_le_one_of_isTBlock_finThree`,
  `maximalUncrossedBlock`, `card_biUnion_maximalUncrossedBlock_{add,eq}`.
- **Matrix & crossing-out**: `ProjCol`, `ProjVar`, `projEntry`, `projEntry_{col,row}_inj`,
  `occRows`, `occCols`, `projCrossOutStep`, `crossOutSeq`, `occRows_subset_blockRows`,
  `occCols_subset_blockCols`, `exists_crossOut_block`, `exists_crossOut_all_rows_of_bound`,
  `exists_crossOut_all_rows_finThree`.
- **Witnesses**: `exampleBlock`, `isTBlock_exampleBlock`, `card_exampleBlock`,
  `isGoodTuple_example_witness`, `not_isGoodTuple_example_witness`, `not_isTBlock_example_witness`.

## Source correspondence

- `P_r` (`202`), `P_r^{(k)}` (`550`): `IsGoodTuple`, `GoodTuple`, `card_goodTuple*`.
- `M` (`235–245`, `563–571`): `ProjCol`, `ProjVar`, `projEntry`, `projEntry_{col,row}_inj`.
- `Example \ref{blocks-example}` (`360–389`): `exampleBlock`, `isTBlock_exampleBlock`,
  `card_exampleBlock`.
- `Lemma \ref{intersection}` (`424–430`), `Lemma \ref{intgen}` (`580–583`):
  `Orbit`, `IsTBlock`, `card_inter_le_one_of_isTBlock*`.
- `Definition \ref{defblock}` (`434–437`), `Lemma \ref{all-in-block}` (`450–456`),
  `Theorem \ref{block}` (`443–468`), `Theorem \ref{bigblock}` (`589–592`):
  `maximalUncrossedBlock`, `occRows_subset_blockRows`, `occCols_subset_blockCols`,
  `exists_crossOut_block`.
- `Theorem \ref{supertheorem}` (`470–494`), `Theorem \ref{supermegatheorem}` (`596–604`):
  `exists_crossOut_all_rows_of_bound`, `exists_crossOut_all_rows_finThree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv240807550

/-! ### Good tuples `P_r^{(k)}` and `P_r` -/

/-- A `k`-tuple `p : Fin k → ZMod r` is good (`P_r^{(k)}`) if no choice of `k - 1` coordinates
makes all `k - 1` entries equal. -/
def IsGoodTuple (k r : ℕ) (p : Fin k → ZMod r) : Prop :=
  ∀ t : Fin k, ¬ (∀ i j : Fin k, i ≠ t → j ≠ t → p i = p j)

/-- Decidability of `IsGoodTuple k r`. -/
instance instDecidablePredIsGoodTuple (k r : ℕ) : DecidablePred (IsGoodTuple k r) :=
  fun _ ↦ Fintype.decidableForallFintype

theorem isGoodTuple_iff (k r : ℕ) (p : Fin k → ZMod r) :
    IsGoodTuple k r p ↔ ∀ t : Fin k, ∃ i : Fin k, i ≠ t ∧ ∃ j : Fin k, j ≠ t ∧ p i ≠ p j := by
  refine forall_congr' fun t ↦ ?_; simp only [not_forall, exists_prop, ne_eq]
  exact ⟨fun ⟨i, j, hi, hj, hij⟩ ↦ ⟨i, hi, j, hj, hij⟩,
    fun ⟨i, hi, j, hj, hij⟩ ↦ ⟨i, j, hi, hj, hij⟩⟩

/-- Characterization of `IsGoodTuple 3 r` as pairwise distinctness of all three entries. -/
theorem isGoodTuple_finThree_iff (r : ℕ) (p : Fin 3 → ZMod r) :
    IsGoodTuple 3 r p ↔ p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 := by
  constructor
  · intro h; have pick := (isGoodTuple_iff 3 r p).1 h
    refine ⟨?_, ?_, ?_⟩ <;> [obtain ⟨i, _, j, _, hij⟩ := pick 2;
      obtain ⟨i, _, j, _, hij⟩ := pick 1; obtain ⟨i, _, j, _, hij⟩ := pick 0] <;>
      fin_cases i <;> fin_cases j <;> first | contradiction | exact hij | exact hij.symm
  · rintro ⟨h01, h02, h12⟩ t; fin_cases t <;> intro h
    · exact h12 (h 1 2 (by decide) (by decide))
    · exact h02 (h 0 2 (by decide) (by decide))
    · exact h01 (h 0 1 (by decide) (by decide))

@[simp] theorem isGoodTuple_vadd_iff {k r : ℕ} (a : ZMod r) (p : Fin k → ZMod r) :
    IsGoodTuple k r (fun i ↦ p i + a) ↔ IsGoodTuple k r p := by
  simp only [IsGoodTuple, add_left_inj]

/-- Type of good `k`-tuples over `ZMod r`, representing `P_r^{(k)}`. -/
abbrev GoodTuple (k r : ℕ) : Type := {p : Fin k → ZMod r // IsGoodTuple k r p}

private def isConstTuple {k r : ℕ} (p : Fin k → ZMod r) : Prop := ∃ c : ZMod r, ∀ i : Fin k, p i = c

private lemma exists_ne_pair {k : ℕ} (hk : 3 ≤ k) (t₁ t₂ : Fin k) :
    ∃ i : Fin k, i ≠ t₁ ∧ i ≠ t₂ := by
  have hlt : ({t₁, t₂} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    have : ({t₁, t₂} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; exact ⟨i, by simp_all⟩

private lemma bad_nonconst_unique {k r : ℕ} (hk : 3 ≤ k) {p : Fin k → ZMod r}
    (hp : ¬ IsGoodTuple k r p) (hnc : ¬ isConstTuple p) :
    ∃! t : Fin k, ∃ c : ZMod r, p t ≠ c ∧ ∀ i : Fin k, i ≠ t → p i = c := by
  simp only [IsGoodTuple] at hp; push Not at hp
  obtain ⟨t, ht⟩ := hp; obtain ⟨i₀, hi₀, -⟩ := exists_ne_pair hk t t
  have hconst : ∀ i : Fin k, i ≠ t → p i = p i₀ := fun i hi ↦ ht i i₀ hi hi₀
  have hne : p t ≠ p i₀ := fun heq ↦
    hnc ⟨p i₀, fun i ↦ if hi : i = t then hi ▸ heq else hconst i hi⟩
  refine ⟨t, ⟨p i₀, hne, hconst⟩, ?_⟩; rintro t' ⟨c', -, hconst'⟩; by_contra htt'
  obtain ⟨j, hj1, hj2⟩ := exists_ne_pair hk t t'
  exact hne ((hconst' t (Ne.symm htt')).trans ((hconst j hj1).symm.trans (hconst' j hj2)).symm)

private lemma badInr_ext {k r : ℕ} {t₁ t₂ : Fin k} {c₁ c₂ : ZMod r}
    {d₁ : {d : ZMod r // d ≠ c₁}} {d₂ : {d : ZMod r // d ≠ c₂}}
    (ht : t₁ = t₂) (hc : c₁ = c₂) (hd : d₁.1 = d₂.1) :
    ((t₁, ⟨c₁, d₁⟩) : Fin k × (c : ZMod r) × {d : ZMod r // d ≠ c}) = (t₂, ⟨c₂, d₂⟩) := by
  rcases d₁ with ⟨d₁, _⟩; rcases d₂ with ⟨d₂, _⟩; subst ht; subst hc; subst hd; rfl

private noncomputable def badTupleEquiv {k r : ℕ} (hk : 3 ≤ k) :
    {p : Fin k → ZMod r // ¬ IsGoodTuple k r p} ≃
      ZMod r ⊕ (Fin k × (c : ZMod r) × {d : ZMod r // d ≠ c}) := by
  classical
  refine
    { toFun := fun ⟨p, hp⟩ ↦ if h : isConstTuple p then Sum.inl h.choose else
        let ht := (bad_nonconst_unique hk hp h).exists
        Sum.inr (ht.choose, ⟨ht.choose_spec.choose, ⟨p ht.choose, ht.choose_spec.choose_spec.1⟩⟩)
      invFun := fun
        | Sum.inl c => ⟨fun _ ↦ c, fun h ↦ h ⟨0, by omega⟩ (fun _ _ _ _ ↦ rfl)⟩
        | Sum.inr (t, ⟨c, ⟨d, _⟩⟩) =>
            ⟨fun i ↦ if i = t then d else c, fun hg ↦ hg t (fun i j hi hj ↦ by simp [hi, hj])⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        by_cases h : isConstTuple p
        · simp only [h, ↓reduceDIte, Subtype.mk.injEq]; ext i; exact (h.choose_spec i).symm
        · simp only [h, ↓reduceDIte, Subtype.mk.injEq]
          set ht := (bad_nonconst_unique hk hp h).exists
          ext i; by_cases hi : i = ht.choose <;> simp [hi, ht.choose_spec.choose_spec.2]
      right_inv := fun
        | Sum.inl c => by
          have hc : isConstTuple (fun _ : Fin k ↦ c) := ⟨c, fun _ ↦ rfl⟩
          simp only [hc, ↓reduceDIte, Sum.inl.injEq]; exact (hc.choose_spec ⟨0, by omega⟩).symm
        | Sum.inr (t, ⟨c, ⟨d, hdc⟩⟩) => by
          let p : Fin k → ZMod r := fun i ↦ if i = t then d else c
          have hnc : ¬ isConstTuple p := fun ⟨c', hc'⟩ ↦ by
            obtain ⟨j, hj, _⟩ := exists_ne_pair hk t t
            exact hdc ((by simpa [p] using hc' t : d = c').trans
              (by simpa [p, hj] using hc' j : c = c').symm)
          have hp : ¬ IsGoodTuple k r p := fun hg ↦ hg t (fun i j hi hj ↦ by simp [p, hi, hj])
          dsimp only; change (if h : isConstTuple p then Sum.inl h.choose else _) = _
          rw [dite_eq_right_of_eq_false (eq_false hnc)]
          set ht := (bad_nonconst_unique hk hp hnc).exists
          have huniq : ht.choose = t := (bad_nonconst_unique hk hp hnc).unique ht.choose_spec
            ⟨c, by simp [p, hdc], fun i hi ↦ by simp [p, hi]⟩
          have hce : ht.choose_spec.choose = c := by
            obtain ⟨j, hj, _⟩ := exists_ne_pair hk t t
            simpa [p, hj] using (ht.choose_spec.choose_spec.2 j (huniq ▸ hj)).symm
          congr 1; refine badInr_ext huniq hce ?_; simp [p, huniq] }

private lemma card_badTuple {k r : ℕ} [NeZero r] (hk : 3 ≤ k) :
    Fintype.card {p : Fin k → ZMod r // ¬ IsGoodTuple k r p} = r + k * (r * (r - 1)) := by
  rw [Fintype.card_congr (badTupleEquiv hk), Fintype.card_sum, ZMod.card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_sigma]
  simp_rw [fun c : ZMod r ↦ show Fintype.card {d : ZMod r // d ≠ c} = r - 1 by simp [ZMod.card],
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Cardinality of `GoodTuple k r` (`P_r^{(k)}`) in additive form avoiding `ℕ` clamping. -/
theorem card_goodTuple_add (k r : ℕ) [NeZero r] (hk : 3 ≤ k) :
    Fintype.card (GoodTuple k r) + k * r ^ 2 = r ^ k + (k - 1) * r := by
  have hsplit : Fintype.card (GoodTuple k r) +
      Fintype.card {p : Fin k → ZMod r // ¬ IsGoodTuple k r p} = r ^ k := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (IsGoodTuple k r))]; simp [ZMod.card]
  rw [card_badTuple hk] at hsplit
  have hbad : r + k * (r * (r - 1)) + (k - 1) * r = k * r ^ 2 := by
    zify [NeZero.pos r, show 1 ≤ k by omega]; ring
  omega

/-- Exact cardinality of `GoodTuple k r` (`P_r^{(k)}`) for `3 ≤ k` and `[NeZero r]`. -/
theorem card_goodTuple (k r : ℕ) [NeZero r] (hk : 3 ≤ k) :
    Fintype.card (GoodTuple k r) = r ^ k + (k - 1) * r - k * r ^ 2 := by
  have h := card_goodTuple_add k r hk; omega

/-- Cardinality of `GoodTuple k r` in subtracted-then-added form when `k * r ^ 2 ≤ r ^ k`. -/
theorem card_goodTuple_eq_sub_add (k r : ℕ) [NeZero r] (hk : 3 ≤ k) (hr : k * r ^ 2 ≤ r ^ k) :
    Fintype.card (GoodTuple k r) = r ^ k - k * r ^ 2 + (k - 1) * r := by
  have h := card_goodTuple_add k r hk; omega

/-- Exact cardinality `r * (r - 1) * (r - 2)` of `GoodTuple 3 r` (`P_r`). -/
theorem card_goodTuple_finThree (r : ℕ) [NeZero r] :
    Fintype.card (GoodTuple 3 r) = r * (r - 1) * (r - 2) := by
  have h := card_goodTuple_add 3 r (by decide); have hr1 : 1 ≤ r := NeZero.pos r
  rcases eq_or_ne r 1 with rfl | hr2
  · simp_all
  · have hr2' : 2 ≤ r := by omega
    zify [hr1, hr2'] at h ⊢; linarith

/-! ### `ZMod r`-action, orbits, and `t`-blocks -/

/-- Coordinatewise translation action of `ZMod r` on `GoodTuple k r`. -/
instance instAddActionGoodTuple (k r : ℕ) : AddAction (ZMod r) (GoodTuple k r) where
  vadd a p := ⟨fun i ↦ p.1 i + a, (isGoodTuple_vadd_iff a p.1).2 p.2⟩
  zero_vadd p := Subtype.ext (funext fun i ↦ add_zero (p.1 i))
  add_vadd a b p := Subtype.ext (funext fun i ↦
    (congrArg (p.1 i + ·) (add_comm a b)).trans (add_assoc (p.1 i) b a).symm)

@[simp] theorem vadd_apply_goodTuple {k r : ℕ} (a : ZMod r) (p : GoodTuple k r) (i : Fin k) :
    (a +ᵥ p).1 i = p.1 i + a := rfl

/-- The `ZMod r`-action on `GoodTuple k r` is free whenever `0 < k`. -/
theorem eq_zero_of_vadd_eq_self {k r : ℕ} (hk : 0 < k) {a : ZMod r} {p : GoodTuple k r}
    (h : a +ᵥ p = p) : a = 0 := by simpa using congrArg (fun q ↦ q.1 ⟨0, hk⟩) h

/-- The space of `ZMod r`-orbits in `GoodTuple k r`. -/
def Orbit (k r : ℕ) : Type := AddAction.orbitRel.Quotient (ZMod r) (GoodTuple k r)

/-- Quotient map sending a good tuple to its `ZMod r`-orbit. -/
def Orbit.mk {k r : ℕ} (p : GoodTuple k r) : Orbit k r := Quotient.mk _ p

/-- Membership of a good tuple in an orbit. -/
instance instMembershipGoodTupleOrbit {k r : ℕ} : Membership (GoodTuple k r) (Orbit k r) where
  mem O p := Orbit.mk p = O

@[simp] theorem mem_orbit_iff {k r : ℕ} (p : GoodTuple k r) (O : Orbit k r) :
    p ∈ O ↔ Orbit.mk p = O := Iff.rfl

theorem mem_orbitMk_self {k r : ℕ} (p : GoodTuple k r) : p ∈ Orbit.mk p := rfl

theorem orbitMk_eq_iff {k r : ℕ} (p q : GoodTuple k r) :
    Orbit.mk p = Orbit.mk q ↔ ∃ a : ZMod r, a +ᵥ q = p :=
  (Quotient.eq (r := AddAction.orbitRel (ZMod r) (GoodTuple k r))).trans
    (by simp [AddAction.orbitRel_apply, AddAction.mem_orbit_iff])

/-- Every orbit is nonempty. -/
theorem orbit_nonempty {k r : ℕ} (O : Orbit k r) : ∃ p : GoodTuple k r, p ∈ O :=
  Quotient.inductionOn O fun p ↦ ⟨p, rfl⟩

/-- Translating a representative preserves orbit membership. -/
theorem vadd_mem_orbit {k r : ℕ} {O : Orbit k r} {p : GoodTuple k r} (hp : p ∈ O) (a : ZMod r) :
    a +ᵥ p ∈ O := by rw [mem_orbit_iff, ← hp, orbitMk_eq_iff]; exact ⟨a, rfl⟩

/-- Any two elements of the same orbit are translates of each other. -/
theorem exists_vadd_eq_of_mem_orbit {k r : ℕ} {O : Orbit k r} {p q : GoodTuple k r}
    (hp : p ∈ O) (hq : q ∈ O) : ∃ a : ZMod r, a +ᵥ p = q := by
  rw [mem_orbit_iff] at hp hq; exact (orbitMk_eq_iff q p).1 (hq.trans hp.symm)

/-- Decidability of the orbit equivalence relation when `[NeZero r]`. -/
instance instDecidableRelOrbitRel (k r : ℕ) [NeZero r] :
    DecidableRel (AddAction.orbitRel (ZMod r) (GoodTuple k r)).r :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- Decidable equality on `Orbit k r` when `[NeZero r]`. -/
instance instDecidableEqOrbit (k r : ℕ) [NeZero r] : DecidableEq (Orbit k r) :=
  Quotient.decidableEq

/-- Decidability of orbit membership when `[NeZero r]`. -/
instance instDecidablePredMemOrbit (k r : ℕ) [NeZero r] (O : Orbit k r) :
    DecidablePred (fun p : GoodTuple k r ↦ p ∈ O) :=
  fun p ↦ inferInstanceAs (Decidable (Orbit.mk p = O))

/-- Finiteness of `Orbit k r` when `[NeZero r]`. -/
instance instFintypeOrbit (k r : ℕ) [NeZero r] : Fintype (Orbit k r) :=
  Quotient.fintype (AddAction.orbitRel (ZMod r) (GoodTuple k r))

/-- Every orbit has a representative with a prescribed value at coordinate `t`. -/
theorem exists_mem_orbit_coord_eq {k r : ℕ} (O : Orbit k r) (t : Fin k) (m : ZMod r) :
    ∃ p ∈ O, p.1 t = m := by
  obtain ⟨q, hq⟩ := orbit_nonempty O; exact ⟨(m - q.1 t) +ᵥ q, vadd_mem_orbit hq _, by simp⟩

/-- Two representatives of the same orbit sharing coordinate `t` are equal. -/
theorem eq_of_mem_orbit_coord_eq {k r : ℕ} {O : Orbit k r} {t : Fin k}
    {p q : GoodTuple k r} (hp : p ∈ O) (hq : q ∈ O) (hcoord : p.1 t = q.1 t) : p = q := by
  obtain ⟨a, rfl⟩ := exists_vadd_eq_of_mem_orbit hp hq
  have ha0 : a = 0 := by simpa using (by simpa using hcoord.symm : p.1 t + a = p.1 t)
  simp [ha0]

/-- Every orbit of `GoodTuple k r` has exactly `r` elements when `0 < k` and `[NeZero r]`. -/
theorem card_orbit_fiber {k r : ℕ} [NeZero r] (hk : 0 < k) (O : Orbit k r) :
    Fintype.card {p : GoodTuple k r // p ∈ O} = r := by
  obtain ⟨p₀, hp₀⟩ := orbit_nonempty O
  have e : ZMod r ≃ {p : GoodTuple k r // p ∈ O} :=
    { toFun := fun a ↦ ⟨a +ᵥ p₀, vadd_mem_orbit hp₀ a⟩
      invFun := fun ⟨p, _⟩ ↦ p.1 ⟨0, hk⟩ - p₀.1 ⟨0, hk⟩
      left_inv := fun a ↦ by simp
      right_inv := fun ⟨p, hp⟩ ↦ by
        obtain ⟨a, ha⟩ := exists_vadd_eq_of_mem_orbit hp₀ hp; subst ha; ext i; simp }
  rw [← Fintype.card_congr e, ZMod.card]

/-- Counting identity `r * Fintype.card (Orbit k r) = Fintype.card (GoodTuple k r)`. -/
theorem card_mul_orbit_eq_card_goodTuple {k r : ℕ} [NeZero r] (hk : 0 < k) :
    r * Fintype.card (Orbit k r) = Fintype.card (GoodTuple k r) := by
  have e : GoodTuple k r ≃ Σ O : Orbit k r, {p : GoodTuple k r // p ∈ O} :=
    { toFun := fun p ↦ ⟨Orbit.mk p, ⟨p, rfl⟩⟩, invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨O, ⟨p, hp⟩⟩ ↦ by rw [mem_orbit_iff] at hp; subst hp; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [card_orbit_fiber hk, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Two orbits `O₁, O₂` differ only at coordinate `t` if every representative of `O₁` has a
matching representative in `O₂` agreeing on all coordinates `s ≠ t`. -/
def DifferOnlyAt {k r : ℕ} (t : Fin k) (O₁ O₂ : Orbit k r) : Prop :=
  ∀ p₁ ∈ O₁, ∃ p₂ ∈ O₂, ∀ s : Fin k, s ≠ t → p₁.1 s = p₂.1 s

/-- Reflexivity of `DifferOnlyAt`. -/
theorem differOnlyAt_refl {k r : ℕ} (t : Fin k) (O : Orbit k r) : DifferOnlyAt t O O :=
  fun p hp ↦ ⟨p, hp, fun _ _ ↦ rfl⟩

/-- Symmetry of `DifferOnlyAt`. -/
theorem differOnlyAt_symm {k r : ℕ} {t : Fin k} {O₁ O₂ : Orbit k r}
    (h : DifferOnlyAt t O₁ O₂) : DifferOnlyAt t O₂ O₁ := by
  intro q₂ hq₂; obtain ⟨p₁, hp₁⟩ := orbit_nonempty O₁
  obtain ⟨p₂, hp₂, hm⟩ := h p₁ hp₁; obtain ⟨a, rfl⟩ := exists_vadd_eq_of_mem_orbit hp₂ hq₂
  exact ⟨a +ᵥ p₁, vadd_mem_orbit hp₁ a, fun s hs ↦ by simp [hm s hs]⟩

/-- Transitivity of `DifferOnlyAt`. -/
theorem differOnlyAt_trans {k r : ℕ} {t : Fin k} {O₁ O₂ O₃ : Orbit k r}
    (h12 : DifferOnlyAt t O₁ O₂) (h23 : DifferOnlyAt t O₂ O₃) : DifferOnlyAt t O₁ O₃ := by
  intro p₁ hp₁; obtain ⟨p₂, hp₂, h1⟩ := h12 p₁ hp₁; obtain ⟨p₃, hp₃, h2⟩ := h23 p₂ hp₂
  exact ⟨p₃, hp₃, fun s hs ↦ (h1 s hs).trans (h2 s hs)⟩

theorem differOnlyAt_iff_exists {k r : ℕ} (t : Fin k) (O₁ O₂ : Orbit k r) :
    DifferOnlyAt t O₁ O₂ ↔ ∃ p₁ ∈ O₁, ∃ p₂ ∈ O₂, ∀ s : Fin k, s ≠ t → p₁.1 s = p₂.1 s :=
  ⟨fun h ↦ let ⟨p₁, hp₁⟩ := orbit_nonempty O₁; let ⟨p₂, hp₂, hm⟩ := h p₁ hp₁
     ⟨p₁, hp₁, p₂, hp₂, hm⟩,
   fun ⟨p₁, hp₁, p₂, hp₂, hm⟩ q₁ hq₁ ↦ let ⟨a, ha⟩ := exists_vadd_eq_of_mem_orbit hp₁ hq₁
     ⟨a +ᵥ p₂, vadd_mem_orbit hp₂ a, fun s hs ↦ by rw [← ha]; simp [hm s hs]⟩⟩

/-- A set `B` of orbits is a `t`-block if every pair of orbits in `B` has representatives
agreeing on all coordinates other than `t`. -/
def IsTBlock {k r : ℕ} (t : Fin k) (B : Finset (Orbit k r)) : Prop :=
  ∀ O₁ ∈ B, ∀ O₂ ∈ B, ∀ p₁ ∈ O₁, ∃ p₂ ∈ O₂, ∀ s : Fin k, s ≠ t → p₁.1 s = p₂.1 s

theorem isTBlock_iff_differOnlyAt {k r : ℕ} (t : Fin k) (B : Finset (Orbit k r)) :
    IsTBlock t B ↔ ∀ O₁ ∈ B, ∀ O₂ ∈ B, DifferOnlyAt t O₁ O₂ := Iff.rfl

/-- For `3 ≤ k` and distinct coordinates `t₁ ≠ t₂`, a `t₁`-block and a `t₂`-block share at most
one orbit. -/
theorem card_inter_le_one_of_isTBlock {k r : ℕ} [DecidableEq (Orbit k r)] (hk : 3 ≤ k)
    {t₁ t₂ : Fin k} (ht : t₁ ≠ t₂) {B₁ B₂ : Finset (Orbit k r)}
    (hB₁ : IsTBlock t₁ B₁) (hB₂ : IsTBlock t₂ B₂) : (B₁ ∩ B₂).card ≤ 1 := by
  rw [Finset.card_le_one]; intro O₁ hO₁ O₂ hO₂; rw [Finset.mem_inter] at hO₁ hO₂
  obtain ⟨t₀, ht₀1, ht₀2⟩ := exists_ne_pair hk t₁ t₂
  obtain ⟨q₁, hq₁, hq₁_zero⟩ := exists_mem_orbit_coord_eq O₁ t₀ 0
  obtain ⟨q₂, hq₂, hm₁⟩ := hB₁ O₁ hO₁.1 O₂ hO₂.1 q₁ hq₁
  obtain ⟨q₂', hq₂', hm₂⟩ := hB₂ O₁ hO₁.2 O₂ hO₂.2 q₁ hq₁
  have hq₂_eq : q₂ = q₂' := eq_of_mem_orbit_coord_eq hq₂ hq₂'
    (((hm₁ t₀ ht₀1).symm.trans hq₁_zero).trans ((hm₂ t₀ ht₀2).symm.trans hq₁_zero).symm)
  have hq_eq : q₁ = q₂ := by
    ext s; by_cases hs1 : s = t₁
    · rw [hq₂_eq]; exact hm₂ s (hs1 ▸ ht)
    · exact hm₁ s hs1
  rw [← (mem_orbit_iff q₁ O₁).1 hq₁, ← (mem_orbit_iff q₂ O₂).1 hq₂, hq_eq]

/-- For `k = 3` and distinct coordinates `t₁ ≠ t₂`, a `t₁`-block and a `t₂`-block share at most
one orbit. -/
theorem card_inter_le_one_of_isTBlock_finThree {r : ℕ} [DecidableEq (Orbit 3 r)]
    {t₁ t₂ : Fin 3} (ht : t₁ ≠ t₂) {B₁ B₂ : Finset (Orbit 3 r)}
    (hB₁ : IsTBlock t₁ B₁) (hB₂ : IsTBlock t₂ B₂) : (B₁ ∩ B₂).card ≤ 1 :=
  card_inter_le_one_of_isTBlock (by decide) ht hB₁ hB₂

/-- The maximal `t`-block inside `U` containing `O` (when `O ∈ U`). -/
noncomputable def maximalUncrossedBlock {k r : ℕ} (U : Finset (Orbit k r))
    (t : Fin k) (O : Orbit k r) : Finset (Orbit k r) := by
  classical
  exact U.filter (fun O' ↦ DifferOnlyAt t O O')

@[simp] theorem mem_maximalUncrossedBlock_iff {k r : ℕ} {U : Finset (Orbit k r)}
    {t : Fin k} {O O' : Orbit k r} :
    O' ∈ maximalUncrossedBlock U t O ↔ O' ∈ U ∧ DifferOnlyAt t O O' := by
  classical
  simp [maximalUncrossedBlock]

/-- Every maximal uncrossed block inside `U` is a subset of `U`. -/
theorem maximalUncrossedBlock_subset {k r : ℕ} (U : Finset (Orbit k r))
    (t : Fin k) (O : Orbit k r) : maximalUncrossedBlock U t O ⊆ U :=
  fun _ hO' ↦ (mem_maximalUncrossedBlock_iff.1 hO').1

/-- An orbit `O ∈ U` belongs to its own maximal uncrossed `t`-block. -/
theorem mem_maximalUncrossedBlock_self {k r : ℕ} {U : Finset (Orbit k r)}
    (t : Fin k) {O : Orbit k r} (hO : O ∈ U) : O ∈ maximalUncrossedBlock U t O :=
  mem_maximalUncrossedBlock_iff.2 ⟨hO, differOnlyAt_refl t O⟩

/-- Every maximal uncrossed block is a `t`-block. -/
theorem isTBlock_maximalUncrossedBlock {k r : ℕ} (U : Finset (Orbit k r))
    (t : Fin k) (O : Orbit k r) : IsTBlock t (maximalUncrossedBlock U t O) :=
  fun _ hO₁ _ hO₂ ↦ differOnlyAt_trans
    (differOnlyAt_symm (mem_maximalUncrossedBlock_iff.1 hO₁).2)
    (mem_maximalUncrossedBlock_iff.1 hO₂).2

/-- Any `t`-block in `U` containing `O` is contained in `maximalUncrossedBlock U t O`. -/
theorem subset_maximalUncrossedBlock {k r : ℕ} {U B : Finset (Orbit k r)}
    {t : Fin k} {O : Orbit k r} (hBU : B ⊆ U) (hB : IsTBlock t B) (hOB : O ∈ B) :
    B ⊆ maximalUncrossedBlock U t O :=
  fun O' hO' ↦ mem_maximalUncrossedBlock_iff.2 ⟨hBU hO', hB O hOB O' hO'⟩

/-- Maximality: any `t`-block in `U` containing `maximalUncrossedBlock U t O` equals it. -/
theorem eq_maximalUncrossedBlock_of_subset {k r : ℕ} {U B : Finset (Orbit k r)}
    {t : Fin k} {O : Orbit k r} (hOU : O ∈ U) (hBU : B ⊆ U) (hB : IsTBlock t B)
    (hsub : maximalUncrossedBlock U t O ⊆ B) : B = maximalUncrossedBlock U t O :=
  Finset.Subset.antisymm
    (subset_maximalUncrossedBlock hBU hB (hsub (mem_maximalUncrossedBlock_self t hOU))) hsub

/-- Union cardinality identity for the `k` maximal uncrossed blocks containing `O ∈ U`
in additive form. -/
theorem card_biUnion_maximalUncrossedBlock_add {k r : ℕ} [DecidableEq (Orbit k r)] (hk : 3 ≤ k)
    {U : Finset (Orbit k r)} {O : Orbit k r} (hO : O ∈ U) :
    (Finset.univ.biUnion (fun t : Fin k ↦ maximalUncrossedBlock U t O)).card + (k - 1) =
      ∑ t : Fin k, (maximalUncrossedBlock U t O).card := by
  let B : Fin k → Finset (Orbit k r) := fun t ↦ maximalUncrossedBlock U t O
  have hmem : ∀ t : Fin k, O ∈ B t := fun t ↦ mem_maximalUncrossedBlock_self t hO
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (fun t ↦ (B t).erase O) := by
    intro t₁ _ t₂ _ ht; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro O' h1 h2
    have hcard := card_inter_le_one_of_isTBlock hk ht
      (isTBlock_maximalUncrossedBlock U t₁ O) (isTBlock_maximalUncrossedBlock U t₂ O)
    exact (Finset.mem_erase.1 h1).1 (Finset.card_le_one.1 hcard O'
      (Finset.mem_inter.2 ⟨Finset.erase_subset _ _ h1, Finset.erase_subset _ _ h2⟩)
      O (Finset.mem_inter.2 ⟨hmem t₁, hmem t₂⟩))
  have hunion :
      Finset.univ.biUnion B = insert O (Finset.univ.biUnion (fun t : Fin k ↦ (B t).erase O)) := by
    ext O'; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    exact ⟨fun ⟨t, ht⟩ ↦ if hO' : O' = O then Or.inl hO' else Or.inr ⟨t, hO', ht⟩,
      fun | Or.inl hO' => ⟨⟨0, by omega⟩, hO' ▸ hmem _⟩ | Or.inr ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
  rw [hunion, Finset.card_insert_of_notMem (by simp), Finset.card_biUnion hdisj]
  have hsum : ∑ t : Fin k, (B t).card = (∑ t : Fin k, ((B t).erase O).card) + k := by
    simp_rw [fun t ↦ (Finset.card_erase_add_one (hmem t)).symm, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hsum]; omega

/-- Union cardinality identity for the `k` maximal uncrossed blocks containing `O ∈ U`. -/
theorem card_biUnion_maximalUncrossedBlock_eq {k r : ℕ} [DecidableEq (Orbit k r)] (hk : 3 ≤ k)
    {U : Finset (Orbit k r)} {O : Orbit k r} (hO : O ∈ U) :
    (Finset.univ.biUnion (fun t : Fin k ↦ maximalUncrossedBlock U t O)).card =
      (∑ t : Fin k, (maximalUncrossedBlock U t O).card) - (k - 1) := by
  have h := card_biUnion_maximalUncrossedBlock_add hk hO; omega

/-! ### Symbolic projection matrix `M` and greedy crossing-out -/

/-- Column index `(t, m, s)` of the projection matrix `M`. -/
abbrev ProjCol (k r : ℕ) (n : Fin k → ℕ) : Type := (t : Fin k) × ZMod r × Fin (n t - r)

/-- Variable index `(t, s, v)` appearing as nonzero entries of `M`. -/
abbrev ProjVar (k r : ℕ) (n : Fin k → ℕ) : Type :=
  (t : Fin k) × Fin (n t - r) × ({j : Fin k // j ≠ t} → ZMod r)

/-- Total number of columns `r * ∑ t, (n t - r)` in `ProjCol k r n`. -/
theorem card_projCol (k r : ℕ) [NeZero r] (n : Fin k → ℕ) :
    Fintype.card (ProjCol k r n) = r * ∑ t : Fin k, (n t - r) := by
  simp only [Fintype.card_sigma, Fintype.card_prod, ZMod.card, Fintype.card_fin, Finset.mul_sum]

/-- Entry of `M` at row `p : GoodTuple k r` and column `c : ProjCol k r n`. -/
def projEntry {k r : ℕ} {n : Fin k → ℕ} (p : GoodTuple k r) (c : ProjCol k r n) :
    Option (ProjVar k r n) :=
  if p.1 c.1 = c.2.1 then some ⟨c.1, c.2.2, fun j ↦ p.1 j.1⟩ else none

theorem projEntry_eq_some_iff {k r : ℕ} {n : Fin k → ℕ}
    (p : GoodTuple k r) (c : ProjCol k r n) (v : ProjVar k r n) :
    projEntry p c = some v ↔
      p.1 c.1 = c.2.1 ∧ (⟨c.1, c.2.2, fun j ↦ p.1 j.1⟩ : ProjVar k r n) = v := by
  by_cases h : p.1 c.1 = c.2.1 <;> simp [projEntry, h]

private lemma projVar_snd_fst_eq {k r : ℕ} {n : Fin k → ℕ} {t : Fin k}
    {s₁ s₂ : Fin (n t - r)} {f₁ f₂ : {j : Fin k // j ≠ t} → ZMod r}
    (h : (⟨t, s₁, f₁⟩ : ProjVar k r n) = ⟨t, s₂, f₂⟩) : s₁ = s₂ := by cases h; rfl

private lemma projVar_snd_snd_eq {k r : ℕ} {n : Fin k → ℕ} {t : Fin k}
    {s₁ s₂ : Fin (n t - r)} {f₁ f₂ : {j : Fin k // j ≠ t} → ZMod r}
    (h : (⟨t, s₁, f₁⟩ : ProjVar k r n) = ⟨t, s₂, f₂⟩) : f₁ = f₂ := by cases h; rfl

/-- No variable appears twice in the same row `p` of `M`. -/
theorem projEntry_col_inj {k r : ℕ} {n : Fin k → ℕ} {p : GoodTuple k r}
    {c₁ c₂ : ProjCol k r n} {v : ProjVar k r n}
    (h₁ : projEntry p c₁ = some v) (h₂ : projEntry p c₂ = some v) : c₁ = c₂ := by
  rcases c₁ with ⟨t₁, m₁, s₁⟩; rcases c₂ with ⟨t₂, m₂, s₂⟩
  obtain ⟨hpc₁, rfl⟩ := (projEntry_eq_some_iff p ⟨t₁, m₁, s₁⟩ v).1 h₁
  obtain ⟨hpc₂, hv⟩ := (projEntry_eq_some_iff p ⟨t₂, m₂, s₂⟩ _).1 h₂
  cases congrArg Sigma.fst hv
  rw [show s₂ = s₁ from projVar_snd_fst_eq hv, show m₂ = m₁ from hpc₂.symm.trans hpc₁]

/-- No variable appears twice in the same column `c` of `M`. -/
theorem projEntry_row_inj {k r : ℕ} {n : Fin k → ℕ} {c : ProjCol k r n}
    {p₁ p₂ : GoodTuple k r} {v : ProjVar k r n}
    (h₁ : projEntry p₁ c = some v) (h₂ : projEntry p₂ c = some v) : p₁ = p₂ := by
  rcases c with ⟨t, m, s⟩
  obtain ⟨hpc₁, rfl⟩ := (projEntry_eq_some_iff p₁ ⟨t, m, s⟩ v).1 h₁
  obtain ⟨hpc₂, hv⟩ := (projEntry_eq_some_iff p₂ ⟨t, m, s⟩ _).1 h₂
  have hf := projVar_snd_snd_eq hv
  ext j; by_cases hj : j = t
  · subst hj; exact hpc₁.trans hpc₂.symm
  · exact (congrFun hf ⟨j, hj⟩).symm

/-- Remaining uncrossed rows containing variable `v` in some remaining uncrossed column. -/
noncomputable def occRows {k r : ℕ} {n : Fin k → ℕ} (remRows : Finset (GoodTuple k r))
    (remCols : Finset (ProjCol k r n)) (v : ProjVar k r n) : Finset (GoodTuple k r) := by
  classical
  exact remRows.filter (fun p ↦ ∃ c ∈ remCols, projEntry p c = some v)

/-- Remaining uncrossed columns containing variable `v` in some remaining uncrossed row. -/
noncomputable def occCols {k r : ℕ} {n : Fin k → ℕ} (remRows : Finset (GoodTuple k r))
    (remCols : Finset (ProjCol k r n)) (v : ProjVar k r n) : Finset (ProjCol k r n) := by
  classical
  exact remCols.filter (fun c ↦ ∃ p ∈ remRows, projEntry p c = some v)

@[simp] theorem mem_occRows_iff {k r : ℕ} {n : Fin k → ℕ} {remRows : Finset (GoodTuple k r)}
    {remCols : Finset (ProjCol k r n)} {v : ProjVar k r n} {p : GoodTuple k r} :
    p ∈ occRows remRows remCols v ↔ p ∈ remRows ∧ ∃ c ∈ remCols, projEntry p c = some v := by
  classical
  simp [occRows]

@[simp] theorem mem_occCols_iff {k r : ℕ} {n : Fin k → ℕ} {remRows : Finset (GoodTuple k r)}
    {remCols : Finset (ProjCol k r n)} {v : ProjVar k r n} {c : ProjCol k r n} :
    c ∈ occCols remRows remCols v ↔ c ∈ remCols ∧ ∃ p ∈ remRows, projEntry p c = some v := by
  classical
  simp [occCols]

/-- A variable occurs in equally many remaining rows and remaining columns. -/
theorem card_occRows_eq_card_occCols {k r : ℕ} {n : Fin k → ℕ}
    (remRows : Finset (GoodTuple k r)) (remCols : Finset (ProjCol k r n)) (v : ProjVar k r n) :
    (occRows remRows remCols v).card = (occCols remRows remCols v).card := by
  classical
  refine Finset.card_bij' (fun p hp ↦ (mem_occRows_iff.1 hp).2.choose)
    (fun c hc ↦ (mem_occCols_iff.1 hc).2.choose)
    (fun p hp ↦ let hs := (mem_occRows_iff.1 hp).2.choose_spec
      mem_occCols_iff.2 ⟨hs.1, p, (mem_occRows_iff.1 hp).1, hs.2⟩)
    (fun c hc ↦ let hs := (mem_occCols_iff.1 hc).2.choose_spec
      mem_occRows_iff.2 ⟨hs.1, c, (mem_occCols_iff.1 hc).1, hs.2⟩)
    (fun p hp ↦ let hs := (mem_occRows_iff.1 hp).2.choose_spec
      projEntry_row_inj (mem_occCols_iff.1 (mem_occCols_iff.2 ⟨hs.1, p,
        (mem_occRows_iff.1 hp).1, hs.2⟩)).2.choose_spec.2 hs.2)
    (fun c hc ↦ let hs := (mem_occCols_iff.1 hc).2.choose_spec
      projEntry_col_inj (mem_occRows_iff.1 (mem_occRows_iff.2 ⟨hs.1, c,
        (mem_occCols_iff.1 hc).1, hs.2⟩)).2.choose_spec.2 hs.2)

/-- Cross out all remaining uncrossed occurrences of variable `v`. -/
noncomputable def projCrossOutStep {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (v : ProjVar k r n) :
    Finset (GoodTuple k r) × Finset (ProjCol k r n) :=
  (st.1 \ occRows st.1 st.2 v, st.2 \ occCols st.1 st.2 v)

/-- Unfolding identity for `projCrossOutStep`. -/
theorem projCrossOutStep_def {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (v : ProjVar k r n) :
    projCrossOutStep st v = (st.1 \ occRows st.1 st.2 v, st.2 \ occCols st.1 st.2 v) := rfl

@[simp, grind =] theorem fst_projCrossOutStep {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (v : ProjVar k r n) :
    (projCrossOutStep st v).1 = st.1 \ occRows st.1 st.2 v := rfl

@[simp, grind =] theorem snd_projCrossOutStep {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (v : ProjVar k r n) :
    (projCrossOutStep st v).2 = st.2 \ occCols st.1 st.2 v := rfl

/-- Inductively cross out all remaining occurrences of a sequence of variables `vs`. -/
noncomputable def crossOutSeq {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (vs : List (ProjVar k r n)) :
    Finset (GoodTuple k r) × Finset (ProjCol k r n) := vs.foldl projCrossOutStep st

@[simp] theorem crossOutSeq_nil {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) : crossOutSeq st [] = st := rfl

@[simp] theorem crossOutSeq_cons {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n))
    (v : ProjVar k r n) (vs : List (ProjVar k r n)) :
    crossOutSeq st (v :: vs) = crossOutSeq (projCrossOutStep st v) vs := rfl

/-- Sequential concatenation law for `crossOutSeq`. -/
theorem crossOutSeq_append {k r : ℕ} {n : Fin k → ℕ}
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (vs₁ vs₂ : List (ProjVar k r n)) :
    crossOutSeq st (vs₁ ++ vs₂) = crossOutSeq (crossOutSeq st vs₁) vs₂ := List.foldl_append

private lemma occRows_empty_after_crossOut {k r : ℕ} {n : Fin k → ℕ}
    {st st' : Finset (GoodTuple k r) × Finset (ProjCol k r n)} {v : ProjVar k r n}
    (h1 : st'.1 ⊆ (projCrossOutStep st v).1) (h2 : st'.2 ⊆ (projCrossOutStep st v).2) :
    occRows st'.1 st'.2 v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  obtain ⟨hp1, c, hc2, hpc⟩ := mem_occRows_iff.1 hp; have h_p := h1 hp1; have h_c := h2 hc2
  simp only [projCrossOutStep, Finset.mem_sdiff] at h_p h_c
  exact h_p.2 (mem_occRows_iff.2 ⟨h_p.1, c, h_c.1, hpc⟩)

/-- Predicate asserting that every step in `vs` crosses out at least one remaining occurrence. -/
def IsActiveSeq {k r : ℕ} {n : Fin k → ℕ} :
    Finset (GoodTuple k r) × Finset (ProjCol k r n) → List (ProjVar k r n) → Prop
  | _, [] => True
  | st, v :: vs => (occRows st.1 st.2 v).Nonempty ∧ IsActiveSeq (projCrossOutStep st v) vs

/-- Concatenation of two compatible active sequences is active. -/
theorem isActiveSeq_append {k r : ℕ} {n : Fin k → ℕ}
    {st : Finset (GoodTuple k r) × Finset (ProjCol k r n)} {vs₁ vs₂ : List (ProjVar k r n)}
    (h₁ : IsActiveSeq st vs₁) (h₂ : IsActiveSeq (crossOutSeq st vs₁) vs₂) :
    IsActiveSeq st (vs₁ ++ vs₂) := by
  induction vs₁ generalizing st with
  | nil => simpa using h₂
  | cons _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private lemma occRows_nonempty_of_mem_isActiveSeq {k r : ℕ} {n : Fin k → ℕ}
    {st st' : Finset (GoodTuple k r) × Finset (ProjCol k r n)}
    (h1 : st'.1 ⊆ st.1) (h2 : st'.2 ⊆ st.2) {vs : List (ProjVar k r n)}
    (hact : IsActiveSeq st' vs) {v : ProjVar k r n} (hv : v ∈ vs) :
    (occRows st.1 st.2 v).Nonempty := by
  induction vs generalizing st' with
  | nil => simp at hv
  | cons w _ ih =>
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact hact.1.mono fun p hp ↦ let ⟨hp1, c, hc2, hpc⟩ := mem_occRows_iff.1 hp
        mem_occRows_iff.2 ⟨h1 hp1, c, h2 hc2, hpc⟩
    · exact ih (Finset.sdiff_subset.trans h1) (Finset.sdiff_subset.trans h2) hact.2 hv'

/-- Every active crossing-out sequence has distinct variables. -/
theorem nodup_of_isActiveSeq {k r : ℕ} {n : Fin k → ℕ}
    {st : Finset (GoodTuple k r) × Finset (ProjCol k r n)} {vs : List (ProjVar k r n)}
    (h : IsActiveSeq st vs) : vs.Nodup := by
  induction vs generalizing st with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    rw [List.nodup_cons]; refine ⟨fun hv ↦ ?_, ih h.2⟩
    have hne := occRows_nonempty_of_mem_isActiveSeq Finset.Subset.rfl Finset.Subset.rfl h.2 hv
    rw [occRows_empty_after_crossOut Finset.Subset.rfl Finset.Subset.rfl] at hne
    exact Finset.not_nonempty_empty hne

/-- Rows belonging to a set of orbits `U`. -/
noncomputable def orbitRows {k r : ℕ} [NeZero r] (U : Finset (Orbit k r)) :
    Finset (GoodTuple k r) := Finset.univ.filter (fun p ↦ Orbit.mk p ∈ U)

/-- Columns belonging to slice sets `U_slices`. -/
def sliceCols {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    (U_slices : ∀ t : Fin k, Finset (Fin (n t - r))) : Finset (ProjCol k r n) :=
  Finset.univ.filter (fun c ↦ c.2.2 ∈ U_slices c.1)

/-- Columns of a `t`-block with slice indices in `S`. -/
def blockCols {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    (t : Fin k) (S : Finset (Fin (n t - r))) : Finset (ProjCol k r n) :=
  (Finset.univ ×ˢ S).image (fun ms : ZMod r × Fin (n t - r) ↦ (⟨t, ms⟩ : ProjCol k r n))

@[simp] theorem mem_orbitRows_iff {k r : ℕ} [NeZero r] {U : Finset (Orbit k r)}
    {p : GoodTuple k r} : p ∈ orbitRows U ↔ Orbit.mk p ∈ U := by simp [orbitRows]

@[simp] theorem mem_sliceCols_iff {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    {U_slices : ∀ t : Fin k, Finset (Fin (n t - r))} {c : ProjCol k r n} :
    c ∈ sliceCols U_slices ↔ c.2.2 ∈ U_slices c.1 := by simp [sliceCols]

/-- Membership characterization for `blockCols t S`. -/
theorem mem_blockCols_iff {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    {t : Fin k} {S : Finset (Fin (n t - r))} {c : ProjCol k r n} :
    c ∈ blockCols t S ↔ ∃ h : c.1 = t, (h ▸ c.2.2) ∈ S := by
  rcases c with ⟨tc, m, s⟩
  simp only [blockCols, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨_, _⟩, hs', h⟩ ↦ by cases h; exact ⟨rfl, hs'⟩,
    fun ⟨h, hs⟩ ↦ by subst h; exact ⟨⟨m, s⟩, hs, rfl⟩⟩

@[simp] theorem mem_blockCols_mk {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    {t : Fin k} {S : Finset (Fin (n t - r))} {m : ZMod r} {s : Fin (n t - r)} :
    (⟨t, m, s⟩ : ProjCol k r n) ∈ blockCols t S ↔ s ∈ S := by simp [mem_blockCols_iff]

/-- Row containment inside a maximal uncrossed `t`-block: if a variable `v` occurs in a row
of `orbitRows B` and a column of `blockCols t S`, then every occurrence of `v` among
`remRows ⊆ orbitRows U` lies in `orbitRows B`. -/
theorem occRows_subset_blockRows {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    {U : Finset (Orbit k r)} {O : Orbit k r} {t : Fin k}
    {S : Finset (Fin (n t - r))} {remRows : Finset (GoodTuple k r)}
    {remCols : Finset (ProjCol k r n)} {v : ProjVar k r n} (hrem : remRows ⊆ orbitRows U)
    {p₀ : GoodTuple k r} (hp₀ : p₀ ∈ orbitRows (maximalUncrossedBlock U t O))
    {c₀ : ProjCol k r n} (hc₀ : c₀ ∈ blockCols t S) (hv : projEntry p₀ c₀ = some v) :
    occRows remRows remCols v ⊆ orbitRows (maximalUncrossedBlock U t O) := by
  intro p hp; obtain ⟨hprem, c, -, hpc⟩ := mem_occRows_iff.1 hp
  obtain ⟨hct, -⟩ := mem_blockCols_iff.1 hc₀
  rcases c₀ with ⟨t₀, m₀, s₀⟩; rcases c with ⟨tc, mc, sc⟩; dsimp at hct; subst hct
  obtain ⟨-, rfl⟩ := (projEntry_eq_some_iff p₀ ⟨t₀, m₀, s₀⟩ v).1 hv
  obtain ⟨-, hv'⟩ := (projEntry_eq_some_iff p ⟨tc, mc, sc⟩ _).1 hpc
  cases congrArg Sigma.fst hv'
  have hdiff : DifferOnlyAt t₀ (Orbit.mk p₀) (Orbit.mk p) := (differOnlyAt_iff_exists _ _ _).2
    ⟨p₀, rfl, p, rfl, fun s hs ↦ (congrFun (projVar_snd_snd_eq hv') ⟨s, hs⟩).symm⟩
  exact mem_orbitRows_iff.2 (mem_maximalUncrossedBlock_iff.2 ⟨mem_orbitRows_iff.1 (hrem hprem),
    differOnlyAt_trans (mem_maximalUncrossedBlock_iff.1 (mem_orbitRows_iff.1 hp₀)).2 hdiff⟩)

/-- Column containment inside a maximal uncrossed `t`-block: under the same hypothesis, every
occurrence of `v` in `remCols` lies in `blockCols t S`. -/
theorem occCols_subset_blockCols {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    {t : Fin k} {S : Finset (Fin (n t - r))} {remRows : Finset (GoodTuple k r)}
    {remCols : Finset (ProjCol k r n)} {v : ProjVar k r n} {p₀ : GoodTuple k r}
    {c₀ : ProjCol k r n} (hc₀ : c₀ ∈ blockCols t S) (hv : projEntry p₀ c₀ = some v) :
    occCols remRows remCols v ⊆ blockCols t S := by
  intro c hc; obtain ⟨-, p, -, hpc⟩ := mem_occCols_iff.1 hc
  obtain ⟨hct, hc₀S⟩ := mem_blockCols_iff.1 hc₀
  rcases c₀ with ⟨t₀, m₀, s₀⟩; rcases c with ⟨tc, mc, sc⟩; dsimp at hct hc₀S; subst hct
  obtain ⟨-, rfl⟩ := (projEntry_eq_some_iff p₀ ⟨t₀, m₀, s₀⟩ v).1 hv
  obtain ⟨-, hv'⟩ := (projEntry_eq_some_iff p ⟨tc, mc, sc⟩ _).1 hpc
  cases congrArg Sigma.fst hv'
  rw [show sc = s₀ from projVar_snd_fst_eq hv']; exact mem_blockCols_mk.2 hc₀S

private lemma card_orbitRows {k r : ℕ} [NeZero r] (hk : 0 < k) (U : Finset (Orbit k r)) :
    (orbitRows U).card = r * U.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Orbit.mk) (t := U) fun _ hp ↦ mem_orbitRows_iff.1 hp]
  have h : ∀ O ∈ U, ((orbitRows U).filter fun p ↦ Orbit.mk p = O).card = r := fun O hO ↦ by
    rw [← Fintype.card_coe]
    refine (Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)).trans (card_orbit_fiber hk O)
    simp only [Finset.mem_filter, mem_orbitRows_iff, mem_orbit_iff, and_iff_right_iff_imp]
    exact fun hp ↦ hp.symm ▸ hO
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_blockCols {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    (t : Fin k) (S : Finset (Fin (n t - r))) : (blockCols (r := r) t S).card = r * S.card := by
  rw [blockCols, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_product, Finset.card_univ, ZMod.card]

private lemma card_orbitRows_coord_eq {k r : ℕ} [NeZero r]
    (B : Finset (Orbit k r)) (t : Fin k) (m : ZMod r) :
    ((orbitRows B).filter (fun p ↦ p.1 t = m)).card = B.card :=
  Finset.card_bij' (fun p _ ↦ Orbit.mk p) (fun O _ ↦ (exists_mem_orbit_coord_eq O t m).choose)
    (fun _ hp ↦ mem_orbitRows_iff.1 (Finset.mem_filter.1 hp).1)
    (fun O hO ↦ let hs := (exists_mem_orbit_coord_eq O t m).choose_spec
      Finset.mem_filter.2 ⟨mem_orbitRows_iff.2 (((mem_orbit_iff _ O).1 hs.1).symm ▸ hO), hs.2⟩)
    (fun p hp ↦ let hs := (exists_mem_orbit_coord_eq (Orbit.mk p) t m).choose_spec
      eq_of_mem_orbit_coord_eq hs.1 rfl (hs.2.trans (Finset.mem_filter.1 hp).2.symm))
    (fun O _ ↦ (mem_orbit_iff _ O).1 (exists_mem_orbit_coord_eq O t m).choose_spec.1)

private lemma exists_row_in_block_of_col {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    {B : Finset (Orbit k r)} {t : Fin k} {S : Finset (Fin (n t - r))}
    {curRows : Finset (GoodTuple k r)} {curCols : Finset (ProjCol k r n)}
    (hcard_S : S.card = B.card)
    (φ : {p : GoodTuple k r // p ∈ orbitRows B \ curRows} ↪
      {c : ProjCol k r n // c ∈ blockCols t S \ curCols})
    (hφ : ∀ p, (projEntry p.1 (φ p).1).isSome)
    {c₀ : ProjCol k r n} (hc₀_cur : c₀ ∈ curCols) (hc₀_BC : c₀ ∈ blockCols t S) :
    ∃ p₀ ∈ curRows ∩ orbitRows B, (projEntry p₀ c₀).isSome := by
  by_contra hno; push Not at hno; obtain ⟨hc₀_t, -⟩ := mem_blockCols_iff.1 hc₀_BC
  let Tm := (orbitRows B).filter (fun p ↦ p.1 t = c₀.2.1)
  have hTm_sub : Tm ⊆ orbitRows B \ curRows := fun p hp ↦ by
    obtain ⟨hp_BR, hp_t⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_sdiff.2 ⟨hp_BR, fun hp_cur ↦ ?_⟩
    have hsome : (projEntry p c₀).isSome := by
      rcases c₀ with ⟨tc, mc, sc⟩; dsimp at hc₀_t hp_t; subst hc₀_t; simp [projEntry, hp_t]
    exact absurd hsome (by simp [hno p (Finset.mem_inter.2 ⟨hp_cur, hp_BR⟩)])
  have hTm_card : Tm.card = B.card := card_orbitRows_coord_eq B t c₀.2.1
  let Cm := (blockCols (r := r) t S \ curCols).filter (fun c ↦ c.1 = t ∧ c.2.1 = c₀.2.1)
  have hφ_in : ∀ p : {p // p ∈ Tm}, (φ ⟨p.1, hTm_sub p.2⟩).1 ∈ Cm := fun p ↦ by
    have hmem := (φ ⟨p.1, hTm_sub p.2⟩).2; have hsome := hφ ⟨p.1, hTm_sub p.2⟩
    obtain ⟨hct, -⟩ := mem_blockCols_iff.1 (Finset.mem_sdiff.1 hmem).1
    have hval : p.1.1 (φ ⟨p.1, hTm_sub p.2⟩).1.1 = (φ ⟨p.1, hTm_sub p.2⟩).1.2.1 := by
      by_contra hne; simp [projEntry, hne] at hsome
    exact Finset.mem_filter.2 ⟨hmem, hct, by rw [← hval, hct, (Finset.mem_filter.1 p.2).2]⟩
  have hle1 : Tm.card ≤ Cm.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective
      (fun p : {p // p ∈ Tm} ↦ (⟨(φ ⟨p.1, hTm_sub p.2⟩).1, hφ_in p⟩ : {c // c ∈ Cm}))
      fun _ _ hp ↦ Subtype.ext (congrArg (fun x : {p // p ∈ orbitRows B \ curRows} ↦ x.1)
        (φ.injective (Subtype.ext (congrArg (fun x : {c // c ∈ Cm} ↦ x.1) hp))))
  have hCm_ssub : Cm ⊂ (blockCols (r := r) t S).filter (fun c ↦ c.1 = t ∧ c.2.1 = c₀.2.1) :=
    (Finset.ssubset_iff_of_subset fun c hc ↦ Finset.mem_filter.2
      ⟨(Finset.mem_sdiff.1 (Finset.mem_filter.1 hc).1).1, (Finset.mem_filter.1 hc).2⟩).2
      ⟨c₀, Finset.mem_filter.2 ⟨hc₀_BC, hc₀_t, rfl⟩,
        fun hm ↦ (Finset.mem_sdiff.1 (Finset.mem_filter.1 hm).1).2 hc₀_cur⟩
  have hBC_filter :
      ((blockCols (r := r) t S).filter (fun c ↦ c.1 = t ∧ c.2.1 = c₀.2.1)).card ≤ S.card := by
    refine (Finset.card_le_card (t := S.image (fun s : Fin (n t - r) ↦ (⟨t, c₀.2.1, s⟩ :
        ProjCol k r n))) fun c hc ↦ ?_).trans Finset.card_image_le
    obtain ⟨hcBC, hct, hcm⟩ := Finset.mem_filter.1 hc; obtain ⟨_, hcS⟩ := mem_blockCols_iff.1 hcBC
    rcases c with ⟨tc, mc, sc⟩; dsimp at hct hcm hcS; subst hct; subst hcm
    exact Finset.mem_image.2 ⟨sc, hcS, rfl⟩
  have hlt := Finset.card_lt_card hCm_ssub; omega

private lemma block_matching_step {k r : ℕ} {n : Fin k → ℕ}
    {BR : Finset (GoodTuple k r)} {BC : Finset (ProjCol k r n)}
    {curRows : Finset (GoodTuple k r)} {curCols : Finset (ProjCol k r n)} {v : ProjVar k r n}
    (hsub_c : occCols curRows curCols v ⊆ curCols ∩ BC)
    (φ : {p : GoodTuple k r // p ∈ BR \ curRows} ↪ {c : ProjCol k r n // c ∈ BC \ curCols})
    (hφ : ∀ p, (projEntry p.1 (φ p).1).isSome) :
    ∃ φ' : {p : GoodTuple k r // p ∈ BR \ (projCrossOutStep (curRows, curCols) v).1} ↪
        {c : ProjCol k r n // c ∈ BC \ (projCrossOutStep (curRows, curCols) v).2},
      ∀ p, (projEntry p.1 (φ' p).1).isSome := by
  classical
  set next := projCrossOutStep (curRows, curCols) v
  have hp_occ : ∀ {p : GoodTuple k r}, p ∈ BR \ next.1 → p ∉ BR \ curRows →
      p ∈ occRows curRows curCols v := fun hp hn ↦ by
    have h1 := Finset.mem_sdiff.1 hp; by_contra hno
    exact hn (Finset.mem_sdiff.2 ⟨h1.1, fun hc ↦ h1.2 (Finset.mem_sdiff.2 ⟨hc, hno⟩)⟩)
  let g : {p : GoodTuple k r // p ∈ BR \ next.1} → {c : ProjCol k r n // c ∈ BC \ next.2} :=
    fun ⟨p, hp⟩ ↦ if h : p ∈ BR \ curRows then
      ⟨(φ ⟨p, h⟩).1, Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 (φ ⟨p, h⟩).2).1,
        fun hc ↦ (Finset.mem_sdiff.1 (φ ⟨p, h⟩).2).2 (Finset.sdiff_subset hc)⟩⟩
    else have hc_sp := (mem_occRows_iff.1 (hp_occ hp h)).2.choose_spec
      have hc_occ : _ ∈ occCols curRows curCols v :=
        mem_occCols_iff.2 ⟨hc_sp.1, p, (mem_occRows_iff.1 (hp_occ hp h)).1, hc_sp.2⟩
      ⟨_, Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 (hsub_c hc_occ)).2,
        fun hc_n ↦ (Finset.mem_sdiff.1 hc_n).2 hc_occ⟩⟩
  have hg_inj : Function.Injective g := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq ↦ by
    have hval : (g ⟨p₁, hp₁⟩).1 = (g ⟨p₂, hp₂⟩).1 := congrArg Subtype.val heq
    by_cases h1 : p₁ ∈ BR \ curRows <;> by_cases h2 : p₂ ∈ BR \ curRows <;>
      simp only [g, h1, h2, ↓reduceDIte] at hval
    · exact Subtype.ext (congrArg (fun x : {p // p ∈ BR \ curRows} ↦ x.1)
        (φ.injective (Subtype.ext hval)))
    · exact False.elim ((Finset.mem_sdiff.1 (φ ⟨p₁, h1⟩).2).2
        (hval ▸ (mem_occRows_iff.1 (hp_occ hp₂ h2)).2.choose_spec.1))
    · exact False.elim ((Finset.mem_sdiff.1 (φ ⟨p₂, h2⟩).2).2
        (hval.symm ▸ (mem_occRows_iff.1 (hp_occ hp₁ h1)).2.choose_spec.1))
    · exact Subtype.ext (projEntry_row_inj (mem_occRows_iff.1 (hp_occ hp₁ h1)).2.choose_spec.2
        (hval ▸ (mem_occRows_iff.1 (hp_occ hp₂ h2)).2.choose_spec.2))
  exact ⟨⟨g, hg_inj⟩, fun ⟨p, hp⟩ ↦ by
    by_cases h1 : p ∈ BR \ curRows <;> simp only [Function.Embedding.coeFn_mk, g, h1, ↓reduceDIte]
    · exact hφ ⟨p, h1⟩
    · simp [(mem_occRows_iff.1 (hp_occ hp h1)).2.choose_spec.2]⟩

private lemma exists_crossOut_block_aux {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    (U : Finset (Orbit k r)) (O : Orbit k r) (t : Fin k) (S : Finset (Fin (n t - r)))
    (remRows0 : Finset (GoodTuple k r)) (remCols0 : Finset (ProjCol k r n))
    (hrem0_sub : remRows0 ⊆ orbitRows U) (hcard_S : S.card = (maximalUncrossedBlock U t O).card) :
    ∀ (m : ℕ) (curRows : Finset (GoodTuple k r)) (curCols : Finset (ProjCol k r n)),
      (curRows ∩ orbitRows (maximalUncrossedBlock U t O)).card = m →
      remRows0 \ orbitRows (maximalUncrossedBlock U t O) ⊆ curRows → curRows ⊆ remRows0 →
      remCols0 \ blockCols t S ⊆ curCols → curCols ⊆ remCols0 →
      (curRows ∩ orbitRows (maximalUncrossedBlock U t O)).card = (curCols ∩ blockCols t S).card →
      (∃ φ : {p : GoodTuple k r // p ∈ orbitRows (maximalUncrossedBlock U t O) \ curRows} ↪
          {c : ProjCol k r n // c ∈ blockCols t S \ curCols},
        ∀ p, (projEntry p.1 (φ p).1).isSome) →
      ∃ vs : List (ProjVar k r n), IsActiveSeq (curRows, curCols) vs ∧
        crossOutSeq (curRows, curCols) vs =
          (remRows0 \ orbitRows (maximalUncrossedBlock U t O), remCols0 \ blockCols t S) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro curRows curCols hm hlo_r hhi_r hlo_c hhi_c hcard_eq ⟨φ, hφ⟩
    by_cases hdone : (curCols ∩ blockCols (r := r) t S).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hdone; obtain ⟨hc₀_cur, hc₀_BC⟩ := Finset.mem_inter.1 hc₀
      obtain ⟨p₀, hp₀_inter, hsome⟩ := exists_row_in_block_of_col hcard_S φ hφ hc₀_cur hc₀_BC
      obtain ⟨hp₀_cur, hp₀_BR⟩ := Finset.mem_inter.1 hp₀_inter
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      have hsub_r : occRows curRows curCols v ⊆ curRows ∩ orbitRows (maximalUncrossedBlock U t O) :=
        fun p hp ↦ Finset.mem_inter.2 ⟨(mem_occRows_iff.1 hp).1,
          occRows_subset_blockRows (hhi_r.trans hrem0_sub) hp₀_BR hc₀_BC hv hp⟩
      have hsub_c : occCols curRows curCols v ⊆ curCols ∩ blockCols (r := r) t S := fun c hc ↦
        Finset.mem_inter.2 ⟨(mem_occCols_iff.1 hc).1, occCols_subset_blockCols hc₀_BC hv hc⟩
      set next := projCrossOutStep (curRows, curCols) v
      have hp₀_occ : p₀ ∈ occRows curRows curCols v := mem_occRows_iff.2 ⟨hp₀_cur, c₀, hc₀_cur, hv⟩
      have hsplit_r : next.1 ∩ orbitRows (maximalUncrossedBlock U t O) =
          (curRows ∩ orbitRows (maximalUncrossedBlock U t O)) \ occRows curRows curCols v := by
        ext p; simp [next, projCrossOutStep]; tauto
      have hsplit_c : next.2 ∩ blockCols (r := r) t S =
          (curCols ∩ blockCols (r := r) t S) \ occCols curRows curCols v := by
        ext c; simp [next, projCrossOutStep]; tauto
      have hlt_m : (next.1 ∩ orbitRows (maximalUncrossedBlock U t O)).card < m := by
        rw [hsplit_r, Finset.card_sdiff_of_subset hsub_r, ← hm]
        exact Nat.sub_lt (hm ▸ Finset.card_pos.2 ⟨p₀, hp₀_inter⟩) (Finset.card_pos.2 ⟨p₀, hp₀_occ⟩)
      have hnext_eq : (next.1 ∩ orbitRows (maximalUncrossedBlock U t O)).card =
          (next.2 ∩ blockCols (r := r) t S).card := by
        rw [hsplit_r, hsplit_c, Finset.card_sdiff_of_subset hsub_r,
          Finset.card_sdiff_of_subset hsub_c, hcard_eq, card_occRows_eq_card_occCols]
      obtain ⟨vs, hact, hseq⟩ := ih _ hlt_m next.1 next.2 rfl
        (fun p hp ↦ Finset.mem_sdiff.2 ⟨hlo_r hp,
          fun ho ↦ (Finset.mem_sdiff.1 hp).2 (Finset.mem_inter.1 (hsub_r ho)).2⟩)
        (Finset.sdiff_subset.trans hhi_r)
        (fun c hc ↦ Finset.mem_sdiff.2 ⟨hlo_c hc,
          fun ho ↦ (Finset.mem_sdiff.1 hc).2 (Finset.mem_inter.1 (hsub_c ho)).2⟩)
        (Finset.sdiff_subset.trans hhi_c) hnext_eq (block_matching_step hsub_c φ hφ)
      exact ⟨v :: vs, ⟨⟨p₀, hp₀_occ⟩, hact⟩, by simpa [crossOutSeq_cons] using hseq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hdone
      have hr0 : curRows ∩ orbitRows (maximalUncrossedBlock U t O) = ∅ :=
        Finset.card_eq_zero.1 (hcard_eq.trans (by rw [hdone, Finset.card_empty]))
      have hr_eq : curRows = remRows0 \ orbitRows (maximalUncrossedBlock U t O) :=
        Finset.Subset.antisymm (fun p hp ↦ Finset.mem_sdiff.2 ⟨hhi_r hp,
          fun hpB ↦ Finset.notMem_empty p (hr0 ▸ Finset.mem_inter.2 ⟨hp, hpB⟩)⟩) hlo_r
      have hc_eq : curCols = remCols0 \ blockCols (r := r) t S :=
        Finset.Subset.antisymm (fun c hc ↦ Finset.mem_sdiff.2 ⟨hhi_c hc,
          fun hcB ↦ Finset.notMem_empty c (hdone ▸ Finset.mem_inter.2 ⟨hc, hcB⟩)⟩) hlo_c
      exact ⟨[], trivial, by simp [hr_eq, hc_eq]⟩

/-- Block crossing theorem: inside a maximal uncrossed `t`-block
`B = maximalUncrossedBlock U t O` and a slice subset `S` of the same cardinality with
`blockCols t S ⊆ remCols`, there exists an active sequence of variable crossings removing
precisely all rows of `B` and all columns `(t, m, s)` with `s ∈ S`. -/
theorem exists_crossOut_block {k r : ℕ} [NeZero r] (hk : 0 < k) {n : Fin k → ℕ}
    (U : Finset (Orbit k r)) (remCols : Finset (ProjCol k r n))
    (O : Orbit k r) (t : Fin k) {S : Finset (Fin (n t - r))} (hC : blockCols t S ⊆ remCols)
    (hcard_S : S.card = (maximalUncrossedBlock U t O).card) :
    ∃ vs : List (ProjVar k r n), IsActiveSeq (orbitRows U, remCols) vs ∧
      crossOutSeq (orbitRows U, remCols) vs =
        (orbitRows (U \ maximalUncrossedBlock U t O), remCols \ blockCols t S) := by
  classical
  set B := maximalUncrossedBlock U t O
  have hb_rows : orbitRows B ⊆ orbitRows U :=
    fun _ hp ↦ mem_orbitRows_iff.2 (maximalUncrossedBlock_subset U t O (mem_orbitRows_iff.1 hp))
  have hcard_eq : (orbitRows U ∩ orbitRows B).card = (remCols ∩ blockCols t S).card := by
    rw [Finset.inter_eq_right.2 hb_rows, Finset.inter_eq_right.2 hC,
      card_orbitRows hk, card_blockCols, hcard_S]
  have he : ∀ p : {p : GoodTuple k r // p ∈ orbitRows B \ orbitRows U}, False :=
    fun ⟨_, hp⟩ ↦ (Finset.mem_sdiff.1 hp).2 (hb_rows (Finset.mem_sdiff.1 hp).1)
  obtain ⟨vs, hact, hseq⟩ := exists_crossOut_block_aux U O t S (orbitRows U) remCols
    Finset.Subset.rfl hcard_S _ (orbitRows U) remCols rfl Finset.sdiff_subset
    Finset.Subset.rfl Finset.sdiff_subset Finset.Subset.rfl hcard_eq
    ⟨⟨fun p ↦ (he p).elim, fun p ↦ (he p).elim⟩, fun p ↦ (he p).elim⟩
  rw [show orbitRows U \ orbitRows B = orbitRows (U \ B) by ext; simp [Finset.mem_sdiff]] at hseq
  exact ⟨vs, hact, hseq⟩

/-- Specialization of `exists_crossOut_block` to slice-closed uncrossed columns
`sliceCols U_slices`. -/
theorem exists_crossOut_block_sliceCols {k r : ℕ} [NeZero r] (hk : 0 < k) {n : Fin k → ℕ}
    (U : Finset (Orbit k r)) (U_slices : ∀ s : Fin k, Finset (Fin (n s - r)))
    (O : Orbit k r) (t : Fin k) {S : Finset (Fin (n t - r))} (hSU : S ⊆ U_slices t)
    (hcard_S : S.card = (maximalUncrossedBlock U t O).card) :
    ∃ vs : List (ProjVar k r n), IsActiveSeq (orbitRows U, sliceCols U_slices) vs ∧
      crossOutSeq (orbitRows U, sliceCols U_slices) vs =
        (orbitRows (U \ maximalUncrossedBlock U t O),
         sliceCols (Function.update U_slices t (U_slices t \ S))) := by
  have hC : blockCols (r := r) t S ⊆ sliceCols U_slices := fun c hc ↦ by
    obtain ⟨hct, hcS⟩ := mem_blockCols_iff.1 hc
    rcases c with ⟨tc, m, s⟩; dsimp at hct hcS; subst hct; exact mem_sliceCols_iff.2 (hSU hcS)
  obtain ⟨vs, hact, hseq⟩ := exists_crossOut_block hk U (sliceCols U_slices) O t hC hcard_S
  rw [show sliceCols U_slices \ blockCols t S =
      sliceCols (Function.update U_slices t (U_slices t \ S)) by
      ext ⟨tc, m, s⟩; by_cases hct : tc = t
      · subst hct; simp [sliceCols, mem_blockCols_mk, Function.update_self]
      · simp [sliceCols, mem_blockCols_iff, hct]] at hseq
  exact ⟨vs, hact, hseq⟩

/-- Extracting an injective matching from rows to columns from a crossing-out sequence that
crosses out all rows. -/
theorem exists_embedding_of_crossOutSeq_eq_empty {k r : ℕ} {n : Fin k → ℕ}
    {remRows : Finset (GoodTuple k r)} {remCols remCols' : Finset (ProjCol k r n)}
    {vs : List (ProjVar k r n)} (hseq : crossOutSeq (remRows, remCols) vs = (∅, remCols')) :
    ∃ colSel : {p : GoodTuple k r // p ∈ remRows} ↪ {c : ProjCol k r n // c ∈ remCols},
      ∀ p, ∃ v ∈ vs, projEntry p.1 (colSel p).1 = some v := by
  classical
  induction vs generalizing remRows remCols with
  | nil =>
    simp only [crossOutSeq_nil, Prod.mk.injEq] at hseq
    have he : ∀ p : {p : GoodTuple k r // p ∈ remRows}, False :=
      fun ⟨p, hp⟩ ↦ Finset.notMem_empty p (hseq.1 ▸ hp)
    exact ⟨⟨fun p ↦ (he p).elim, fun p ↦ (he p).elim⟩, fun p ↦ (he p).elim⟩
  | cons v vs ih =>
    rw [crossOutSeq_cons] at hseq; obtain ⟨colSel', hcolSel'⟩ := ih hseq
    let f : {p : GoodTuple k r // p ∈ remRows} → {c : ProjCol k r n // c ∈ remCols} :=
      fun ⟨p, hp⟩ ↦ if h : p ∈ occRows remRows remCols v then
        ⟨(mem_occRows_iff.1 h).2.choose, (mem_occRows_iff.1 h).2.choose_spec.1⟩
      else let c' := colSel' ⟨p, Finset.mem_sdiff.2 ⟨hp, h⟩⟩; ⟨c'.1, Finset.sdiff_subset c'.2⟩
    have hf : Function.Injective f := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq ↦ by
      have hval : (f ⟨p₁, hp₁⟩).1 = (f ⟨p₂, hp₂⟩).1 := congrArg Subtype.val heq
      by_cases h1 : p₁ ∈ occRows remRows remCols v <;>
        by_cases h2 : p₂ ∈ occRows remRows remCols v <;> simp only [f, h1, h2, ↓reduceDIte] at hval
      · exact Subtype.ext (projEntry_row_inj (mem_occRows_iff.1 h1).2.choose_spec.2
          (hval ▸ (mem_occRows_iff.1 h2).2.choose_spec.2))
      · have hocc : _ ∈ occCols remRows remCols v := mem_occCols_iff.2
          ⟨(mem_occRows_iff.1 h1).2.choose_spec.1, p₁, hp₁, (mem_occRows_iff.1 h1).2.choose_spec.2⟩
        exact False.elim ((Finset.mem_sdiff.1
          (colSel' ⟨p₂, Finset.mem_sdiff.2 ⟨hp₂, h2⟩⟩).2).2 (hval ▸ hocc))
      · have hocc : _ ∈ occCols remRows remCols v := mem_occCols_iff.2
          ⟨(mem_occRows_iff.1 h2).2.choose_spec.1, p₂, hp₂, (mem_occRows_iff.1 h2).2.choose_spec.2⟩
        exact False.elim ((Finset.mem_sdiff.1
          (colSel' ⟨p₁, Finset.mem_sdiff.2 ⟨hp₁, h1⟩⟩).2).2 (hval.symm ▸ hocc))
      · exact Subtype.ext (congrArg (fun x : {p // p ∈ (projCrossOutStep (remRows, remCols) v).1} ↦
          x.1) (colSel'.injective (Subtype.ext hval)))
    exact ⟨⟨f, hf⟩, fun ⟨p, hp⟩ ↦ by
      by_cases h : p ∈ occRows remRows remCols v <;>
        simp only [Function.Embedding.coeFn_mk, f, h, ↓reduceDIte]
      · exact ⟨v, List.mem_cons_self, (mem_occRows_iff.1 h).2.choose_spec.2⟩
      · obtain ⟨w, hw, hproj⟩ := hcolSel' ⟨p, Finset.mem_sdiff.2 ⟨hp, h⟩⟩
        exact ⟨w, List.mem_cons_of_mem v hw, hproj⟩⟩

/-- Equivalence between the matrix dimension inequality `|P_r^{(k)}| ≤ r * ∑ t, (n_t - r)`
and `r^(k-1) + (k-1) ≤ ∑ t, n_t`. -/
theorem card_goodTuple_le_card_projCol_iff {k r : ℕ} [NeZero r] (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t) :
    Fintype.card (GoodTuple k r) ≤ Fintype.card (ProjCol k r n) ↔
      r ^ (k - 1) + (k - 1) ≤ ∑ t : Fin k, n t := by
  have hrow := card_goodTuple_add k r hk; rw [card_projCol]
  have hsum : ∑ t : Fin k, (n t - r) + k * r = ∑ t : Fin k, n t := by
    rw [← Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hn t), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcol : r * ∑ t : Fin k, (n t - r) + k * r ^ 2 = r * ∑ t : Fin k, n t := by rw [← hsum]; ring
  have hrpow : r * (r ^ (k - 1) + (k - 1)) = r ^ k + (k - 1) * r := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega)]; ring
  exact ⟨fun h ↦ Nat.le_of_mul_le_mul_left
    (by rw [hrpow, ← hrow, ← hcol]; exact Nat.add_le_add_right h (k * r ^ 2)) (NeZero.pos r),
    fun h ↦ by have hmul := Nat.mul_le_mul_left r h; rw [hrpow, ← hrow, ← hcol] at hmul; omega⟩

private lemma exists_crossOut_orbits_aux {k r : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ} :
    ∀ (m : ℕ) (U : Finset (Orbit k r)) (U_slices : ∀ t : Fin k, Finset (Fin (n t - r))),
      U.card = m → U.card ≤ ∑ t : Fin k, (U_slices t).card →
      ∃ vs : List (ProjVar k r n), IsActiveSeq (orbitRows U, sliceCols U_slices) vs ∧
        (crossOutSeq (orbitRows U, sliceCols U_slices) vs).1 = ∅ := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U U_slices hm hle
    by_cases hU : U.Nonempty
    · obtain ⟨O, hO⟩ := hU
      have hex_t : ∃ t : Fin k, (maximalUncrossedBlock U t O).card ≤ (U_slices t).card := by
        by_contra hno; push Not at hno
        have hsum1 : (∑ t : Fin k, (U_slices t).card) + k ≤
            ∑ t : Fin k, (maximalUncrossedBlock U t O).card := by
          simpa [Finset.sum_add_distrib] using
            Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ Nat.succ_le_of_lt (hno t)
        have hunion_le :
            (Finset.univ.biUnion (fun t ↦ maximalUncrossedBlock U t O)).card ≤ U.card :=
          Finset.card_le_card (Finset.biUnion_subset.2 fun t _ ↦ maximalUncrossedBlock_subset U t O)
        have hid := card_biUnion_maximalUncrossedBlock_add hk hO; omega
      obtain ⟨t, ht⟩ := hex_t; obtain ⟨S, hSU, hS_card⟩ := Finset.exists_subset_card_eq ht
      obtain ⟨vs₁, hact₁, hseq₁⟩ :=
        exists_crossOut_block_sliceCols (by omega) U U_slices O t hSU hS_card
      set U' := U \ maximalUncrossedBlock U t O
      set U_slices' := Function.update U_slices t (U_slices t \ S)
      have hU'_lt : U'.card < m := hm ▸ Finset.card_lt_card (Finset.sdiff_ssubset
        (maximalUncrossedBlock_subset U t O) ⟨O, mem_maximalUncrossedBlock_self t hO⟩)
      have hle' : U'.card ≤ ∑ s : Fin k, (U_slices' s).card := by
        have hS_sum :
            ∑ s : Fin k, (U_slices' s).card = (∑ s : Fin k, (U_slices s).card) - S.card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
            ← Finset.add_sum_erase Finset.univ (fun s ↦ (U_slices s).card) (Finset.mem_univ t),
            Finset.sum_congr (g := fun s ↦ (U_slices s).card) rfl fun s hs ↦ by
              simp [U_slices', Function.update_of_ne (Finset.mem_erase.1 hs).1]]
          simp only [U_slices', Function.update_self, Finset.card_sdiff_of_subset hSU]
          have hleS := Finset.card_le_card hSU; omega
        rw [Finset.card_sdiff_of_subset (maximalUncrossedBlock_subset U t O), hS_sum, ← hS_card]
        exact Nat.sub_le_sub_right hle S.card
      obtain ⟨vs₂, hact₂, hseq₂⟩ := ih U'.card hU'_lt U' U_slices' rfl hle'
      exact ⟨vs₁ ++ vs₂, isActiveSeq_append hact₁ (hseq₁ ▸ hact₂),
        by rw [crossOutSeq_append, hseq₁]; exact hseq₂⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hU; subst hU
      exact ⟨[], trivial, by simp [orbitRows]⟩

/-- Whenever `3 ≤ k`, `[NeZero r]`, `∀ t, r ≤ n t`, and `r^(k-1) + (k - 1) ≤ ∑ t, n t`,
there exists a sequence of distinct active variable crossings that crosses out all rows
`GoodTuple k r`, together with an embedding matching each row to the column of its
crossed-out variable. -/
theorem exists_crossOut_all_rows_of_bound {k r : ℕ} [NeZero r] (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t)
    (hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t : Fin k, n t) :
    ∃ (vs : List (ProjVar k r n)) (colSel : GoodTuple k r ↪ ProjCol k r n),
      vs.Nodup ∧ IsActiveSeq (Finset.univ, Finset.univ) vs ∧
      (crossOutSeq (Finset.univ, Finset.univ) vs).1 = ∅ ∧
      ∀ p : GoodTuple k r, ∃ v ∈ vs, projEntry p (colSel p) = some v := by
  have hcol_le := (card_goodTuple_le_card_projCol_iff hk hn).2 hbound
  rw [← card_mul_orbit_eq_card_goodTuple (by omega), card_projCol] at hcol_le
  have horb_le : (Finset.univ : Finset (Orbit k r)).card ≤
      ∑ t : Fin k, (Finset.univ : Finset (Fin (n t - r))).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Nat.le_of_mul_le_mul_left hcol_le (NeZero.pos r)
  obtain ⟨vs, hact, hseq⟩ := exists_crossOut_orbits_aux hk
    (Finset.univ : Finset (Orbit k r)).card Finset.univ (fun _ ↦ Finset.univ) rfl horb_le
  rw [show orbitRows (Finset.univ : Finset (Orbit k r)) = Finset.univ by ext; simp,
    show sliceCols (r := r) (fun _ ↦ Finset.univ) = Finset.univ by ext; simp] at hact hseq
  obtain ⟨colSel0, hcolSel0⟩ :=
    exists_embedding_of_crossOutSeq_eq_empty (Prod.ext hseq (rfl : _ = _))
  exact ⟨vs, ⟨fun p ↦ (colSel0 ⟨p, Finset.mem_univ p⟩).1, fun _ _ heq ↦
    congrArg Subtype.val (colSel0.injective (Subtype.ext heq))⟩,
    nodup_of_isActiveSeq hact, hact, hseq, fun p ↦ hcolSel0 ⟨p, Finset.mem_univ p⟩⟩

/-- Three-tensor specialization (`k = 3`) of `exists_crossOut_all_rows_of_bound`. -/
theorem exists_crossOut_all_rows_finThree {r : ℕ} [NeZero r]
    {n : Fin 3 → ℕ} (hn : ∀ t : Fin 3, r ≤ n t) (hbound : r ^ 2 + 2 ≤ n 0 + n 1 + n 2) :
    ∃ (vs : List (ProjVar 3 r n)) (colSel : GoodTuple 3 r ↪ ProjCol 3 r n),
      vs.Nodup ∧ IsActiveSeq (Finset.univ, Finset.univ) vs ∧
      (crossOutSeq (Finset.univ, Finset.univ) vs).1 = ∅ ∧
      ∀ p : GoodTuple 3 r, ∃ v ∈ vs, projEntry p (colSel p) = some v :=
  exists_crossOut_all_rows_of_bound (by decide) hn
    (by simpa [Fin.sum_univ_three, add_assoc] using hbound)

/-! ### Concrete witnesses and `0`-block example in `Orbit 3 5` -/

/-- Witness that `IsGoodTuple` is non-vacuous. -/
theorem isGoodTuple_example_witness : IsGoodTuple 3 5 ![1, 2, 4] :=
  (isGoodTuple_finThree_iff 5 _).2 (by decide)

/-- Witness that `IsGoodTuple` is non-tautological. -/
theorem not_isGoodTuple_example_witness : ¬ IsGoodTuple 3 5 ![1, 2, 2] := by
  rw [isGoodTuple_finThree_iff]; decide

/-- First concrete good tuple `(1, 2, 4)` in `GoodTuple 3 5`. -/
def exampleTuple₁ : GoodTuple 3 5 := ⟨![1, 2, 4], isGoodTuple_example_witness⟩

/-- Second concrete good tuple `(3, 2, 4)` in `GoodTuple 3 5`. -/
def exampleTuple₂ : GoodTuple 3 5 := ⟨![3, 2, 4], (isGoodTuple_finThree_iff 5 _).2 (by decide)⟩

/-- Third concrete good tuple `(5, 2, 4) ≡ (0, 2, 4)` in `GoodTuple 3 5`. -/
def exampleTuple₃ : GoodTuple 3 5 := ⟨![0, 2, 4], (isGoodTuple_finThree_iff 5 _).2 (by decide)⟩

/-- The `0`-block (1-based `t = 1`) of size `3` formed by the orbits of `(1,2,4)`, `(3,2,4)`,
and `(5,2,4)` mod `5`. -/
noncomputable def exampleBlock : Finset (Orbit 3 5) :=
  {Orbit.mk exampleTuple₁, Orbit.mk exampleTuple₂, Orbit.mk exampleTuple₃}

private lemma example_orbit_ne {p q : GoodTuple 3 5} (h1 : q.1 1 = p.1 1) (h0 : q.1 0 ≠ p.1 0) :
    Orbit.mk p ≠ Orbit.mk q := by
  rw [ne_eq, orbitMk_eq_iff]; rintro ⟨a, ha⟩
  have hq0 := congrArg (fun x : GoodTuple 3 5 ↦ x.1 0) ha
  have hq1 := congrArg (fun x : GoodTuple 3 5 ↦ x.1 1) ha
  simp only [vadd_apply_goodTuple, h1] at hq0 hq1
  rw [show a = 0 by simpa using hq1, add_zero] at hq0; exact h0 hq0

private lemma example_differOnlyAt {p q : GoodTuple 3 5} (h1 : p.1 1 = q.1 1) (h2 : p.1 2 = q.1 2) :
    DifferOnlyAt (0 : Fin 3) (Orbit.mk p) (Orbit.mk q) :=
  (differOnlyAt_iff_exists _ _ _).2 ⟨p, rfl, q, rfl,
    fun s hs ↦ by fin_cases s <;> [exact False.elim (hs rfl); exact h1; exact h2]⟩

/-- The concrete set `exampleBlock` is a `0`-block (1-based `t = 1`). -/
theorem isTBlock_exampleBlock : IsTBlock (0 : Fin 3) exampleBlock := by
  rw [isTBlock_iff_differOnlyAt]
  have d12 := example_differOnlyAt (p := exampleTuple₁) (q := exampleTuple₂) rfl rfl
  have d13 := example_differOnlyAt (p := exampleTuple₁) (q := exampleTuple₃) rfl rfl
  have d23 := differOnlyAt_trans (differOnlyAt_symm d12) d13
  intro O₁ hO₁ O₂ hO₂; simp only [exampleBlock, Finset.mem_insert, Finset.mem_singleton] at hO₁ hO₂
  rcases hO₁ with rfl | rfl | rfl <;> rcases hO₂ with rfl | rfl | rfl <;>
    first | exact differOnlyAt_refl _ _ | exact d12 | exact d13 | exact d23 |
      exact differOnlyAt_symm d12 | exact differOnlyAt_symm d13 | exact differOnlyAt_symm d23

/-- The concrete `0`-block `exampleBlock` has cardinality `3`. -/
theorem card_exampleBlock : exampleBlock.card = 3 := by
  simp only [exampleBlock]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.2 (example_orbit_ne rfl (by decide))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨example_orbit_ne rfl (by decide), example_orbit_ne rfl (by decide)⟩

/-- Negative witness showing `IsTBlock` is non-trivial on `Orbit 3 5`. -/
theorem not_isTBlock_example_witness : ∃ B : Finset (Orbit 3 5), ¬ IsTBlock (0 : Fin 3) B := by
  let p : GoodTuple 3 5 := ⟨![1, 3, 4], (isGoodTuple_finThree_iff 5 _).2 (by decide)⟩
  refine ⟨{Orbit.mk exampleTuple₁, Orbit.mk p}, fun hB ↦ ?_⟩
  obtain ⟨p₂, hp₂, hm⟩ :=
    hB (Orbit.mk exampleTuple₁) (by simp) (Orbit.mk p) (by simp) exampleTuple₁ rfl
  obtain ⟨a, ha⟩ := exists_vadd_eq_of_mem_orbit (mem_orbitMk_self p) hp₂
  have h1 := hm 1 (by decide); have h2 := hm 2 (by decide); rw [← ha] at h1 h2
  simp only [vadd_apply_goodTuple, exampleTuple₁, p, Matrix.cons_val_one] at h1
  simp only [vadd_apply_goodTuple, exampleTuple₁, p, Matrix.cons_val_two] at h2
  rw [show a = 0 by simpa using h2.symm] at h1; revert h1; decide

end Arxiv240807550
