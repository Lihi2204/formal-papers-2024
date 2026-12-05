module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Mirza, Nikhil Karamchandani, Niranjan
   Balachandran, "Cascaded Group Testing", arXiv:2405.17917 (v1),
   https://arxiv.org/abs/2405.17917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cascaded Group Testing: Problem Formulation and Basic Definitions

Foundational definitions and elementary properties for cascaded group testing from Section 2
(`Sec:PF`) and Section 4 (`Sec:NonAd`) of Mirza, Karamchandani, and Balachandran,
*Cascaded Group Testing* (`arXiv:2405.17917v1`).

## Main declarations

- `CascadedTest`: an ordered subset of distinct items from a finite universe `V`.
- `CascadedTest.outcome`: the cascaded test output `min (t ∩ K)`, returning `some v` for the first
  defective item `v` in `t`, or `none` (representing `0 ∉ V`) if no item in `t` is defective.
- `CascadedTest.Precedes`: the strict precedence order `x <_t y` within a test `t`.
- `CascadedTest.erase`: removal of a single item `u` from a test `t` preserving relative order.
- `CascadedTest.ofFinPerm` and `CascadedTest.extendToFinPerm`: full-universe permutation tests on
  `Fin N` and extension of arbitrary tests to full permutations preserving `some v` outcomes.
- `TestingDesign`: a finite collection `𝒯` of cascaded tests on `V`.
- `TestingDesign.response`: the non-adaptive response map `Ω_𝒯` sending each candidate defective
  set `K` to its vector of test outcomes.
- `TestingDesign.IsFeasible`: injectivity of `Ω_𝒯` on subsets of `V` of cardinality at most `K`.
- `TestingDesign.firstCount`: the count `f_𝒯(S, v)` of tests in `𝒯` in which `v` appears first
  among `S`, together with the disjoint-fibers bound `sum_firstCount_le`.
- `example_2_1`: worked illustration from Section 2 (`N = 6`, `K = 2`).

## Source correspondence

- `Sec:PF` (Section 2): `CascadedTest`, `CascadedTest.Precedes`, `CascadedTest.outcome`,
  `example_2_1`.
- `Sec:NonAd` (Section 4): `TestingDesign`, `TestingDesign.response`, `TestingDesign.IsFeasible`.
- `Sec:Opt` (Section 5, Equations (2)–(3)): `TestingDesign.firstCount`, `sum_firstCount_le`.
-/

@[expose] public section

namespace Papers.arxiv_2405_17917

/-- A cascaded test on a universe `V`: an ordered subset of distinct items
`(v_{i_1}, v_{i_2}, …, v_{i_r})`. -/
@[ext]
structure CascadedTest (V : Type*) where
  /-- The ordered list of distinct items included in the test. -/
  items : List V
  /-- No item appears more than once in a test. -/
  nodup : items.Nodup

instance {V : Type*} [DecidableEq V] : DecidableEq (CascadedTest V) :=
  fun a b ↦ decidable_of_iff (a.items = b.items) CascadedTest.ext_iff.symm

instance {V : Type*} : Membership V (CascadedTest V) :=
  ⟨fun t x ↦ x ∈ t.items⟩

namespace CascadedTest

variable {V : Type*}

theorem mem_iff_mem_items (t : CascadedTest V) (x : V) : x ∈ t ↔ x ∈ t.items :=
  Iff.rfl

/-- Number of items `|t|` included in the test `t`. -/
def length (t : CascadedTest V) : ℕ :=
  t.items.length

theorem length_def (t : CascadedTest V) : t.length = t.items.length :=
  rfl

/-- The first item `min(t)` in a nonempty test `t`, or `none` if `t` is empty. -/
def head? (t : CascadedTest V) : Option V :=
  t.items.head?

theorem head?_def (t : CascadedTest V) : t.head? = t.items.head? :=
  rfl

theorem mem_of_head?_eq_some {t : CascadedTest V} {u : V} (h : t.head? = some u) : u ∈ t :=
  List.mem_of_mem_head? h

theorem head?_eq_none_iff {t : CascadedTest V} : t.head? = none ↔ t.items = [] :=
  List.head?_eq_none_iff

/-- Strict precedence `x <_t y`: both `x` and `y` belong to `t`, and `x` appears strictly before
`y` in `t`. -/
def Precedes [DecidableEq V] (t : CascadedTest V) (x y : V) : Prop :=
  x ∈ t ∧ y ∈ t ∧ t.items.idxOf x < t.items.idxOf y

theorem precedes_def [DecidableEq V] (t : CascadedTest V) (x y : V) :
    t.Precedes x y ↔ x ∈ t ∧ y ∈ t ∧ t.items.idxOf x < t.items.idxOf y :=
  Iff.rfl

theorem precedes_irrefl [DecidableEq V] (t : CascadedTest V) (x : V) : ¬ t.Precedes x x := by
  rintro ⟨_, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

theorem precedes_trans [DecidableEq V] {t : CascadedTest V} {x y z : V}
    (hxy : t.Precedes x y) (hyz : t.Precedes y z) : t.Precedes x z :=
  ⟨hxy.1, hyz.2.1, Nat.lt_trans hxy.2.2 hyz.2.2⟩

theorem precedes_asymm [DecidableEq V] {t : CascadedTest V} {x y : V}
    (hxy : t.Precedes x y) : ¬ t.Precedes y x :=
  fun hyx ↦ precedes_irrefl t x (precedes_trans hxy hyx)

private lemma idxOf_eq_imp_eq [DecidableEq V] :
    ∀ {l : List V}, l.Nodup → ∀ {x y : V}, x ∈ l → y ∈ l → l.idxOf x = l.idxOf y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, hnd, x, y, hx, hy, heq => by
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      by_cases hay : a = y
      · exact hay
      · simp [List.idxOf_cons_ne _ hay] at heq
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      by_cases hay : a = y
      · subst hay
        simp [List.idxOf_cons_ne _ hax] at heq
      · have hy' : y ∈ l := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        simp only [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay] at heq
        exact idxOf_eq_imp_eq hnd.2 hx' hy' (Nat.succ.inj heq)

theorem precedes_or_precedes_of_ne [DecidableEq V] {t : CascadedTest V} {x y : V}
    (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) : t.Precedes x y ∨ t.Precedes y x := by
  have hne : t.items.idxOf x ≠ t.items.idxOf y :=
    fun heq ↦ hxy (idxOf_eq_imp_eq t.nodup hx hy heq)
  rcases Nat.lt_trichotomy (t.items.idxOf x) (t.items.idxOf y) with hlt | heq | hgt
  · exact Or.inl ⟨hx, hy, hlt⟩
  · exact absurd heq hne
  · exact Or.inr ⟨hy, hx, hgt⟩

/-- Removal `t \ {u}` of an item `u` from `t`, keeping the remaining items in the same order. -/
def erase [DecidableEq V] (t : CascadedTest V) (u : V) : CascadedTest V where
  items := t.items.erase u
  nodup := t.nodup.erase u

theorem erase_def [DecidableEq V] (t : CascadedTest V) (u : V) :
    (t.erase u).items = t.items.erase u :=
  rfl

theorem mem_erase_iff [DecidableEq V] (t : CascadedTest V) (u x : V) :
    x ∈ t.erase u ↔ x ≠ u ∧ x ∈ t :=
  t.nodup.mem_erase_iff

@[simp]
theorem notMem_erase [DecidableEq V] (t : CascadedTest V) (u : V) : u ∉ t.erase u :=
  fun h ↦ ((mem_erase_iff t u u).mp h).1 rfl

theorem erase_of_notMem [DecidableEq V] {t : CascadedTest V} {u : V} (hu : u ∉ t) :
    t.erase u = t := by
  ext1
  exact List.erase_of_not_mem hu

/-- Outcome `min (t ∩ K)` of cascaded test `t` on defective subset `K`: returns `some v` for the
first item of `t` belonging to `K`, or `none` (`0 ∉ V`) if `t` contains no elements of `K`. -/
def outcome [DecidableEq V] (t : CascadedTest V) (K : Finset V) : Option V :=
  (t.items.filter (· ∈ K)).head?

theorem outcome_def [DecidableEq V] (t : CascadedTest V) (K : Finset V) :
    t.outcome K = (t.items.filter (· ∈ K)).head? :=
  rfl

@[simp]
theorem outcome_empty [DecidableEq V] (t : CascadedTest V) : t.outcome ∅ = none := by
  simp [outcome]

theorem outcome_eq_none_iff [DecidableEq V] (t : CascadedTest V) (K : Finset V) :
    t.outcome K = none ↔ ∀ x ∈ t, x ∉ K := by
  simp [outcome, mem_iff_mem_items]

theorem mem_of_outcome_eq_some [DecidableEq V] {t : CascadedTest V} {K : Finset V} {v : V}
    (h : t.outcome K = some v) : v ∈ t ∧ v ∈ K := by
  have hm : v ∈ t.items.filter (· ∈ K) := List.mem_of_mem_head? h
  simpa [List.mem_filter, mem_iff_mem_items] using hm

private lemma head?_filter_eq_some_iff [DecidableEq V] {p : V → Bool} {v : V} :
    ∀ {l : List V}, l.Nodup →
      ((l.filter p).head? = some v ↔
        v ∈ l ∧ p v = true ∧ ∀ x ∈ l, p x = true → l.idxOf v ≤ l.idxOf x)
  | [], _ => by simp
  | a :: l, hnodup => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha, hl⟩
    by_cases hpa : p a = true
    · simp only [List.filter_cons_of_pos hpa, List.head?_cons, Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl
        refine ⟨Or.inl rfl, hpa, ?_⟩
        intro x _ _
        simp
      · rintro ⟨rfl | hv, _, hmin⟩
        · rfl
        · exfalso
          have hle := hmin a (Or.inl rfl) hpa
          have hne : a ≠ v := fun h ↦ ha (h ▸ hv)
          simp [List.idxOf_cons_ne _ hne] at hle
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [List.filter_cons_of_neg hpa, List.mem_cons]
      rw [head?_filter_eq_some_iff hl]
      constructor
      · rintro ⟨hv, hpv, hmin⟩
        refine ⟨Or.inr hv, hpv, ?_⟩
        intro x hx hpx
        rcases hx with rfl | hx
        · simp [hpaf] at hpx
        · have hne1 : a ≠ v := fun h ↦ ha (h ▸ hv)
          have hne2 : a ≠ x := fun h ↦ ha (h ▸ hx)
          simp only [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2]
          exact Nat.succ_le_succ (hmin x hx hpx)
      · rintro ⟨rfl | hv, hpv, hmin⟩
        · simp [hpaf] at hpv
        · refine ⟨hv, hpv, ?_⟩
          intro x hx hpx
          have hle := hmin x (Or.inr hx) hpx
          have hne1 : a ≠ v := fun h ↦ ha (h ▸ hv)
          have hne2 : a ≠ x := fun h ↦ ha (h ▸ hx)
          simp only [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2] at hle
          exact Nat.le_of_succ_le_succ hle

theorem outcome_eq_some_iff [DecidableEq V] (t : CascadedTest V) (K : Finset V) (v : V) :
    t.outcome K = some v ↔
      v ∈ t ∧ v ∈ K ∧ ∀ x ∈ t, x ∈ K → x ≠ v → t.Precedes v x := by
  rw [outcome_def, head?_filter_eq_some_iff t.nodup]
  simp only [decide_eq_true_eq, mem_iff_mem_items, precedes_def]
  refine ⟨fun ⟨hv1, hv2, hmin⟩ ↦ ⟨hv1, hv2, fun x hx1 hx2 hne ↦ ⟨hv1, hx1, ?_⟩⟩,
    fun ⟨hv1, hv2, hprec⟩ ↦ ⟨hv1, hv2, fun x hx1 hx2 ↦ ?_⟩⟩
  · have hle := hmin x hx1 hx2
    have hidx_ne : t.items.idxOf v ≠ t.items.idxOf x :=
      fun h ↦ hne (idxOf_eq_imp_eq t.nodup hv1 hx1 h).symm
    exact Nat.lt_of_le_of_ne hle hidx_ne
  · by_cases hxv : x = v
    · subst hxv; exact le_rfl
    · exact Nat.le_of_lt (hprec x hx1 hx2 hxv).2.2

theorem outcome_eq_some_of_subset [DecidableEq V] {t : CascadedTest V} {S₁ S₂ : Finset V} {v : V}
    (hsub : S₁ ⊆ S₂) (h2 : t.outcome S₂ = some v) (hv1 : v ∈ S₁) : t.outcome S₁ = some v := by
  rw [outcome_eq_some_iff] at h2 ⊢
  exact ⟨h2.1, hv1, fun x hxt hx1 hne ↦ h2.2.2 x hxt (hsub hx1) hne⟩

theorem outcome_of_head?_eq_some [DecidableEq V] {t : CascadedTest V} {K : Finset V} {u : V}
    (hh : t.head? = some u) (huK : u ∈ K) : t.outcome K = some u := by
  rw [outcome_eq_some_iff]
  have hut : u ∈ t := mem_of_head?_eq_some hh
  refine ⟨hut, huK, fun x hxt _ hne ↦ ⟨hut, hxt, ?_⟩⟩
  cases hitems : t.items with
  | nil => simp [head?, hitems] at hh
  | cons a l =>
    simp only [head?, hitems, List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hne' : a ≠ x := hne.symm
    simp [List.idxOf_cons_ne _ hne']

theorem outcome_erase_of_notMem [DecidableEq V] {t : CascadedTest V} {K : Finset V} {u : V}
    (hu : u ∉ K) : (t.erase u).outcome K = t.outcome K := by
  have hfilt : (t.items.erase u).filter (· ∈ K) = t.items.filter (· ∈ K) := by
    induction t.items with
    | nil => simp
    | cons a l ih =>
      by_cases hau : a = u
      · subst hau
        have hpa : decide (a ∈ K) = false := decide_eq_false hu
        rw [List.erase_cons_head, List.filter_cons_of_neg (by simp [hpa])]
      · rw [List.erase_cons_tail (by simp [hau])]
        by_cases haK : a ∈ K
        · have hpa : decide (a ∈ K) = true := decide_eq_true haK
          simp only [List.filter_cons, hpa, ih]
        · have hpa : decide (a ∈ K) = false := decide_eq_false haK
          simp only [List.filter_cons, hpa, ih]
  simp [outcome_def, erase_def, hfilt]

theorem outcome_erase_eq_of_ne [DecidableEq V] {t : CascadedTest V} {K : Finset V} {u v : V}
    (hvu : v ≠ u) (h : t.outcome K = some v) : (t.erase u).outcome K = some v := by
  rw [outcome_eq_some_iff] at h ⊢
  refine ⟨(mem_erase_iff t u v).mpr ⟨hvu, h.1⟩, h.2.1, ?_⟩
  intro x hxt hxK hxv
  have hxt' : x ∈ t := ((mem_erase_iff t u x).mp hxt).2
  have hxu : x ≠ u := ((mem_erase_iff t u x).mp hxt).1
  have hprec := h.2.2 x hxt' hxK hxv
  refine ⟨(mem_erase_iff t u v).mpr ⟨hvu, h.1⟩, hxt, ?_⟩
  have hlt : t.items.idxOf v < t.items.idxOf x := hprec.2.2
  have haux : ∀ {l : List V}, l.Nodup → v ∈ l → x ∈ l → v ≠ u → x ≠ u →
      l.idxOf v < l.idxOf x → (l.erase u).idxOf v < (l.erase u).idxOf x := by
    intro l
    induction l with
    | nil => intro _ hv; simp at hv
    | cons a l ih =>
      intro hnd hv hx hvu' hxu' hlt'
      rw [List.nodup_cons] at hnd
      by_cases hau : a = u
      · subst hau
        rw [List.erase_cons_head]
        have hv' : v ∈ l := (List.mem_cons.mp hv).resolve_left hvu'
        have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left hxu'
        simp only [List.idxOf_cons_ne _ hvu'.symm, List.idxOf_cons_ne _ hxu'.symm] at hlt'
        exact Nat.lt_of_succ_lt_succ hlt'
      · rw [List.erase_cons_tail (by simp [hau])]
        by_cases hav : a = v
        · subst hav
          have hax : a ≠ x := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt'
          simp [List.idxOf_cons_ne _ hax]
        · have hax : a ≠ x := by
            intro h; subst h
            simp [List.idxOf_cons_ne _ hav] at hlt'
          have hv' : v ∈ l := (List.mem_cons.mp hv).resolve_left (Ne.symm hav)
          have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
          simp only [List.idxOf_cons_ne _ hav, List.idxOf_cons_ne _ hax] at hlt' ⊢
          exact Nat.succ_lt_succ (ih hnd.2 hv' hx' hvu' hxu' (Nat.lt_of_succ_lt_succ hlt'))
  exact haux t.nodup h.1 hxt' hvu hxu hlt

/-- Full-universe test on `Fin N` induced by a permutation `σ : Equiv.Perm (Fin N)`, listing
`σ 0, σ 1, …, σ (N - 1)`. -/
def ofFinPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) : CascadedTest (Fin N) where
  items := (List.finRange N).map σ
  nodup := (List.nodup_finRange N).map σ.injective

@[simp]
theorem ofFinPerm_length {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (ofFinPerm σ).length = N := by
  simp [ofFinPerm, length]

@[simp]
theorem mem_ofFinPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N) :
    x ∈ ofFinPerm σ := by
  simp only [mem_iff_mem_items, ofFinPerm, List.mem_map, List.mem_finRange, true_and]
  exact ⟨σ.symm x, σ.apply_symm_apply x⟩

/-- Extension of an arbitrary test `t` on `Fin N` to a full-length test containing all `N` items
by appending the remaining items in canonical order. -/
def extendToFinPerm {N : ℕ} (t : CascadedTest (Fin N)) : CascadedTest (Fin N) where
  items := t.items ++ (List.finRange N).filter (· ∉ t.items)
  nodup := by
    rw [List.nodup_append]
    refine ⟨t.nodup, (List.nodup_finRange N).filter _, ?_⟩
    intro x hxt y hxf hxy
    subst hxy
    rw [List.mem_filter, decide_eq_true_eq] at hxf
    exact hxf.2 hxt

@[simp]
theorem mem_extendToFinPerm {N : ℕ} (t : CascadedTest (Fin N)) (x : Fin N) :
    x ∈ extendToFinPerm t := by
  simp only [mem_iff_mem_items, extendToFinPerm, List.mem_append, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact Classical.em (x ∈ t.items)

theorem extendToFinPerm_length {N : ℕ} (t : CascadedTest (Fin N)) :
    (extendToFinPerm t).length = N := by
  have hperm : (extendToFinPerm t).items.Perm (List.finRange N) := by
    rw [List.perm_ext_iff_of_nodup (extendToFinPerm t).nodup (List.nodup_finRange N)]
    intro x
    exact ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ mem_extendToFinPerm t x⟩
  simpa [length] using hperm.length_eq

theorem outcome_extendToFinPerm_eq_some {N : ℕ} {t : CascadedTest (Fin N)}
    {K : Finset (Fin N)} {v : Fin N} (h : t.outcome K = some v) :
    (extendToFinPerm t).outcome K = some v := by
  simp only [outcome_def, extendToFinPerm, List.filter_append] at h ⊢
  cases hfilt : t.items.filter (· ∈ K) with
  | nil => simp [hfilt] at h
  | cons a l =>
    simp only [hfilt, List.cons_append, List.head?_cons] at h ⊢
    exact h

end CascadedTest

/-- Worked example from Section 2 (`N = 6`, `K = 2`): for test `t = (v_3, v_5, v_2, v_1)` and
defective set `K = {v_2, v_5}`, the test returns `v_5`. -/
theorem example_2_1 :
    let t : CascadedTest (Fin 6) := ⟨[2, 4, 1, 0], by decide⟩
    let K : Finset (Fin 6) := {1, 4}
    t.outcome K = some 4 := by
  decide

/-- A non-adaptive cascaded testing design `𝒯` on universe `V`: a finite collection of cascaded
tests. -/
abbrev TestingDesign (V : Type*) := Finset (CascadedTest V)

namespace TestingDesign

variable {V : Type*}

/-- The non-adaptive response map `Ω_𝒯` sending a defective set `K` to the vector of outcomes
`(t ↦ t.outcome K)` indexed by `t ∈ 𝒯`. -/
def response [DecidableEq V] (𝒯 : TestingDesign V) (K : Finset V) (t : 𝒯) : Option V :=
  t.1.outcome K

theorem response_def [DecidableEq V] (𝒯 : TestingDesign V) (K : Finset V) (t : 𝒯) :
    𝒯.response K t = t.1.outcome K :=
  rfl

/-- A testing design `𝒯` is `(V, K)`-feasible if any two distinct subsets of `V` of size at most
`K` produce distinct outcome vectors under `Ω_𝒯`. -/
def IsFeasible [DecidableEq V] (K : ℕ) (𝒯 : TestingDesign V) : Prop :=
  Set.InjOn 𝒯.response { S : Finset V | S.card ≤ K }

theorem isFeasible_def [DecidableEq V] (K : ℕ) (𝒯 : TestingDesign V) :
    𝒯.IsFeasible K ↔ Set.InjOn 𝒯.response { S : Finset V | S.card ≤ K } :=
  Iff.rfl

/-- The counting function `f_𝒯(S, v) = |{t ∈ 𝒯 : v = min(t ∩ S)}|` from Equation (2) of
Section 5. -/
def firstCount [DecidableEq V] (𝒯 : TestingDesign V) (S : Finset V) (v : V) : ℕ :=
  (𝒯.filter fun t ↦ t.outcome S = some v).card

theorem firstCount_def [DecidableEq V] (𝒯 : TestingDesign V) (S : Finset V) (v : V) :
    𝒯.firstCount S v = (𝒯.filter fun t ↦ t.outcome S = some v).card :=
  rfl

/-- Disjoint-fibers upper bound (Equation (3) of Section 5): for any subset `S ⊆ V`,
`∑ v ∈ S, f_𝒯(S, v) ≤ |𝒯|`. -/
theorem sum_firstCount_le [DecidableEq V] (𝒯 : TestingDesign V) (S : Finset V) :
    ∑ v ∈ S, 𝒯.firstCount S v ≤ 𝒯.card := by
  simp only [firstCount_def]
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun v _ ↦ Finset.filter_subset _ _)
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro t htu htv
    simp only [Finset.mem_filter] at htu htv
    have : some u = some v := htu.2.symm.trans htv.2
    exact huv (Option.some.inj this)

end TestingDesign

end Papers.arxiv_2405_17917
