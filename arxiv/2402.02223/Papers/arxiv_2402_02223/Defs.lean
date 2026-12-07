module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing

import TauCeti.Probability.Distributions.Uniform.Action

/-!
# Ordered `r`-Matchings, Symmetric-Group Action, and Uniform Measure

Core carrier `OrderedMatching r n`, bridge to `TauCeti.PerfectMatching`, permutation-chopping
map `chopPerm`, exact enumeration, and uniform probability measure `uniformMeasure r n` for
Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a
random ordered matching or a problem with socks* (`arXiv:2402.02223v2`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching`: ordered `r`-matchings on `Fin (r * n)`, built on
  Mathlib's `Finpartition (Finset.univ : Finset (Fin (r * n)))`, with `equivPerfectMatching`
  identifying `OrderedMatching 2 n` with `TauCeti.PerfectMatching (Fin (2 * n))`.
- `Papers.arxiv_2402_02223.OrderedMatching.mulActionPerm`,
  `Papers.arxiv_2402_02223.OrderedMatching.isPretransitive_perm`,
  `Papers.arxiv_2402_02223.OrderedMatching.baseMatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.chopPerm`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_orderedMatching`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_orderedMatching_two`: transitive symmetric-group
  action, permutation-chopping surjection with uniform fiber size `(r!)^n * n!`, and exact
  enumeration `(r * n)! / ((r!)^n * n!)` (and `(2 * n - 1)‼` for `r = 2`).
- `Papers.arxiv_2402_02223.OrderedMatching.uniformMeasure`,
  `Papers.arxiv_2402_02223.OrderedMatching.map_chopPerm_uniformMeasure`: uniform probability
  distribution `rm^{(r)}(n)` on `OrderedMatching r n`, identified with the pushforward of
  `Equiv.Perm.uniformMeasure (Fin (r * n))` along `chopPerm`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 310–359`): ordered matchings, `(2n)! / (2^n n!)`, `(rn)! / (r!^n n!)`, and
    uniform distributions `\rm(n)` and `\rm^{(r)}(n)`.
  - Section 2 (`line 407`): permutation-chopping pushforward `M_π` with uniform fibers `(r!)^n n!`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-- An **ordered `r`-matching** of size `n` is a partition of `Fin (r * n)` into `r`-element
subsets. -/
@[ext]
structure OrderedMatching (r n : ℕ) where
  /-- The underlying finite partition of `Fin (r * n)`. -/
  toFinpartition : Finpartition (Finset.univ : Finset (Fin (r * n)))
  /-- Every edge (part) has cardinality `r`. -/
  card_part : ∀ e ∈ toFinpartition.parts, #e = r

namespace OrderedMatching

/-! ### 1. Basic API and Bridge to `TauCeti.PerfectMatching` -/

section BasicAPI

variable {r n : ℕ}

/-- The finset of edges (parts) of an ordered `r`-matching. -/
@[expose] def parts (M : OrderedMatching r n) : Finset (Finset (Fin (r * n))) :=
  M.toFinpartition.parts

lemma parts_def (M : OrderedMatching r n) : M.parts = M.toFinpartition.parts := rfl

lemma toFinpartition_injective :
    Function.Injective (OrderedMatching.toFinpartition : OrderedMatching r n → _) := by
  intro M₁ M₂ h
  ext1
  exact h

lemma card_mem_parts {M : OrderedMatching r n} {e : Finset (Fin (r * n))} (he : e ∈ M.parts) :
    #e = r :=
  M.card_part e he

/-- Canonical equivalence with the subtype of uniform-size `Finpartition`s. -/
def equivSubtype (r n : ℕ) :
    OrderedMatching r n ≃
      {P : Finpartition (Finset.univ : Finset (Fin (r * n))) // ∀ e ∈ P.parts, #e = r} where
  toFun M := ⟨M.toFinpartition, M.card_part⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEq : DecidableEq (OrderedMatching r n) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.toFinpartition = M₂.toFinpartition)
    ⟨fun h ↦ toFinpartition_injective h, fun h ↦ congrArg OrderedMatching.toFinpartition h⟩

instance instFintype : Fintype (OrderedMatching r n) :=
  Fintype.ofEquiv _ (equivSubtype r n).symm

instance instMeasurableSpace : MeasurableSpace (OrderedMatching r n) := ⊤

instance instMeasurableSingletonClass : MeasurableSingletonClass (OrderedMatching r n) :=
  ⟨fun _ ↦ trivial⟩

/-- Every ordered `r`-matching with `1 ≤ r` has exactly `n` edges. -/
theorem card_parts (hr : 1 ≤ r) (M : OrderedMatching r n) : #M.parts = n := by
  have hsum : ∑ e ∈ M.toFinpartition.parts, #e = r * n := by
    simpa using M.toFinpartition.sum_card_parts
  rw [Finset.sum_const_nat (fun e he ↦ M.card_part e he), mul_comm] at hsum
  exact Nat.eq_of_mul_eq_mul_left hr (by simpa [parts_def] using hsum)

/-- For `r = 0`, an ordered `0`-matching has empty edge set. -/
theorem parts_eq_empty_of_zero {M : OrderedMatching 0 n} : M.parts = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have hc : #e = 0 := M.card_part e he
  exact M.toFinpartition.bot_notMem (by rwa [Finset.card_eq_zero.mp hc] at he)

instance instSubsingletonZero (n : ℕ) : Subsingleton (OrderedMatching 0 n) :=
  ⟨fun M₁ M₂ ↦ toFinpartition_injective (Finpartition.ext (by
    change M₁.parts = M₂.parts
    rw [parts_eq_empty_of_zero, parts_eq_empty_of_zero]))⟩

/-- Equivalence between `OrderedMatching 2 n` and `TauCeti.PerfectMatching (Fin (2 * n))`. -/
def equivPerfectMatching (n : ℕ) :
    OrderedMatching 2 n ≃ TauCeti.PerfectMatching (Fin (2 * n)) :=
  (equivSubtype 2 n).trans
    ((Equiv.subtypeEquivRight fun _ ↦ Finpartition.isPairing_iff.symm).trans
      TauCeti.PerfectMatching.pairingEquiv.symm)

/-- The partner involution of an ordered `2`-matching. -/
@[expose] def partner (M : OrderedMatching 2 n) (a : Fin (2 * n)) : Fin (2 * n) :=
  (equivPerfectMatching n M).val a

lemma partner_def (M : OrderedMatching 2 n) (a : Fin (2 * n)) :
    M.partner a = (equivPerfectMatching n M).val a := rfl

lemma partner_equivPerfectMatching_symm (D : TauCeti.PerfectMatching (Fin (2 * n)))
    (a : Fin (2 * n)) :
    ((equivPerfectMatching n).symm D).partner a = D.val a := by
  rw [partner_def, (equivPerfectMatching n).apply_symm_apply]

@[simp, grind =]
theorem partner_partner (M : OrderedMatching 2 n) (a : Fin (2 * n)) :
    M.partner (M.partner a) = a :=
  (equivPerfectMatching n M).apply_apply a

@[simp]
theorem partner_ne (M : OrderedMatching 2 n) (a : Fin (2 * n)) : M.partner a ≠ a :=
  (equivPerfectMatching n M).apply_ne a

theorem partner_eq_comm (M : OrderedMatching 2 n) {a b : Fin (2 * n)} :
    M.partner a = b ↔ M.partner b = a :=
  (equivPerfectMatching n M).apply_eq_comm

theorem toFinpartition_equivPerfectMatching (M : OrderedMatching 2 n) :
    (equivPerfectMatching n M).toFinpartition = M.toFinpartition := by
  have hcoe : (TauCeti.PerfectMatching.pairingEquiv
      (equivPerfectMatching n M)).val = M.toFinpartition := by
    simp [equivPerfectMatching, equivSubtype]
  simpa [TauCeti.PerfectMatching.pairingEquiv_apply_coe] using hcoe

@[simp]
theorem part_eq_pair (M : OrderedMatching 2 n) (a : Fin (2 * n)) :
    M.toFinpartition.part a = {a, M.partner a} := by
  rw [← M.toFinpartition_equivPerfectMatching, TauCeti.PerfectMatching.part_toFinpartition,
    partner_def]

theorem mem_parts_two_iff {M : OrderedMatching 2 n} {e : Finset (Fin (2 * n))} :
    e ∈ M.parts ↔ ∃ a, e = {a, M.partner a} := by
  refine ⟨fun he ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := M.toFinpartition.nonempty_of_mem_parts he
    refine ⟨a, ?_⟩
    rw [← M.part_eq_pair a]
    exact (M.toFinpartition.part_eq_of_mem he ha).symm
  · rw [ha, ← M.part_eq_pair a]
    exact M.toFinpartition.part_mem.mpr (mem_univ a)

end BasicAPI

/-! ### 2. Symmetric Group Action, `chopPerm`, Enumeration, and Uniform Measure -/

section PermActionAndMeasure

variable {r n : ℕ}

/-- Image of an ordered `r`-matching under a permutation `π : Equiv.Perm (Fin (r * n))`. -/
@[expose] def mapPerm (π : Equiv.Perm (Fin (r * n))) (M : OrderedMatching r n) :
    OrderedMatching r n where
  toFinpartition :=
    { parts := M.parts.image (fun e ↦ e.map π.toEmbedding)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro B₁ hB₁ B₂ hB₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨e₂, he₂, rfl⟩
        have he12 : e₁ ≠ e₂ := fun h ↦ hne (congrArg (fun e ↦ e.map π.toEmbedding) h)
        exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
          rcases Finset.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_map.mp hy₂ with ⟨x₂, hx₂, hxy⟩
          exact Finset.disjoint_left.mp (M.toFinpartition.disjoint he₁ he₂ he12) hx₁
            (π.injective hxy ▸ hx₂)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨e, he, hxe⟩ := M.toFinpartition.exists_mem (Finset.mem_univ (π⁻¹ x))
        exact ⟨e.map π.toEmbedding, Finset.mem_image.mpr ⟨e, he, rfl⟩,
          Finset.mem_map.mpr ⟨π⁻¹ x, hxe, by simp⟩⟩
      bot_notMem := by
        simp only [Finset.mem_image, Finset.bot_eq_empty, Finset.map_eq_empty, not_exists,
          not_and]
        rintro e he rfl
        exact M.toFinpartition.bot_notMem he }
  card_part B hB := by
    rcases Finset.mem_image.mp hB with ⟨e, he, rfl⟩
    rw [Finset.card_map]
    exact M.card_part e he

@[simp, grind =]
theorem mem_parts_mapPerm_iff {π : Equiv.Perm (Fin (r * n))} {M : OrderedMatching r n}
    {e : Finset (Fin (r * n))} :
    e ∈ (mapPerm π M).parts ↔ ∃ f ∈ M.parts, f.map π.toEmbedding = e :=
  Finset.mem_image

instance instMulActionPerm : MulAction (Equiv.Perm (Fin (r * n))) (OrderedMatching r n) where
  smul := mapPerm
  one_smul M := by
    apply toFinpartition_injective
    apply Finpartition.ext
    ext e
    change e ∈ (mapPerm 1 M).parts ↔ e ∈ M.parts
    rw [mem_parts_mapPerm_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      convert hf
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
        exists_eq_right]
    · intro he
      refine ⟨e, he, ?_⟩
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
        exists_eq_right]
  mul_smul π₁ π₂ M := by
    apply toFinpartition_injective
    apply Finpartition.ext
    ext e
    change e ∈ (mapPerm (π₁ * π₂) M).parts ↔ e ∈ (mapPerm π₁ (mapPerm π₂ M)).parts
    simp only [mem_parts_mapPerm_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f.map π₂.toEmbedding, ⟨f, hf, rfl⟩, ?_⟩
      rw [Finset.map_map]
      rfl
    · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f, hf, ?_⟩
      rw [Finset.map_map]
      rfl

@[simp, grind =]
theorem mem_parts_smul_iff {π : Equiv.Perm (Fin (r * n))} {M : OrderedMatching r n}
    {e : Finset (Fin (r * n))} :
    e ∈ (π • M).parts ↔ ∃ f ∈ M.parts, f.map π.toEmbedding = e :=
  mem_parts_mapPerm_iff

end PermActionAndMeasure

section PermTransitiveAndMeasure

private lemma val_eq_of_part_eq {α : Type*} {P Q : Finset (Finset α)} (e : P ≃ Q)
    (ψ : ∀ p : P, p.1 ≃ (e p).1) {x y : α} {px py : P} (hx : x ∈ px.1) (hy : y ∈ py.1)
    (hp : px = py) (hxy : (ψ px ⟨x, hx⟩).1 = (ψ py ⟨y, hy⟩).1) : x = y := by
  subst hp
  exact congrArg Subtype.val ((ψ px).injective (Subtype.ext hxy))

/-- `Equiv.Perm (Fin (r * n))` acts transitively on `OrderedMatching r n`. -/
theorem isPretransitive_perm (r n : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin (r * n))) (OrderedMatching r n) := by
  classical
  refine ⟨fun M₁ M₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, by rw [one_smul]; exact Subsingleton.elim M₁ M₂⟩
  have hcardP : Fintype.card M₁.parts = Fintype.card M₂.parts := by
    rw [Fintype.card_coe, Fintype.card_coe, M₁.card_parts hr, M₂.card_parts hr]
  let eParts : M₁.parts ≃ M₂.parts := Fintype.equivOfCardEq hcardP
  let ψ (p : M₁.parts) : p.1 ≃ (eParts p).1 := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, M₁.card_part p.1 p.2,
      M₂.card_part (eParts p).1 (eParts p).2])
  let part₁ (x : Fin (r * n)) : M₁.parts :=
    ⟨M₁.toFinpartition.part x, M₁.toFinpartition.part_mem.mpr (mem_univ x)⟩
  let f : Fin (r * n) → Fin (r * n) := fun x ↦
    (ψ (part₁ x) ⟨x, M₁.toFinpartition.mem_part (mem_univ x)⟩).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx_mem : f x ∈ (eParts (part₁ x)).1 :=
      (ψ (part₁ x) ⟨x, M₁.toFinpartition.mem_part (mem_univ x)⟩).2
    have hy_mem : f y ∈ (eParts (part₁ y)).1 :=
      (ψ (part₁ y) ⟨y, M₁.toFinpartition.mem_part (mem_univ y)⟩).2
    have hφ : eParts (part₁ x) = eParts (part₁ y) := Subtype.ext <|
      M₂.toFinpartition.eq_of_mem_parts (eParts (part₁ x)).2 (eParts (part₁ y)).2
        hx_mem (hxy ▸ hy_mem)
    exact val_eq_of_part_eq eParts ψ (M₁.toFinpartition.mem_part (mem_univ x))
      (M₁.toFinpartition.mem_part (mem_univ y)) (eParts.injective hφ) hxy
  let π : Equiv.Perm (Fin (r * n)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨π, toFinpartition_injective (Finpartition.ext (by
    ext e
    change e ∈ (π • M₁).parts ↔ e ∈ M₂.parts
    rw [mem_parts_smul_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hsub : p.map π.toEmbedding ⊆ (eParts ⟨p, hp⟩).1 := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨x, hxp, rfl⟩
        have hpart : part₁ x = ⟨p, hp⟩ := Subtype.ext (M₁.toFinpartition.part_eq_of_mem hp hxp)
        have hx_mem : π x ∈ (eParts (part₁ x)).1 :=
          (ψ (part₁ x) ⟨x, M₁.toFinpartition.mem_part (mem_univ x)⟩).2
        rw [← hpart]; exact hx_mem
      have hcard : #(p.map π.toEmbedding) = #(eParts ⟨p, hp⟩).1 := by
        rw [Finset.card_map, M₁.card_part p hp, M₂.card_part _ (eParts ⟨p, hp⟩).2]
      rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]; exact (eParts ⟨p, hp⟩).2
    · intro he
      let q : M₂.parts := ⟨e, he⟩
      let p : M₁.parts := eParts.symm q
      refine ⟨p.1, p.2, ?_⟩
      have hsub : p.1.map π.toEmbedding ⊆ q.1 := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨x, hxp, rfl⟩
        have hpart : part₁ x = p := Subtype.ext (M₁.toFinpartition.part_eq_of_mem p.2 hxp)
        have hx_mem : π x ∈ (eParts (part₁ x)).1 :=
          (ψ (part₁ x) ⟨x, M₁.toFinpartition.mem_part (mem_univ x)⟩).2
        have hfx : π x ∈ (eParts p).1 := by rw [← hpart]; exact hx_mem
        rwa [eParts.apply_symm_apply q] at hfx
      have hcard : #(p.1.map π.toEmbedding) = #q.1 := by
        rw [Finset.card_map, M₁.card_part p.1 p.2, M₂.card_part q.1 q.2]
      exact Finset.eq_of_subset_of_card_le hsub hcard.ge))⟩

attribute [local instance] isPretransitive_perm

private def blockIndexEquiv (r n : ℕ) : Fin n × Fin r ≃ Fin (r * n) where
  toFun p := ⟨r * p.1.1 + p.2.1, by have h1 : p.1.1 + 1 ≤ n := p.1.2; have h2 := p.2.2; nlinarith⟩
  invFun x :=
    (⟨x.1 / r, by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact (Nat.not_lt_zero x.1 (by simpa [Nat.zero_mul] using x.2)).elim
      · exact Nat.div_lt_of_lt_mul x.2⟩,
     ⟨x.1 % r, by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact (Nat.not_lt_zero x.1 (by simpa [Nat.zero_mul] using x.2)).elim
      · exact Nat.mod_lt _ hr⟩)
  left_inv p := by
    ext
    · have hr : 0 < r := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Nat.not_lt_zero _ p.2.2)
      simp [Nat.mul_add_div hr, Nat.div_eq_of_lt p.2.2]
    · simp [Nat.mod_eq_of_lt p.2.2]
  right_inv x := by ext; exact Nat.div_add_mod x.1 r

private def baseBlock (r n : ℕ) (j : Fin n) : Finset (Fin (r * n)) :=
  Finset.univ.map ⟨fun i : Fin r ↦ blockIndexEquiv r n (j, i),
    fun i₁ i₂ h ↦ by simpa using (blockIndexEquiv r n).injective h⟩

private lemma card_baseBlock (r n : ℕ) (j : Fin n) : #(baseBlock r n j) = r := by simp [baseBlock]

private lemma mem_baseBlock_iff {r n : ℕ} {j : Fin n} {x : Fin (r * n)} :
    x ∈ baseBlock r n j ↔ ((blockIndexEquiv r n).symm x).1 = j := by
  rw [baseBlock, Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    change blockIndexEquiv r n (j, i) = x at hi
    rw [← hi, Equiv.symm_apply_apply]
  · intro h
    refine ⟨((blockIndexEquiv r n).symm x).2, Finset.mem_univ _, ?_⟩
    change blockIndexEquiv r n (j, ((blockIndexEquiv r n).symm x).2) = x
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The canonical base ordered `r`-matching `{0, …, r - 1}, {r, …, 2r - 1}, …` on `Fin (r * n)`. -/
def baseMatching (r n : ℕ) : OrderedMatching r n :=
  if hr : 1 ≤ r then
    { toFinpartition :=
        { parts := Finset.univ.image (baseBlock r n)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            rintro b₁ hb₁ b₂ hb₂ hne
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₂) with ⟨j₂, _, rfl⟩
            dsimp only [Function.onFun, id]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rw [mem_baseBlock_iff] at hx₁ hx₂
            exact hne (congrArg (baseBlock r n) (hx₁.symm.trans hx₂))
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact ⟨baseBlock r n ((blockIndexEquiv r n).symm x).1, ⟨_, rfl⟩,
              mem_baseBlock_iff.mpr rfl⟩
          bot_notMem := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.bot_eq_empty, not_exists]
            intro j hj
            have hc := card_baseBlock r n j; rw [hj, Finset.card_empty] at hc; omega }
      card_part := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact card_baseBlock r n j }
  else
    { toFinpartition := (⊥ : Finpartition (∅ : Finset (Fin (r * n)))).copy (by
        have hr0 : r = 0 := by omega
        ext x; simp only [Finset.notMem_empty, Finset.mem_univ, false_iff]
        exact Fin.elim0 (Fin.cast (by rw [hr0, Nat.zero_mul]) x))
      card_part := fun e he ↦ by
        simp only [Finpartition.copy_parts, Finpartition.mem_bot_iff,
          Finset.notMem_empty, false_and] at he
        rcases he with ⟨_, h⟩; exact h.elim }

private lemma parts_baseMatching {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (baseMatching r n).parts = Finset.univ.image (baseBlock r n) := by
  simp [baseMatching, hr, parts_def]

instance instNonempty (r n : ℕ) : Nonempty (OrderedMatching r n) := ⟨baseMatching r n⟩

/-- Chopping a permutation `π : Equiv.Perm (Fin (r * n))` into `n` consecutive `r`-blocks produces
an ordered `r`-matching `π • baseMatching r n`. -/
@[expose] def chopPerm (r n : ℕ) (π : Equiv.Perm (Fin (r * n))) : OrderedMatching r n :=
  π • baseMatching r n

lemma chopPerm_def (r n : ℕ) (π : Equiv.Perm (Fin (r * n))) :
    chopPerm r n π = π • baseMatching r n := rfl

/-- `chopPerm r n` is surjective onto `OrderedMatching r n`. -/
theorem chopPerm_surjective (r n : ℕ) : Function.Surjective (chopPerm r n) :=
  fun M ↦ MulAction.exists_smul_eq (Equiv.Perm (Fin (r * n))) (baseMatching r n) M

private lemma baseBlock_map_subset_eq {r n : ℕ} (M : OrderedMatching r n)
    (σ : Fin n ≃ M.parts) (ψ : Fin n → Fin r ≃ Fin r)
    (eM : ∀ p : M.parts, Fin r ≃ p.1)
    {f : Fin (r * n) → Fin (r * n)}
    (hf : ∀ x, f x = (eM (σ ((blockIndexEquiv r n).symm x).1)
      (ψ ((blockIndexEquiv r n).symm x).1 ((blockIndexEquiv r n).symm x).2)).1)
    (π : Equiv.Perm (Fin (r * n))) (hπ : ∀ x, π x = f x) (j : Fin n) :
    (baseBlock r n j).map π.toEmbedding = (σ j).1 := by
  have hsub : (baseBlock r n j).map π.toEmbedding ⊆ (σ j).1 := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hpx : ((blockIndexEquiv r n).symm x).1 = j := mem_baseBlock_iff.mp hx
    change π x ∈ (σ j).1
    rw [hπ x, hf x, hpx]
    exact (eM (σ j) (ψ j ((blockIndexEquiv r n).symm x).2)).2
  have hcard : #((baseBlock r n j).map π.toEmbedding) = #(σ j).1 := by
    rw [Finset.card_map, card_baseBlock, M.card_part (σ j).1 (σ j).2]
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

private noncomputable def chopForwardPartEquiv {r n : ℕ} (hr : 1 ≤ r)
    (M : OrderedMatching r n) (π : Equiv.Perm (Fin (r * n))) (hπ : chopPerm r n π = M) :
    Fin n ≃ M.parts :=
  have hmem : ∀ j : Fin n, (baseBlock r n j).map π.toEmbedding ∈ M.parts := fun j ↦ by
    rw [← hπ, chopPerm_def, mem_parts_smul_iff]
    refine ⟨baseBlock r n j, ?_, rfl⟩
    rw [parts_baseMatching hr n]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hinj : Function.Injective (fun j : Fin n ↦
      (⟨(baseBlock r n j).map π.toEmbedding, hmem j⟩ : M.parts)) := by
    intro j₁ j₂ hj
    have heq : (baseBlock r n j₁).map π.toEmbedding = (baseBlock r n j₂).map π.toEmbedding :=
      congrArg Subtype.val hj
    have hsub := Finset.map_inj.mp heq
    have hj_mem : blockIndexEquiv r n (j₁, ⟨0, hr⟩) ∈ baseBlock r n j₁ :=
      mem_baseBlock_iff.mpr (by simp)
    rw [hsub, mem_baseBlock_iff] at hj_mem
    simpa using hj_mem
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, M.card_parts hr]⟩)

private noncomputable def chopForwardInnerEquiv {r n : ℕ} (hr : 1 ≤ r)
    (M : OrderedMatching r n) (eM : ∀ p : M.parts, Fin r ≃ p.1)
    (π : Equiv.Perm (Fin (r * n))) (hπ : chopPerm r n π = M) (j : Fin n) :
    Fin r ≃ Fin r :=
  let σ := chopForwardPartEquiv hr M π hπ
  let g : Fin r → (σ j).1 := fun i ↦
    ⟨π (blockIndexEquiv r n (j, i)), Finset.mem_map.mpr
      ⟨blockIndexEquiv r n (j, i), mem_baseBlock_iff.mpr (by simp), rfl⟩⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ hi ↦ by
    have := π.injective (congrArg Subtype.val hi)
    simpa using congrArg Prod.snd ((blockIndexEquiv r n).injective this)
  (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe, M.card_part (σ j).1 (σ j).2]⟩)).trans
    (eM (σ j)).symm

private noncomputable def chopBackwardPerm {r n : ℕ} (hr : 1 ≤ r)
    (M : OrderedMatching r n) (eM : ∀ p : M.parts, Fin r ≃ p.1)
    (σ : Fin n ≃ M.parts) (ψ : Fin n → Fin r ≃ Fin r) :
    {π : Equiv.Perm (Fin (r * n)) // chopPerm r n π = M} :=
  let f : Fin (r * n) → Fin (r * n) := fun x ↦
    let p := (blockIndexEquiv r n).symm x
    (eM (σ p.1) (ψ p.1 p.2)).1
  have hf_inj : Function.Injective f := fun x₁ x₂ hx ↦ by
    let p₁ := (blockIndexEquiv r n).symm x₁
    let p₂ := (blockIndexEquiv r n).symm x₂
    have h1 : f x₁ ∈ (σ p₁.1).1 := (eM (σ p₁.1) (ψ p₁.1 p₁.2)).2
    have h2 : f x₂ ∈ (σ p₂.1).1 := (eM (σ p₂.1) (ψ p₂.1 p₂.2)).2
    have hσ : σ p₁.1 = σ p₂.1 := Subtype.ext <|
      M.toFinpartition.eq_of_mem_parts (σ p₁.1).2 (σ p₂.1).2 h1 (hx ▸ h2)
    have hp1 : p₁.1 = p₂.1 := σ.injective hσ
    have heq : (eM (σ p₁.1) (ψ p₁.1 p₁.2)).1 = (eM (σ p₁.1) (ψ p₁.1 p₂.2)).1 := by
      have hx1 : (eM (σ p₁.1) (ψ p₁.1 p₁.2)).1 = f x₁ := rfl
      have hx2 : (eM (σ p₁.1) (ψ p₁.1 p₂.2)).1 = f x₂ := by
        dsimp [f, p₂]; rw [hp1]
      rw [hx1, hx2, hx]
    have hψ : ψ p₁.1 p₁.2 = ψ p₁.1 p₂.2 :=
      (eM (σ p₁.1)).injective (Subtype.ext heq)
    have hp2 : p₁.2 = p₂.2 := (ψ p₁.1).injective hψ
    exact (blockIndexEquiv r n).symm.injective (Prod.ext hp1 hp2)
  let π : Equiv.Perm (Fin (r * n)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hblk : ∀ j, (baseBlock r n j).map π.toEmbedding = (σ j).1 :=
    baseBlock_map_subset_eq M σ ψ eM (fun _ ↦ rfl) π (fun _ ↦ rfl)
  have hπ : chopPerm r n π = M := by
    apply toFinpartition_injective
    apply Finpartition.ext
    ext e
    change e ∈ (chopPerm r n π).parts ↔ e ∈ M.parts
    rw [chopPerm_def, mem_parts_smul_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [parts_baseMatching hr n] at hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      rw [hblk j]
      exact (σ j).2
    · intro he
      refine ⟨baseBlock r n (σ.symm ⟨e, he⟩), ?_, ?_⟩
      · rw [parts_baseMatching hr n]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [hblk (σ.symm ⟨e, he⟩), σ.apply_symm_apply]
  ⟨π, hπ⟩

private noncomputable def chopPermFiberEquiv {r n : ℕ} (hr : 1 ≤ r) (M : OrderedMatching r n) :
    {π : Equiv.Perm (Fin (r * n)) // chopPerm r n π = M} ≃
      (Fin n ≃ M.parts) × (Fin n → Fin r ≃ Fin r) := by
  classical
  let eM (p : M.parts) : Fin r ≃ p.1 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, M.card_part p.1 p.2])
  refine
    { toFun := fun ⟨π, hπ⟩ ↦
        (chopForwardPartEquiv hr M π hπ, chopForwardInnerEquiv hr M eM π hπ)
      invFun := fun ⟨σ, ψ⟩ ↦ chopBackwardPerm hr M eM σ ψ
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext x
        dsimp only [chopBackwardPerm, chopForwardInnerEquiv]
        simp only [Equiv.ofBijective_apply, Equiv.coe_trans, Function.comp_apply,
          Equiv.apply_symm_apply]
        have h : blockIndexEquiv r n (((blockIndexEquiv r n).symm x).1,
            ((blockIndexEquiv r n).symm x).2) = x := by
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        exact congrArg (fun z ↦ (π z : ℕ)) h
      right_inv := fun ⟨σ, ψ⟩ ↦ by
        ext1
        · apply Equiv.ext
          intro j
          apply Subtype.ext
          simp only [chopForwardPartEquiv, Equiv.ofBijective_apply]
          exact baseBlock_map_subset_eq M σ ψ eM (fun _ ↦ rfl)
            (chopBackwardPerm hr M eM σ ψ).1 (fun _ ↦ rfl) j
        · funext j
          ext i
          have hσ : chopForwardPartEquiv hr M (chopBackwardPerm hr M eM σ ψ).1
              (chopBackwardPerm hr M eM σ ψ).2 j = σ j := Subtype.ext <|
            baseBlock_map_subset_eq M σ ψ eM (fun _ ↦ rfl)
              (chopBackwardPerm hr M eM σ ψ).1 (fun _ ↦ rfl) j
          have heq : chopForwardInnerEquiv hr M eM (chopBackwardPerm hr M eM σ ψ).1
              (chopBackwardPerm hr M eM σ ψ).2 j i = ψ j i := by
            dsimp [chopForwardInnerEquiv]
            rw [Equiv.symm_apply_eq]
            ext1
            have hval : (chopBackwardPerm hr M eM σ ψ).1 (blockIndexEquiv r n (j, i)) =
                (eM (σ j) (ψ j i)).1 := by
              dsimp [chopBackwardPerm]
              rw [Equiv.symm_apply_apply]
            change (chopBackwardPerm hr M eM σ ψ).1 (blockIndexEquiv r n (j, i)) =
              (eM ((chopForwardPartEquiv hr M (chopBackwardPerm hr M eM σ ψ).1
                (chopBackwardPerm hr M eM σ ψ).2) j) (ψ j i)).1
            rw [hval, hσ]
          exact congrArg Fin.val heq }

/-- Exact cardinality relation for ordered `r`-matchings (`1 ≤ r`):
`Fintype.card (OrderedMatching r n) * (n ! * (r !) ^ n) = (r * n)!`. -/
theorem card_orderedMatching_mul {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Fintype.card (OrderedMatching r n) * (n ! * (r !) ^ n) = (r * n)! := by
  have hfib : ∀ M : OrderedMatching r n,
      Fintype.card {π : Equiv.Perm (Fin (r * n)) // chopPerm r n π = M} = n ! * (r !) ^ n := by
    intro M
    rw [Fintype.card_congr (chopPermFiberEquiv hr M), Fintype.card_prod]
    have hc1 : Fintype.card (Fin n ≃ M.parts) = n ! := by
      let eP : Fin n ≃ M.parts := Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe, M.card_parts hr])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eP.symm),
        Fintype.card_perm, Fintype.card_fin]
    have hc2 : Fintype.card (Fin n → Fin r ≃ Fin r) = (r !) ^ n := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    rw [hc1, hc2]
  have htot : Fintype.card (Equiv.Perm (Fin (r * n))) =
      ∑ M : OrderedMatching r n,
        Fintype.card {π : Equiv.Perm (Fin (r * n)) // chopPerm r n π = M} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun π ↦ ⟨chopPerm r n π, π, rfl⟩
        invFun := fun ⟨_, π, _⟩ ↦ π
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨M, π, h⟩ ↦ by subst h; rfl }
  rw [Fintype.card_perm, Fintype.card_fin] at htot
  rw [htot, Finset.sum_congr rfl (fun M _ ↦ hfib M), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- Exact enumeration of ordered `r`-matchings (`1 ≤ r`):
`Fintype.card (OrderedMatching r n) = (r * n)! / ((r !) ^ n * n !)`. -/
theorem card_orderedMatching {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Fintype.card (OrderedMatching r n) = (r * n)! / ((r !) ^ n * n !) := by
  have hpos : 0 < (r !) ^ n * n ! := mul_pos (pow_pos (Nat.factorial_pos r) n) (Nat.factorial_pos n)
  rw [← card_orderedMatching_mul hr n, mul_comm n ! ((r !) ^ n), Nat.mul_div_cancel _ hpos]

/-- Exact enumeration of ordered `2`-matchings: `Fintype.card (OrderedMatching 2 n) = (2 * n - 1)‼`.
-/
theorem card_orderedMatching_two (n : ℕ) :
    Fintype.card (OrderedMatching 2 n) = (2 * n - 1)‼ := by
  rw [Fintype.card_congr (equivPerfectMatching n),
    TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))]

/-- The uniform probability distribution `rm^{(r)}(n)` on ordered `r`-matchings of `Fin (r * n)`. -/
@[expose] noncomputable def uniformMeasure (r n : ℕ) : Measure (OrderedMatching r n) :=
  ProbabilityTheory.uniformOn Set.univ

lemma uniformMeasure_def (r n : ℕ) :
    uniformMeasure r n = ProbabilityTheory.uniformOn Set.univ := rfl

instance instIsProbabilityMeasureUniformMeasure (r n : ℕ) :
    IsProbabilityMeasure (uniformMeasure r n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Real measure of an event under `uniformMeasure r n`. -/
theorem uniformMeasure_real_setOf (r n : ℕ) (P : OrderedMatching r n → Prop) [DecidablePred P] :
    (uniformMeasure r n).real {M : OrderedMatching r n | P M} =
      (#(Finset.univ.filter P) : ℝ) / (Fintype.card (OrderedMatching r n) : ℝ) := by
  have hcoe : {M : OrderedMatching r n | P M} =
      ((Finset.univ.filter P : Finset (OrderedMatching r n)) : Set (OrderedMatching r n)) := by
    ext M; simp
  rw [uniformMeasure_def, hcoe, Finset.uniformOn_univ_real_finset]

/-- Bochner integral over `uniformMeasure r n` as a finite average. -/
theorem integral_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (r n : ℕ) (f : OrderedMatching r n → E) :
    ∫ M, f M ∂uniformMeasure r n =
      ((Fintype.card (OrderedMatching r n) : ℝ)⁻¹) • ∑ M : OrderedMatching r n, f M := by
  rw [uniformMeasure_def, TauCeti.Probability.integral_uniformOn_univ]

/-- Pushing forward the uniform permutation measure on `Equiv.Perm (Fin (r * n))` along
`chopPerm r n` gives the uniform ordered `r`-matching measure `uniformMeasure r n`. -/
theorem map_chopPerm_uniformMeasure (r n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin (r * n)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (r * n)))] :
    (Equiv.Perm.uniformMeasure (Fin (r * n))).map (chopPerm r n) = uniformMeasure r n := by
  rw [Equiv.Perm.uniformMeasure_def, uniformMeasure_def]
  exact TauCeti.Probability.map_smul_uniformOn_univ (G := Equiv.Perm (Fin (r * n)))
    (baseMatching r n)

end PermTransitiveAndMeasure

end OrderedMatching

end Papers.arxiv_2402_02223
