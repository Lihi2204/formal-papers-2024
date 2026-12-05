module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.OrderBound
public import Papers.arxiv_2403_09456.SmallObstructions

/-!
# Classification Utilities: Normalization, Prefix Extension, and Bitmask Certificates

Shared infrastructure for completeness of the small-order classification (`n = 5, 6, 7`) and
elimination of 8-vertex minimal obstructions without vertex-disjoint `P₄`s.

## Main declarations

- **Vertex normalization**: `exists_equiv_of_embedding`, `liftEquivPrefix`.
- **Prefix restriction & one-vertex extension**: `truncGraph`, `isEdgeApexCograph_comap_castLE`,
  `isEdgeApexCograph_truncGraph`, `nbrMask`, `extendGraph`, `extendMask`, `exists_iso_extendMask`.
- **Fast kernel-decidable certificate checkers**: `quadsIdx`, `quads6Lit`, `quads7Lit`, `fastHasP4`,
  `checkQuadCode`, `checkQuadCodeAvoiding`, `checkBadGraph4Code`, `checkBadVertex4Code`,
  `checkApexEdge`, `checkPermCode`, and their soundness theorems.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. Vertex Normalization and Prefix Equivalences -/

section Normalization

/-- Any embedding `Fin k ↪ V` into a finite `n`-element type extends to an equivalence
`Fin n ≃ V` sending `0..k-1` to `f 0..f (k-1)`. -/
theorem exists_equiv_of_embedding {k n : ℕ} (hkn : k ≤ n) {V : Type} [Finite V]
    (hcard : Nat.card V = n) (f : Fin k ↪ V) :
    ∃ e : Fin n ≃ V, ∀ i : Fin k, e ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ = f i := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.image f
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hSc : (Sᶜ : Finset V).card = n - k := by
    rw [Finset.card_compl, Fintype.card_eq_nat_card, hcard, hS]
  let tail : Fin (n - k) ≃ {v : V // v ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (Sᶜ : Finset V)).trans hSc)).symm
  let g : Fin n → V := fun i ↦
    if hi : i.1 < k then f ⟨i.1, hi⟩ else (tail ⟨i.1 - k, by omega⟩).1
  have hinj : Function.Injective g := fun i j hij ↦ by
    dsimp only [g] at hij
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp only [hi, hj, ↓reduceDIte] at hij
    · have h := congrArg Fin.val (f.injective hij); dsimp at h; exact Fin.ext h
    · have hmem : (tail ⟨j.1 - k, by omega⟩).1 ∈ Sᶜ := (tail ⟨j.1 - k, by omega⟩).2
      rw [Finset.mem_compl] at hmem
      exact absurd (hij ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hmem
    · have hmem : (tail ⟨i.1 - k, by omega⟩).1 ∈ Sᶜ := (tail ⟨i.1 - k, by omega⟩).2
      rw [Finset.mem_compl] at hmem
      exact absurd (hij.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hmem
    · have h := congrArg Fin.val (tail.injective (Subtype.ext hij)); dsimp at h
      exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Fin n) = Fintype.card V := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard]
  let e : Fin n ≃ V := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, hcard_eq⟩)
  refine ⟨e, fun i ↦ ?_⟩
  change g ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ = f i
  dsimp only [g]; simp [i.2]

/-- Extend an equivalence `φ : Fin k ≃ Fin k` to `Fin n ≃ Fin n` (`k ≤ n`) fixing `i ≥ k`. -/
@[expose] def liftEquivPrefix (k n : ℕ) (hkn : k ≤ n) (φ : Fin k ≃ Fin k) : Fin n ≃ Fin n where
  toFun i := if hi : i.1 < k then
    ⟨(φ ⟨i.1, hi⟩).1, Nat.lt_of_lt_of_le (φ ⟨i.1, hi⟩).2 hkn⟩ else i
  invFun i := if hi : i.1 < k then
    ⟨(φ.symm ⟨i.1, hi⟩).1, Nat.lt_of_lt_of_le (φ.symm ⟨i.1, hi⟩).2 hkn⟩ else i
  left_inv i := by
    dsimp only
    by_cases hi : i.1 < k
    · simp [hi, (φ ⟨i.1, hi⟩).2]
    · simp [hi]
  right_inv i := by
    dsimp only
    by_cases hi : i.1 < k
    · simp [hi, (φ.symm ⟨i.1, hi⟩).2]
    · simp [hi]

@[simp] lemma liftEquivPrefix_apply_lt {k n : ℕ} (hkn : k ≤ n) (φ : Fin k ≃ Fin k)
    (i : Fin k) : liftEquivPrefix k n hkn φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ =
      ⟨(φ i).1, Nat.lt_of_lt_of_le (φ i).2 hkn⟩ := by
  simp [liftEquivPrefix, i.2]

@[simp] lemma liftEquivPrefix_symm_apply_lt {k n : ℕ} (hkn : k ≤ n) (φ : Fin k ≃ Fin k)
    (i : Fin k) : (liftEquivPrefix k n hkn φ).symm ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ =
      ⟨(φ.symm i).1, Nat.lt_of_lt_of_le (φ.symm i).2 hkn⟩ := by
  simp [liftEquivPrefix, i.2]

@[simp] lemma liftEquivPrefix_apply_ge {k n : ℕ} (hkn : k ≤ n) (φ : Fin k ≃ Fin k)
    {i : Fin n} (hi : k ≤ i.1) : liftEquivPrefix k n hkn φ i = i := by
  simp [liftEquivPrefix, show ¬ i.1 < k by omega]

@[simp] lemma liftEquivPrefix_symm_apply_ge {k n : ℕ} (hkn : k ≤ n) (φ : Fin k ≃ Fin k)
    {i : Fin n} (hi : k ≤ i.1) : (liftEquivPrefix k n hkn φ).symm i = i := by
  simp [liftEquivPrefix, show ¬ i.1 < k by omega]

end Normalization

/-! ### 2. Prefix Restriction and One-Vertex Bitmask Extension -/

section PrefixExtension

/-- Restrict a graph on `Fin (k + 1)` to its first `k` vertices. -/
@[expose] def truncGraph (k : ℕ) (G : SimpleGraph (Fin (k + 1))) : SimpleGraph (Fin k) :=
  G.comap Fin.castSucc

lemma truncGraph_def (k : ℕ) (G : SimpleGraph (Fin (k + 1))) :
    truncGraph k G = G.comap Fin.castSucc := rfl

@[simp] theorem truncGraph_adj (k : ℕ) (G : SimpleGraph (Fin (k + 1))) (i j : Fin k) :
    (truncGraph k G).Adj i j ↔ G.Adj i.castSucc j.castSucc := Iff.rfl

/-- Any strict prefix `Fin k` (`k < n`) of a minimal forbidden graph for
`EdgeApexClass CographClass` is an edge-apex cograph. -/
theorem isEdgeApexCograph_comap_castLE {k n : ℕ} (hkn : k < n) {G : SimpleGraph (Fin n)}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    IsEdgeApexCograph (G.comap (Fin.castLE hkn.le)) := by
  let S : Set (Fin n) := Set.range (Fin.castLE hkn.le)
  have hne : S ≠ Set.univ := fun huniv ↦ by
    have hmem : (⟨k, hkn⟩ : Fin n) ∈ S := huniv.symm ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := hmem
    have hval := congrArg Fin.val hi
    dsimp at hval; omega
  have hEA := (edgeApexClass_cographClass_iff (G.induce S)).mp (hG.induce_of_ne_univ hne)
  let f : Fin k ↪ S :=
    ⟨fun i ↦ ⟨Fin.castLE hkn.le i, Set.mem_range_self i⟩,
     fun i j hij ↦ Fin.castLE_injective hkn.le (congrArg Subtype.val hij)⟩
  have hsurj : Function.Surjective f := fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩
  let iso : G.comap (Fin.castLE hkn.le) ≃g G.induce S :=
    ⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, Iff.rfl⟩
  exact (isEdgeApexCograph_iso_iff iso).mpr hEA

/-- Deleting the last vertex of a minimal forbidden graph yields an edge-apex cograph. -/
theorem isEdgeApexCograph_truncGraph {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    IsEdgeApexCograph (truncGraph k G) :=
  isEdgeApexCograph_comap_castLE (Nat.lt_succ_self k) hG

/-- Bitmask encoding the neighborhood of vertex `Fin.last k` inside `Fin k`. -/
@[expose] def nbrMask (k : ℕ) (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] : ℕ :=
  (List.finRange k).foldl
    (fun acc i ↦ if G.Adj i.castSucc (Fin.last k) then acc ||| (1 <<< i.1) else acc) 0

private lemma testBit_one_shiftLeft_aux (m j : ℕ) : (1 <<< m).testBit j = decide (m = j) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]

private lemma testBit_foldl_nbrMask {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj]
    (L : List (Fin k)) (init m : ℕ) :
    (L.foldl (fun acc i ↦ if G.Adj i.castSucc (Fin.last k) then acc ||| (1 <<< i.1) else acc)
      init).testBit m =
      (init.testBit m || L.any fun i ↦ decide (G.Adj i.castSucc (Fin.last k) ∧ i.1 = m)) := by
  induction L generalizing init with
  | nil => simp
  | cons i t ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hadj : G.Adj i.castSucc (Fin.last k)
    · simp [hadj, Nat.testBit_or, -Nat.testBit_shiftLeft, testBit_one_shiftLeft_aux, Bool.or_assoc]
    · simp [hadj]

lemma nbrMask_testBit {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] (i : Fin k) :
    (nbrMask k G).testBit i.1 = decide (G.Adj i.castSucc (Fin.last k)) := by
  dsimp only [nbrMask]; rw [testBit_foldl_nbrMask]
  rw [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ Fin.ext heq ▸ hj, fun h ↦ ⟨i, h, rfl⟩⟩

lemma nbrMask_lt {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] :
    nbrMask k G < 2 ^ k := by
  have step : ∀ (L : List (Fin k)) (init : ℕ), init < 2 ^ k →
      (L.foldl (fun acc i ↦ if G.Adj i.castSucc (Fin.last k) then acc ||| (1 <<< i.1) else acc)
        init) < 2 ^ k := by
    intro L; induction L with
    | nil => intro init h; exact h
    | cons i t ih =>
      intro init h; rw [List.foldl_cons]; apply ih
      split_ifs
      · rw [Nat.one_shiftLeft]
        exact Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by decide) i.2)
      · exact h
  exact step (List.finRange k) 0 (Nat.pos_of_ne_zero (by positivity))

/-- Extend a graph `G₀` on `Fin k` by one vertex `Fin.last k` whose neighborhood in `Fin k`
is encoded by bitmask `w`. -/
@[expose] def extendGraph (k : ℕ) (G₀ : SimpleGraph (Fin k)) (w : ℕ) : SimpleGraph (Fin (k + 1))
    where
  Adj i j :=
    if hi : i.1 < k then
      if hj : j.1 < k then G₀.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else i ≠ j ∧ w.testBit i.1 = true
    else
      if hj : j.1 < k then i ≠ j ∧ w.testBit j.1 = true
      else False
  symm := ⟨fun i j h ↦ by
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp only [hi, hj, ↓reduceDIte] at h ⊢
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun i h ↦ by
    by_cases hi : i.1 < k <;> simp only [hi, ↓reduceDIte] at h
    exact G₀.loopless.irrefl _ h⟩

instance instDecidableRelExtendGraphAdj (k : ℕ) (G₀ : SimpleGraph (Fin k))
    [DecidableRel G₀.Adj] (w : ℕ) : DecidableRel (extendGraph k G₀ w).Adj := fun i j ↦ by
  dsimp only [extendGraph]
  exact inferInstanceAs (Decidable (if hi : i.1 < k then
    if hj : j.1 < k then G₀.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩ else i ≠ j ∧ w.testBit i.1 = true
    else if hj : j.1 < k then i ≠ j ∧ w.testBit j.1 = true else False))

lemma extendGraph_def (k : ℕ) (G₀ : SimpleGraph (Fin k)) (w : ℕ) :
    (extendGraph k G₀ w).Adj = fun i j ↦
      if hi : i.1 < k then
        if hj : j.1 < k then G₀.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else i ≠ j ∧ w.testBit i.1 = true
      else
        if j.1 < k then i ≠ j ∧ w.testBit j.1 = true
        else False := rfl

@[simp] theorem extendGraph_adj (k : ℕ) (G₀ : SimpleGraph (Fin k)) (w : ℕ)
    (i j : Fin (k + 1)) :
    (extendGraph k G₀ w).Adj i j ↔
      if hi : i.1 < k then
        if hj : j.1 < k then G₀.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else ¬ i = j ∧ w.testBit i.1 = true
      else
        if j.1 < k then ¬ i = j ∧ w.testBit j.1 = true
        else False := by
  simp only [extendGraph_def, ne_eq]

lemma extendGraph_eq_self {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] :
    G = extendGraph k (truncGraph k G) (nbrMask k G) := by
  ext i j; dsimp only [extendGraph, truncGraph]
  split_ifs with hi hj hj'
  · rfl
  · have hjk : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    subst hjk
    refine ⟨fun h ↦ ⟨h.ne, ?_⟩, fun ⟨_, ht⟩ ↦ ?_⟩
    · simpa [nbrMask_testBit G ⟨i.1, hi⟩] using h
    · simpa [nbrMask_testBit G ⟨i.1, hi⟩] using ht
  · have hik : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    subst hik
    rw [G.adj_comm]
    refine ⟨fun h ↦ ⟨h.ne.symm, ?_⟩, fun ⟨_, ht⟩ ↦ ?_⟩
    · simpa [nbrMask_testBit G ⟨j.1, hj'⟩] using h
    · simpa [nbrMask_testBit G ⟨j.1, hj'⟩] using ht
  · have : i = j := Fin.ext (by omega)
    subst this; exact ⟨fun h ↦ G.loopless.irrefl _ h, False.elim⟩

/-- Bitmask on `Fin (k + 1)` extending bitmask `m` on `Fin k` by neighborhood `w` at vertex `k`. -/
@[expose] def extendMask (k m w : ℕ) : ℕ :=
  graphToMask (extendGraph k (maskToGraph k m) w)

lemma maskToGraph_extendMask (k m w : ℕ) :
    maskToGraph (k + 1) (extendMask k m w) = extendGraph k (maskToGraph k m) w :=
  maskToGraph_graphToMask _

/-- Fast bit-level one-vertex extension on `Fin (k + 1)` without building a `SimpleGraph`. -/
@[expose] def fastExtendMask (k m w : ℕ) : ℕ :=
  let base := (edgePairs k).foldl
    (fun acc p ↦ if m.testBit (p.1.1 * k + p.2.1)
      then acc ||| (1 <<< (p.1.1 * (k + 1) + p.2.1)) else acc) 0
  (List.finRange k).foldl
    (fun acc i ↦ if w.testBit i.1 then acc ||| (1 <<< (i.1 * (k + 1) + k)) else acc) base

private lemma testBit_foldl_fastExtend_base (k m : ℕ) (L : List (Fin k × Fin k)) (init t : ℕ) :
    (L.foldl (fun acc p ↦ if m.testBit (p.1.1 * k + p.2.1)
        then acc ||| (1 <<< (p.1.1 * (k + 1) + p.2.1)) else acc) init).testBit t =
      (init.testBit t || L.any fun p ↦
        decide (m.testBit (p.1.1 * k + p.2.1) = true ∧ p.1.1 * (k + 1) + p.2.1 = t)) := by
  induction L generalizing init with
  | nil => simp
  | cons p r ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hm : m.testBit (p.1.1 * k + p.2.1) = true
    · simp [hm, Nat.testBit_or, -Nat.testBit_shiftLeft, testBit_one_shiftLeft_aux, Bool.or_assoc]
    · simp [hm]

private lemma testBit_foldl_fastExtend_top (k w : ℕ) (L : List (Fin k)) (init t : ℕ) :
    (L.foldl (fun acc i ↦ if w.testBit i.1
        then acc ||| (1 <<< (i.1 * (k + 1) + k)) else acc) init).testBit t =
      (init.testBit t || L.any fun i ↦ decide (w.testBit i.1 = true ∧ i.1 * (k + 1) + k = t)) := by
  induction L generalizing init with
  | nil => simp
  | cons i r ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hw : w.testBit i.1 = true
    · simp [hw, Nat.testBit_or, -Nat.testBit_shiftLeft, testBit_one_shiftLeft_aux, Bool.or_assoc]
    · simp [hw]

private lemma pair_mul_add_eq_iff {m a b c d : ℕ} (hb : b < m) (hd : d < m) :
    a * m + b = c * m + d ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hm : 0 < m := Nat.zero_lt_of_lt hb
  have h1 := congrArg (· / m) h; have h2 := congrArg (· % m) h
  rw [mul_comm a m, mul_comm c m, Nat.mul_add_div hm, Nat.mul_add_div hm,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd, add_zero, add_zero] at h1
  simp only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hd] at h2
  exact ⟨h1, h2⟩

lemma maskToGraph_fastExtendMask (k m w : ℕ) :
    maskToGraph (k + 1) (fastExtendMask k m w) = extendGraph k (maskToGraph k m) w := by
  ext i j; simp only [maskToGraph_adj, extendGraph]
  dsimp only [fastExtendMask]
  rw [testBit_foldl_fastExtend_top, testBit_foldl_fastExtend_base, Nat.zero_testBit, Bool.false_or]
  by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp only [hi, hj, ↓reduceDIte]
  · simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ne_eq, not_false_eq_true, true_and, Fin.ext_iff]
      have hno : ¬ ∃ x : Fin k,
          w.testBit x.1 = true ∧ x.1 * (k + 1) + k = pairIdx (k + 1) i.1 j.1 := by
        rintro ⟨x, _, hx⟩
        have hlt : max i.1 j.1 < k + 1 := Nat.lt_succ_of_lt (max_lt hi hj)
        have h2 := (pair_mul_add_eq_iff (Nat.lt_succ_self k) hlt).mp hx
        omega
      simp only [hno, or_false]
      have hij_ne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      refine ⟨fun ⟨p, _, hm, hpe⟩ ↦ ⟨hij_ne, ?_⟩, fun ⟨_, hm⟩ ↦ ?_⟩
      · have h2 := (pair_mul_add_eq_iff (Nat.lt_succ_of_lt p.2.2)
          (Nat.lt_succ_of_lt (max_lt hi hj))).mp hpe
        have hpidx : pairIdx k i.1 j.1 = p.1.1 * k + p.2.1 := by
          rw [pairIdx_def, ← h2.1, ← h2.2]
        rwa [hpidx]
      · rcases lt_or_gt_of_ne hij_ne with hlt | hlt
        · refine ⟨(⟨i.1, hi⟩, ⟨j.1, hj⟩), ?_, ?_, ?_⟩
          · change (⟨i.1, hi⟩, ⟨j.1, hj⟩) ∈ (List.finRange k).flatMap
              fun a ↦ ((List.finRange k).filter (a < ·)).map (a, ·)
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
              List.mem_filter, decide_eq_true_eq]
            exact ⟨⟨i.1, hi⟩, ⟨j.1, hj⟩, hlt, rfl⟩
          · simpa [pairIdx_def, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le] using hm
          · simp [pairIdx_def, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]
        · refine ⟨(⟨j.1, hj⟩, ⟨i.1, hi⟩), ?_, ?_, ?_⟩
          · change (⟨j.1, hj⟩, ⟨i.1, hi⟩) ∈ (List.finRange k).flatMap
              fun a ↦ ((List.finRange k).filter (a < ·)).map (a, ·)
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
              List.mem_filter, decide_eq_true_eq]
            exact ⟨⟨j.1, hj⟩, ⟨i.1, hi⟩, hlt, rfl⟩
          · simpa [pairIdx_def, Nat.min_eq_right hlt.le, Nat.max_eq_left hlt.le] using hm
          · simp [pairIdx_def, Nat.min_eq_right hlt.le, Nat.max_eq_left hlt.le]
  · have hjk : j.1 = k := by omega
    have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
    simp only [hij, ne_eq, not_false_eq_true, true_and, Bool.or_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    have hpidx : pairIdx (k + 1) i.1 j.1 = i.1 * (k + 1) + k := by
      rw [pairIdx_def, Nat.min_eq_left (by omega : i.1 ≤ j.1),
        Nat.max_eq_right (by omega : i.1 ≤ j.1), hjk]
    rw [hpidx]
    have hno : ¬ ∃ p ∈ edgePairs k, m.testBit (p.1.1 * k + p.2.1) = true ∧
        p.1.1 * (k + 1) + p.2.1 = i.1 * (k + 1) + k := by
      rintro ⟨p, _, _, hpe⟩
      have h2 := (pair_mul_add_eq_iff (Nat.lt_succ_of_lt p.2.2) (Nat.lt_succ_self k)).mp hpe
      exact p.2.2.ne h2.2
    simp only [hno, false_or]
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun hw ↦ ⟨⟨i.1, hi⟩, hw, rfl⟩⟩
    have h2 := (pair_mul_add_eq_iff (Nat.lt_succ_self k) (Nat.lt_succ_self k)).mp hxe
    rwa [← h2.1]
  · have hik : i.1 = k := by omega
    have hij : i ≠ j := fun h ↦ by subst h; exact hi hj
    simp only [hij, ne_eq, not_false_eq_true, true_and, Bool.or_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    have hpidx : pairIdx (k + 1) i.1 j.1 = j.1 * (k + 1) + k := by
      rw [pairIdx_def, Nat.min_eq_right (by omega : j.1 ≤ i.1),
        Nat.max_eq_left (by omega : j.1 ≤ i.1), hik]
    rw [hpidx]
    have hno : ¬ ∃ p ∈ edgePairs k, m.testBit (p.1.1 * k + p.2.1) = true ∧
        p.1.1 * (k + 1) + p.2.1 = j.1 * (k + 1) + k := by
      rintro ⟨p, _, _, hpe⟩
      have h2 := (pair_mul_add_eq_iff (Nat.lt_succ_of_lt p.2.2) (Nat.lt_succ_self k)).mp hpe
      exact p.2.2.ne h2.2
    simp only [hno, false_or]
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun hw ↦ ⟨⟨j.1, hj⟩, hw, rfl⟩⟩
    have h2 := (pair_mul_add_eq_iff (Nat.lt_succ_self k) (Nat.lt_succ_self k)).mp hxe
    rwa [← h2.1]
  · have : i = j := Fin.ext (by omega)
    subst this; simp

/-- If `truncGraph k G ≃g maskToGraph k r`, then `G ≃g maskToGraph (k + 1) (extendMask k r w)`
for some `w < 2 ^ k`. -/
theorem exists_iso_extendMask {k : ℕ} {G : SimpleGraph (Fin (k + 1))} {r : ℕ}
    (φ : truncGraph k G ≃g maskToGraph k r) :
    ∃ w ∈ List.range (2 ^ k), Nonempty (G ≃g maskToGraph (k + 1) (extendMask k r w)) := by
  classical
  let ψ := liftEquivPrefix k (k + 1) (Nat.le_succ k) φ.toEquiv
  let G' : SimpleGraph (Fin (k + 1)) := G.comap ψ.symm
  have hG_iso : G ≃g G' := ⟨ψ, fun {i j} ↦ by simp [G']⟩
  have htrunc : truncGraph k G' = maskToGraph k r := by
    ext i j
    change G.Adj (ψ.symm i.castSucc) (ψ.symm j.castSucc) ↔ (maskToGraph k r).Adj i j
    have h1 : ψ.symm i.castSucc = (φ.symm i).castSucc :=
      liftEquivPrefix_symm_apply_lt (Nat.le_succ k) φ.toEquiv i
    have h2 : ψ.symm j.castSucc = (φ.symm j).castSucc :=
      liftEquivPrefix_symm_apply_lt (Nat.le_succ k) φ.toEquiv j
    rw [h1, h2]
    exact φ.symm.map_rel_iff
  let w := nbrMask k G'
  refine ⟨w, List.mem_range.mpr (nbrMask_lt G'), ⟨hG_iso.trans ?_⟩⟩
  have heq : G' = maskToGraph (k + 1) (extendMask k r w) := by
    rw [maskToGraph_extendMask, ← htrunc]
    exact extendGraph_eq_self G'
  exact heq ▸ Iso.refl

/-- Fast-mask variant of `exists_iso_extendMask`. -/
theorem exists_iso_fastExtendMask {k : ℕ} {G : SimpleGraph (Fin (k + 1))} {r : ℕ}
    (φ : truncGraph k G ≃g maskToGraph k r) :
    ∃ w ∈ List.range (2 ^ k), Nonempty (G ≃g maskToGraph (k + 1) (fastExtendMask k r w)) := by
  obtain ⟨w, hw, ⟨e⟩⟩ := exists_iso_extendMask φ
  refine ⟨w, hw, ⟨e.trans ?_⟩⟩
  have heq :
      maskToGraph (k + 1) (extendMask k r w) = maskToGraph (k + 1) (fastExtendMask k r w) := by
    rw [maskToGraph_extendMask, maskToGraph_fastExtendMask]
  exact heq ▸ Iso.refl

end PrefixExtension

/-! ### 3. Kernel-Fast Certificate Checkers and Soundness Theorems -/

section CertCheckers

/-- Precomputed 6-bit-index tuples for all sorted 4-tuples in `Fin n`. -/
@[expose] def quadsIdx (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (quads n).map fun q ↦
    (pairIdx n q.1.1 q.2.1.1, pairIdx n q.1.1 q.2.2.1.1, pairIdx n q.1.1 q.2.2.2.1,
     pairIdx n q.2.1.1 q.2.2.1.1, pairIdx n q.2.1.1 q.2.2.2.1, pairIdx n q.2.2.1.1 q.2.2.2.1)

/-- Literal list of the 15 bit-index tuples for `quads 6`. -/
@[expose] def quads6Lit : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,2,3,8,9,15), (1,2,4,8,10,16), (1,2,5,8,11,17), (1,3,4,9,10,22), (1,3,5,9,11,23),
   (1,4,5,10,11,29), (2,3,4,15,16,22), (2,3,5,15,17,23), (2,4,5,16,17,29), (3,4,5,22,23,29),
   (8,9,10,15,16,22), (8,9,11,15,17,23), (8,10,11,16,17,29), (9,10,11,22,23,29),
   (15,16,17,22,23,29)]

/-- Literal list of the 35 bit-index tuples for `quads 7`. -/
@[expose] def quads7Lit : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,2,3,9,10,17), (1,2,4,9,11,18), (1,2,5,9,12,19), (1,2,6,9,13,20), (1,3,4,10,11,25),
   (1,3,5,10,12,26), (1,3,6,10,13,27), (1,4,5,11,12,33), (1,4,6,11,13,34), (1,5,6,12,13,41),
   (2,3,4,17,18,25), (2,3,5,17,19,26), (2,3,6,17,20,27), (2,4,5,18,19,33), (2,4,6,18,20,34),
   (2,5,6,19,20,41), (3,4,5,25,26,33), (3,4,6,25,27,34), (3,5,6,26,27,41), (4,5,6,33,34,41),
   (9,10,11,17,18,25), (9,10,12,17,19,26), (9,10,13,17,20,27), (9,11,12,18,19,33),
   (9,11,13,18,20,34), (9,12,13,19,20,41), (10,11,12,25,26,33), (10,11,13,25,27,34),
   (10,12,13,26,27,41), (11,12,13,33,34,41), (17,18,19,25,26,33), (17,18,20,25,27,34),
   (17,19,20,26,27,41), (18,19,20,33,34,41), (25,26,27,33,34,41)]

lemma quads6Lit_eq : quads6Lit = quadsIdx 6 := by decide
lemma quads7Lit_eq : quads7Lit = quadsIdx 7 := by decide

/-- Fast `P₄` scan over precomputed bit-index 6-tuples `L`. -/
@[expose] def fastHasP4 (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m : ℕ) : Bool :=
  L.any fun t ↦
    isP4Bits (m.testBit t.1) (m.testBit t.2.1) (m.testBit t.2.2.1)
      (m.testBit t.2.2.2.1) (m.testBit t.2.2.2.2.1) (m.testBit t.2.2.2.2.2)

lemma fastHasP4_quadsIdx (n m : ℕ) : fastHasP4 (quadsIdx n) m = hasP4Mask n m := by
  change (quadsIdx n).any _ = (quads n).any _
  rw [quadsIdx, List.any_map]; rfl

private lemma pairIdx_of_lt {n a b : ℕ} (hab : a < b) : pairIdx n a b = a * n + b := by
  simp [pairIdx_def, Nat.min_eq_left hab.le, Nat.max_eq_right hab.le]

private lemma maskToGraph_xor_bit {n m : ℕ} {u v : Fin n} (huv : u < v)
    (hm : m.testBit (u.1 * n + v.1) = true) :
    maskToGraph n (m ^^^ (1 <<< (u.1 * n + v.1))) = (maskToGraph n m).deleteEdges {s(u, v)} := by
  ext i j; simp only [maskToGraph_adj, deleteEdges_adj, Set.mem_singleton_iff]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, true_and, Nat.testBit_xor,
      testBit_one_shiftLeft_aux]
    by_cases heq : s(i, j) = s(u, v)
    · have pidx : pairIdx n i.1 j.1 = u.1 * n + v.1 := by
        rw [← pairIdx_of_lt huv]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · simp [pairIdx_def, min_comm, max_comm]
      simp [heq, pidx, hm]
    · have hne : u.1 * n + v.1 ≠ pairIdx n i.1 j.1 := fun h ↦ by
        have hlt : min i.1 j.1 < max i.1 j.1 := by
          rcases lt_or_gt_of_ne hij with h1 | h1 <;> simp [h1.le, h1]
        have hm1 := congrArg (· / n) h; have hm2 := congrArg (· % n) h
        have hb1 : v.1 < n := v.2; have hb2 : max i.1 j.1 < n := max_lt i.2 j.2
        have hn : 0 < n := Nat.zero_lt_of_lt hb1
        rw [pairIdx_def] at hm1 hm2
        rw [mul_comm u.1 n, mul_comm (min i.1 j.1) n, Nat.mul_add_div hn, Nat.mul_add_div hn,
          Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2, add_zero, add_zero] at hm1
        simp only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hb1,
          Nat.mod_eq_of_lt hb2] at hm2
        rcases le_total i.1 j.1 with h1 | h1
        · have hi : i = u := Fin.ext (by simp [min_eq_left h1] at hm1; exact hm1.symm)
          have hj : j = v := Fin.ext (by simp [max_eq_right h1] at hm2; exact hm2.symm)
          exact heq (by rw [hi, hj])
        · have hj : j = u := Fin.ext (by simp [min_eq_right h1] at hm1; exact hm1.symm)
          have hi : i = v := Fin.ext (by simp [max_eq_left h1] at hm2; exact hm2.symm)
          exact heq (by rw [hi, hj, Sym2.eq_swap])
      simp [heq, hne]

private def quadBoolAdj (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  if i == j then false else
    let a := min i j; let b := max i j
    if a == 0 && b == 1 then e01 else if a == 0 && b == 2 then e02
    else if a == 0 && b == 3 then e03 else if a == 1 && b == 2 then e12
    else if a == 1 && b == 3 then e13 else e23

private def quadP4Tuple (e01 e02 e03 e12 e13 e23 : Bool) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  let perms : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
     (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,3,0,2), (2,0,1,3), (2,1,0,3)]
  let f := quadBoolAdj e01 e02 e03 e12 e13 e23
  (perms.find? fun p ↦ f p.1 p.2.1 && f p.2.1 p.2.2.1 && f p.2.2.1 p.2.2.2 &&
    !f p.1 p.2.2.1 && !f p.1 p.2.2.2 && !f p.2.1 p.2.2.2).getD (0,1,2,3)

private lemma quadP4Tuple_spec (e01 e02 e03 e12 e13 e23 : Bool)
    (h : isP4Bits e01 e02 e03 e12 e13 e23 = true) :
    let p := quadP4Tuple e01 e02 e03 e12 e13 e23
    let f := quadBoolAdj e01 e02 e03 e12 e13 e23
    f p.1 p.2.1 = true ∧ f p.2.1 p.2.2.1 = true ∧ f p.2.2.1 p.2.2.2 = true ∧
      f p.1 p.2.2.1 = false ∧ f p.1 p.2.2.2 = false ∧ f p.2.1 p.2.2.2 = false := by
  revert h; cases e01 <;> cases e02 <;> cases e03 <;> cases e12 <;> cases e13 <;> cases e23 <;>
    decide

/-- Verify that a packed 12-bit code `(a, b, c, d)` (`a < b < c < d < n`) induces `P₄` in `m`. -/
@[expose] def checkQuadCode (n m qcode : ℕ) : Bool :=
  let a := qcode &&& 7
  let b := (qcode >>> 3) &&& 7
  let c := (qcode >>> 6) &&& 7
  let d := (qcode >>> 9) &&& 7
  a < b && b < c && c < d && d < n &&
    isP4Bits (m.testBit (a * n + b)) (m.testBit (a * n + c)) (m.testBit (a * n + d))
      (m.testBit (b * n + c)) (m.testBit (b * n + d)) (m.testBit (c * n + d))

/-- Verify that a packed 12-bit code `(a, b, c, d)` induces `P₄` in `m` and avoids vertex `v`. -/
@[expose] def checkQuadCodeAvoiding (n m v qcode : ℕ) : Bool :=
  let a := qcode &&& 7
  let b := (qcode >>> 3) &&& 7
  let c := (qcode >>> 6) &&& 7
  let d := (qcode >>> 9) &&& 7
  a != v && b != v && c != v && d != v && checkQuadCode n m qcode

/-- Unordered pairs `(x, y)` (`x < y`) on the 4 vertices encoded by `qcode`. -/
@[expose] def quadPairs (qcode : ℕ) : List (ℕ × ℕ) :=
  let a := qcode &&& 7
  let b := (qcode >>> 3) &&& 7
  let c := (qcode >>> 6) &&& 7
  let d := (qcode >>> 9) &&& 7
  [(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)]

/-- Adjacency edges among the 4 vertices encoded by `qcode` in bitmask `m`. -/
@[expose] def quadEdges (n m qcode : ℕ) : List (ℕ × ℕ) :=
  (quadPairs qcode).filter fun p ↦ m.testBit (p.1 * n + p.2)

private lemma p4Embedding_of_checkQuadCode {n m qcode : ℕ}
    (h : checkQuadCode n m qcode = true) :
    ∃ p : pathGraph 4 ↪g maskToGraph n m,
      ∀ i : Fin 4, (p i).1 = (qcode &&& 7) ∨ (p i).1 = ((qcode >>> 3) &&& 7) ∨
        (p i).1 = ((qcode >>> 6) &&& 7) ∨ (p i).1 = ((qcode >>> 9) &&& 7) := by
  dsimp only [checkQuadCode] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hdn⟩, hp4⟩
  let a : Fin n := ⟨qcode &&& 7, by omega⟩
  let b : Fin n := ⟨(qcode >>> 3) &&& 7, by omega⟩
  let c : Fin n := ⟨(qcode >>> 6) &&& 7, by omega⟩
  let d : Fin n := ⟨(qcode >>> 9) &&& 7, by omega⟩
  let verts : Fin 4 → Fin n := fun | 0 => a | 1 => b | 2 => c | 3 => d
  have hadj : ∀ x y : Fin 4, (maskToGraph n m).Adj (verts x) (verts y) ↔
      quadBoolAdj (m.testBit ((qcode &&& 7) * n + ((qcode >>> 3) &&& 7)))
        (m.testBit ((qcode &&& 7) * n + ((qcode >>> 6) &&& 7)))
        (m.testBit ((qcode &&& 7) * n + ((qcode >>> 9) &&& 7)))
        (m.testBit (((qcode >>> 3) &&& 7) * n + ((qcode >>> 6) &&& 7)))
        (m.testBit (((qcode >>> 3) &&& 7) * n + ((qcode >>> 9) &&& 7)))
        (m.testBit (((qcode >>> 6) &&& 7) * n + ((qcode >>> 9) &&& 7))) x y = true := fun x y ↦ by
    fin_cases x <;> fin_cases y <;>
      simp [verts, maskToGraph_adj, quadBoolAdj, a, b, c, d, Fin.ext_iff,
        hab.ne, hab.ne.symm, (hab.trans hbc).ne, (hab.trans hbc).ne.symm,
        (hab.trans (hbc.trans hcd)).ne, (hab.trans (hbc.trans hcd)).ne.symm,
        hbc.ne, hbc.ne.symm, (hbc.trans hcd).ne, (hbc.trans hcd).ne.symm,
        hcd.ne, hcd.ne.symm, pairIdx_def,
        min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left (hab.trans hbc).le, max_eq_right (hab.trans hbc).le,
        min_eq_left (hab.trans (hbc.trans hcd)).le, max_eq_right (hab.trans (hbc.trans hcd)).le,
        min_eq_left hbc.le, max_eq_right hbc.le,
        min_eq_left (hbc.trans hcd).le, max_eq_right (hbc.trans hcd).le,
        min_eq_left hcd.le, max_eq_right hcd.le,
        min_eq_right hab.le, max_eq_left hab.le,
        min_eq_right (hab.trans hbc).le, max_eq_left (hab.trans hbc).le,
        min_eq_right (hab.trans (hbc.trans hcd)).le, max_eq_left (hab.trans (hbc.trans hcd)).le,
        min_eq_right hbc.le, max_eq_left hbc.le,
        min_eq_right (hbc.trans hcd).le, max_eq_left (hbc.trans hcd).le,
        min_eq_right hcd.le, max_eq_left hcd.le]
  obtain ⟨h01, h12, h23, h02, h03, h13⟩ := quadP4Tuple_spec _ _ _ _ _ _ hp4
  let emb := pathGraphFourEmbedding ((hadj _ _).mpr h01) ((hadj _ _).mpr h12)
    ((hadj _ _).mpr h23)
    (fun h ↦ by have h' := (hadj _ _).mp h; rw [h02] at h'; exact Bool.false_ne_true h')
    (fun h ↦ by have h' := (hadj _ _).mp h; rw [h03] at h'; exact Bool.false_ne_true h')
    (fun h ↦ by have h' := (hadj _ _).mp h; rw [h13] at h'; exact Bool.false_ne_true h')
  let q := quadP4Tuple (m.testBit ((qcode &&& 7) * n + ((qcode >>> 3) &&& 7)))
    (m.testBit ((qcode &&& 7) * n + ((qcode >>> 6) &&& 7)))
    (m.testBit ((qcode &&& 7) * n + ((qcode >>> 9) &&& 7)))
    (m.testBit (((qcode >>> 3) &&& 7) * n + ((qcode >>> 6) &&& 7)))
    (m.testBit (((qcode >>> 3) &&& 7) * n + ((qcode >>> 9) &&& 7)))
    (m.testBit (((qcode >>> 6) &&& 7) * n + ((qcode >>> 9) &&& 7)))
  refine ⟨emb, fun i ↦ ?_⟩
  have hmem (z : Fin 4) : (verts z).1 = (qcode &&& 7) ∨ (verts z).1 = ((qcode >>> 3) &&& 7) ∨
      (verts z).1 = ((qcode >>> 6) &&& 7) ∨ (verts z).1 = ((qcode >>> 9) &&& 7) := by
    fin_cases z <;> simp [verts, a, b, c, d]
  fin_cases i
  · exact hmem q.1
  · exact hmem q.2.1
  · exact hmem q.2.2.1
  · exact hmem q.2.2.2

theorem not_isCograph_of_checkQuadCode {n m qcode : ℕ}
    (h : checkQuadCode n m qcode = true) : ¬ (maskToGraph n m).IsCograph := by
  obtain ⟨p, _⟩ := p4Embedding_of_checkQuadCode h
  exact fun hc ↦ (isCograph_iff.mp hc).false p

theorem not_isCograph_induce_of_checkQuadCodeAvoiding {n m v qcode : ℕ} (hv : v < n)
    (h : checkQuadCodeAvoiding n m v qcode = true) :
    ¬ ((maskToGraph n m).induce ({⟨v, hv⟩}ᶜ : Set (Fin n))).IsCograph := by
  dsimp only [checkQuadCodeAvoiding] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨hav, hbv⟩, hcv⟩, hdv⟩, hq⟩
  obtain ⟨p, hp⟩ := p4Embedding_of_checkQuadCode hq
  have hpv : ∀ i : Fin 4, p i ≠ ⟨v, hv⟩ := fun i heq ↦ by
    have hv' := congrArg Fin.val heq
    rcases hp i with h1 | h2 | h3 | h4 <;> simp_all
  let p' : pathGraph 4 ↪g (maskToGraph n m).induce ({⟨v, hv⟩}ᶜ : Set (Fin n)) :=
    ⟨⟨fun i ↦ ⟨p i, hpv i⟩, fun i j hij ↦ p.injective (congrArg Subtype.val hij)⟩, p.map_adj_iff⟩
  exact fun hc ↦ (isCograph_iff.mp hc).false p'

private lemma adj_mem_quadEdges_of_checkQuadCode {n m qcode : ℕ}
    (h : checkQuadCode n m qcode = true) {x y : Fin n} (hxy : x < y)
    (hx : x.1 = (qcode &&& 7) ∨ x.1 = ((qcode >>> 3) &&& 7) ∨
      x.1 = ((qcode >>> 6) &&& 7) ∨ x.1 = ((qcode >>> 9) &&& 7))
    (hy : y.1 = (qcode &&& 7) ∨ y.1 = ((qcode >>> 3) &&& 7) ∨
      y.1 = ((qcode >>> 6) &&& 7) ∨ y.1 = ((qcode >>> 9) &&& 7))
    (hadj : (maskToGraph n m).Adj x y) : (x.1, y.1) ∈ quadEdges n m qcode := by
  dsimp only [checkQuadCode] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, _⟩, _⟩
  have hm : m.testBit (x.1 * n + y.1) = true := by
    simpa [pairIdx_of_lt hxy] using ((maskToGraph_adj n m x y).mp hadj).2
  rw [quadEdges, List.mem_filter]; refine ⟨?_, hm⟩
  have hxlt : x.1 < y.1 := hxy
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp only [quadPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;>
    omega

/-- Verify `¬ IsEdgeApexCograph (maskToGraph n m)` using a packed 48-bit 4-quad code
`(q0, q1, q2, q3)`. -/
@[expose] def checkBadGraph4Code (n m code : ℕ) : Bool :=
  let q0 := code &&& 4095
  let q1 := (code >>> 12) &&& 4095
  let q2 := (code >>> 24) &&& 4095
  let q3 := (code >>> 36) &&& 4095
  checkQuadCode n m q0 &&
    match quadEdges n m q0 with
    | [e1, e2, e3] =>
      checkQuadCode n (m ^^^ (1 <<< (e1.1 * n + e1.2))) q1 &&
        checkQuadCode n (m ^^^ (1 <<< (e2.1 * n + e2.2))) q2 &&
        checkQuadCode n (m ^^^ (1 <<< (e3.1 * n + e3.2))) q3
    | _ => false

theorem not_isEdgeApexCograph_of_checkBadGraph4Code {n m code : ℕ}
    (h : checkBadGraph4Code n m code = true) : ¬ IsEdgeApexCograph (maskToGraph n m) := by
  dsimp only [checkBadGraph4Code] at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hq0, hrest⟩
  cases he : quadEdges n m (code &&& 4095) with
  | nil => simp [he] at hrest
  | cons e1 t1 => cases t1 with
    | nil => simp [he] at hrest
    | cons e2 t2 => cases t2 with
      | nil => simp [he] at hrest
      | cons e3 t3 => cases t3 with
        | cons _ _ => simp [he] at hrest
        | nil =>
          simp only [he, Bool.and_eq_true] at hrest
          rcases hrest with ⟨⟨hq1, hq2⟩, hq3⟩
          have hq0_lt : ∀ p ∈ quadEdges n m (code &&& 4095),
              p.1 < p.2 ∧ p.2 < n ∧ m.testBit (p.1 * n + p.2) = true := by
            intro p hp
            rw [quadEdges, List.mem_filter] at hp
            dsimp only [checkQuadCode] at hq0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0
            rcases hq0 with ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hdn⟩, _⟩
            simp only [quadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hm⟩ <;>
              exact ⟨by omega, by omega, hm⟩
          rw [isEdgeApexCograph_iff_or_exists_adj]
          rintro (hc | ⟨u, v, huv, hdel⟩)
          · exact not_isCograph_of_checkQuadCode hq0 hc
          · obtain ⟨p₀, hp₀⟩ := p4Embedding_of_checkQuadCode hq0
            by_cases hmem : (min u.1 v.1, max u.1 v.1) ∈ quadEdges n m (code &&& 4095)
            · rw [he] at hmem
              have hdel_eq : ∀ (e : ℕ × ℕ), e ∈ [e1, e2, e3] → ∀ (h1 : e.1 < n) (h2 : e.2 < n),
                  s(u, v) = s(⟨e.1, h1⟩, ⟨e.2, h2⟩) →
                  maskToGraph n (m ^^^ (1 <<< (e.1 * n + e.2))) =
                    (maskToGraph n m).deleteEdges {s(u, v)} := by
                intro e hemem h1 h2 hsym
                have hlt := hq0_lt e (by rw [he]; simp [hemem])
                rw [hsym]
                exact maskToGraph_xor_bit (u := ⟨e.1, h1⟩) (v := ⟨e.2, h2⟩) hlt.1 hlt.2.2
              have hsym_of : ∀ (e : ℕ × ℕ) (heq : (min u.1 v.1, max u.1 v.1) = e)
                  (h1 : e.1 < n) (h2 : e.2 < n),
                  s(u, v) = s((⟨e.1, h1⟩ : Fin n), (⟨e.2, h2⟩ : Fin n)) := by
                rintro ⟨ea, eb⟩ heq h1 h2
                have h1' : min u.1 v.1 = ea := congrArg Prod.fst heq
                have h2' : max u.1 v.1 = eb := congrArg Prod.snd heq
                rcases le_total u.1 v.1 with h | h
                · exact congrArg₂ (fun x y : Fin n ↦ s(x, y))
                    (Fin.ext ((min_eq_left h).symm.trans h1'))
                    (Fin.ext ((max_eq_right h).symm.trans h2'))
                · rw [Sym2.eq_swap]
                  exact congrArg₂ (fun x y : Fin n ↦ s(x, y))
                    (Fin.ext ((min_eq_right h).symm.trans h1'))
                    (Fin.ext ((max_eq_left h).symm.trans h2'))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h1 | h2 | h3
              · have hm1 := hq0_lt e1 (by rw [he]; simp)
                rw [← hdel_eq e1 (by simp) (hm1.1.trans hm1.2.1) hm1.2.1
                  (hsym_of e1 h1 _ _)] at hdel
                exact not_isCograph_of_checkQuadCode hq1 hdel
              · have hm2 := hq0_lt e2 (by rw [he]; simp)
                rw [← hdel_eq e2 (by simp) (hm2.1.trans hm2.2.1) hm2.2.1
                  (hsym_of e2 h2 _ _)] at hdel
                exact not_isCograph_of_checkQuadCode hq2 hdel
              · have hm3 := hq0_lt e3 (by rw [he]; simp)
                rw [← hdel_eq e3 (by simp) (hm3.1.trans hm3.2.1) hm3.2.1
                  (hsym_of e3 h3 _ _)] at hdel
                exact not_isCograph_of_checkQuadCode hq3 hdel
            · have hp_del : pathGraph 4 ↪g (maskToGraph n m).deleteEdges {s(u, v)} :=
                { toEmbedding := p₀.toEmbedding
                  map_rel_iff' := fun {i j} ↦ by
                    have hadj : (maskToGraph n m).Adj (p₀ i) (p₀ j) ↔ (pathGraph 4).Adj i j :=
                      p₀.map_adj_iff
                    simp only [RelEmbedding.coe_toEmbedding, ← hadj, deleteEdges_adj,
                      Set.mem_singleton_iff]
                    refine ⟨And.left, fun h ↦ ⟨h, fun hsym ↦ hmem ?_⟩⟩
                    have hp_xy : min (p₀ i).1 (p₀ j).1 = min u.1 v.1 ∧
                        max (p₀ i).1 (p₀ j).1 = max u.1 v.1 := by
                      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · rw [h1, h2]; exact ⟨rfl, rfl⟩
                      · rw [h1, h2, min_comm, max_comm]; exact ⟨rfl, rfl⟩
                    rw [← hp_xy.1, ← hp_xy.2]
                    rcases lt_or_gt_of_ne h.ne with hij | hij
                    · have hij' : (p₀ i).1 ≤ (p₀ j).1 := Nat.le_of_lt hij
                      rw [min_eq_left hij', max_eq_right hij']
                      exact adj_mem_quadEdges_of_checkQuadCode hq0 hij (hp₀ i) (hp₀ j) h
                    · have hij' : (p₀ j).1 ≤ (p₀ i).1 := Nat.le_of_lt hij
                      rw [min_eq_right hij', max_eq_left hij']
                      exact adj_mem_quadEdges_of_checkQuadCode hq0 hij (hp₀ j) (hp₀ i) h.symm }
              exact (isCograph_iff.mp hdel).false hp_del

/-- Verify `∃ v, ¬ IsEdgeApexCograph ((maskToGraph n m).induce {v}ᶜ)` using a packed 51-bit code
`(v, q0, q1, q2, q3)`. -/
@[expose] def checkBadVertex4Code (n m code : ℕ) : Bool :=
  let v := code &&& 7
  let q0 := (code >>> 3) &&& 4095
  let q1 := (code >>> 15) &&& 4095
  let q2 := (code >>> 27) &&& 4095
  let q3 := (code >>> 39) &&& 4095
  v < n && checkQuadCodeAvoiding n m v q0 &&
    match quadEdges n m q0 with
    | [e1, e2, e3] =>
      checkQuadCodeAvoiding n (m ^^^ (1 <<< (e1.1 * n + e1.2))) v q1 &&
        checkQuadCodeAvoiding n (m ^^^ (1 <<< (e2.1 * n + e2.2))) v q2 &&
        checkQuadCodeAvoiding n (m ^^^ (1 <<< (e3.1 * n + e3.2))) v q3
    | _ => false

private lemma not_mem_quadEdges_of_avoiding {n m qcode v : ℕ}
    (hq : checkQuadCodeAvoiding n m v qcode = true) {e : ℕ × ℕ} (he : e ∈ quadEdges n m qcode) :
    e.1 ≠ v ∧ e.2 ≠ v := by
  dsimp only [checkQuadCodeAvoiding] at hq
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
  rcases hq with ⟨⟨⟨⟨hav, hbv⟩, hcv⟩, hdv⟩, _⟩
  rw [quadEdges, List.mem_filter] at he
  simp only [quadPairs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

theorem not_isEdgeApexCograph_induce_of_checkBadVertex4Code {n m code : ℕ}
    (h : checkBadVertex4Code n m code = true) :
    ∃ v : Fin n, ¬ IsEdgeApexCograph ((maskToGraph n m).induce {v}ᶜ) := by
  dsimp only [checkBadVertex4Code] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hvn, hq0⟩, hrest⟩
  let v : Fin n := ⟨code &&& 7, hvn⟩
  refine ⟨v, ?_⟩
  cases he : quadEdges n m ((code >>> 3) &&& 4095) with
  | nil => simp [he] at hrest
  | cons e1 t1 => cases t1 with
    | nil => simp [he] at hrest
    | cons e2 t2 => cases t2 with
      | nil => simp [he] at hrest
      | cons e3 t3 => cases t3 with
        | cons _ _ => simp [he] at hrest
        | nil =>
          simp only [he, Bool.and_eq_true] at hrest
          rcases hrest with ⟨⟨hq1, hq2⟩, hq3⟩
          have hq0' : checkQuadCode n m ((code >>> 3) &&& 4095) = true := by
            dsimp only [checkQuadCodeAvoiding] at hq0
            simp only [Bool.and_eq_true] at hq0; exact hq0.2
          have hq0_lt : ∀ p ∈ quadEdges n m ((code >>> 3) &&& 4095),
              p.1 < p.2 ∧ p.2 < n ∧ m.testBit (p.1 * n + p.2) = true := by
            intro p hp
            rw [quadEdges, List.mem_filter] at hp
            dsimp only [checkQuadCode] at hq0'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq0'
            rcases hq0' with ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hdn⟩, _⟩
            simp only [quadPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hm⟩ <;>
              exact ⟨by omega, by omega, hm⟩
          rw [isEdgeApexCograph_iff_or_exists_adj]
          rintro (hc | ⟨u, w, _, hdel⟩)
          · exact not_isCograph_induce_of_checkQuadCodeAvoiding hvn hq0 hc
          · obtain ⟨p₀, hp₀⟩ := p4Embedding_of_checkQuadCode hq0'
            by_cases hmem : (min u.1.1 w.1.1, max u.1.1 w.1.1) ∈
                quadEdges n m ((code >>> 3) &&& 4095)
            · rw [he] at hmem
              have hdel_eq : ∀ (e : ℕ × ℕ), e ∈ [e1, e2, e3] → ∀ (h1 : e.1 < n) (h2 : e.2 < n),
                  s(u.1, w.1) = s(⟨e.1, h1⟩, ⟨e.2, h2⟩) →
                  ((maskToGraph n (m ^^^ (1 <<< (e.1 * n + e.2)))).induce {v}ᶜ) =
                    ((maskToGraph n m).induce {v}ᶜ).deleteEdges {s(u, w)} := by
                intro e hemem h1 h2 hsym
                have hm := hq0_lt e (by rw [he]; simp [hemem])
                rw [maskToGraph_xor_bit (u := ⟨e.1, h1⟩) (v := ⟨e.2, h2⟩) hm.1 hm.2.2,
                  ← hsym, (maskToGraph n m).induce_deleteEdges_singleton_of_mem u.2 w.2]
              have hsym_of : ∀ (e : ℕ × ℕ) (heq : (min u.1.1 w.1.1, max u.1.1 w.1.1) = e)
                  (h1 : e.1 < n) (h2 : e.2 < n),
                  s(u.1, w.1) = s((⟨e.1, h1⟩ : Fin n), (⟨e.2, h2⟩ : Fin n)) := by
                rintro ⟨ea, eb⟩ heq h1 h2
                have h1' : min u.1.1 w.1.1 = ea := congrArg Prod.fst heq
                have h2' : max u.1.1 w.1.1 = eb := congrArg Prod.snd heq
                rcases le_total u.1.1 w.1.1 with h | h
                · exact congrArg₂ (fun x y : Fin n ↦ s(x, y))
                    (Fin.ext ((min_eq_left h).symm.trans h1'))
                    (Fin.ext ((max_eq_right h).symm.trans h2'))
                · rw [Sym2.eq_swap]
                  exact congrArg₂ (fun x y : Fin n ↦ s(x, y))
                    (Fin.ext ((min_eq_right h).symm.trans h1'))
                    (Fin.ext ((max_eq_left h).symm.trans h2'))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h1 | h2 | h3
              · have hm1 := hq0_lt e1 (by rw [he]; simp)
                rw [← hdel_eq e1 (by simp) (hm1.1.trans hm1.2.1) hm1.2.1
                  (hsym_of e1 h1 _ _)] at hdel
                exact not_isCograph_induce_of_checkQuadCodeAvoiding hvn hq1 hdel
              · have hm2 := hq0_lt e2 (by rw [he]; simp)
                rw [← hdel_eq e2 (by simp) (hm2.1.trans hm2.2.1) hm2.2.1
                  (hsym_of e2 h2 _ _)] at hdel
                exact not_isCograph_induce_of_checkQuadCodeAvoiding hvn hq2 hdel
              · have hm3 := hq0_lt e3 (by rw [he]; simp)
                rw [← hdel_eq e3 (by simp) (hm3.1.trans hm3.2.1) hm3.2.1
                  (hsym_of e3 h3 _ _)] at hdel
                exact not_isCograph_induce_of_checkQuadCodeAvoiding hvn hq3 hdel
            · have hpv : ∀ i : Fin 4, p₀ i ≠ v := fun i heq ↦ by
                dsimp only [checkQuadCodeAvoiding] at hq0
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq0
                have hv' := congrArg Fin.val heq
                rcases hp₀ i with h1 | h2 | h3 | h4 <;> simp_all [v]
              have hp_del : pathGraph 4 ↪g
                  ((maskToGraph n m).induce {v}ᶜ).deleteEdges {s(u, w)} :=
                { toFun := fun i ↦ ⟨p₀ i, hpv i⟩
                  inj' := fun i j hij ↦ p₀.injective (congrArg Subtype.val hij)
                  map_rel_iff' := fun {i j} ↦ by
                    have hadj : (maskToGraph n m).Adj (p₀ i) (p₀ j) ↔ (pathGraph 4).Adj i j :=
                      p₀.map_adj_iff
                    simp only [deleteEdges_adj, comap_adj, Function.Embedding.coe_subtype,
                      Set.mem_singleton_iff, ← hadj]
                    refine ⟨And.left, fun h ↦ ⟨h, fun hsym ↦ hmem ?_⟩⟩
                    have hsym' := congrArg (Sym2.map fun x : ({v}ᶜ : Set (Fin n)) ↦ x.1.1) hsym
                    change s((p₀ i).1, (p₀ j).1) = s(u.1.1, w.1.1) at hsym'
                    have hp_xy : min (p₀ i).1 (p₀ j).1 = min u.1.1 w.1.1 ∧
                        max (p₀ i).1 (p₀ j).1 = max u.1.1 w.1.1 := by
                      rcases Sym2.eq_iff.mp hsym' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · rw [h1, h2]; exact ⟨rfl, rfl⟩
                      · rw [h1, h2, min_comm, max_comm]; exact ⟨rfl, rfl⟩
                    rw [← hp_xy.1, ← hp_xy.2]
                    rcases lt_or_gt_of_ne h.ne with hij | hij
                    · have hij' : (p₀ i).1 ≤ (p₀ j).1 := Nat.le_of_lt hij
                      rw [min_eq_left hij', max_eq_right hij']
                      exact adj_mem_quadEdges_of_checkQuadCode hq0' hij (hp₀ i) (hp₀ j) h
                    · have hij' : (p₀ j).1 ≤ (p₀ i).1 := Nat.le_of_lt hij
                      rw [min_eq_right hij', max_eq_left hij']
                      exact adj_mem_quadEdges_of_checkQuadCode hq0' hij (hp₀ j) (hp₀ i) h.symm }
              exact (isCograph_iff.mp hdel).false hp_del

theorem not_isForbidden_of_checkBadVertex4Code {n m code : ℕ}
    (h : checkBadVertex4Code n m code = true) :
    ¬ IsForbiddenInducedSubgraph (EdgeApexClass CographClass) (maskToGraph n m) := by
  intro hforb
  obtain ⟨v, hv⟩ := not_isEdgeApexCograph_induce_of_checkBadVertex4Code h
  exact hv ((edgeApexClass_cographClass_iff _).mp
    (hforb.induce_of_ne_univ (fun heq ↦
      (heq.symm ▸ Set.mem_univ v : v ∈ ({v}ᶜ : Set (Fin n))) rfl)))

theorem not_isEdgeApexCograph_of_checkBadVertex4Code {n m code : ℕ}
    (h : checkBadVertex4Code n m code = true) :
    ¬ IsEdgeApexCograph (maskToGraph n m) := by
  intro hea
  obtain ⟨v, hv⟩ := not_isEdgeApexCograph_induce_of_checkBadVertex4Code h
  exact hv (hea.induce {v}ᶜ)

/-- Verify `IsEdgeApexCograph (maskToGraph n m)` from packed `(u, v)` (`u * 8 + v`) using
precomputed `quadsIdx n`. -/
@[expose] def checkApexEdge (n : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m uvcode : ℕ) : Bool :=
  let u := uvcode >>> 3
  let v := uvcode &&& 7
  u < v && v < n && m.testBit (u * n + v) && !fastHasP4 L (m ^^^ (1 <<< (u * n + v)))

theorem isEdgeApexCograph_of_checkApexEdge {n : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hL : L = quadsIdx n) {m uvcode : ℕ} (h : checkApexEdge n L m uvcode = true) :
    IsEdgeApexCograph (maskToGraph n m) := by
  dsimp only [checkApexEdge] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨huv, hvn⟩, hm⟩, hnp4⟩
  subst hL; rw [fastHasP4_quadsIdx] at hnp4
  let u : Fin n := ⟨uvcode >>> 3, huv.trans hvn⟩
  let v : Fin n := ⟨uvcode &&& 7, hvn⟩
  have huv' : u < v := huv
  rw [isEdgeApexCograph_iff_or_exists_adj]
  refine Or.inr ⟨u, v, (maskToGraph_adj n m u v).mpr ⟨huv'.ne, by
    simpa [pairIdx_of_lt huv'] using hm⟩, ?_⟩
  rw [← maskToGraph_xor_bit huv' hm]
  exact (hasP4Mask_eq_false_iff_maskToGraph n _).mp hnp4

/-- Verify `Nonempty (maskToGraph n m₁ ≃g maskToGraph n m₂)` from a packed permutation code
`pcode` (`σ(i) = (pcode >>> (3 * i)) &&& 7`). -/
@[expose] def checkPermCode (n m₁ m₂ pcode : ℕ) : Bool :=
  let f : Fin n → ℕ := fun i ↦ (pcode >>> (3 * i.1)) &&& 7
  (List.finRange n).all (fun i ↦ f i < n) &&
    ((List.finRange n).map f).Nodup &&
    (edgePairs n).all fun p ↦
      m₁.testBit (p.1.1 * n + p.2.1) == m₂.testBit (pairIdx n (f p.1) (f p.2))

theorem iso_of_checkPermCode {n m₁ m₂ pcode : ℕ} (h : checkPermCode n m₁ m₂ pcode = true) :
    Nonempty (maskToGraph n m₁ ≃g maskToGraph n m₂) := by
  dsimp only [checkPermCode] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hbound, hnod⟩, hedge⟩
  let f : Fin n → Fin n := fun i ↦ ⟨(pcode >>> (3 * i.1)) &&& 7, hbound i⟩
  have hpw : (List.finRange n).Pairwise fun i j : Fin n ↦
      ((pcode >>> (3 * i.1)) &&& 7) ≠ ((pcode >>> (3 * j.1)) &&& 7) :=
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnod)
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hval : ((pcode >>> (3 * i.1)) &&& 7) = ((pcode >>> (3 * j.1)) &&& 7) :=
      congrArg Fin.val hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · have hne := (List.pairwise_iff_getElem.mp hpw) i.1 j.1 (by simp) (by simp) hlt
      simp only [List.getElem_finRange] at hne
      exact (hne hval).elim
    · rfl
    · have hne := (List.pairwise_iff_getElem.mp hpw) j.1 i.1 (by simp) (by simp) hlt
      simp only [List.getElem_finRange] at hne
      exact (hne hval.symm).elim
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  have hlt : ∀ {i j : Fin n}, i < j →
      ((maskToGraph n m₁).Adj i j ↔ (maskToGraph n m₂).Adj (f i) (f j)) := fun {i j} hij ↦ by
    have hne : f i ≠ f j := fun heq ↦ hij.ne (hinj heq)
    have hp := hedge (i, j) (by
      change (i, j) ∈ (List.finRange n).flatMap
        fun a ↦ ((List.finRange n).filter (a < ·)).map (a, ·)
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨i, j, hij, rfl⟩)
    simp only [maskToGraph_adj, hij.ne, hne, ne_eq, not_false_eq_true, true_and, pairIdx_of_lt hij]
    exact Bool.eq_iff_iff.mp hp
  refine ⟨⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hlt hij).symm
  · exact ⟨fun h ↦ ((maskToGraph n m₂).loopless.irrefl _ h).elim,
      fun h ↦ ((maskToGraph n m₁).loopless.irrefl _ h).elim⟩
  · rw [(maskToGraph n m₁).adj_comm, (maskToGraph n m₂).adj_comm]
    exact (hlt hij).symm

/-- Precomputed bitmask representation `2114` of `pathGraph 4`. -/
lemma pathGraph_four_eq_maskToGraph : pathGraph 4 = maskToGraph 4 2114 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Restricting a `Fin n` graph to `Fin (k + 1)` and dropping vertex `k` equals restricting directly
to `Fin k`. -/
lemma truncGraph_comap_castLE {k n : ℕ} (hkn : k + 1 ≤ n) (G : SimpleGraph (Fin n)) :
    truncGraph k (G.comap (Fin.castLE hkn)) = G.comap (Fin.castLE (Nat.le_of_succ_le hkn)) :=
  rfl

end CertCheckers

end Papers.arxiv_2403_09456
