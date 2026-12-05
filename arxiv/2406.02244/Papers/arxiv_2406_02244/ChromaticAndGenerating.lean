module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnit Biswas, Irfan Habib, R. Venkatesh,
   "On the characterization of chordal graphs using Horn hypergeometric series",
   arXiv:2406.02244v2, https://arxiv.org/abs/2406.02244, DOI:
   https://doi.org/10.1007/s40993-024-00612-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02244.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Generalized Chromatic Polynomials and Independence Power Series

Formalization of the chromatic polynomial and generating-function identities in
Biswas–Habib–Venkatesh (`arXiv:2406.02244v2`), proved under standard Lean axioms:

* Proposition 1: counting proper vertex multi-colorings via ordered independent-set partitions
  and polynomial interpolation of `generalizedChromaticPoly`.
* Proposition 2: expressing `generalizedChromaticPoly G m` as the ordinary chromatic polynomial
  of `cliqueBlowup G m` divided by `∏ i ∈ m.support, (m i)!`.
* Theorems 2 and 7: power-series identity for `I(G, x)^q` (matching `arXiv:2406.02244v2`),
  alternating sign identity for `I(G, -x)^q`, and a sign-convention check
  (`erratum_keyresult_sign_counterexample`).
* Hereditary pushforward identities along induced graph embeddings.
* Explicit multivariate and univariate independence series and linear recurrences for path
  graphs `pathGraph n` and cycle graphs `cycleGraph n`.
-/

public section

namespace Papers.arxiv_2406_02244

open scoped BigOperators
open SimpleGraph

/-! ### Auxiliary Combinatorial Helpers -/

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {A B : Finset α}
    {m n : ℕ} (hA : A.card = m) (hB : B.card = n) (hAB : A = B) (r : Fin m) :
    (A.orderIsoOfFin hA r).1 =
      (B.orderIsoOfFin hB (Fin.cast (by subst hAB; rw [← hA, hB]) r)).1 := by
  subst hAB; subst hA; cases hB; rfl

private def usedColors {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ} {q : ℕ}
    (τ : MultiColoring G m q) : Finset (Fin q) :=
  m.support.biUnion τ.color

private lemma mem_usedColors_iff {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ} {q : ℕ}
    (τ : MultiColoring G m q) (c : Fin q) :
    c ∈ usedColors τ ↔ ∃ i ∈ m.support, c ∈ τ.color i := by
  simp [usedColors]

private lemma card_usedColors_le_degree {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ} {q : ℕ}
    (τ : MultiColoring G m q) :
    (usedColors τ).card ≤ m.degree := by
  calc (usedColors τ).card
      ≤ ∑ i ∈ m.support, (τ.color i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ m.support, m i := Finset.sum_congr rfl fun i _ => τ.card_eq i
    _ = m.degree := rfl

private lemma mem_support_of_mem_color {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ} {q : ℕ}
    (τ : MultiColoring G m q) {i : I} {c : Fin q} (hc : c ∈ τ.color i) :
    i ∈ m.support := by
  rw [Finsupp.mem_support_iff]
  have hpos : 0 < (τ.color i).card := Finset.card_pos.mpr ⟨c, hc⟩
  rw [τ.card_eq i] at hpos; omega

private lemma color_eq_empty_of_notMem_support {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ}
    {q : ℕ} (τ : MultiColoring G m q) {i : I} (hi : i ∉ m.support) :
    τ.color i = ∅ := by
  rw [← Finset.card_eq_zero, τ.card_eq i]
  exact Finsupp.notMem_support_iff.mp hi

private noncomputable def multiColoringToSigma {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ)
    (q : ℕ) (τ : MultiColoring G m q) :
    Σ k : Fin (m.degree + 1),
      {C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1 := by
  classical
  let C := usedColors τ
  let e : Fin C.card ≃o C := C.orderIsoOfFin rfl
  refine ⟨⟨C.card, Nat.lt_succ_of_le (card_usedColors_le_degree τ)⟩, ⟨C, rfl⟩, ?_⟩
  exact
    { parts := fun r => m.support.filter (fun i => (e r).1 ∈ τ.color i)
      nonempty := fun r => by
        obtain ⟨i, hi, hci⟩ := (mem_usedColors_iff τ (e r).1).mp (e r).2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
      isIndep := fun r i hi j hj _ hadj =>
        Finset.disjoint_left.mp (τ.disjoint_of_adj hadj)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      count_eq := fun i => by
        have heq : {r : Fin C.card // i ∈ m.support.filter (fun j => (e r).1 ∈ τ.color j)} ≃
            {c : Fin q // c ∈ τ.color i} :=
          { toFun := fun r => ⟨(e r.1).1, (Finset.mem_filter.mp r.2).2⟩
            invFun := fun c =>
              have hi : i ∈ m.support := mem_support_of_mem_color τ c.2
              have hc : c.1 ∈ C := (mem_usedColors_iff τ c.1).mpr ⟨i, hi, c.2⟩
              ⟨e.symm ⟨c.1, hc⟩, Finset.mem_filter.mpr ⟨hi, by simp [c.2]⟩⟩
            left_inv := fun r => by ext; exact congrArg Fin.val (e.symm_apply_apply r.1)
            right_inv := fun c => by ext; simp }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, τ.card_eq i] }

private noncomputable def sigmaToMultiColoring {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ)
    (q : ℕ) (x : Σ k : Fin (m.degree + 1),
      {C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1) :
    MultiColoring G m q := by
  classical
  rcases x with ⟨k, ⟨C, hC⟩, P⟩
  let e : Fin k.1 ≃o C := C.orderIsoOfFin hC
  exact
    { color := fun i =>
        (Finset.univ.filter (fun r : Fin k.1 => i ∈ P.parts r)).image (fun r => (e r).1)
      card_eq := fun i => by
        have hinj : Function.Injective (fun r : Fin k.1 => (e r).1) :=
          Subtype.val_injective.comp e.injective
        rw [Finset.card_image_of_injective _ hinj, ← Fintype.card_subtype,
          ← Nat.card_eq_fintype_card]
        exact P.count_eq i
      disjoint_of_adj := fun i j hij => by
        rw [Finset.disjoint_left]
        intro c hci hcj
        rcases Finset.mem_image.mp hci with ⟨r₁, hr₁, hcr₁⟩
        rcases Finset.mem_image.mp hcj with ⟨r₂, hr₂, hcr₂⟩
        have hr : r₁ = r₂ := e.injective (Subtype.ext (hcr₁.trans hcr₂.symm))
        subst hr
        exact P.isIndep r₁ (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2 hij.ne hij }

private lemma usedColors_sigmaToMultiColoring {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ)
    (q : ℕ) (x : Σ k : Fin (m.degree + 1),
      {C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1) :
    usedColors (sigmaToMultiColoring G m q x) = x.2.1.1 := by
  classical
  rcases x with ⟨k, ⟨C, hC⟩, P⟩
  ext c
  rw [mem_usedColors_iff]
  constructor
  · rintro ⟨i, _, hc⟩
    simp only [sigmaToMultiColoring, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hc
    rcases hc with ⟨r, _, rfl⟩
    exact (C.orderIsoOfFin hC r).2
  · intro hc
    let e : Fin k.1 ≃o C := C.orderIsoOfFin hC
    let r : Fin k.1 := e.symm ⟨c, hc⟩
    obtain ⟨i, hi⟩ := P.nonempty r
    refine ⟨i, P.parts_subset_support r hi, ?_⟩
    simp only [sigmaToMultiColoring, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨r, hi, by simp [r, e]⟩

private noncomputable def multiColoringEquivSigma {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ)
    (q : ℕ) :
    MultiColoring G m q ≃
      Σ k : Fin (m.degree + 1),
        {C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1 where
  toFun := multiColoringToSigma G m q
  invFun := sigmaToMultiColoring G m q
  left_inv τ := by
    classical
    ext i c
    simp only [sigmaToMultiColoring, multiColoringToSigma, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨r, ⟨_, _, hci⟩, rfl⟩
      exact hci
    · intro hci
      have hi : i ∈ m.support := mem_support_of_mem_color τ hci
      have hc : c ∈ usedColors τ := (mem_usedColors_iff τ c).mpr ⟨i, hi, hci⟩
      let e := (usedColors τ).orderIsoOfFin rfl
      refine ⟨e.symm ⟨c, hc⟩, ⟨Finset.mem_univ _, hi, ?_⟩, ?_⟩
      · change (e (e.symm ⟨c, hc⟩)).1 ∈ τ.color i
        rwa [OrderIso.apply_symm_apply]
      · change (e (e.symm ⟨c, hc⟩)).1 = c
        rw [OrderIso.apply_symm_apply]
  right_inv x := by
    classical
    rcases x with ⟨⟨k, hk⟩, ⟨C, hC⟩, P⟩
    dsimp only at hC P
    subst hC
    let τ := sigmaToMultiColoring G m q ⟨⟨C.card, hk⟩, ⟨C, rfl⟩, P⟩
    have hU : usedColors τ = C :=
      usedColors_sigmaToMultiColoring G m q ⟨⟨C.card, hk⟩, ⟨C, rfl⟩, P⟩
    refine Sigma.ext (Fin.ext (by change (usedColors τ).card = C.card; rw [hU])) ?_
    have hpair : ∀ (A : Finset (Fin q)) (hA : A = C) (Q : IndepPartition G m A.card),
        (∀ r : Fin A.card, Q.parts r = P.parts (Fin.cast (congrArg Finset.card hA) r)) →
        HEq ((⟨A, rfl⟩, Q) :
            {D : Finset (Fin q) // D.card = A.card} × IndepPartition G m A.card)
          ((⟨C, rfl⟩, P) :
            {D : Finset (Fin q) // D.card = C.card} × IndepPartition G m C.card) := by
      intro A hA Q hQ
      subst hA
      refine heq_of_eq (Prod.ext rfl ?_)
      ext r i
      simpa using Finset.ext_iff.mp (hQ r) i
    refine hpair (usedColors τ) hU _ fun r => ?_
    ext i
    have hmem : ∀ c : Fin q, c ∈ τ.color i ↔
        ∃ s : Fin C.card, i ∈ P.parts s ∧ (C.orderIsoOfFin rfl s).1 = c := by
      intro c
      simp [τ, sigmaToMultiColoring]
    change i ∈ m.support.filter (fun j => ((usedColors τ).orderIsoOfFin rfl r).1 ∈ τ.color j) ↔ _
    rw [Finset.mem_filter, hmem]
    constructor
    · rintro ⟨_, s, hs, heq⟩
      have hval := orderIsoOfFin_val_congr rfl rfl hU r
      have hsr : s = Fin.cast (congrArg Finset.card hU) r :=
        (C.orderIsoOfFin rfl).injective (Subtype.ext (heq.trans hval))
      exact hsr ▸ hs
    · intro hi
      refine ⟨P.parts_subset_support _ hi, Fin.cast (congrArg Finset.card hU) r, hi, ?_⟩
      exact (orderIsoOfFin_val_congr rfl rfl hU r).symm

/-! ### Proposition 1: Counting Multi-Colorings and Polynomial Interpolation -/

/-- The number of proper vertex multi-colorings of `G` with multiplicity `m` using at most `q`
colors equals `∑ k ∈ Finset.range (m.degree + 1), |IndepPartition G m k| * q.choose k`. -/
theorem card_multiColoring_eq_sum_indepPartition {I : Type*} (G : SimpleGraph I)
    (m : I →₀ ℕ) (q : ℕ) :
    Nat.card (MultiColoring G m q) =
      ∑ k ∈ Finset.range (m.degree + 1),
        Nat.card (IndepPartition G m k) * q.choose k := by
  classical
  let _ : ∀ k : Fin (m.degree + 1),
      Fintype ({C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1) := fun _ =>
    Fintype.ofFinite _
  rw [Nat.card_congr (multiColoringEquivSigma G m q), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hsum :
      (∑ k : Fin (m.degree + 1),
        Fintype.card ({C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1)) =
      ∑ k : Fin (m.degree + 1),
        Nat.card ({C : Finset (Fin q) // C.card = k.1} × IndepPartition G m k.1) :=
    Finset.sum_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun k => Nat.card ({C : Finset (Fin q) // C.card = k} × IndepPartition G m k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_prod, mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun C : Finset (Fin q) => C.card = k) =
      (Finset.univ : Finset (Fin q)).powersetCard k := by
    ext C; simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Evaluation of `generalizedChromaticPoly G m` at any natural number `q` equals the number of
proper vertex multi-colorings of `G` associated to `m` using at most `q` colors. -/
theorem eval_generalizedChromaticPoly_natCast {I : Type*} (G : SimpleGraph I)
    (m : I →₀ ℕ) (q : ℕ) :
    (generalizedChromaticPoly G m).eval (q : ℚ) = (Nat.card (MultiColoring G m q) : ℚ) := by
  rw [generalizedChromaticPoly_def, card_multiColoring_eq_sum_indepPartition, Nat.cast_sum]
  change Polynomial.evalRingHom (q : ℚ) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (Polynomial.C (Nat.card (IndepPartition G m k) : ℚ) * polyChoose k).eval (q : ℚ) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_polyChoose_natCast, Nat.cast_mul]

/-- A rational polynomial that agrees with the multi-coloring count for all sufficiently large
natural numbers `q` equals `generalizedChromaticPoly G m`. -/
theorem eq_generalizedChromaticPoly_of_eventually_eval_natCast {I : Type*} {G : SimpleGraph I}
    {m : I →₀ ℕ} {P : Polynomial ℚ}
    (h : ∃ N : ℕ, ∀ q : ℕ, N ≤ q → P.eval (q : ℚ) = (Nat.card (MultiColoring G m q) : ℚ)) :
    P = generalizedChromaticPoly G m := by
  rcases h with ⟨N, hN⟩
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : ((fun q : ℕ => (q : ℚ)) '' Set.Ici N).Infinite :=
    (Set.Ici_infinite N).image (Nat.cast_injective.injOn)
  refine hinf.mono ?_
  rintro x ⟨q, hq, rfl⟩
  change (P - generalizedChromaticPoly G m).IsRoot (q : ℚ)
  simp [Polynomial.IsRoot.def, eval_generalizedChromaticPoly_natCast, hN q hq]

/-- A rational polynomial that agrees with the multi-coloring count for all natural numbers `q`
equals `generalizedChromaticPoly G m`. -/
theorem eq_generalizedChromaticPoly_of_eval_natCast {I : Type*} {G : SimpleGraph I}
    {m : I →₀ ℕ} {P : Polynomial ℚ}
    (h : ∀ q : ℕ, P.eval (q : ℚ) = (Nat.card (MultiColoring G m q) : ℚ)) :
    P = generalizedChromaticPoly G m :=
  eq_generalizedChromaticPoly_of_eventually_eval_natCast ⟨0, fun q _ => h q⟩

/-! ### Proposition 2: Connection to the Clique Blowup Chromatic Polynomial -/

private noncomputable def cliqueBlowupColoringEquiv {I : Type*} (G : SimpleGraph I)
    (m : I →₀ ℕ) (q : ℕ) :
    (cliqueBlowup G m).Coloring (Fin q) ≃
      MultiColoring G m q × (∀ i : m.support, Equiv.Perm (Fin (m i.1))) := by
  classical
  have hinj_of_col : ∀ (c : (cliqueBlowup G m).Coloring (Fin q)) (i : m.support),
      Function.Injective (fun r : Fin (m i.1) => c ⟨i, r⟩) := by
    intro c i r₁ r₂ hEq
    by_contra hne
    have hadj : (cliqueBlowup G m).Adj ⟨i, r₁⟩ ⟨i, r₂⟩ :=
      cliqueBlowup_adj.mpr (Or.inl ⟨rfl, fun h => hne (Fin.ext h)⟩)
    exact c.valid hadj hEq
  let toMulti : (cliqueBlowup G m).Coloring (Fin q) → MultiColoring G m q := fun c =>
    { color := fun i =>
        if hi : i ∈ m.support then
          Finset.univ.image (fun r : Fin (m i) => c ⟨⟨i, hi⟩, r⟩)
        else ∅
      card_eq := fun i => by
        split_ifs with hi
        · rw [Finset.card_image_of_injective _ (hinj_of_col c ⟨i, hi⟩), Finset.card_univ,
            Fintype.card_fin]
        · rw [Finset.card_empty]
          exact (Finsupp.notMem_support_iff.mp hi).symm
      disjoint_of_adj := fun i j hij => by
        split_ifs with hi hj
        · rw [Finset.disjoint_left]
          intro x hxi hxj
          rcases Finset.mem_image.mp hxi with ⟨r, _, rfl⟩
          rcases Finset.mem_image.mp hxj with ⟨s, _, hcs⟩
          exact c.valid (cliqueBlowup_adj.mpr (Or.inr hij)) hcs.symm
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _ }
  let toPerm : ∀ (c : (cliqueBlowup G m).Coloring (Fin q)) (i : m.support),
      Equiv.Perm (Fin (m i.1)) := fun c i =>
    let τ := toMulti c
    let e := (τ.color i.1).orderIsoOfFin (τ.card_eq i.1)
    let f : Fin (m i.1) → Fin (m i.1) := fun r =>
      e.symm ⟨c ⟨i, r⟩, by
        change c ⟨i, r⟩ ∈ if hi : i.1 ∈ m.support then _ else ∅
        split_ifs with hi
        · exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        · exact (hi i.2).elim⟩
    have hf : Function.Injective f := by
      intro r₁ r₂ h
      have h1 := congrArg (fun x => (e x).1) h
      simp only [f, OrderIso.apply_symm_apply] at h1
      exact hinj_of_col c i h1
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let fromPair : MultiColoring G m q × (∀ i : m.support, Equiv.Perm (Fin (m i.1))) →
      (cliqueBlowup G m).Coloring (Fin q) := fun ⟨τ, σ⟩ =>
    SimpleGraph.Coloring.mk
      (fun x => ((τ.color x.1.1).orderIsoOfFin (τ.card_eq x.1.1) (σ x.1 x.2)).1)
      (by
        intro x y hxy hEq
        rcases cliqueBlowup_adj.mp hxy with ⟨h1, h2⟩ | hadj
        · rcases x with ⟨i, r⟩; rcases y with ⟨j, s⟩
          dsimp only at h1 h2 hEq; subst h1
          have hσ := ((τ.color i.1).orderIsoOfFin (τ.card_eq i.1)).injective (Subtype.ext hEq)
          exact h2 (congrArg Fin.val ((σ i).injective hσ))
        · have hx := ((τ.color x.1.1).orderIsoOfFin (τ.card_eq x.1.1) (σ x.1 x.2)).2
          have hy := ((τ.color y.1.1).orderIsoOfFin (τ.card_eq y.1.1) (σ y.1 y.2)).2
          rw [hEq] at hx
          exact Finset.disjoint_left.mp (τ.disjoint_of_adj hadj) hx hy)
  refine
    { toFun := fun c => (toMulti c, toPerm c)
      invFun := fromPair
      left_inv := fun c => by
        refine DFunLike.ext _ _ fun ⟨i, r⟩ => ?_
        let e := ((toMulti c).color i.1).orderIsoOfFin ((toMulti c).card_eq i.1)
        change (e (e.symm ⟨c ⟨i, r⟩, _⟩)).1 = c ⟨i, r⟩
        rw [OrderIso.apply_symm_apply]
      right_inv := fun ⟨τ, σ⟩ => by
        have hτ : toMulti (fromPair (τ, σ)) = τ := by
          ext i x
          change x ∈ (if hi : i ∈ m.support then _ else ∅) ↔ x ∈ τ.color i
          split_ifs with hi
          · rw [Finset.mem_image]
            constructor
            · rintro ⟨r, _, rfl⟩
              exact ((τ.color i).orderIsoOfFin (τ.card_eq i) (σ ⟨i, hi⟩ r)).2
            · intro hx
              let e := (τ.color i).orderIsoOfFin (τ.card_eq i)
              refine ⟨(σ ⟨i, hi⟩).symm (e.symm ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
              change (e ((σ ⟨i, hi⟩) ((σ ⟨i, hi⟩).symm (e.symm ⟨x, hx⟩)))).1 = x
              rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
          · rw [color_eq_empty_of_notMem_support τ hi]
        refine Prod.ext hτ ?_
        funext i
        ext r
        have hval := orderIsoOfFin_val_congr
          ((toMulti (fromPair (τ, σ))).card_eq i.1) (τ.card_eq i.1)
          (congrArg (fun τ' => τ'.color i.1) hτ) (toPerm (fromPair (τ, σ)) i r)
        have h1 : (((toMulti (fromPair (τ, σ))).color i.1).orderIsoOfFin
            ((toMulti (fromPair (τ, σ))).card_eq i.1) (toPerm (fromPair (τ, σ)) i r)).1 =
            ((τ.color i.1).orderIsoOfFin (τ.card_eq i.1) (σ i r)).1 := by
          let e' := ((toMulti (fromPair (τ, σ))).color i.1).orderIsoOfFin
            ((toMulti (fromPair (τ, σ))).card_eq i.1)
          change (e' (e'.symm ⟨fromPair (τ, σ) ⟨i, r⟩, _⟩)).1 = _
          rw [OrderIso.apply_symm_apply]
          rfl
        rw [h1] at hval
        have h2 := ((τ.color i.1).orderIsoOfFin (τ.card_eq i.1)).injective (Subtype.ext hval)
        simpa using congrArg Fin.val h2.symm }

/-- The number of proper `q`-colorings of the clique blowup `cliqueBlowup G m` equals
`(∏ i ∈ m.support, (m i)!) * |MultiColoring G m q|`. -/
theorem card_cliqueBlowup_coloring_eq {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) (q : ℕ) :
    Nat.card ((cliqueBlowup G m).Coloring (Fin q)) =
      (∏ i ∈ m.support, (m i).factorial) * Nat.card (MultiColoring G m q) := by
  classical
  rw [Nat.card_congr (cliqueBlowupColoringEquiv G m q), Nat.card_prod, mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin]
  exact Finset.prod_coe_sort m.support (fun i => (m i).factorial)

/-- The generalized chromatic polynomial of `G` associated to `m` equals the ordinary chromatic
polynomial of `cliqueBlowup G m` divided by `∏ i ∈ m.support, (m i)!`. -/
theorem generalizedChromaticPoly_eq_chromaticPolynomial_cliqueBlowup {I : Type*}
    (G : SimpleGraph I) (m : I →₀ ℕ) :
    generalizedChromaticPoly G m =
      ((∏ i ∈ m.support, ((m i).factorial : ℚ))⁻¹) •
        ((cliqueBlowup G m).chromaticPolynomial.map (Int.castRingHom ℚ)) := by
  symm
  apply eq_generalizedChromaticPoly_of_eval_natCast
  intro q
  rw [Polynomial.eval_smul, smul_eq_mul]
  have heval : ((cliqueBlowup G m).chromaticPolynomial.map (Int.castRingHom ℚ)).eval (q : ℚ) =
      (((cliqueBlowup G m).chromaticPolynomial.eval (q : ℤ) : ℤ) : ℚ) := by
    rw [← Polynomial.eval₂_eq_eval_map]
    simp
  rw [heval, SimpleGraph.eval_chromaticPolynomial_natCast_eq_natCard,
    card_cliqueBlowup_coloring_eq]
  push_cast
  have hne : (∏ i ∈ m.support, ((m i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i))
  exact inv_mul_cancel_left₀ hne _

/-! ### Theorems 2 and 5: Multivariate Independence Series Powers -/

private noncomputable def indFinsupp {I : Type*} (S : Finset I) : I →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma indFinsupp_apply {I : Type*} [DecidableEq I] (S : Finset I) (i : I) :
    indFinsupp S i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [indFinsupp]
  | insert a s ha ih =>
    rw [indFinsupp, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply]
    change (if a = i then 1 else 0) + indFinsupp s i = if i ∈ insert a s then 1 else 0
    rw [ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · have hai : a ≠ i := fun h => hia h.symm
      simp [hia, hai]

private lemma support_indFinsupp {I : Type*} (S : Finset I) :
    (indFinsupp S).support = S := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, indFinsupp_apply]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma indFinsupp_le_iff {I : Type*} (S : Finset I) (m : I →₀ ℕ) :
    indFinsupp S ≤ m ↔ S ⊆ m.support := by
  classical
  constructor
  · intro h i hi
    have h1 := h i
    rw [indFinsupp_apply, ite_eq_left_iff.mpr fun hc => (hc hi).elim] at h1
    rw [Finsupp.mem_support_iff]; omega
  · intro h i
    rw [indFinsupp_apply]
    split_ifs with hi
    · have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp (h hi)
      omega
    · exact Nat.zero_le _

private lemma indFinsupp_support_eq {I : Type*} {n : I →₀ ℕ} (hn : ∀ i, n i ≤ 1) :
    indFinsupp n.support = n := by
  classical
  ext i
  rw [indFinsupp_apply]
  have hle := hn i
  split_ifs with hi
  · have hne : n i ≠ 0 := Finsupp.mem_support_iff.mp hi
    omega
  · exact (Finsupp.notMem_support_iff.mp hi).symm

private lemma indFinsupp_le_one {I : Type*} (S : Finset I) (i : I) :
    indFinsupp S i ≤ 1 := by
  classical
  rw [indFinsupp_apply]
  split_ifs <;> omega

private lemma indFinsupp_ne_zero_of_nonempty {I : Type*} {S : Finset I} (hS : S.Nonempty) :
    indFinsupp S ≠ 0 := by
  rw [← Finsupp.support_nonempty_iff, support_indFinsupp]
  exact hS

private lemma degree_add_eq {I : Type*} (a b : I →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  change (a + b).sum (fun _ n => n) = a.sum (fun _ n => n) + b.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma degree_eq_card_support_of_le_one {I : Type*} {m : I →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m.degree = m.support.card := by
  change ∑ i ∈ m.support, m i = m.support.card
  rw [show m.support.card = ∑ _i ∈ m.support, 1 by simp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hle := hm i
  omega

private lemma coeff_mvIndepSeries_sub_one {I : Type*} (F : Type*) [CommRing F]
    (G : SimpleGraph I) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeries F G - 1) =
      @ite F (m ≠ 0 ∧ (∀ i, m i ≤ 1) ∧ G.IsIndepSet (m.support : Set I))
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [map_sub, coeff_mvIndepSeries, MvPowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst hm; simp [SimpleGraph.isIndepSet_iff]
  · simp [hm]

private lemma coeff_mvIndepSeriesAlt_sub_one {I : Type*} (F : Type*) [CommRing F]
    (G : SimpleGraph I) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeriesAlt F G - 1) =
      (-1 : F) ^ m.degree * MvPowerSeries.coeff m (mvIndepSeries F G - 1) := by
  classical
  rw [map_sub, coeff_mvIndepSeriesAlt, MvPowerSeries.coeff_one, coeff_mvIndepSeries_sub_one]
  by_cases hm : m = 0
  · subst hm; simp [SimpleGraph.isIndepSet_iff]
  · simp only [hm, ite_false, sub_zero]
    split_ifs with h1 h2 h2
    · rw [degree_eq_card_support_of_le_one h1.1, mul_one]
    · exact (h2 ⟨hm, h1⟩).elim
    · exact (h1 h2.2).elim
    · rw [mul_zero]

private lemma coeff_pow_eq_neg_one_pow_degree_mul {I : Type*} {F : Type*} [CommRing F]
    {f g : MvPowerSeries I F}
    (h : ∀ m : I →₀ ℕ, MvPowerSeries.coeff m g = (-1 : F) ^ m.degree * MvPowerSeries.coeff m f)
    (k : ℕ) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (g ^ k) = (-1 : F) ^ m.degree * MvPowerSeries.coeff m (f ^ k) := by
  classical
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  | succ k ih =>
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih p.1, h p.2]
    have hdeg : p.1.degree + p.2.degree = m.degree := by
      have hp' : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [← hp', degree_add_eq]
    rw [← hdeg, pow_add]
    ring

private noncomputable def indepPartitionSuccEquiv {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ)
    (k : ℕ) :
    IndepPartition G m (k + 1) ≃
      Σ S : {S : Finset I // S.Nonempty ∧ G.IsIndepSet (S : Set I) ∧ S ⊆ m.support},
        IndepPartition G (m - indFinsupp S.1) k := by
  classical
  have hcount_split : ∀ (f : Fin (k + 1) → Finset I) (i : I),
      Nat.card {r : Fin (k + 1) // i ∈ f r} =
        Nat.card {r : Fin k // i ∈ f r.castSucc} + if i ∈ f (Fin.last k) then 1 else 0 := by
    intro f i
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    simp only [Finset.card_filter, Fin.sum_univ_castSucc]
  refine
    { toFun := fun P =>
        ⟨⟨P.parts (Fin.last k), P.nonempty _, P.isIndep _, P.parts_subset_support _⟩,
          { parts := fun r => P.parts r.castSucc
            nonempty := fun r => P.nonempty r.castSucc
            isIndep := fun r => P.isIndep r.castSucc
            count_eq := fun i => by
              have h1 := hcount_split P.parts i
              rw [P.count_eq i] at h1
              rw [Finsupp.tsub_apply, indFinsupp_apply]
              dsimp only
              omega }⟩
      invFun := fun ⟨⟨S, hSne, hSind, hSsub⟩, Q⟩ =>
        { parts := Fin.snoc Q.parts S
          nonempty := fun r => Fin.lastCases (by simpa using hSne)
            (fun j => by simpa using Q.nonempty j) r
          isIndep := fun r => Fin.lastCases (by simpa using hSind)
            (fun j => by simpa using Q.isIndep j) r
          count_eq := fun i => by
            rw [hcount_split]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [Q.count_eq i, Finsupp.tsub_apply, indFinsupp_apply]
            split_ifs with hi
            · have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp (hSsub hi)
              omega
            · omega }
      left_inv := fun P => by
        ext r i
        refine Fin.lastCases ?_ ?_ r <;> simp
      right_inv := fun ⟨⟨S, hSne, hSind, hSsub⟩, Q⟩ => by
        have hheq : ∀ (T : Finset I) (hT : T = S) (R : IndepPartition G (m - indFinsupp T) k),
            (∀ r, R.parts r = Q.parts r) → HEq R Q := by
          intro T hT R hR
          subst hT
          refine heq_of_eq ?_
          ext r i
          exact Finset.ext_iff.mp (hR r) i
        dsimp only
        refine Sigma.ext (Subtype.ext (by simp)) ?_
        dsimp only
        exact hheq _ (by simp) _ fun r => by simp }

/-- The coefficient of `x^m` in `(I(G, x) - 1)^k` equals `|IndepPartition G m k|`. -/
theorem coeff_mvIndepSeries_sub_one_pow {I : Type*} (F : Type*) [CommRing F]
    (G : SimpleGraph I) (k : ℕ) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m ((mvIndepSeries F G - 1) ^ k) =
      (Nat.card (IndepPartition G m k) : F) := by
  classical
  induction k generalizing m with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      have huniq : Unique (IndepPartition G 0 0) :=
        { default :=
            { parts := Fin.elim0
              nonempty := fun r => r.elim0
              isIndep := fun r => r.elim0
              count_eq := fun i => by simp }
          uniq := fun P => by ext r; exact r.elim0 }
      simp
    · have hempty : IsEmpty (IndepPartition G m 0) :=
        ⟨fun P => hm (Finsupp.ext fun i => by simpa using (P.count_eq i).symm)⟩
      simp [hm]
  | succ k ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    let cond : (I →₀ ℕ) × (I →₀ ℕ) → Prop :=
      fun p => p.2 ≠ 0 ∧ (∀ i, p.2 i ≤ 1) ∧ G.IsIndepSet (p.2.support : Set I)
    let valid : Finset (Finset I) :=
      m.support.powerset.filter (fun S => S.Nonempty ∧ G.IsIndepSet (S : Set I))
    have hsplit :
        ∑ p ∈ Finset.antidiagonal m,
          MvPowerSeries.coeff p.1 ((mvIndepSeries F G - 1) ^ k) *
            MvPowerSeries.coeff p.2 (mvIndepSeries F G - 1) =
        ∑ p ∈ (Finset.antidiagonal m).filter cond,
          MvPowerSeries.coeff p.1 ((mvIndepSeries F G - 1) ^ k) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal m) cond]
      have hzero :
          ∑ p ∈ (Finset.antidiagonal m).filter (fun p => ¬ cond p),
            MvPowerSeries.coeff p.1 ((mvIndepSeries F G - 1) ^ k) *
              MvPowerSeries.coeff p.2 (mvIndepSeries F G - 1) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnc : ¬ cond p := (Finset.mem_filter.mp hp).2
        rw [coeff_mvIndepSeries_sub_one]
        split_ifs with h
        · exact (hnc h).elim
        · exact mul_zero _
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hc : cond p := (Finset.mem_filter.mp hp).2
      rw [coeff_mvIndepSeries_sub_one]
      split_ifs with h
      · exact mul_one _
      · exact (h hc).elim
    have hbij :
        ∑ p ∈ (Finset.antidiagonal m).filter cond,
          MvPowerSeries.coeff p.1 ((mvIndepSeries F G - 1) ^ k) =
        ∑ S ∈ valid, (Nat.card (IndepPartition G (m - indFinsupp S) k) : F) := by
      refine Finset.sum_nbij' (fun p => p.2.support) (fun S => (m - indFinsupp S, indFinsupp S))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hanti, hp2ne, _, hp2ind⟩
        have hsub : p.2.support ⊆ m.support := by
          intro i hi
          have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hanti
          rw [Finsupp.mem_support_iff] at hi ⊢
          rw [← hadd, Finsupp.add_apply]; omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hsub, Finsupp.support_nonempty_iff.mpr hp2ne, hp2ind⟩
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSsub, hSne, hSind⟩
        have hle : indFinsupp S ≤ m := (indFinsupp_le_iff S m).mpr (Finset.mem_powerset.mp hSsub)
        refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le hle), ?_⟩
        refine ⟨indFinsupp_ne_zero_of_nonempty hSne, indFinsupp_le_one S, ?_⟩
        rwa [support_indFinsupp]
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hanti, _, hp2le, _⟩
        have hp2 : indFinsupp p.2.support = p.2 := indFinsupp_support_eq hp2le
        have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hanti
        refine Prod.ext ?_ hp2
        rw [hp2, ← hadd, add_tsub_cancel_right]
      · intro S _; exact support_indFinsupp S
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hanti, _, hp2le, _⟩
        have hp2 : indFinsupp p.2.support = p.2 := indFinsupp_support_eq hp2le
        have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hanti
        have hp1 : m - indFinsupp p.2.support = p.1 := by
          rw [hp2, ← hadd, add_tsub_cancel_right]
        rw [hp1, ih p.1]
    rw [hsplit, hbij]
    have hcard :
        Nat.card (IndepPartition G m (k + 1)) =
          ∑ S ∈ valid, Nat.card (IndepPartition G (m - indFinsupp S) k) := by
      let eTotal : IndepPartition G m (k + 1) ≃
          Σ S : valid, IndepPartition G (m - indFinsupp S.1) k :=
        (indepPartitionSuccEquiv G m k).trans
          { toFun := fun ⟨S, Q⟩ =>
              ⟨⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr S.2.2.2, S.2.1, S.2.2.1⟩⟩, Q⟩
            invFun := fun ⟨S, Q⟩ =>
              let h := Finset.mem_filter.mp S.2
              ⟨⟨S.1, h.2.1, h.2.2, Finset.mem_powerset.mp h.1⟩, Q⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      let _ : ∀ S : valid, Fintype (IndepPartition G (m - indFinsupp S.1) k) := fun _ =>
        Fintype.ofFinite _
      rw [Nat.card_congr eTotal, Nat.card_eq_fintype_card, Fintype.card_sigma,
        ← Finset.sum_coe_sort valid (fun S => Nat.card (IndepPartition G (m - indFinsupp S) k))]
      refine Finset.sum_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm
    rw [hcard, Nat.cast_sum]

/-- The coefficient of `x^m` in `(I(G, -x) - 1)^k` equals `(-1)^|m| * |IndepPartition G m k|`. -/
theorem coeff_mvIndepSeriesAlt_sub_one_pow {I : Type*} (F : Type*) [CommRing F]
    (G : SimpleGraph I) (k : ℕ) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m ((mvIndepSeriesAlt F G - 1) ^ k) =
      (-1 : F) ^ m.degree * (Nat.card (IndepPartition G m k) : F) := by
  rw [coeff_pow_eq_neg_one_pow_degree_mul (coeff_mvIndepSeriesAlt_sub_one F G),
    coeff_mvIndepSeries_sub_one_pow]

/-- Generating-function identity (Theorems 2 and 7 in `arXiv:2406.02244v2`): for any exponent `q`
in a characteristic-zero field `F`, the coefficient of `x^m` in `I(G, x)^q` equals the evaluation
of `generalizedChromaticPoly G m` at `q`. -/
theorem coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly {I : Type*} {F : Type*}
    [Field F] [CharZero F] (G : SimpleGraph I) (q : F) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeriesPow G q) =
      ((generalizedChromaticPoly G m).map (Rat.castHom F)).eval q := by
  rw [coeff_mvIndepSeriesPow, eval_map_generalizedChromaticPoly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mvIndepSeries_sub_one_pow, mul_comm]

/-- Alternating generating-function identity: for any exponent `q` in a characteristic-zero field
`F`, the coefficient of `x^m` in `I(G, -x)^q` equals `(-1)^|m|` times the evaluation of
`generalizedChromaticPoly G m` at `q`. -/
theorem coeff_mvIndepSeriesAltPow_eq_generalizedChromaticPoly {I : Type*} {F : Type*}
    [Field F] [CharZero F] (G : SimpleGraph I) (q : F) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeriesAltPow G q) =
      (-1 : F) ^ m.degree * ((generalizedChromaticPoly G m).map (Rat.castHom F)).eval q := by
  rw [coeff_mvIndepSeriesAltPow, eval_map_generalizedChromaticPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mvIndepSeriesAlt_sub_one_pow]
  ring

/-- Counterexample showing that the un-alternated identity with `(-1)^|m|` fails for `pathGraph 1`
at `q = 1` and `m = Finsupp.single 0 1` over any characteristic-zero field `F`. -/
theorem erratum_keyresult_sign_counterexample {F : Type*} [Field F] [CharZero F] :
    let m : Fin 1 →₀ ℕ := Finsupp.single (0 : Fin 1) 1
    MvPowerSeries.coeff m (mvIndepSeriesPow (F := F) (pathGraph 1) 1) ≠
      (-1 : F) ^ m.degree *
        ((generalizedChromaticPoly (pathGraph 1) m).map (Rat.castHom F)).eval 1 := by
  intro m
  rw [← coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly, mvIndepSeriesPow_one]
  have hdeg : m.degree = 1 := by simp [m, Finsupp.degree_single]
  have hcoeff : MvPowerSeries.coeff m (mvIndepSeries F (pathGraph 1)) = 1 := by
    rw [coeff_mvIndepSeries]
    have hcond : (∀ i : Fin 1, m i ≤ 1) ∧ (pathGraph 1).IsIndepSet (m.support : Set (Fin 1)) := by
      refine ⟨fun i => by fin_cases i; simp [m], ?_⟩
      exact fun u _ v _ hne => (hne (Subsingleton.elim u v)).elim
    simp [hcond]
  rw [hdeg, hcoeff]
  simp only [pow_one, mul_one, ne_eq]
  intro h
  have h2 : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := (one_add_one_eq_two).symm
      _ = -1 + 1 := congrArg (· + 1) h
      _ = 0 := neg_add_cancel 1
  exact two_ne_zero h2

/-! ### Hereditary Pushforward Identities Along Induced Graph Embeddings -/

private lemma degree_mapDomain_eq {I J : Type*} (f : J → I) (m : J →₀ ℕ) :
    (m.mapDomain f).degree = m.degree := by
  change (m.mapDomain f).sum (fun _ n => n) = m.sum (fun _ n => n)
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private noncomputable def indepPartitionMapDomainEquiv {I J : Type*} {G : SimpleGraph I}
    {H : SimpleGraph J} (e : H ↪g G) (m : J →₀ ℕ) (k : ℕ) :
    IndepPartition H m k ≃ IndepPartition G (m.mapDomain e) k := by
  classical
  have hmem_range : ∀ {Q : IndepPartition G (m.mapDomain e) k} {r : Fin k} {i : I},
      i ∈ Q.parts r → ∃ j : J, e j = i := by
    intro Q r i hi
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Q.parts_subset_support r hi)) with
      ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  refine
    { toFun := fun P =>
        { parts := fun r => (P.parts r).image e
          nonempty := fun r => (P.nonempty r).image e
          isIndep := fun r a ha b hb hne hadj => by
            rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
            exact P.isIndep r hx hy (fun h => hne (congrArg e h)) (e.map_rel_iff.mp hadj)
          count_eq := fun i => by
            by_cases hi : ∃ j : J, e j = i
            · rcases hi with ⟨j, rfl⟩
              have heq : {r : Fin k // e j ∈ (P.parts r).image e} ≃
                  {r : Fin k // j ∈ P.parts r} :=
                { toFun := fun r => ⟨r.1, by
                    rcases Finset.mem_image.mp r.2 with ⟨x, hx, hxe⟩
                    exact (e.injective hxe) ▸ hx⟩
                  invFun := fun r => ⟨r.1, Finset.mem_image_of_mem e r.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Nat.card_congr heq, P.count_eq j,
                Finsupp.mapDomain_apply_of_injective e.injective]
            · have hempty : IsEmpty {r : Fin k // i ∈ (P.parts r).image e} :=
                ⟨fun r => by
                  rcases Finset.mem_image.mp r.2 with ⟨j, _, hje⟩
                  exact hi ⟨j, hje⟩⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero,
                Finsupp.mapDomain_of_notMem_range m i hi] }
      invFun := fun Q =>
        { parts := fun r => (Q.parts r).preimage e e.injective.injOn
          nonempty := fun r => by
            obtain ⟨i, hi⟩ := Q.nonempty r
            obtain ⟨j, rfl⟩ := hmem_range hi
            exact ⟨j, Finset.mem_preimage.mpr hi⟩
          isIndep := fun r x hx y hy hne hadj =>
            Q.isIndep r (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy)
              (fun h => hne (e.injective h)) (e.map_rel_iff.mpr hadj)
          count_eq := fun j => by
            have heq : {r : Fin k // j ∈ (Q.parts r).preimage e e.injective.injOn} ≃
                {r : Fin k // e j ∈ Q.parts r} :=
              { toFun := fun r => ⟨r.1, Finset.mem_preimage.mp r.2⟩
                invFun := fun r => ⟨r.1, Finset.mem_preimage.mpr r.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [Nat.card_congr heq, Q.count_eq (e j),
              Finsupp.mapDomain_apply_of_injective e.injective] }
      left_inv := fun P => by ext r j; simp [e.injective.eq_iff]
      right_inv := fun Q => by
        ext r i
        simp only [Finset.mem_image, Finset.mem_preimage]
        refine ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hi => ?_⟩
        obtain ⟨j, rfl⟩ := hmem_range hi
        exact ⟨j, hi, rfl⟩ }

/-- Pushing a multiplicity vector forward along an induced graph embedding preserves the
generalized chromatic polynomial. -/
theorem generalizedChromaticPoly_mapDomain_embedding {I J : Type*}
    {G : SimpleGraph I} {H : SimpleGraph J} (e : H ↪g G) (m : J →₀ ℕ) :
    generalizedChromaticPoly G (m.mapDomain e) = generalizedChromaticPoly H m := by
  rw [generalizedChromaticPoly_def, generalizedChromaticPoly_def, degree_mapDomain_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_congr (indepPartitionMapDomainEquiv e m k).symm]

/-- Pushing a multiplicity vector forward along an induced graph embedding preserves coefficients
of `mvIndepSeriesPow`. -/
theorem coeff_mvIndepSeriesPow_mapDomain_embedding {I J : Type*} {F : Type*}
    [Field F] [CharZero F] {G : SimpleGraph I} {H : SimpleGraph J}
    (e : H ↪g G) (q : F) (m : J →₀ ℕ) :
    MvPowerSeries.coeff (m.mapDomain e) (mvIndepSeriesPow G q) =
      MvPowerSeries.coeff m (mvIndepSeriesPow H q) := by
  rw [coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly,
    coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly,
    generalizedChromaticPoly_mapDomain_embedding]

/-! ### Examples 1 and 2: Path Graphs and Cycle Graphs -/

private lemma prod_X_eq_monomial {I : Type*} (F : Type*) [CommRing F] (S : Finset I) :
    (∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries I F)) =
      MvPowerSeries.monomial (indFinsupp S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [indFinsupp, MvPowerSeries.monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one]
    congr 1; simp [indFinsupp, Finset.sum_insert ha]

private lemma isIndepSet_iff_forall_not_adj {I : Type*} (G : SimpleGraph I) (S : Finset I) :
    G.IsIndepSet (S : Set I) ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v :=
  ⟨fun h _ hu _ hv hadj => h hu hv hadj.ne hadj, fun h u hu v hv _ => h u hu v hv⟩

private lemma mvIndepSeries_eq_sum_indep {I : Type*} [Fintype I] [DecidableEq I]
    (F : Type*) [CommRing F] (G : SimpleGraph I) [DecidableRel G.Adj] :
    mvIndepSeries F G =
      ∑ S ∈ Finset.univ.filter (fun S : Finset I => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v),
        ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries I F) := by
  classical
  ext m
  rw [coeff_mvIndepSeries, map_sum]
  simp only [prod_X_eq_monomial, MvPowerSeries.coeff_monomial]
  split_ifs with h
  · have hmem : m.support ∈
        Finset.univ.filter (fun S : Finset I => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isIndepSet_iff_forall_not_adj G m.support).mp h.2⟩
    symm
    rw [Finset.sum_eq_single m.support]
    · exact ite_eq_left_iff.mpr fun hc => (hc (indFinsupp_support_eq h.1).symm).elim
    · intro S _ hne
      exact ite_eq_right_iff.mpr fun hEq =>
        (hne (by rw [← support_indFinsupp S, ← hEq])).elim
    · intro hnot; exact (hnot hmem).elim
  · symm
    refine Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun hEq => ?_
    exfalso
    apply h
    rw [hEq]
    refine ⟨indFinsupp_le_one S, ?_⟩
    rw [support_indFinsupp, isIndepSet_iff_forall_not_adj]
    exact (Finset.mem_filter.mp hS).2

/-- The multivariate independence series of `pathGraph 1` is `1 + X 0`. -/
theorem mvIndepSeries_pathGraph_one (F : Type*) [CommRing F] :
    mvIndepSeries F (pathGraph 1) = 1 + MvPowerSeries.X 0 := by
  rw [mvIndepSeries_eq_sum_indep]
  refine (Finset.sum_congr (s₂ := ({∅, {0}} : Finset (Finset (Fin 1))))
    (by decide) fun _ _ => rfl).trans ?_
  simp

/-- The multivariate independence series of `pathGraph 2` is `1 + X 0 + X 1`. -/
theorem mvIndepSeries_pathGraph_two (F : Type*) [CommRing F] :
    mvIndepSeries F (pathGraph 2) = 1 + MvPowerSeries.X 0 + MvPowerSeries.X 1 := by
  rw [mvIndepSeries_eq_sum_indep]
  refine (Finset.sum_congr (s₂ := ({∅, {0}, {1}} : Finset (Finset (Fin 2))))
    (by decide) fun _ _ => rfl).trans ?_
  simp; ring

/-- The multivariate independence series of `pathGraph 3` is
`1 + X 0 + X 1 + X 2 + X 0 * X 2`. -/
theorem mvIndepSeries_pathGraph_three (F : Type*) [CommRing F] :
    mvIndepSeries F (pathGraph 3) =
      1 + MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 2 +
        MvPowerSeries.X 0 * MvPowerSeries.X 2 := by
  rw [mvIndepSeries_eq_sum_indep]
  refine (Finset.sum_congr (s₂ := ({∅, {0}, {1}, {2}, {0, 2}} : Finset (Finset (Fin 3))))
    (by decide) fun _ _ => rfl).trans ?_
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, Finset.prod_insert (by decide)]
  simp; ring

/-- The multivariate independence series of `cycleGraph 3` is `1 + X 0 + X 1 + X 2`. -/
theorem mvIndepSeries_cycleGraph_three (F : Type*) [CommRing F] :
    mvIndepSeries F (cycleGraph 3) =
      1 + MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 2 := by
  rw [mvIndepSeries_eq_sum_indep]
  refine (Finset.sum_congr (s₂ := ({∅, {0}, {1}, {2}} : Finset (Finset (Fin 3))))
    (by decide) fun _ _ => rfl).trans ?_
  simp; ring

/-- The multivariate independence series of `cycleGraph 4` is
`1 + X 0 + X 1 + X 2 + X 3 + X 0 * X 2 + X 1 * X 3`. -/
theorem mvIndepSeries_cycleGraph_four (F : Type*) [CommRing F] :
    mvIndepSeries F (cycleGraph 4) =
      1 + MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 2 + MvPowerSeries.X 3 +
        MvPowerSeries.X 0 * MvPowerSeries.X 2 + MvPowerSeries.X 1 * MvPowerSeries.X 3 := by
  rw [mvIndepSeries_eq_sum_indep]
  refine (Finset.sum_congr
    (s₂ := ({∅, {0}, {1}, {2}, {3}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4))))
    (by decide) fun _ _ => rfl).trans ?_
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp; ring

private lemma uniIndepSeries_congr {V W : Type*} (F : Type*) [CommRing F]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    uniIndepSeries F G = uniIndepSeries F H := by
  classical
  ext k
  rw [coeff_uniIndepSeries, coeff_uniIndepSeries]
  congr 1
  refine Nat.card_congr
    { toFun := fun S => ⟨S.1.map e.toEquiv.toEmbedding, ?_, by simp [S.2.2]⟩
      invFun := fun T => ⟨T.1.map e.symm.toEquiv.toEmbedding, ?_, by simp [T.2.2]⟩
      left_inv := fun S => by
        ext v
        simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨u, hu, h1⟩, h2⟩ => by rwa [← h2, ← h1, RelIso.symm_apply_apply],
          fun hv => ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
      right_inv := fun T => by
        ext w
        simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨u, hu, h1⟩, h2⟩ => by rwa [← h2, ← h1, RelIso.apply_symm_apply],
          fun hw => ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩ }
  · intro x hx y hy hne hadj
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact S.2.1 hu hv (fun h => hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  · intro x hx y hy hne hadj
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact T.2.1 hu hv (fun h => hne (congrArg e.symm h)) (e.symm.map_rel_iff.mp hadj)

private lemma uniIndepSeries_vertex_rec {V : Type*} [Finite V] (F : Type*) [CommRing F]
    (G : SimpleGraph V) (v : V) :
    uniIndepSeries F G =
      uniIndepSeries F (G.induce {u | u ≠ v}) +
        PowerSeries.X * uniIndepSeries F (G.induce {u | u ≠ v ∧ ¬ G.Adj u v}) := by
  classical
  ext k
  rw [map_add, coeff_uniIndepSeries, coeff_uniIndepSeries]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero]
    congr 1
    have h1 : Unique {S : Finset V // G.IsIndepSet (S : Set V) ∧ S.card = 0} :=
      { default := ⟨∅, by simp [SimpleGraph.isIndepSet_iff], rfl⟩
        uniq := fun S => Subtype.ext (Finset.card_eq_zero.mp S.2.2) }
    have h2 : Unique {S : Finset {u // u ≠ v} //
        (G.induce {u | u ≠ v}).IsIndepSet (S : Set {u // u ≠ v}) ∧ S.card = 0} :=
      { default := ⟨∅, by simp [SimpleGraph.isIndepSet_iff], rfl⟩
        uniq := fun S => Subtype.ext (Finset.card_eq_zero.mp S.2.2) }
    rw [Nat.card_unique, Nat.card_unique]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_uniIndepSeries, ← Nat.cast_add]
    congr 1
    let P1 : V → Prop := fun u => u ≠ v
    let P2 : V → Prop := fun u => u ≠ v ∧ ¬ G.Adj u v
    let emb1 : {u // P1 u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let emb2 : {u // P2 u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let A := {S : Finset V // G.IsIndepSet (S : Set V) ∧ S.card = k + 1}
    let B := {S : Finset {u // P1 u} //
      (G.induce {u | P1 u}).IsIndepSet (S : Set {u // P1 u}) ∧ S.card = k + 1}
    let C := {S : Finset {u // P2 u} //
      (G.induce {u | P2 u}).IsIndepSet (S : Set {u // P2 u}) ∧ S.card = k}
    have heq : A ≃ B ⊕ C :=
      { toFun := fun S =>
          if hv : v ∈ S.1 then
            Sum.inr ⟨(S.1.erase v).preimage emb2 emb2.injective.injOn,
              fun x hx y hy hne hadj => S.2.1 (Finset.mem_erase.mp (Finset.mem_preimage.mp hx)).2
                (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2
                (fun h => hne (Subtype.ext h)) hadj,
              by
                have hcard : ((S.1.erase v).preimage emb2 emb2.injective.injOn).card =
                    (S.1.erase v).card := by
                  rw [← Finset.card_image_of_injective _ emb2.injective]
                  congr 1
                  ext u
                  simp only [Finset.mem_image, Finset.mem_preimage, emb2,
                    Function.Embedding.coeFn_mk, Subtype.exists]
                  refine ⟨fun ⟨w, _, hw, hwu⟩ => hwu ▸ hw, fun hu => ?_⟩
                  have hne : u ≠ v := (Finset.mem_erase.mp hu).1
                  have huS : u ∈ S.1 := (Finset.mem_erase.mp hu).2
                  exact ⟨u, ⟨hne, fun hadj => S.2.1 huS hv hne hadj⟩, hu, rfl⟩
                rw [hcard, Finset.card_erase_of_mem hv, S.2.2]; omega⟩
          else
            Sum.inl ⟨S.1.preimage emb1 emb1.injective.injOn,
              fun x hx y hy hne hadj => S.2.1 (Finset.mem_preimage.mp hx)
                (Finset.mem_preimage.mp hy) (fun h => hne (Subtype.ext h)) hadj,
              by
                have hcard : (S.1.preimage emb1 emb1.injective.injOn).card = S.1.card := by
                  rw [← Finset.card_image_of_injective _ emb1.injective]
                  congr 1
                  ext u
                  simp only [Finset.mem_image, Finset.mem_preimage, emb1,
                    Function.Embedding.coeFn_mk, Subtype.exists]
                  exact ⟨fun ⟨w, _, hw, hwu⟩ => hwu ▸ hw,
                    fun hu => ⟨u, fun h => hv (h ▸ hu), hu, rfl⟩⟩
                rw [hcard, S.2.2]⟩
        invFun := fun x =>
          match x with
          | Sum.inl T =>
            ⟨T.1.map emb1,
              fun a ha b hb hne hadj => by
                rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
                rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
                exact T.2.1 hx hy (fun h => hne (congrArg Subtype.val h)) hadj,
              by rw [Finset.card_map, T.2.2]⟩
          | Sum.inr T =>
            ⟨insert v (T.1.map emb2),
              fun a ha b hb hne hadj => by
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact hne rfl
                  · rcases Finset.mem_map.mp hb' with ⟨y, _, rfl⟩
                    exact y.2.2 hadj.symm
                · rcases Finset.mem_map.mp ha' with ⟨x, hx, rfl⟩
                  rcases Finset.mem_insert.mp hb with rfl | hb'
                  · exact x.2.2 hadj
                  · rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
                    exact T.2.1 hx hy (fun h => hne (congrArg Subtype.val h)) hadj,
              by
                have hvnot : v ∉ T.1.map emb2 := by
                  intro hmem
                  rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
                  exact x.2.1 hx
                rw [Finset.card_insert_of_notMem hvnot, Finset.card_map, T.2.2]⟩
        left_inv := fun S => by
          dsimp only
          split_ifs with hv
          · ext u
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
              Finset.mem_erase, emb2, Function.Embedding.coeFn_mk, Subtype.exists]
            constructor
            · rintro (rfl | ⟨w, _, ⟨_, hw⟩, rfl⟩)
              · exact hv
              · exact hw
            · intro hu
              by_cases huv : u = v
              · exact Or.inl huv
              · exact Or.inr ⟨u, ⟨huv, fun hadj => S.2.1 hu hv huv hadj⟩, ⟨huv, hu⟩, rfl⟩
          · ext u
            simp only [Finset.mem_map, Finset.mem_preimage, emb1, Function.Embedding.coeFn_mk,
              Subtype.exists]
            exact ⟨fun ⟨_, _, hw, hwu⟩ => hwu ▸ hw, fun hu => ⟨u, fun h => hv (h ▸ hu), hu, rfl⟩⟩
        right_inv := fun x => by
          rcases x with T | T
          · have hvnot : v ∉ T.1.map emb1 := by
              intro hmem; rcases Finset.mem_map.mp hmem with ⟨y, _, hy⟩; exact y.2 hy
            dsimp only
            split_ifs
            congr 1; ext u; simp [emb1]
          · have hvmem : v ∈ insert v (T.1.map emb2) := Finset.mem_insert_self v _
            dsimp only
            split_ifs
            congr 1; ext u
            simp only [Finset.mem_preimage, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_map, emb2, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨hne, h | ⟨y, hy, hyu⟩⟩
              · exact (hne h).elim
              · exact (Subtype.ext hyu) ▸ hy
            · intro hu
              exact ⟨u.2.1, Or.inr ⟨u, hu, rfl⟩⟩ }
    let _ : Fintype B := Fintype.ofFinite B
    let _ : Fintype C := Fintype.ofFinite C
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl

private def pathGraphInduceLastIso {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).induce {u | u ≠ ⟨n - 1, by omega⟩} ≃g pathGraph (n - 1) where
  toFun u := ⟨u.1.val, by
    have := u.1.isLt; have : u.1.val ≠ n - 1 := fun h => u.2 (Fin.ext h); omega⟩
  invFun x := ⟨⟨x.val, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  left_inv u := by ext; rfl
  right_inv x := by ext; rfl
  map_rel_iff' := by intro a b; simp [pathGraph_adj]

private def pathGraphInduceNonAdjLastIso {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).induce {u | u ≠ ⟨n - 1, by omega⟩ ∧ ¬ (pathGraph n).Adj u ⟨n - 1, by omega⟩} ≃g
      pathGraph (n - 2) where
  toFun u := ⟨u.1.val, by
    have := u.1.isLt
    have : u.1.val ≠ n - 1 := fun h => u.2.1 (Fin.ext h)
    have hna : ¬ (u.1.val + 1 = n - 1 ∨ n - 1 + 1 = u.1.val) := by
      simpa [pathGraph_adj] using u.2.2
    omega⟩
  invFun x := ⟨⟨x.val, by omega⟩,
    ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
      by simp only [pathGraph_adj]; omega⟩⟩
  left_inv u := by ext; rfl
  right_inv x := by ext; rfl
  map_rel_iff' := by intro a b; simp [pathGraph_adj]

private lemma cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔
      a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rw [Fin.val_sub]
    by_cases hab : b.val ≤ a.val
    · have hmod : (n - b.val + a.val) % n = a.val - b.val := by
        rw [show n - b.val + a.val = (a.val - b.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsub u v, hsub v u]; omega

private def cycleGraphInduceLastIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).induce {u | u ≠ ⟨n - 1, by omega⟩} ≃g pathGraph (n - 1) where
  toFun u := ⟨u.1.val, by
    have := u.1.isLt; have : u.1.val ≠ n - 1 := fun h => u.2 (Fin.ext h); omega⟩
  invFun x := ⟨⟨x.val, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  left_inv u := by ext; rfl
  right_inv x := by ext; rfl
  map_rel_iff' := by
    intro a b
    change (pathGraph (n - 1)).Adj _ _ ↔ (cycleGraph n).Adj a.1 b.1
    rw [pathGraph_adj, cycleGraph_adj_iff_nat hn]
    have ha : a.1.val ≠ n - 1 := fun h => a.2 (Fin.ext h)
    have hb : b.1.val ≠ n - 1 := fun h => b.2 (Fin.ext h)
    dsimp; omega

private def cycleGraphInduceNonAdjLastIso {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).induce
      {u | u ≠ ⟨n - 1, by omega⟩ ∧ ¬ (cycleGraph n).Adj u ⟨n - 1, by omega⟩} ≃g
      pathGraph (n - 3) where
  toFun u := ⟨u.1.val - 1, by
    have := u.1.isLt
    have : u.1.val ≠ n - 1 := fun h => u.2.1 (Fin.ext h)
    have hna := u.2.2; rw [cycleGraph_adj_iff_nat hn] at hna; dsimp at hna; omega⟩
  invFun x := ⟨⟨x.val + 1, by omega⟩,
    ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
      by rw [cycleGraph_adj_iff_nat hn]; dsimp; omega⟩⟩
  left_inv u := by
    ext
    have hna := u.2.2; rw [cycleGraph_adj_iff_nat hn] at hna; dsimp at hna ⊢; omega
  right_inv x := by ext; simp
  map_rel_iff' := by
    intro a b
    change (pathGraph (n - 3)).Adj _ _ ↔ (cycleGraph n).Adj a.1 b.1
    rw [pathGraph_adj, cycleGraph_adj_iff_nat hn]
    have ha_ne : a.1.val ≠ n - 1 := fun h => a.2.1 (Fin.ext h)
    have hb_ne : b.1.val ≠ n - 1 := fun h => b.2.1 (Fin.ext h)
    have ha_na := a.2.2; have hb_na := b.2.2
    rw [cycleGraph_adj_iff_nat hn] at ha_na hb_na
    dsimp at ha_na hb_na ⊢; omega

private lemma uniIndepSeries_pathGraph_zero (F : Type*) [CommRing F] :
    uniIndepSeries F (pathGraph 0) = 1 := by
  ext k
  rw [coeff_uniIndepSeries, PowerSeries.coeff_one]
  cases k with
  | zero =>
    have huniq : Unique {S : Finset (Fin 0) // (pathGraph 0).IsIndepSet (S : Set (Fin 0)) ∧
        S.card = 0} :=
      { default := ⟨∅, by simp [SimpleGraph.isIndepSet_iff], rfl⟩
        uniq := fun S => Subtype.ext (Finset.card_eq_zero.mp S.2.2) }
    rw [Nat.card_unique]; simp
  | succ k =>
    have hempty : IsEmpty {S : Finset (Fin 0) // (pathGraph 0).IsIndepSet (S : Set (Fin 0)) ∧
        S.card = k + 1} :=
      ⟨fun S => by have hle := S.1.card_le_univ; rw [Fintype.card_fin, S.2.2] at hle; omega⟩
    simp

/-- The univariate independence series of `pathGraph 1` is `1 + X`. -/
theorem uniIndepSeries_pathGraph_one (F : Type*) [CommRing F] :
    uniIndepSeries F (pathGraph 1) = 1 + PowerSeries.X := by
  ext k
  rw [coeff_uniIndepSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  match k with
  | 0 =>
    have huniq : Unique {S : Finset (Fin 1) // (pathGraph 1).IsIndepSet (S : Set (Fin 1)) ∧
        S.card = 0} :=
      { default := ⟨∅, by simp [SimpleGraph.isIndepSet_iff], rfl⟩
        uniq := fun S => Subtype.ext (Finset.card_eq_zero.mp S.2.2) }
    rw [Nat.card_unique]; simp
  | 1 =>
    have huniq : Unique {S : Finset (Fin 1) // (pathGraph 1).IsIndepSet (S : Set (Fin 1)) ∧
        S.card = 1} :=
      { default := ⟨{0}, fun u _ v _ hne => (hne (Subsingleton.elim u v)).elim, rfl⟩
        uniq := fun S => by
          ext x; fin_cases x
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < S.1.card)
          have hy0 : y = 0 := Subsingleton.elim y 0
          subst hy0; simp [hy] }
    rw [Nat.card_unique]; simp
  | k + 2 =>
    have hempty : IsEmpty {S : Finset (Fin 1) // (pathGraph 1).IsIndepSet (S : Set (Fin 1)) ∧
        S.card = k + 2} :=
      ⟨fun S => by have hle := S.1.card_le_univ; rw [Fintype.card_fin, S.2.2] at hle; omega⟩
    simp

/-- Linear recurrence for the univariate independence series of path graphs:
`I(P_n, t) = I(P_{n - 1}, t) + t * I(P_{n - 2}, t)` for all `n ≥ 2`. -/
theorem uniIndepSeries_pathGraph_rec (F : Type*) [CommRing F] {n : ℕ} (hn : 2 ≤ n) :
    uniIndepSeries F (pathGraph n) =
      uniIndepSeries F (pathGraph (n - 1)) +
        PowerSeries.X * uniIndepSeries F (pathGraph (n - 2)) := by
  rw [uniIndepSeries_vertex_rec F (pathGraph n) ⟨n - 1, by omega⟩,
    uniIndepSeries_congr F (pathGraphInduceLastIso (by omega)),
    uniIndepSeries_congr F (pathGraphInduceNonAdjLastIso hn)]

/-- The univariate independence series of `pathGraph 2` is `1 + 2 * X`. -/
theorem uniIndepSeries_pathGraph_two (F : Type*) [CommRing F] :
    uniIndepSeries F (pathGraph 2) = 1 + 2 * PowerSeries.X := by
  rw [uniIndepSeries_pathGraph_rec F (n := 2) (by omega)]
  change uniIndepSeries F (pathGraph 1) + PowerSeries.X * uniIndepSeries F (pathGraph 0) = _
  rw [uniIndepSeries_pathGraph_one, uniIndepSeries_pathGraph_zero]; ring

private lemma uniIndepSeries_cycleGraph_eq_pathGraph (F : Type*) [CommRing F]
    {n : ℕ} (hn : 3 ≤ n) :
    uniIndepSeries F (cycleGraph n) =
      uniIndepSeries F (pathGraph (n - 1)) +
        PowerSeries.X * uniIndepSeries F (pathGraph (n - 3)) := by
  rw [uniIndepSeries_vertex_rec F (cycleGraph n) ⟨n - 1, by omega⟩,
    uniIndepSeries_congr F (cycleGraphInduceLastIso hn),
    uniIndepSeries_congr F (cycleGraphInduceNonAdjLastIso hn)]

/-- The univariate independence series of `cycleGraph 3` is `1 + 3 * X`. -/
theorem uniIndepSeries_cycleGraph_three (F : Type*) [CommRing F] :
    uniIndepSeries F (cycleGraph 3) = 1 + 3 * PowerSeries.X := by
  rw [uniIndepSeries_cycleGraph_eq_pathGraph F (n := 3) (by omega)]
  change uniIndepSeries F (pathGraph 2) + PowerSeries.X * uniIndepSeries F (pathGraph 0) = _
  rw [uniIndepSeries_pathGraph_two, uniIndepSeries_pathGraph_zero]; ring

/-- The univariate independence series of `cycleGraph 4` is `1 + 4 * X + 2 * X ^ 2`. -/
theorem uniIndepSeries_cycleGraph_four (F : Type*) [CommRing F] :
    uniIndepSeries F (cycleGraph 4) = 1 + 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
  rw [uniIndepSeries_cycleGraph_eq_pathGraph F (n := 4) (by omega)]
  change uniIndepSeries F (pathGraph 3) + PowerSeries.X * uniIndepSeries F (pathGraph 1) = _
  rw [uniIndepSeries_pathGraph_rec F (n := 3) (by omega)]
  change (uniIndepSeries F (pathGraph 2) + PowerSeries.X * uniIndepSeries F (pathGraph 1)) +
    PowerSeries.X * uniIndepSeries F (pathGraph 1) = _
  rw [uniIndepSeries_pathGraph_two, uniIndepSeries_pathGraph_one]; ring

/-- Linear recurrence for the univariate independence series of cycle graphs:
`I(C_n, t) = I(C_{n - 1}, t) + t * I(C_{n - 2}, t)` for all `n ≥ 5`. -/
theorem uniIndepSeries_cycleGraph_rec (F : Type*) [CommRing F] {n : ℕ} (hn : 5 ≤ n) :
    uniIndepSeries F (cycleGraph n) =
      uniIndepSeries F (cycleGraph (n - 1)) +
        PowerSeries.X * uniIndepSeries F (cycleGraph (n - 2)) := by
  rw [uniIndepSeries_cycleGraph_eq_pathGraph F (by omega),
    uniIndepSeries_cycleGraph_eq_pathGraph F (n := n - 1) (by omega),
    uniIndepSeries_cycleGraph_eq_pathGraph F (n := n - 2) (by omega),
    uniIndepSeries_pathGraph_rec F (n := n - 1) (by omega),
    uniIndepSeries_pathGraph_rec F (n := n - 3) (by omega)]
  have h1 : n - 1 - 1 = n - 2 := by omega
  have h2 : n - 1 - 2 = n - 3 := by omega
  have h3 : n - 3 - 1 = n - 4 := by omega
  have h4 : n - 3 - 2 = n - 5 := by omega
  have h5 : n - 1 - 3 = n - 4 := by omega
  have h6 : n - 2 - 1 = n - 3 := by omega
  have h7 : n - 2 - 3 = n - 5 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

end Papers.arxiv_2406_02244

end
