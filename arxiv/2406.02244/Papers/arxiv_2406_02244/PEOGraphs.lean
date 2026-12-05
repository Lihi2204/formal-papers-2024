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
import Papers.arxiv_2406_02244.ChromaticAndGenerating
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# PEO-Graphs, Generalized Chromatic Polynomials, and Horn Hypergeometricity

Formalization of the perfect-elimination-ordering theory, explicit chromatic polynomial formulas,
and forward Horn hypergeometricity theorem in Biswas–Habib–Venkatesh (`arXiv:2406.02244v2`),
proved under standard Lean axioms:

* Structural properties of `IsPEOOrdering` and `IsPEOGraph` (hereditary closure under induced
  subgraphs, chordality of arbitrary PEO-graphs, and equivalence with chordality for finite graphs).
* Exact combinatorial and polynomial formulas for `generalizedChromaticPoly` on PEO-graphs
  (Theorems 3 and 6, Corollaries 1 and 2 in `arXiv:2406.02244v2`), negative-exponent evaluations
  with the `(-1)^|m|` factor for `generalizedChromaticPoly` and `mvIndepSeriesPow`, and
  sign-convention checks (`erratum_poegraph_sign_counterexample`,
  `erratum_keyresultpoegraph_sign_counterexample`).
* Explicit generalized chromatic polynomial formulas for finite paths (`pathGraph`), stars
  (`starGraph`), and complete graphs (`⊤`), together with extensions to countably infinite paths
  (`infPathGraph`) and stars (`infStarGraph`).
* Forward theorem: for every chordal graph (and hence every PEO-graph) on an arbitrary vertex set
  and every $q \notin -\mathbb{Z}_+$, the formal series `I(G, x)^(-q)` satisfies the strong subset
  Horn hypergeometric property `IsHornHypergeometricSubset`.
-/

public section

namespace Papers.arxiv_2406_02244

open scoped BigOperators
open SimpleGraph

/-! ### Structural PEO Lemmas and Chordality Equivalence -/

private lemma exists_max_of_isWellOrder {α : Type*} {r : α → α → Prop} (hr : IsWellOrder α r)
    (s : Finset α) (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r x m := by
  classical
  have htri : ∀ x y : α, r x y ∨ x = y ∨ r y x := fun x y => by
    by_cases hxy : r x y
    · exact Or.inl hxy
    · by_cases hyx : r y x
      · exact Or.inr (Or.inr hyx)
      · exact Or.inr (Or.inl (hr.trichotomous x y hxy hyx))
  have htrans : ∀ x y z : α, r x y → r y z → r x z := fun x y z hxy hyz => by
    rcases htri x z with hxz | rfl | hzx
    · exact hxz
    · exact (hr.wf.asymmetric x y hxy hyz).elim
    · exact (hr.wf.asymmetric₃ x y z hxy hyz hzx).elim
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨a, Finset.mem_insert_self a ∅, fun x hx hne => ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      exact (hne hx).elim
    · obtain ⟨m, hm, hmax⟩ := ih hsne
      rcases htri a m with ham | rfl | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ham
        · exact hmax x hxs hne
      · exact ⟨a, Finset.mem_insert_self a _, fun x hx hne =>
          hmax x ((Finset.mem_insert.mp hx).resolve_left hne) hne⟩
      · refine ⟨a, Finset.mem_insert_self a _, fun x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact (hne rfl).elim
        · by_cases hxm : x = m
          · exact hxm ▸ hma
          · exact htrans x m a (hmax x hxs hxm) hma

/-- Restricting a perfect elimination ordering on `G` to any subset `S` of vertices yields a
perfect elimination ordering on the induced subgraph `G.induce S`. -/
theorem IsPEOOrdering.induce {I : Type*} {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (S : Set I) :
    IsPEOOrdering (G.induce S) (fun x y => r x.1 y.1) := by
  obtain ⟨hr1, hr2⟩ := isPEOOrdering_iff.mp hr
  rw [isPEOOrdering_iff]
  have hwo : IsWellOrder S (fun x y => r x.1 y.1) :=
    { trichotomous := fun x y hxy hyx => Subtype.ext (hr1.trichotomous x.1 y.1 hxy hyx)
      wf := InvImage.wf Subtype.val hr1.wf }
  refine ⟨hwo, fun k => ⟨(hr2 k.1).1.preimage Subtype.val_injective.injOn, ?_⟩⟩
  intro x hx y hy hne
  exact (hr2 k.1).2 hx hy (Subtype.coe_ne_coe.mpr hne)

/-- Every induced subgraph of a PEO-graph is a PEO-graph. -/
theorem IsPEOGraph.induce {I : Type*} {G : SimpleGraph I} (hG : IsPEOGraph G) (S : Set I) :
    IsPEOGraph (G.induce S) := by
  obtain ⟨r, hr⟩ := isPEOGraph_iff.mp hG
  exact isPEOGraph_iff.mpr ⟨fun x y => r x.1 y.1, hr.induce S⟩

/-- Every PEO-graph on an arbitrary vertex set is chordal. -/
theorem IsPEOGraph.isChordal {I : Type*} {G : SimpleGraph I} (hG : IsPEOGraph G) :
    G.IsChordal := by
  obtain ⟨r, hr⟩ := isPEOGraph_iff.mp hG
  obtain ⟨hr1, hr2⟩ := isPEOOrdering_iff.mp hr
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun e => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 4 := ⟨m - 4, by omega⟩
  have hwo : IsWellOrder (Fin (d + 4)) (fun a b => r (e a) (e b)) :=
    { trichotomous := fun a b hab hba => e.injective (hr1.trichotomous (e a) (e b) hab hba)
      wf := InvImage.wf e hr1.wf }
  obtain ⟨k, -, hkmax⟩ :=
    exists_max_of_isWellOrder hwo Finset.univ ⟨0, Finset.mem_univ _⟩
  have hadj_prev : (cycleGraph (d + 4)).Adj (k - 1) k := by
    simpa [sub_add_cancel] using TauCeti.cycleGraph_adj_add_one (m := d + 4) (by omega) (k - 1)
  have hadj_next : (cycleGraph (d + 4)).Adj (k + 1) k :=
    (TauCeti.cycleGraph_adj_add_one (m := d + 4) (by omega) k).symm
  have add_one_val (x : Fin (d + 4)) : (x + 1).val = (x.val + 1) % (d + 4) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d + 4)]
  have mod_ne_self {t : ℕ} (ht1 : 0 < t) (ht2 : t < d + 4) : (k.val + t) % (d + 4) ≠ k.val := by
    have hk := k.isLt
    by_cases hlt : k.val + t < d + 4
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show k.val + t = (d + 4) + (k.val + t - (d + 4)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hne_pn : k - 1 ≠ k + 1 := fun heq => by
    have h2 := congrArg (· + 1) heq
    rw [sub_add_cancel] at h2
    have hval := congrArg Fin.val h2
    rw [add_one_val, add_one_val, Nat.mod_add_mod] at hval
    exact mod_ne_self (t := 2) (by omega) (by omega) hval.symm
  have hmem_prev : e (k - 1) ∈ {i : I | r i (e k) ∧ G.Adj i (e k)} :=
    ⟨hkmax (k - 1) (Finset.mem_univ _) hadj_prev.ne, e.map_rel_iff.mpr hadj_prev⟩
  have hmem_next : e (k + 1) ∈ {i : I | r i (e k) ∧ G.Adj i (e k)} :=
    ⟨hkmax (k + 1) (Finset.mem_univ _) hadj_next.ne, e.map_rel_iff.mpr hadj_next⟩
  have hadj_G : G.Adj (e (k - 1)) (e (k + 1)) :=
    (hr2 (e k)).2 hmem_prev hmem_next (e.injective.ne hne_pn)
  have hadj_C : (cycleGraph (d + 4)).Adj (k - 1) (k + 1) := e.map_rel_iff.mp hadj_G
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_C with h1 | h2
  · rw [sub_add_cancel] at h1
    have hval := congrArg Fin.val h1
    rw [add_one_val] at hval
    exact mod_ne_self (t := 1) (by omega) (by omega) hval
  · have h3 := congrArg (· + 1) h2
    rw [sub_add_cancel] at h3
    have hval := congrArg Fin.val h3
    rw [add_one_val, add_one_val, add_one_val, Nat.mod_add_mod,
      Nat.add_assoc ((k.val + 1) % (d + 4)), Nat.mod_add_mod] at hval
    exact mod_ne_self (t := 3) (by omega) (by omega) (by simpa [Nat.add_assoc] using hval.symm)

/-- On any finite vertex type, a simple graph is chordal if and only if it is a PEO-graph. -/
theorem isChordal_iff_isPEOGraph_of_finite {I : Type*} [Finite I] (G : SimpleGraph I) :
    G.IsChordal ↔ IsPEOGraph G := by
  refine ⟨fun hG => ?_, IsPEOGraph.isChordal⟩
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨σ, hσ⟩ := SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp hG
  let r : I → I → Prop := fun u v => σ.symm v < σ.symm u
  have hsub : Subrelation r (InvImage (· < ·) (fun u => Fin.rev (σ.symm u))) := by
    intro u v huv
    change Fin.rev (σ.symm u) < Fin.rev (σ.symm v)
    rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]
    have hu := (σ.symm u).isLt
    have hv := (σ.symm v).isLt
    have huv' : (σ.symm v).val < (σ.symm u).val := huv
    omega
  have hwf : WellFounded r :=
    hsub.wf (InvImage.wf (fun u => Fin.rev (σ.symm u)) wellFounded_lt)
  have hwo : IsWellOrder I r :=
    { trichotomous := fun u v huv hvu => by
        rcases lt_trichotomy (σ.symm v) (σ.symm u) with h | h | h
        · exact (huv h).elim
        · exact σ.symm.injective h.symm
        · exact (hvu h).elim
      wf := hwf }
  rw [isPEOGraph_iff]
  refine ⟨r, isPEOOrdering_iff.mpr ⟨hwo, fun k => ⟨Set.toFinite _, ?_⟩⟩⟩
  intro u hu v hv hne
  simpa using hσ hu.1 hv.1 (σ.symm.injective.ne hne) (by simpa using hu.2.symm)
    (by simpa using hv.2.symm)

/-! ### Earlier-Neighbor Weights and Generalized Chromatic Polynomials of PEO-Graphs -/

/-- Sum of multiplicities `m u` over all `r`-earlier neighbors `u` of `v` in `G`. -/
noncomputable def peoEarlierWeight {I : Type*} (G : SimpleGraph I) (r : I → I → Prop)
    (m : I →₀ ℕ) (v : I) : ℕ :=
  ∑ u ∈ @Finset.filter I (fun u => r u v ∧ G.Adj u v) (fun _ => Classical.propDecidable _)
    m.support, m u

/-- Definitional expansion of `peoEarlierWeight`. -/
theorem peoEarlierWeight_def {I : Type*} (G : SimpleGraph I) (r : I → I → Prop)
    (m : I →₀ ℕ) (v : I) :
    peoEarlierWeight G r m v =
      ∑ u ∈ @Finset.filter I (fun u => r u v ∧ G.Adj u v) (fun _ => Classical.propDecidable _)
        m.support, m u := by
  rfl

private lemma peoEarlierWeight_eq_sum_filter {I : Type*} (G : SimpleGraph I) (r : I → I → Prop)
    (m : I →₀ ℕ) (v : I) [DecidablePred fun u => r u v ∧ G.Adj u v] :
    peoEarlierWeight G r m v =
      ∑ u ∈ m.support.filter (fun u => r u v ∧ G.Adj u v), m u := by
  rw [peoEarlierWeight_def, Finset.filter_congr_decidable]

/-- Total PEO weight `m v + peoEarlierWeight G r m v` at vertex `v`. -/
noncomputable def peoWeight {I : Type*} (G : SimpleGraph I) (r : I → I → Prop)
    (m : I →₀ ℕ) (v : I) : ℕ :=
  m v + peoEarlierWeight G r m v

/-- Definitional expansion of `peoWeight`. -/
theorem peoWeight_def {I : Type*} (G : SimpleGraph I) (r : I → I → Prop)
    (m : I →₀ ℕ) (v : I) :
    peoWeight G r m v = m v + peoEarlierWeight G r m v := by
  rfl

/-- Subtracting `m v` from `peoWeight G r m v` recovers `peoEarlierWeight G r m v`. -/
@[simp]
theorem peoWeight_sub_self {I : Type*} (G : SimpleGraph I) (r : I → I → Prop)
    (m : I →₀ ℕ) (v : I) :
    peoWeight G r m v - m v = peoEarlierWeight G r m v := by
  rw [peoWeight_def]
  omega

private lemma card_multiColoring_eq_prod_subset {I : Type*} {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) :
    ∀ n : ℕ, ∀ S : Finset I, S.card = n → ∀ m : I →₀ ℕ, m.support ⊆ S → ∀ q : ℕ,
      Nat.card (MultiColoring G m q) =
        ∏ v ∈ S, (q - peoEarlierWeight G r m v).choose (m v)
  | 0, S, hS, m, hm, q => by
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    have hm0 : m = 0 := by
      ext i
      by_contra hne
      exact Finset.notMem_empty i (hm (Finsupp.mem_support_iff.mpr hne))
    subst hm0
    have huniq : Unique (MultiColoring G 0 q) :=
      { default :=
          { color := fun _ => ∅
            card_eq := fun _ => by simp
            disjoint_of_adj := fun _ _ _ => Finset.disjoint_empty_left _ }
        uniq := fun τ => by
          ext i c
          have hcard : (τ.color i).card = 0 := by simpa using τ.card_eq i
          simp [Finset.card_eq_zero.mp hcard] }
    rw [Nat.card_unique, Finset.prod_empty]
  | n + 1, S, hS, m, hm, q => by
    classical
    obtain ⟨hr1, hr2⟩ := isPEOOrdering_iff.mp hr
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvmax⟩ := exists_max_of_isWellOrder hr1 S hSne
    let S' : Finset I := S.erase v
    have hS'card : S'.card = n := by
      rw [Finset.card_erase_of_mem hvS, hS]; omega
    let m' : I →₀ ℕ := m.erase v
    have hm'sub : m'.support ⊆ S' := by
      intro u hu
      rw [Finsupp.mem_support_iff] at hu
      have huv : u ≠ v := by
        intro heq
        subst heq
        exact hu (Finsupp.erase_same)
      rw [Finset.mem_erase]
      refine ⟨huv, hm (Finsupp.mem_support_iff.mpr ?_)⟩
      rwa [Finsupp.erase_ne huv] at hu
    have ih := card_multiColoring_eq_prod_subset hr n S' hS'card m' hm'sub q
    let Nv : Finset I := m.support.filter (fun u => r u v ∧ G.Adj u v)
    let usedColorsAt : MultiColoring G m' q → Finset (Fin q) := fun τ' => Nv.biUnion τ'.color
    have husedCard : ∀ τ' : MultiColoring G m' q,
        (usedColorsAt τ').card = peoEarlierWeight G r m v := by
      intro τ'
      have hdisj :
          Set.Pairwise (Nv : Set I) (fun u₁ u₂ => Disjoint (τ'.color u₁) (τ'.color u₂)) := by
        intro u₁ hu₁ u₂ hu₂ hne
        have hu₁' := (Finset.mem_filter.mp hu₁).2
        have hu₂' := (Finset.mem_filter.mp hu₂).2
        exact τ'.disjoint_of_adj ((hr2 v).2 hu₁' hu₂' hne)
      rw [Finset.card_biUnion (fun u₁ hu₁ u₂ hu₂ hne => hdisj hu₁ hu₂ hne),
        peoEarlierWeight_eq_sum_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hadj : G.Adj u v := (Finset.mem_filter.mp hu).2.2
      rw [τ'.card_eq u, Finsupp.erase_ne hadj.ne]
    let eTotal : MultiColoring G m q ≃
        Σ τ' : MultiColoring G m' q,
          {C : Finset (Fin q) // C ∈ (Finset.univ \ usedColorsAt τ').powersetCard (m v)} :=
      { toFun := fun τ =>
          let τ' : MultiColoring G m' q :=
            { color := fun u => if u = v then ∅ else τ.color u
              card_eq := fun u => by
                split_ifs with hu
                · subst hu; simp [m']
                · rw [τ.card_eq u]; exact (Finsupp.erase_ne hu).symm
              disjoint_of_adj := fun u w hadj => by
                by_cases hu : u = v <;> by_cases hw : w = v
                · exact (hadj.ne (hu.trans hw.symm)).elim
                · simp [hu, Finset.disjoint_empty_left]
                · simp [hw, Finset.disjoint_empty_right]
                · simp [hu, hw, τ.disjoint_of_adj hadj] }
          ⟨τ', ⟨τ.color v, Finset.mem_powersetCard.mpr ⟨fun c hc => by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ c, fun hcU => ?_⟩
            rcases Finset.mem_biUnion.mp hcU with ⟨u, huNv, hcu⟩
            have hadj : G.Adj u v := (Finset.mem_filter.mp huNv).2.2
            have huc : c ∈ τ.color u := by
              change c ∈ (if u = v then ∅ else τ.color u) at hcu
              simpa [hadj.ne] using hcu
            exact Finset.disjoint_left.mp (τ.disjoint_of_adj hadj.symm) hc huc, τ.card_eq v⟩⟩⟩
        invFun := fun ⟨τ', ⟨C, hC⟩⟩ =>
          have hC' := Finset.mem_powersetCard.mp hC
          { color := fun u => if u = v then C else τ'.color u
            card_eq := fun u => by
              split_ifs with hu
              · subst hu; exact hC'.2
              · rw [τ'.card_eq u, Finsupp.erase_ne hu]
            disjoint_of_adj := fun u w hadj => by
              have hdisjC : ∀ x : I, G.Adj x v → Disjoint C (τ'.color x) := fun x hxv => by
                rw [Finset.disjoint_left]
                intro c hc hcx
                have hxnot : x ≠ v := hxv.ne
                by_cases hxm : x ∈ m.support
                · have hrxv : r x v := hvmax x (hm hxm) hxnot
                  have hxNv : x ∈ Nv := Finset.mem_filter.mpr ⟨hxm, hrxv, hxv⟩
                  have hcU : c ∈ usedColorsAt τ' := Finset.mem_biUnion.mpr ⟨x, hxNv, hcx⟩
                  exact (Finset.mem_sdiff.mp (hC'.1 hc)).2 hcU
                · have hxm' : m' x = 0 := by
                    rw [Finsupp.erase_ne hxnot]
                    exact Finsupp.notMem_support_iff.mp hxm
                  have hcard : (τ'.color x).card = 0 := by rw [τ'.card_eq x, hxm']
                  rw [Finset.card_eq_zero.mp hcard] at hcx
                  exact Finset.notMem_empty c hcx
              by_cases hu : u = v <;> by_cases hw : w = v
              · exact (hadj.ne (hu.trans hw.symm)).elim
              · subst hu; simp only [ite_true, ite_false, hw]; exact hdisjC w hadj.symm
              · subst hw; simp only [ite_true, ite_false, hu]; exact (hdisjC u hadj).symm
              · simp only [ite_false, hu, hw]; exact τ'.disjoint_of_adj hadj }
        left_inv := fun τ => by
          ext u c
          by_cases hu : u = v <;> simp [hu]
        right_inv := fun ⟨τ', ⟨C, hC⟩⟩ => by
          let τ'' : MultiColoring G m' q :=
            { color := fun u => if u = v then ∅ else if u = v then C else τ'.color u
              card_eq := fun u => by
                split_ifs with hu
                · subst hu; simp [m']
                · rw [τ'.card_eq u, Finsupp.erase_ne hu]
              disjoint_of_adj := fun u w hadj => by
                by_cases hu : u = v <;> by_cases hw : w = v
                · exact (hadj.ne (hu.trans hw.symm)).elim
                · simp [hu, Finset.disjoint_empty_left]
                · simp [hw, Finset.disjoint_empty_right]
                · simp [hu, hw, τ'.disjoint_of_adj hadj] }
          have hτ'' : τ'' = τ' := by
            ext u c
            by_cases hu : u = v
            · subst hu
              have hcard : (τ'.color u).card = 0 := by
                rw [τ'.card_eq u]
                simp [m']
              simp [τ'', Finset.card_eq_zero.mp hcard]
            · simp [τ'', hu]
          have hheq : ∀ (T : MultiColoring G m' q) (hT : T = τ')
              (D : Finset (Fin q)) (hD : D = C)
              (hmem : D ∈ (Finset.univ \ usedColorsAt T).powersetCard (m v)),
              HEq (⟨D, hmem⟩ : {E : Finset (Fin q) //
                E ∈ (Finset.univ \ usedColorsAt T).powersetCard (m v)})
                (⟨C, hC⟩ : {E : Finset (Fin q) //
                  E ∈ (Finset.univ \ usedColorsAt τ').powersetCard (m v)}) := by
            intro T hT D hD _
            subst hT
            subst hD
            rfl
          refine Sigma.ext hτ'' (hheq τ'' hτ'' _ (by simp) _) }
    let _ : Fintype (MultiColoring G m' q) := Fintype.ofFinite _
    let _ : ∀ τ' : MultiColoring G m' q,
        Fintype {C : Finset (Fin q) //
          C ∈ (Finset.univ \ usedColorsAt τ').powersetCard (m v)} := fun τ' =>
      Fintype.ofFinite _
    have hcardFiber : ∀ τ' : MultiColoring G m' q,
        Fintype.card {C : Finset (Fin q) //
          C ∈ (Finset.univ \ usedColorsAt τ').powersetCard (m v)} =
          (q - peoEarlierWeight G r m v).choose (m v) := by
      intro τ'
      rw [Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        husedCard τ']
    have hcardTotal : Nat.card (MultiColoring G m q) =
        Nat.card (MultiColoring G m' q) * (q - peoEarlierWeight G r m v).choose (m v) := by
      rw [Nat.card_congr eTotal, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [hcardFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
    have hprod_S' :
        ∏ u ∈ S', (q - peoEarlierWeight G r m' u).choose (m' u) =
          ∏ u ∈ S', (q - peoEarlierWeight G r m u).choose (m u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hru : r u v := hvmax u (Finset.mem_erase.mp hu).2 huv
      have hnrv : ¬ r v u := hr1.wf.asymmetric u v hru
      have hm'u : m' u = m u := Finsupp.erase_ne huv
      have hfilt :
          m'.support.filter (fun w => r w u ∧ G.Adj w u) =
            m.support.filter (fun w => r w u ∧ G.Adj w u) := by
        ext w
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, m']
        constructor
        · rintro ⟨hwm', hwu⟩
          have hwv : w ≠ v := fun heq => hnrv (heq ▸ hwu.1)
          rw [Finsupp.erase_ne hwv] at hwm'
          exact ⟨hwm', hwu⟩
        · rintro ⟨hwm, hwu⟩
          have hwv : w ≠ v := fun heq => hnrv (heq ▸ hwu.1)
          exact ⟨by rwa [Finsupp.erase_ne hwv], hwu⟩
      have hpeo : peoEarlierWeight G r m' u = peoEarlierWeight G r m u := by
        rw [peoEarlierWeight_eq_sum_filter, peoEarlierWeight_eq_sum_filter, hfilt]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwv : w ≠ v := fun heq => hnrv (heq ▸ (Finset.mem_filter.mp hw).2.1)
        exact Finsupp.erase_ne hwv
      rw [hm'u, hpeo]
    rw [hcardTotal, ih, hprod_S', mul_comm,
      ← Finset.mul_prod_erase S (fun u => (q - peoEarlierWeight G r m u).choose (m u)) hvS]

/-- Counting proper vertex multi-colorings of a PEO-graph along a perfect elimination ordering. -/
theorem card_multiColoring_of_isPEOOrdering {I : Type*} {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (m : I →₀ ℕ) (q : ℕ) :
    Nat.card (MultiColoring G m q) =
      ∏ v ∈ m.support, (q - peoEarlierWeight G r m v).choose (m v) :=
  card_multiColoring_eq_prod_subset hr m.support.card m.support rfl m Finset.Subset.rfl q

/-- Closed-form polynomial factorization of `generalizedChromaticPoly` for any PEO-graph. -/
theorem generalizedChromaticPoly_of_isPEOOrdering {I : Type*} {G : SimpleGraph I}
    {r : I → I → Prop} (hr : IsPEOOrdering G r) (m : I →₀ ℕ) :
    generalizedChromaticPoly G m =
      ∏ v ∈ m.support,
        (polyChoose (m v)).comp (Polynomial.X - Polynomial.C (peoEarlierWeight G r m v : ℚ)) := by
  classical
  symm
  refine eq_generalizedChromaticPoly_of_eventually_eval_natCast ⟨m.degree, fun q hq => ?_⟩
  rw [card_multiColoring_of_isPEOOrdering hr m q, Nat.cast_prod]
  change Polynomial.evalRingHom (q : ℚ) _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  change ((polyChoose (m v)).comp
    (Polynomial.X - Polynomial.C (peoEarlierWeight G r m v : ℚ))).eval (q : ℚ) = _
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hle : peoEarlierWeight G r m v ≤ q := by
    calc peoEarlierWeight G r m v
        ≤ ∑ u ∈ m.support, m u := by
          rw [peoEarlierWeight_eq_sum_filter]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = m.degree := rfl
      _ ≤ q := hq
  rw [show (q : ℚ) - (peoEarlierWeight G r m v : ℚ) =
      ((q - peoEarlierWeight G r m v : ℕ) : ℚ) by
    rw [Nat.cast_sub hle]]
  rw [eval_polyChoose_natCast]

/-- Evaluation of `generalizedChromaticPoly` on a PEO-graph over any characteristic-zero field. -/
theorem eval_map_generalizedChromaticPoly_of_isPEOOrdering {I : Type*} {F : Type*}
    [Field F] [CharZero F] {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (m : I →₀ ℕ) (q : F) :
    ((generalizedChromaticPoly G m).map (Rat.castHom F)).eval q =
      ∏ v ∈ m.support, Ring.choose (q - (peoEarlierWeight G r m v : F)) (m v) := by
  rw [generalizedChromaticPoly_of_isPEOOrdering hr m, Polynomial.map_prod]
  change Polynomial.evalRingHom q _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  change (((polyChoose (m v)).comp
    (Polynomial.X - Polynomial.C (peoEarlierWeight G r m v : ℚ))).map
      (Rat.castHom F)).eval q = _
  rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    eval_map_polyChoose]
  simp [Rat.castHom]

private lemma ringChoose_neg {F : Type*} [Field F] [CharZero F] (x : F) (k : ℕ) :
    Ring.choose (-x) k = (-1 : F) ^ k * Ring.choose (x + (k : F) - 1) k := by
  rw [Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  push_cast
  rfl

/-- Negative-argument evaluation of `generalizedChromaticPoly` on a PEO-graph (Theorems 3 and 6
in `arXiv:2406.02244v2`), with the exact `(-1)^|m|` sign factor. -/
theorem eval_map_generalizedChromaticPoly_neg_of_isPEOOrdering {I : Type*} {F : Type*}
    [Field F] [CharZero F] {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (m : I →₀ ℕ) (q : F) :
    ((generalizedChromaticPoly G m).map (Rat.castHom F)).eval (-q) =
      (-1 : F) ^ m.degree *
        ∏ v ∈ m.support, Ring.choose (q - 1 + (peoWeight G r m v : F)) (m v) := by
  rw [eval_map_generalizedChromaticPoly_of_isPEOOrdering hr m (-q)]
  have hterm : ∀ v : I,
      Ring.choose (-q - (peoEarlierWeight G r m v : F)) (m v) =
        (-1 : F) ^ (m v) * Ring.choose (q - 1 + (peoWeight G r m v : F)) (m v) := by
    intro v
    rw [show -q - (peoEarlierWeight G r m v : F) = -(q + (peoEarlierWeight G r m v : F)) by ring,
      ringChoose_neg, peoWeight_def, Nat.cast_add]
    congr 2
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

/-- Formula for the coefficient of `x^m` in `I(G, x)^(-q)` on a PEO-graph (Corollaries 1 and 2
in `arXiv:2406.02244v2`). -/
theorem coeff_mvIndepSeriesPow_neg_of_isPEOOrdering {I : Type*} {F : Type*}
    [Field F] [CharZero F] {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (m : I →₀ ℕ) (q : F) :
    MvPowerSeries.coeff m (mvIndepSeriesPow G (-q)) =
      (-1 : F) ^ m.degree *
        ∏ v ∈ m.support, Ring.choose (q - 1 + (peoWeight G r m v : F)) (m v) := by
  rw [coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly,
    eval_map_generalizedChromaticPoly_neg_of_isPEOOrdering hr m q]

/-- Coefficient of `x^m` in the alternating series `I(G, -x)^(-q)` on a PEO-graph. -/
theorem coeff_mvIndepSeriesAltPow_neg_of_isPEOOrdering {I : Type*} {F : Type*}
    [Field F] [CharZero F] {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (m : I →₀ ℕ) (q : F) :
    MvPowerSeries.coeff m (mvIndepSeriesAltPow G (-q)) =
      ∏ v ∈ m.support, Ring.choose (q - 1 + (peoWeight G r m v : F)) (m v) := by
  rw [coeff_mvIndepSeriesAltPow_eq_generalizedChromaticPoly,
    eval_map_generalizedChromaticPoly_neg_of_isPEOOrdering hr m q, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  simp

private lemma isPEOOrdering_pathGraph (n : ℕ) :
    IsPEOOrdering (pathGraph n) (· < ·) := by
  rw [isPEOOrdering_iff]
  refine ⟨inferInstance, fun k => ⟨Set.toFinite _, fun u hu v hv hne => ?_⟩⟩
  have hu' : u.val + 1 = k.val := by
    rcases pathGraph_adj.mp hu.2 with h | h
    · exact h
    · have : u.val < k.val := hu.1; omega
  have hv' : v.val + 1 = k.val := by
    rcases pathGraph_adj.mp hv.2 with h | h
    · exact h
    · have : v.val < k.val := hv.1; omega
  exact (hne (Fin.ext (by omega))).elim

/-- Counterexample showing that the un-signed negative evaluation formula for
`generalizedChromaticPoly` fails on `pathGraph 1` at `m = Finsupp.single 0 1` and `q = 1`. -/
theorem erratum_poegraph_sign_counterexample {F : Type*} [Field F] [CharZero F] :
    ((generalizedChromaticPoly (pathGraph 1) (Finsupp.single (0 : Fin 1) 1)).map
      (Rat.castHom F)).eval (-1) ≠
      ∏ v ∈ (Finsupp.single (0 : Fin 1) 1).support,
        Ring.choose ((1 : F) - 1 + (peoWeight (pathGraph 1) (· < ·)
          (Finsupp.single (0 : Fin 1) 1) v : F))
          ((Finsupp.single (0 : Fin 1) 1) v) := by
  classical
  let m : Fin 1 →₀ ℕ := Finsupp.single (0 : Fin 1) 1
  rw [eval_map_generalizedChromaticPoly_neg_of_isPEOOrdering (isPEOOrdering_pathGraph 1) m (1 : F)]
  have hdeg : m.degree = 1 := by simp [m, Finsupp.degree_single]
  have hsupp : m.support = {(0 : Fin 1)} := Finsupp.support_single (0 : Fin 1) one_ne_zero
  have hpeo : peoWeight (pathGraph 1) (· < ·) m 0 = 1 := by
    rw [peoWeight_def, peoEarlierWeight_eq_sum_filter, hsupp]
    have h0 : m 0 = 1 := by simp [m]
    have hfilt :
        ({0} : Finset (Fin 1)).filter (fun u => u < 0 ∧ (pathGraph 1).Adj u 0) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl hlt
      exact (Fin.not_lt_zero _ hlt).elim
    rw [hfilt, Finset.sum_empty, h0, add_zero]
  rw [hdeg, hsupp, Finset.prod_singleton, hpeo]
  simp only [m, Finsupp.single_eq_same, Nat.cast_one, sub_self, zero_add, pow_one,
    Ring.choose_one_right, mul_one, ne_eq]
  intro h
  have h2 : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := (one_add_one_eq_two).symm
      _ = -1 + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel 1
  exact two_ne_zero h2

/-- Counterexample showing that the un-signed negative-exponent power-series coefficient formula
fails on `pathGraph 1` at `m = Finsupp.single 0 1` and `q = 1`. -/
theorem erratum_keyresultpoegraph_sign_counterexample {F : Type*} [Field F] [CharZero F] :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)
      (mvIndepSeriesPow (F := F) (pathGraph 1) (-1)) ≠
      ∏ v ∈ (Finsupp.single (0 : Fin 1) 1).support,
        Ring.choose ((1 : F) - 1 + (peoWeight (pathGraph 1) (· < ·)
          (Finsupp.single (0 : Fin 1) 1) v : F))
          ((Finsupp.single (0 : Fin 1) 1) v) := by
  rw [coeff_mvIndepSeriesPow_eq_generalizedChromaticPoly]
  exact erratum_poegraph_sign_counterexample

/-! ### Explicit Generalized Chromatic Polynomials for Paths, Stars, and Complete Graphs -/

private lemma isPEOOrdering_infPathGraph :
    IsPEOOrdering infPathGraph (· < ·) := by
  rw [isPEOOrdering_iff]
  refine ⟨inferInstance, fun k =>
    ⟨(Finset.range k).finite_toSet.subset (fun _ h => Finset.mem_range.mpr h.1),
      fun u hu v hv hne => ?_⟩⟩
  have hu' : u + 1 = k := by
    rcases infPathGraph_adj.mp hu.2 with h | h
    · exact h
    · have : u < k := hu.1; omega
  have hv' : v + 1 = k := by
    rcases infPathGraph_adj.mp hv.2 with h | h
    · exact h
    · have : v < k := hv.1; omega
  exact (hne (by omega)).elim

private lemma isPEOOrdering_starGraph {n : ℕ} (hn : 0 < n) :
    IsPEOOrdering (starGraph (⟨0, hn⟩ : Fin n)) (· < ·) := by
  rw [isPEOOrdering_iff]
  refine ⟨inferInstance, fun k => ⟨Set.toFinite _, fun u hu v hv hne => ?_⟩⟩
  have hu0 : u = ⟨0, hn⟩ := by
    rcases starGraph_adj.mp hu.2 with ⟨_, rfl | rfl⟩
    · rfl
    · have hlt : u.val < 0 := hu.1; omega
  have hv0 : v = ⟨0, hn⟩ := by
    rcases starGraph_adj.mp hv.2 with ⟨_, rfl | rfl⟩
    · rfl
    · have hlt : v.val < 0 := hv.1; omega
  exact (hne (hu0.trans hv0.symm)).elim

private lemma isPEOOrdering_infStarGraph :
    IsPEOOrdering infStarGraph (· < ·) := by
  rw [isPEOOrdering_iff]
  refine ⟨inferInstance, fun k =>
    ⟨(Finset.range k).finite_toSet.subset (fun _ h => Finset.mem_range.mpr h.1),
      fun u hu v hv hne => ?_⟩⟩
  have hu0 : u = 0 := by
    rcases infStarGraph_adj.mp hu.2 with ⟨_, rfl | rfl⟩
    · rfl
    · have : u < 0 := hu.1; omega
  have hv0 : v = 0 := by
    rcases infStarGraph_adj.mp hv.2 with ⟨_, rfl | rfl⟩
    · rfl
    · have : v < 0 := hv.1; omega
  exact (hne (hu0.trans hv0.symm)).elim

private lemma isPEOOrdering_completeGraph (n : ℕ) :
    IsPEOOrdering (⊤ : SimpleGraph (Fin n)) (· < ·) :=
  isPEOOrdering_iff.mpr ⟨inferInstance, fun _ => ⟨Set.toFinite _, IsClique.top _⟩⟩

private lemma eval_generalizedChromaticPoly_rat {I : Type*} {G : SimpleGraph I} {r : I → I → Prop}
    (hr : IsPEOOrdering G r) (m : I →₀ ℕ) (q : ℚ) :
    (generalizedChromaticPoly G m).eval q =
      ∏ v ∈ m.support, Ring.choose (q - (peoEarlierWeight G r m v : ℚ)) (m v) := by
  have h := eval_map_generalizedChromaticPoly_of_isPEOOrdering (F := ℚ) hr m q
  have hrat : Rat.castHom ℚ = RingHom.id ℚ := RingHom.ext fun x => Rat.cast_id x
  rw [hrat, Polynomial.map_id] at h
  exact h

/-- Explicit generalized chromatic polynomial evaluation for the finite path graph `pathGraph n`. -/
theorem eval_generalizedChromaticPoly_pathGraph (n : ℕ) (m : Fin n →₀ ℕ) (q : ℚ) :
    (generalizedChromaticPoly (pathGraph n) m).eval q =
      ∏ i : Fin n,
        if h : i.val = 0 then Ring.choose q (m i)
        else Ring.choose (q - (m ⟨i.val - 1, by have := h; omega⟩ : ℚ)) (m i) := by
  classical
  rw [eval_generalizedChromaticPoly_rat (isPEOOrdering_pathGraph n)]
  have hpeo : ∀ i : Fin n,
      Ring.choose (q - (peoEarlierWeight (pathGraph n) (· < ·) m i : ℚ)) (m i) =
        if h : i.val = 0 then Ring.choose q (m i)
        else Ring.choose (q - (m ⟨i.val - 1, by have := h; omega⟩ : ℚ)) (m i) := by
    intro i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]
      rw [peoEarlierWeight_eq_sum_filter]
      have hfilt : m.support.filter (fun u => u < i ∧ (pathGraph n).Adj u i) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlt
        have hltv : u.val < i.val := hlt
        omega
      rw [hfilt, Finset.sum_empty, Nat.cast_zero, sub_zero]
    · simp only [hi, ↓reduceDIte]
      rw [peoEarlierWeight_eq_sum_filter]
      let p : Fin n := ⟨i.val - 1, by omega⟩
      have hsum :
          (∑ u ∈ m.support.filter (fun u => u < i ∧ (pathGraph n).Adj u i), m u) = m p := by
        by_cases hp : p ∈ m.support
        · have hfilt : m.support.filter (fun u => u < i ∧ (pathGraph n).Adj u i) = {p} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hlt, hadj⟩
              rcases pathGraph_adj.mp hadj with h | h
              · exact Fin.ext (by dsimp [p]; omega)
              · have : u.val < i.val := hlt; omega
            · rintro rfl
              refine ⟨hp, ?_, pathGraph_adj.mpr (Or.inl ?_)⟩
              · change p.val < i.val; dsimp [p]; omega
              · dsimp [p]; omega
          rw [hfilt, Finset.sum_singleton]
        · have hfilt : m.support.filter (fun u => u < i ∧ (pathGraph n).Adj u i) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hum hlt hadj
            rcases pathGraph_adj.mp hadj with h | h
            · have hup : u = p := Fin.ext (by dsimp [p]; omega)
              exact hp (hup ▸ hum)
            · have : u.val < i.val := hlt; omega
          rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp hp]
      rw [hsum]
  simp_rw [hpeo]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
  split_ifs <;> simp [hmi]

/-- Generalized chromatic polynomial evaluation for the countably infinite path graph
`infPathGraph`, valid for any `N` bounding `m.support`. -/
theorem eval_generalizedChromaticPoly_infPathGraph (m : ℕ →₀ ℕ) (N : ℕ)
    (hN : ∀ i ∈ m.support, i < N) (q : ℚ) :
    (generalizedChromaticPoly infPathGraph m).eval q =
      ∏ i ∈ Finset.range N,
        if i = 0 then Ring.choose q (m 0) else Ring.choose (q - (m (i - 1) : ℚ)) (m i) := by
  classical
  rw [eval_generalizedChromaticPoly_rat isPEOOrdering_infPathGraph]
  have hpeo : ∀ i : ℕ,
      Ring.choose (q - (peoEarlierWeight infPathGraph (· < ·) m i : ℚ)) (m i) =
        if i = 0 then Ring.choose q (m 0) else Ring.choose (q - (m (i - 1) : ℚ)) (m i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, peoEarlierWeight_eq_sum_filter]
      have hfilt : m.support.filter (fun u => u < 0 ∧ infPathGraph.Adj u 0) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlt; omega
      rw [hfilt, Finset.sum_empty, Nat.cast_zero, sub_zero]
    · simp only [hi, ↓reduceIte, peoEarlierWeight_eq_sum_filter]
      have hsum :
          (∑ u ∈ m.support.filter (fun u => u < i ∧ infPathGraph.Adj u i), m u) = m (i - 1) := by
        by_cases hp : i - 1 ∈ m.support
        · have hfilt : m.support.filter (fun u => u < i ∧ infPathGraph.Adj u i) = {i - 1} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hlt, hadj⟩
              rcases infPathGraph_adj.mp hadj with h | h <;> omega
            · rintro rfl
              exact ⟨hp, by omega, infPathGraph_adj.mpr (Or.inl (by omega))⟩
          rw [hfilt, Finset.sum_singleton]
        · have hfilt : m.support.filter (fun u => u < i ∧ infPathGraph.Adj u i) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hum hlt hadj
            rcases infPathGraph_adj.mp hadj with h | h
            · exact hp (by rw [show i - 1 = u by omega]; exact hum)
            · omega
          rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp hp]
      rw [hsum]
  simp_rw [hpeo]
  refine Finset.prod_subset (fun i hi => Finset.mem_range.mpr (hN i hi)) fun i _ hi => ?_
  have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
  split_ifs with h0
  · subst h0; simp [hmi]
  · simp [hmi]

/-- Counterexample showing that using `N = m.support.card` in the infinite path formula fails
when `m = Finsupp.single 2 1` and `q = 2`. -/
theorem erratum_keyexample_infPath_counterexample :
    (generalizedChromaticPoly infPathGraph (Finsupp.single 2 1)).eval 2 ≠
      ∏ i ∈ Finset.range (Finsupp.single 2 1).support.card,
        if i = 0 then Ring.choose (2 : ℚ) ((Finsupp.single 2 1) 0)
        else Ring.choose ((2 : ℚ) - ((Finsupp.single 2 1) (i - 1) : ℚ))
          ((Finsupp.single 2 1) i) := by
  let m : ℕ →₀ ℕ := Finsupp.single 2 1
  have hN : ∀ i ∈ m.support, i < 3 := by
    intro i hi
    rw [Finsupp.support_single 2 one_ne_zero, Finset.mem_singleton] at hi
    omega
  rw [eval_generalizedChromaticPoly_infPathGraph m 3 hN 2]
  have hcard : m.support.card = 1 := by
    rw [Finsupp.support_single 2 one_ne_zero, Finset.card_singleton]
  rw [hcard, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp [m]

/-- Explicit generalized chromatic polynomial evaluation for the finite star graph
`starGraph ⟨0, hn⟩`. -/
theorem eval_generalizedChromaticPoly_starGraph (n : ℕ) (hn : 0 < n) (m : Fin n →₀ ℕ) (q : ℚ) :
    (generalizedChromaticPoly (starGraph (⟨0, hn⟩ : Fin n)) m).eval q =
      ∏ i : Fin n,
        if i.val = 0 then Ring.choose q (m i) else Ring.choose (q - (m ⟨0, hn⟩ : ℚ)) (m i) := by
  classical
  rw [eval_generalizedChromaticPoly_rat (isPEOOrdering_starGraph hn)]
  have hpeo : ∀ i : Fin n,
      Ring.choose (q - (peoEarlierWeight (starGraph (⟨0, hn⟩ : Fin n)) (· < ·) m i : ℚ)) (m i) =
        if i.val = 0 then Ring.choose q (m i) else Ring.choose (q - (m ⟨0, hn⟩ : ℚ)) (m i) := by
    intro i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, peoEarlierWeight_eq_sum_filter]
      have hfilt :
          m.support.filter (fun u => u < i ∧ (starGraph (⟨0, hn⟩ : Fin n)).Adj u i) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlt
        have hltv : u.val < i.val := hlt
        omega
      rw [hfilt, Finset.sum_empty, Nat.cast_zero, sub_zero]
    · simp only [hi, ↓reduceIte, peoEarlierWeight_eq_sum_filter]
      let z : Fin n := ⟨0, hn⟩
      have hsum :
          (∑ u ∈ m.support.filter (fun u => u < i ∧ (starGraph z).Adj u i), m u) = m z := by
        by_cases hz : z ∈ m.support
        · have hfilt : m.support.filter (fun u => u < i ∧ (starGraph z).Adj u i) = {z} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, _, hadj⟩
              rcases starGraph_adj.mp hadj with ⟨_, rfl | rfl⟩
              · rfl
              · exact (hi rfl).elim
            · rintro rfl
              refine ⟨hz, ?_, starGraph_adj.mpr ⟨fun h => hi (congrArg Fin.val h.symm), Or.inl rfl⟩⟩
              change (0 : ℕ) < i.val
              omega
          rw [hfilt, Finset.sum_singleton]
        · have hfilt : m.support.filter (fun u => u < i ∧ (starGraph z).Adj u i) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hum _ hadj
            rcases starGraph_adj.mp hadj with ⟨_, rfl | rfl⟩
            · exact hz hum
            · exact hi rfl
          rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp hz]
      rw [hsum]
  simp_rw [hpeo]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
  split_ifs <;> simp [hmi]

/-- Generalized chromatic polynomial evaluation for the countably infinite star graph
`infStarGraph`, valid for any `N` bounding `m.support`. -/
theorem eval_generalizedChromaticPoly_infStarGraph (m : ℕ →₀ ℕ) (N : ℕ)
    (hN : ∀ i ∈ m.support, i < N) (q : ℚ) :
    (generalizedChromaticPoly infStarGraph m).eval q =
      ∏ i ∈ Finset.range N,
        if i = 0 then Ring.choose q (m 0) else Ring.choose (q - (m 0 : ℚ)) (m i) := by
  classical
  rw [eval_generalizedChromaticPoly_rat isPEOOrdering_infStarGraph]
  have hpeo : ∀ i : ℕ,
      Ring.choose (q - (peoEarlierWeight infStarGraph (· < ·) m i : ℚ)) (m i) =
        if i = 0 then Ring.choose q (m 0) else Ring.choose (q - (m 0 : ℚ)) (m i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, peoEarlierWeight_eq_sum_filter]
      have hfilt : m.support.filter (fun u => u < 0 ∧ infStarGraph.Adj u 0) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlt; omega
      rw [hfilt, Finset.sum_empty, Nat.cast_zero, sub_zero]
    · simp only [hi, ↓reduceIte, peoEarlierWeight_eq_sum_filter]
      have hsum :
          (∑ u ∈ m.support.filter (fun u => u < i ∧ infStarGraph.Adj u i), m u) = m 0 := by
        by_cases hz : (0 : ℕ) ∈ m.support
        · have hfilt : m.support.filter (fun u => u < i ∧ infStarGraph.Adj u i) = {0} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, _, hadj⟩
              rcases infStarGraph_adj.mp hadj with ⟨_, rfl | rfl⟩
              · rfl
              · exact (hi rfl).elim
            · rintro rfl
              exact ⟨hz, by omega, infStarGraph_adj.mpr ⟨fun h => hi h.symm, Or.inl rfl⟩⟩
          rw [hfilt, Finset.sum_singleton]
        · have hfilt : m.support.filter (fun u => u < i ∧ infStarGraph.Adj u i) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hum _ hadj
            rcases infStarGraph_adj.mp hadj with ⟨_, rfl | rfl⟩
            · exact hz hum
            · exact hi rfl
          rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp hz]
      rw [hsum]
  simp_rw [hpeo]
  refine Finset.prod_subset (fun i hi => Finset.mem_range.mpr (hN i hi)) fun i _ hi => ?_
  have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
  split_ifs with h0
  · subst h0; simp [hmi]
  · simp [hmi]

/-- Counterexample showing that using `N = m.support.card` in the infinite star formula fails
when `m = Finsupp.single 2 1` and `q = 2`. -/
theorem erratum_keyexample_infStar_counterexample :
    (generalizedChromaticPoly infStarGraph (Finsupp.single 2 1)).eval 2 ≠
      ∏ i ∈ Finset.range (Finsupp.single 2 1).support.card,
        if i = 0 then Ring.choose (2 : ℚ) ((Finsupp.single 2 1) 0)
        else Ring.choose ((2 : ℚ) - ((Finsupp.single 2 1) 0 : ℚ))
          ((Finsupp.single 2 1) i) := by
  let m : ℕ →₀ ℕ := Finsupp.single 2 1
  have hN : ∀ i ∈ m.support, i < 3 := by
    intro i hi
    rw [Finsupp.support_single 2 one_ne_zero, Finset.mem_singleton] at hi
    omega
  rw [eval_generalizedChromaticPoly_infStarGraph m 3 hN 2]
  have hcard : m.support.card = 1 := by
    rw [Finsupp.support_single 2 one_ne_zero, Finset.card_singleton]
  rw [hcard, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp [m]

/-- Explicit generalized chromatic polynomial evaluation for the complete graph on `Fin n`. -/
theorem eval_generalizedChromaticPoly_completeGraph (n : ℕ) (m : Fin n →₀ ℕ) (q : ℚ) :
    (generalizedChromaticPoly (⊤ : SimpleGraph (Fin n)) m).eval q =
      ∏ i : Fin n,
        Ring.choose (q - (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), (m j : ℚ)))
          (m i) := by
  classical
  rw [eval_generalizedChromaticPoly_rat (isPEOOrdering_completeGraph n)]
  have hpeo : ∀ i : Fin n,
      (peoEarlierWeight (⊤ : SimpleGraph (Fin n)) (· < ·) m i : ℚ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), (m j : ℚ) := by
    intro i
    rw [peoEarlierWeight_eq_sum_filter, ← Nat.cast_sum]
    congr 1
    rw [Finset.filter_congr_decidable (s := Finset.univ) (p := fun j : Fin n => j < i)]
    have hsub :
        m.support.filter (fun u => u < i ∧ (⊤ : SimpleGraph (Fin n)).Adj u i) ⊆
          Finset.univ.filter (fun j : Fin n => j < i) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
    refine Finset.sum_subset hsub fun u hu hnu => ?_
    have hlt : u < i := (Finset.mem_filter.mp hu).2
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj u i := (top_adj u i).mpr (ne_of_lt hlt)
    by_contra hmu
    exact hnu (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hmu, hlt, hadj⟩)
  simp_rw [hpeo]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [hmi]

/-! ### Chordal Graphs Imply Horn Hypergeometricity -/

private lemma ringChoose_add_nat_ne_zero {F : Type*} [Field F] [CharZero F]
    {q : F} (hq : ∀ d : ℕ, q ≠ -(d : F)) (e k : ℕ) :
    Ring.choose (q - 1 + ((k + e : ℕ) : F)) k ≠ 0 := by
  rw [ringChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [Finset.mem_range] at hj
  have hk : (k : F) = ((k - 1 - j : ℕ) : F) + 1 + (j : F) := by
    exact_mod_cast (by omega : k = (k - 1 - j) + 1 + j)
  have hEq : q - 1 + ((k + e : ℕ) : F) - (j : F) = q + ((e + (k - 1 - j) : ℕ) : F) := by
    push_cast
    rw [hk]
    ring
  rw [hEq]
  intro hzero
  exact hq (e + (k - 1 - j)) (eq_neg_iff_add_eq_zero.mpr hzero)

private lemma ringChoose_add_one_succ {F : Type*} [Field F] [CharZero F] (x : F) (k : ℕ) :
    Ring.choose (x + 1) (k + 1) * ((k + 1 : ℕ) : F) = (x + 1) * Ring.choose x k := by
  rw [ringChoose_eq_descPochhammer_div, ringChoose_eq_descPochhammer_div,
    descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_right]
  have h1 : ((k + 1).factorial : F) = ((k + 1 : ℕ) : F) * (k.factorial : F) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [h1]
  field_simp

private lemma ringChoose_add_one_same {F : Type*} [Field F] [CharZero F] (x : F) (k : ℕ) :
    Ring.choose (x + 1) k * (x + 1 - (k : F)) = (x + 1) * Ring.choose x k := by
  rw [ringChoose_eq_descPochhammer_div, ringChoose_eq_descPochhammer_div]
  have hkf : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc : (descPochhammer F k).eval (x + 1) * (x + 1 - (k : F)) =
      (x + 1) * (descPochhammer F k).eval x := by
    rw [← descPochhammer_succ_eval, descPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, add_sub_cancel_right]
  rw [div_mul_eq_mul_div, hdesc, mul_div_assoc]

private noncomputable def restrictFinsupp {I : Type*} (S : Finset I) (m : I →₀ ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : S => m j.1)

private lemma restrictFinsupp_apply {I : Type*} (S : Finset I) (m : I →₀ ℕ) (j : S) :
    restrictFinsupp S m j = m j.1 := by
  simp [restrictFinsupp]

private lemma mapDomain_restrictFinsupp {I : Type*} {S : Finset I} {m : I →₀ ℕ}
    (hm : m.support ⊆ S) :
    (restrictFinsupp S m).mapDomain Subtype.val = m := by
  classical
  ext i
  by_cases hi : i ∈ S
  · change (Finsupp.mapDomain Subtype.val (restrictFinsupp S m)) ((Subtype.val : S → I) ⟨i, hi⟩) =
      m i
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, restrictFinsupp_apply]
  · have hnot : i ∉ Set.range (Subtype.val : S → I) := by
      rintro ⟨j, rfl⟩
      exact hi j.2
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    exact (Finsupp.notMem_support_iff.mp fun him => hi (hm him)).symm

private lemma coeff_mvIndepSeriesPow_neg_of_finite_peo {S : Type*} {F : Type*} [Fintype S]
    [Field F] [CharZero F] {H : SimpleGraph S} {r : S → S → Prop} (hr : IsPEOOrdering H r)
    (mS : S →₀ ℕ) (q : F) :
    MvPowerSeries.coeff mS (mvIndepSeriesPow H (-q)) =
      (-1 : F) ^ mS.degree *
        ∏ v : S, Ring.choose (q - 1 + (peoWeight H r mS v : F)) (mS v) := by
  rw [coeff_mvIndepSeriesPow_neg_of_isPEOOrdering hr mS q]
  congr 1
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
  rw [Finsupp.notMem_support_iff.mp hv, Ring.choose_zero_right]

private lemma peoEarlierWeight_eq_sum_univ {S : Type*} [Fintype S] (H : SimpleGraph S)
    (r : S → S → Prop) (mS : S →₀ ℕ) (v : S) [DecidablePred fun u => r u v ∧ H.Adj u v] :
    peoEarlierWeight H r mS v =
      ∑ u ∈ Finset.univ.filter (fun u => r u v ∧ H.Adj u v), mS u := by
  rw [peoEarlierWeight_eq_sum_filter]
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun u hu hnu => ?_
  rw [Finset.mem_filter] at hu hnu
  by_contra hmu
  exact hnu ⟨Finsupp.mem_support_iff.mpr hmu, hu.2⟩

/-- For any chordal simple graph `G` (finite or infinite) and any `q ∉ -ℤ_+`, the formal power
series `I(G, x)^(-q)` satisfies the strong subset Horn hypergeometric property. -/
theorem isChordal_imp_isHornHypergeometricSubset {I : Type*} {F : Type*} [Field F] [CharZero F]
    {G : SimpleGraph I} (hG : G.IsChordal) (q : F) (hq : ∀ d : ℕ, q ≠ -(d : F)) :
    IsHornHypergeometricSubset (mvIndepSeriesPow G (-q)) := by
  classical
  have hnonzero : ∀ m : I →₀ ℕ, MvPowerSeries.coeff m (mvIndepSeriesPow G (-q)) ≠ 0 := by
    intro m
    let S : Finset I := m.support
    let H : SimpleGraph S := G.induce (S : Set I)
    have hHchord : H.IsChordal := hG.induce (S : Set I)
    obtain ⟨r, hr⟩ := isPEOGraph_iff.mp ((isChordal_iff_isPEOGraph_of_finite H).mp hHchord)
    let mS : S →₀ ℕ := restrictFinsupp S m
    let emb : H ↪g G := SimpleGraph.Embedding.induce (S : Set I)
    have hmap : mS.mapDomain emb = m := mapDomain_restrictFinsupp Finset.Subset.rfl
    rw [← hmap, coeff_mvIndepSeriesPow_mapDomain_embedding emb,
      coeff_mvIndepSeriesPow_neg_of_isPEOOrdering hr mS q]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    rw [peoWeight_def]
    exact ringChoose_add_nat_ne_zero hq (peoEarlierWeight H r mS v) (mS v)
  rw [isHornHypergeometricSubset_iff]
  refine ⟨hnonzero, fun S i hi => ?_⟩
  let H : SimpleGraph S := G.induce (S : Set I)
  have hHchord : H.IsChordal := hG.induce (S : Set I)
  obtain ⟨r, hr⟩ := isPEOGraph_iff.mp ((isChordal_iff_isPEOGraph_of_finite H).mp hHchord)
  let iS : S := ⟨i, hi⟩
  let N : S → Finset S := fun v => Finset.univ.filter (fun u => r u v ∧ H.Adj u v)
  let Nafter : Finset S := Finset.univ.filter (fun v => r iS v ∧ H.Adj iS v)
  let E : S → MvPolynomial S F := fun v => ∑ u ∈ N v, MvPolynomial.X u
  let A : S → MvPolynomial S F := fun v => MvPolynomial.X v + E v
  let P : MvPolynomial S F :=
    (-1) * (MvPolynomial.C q + A iS) * ∏ v ∈ Nafter, (MvPolynomial.C q + A v)
  let Q : MvPolynomial S F :=
    (MvPolynomial.X iS + 1) * ∏ v ∈ Nafter, (MvPolynomial.C q + E v)
  refine ⟨P, Q, fun m hm => ?_⟩
  let x : S → F := fun j => (m j.1 : F)
  let mS : S →₀ ℕ := restrictFinsupp S m
  let mS' : S →₀ ℕ := mS + Finsupp.single iS 1
  have hevalE : ∀ v : S, MvPolynomial.eval x (E v) = (peoEarlierWeight H r mS v : F) := by
    intro v
    dsimp [E]
    rw [map_sum, peoEarlierWeight_eq_sum_univ]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.eval_X, restrictFinsupp_apply]
  have hevalA : ∀ v : S, MvPolynomial.eval x (A v) = (peoWeight H r mS v : F) := by
    intro v
    dsimp [A]
    rw [map_add, MvPolynomial.eval_X, hevalE v, peoWeight_def, Nat.cast_add,
      restrictFinsupp_apply]
  have hQne : MvPolynomial.eval x Q ≠ 0 := by
    dsimp [Q]
    rw [map_mul, map_add, MvPolynomial.eval_X, map_one, map_prod]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    · have hcast : (m i : F) + 1 = ((m i + 1 : ℕ) : F) := by push_cast; ring
      change x iS + 1 ≠ 0
      rw [show x iS = (m i : F) from rfl, hcast]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m i))
    · rw [map_add, MvPolynomial.eval_C, hevalE v]
      intro hz
      exact hq (peoEarlierWeight H r mS v) (eq_neg_iff_add_eq_zero.mpr hz)
  refine ⟨hQne, ?_⟩
  let emb : H ↪g G := SimpleGraph.Embedding.induce (S : Set I)
  have hmap : mS.mapDomain emb = m := mapDomain_restrictFinsupp hm
  have hmap' : mS'.mapDomain emb = m + Finsupp.single i 1 := by
    dsimp [mS']
    rw [Finsupp.mapDomain_add, hmap, Finsupp.mapDomain_single]
    rfl
  have hc₀ : MvPowerSeries.coeff m (mvIndepSeriesPow G (-q)) =
      (-1 : F) ^ mS.degree * ∏ v : S, Ring.choose (q - 1 + (peoWeight H r mS v : F)) (mS v) := by
    rw [← hmap, coeff_mvIndepSeriesPow_mapDomain_embedding emb,
      coeff_mvIndepSeriesPow_neg_of_finite_peo hr mS q]
  have hc₁ : MvPowerSeries.coeff (m + Finsupp.single i 1) (mvIndepSeriesPow G (-q)) =
      (-1 : F) ^ mS'.degree *
        ∏ v : S, Ring.choose (q - 1 + (peoWeight H r mS' v : F)) (mS' v) := by
    rw [← hmap', coeff_mvIndepSeriesPow_mapDomain_embedding emb,
      coeff_mvIndepSeriesPow_neg_of_finite_peo hr mS' q]
  have hc₀ne : MvPowerSeries.coeff m (mvIndepSeriesPow G (-q)) ≠ 0 := hnonzero m
  rw [div_eq_div_iff hc₀ne hQne, hc₀, hc₁]
  have hmS'i : mS' iS = mS iS + 1 := by simp [mS']
  have hmS'ne : ∀ v : S, v ≠ iS → mS' v = mS v := by
    intro v hv
    simp [mS', hv.symm]
  have hpeo_iS : peoWeight H r mS' iS = peoWeight H r mS iS + 1 := by
    rw [peoWeight_def, peoWeight_def, peoEarlierWeight_eq_sum_univ, peoEarlierWeight_eq_sum_univ]
    have hsum : (∑ u ∈ N iS, mS' u) = ∑ u ∈ N iS, mS u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hadj : H.Adj u iS := (Finset.mem_filter.mp hu).2.2
      exact hmS'ne u hadj.ne
    rw [hmS'i, hsum]
    dsimp only [N]
    omega
  have hpeo_after : ∀ v ∈ Nafter, peoWeight H r mS' v = peoWeight H r mS v + 1 := by
    intro v hv
    have hvi : v ≠ iS := (Finset.mem_filter.mp hv).2.2.ne.symm
    have hiSN : iS ∈ N v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    rw [peoWeight_def, peoWeight_def, peoEarlierWeight_eq_sum_univ, peoEarlierWeight_eq_sum_univ]
    have hsum : (∑ u ∈ N v, mS' u) = (∑ u ∈ N v, mS u) + 1 := by
      rw [← Finset.add_sum_erase (N v) mS' hiSN, ← Finset.add_sum_erase (N v) mS hiSN]
      have hrest : (∑ u ∈ (N v).erase iS, mS' u) = ∑ u ∈ (N v).erase iS, mS u :=
        Finset.sum_congr rfl fun u hu => hmS'ne u (Finset.mem_erase.mp hu).1
      rw [hmS'i, hrest]
      omega
    rw [hmS'ne v hvi, hsum]
    dsimp only [N]
    omega
  have hpeo_other : ∀ v : S, v ≠ iS → v ∉ Nafter → peoWeight H r mS' v = peoWeight H r mS v := by
    intro v hv hn
    rw [peoWeight_def, peoWeight_def, peoEarlierWeight_eq_sum_univ, peoEarlierWeight_eq_sum_univ]
    have hsum : (∑ u ∈ N v, mS' u) = ∑ u ∈ N v, mS u := by
      refine Finset.sum_congr rfl fun u hu => hmS'ne u fun heq => ?_
      subst heq
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
    rw [hmS'ne v hv, hsum]
  let f : S → F := fun v => Ring.choose (q - 1 + (peoWeight H r mS v : F)) (mS v)
  let f' : S → F := fun v => Ring.choose (q - 1 + (peoWeight H r mS' v : F)) (mS' v)
  have hNafter_sub : Nafter ⊆ Finset.univ.erase iS := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.2.ne.symm, Finset.mem_univ v⟩
  have hsplit_f : ∏ v : S, f v =
      f iS * ((∏ v ∈ (Finset.univ.erase iS) \ Nafter, f v) * ∏ v ∈ Nafter, f v) := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ iS), Finset.prod_sdiff hNafter_sub]
  have hsplit_f' : ∏ v : S, f' v =
      f' iS * ((∏ v ∈ (Finset.univ.erase iS) \ Nafter, f' v) * ∏ v ∈ Nafter, f' v) := by
    rw [← Finset.mul_prod_erase Finset.univ f' (Finset.mem_univ iS), Finset.prod_sdiff hNafter_sub]
  have hother : ∏ v ∈ (Finset.univ.erase iS) \ Nafter, f' v =
      ∏ v ∈ (Finset.univ.erase iS) \ Nafter, f v := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' := Finset.mem_sdiff.mp hv
    have hvi : v ≠ iS := (Finset.mem_erase.mp hv'.1).1
    dsimp [f', f]
    rw [hmS'ne v hvi, hpeo_other v hvi hv'.2]
  have hiS_step : f' iS * ((mS iS : F) + 1) = (q + (peoWeight H r mS iS : F)) * f iS := by
    dsimp [f', f]
    rw [hmS'i, hpeo_iS, Nat.cast_add, Nat.cast_one,
      show q - 1 + ((peoWeight H r mS iS : F) + 1) =
        (q - 1 + (peoWeight H r mS iS : F)) + 1 by ring]
    have hstep := ringChoose_add_one_succ (q - 1 + (peoWeight H r mS iS : F)) (mS iS)
    push_cast at hstep
    rw [show q - 1 + (peoWeight H r mS iS : F) + 1 = q + (peoWeight H r mS iS : F) by ring] at hstep
    rw [show q - 1 + (peoWeight H r mS iS : F) + 1 = q + (peoWeight H r mS iS : F) by ring]
    exact hstep
  have hafter_step :
      (∏ v ∈ Nafter, f' v) * (∏ v ∈ Nafter, (q + (peoEarlierWeight H r mS v : F))) =
        (∏ v ∈ Nafter, (q + (peoWeight H r mS v : F))) * (∏ v ∈ Nafter, f v) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvi : v ≠ iS := (Finset.mem_filter.mp hv).2.2.ne.symm
    dsimp [f', f]
    rw [hmS'ne v hvi, hpeo_after v hv, Nat.cast_add, Nat.cast_one,
      show q - 1 + ((peoWeight H r mS v : F) + 1) =
        (q - 1 + (peoWeight H r mS v : F)) + 1 by ring]
    have hstep := ringChoose_add_one_same (q - 1 + (peoWeight H r mS v : F)) (mS v)
    have hsub : q - 1 + (peoWeight H r mS v : F) + 1 - (mS v : F) =
        q + (peoEarlierWeight H r mS v : F) := by
      rw [peoWeight_def, Nat.cast_add]; ring
    rw [hsub, show q - 1 + (peoWeight H r mS v : F) + 1 =
      q + (peoWeight H r mS v : F) by ring] at hstep
    rw [show q - 1 + (peoWeight H r mS v : F) + 1 = q + (peoWeight H r mS v : F) by ring]
    exact hstep
  have hdeg : mS'.degree = mS.degree + 1 := by
    dsimp [mS']
    rw [map_add, Finsupp.degree_single]
  have hevalP : MvPolynomial.eval x P =
      (-1 : F) * (q + (peoWeight H r mS iS : F)) *
        ∏ v ∈ Nafter, (q + (peoWeight H r mS v : F)) := by
    dsimp [P]
    rw [map_mul, map_mul, map_neg, map_one, map_add, MvPolynomial.eval_C, hevalA iS, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_add, MvPolynomial.eval_C, hevalA v]
  have hevalQ : MvPolynomial.eval x Q =
      ((mS iS : F) + 1) * ∏ v ∈ Nafter, (q + (peoEarlierWeight H r mS v : F)) := by
    dsimp [Q]
    rw [map_mul, map_add, MvPolynomial.eval_X, map_one, map_prod, restrictFinsupp_apply]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_add, MvPolynomial.eval_C, hevalE v]
  change (-1 : F) ^ mS'.degree * (∏ v : S, f' v) * MvPolynomial.eval x Q =
    MvPolynomial.eval x P * ((-1 : F) ^ mS.degree * ∏ v : S, f v)
  rw [hdeg, pow_succ', hsplit_f', hsplit_f, hother, hevalP, hevalQ]
  calc (-1 * (-1 : F) ^ mS.degree) *
          (f' iS * ((∏ v ∈ (Finset.univ.erase iS) \ Nafter, f v) * ∏ v ∈ Nafter, f' v)) *
          (((mS iS : F) + 1) * ∏ v ∈ Nafter, (q + (peoEarlierWeight H r mS v : F)))
      = (-1 : F) * (-1 : F) ^ mS.degree * (f' iS * ((mS iS : F) + 1)) *
          ((∏ v ∈ (Finset.univ.erase iS) \ Nafter, f v) *
            ((∏ v ∈ Nafter, f' v) * ∏ v ∈ Nafter, (q + (peoEarlierWeight H r mS v : F)))) := by
          ring
    _ = (-1 : F) * (-1 : F) ^ mS.degree * ((q + (peoWeight H r mS iS : F)) * f iS) *
          ((∏ v ∈ (Finset.univ.erase iS) \ Nafter, f v) *
            ((∏ v ∈ Nafter, (q + (peoWeight H r mS v : F))) * ∏ v ∈ Nafter, f v)) := by
          rw [hiS_step, hafter_step]
    _ = ((-1 : F) * (q + (peoWeight H r mS iS : F)) *
            ∏ v ∈ Nafter, (q + (peoWeight H r mS v : F))) *
          ((-1 : F) ^ mS.degree *
            (f iS * ((∏ v ∈ (Finset.univ.erase iS) \ Nafter, f v) * ∏ v ∈ Nafter, f v))) := by
          ring

/-- For any chordal simple graph `G` (finite or infinite) and any `q ∉ -ℤ_+`, the formal power
series `I(G, x)^(-q)` is Horn hypergeometric. -/
theorem isChordal_imp_isHornHypergeometric {I : Type*} {F : Type*} [Field F] [CharZero F]
    {G : SimpleGraph I} (hG : G.IsChordal) (q : F) (hq : ∀ d : ℕ, q ≠ -(d : F)) :
    IsHornHypergeometric (mvIndepSeriesPow G (-q)) :=
  (isChordal_imp_isHornHypergeometricSubset hG q hq).toIsHornHypergeometric

/-- For any PEO-graph `G` and any `q ∉ -ℤ_+`, the formal power series `I(G, x)^(-q)` is Horn
hypergeometric. -/
theorem isPEOGraph_imp_isHornHypergeometric {I : Type*} {F : Type*} [Field F] [CharZero F]
    {G : SimpleGraph I} (hG : IsPEOGraph G) (q : F) (hq : ∀ d : ℕ, q ≠ -(d : F)) :
    IsHornHypergeometric (mvIndepSeriesPow G (-q)) :=
  isChordal_imp_isHornHypergeometric hG.isChordal q hq

end Papers.arxiv_2406_02244

end
