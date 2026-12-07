module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17819.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Clique Blowups, Class `\mathcal{C}`, Geißer's Bound, and `\chi`-Binding Functions

Definitions and proofs for clique blowups (`cliqueBlowup`), perfection of $P_4$-blowups, class
$\mathcal{C}$ (`InClassC`) and its $(P_2+P_3, \mathrm{gem})$-freeness, Geißer's chromatic bound
$\chi(G) \le \lceil(5\omega(G)-1)/4\rceil$ for $G \in \mathcal{C}$, the optimal $\chi$-binding
function `optChiBound`, the extremal subclass `InClassCAt`, and general $\chi$-binding function
definitions from Arnab Char and T. Karthick, *An optimal chromatic bound for ($P_2+P_3$,
gem)-free graphs* (`arXiv:2405.17819`,
`P2P3-Gem-27-05-Final.tex`, Section 1).

## Main declarations

- `cliqueBlowup`, `cliqueNum_cliqueBlowup_pathFour`, `colorable_cliqueBlowup_pathFour`,
  `chromaticNumber_cliqueBlowup_pathFour_eq_cliqueNum`, `isPerfect_cliqueBlowup_pathFour`.
- `InClassC`, `InClassC.isP2P3GemFree`, `cliqueNum_cliqueBlowup_cycleFive`,
  `colorable_cliqueBlowup_cycleFive`, `InClassC.chromaticNumber_le`.
- `optChiBound`, `InClassCAt`, `IsChiBindingFunction`, `IsSmallestChiBindingFunction`,
  `IsSmallestChiBindingFunction.of_attainment`.

## Source correspondence

- **Section 1, lines 66–80**: `IsChiBindingFunction`, `IsSmallestChiBindingFunction`.
- **Section 1, lines 96–108**: `cliqueBlowup`, `InClassC`, `InClassC.isP2P3GemFree`,
  `colorable_cliqueBlowup_cycleFive`, `InClassC.chromaticNumber_le`.
- **Section 1, lines 131–134 & 161–165**: `optChiBound`, `InClassCAt`.
- **Section 3, Lemma 5**: `isPerfect_cliqueBlowup_pathFour`,
  `InClassC.chromaticNumber_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### Clique Blowups, Class `\mathcal{C}`, Geißer's Bound, and `\chi`-Binding Functions -/

section CliqueBlowupAndClassC

/-- The clique blowup `B⟨K_{t_0}, …, K_{t_{n-1}}⟩` obtained by substituting a complete graph
`⊤ : SimpleGraph (Fin (t i))` at each vertex `i : Fin n` of `B`. -/
@[expose] def cliqueBlowup {n : ℕ} (B : SimpleGraph (Fin n)) (t : Fin n → ℕ) :
    SimpleGraph (Σ i : Fin n, Fin (t i)) :=
  B.subst (fun i ↦ (⊤ : SimpleGraph (Fin (t i))))

lemma cliqueBlowup_def {n : ℕ} (B : SimpleGraph (Fin n)) (t : Fin n → ℕ) :
    cliqueBlowup B t = B.subst (fun i ↦ (⊤ : SimpleGraph (Fin (t i)))) := rfl

instance instDecidableRelCliqueBlowup {n : ℕ} (B : SimpleGraph (Fin n))
    [DecidableRel B.Adj] (t : Fin n → ℕ) : DecidableRel (cliqueBlowup B t).Adj :=
  SimpleGraph.instDecidableRelSubstAdj B (fun i ↦ (⊤ : SimpleGraph (Fin (t i))))

@[simp]
lemma cliqueBlowup_adj_mk_same {n : ℕ} {B : SimpleGraph (Fin n)} {t : Fin n → ℕ}
    {i : Fin n} {u v : Fin (t i)} :
    (cliqueBlowup B t).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ u ≠ v := by
  simp [cliqueBlowup_def]

@[simp]
lemma cliqueBlowup_adj_mk_of_ne {n : ℕ} {B : SimpleGraph (Fin n)} {t : Fin n → ℕ}
    {i j : Fin n} (hij : i ≠ j) {u : Fin (t i)} {v : Fin (t j)} :
    (cliqueBlowup B t).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.Adj i j := by
  simp [cliqueBlowup_def, hij]

lemma cliqueBlowup_adj {n : ℕ} {B : SimpleGraph (Fin n)} {t : Fin n → ℕ}
    {x y : Σ i : Fin n, Fin (t i)} :
    (cliqueBlowup B t).Adj x y ↔
      (x.1 = y.1 ∧ x ≠ y) ∨ (x.1 ≠ y.1 ∧ B.Adj x.1 y.1) := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [Sigma.ext_iff]
  · simp [hij]

/-- Helper: constructing an `IsNClique` on the union of two adjacent fibers of a clique
blowup. -/
private lemma isNClique_pair_fibers {n : ℕ} {B : SimpleGraph (Fin n)} {t : Fin n → ℕ}
    {i j : Fin n} (hij : B.Adj i j) :
    (cliqueBlowup B t).IsNClique (t i + t j)
      (Finset.univ.image (Sigma.mk i) ∪ Finset.univ.image (Sigma.mk j)) := by
  classical
  have hne : i ≠ j := B.ne_of_adj hij
  have hdisj : Disjoint
      (Finset.univ.image (fun u : Fin (t i) ↦ (⟨i, u⟩ : Σ k : Fin n, Fin (t k))))
      (Finset.univ.image (fun u : Fin (t j) ↦ (⟨j, u⟩ : Σ k : Fin n, Fin (t k)))) := by
    rw [Finset.disjoint_left]
    rintro ⟨k, u⟩ h1 h2
    obtain ⟨_, _, h1eq⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2eq⟩ := Finset.mem_image.mp h2
    have hki : i = k := congrArg Sigma.fst h1eq
    have hkj : j = k := congrArg Sigma.fst h2eq
    exact hne (hki.trans hkj.symm)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hx hy
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases hy with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · simp only [cliqueBlowup_adj_mk_same]
      exact fun huv ↦ hxy (congrArg (Sigma.mk i) huv)
    · exact (cliqueBlowup_adj_mk_of_ne hne).mpr hij
    · exact (cliqueBlowup_adj_mk_of_ne hne.symm).mpr hij.symm
    · simp only [cliqueBlowup_adj_mk_same]
      exact fun huv ↦ hxy (congrArg (Sigma.mk j) huv)
  · rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Exact clique number of a clique blowup of `pathGraph 4`. -/
theorem cliqueNum_cliqueBlowup_pathFour (t : Fin 4 → ℕ) :
    (cliqueBlowup (pathGraph 4) t).cliqueNum =
      max (t 0 + t 1) (max (t 1 + t 2) (t 2 + t 3)) := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cliqueBlowup (pathGraph 4) t).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    let f0 := s.filter (fun x ↦ x.1 = 0)
    let f1 := s.filter (fun x ↦ x.1 = 1)
    let f2 := s.filter (fun x ↦ x.1 = 2)
    let f3 := s.filter (fun x ↦ x.1 = 3)
    have hcard_le : ∀ (i : Fin 4), (s.filter (fun x ↦ x.1 = i)).card ≤ t i := fun i ↦ by
      let g : { x // x ∈ s.filter (fun x ↦ x.1 = i) } → Fin (t i) := fun x ↦
        (Finset.mem_filter.mp x.2).2 ▸ x.1.2
      have hg : Injective g := by
        rintro ⟨⟨a, u⟩, ha⟩ ⟨⟨b, v⟩, hb⟩ h
        have ha' : a = i := (Finset.mem_filter.mp ha).2
        have hb' : b = i := (Finset.mem_filter.mp hb).2
        subst ha'; subst hb'
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq h))
      have hle := Fintype.card_le_of_injective g hg
      simpa only [Fintype.card_coe, Fintype.card_fin] using hle
    have h02 : f0 = ∅ ∨ f2 = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := hne.1
      obtain ⟨y, hy⟩ := hne.2
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      have hxy : x ≠ y := fun h ↦ by
        have := hx'.2.symm.trans ((congrArg Sigma.fst h).trans hy'.2); contradiction
      have hadj := hs.isClique hx'.1 hy'.1 hxy
      rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨heq, _⟩ | ⟨_, hpath⟩
      · have := hx'.2.symm.trans (heq.trans hy'.2); contradiction
      · rw [hx'.2, hy'.2] at hpath; exact absurd hpath (by decide)
    have h03 : f0 = ∅ ∨ f3 = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := hne.1
      obtain ⟨y, hy⟩ := hne.2
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      have hxy : x ≠ y := fun h ↦ by
        have := hx'.2.symm.trans ((congrArg Sigma.fst h).trans hy'.2); contradiction
      have hadj := hs.isClique hx'.1 hy'.1 hxy
      rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨heq, _⟩ | ⟨_, hpath⟩
      · have := hx'.2.symm.trans (heq.trans hy'.2); contradiction
      · rw [hx'.2, hy'.2] at hpath; exact absurd hpath (by decide)
    have h13 : f1 = ∅ ∨ f3 = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := hne.1
      obtain ⟨y, hy⟩ := hne.2
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      have hxy : x ≠ y := fun h ↦ by
        have := hx'.2.symm.trans ((congrArg Sigma.fst h).trans hy'.2); contradiction
      have hadj := hs.isClique hx'.1 hy'.1 hxy
      rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨heq, _⟩ | ⟨_, hpath⟩
      · have := hx'.2.symm.trans (heq.trans hy'.2); contradiction
      · rw [hx'.2, hy'.2] at hpath; exact absurd hpath (by decide)
    have hsum : s.card = f0.card + f1.card + f2.card + f3.card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (s := s) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [hpart, Fin.sum_univ_four]
    have c0 : f0.card ≤ t 0 := hcard_le 0
    have c1 : f1.card ≤ t 1 := hcard_le 1
    have c2 : f2.card ≤ t 2 := hcard_le 2
    have c3 : f3.card ≤ t 3 := hcard_le 3
    rcases h02 with h0e | h2e <;> rcases h03 with h0e' | h3e <;> rcases h13 with h1e | h3e'
    all_goals
      try rw [h0e, Finset.card_empty] at hsum
      try rw [h0e', Finset.card_empty] at hsum
      try rw [h1e, Finset.card_empty] at hsum
      try rw [h2e, Finset.card_empty] at hsum
      try rw [h3e, Finset.card_empty] at hsum
      try rw [h3e', Finset.card_empty] at hsum
      omega
  · refine max_le ?_ (max_le ?_ ?_)
    · have hcl := isNClique_pair_fibers (B := pathGraph 4) (t := t)
        (by decide : (pathGraph 4).Adj 0 1)
      rw [← hcl.card_eq]; exact hcl.isClique.card_le_cliqueNum
    · have hcl := isNClique_pair_fibers (B := pathGraph 4) (t := t)
        (by decide : (pathGraph 4).Adj 1 2)
      rw [← hcl.card_eq]; exact hcl.isClique.card_le_cliqueNum
    · have hcl := isNClique_pair_fibers (B := pathGraph 4) (t := t)
        (by decide : (pathGraph 4).Adj 2 3)
      rw [← hcl.card_eq]; exact hcl.isClique.card_le_cliqueNum

/-- Exact colorability of a clique blowup of `pathGraph 4`. -/
theorem colorable_cliqueBlowup_pathFour (t : Fin 4 → ℕ) :
    (cliqueBlowup (pathGraph 4) t).Colorable
      (max (t 0 + t 1) (max (t 1 + t 2) (t 2 + t 3))) := by
  let M := max (t 0 + t 1) (max (t 1 + t 2) (t 2 + t 3))
  let col : (Σ i : Fin 4, Fin (t i)) → Fin M := fun ⟨i, u⟩ ↦
    match i, u with
    | 0, u => ⟨u.val, by omega⟩
    | 1, u => ⟨M - t 1 + u.val, by omega⟩
    | 2, u => ⟨u.val, by omega⟩
    | 3, u => ⟨M - t 3 + u.val, by omega⟩
  refine ⟨Coloring.mk col ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ hadj heq
  have hv := congrArg Fin.val heq
  have hnot_adj : ∀ {a b : Fin 4} {x : Fin (t a)} {y : Fin (t b)},
      a ≠ b → ¬ (pathGraph 4).Adj a b → ¬ (cliqueBlowup (pathGraph 4) t).Adj ⟨a, x⟩ ⟨b, y⟩ := by
    intro a b x y hne hna h
    rw [cliqueBlowup_adj] at h
    exact h.elim (fun h1 ↦ hne h1.1) (fun h2 ↦ hna h2.2)
  fin_cases i <;> fin_cases j <;> dsimp [col] at hv
  · simp only [cliqueBlowup_adj_mk_same] at hadj; exact hadj (Fin.ext (by omega))
  · omega
  · exact absurd hadj (hnot_adj (by decide) (by decide))
  · exact absurd hadj (hnot_adj (by decide) (by decide))
  · omega
  · simp only [cliqueBlowup_adj_mk_same] at hadj; exact hadj (Fin.ext (by omega))
  · omega
  · exact absurd hadj (hnot_adj (by decide) (by decide))
  · exact absurd hadj (hnot_adj (by decide) (by decide))
  · omega
  · simp only [cliqueBlowup_adj_mk_same] at hadj; exact hadj (Fin.ext (by omega))
  · omega
  · exact absurd hadj (hnot_adj (by decide) (by decide))
  · exact absurd hadj (hnot_adj (by decide) (by decide))
  · omega
  · simp only [cliqueBlowup_adj_mk_same] at hadj; exact hadj (Fin.ext (by omega))

/-- Chromatic number equals clique number for every clique blowup of `pathGraph 4`. -/
theorem chromaticNumber_cliqueBlowup_pathFour_eq_cliqueNum (t : Fin 4 → ℕ) :
    (cliqueBlowup (pathGraph 4) t).chromaticNumber =
      (cliqueBlowup (pathGraph 4) t).cliqueNum := by
  apply le_antisymm
  · rw [cliqueNum_cliqueBlowup_pathFour]
    exact (colorable_cliqueBlowup_pathFour t).chromaticNumber_le
  · exact (cliqueBlowup (pathGraph 4) t).cliqueNum_le_chromaticNumber

/-- Every clique blowup of `pathGraph 4` is perfect (under standard Lean axioms). -/
theorem isPerfect_cliqueBlowup_pathFour (t : Fin 4 → ℕ) :
    (cliqueBlowup (pathGraph 4) t).IsPerfect := by
  classical
  intro S hS
  let t' : Fin 4 → ℕ := fun i ↦ Fintype.card { u : Fin (t i) // (⟨i, u⟩ : Σ j, Fin (t j)) ∈ S }
  let e : ∀ i : Fin 4, { u : Fin (t i) // (⟨i, u⟩ : Σ j, Fin (t j)) ∈ S } ≃ Fin (t' i) :=
    fun i ↦ Fintype.equivFin _
  let iso : (cliqueBlowup (pathGraph 4) t).induce S ≃g cliqueBlowup (pathGraph 4) t' :=
    { toFun := fun ⟨⟨i, u⟩, hu⟩ ↦ ⟨i, e i ⟨u, hu⟩⟩
      invFun := fun ⟨i, k⟩ ↦ ⟨⟨i, ((e i).symm k).1⟩, ((e i).symm k).2⟩
      left_inv := fun ⟨⟨i, u⟩, hu⟩ ↦ by simp
      right_inv := fun ⟨i, k⟩ ↦ by simp
      map_rel_iff' := by
        rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, v⟩, hv⟩
        rcases eq_or_ne i j with rfl | hij
        · simp only [Equiv.coe_fn_mk, comap_adj, Embedding.coe_subtype, cliqueBlowup_adj_mk_same]
          exact ⟨fun huv h ↦ huv (congrArg (e i) (Subtype.ext h)),
            fun huv h ↦ huv (congrArg Subtype.val ((e i).injective h))⟩
        · simp [hij] }
  rw [chromaticNumber_congr iso, cliqueNum_congr iso,
    chromaticNumber_cliqueBlowup_pathFour_eq_cliqueNum]

/-- The class `\mathcal{C}` of graphs isomorphic to
`ℓ K₁ + C₅⟨K_{t₀}, K_{t₁}, K_{t₂}, K_{t₃}, K_{t₄}⟩` with `tᵢ ≥ 1` for all `i : Fin 5`. -/
@[expose] def InClassC {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (ℓ : ℕ) (t : Fin 5 → ℕ), (∀ i, 1 ≤ t i) ∧
    Nonempty (G ≃g ((⊥ : SimpleGraph (Fin ℓ)) ⊕g cliqueBlowup (cycleGraph 5) t))

lemma inClassC_def {V : Type*} (G : SimpleGraph V) :
    InClassC G =
      ∃ (ℓ : ℕ) (t : Fin 5 → ℕ), (∀ i, 1 ≤ t i) ∧
        Nonempty (G ≃g ((⊥ : SimpleGraph (Fin ℓ)) ⊕g cliqueBlowup (cycleGraph 5) t)) := rfl

lemma InClassC.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InClassC G ↔ InClassC H := by
  constructor
  · rintro ⟨ℓ, t, ht, ⟨φ⟩⟩
    exact ⟨ℓ, t, ht, ⟨e.symm.trans φ⟩⟩
  · rintro ⟨ℓ, t, ht, ⟨φ⟩⟩
    exact ⟨ℓ, t, ht, ⟨e.trans φ⟩⟩

/-- Every graph in `\mathcal{C}` is `(P₂ + P₃, gem)`-free. -/
theorem InClassC.isP2P3GemFree {V : Type*} {G : SimpleGraph V} (hG : InClassC G) :
    IsP2P3GemFree G := by
  obtain ⟨ℓ, t, _, ⟨e⟩⟩ := hG
  rw [IsP2P3GemFree.congr e]
  set H := (⊥ : SimpleGraph (Fin ℓ)) ⊕g cliqueBlowup (cycleGraph 5) t
  have to_inr : ∀ {x : Fin ℓ ⊕ Σ i : Fin 5, Fin (t i)}, (∃ y, H.Adj x y) →
      ∃ z, x = .inr z := by
    rintro (a | z) ⟨y, hy⟩
    · cases y <;> simp [H] at hy
    · exact ⟨z, rfl⟩
  constructor
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨u0, hu0⟩ :=
      to_inr ⟨f (.inl 1), f.map_adj_iff.mpr (by decide : p2PlusP3Graph.Adj (.inl 0) (.inl 1))⟩
    obtain ⟨w0, hw0⟩ :=
      to_inr ⟨f (.inr 1), f.map_adj_iff.mpr (by decide : p2PlusP3Graph.Adj (.inr 0) (.inr 1))⟩
    obtain ⟨w1, hw1⟩ :=
      to_inr ⟨f (.inr 0), f.map_adj_iff.mpr (by decide : p2PlusP3Graph.Adj (.inr 1) (.inr 0))⟩
    obtain ⟨w2, hw2⟩ :=
      to_inr ⟨f (.inr 1), f.map_adj_iff.mpr (by decide : p2PlusP3Graph.Adj (.inr 2) (.inr 1))⟩
    have hn0 : ¬ H.Adj (f (.inl 0)) (f (.inr 0)) := mt f.map_adj_iff.mp (by decide)
    have hn1 : ¬ H.Adj (f (.inl 0)) (f (.inr 1)) := mt f.map_adj_iff.mp (by decide)
    have hn2 : ¬ H.Adj (f (.inl 0)) (f (.inr 2)) := mt f.map_adj_iff.mp (by decide)
    have h01 : H.Adj (f (.inr 0)) (f (.inr 1)) := f.map_adj_iff.mpr (by decide)
    have h12 : H.Adj (f (.inr 1)) (f (.inr 2)) := f.map_adj_iff.mpr (by decide)
    have hn02 : ¬ H.Adj (f (.inr 0)) (f (.inr 2)) := mt f.map_adj_iff.mp (by decide)
    rw [hu0, hw0] at hn0; rw [hu0, hw1] at hn1; rw [hu0, hw2] at hn2
    rw [hw0, hw1] at h01; rw [hw1, hw2] at h12; rw [hw0, hw2] at hn02
    simp only [H, sum_adj_inr, cliqueBlowup_adj] at hn0 hn1 hn2 h01 h12 hn02
    have hne0 : u0.1 ≠ w0.1 := fun h ↦ hn0 (Or.inl ⟨h, fun h' ↦ by
      have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
      rw [← hu0, ← hw0] at hinj
      exact absurd (f.injective hinj) (by decide)⟩)
    have hne1 : u0.1 ≠ w1.1 := fun h ↦ hn1 (Or.inl ⟨h, fun h' ↦ by
      have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
      rw [← hu0, ← hw1] at hinj
      exact absurd (f.injective hinj) (by decide)⟩)
    have hne2 : u0.1 ≠ w2.1 := fun h ↦ hn2 (Or.inl ⟨h, fun h' ↦ by
      have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
      rw [← hu0, ← hw2] at hinj
      exact absurd (f.injective hinj) (by decide)⟩)
    have hna0 : ¬ (cycleGraph 5).Adj u0.1 w0.1 := fun h ↦ hn0 (Or.inr ⟨hne0, h⟩)
    have hna1 : ¬ (cycleGraph 5).Adj u0.1 w1.1 := fun h ↦ hn1 (Or.inr ⟨hne1, h⟩)
    have hna2 : ¬ (cycleGraph 5).Adj u0.1 w2.1 := fun h ↦ hn2 (Or.inr ⟨hne2, h⟩)
    have hw_not_adj : ∀ {k i j : Fin 5}, ¬ (cycleGraph 5).Adj k i →
        ¬ (cycleGraph 5).Adj k j → i ≠ k → j ≠ k → i ≠ j →
        (cycleGraph 5).Adj i j := by decide
    rcases eq_or_ne w0.1 w2.1 with hw02 | hne02
    · exact hn02 (Or.inl ⟨hw02, fun h' ↦ by
        have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
        rw [← hw0, ← hw2] at hinj
        exact absurd (f.injective hinj) (by decide)⟩)
    · exact hn02 (Or.inr ⟨hne02, hw_not_adj hna0 hna2 hne0.symm hne2.symm hne02⟩)
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨z, hz⟩ :=
      to_inr ⟨f (.inr 0), f.map_adj_iff.mpr (by decide : gemGraph.Adj (.inl 0) (.inr 0))⟩
    obtain ⟨a, ha⟩ :=
      to_inr ⟨f (.inl 0), f.map_adj_iff.mpr (by decide : gemGraph.Adj (.inr 2) (.inl 0))⟩
    obtain ⟨b, hb⟩ :=
      to_inr ⟨f (.inl 0), f.map_adj_iff.mpr (by decide : gemGraph.Adj (.inr 0) (.inl 0))⟩
    obtain ⟨c, hc⟩ :=
      to_inr ⟨f (.inl 0), f.map_adj_iff.mpr (by decide : gemGraph.Adj (.inr 3) (.inl 0))⟩
    obtain ⟨d, hd⟩ :=
      to_inr ⟨f (.inl 0), f.map_adj_iff.mpr (by decide : gemGraph.Adj (.inr 1) (.inl 0))⟩
    have hza : H.Adj (f (.inl 0)) (f (.inr 2)) := f.map_adj_iff.mpr (by decide)
    have hzb : H.Adj (f (.inl 0)) (f (.inr 0)) := f.map_adj_iff.mpr (by decide)
    have hzc : H.Adj (f (.inl 0)) (f (.inr 3)) := f.map_adj_iff.mpr (by decide)
    have hzd : H.Adj (f (.inl 0)) (f (.inr 1)) := f.map_adj_iff.mpr (by decide)
    have hab : H.Adj (f (.inr 2)) (f (.inr 0)) := f.map_adj_iff.mpr (by decide)
    have hbc : H.Adj (f (.inr 0)) (f (.inr 3)) := f.map_adj_iff.mpr (by decide)
    have hcd : H.Adj (f (.inr 3)) (f (.inr 1)) := f.map_adj_iff.mpr (by decide)
    have hnac : ¬ H.Adj (f (.inr 2)) (f (.inr 3)) := mt f.map_adj_iff.mp (by decide)
    have hnad : ¬ H.Adj (f (.inr 2)) (f (.inr 1)) := mt f.map_adj_iff.mp (by decide)
    have hnbd : ¬ H.Adj (f (.inr 0)) (f (.inr 1)) := mt f.map_adj_iff.mp (by decide)
    rw [hz, ha] at hza; rw [hz, hb] at hzb; rw [hz, hc] at hzc; rw [hz, hd] at hzd
    rw [ha, hb] at hab; rw [hb, hc] at hbc; rw [hc, hd] at hcd
    rw [ha, hc] at hnac; rw [ha, hd] at hnad; rw [hb, hd] at hnbd
    simp only [H, sum_adj_inr, cliqueBlowup_adj] at hza hzb hzc hzd hab hbc hcd hnac hnad hnbd
    have hne_ac : a.1 ≠ c.1 := fun h ↦ hnac (Or.inl ⟨h, fun h' ↦ by
      have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
      rw [← ha, ← hc] at hinj
      exact absurd (f.injective hinj) (by decide)⟩)
    have hne_ad : a.1 ≠ d.1 := fun h ↦ hnad (Or.inl ⟨h, fun h' ↦ by
      have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
      rw [← ha, ← hd] at hinj
      exact absurd (f.injective hinj) (by decide)⟩)
    have hne_bd : b.1 ≠ d.1 := fun h ↦ hnbd (Or.inl ⟨h, fun h' ↦ by
      have hinj := congrArg (Sum.inr : _ → Fin ℓ ⊕ _) h'
      rw [← hb, ← hd] at hinj
      exact absurd (f.injective hinj) (by decide)⟩)
    have hna_ac : ¬ (cycleGraph 5).Adj a.1 c.1 := fun h ↦ hnac (Or.inr ⟨hne_ac, h⟩)
    have hna_ad : ¬ (cycleGraph 5).Adj a.1 d.1 := fun h ↦ hnad (Or.inr ⟨hne_ad, h⟩)
    have hna_bd : ¬ (cycleGraph 5).Adj b.1 d.1 := fun h ↦ hnbd (Or.inr ⟨hne_bd, h⟩)
    have hadj_or_eq : ∀ u v : Σ i : Fin 5, Fin (t i),
        (u.1 = v.1 ∧ u ≠ v) ∨ (u.1 ≠ v.1 ∧ (cycleGraph 5).Adj u.1 v.1) →
        u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1 := fun u v h ↦
      h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.2)
    have hc_ok : ∀ i j k l m : Fin 5,
        (i = j ∨ (cycleGraph 5).Adj i j) →
        (i = k ∨ (cycleGraph 5).Adj i k) →
        (i = l ∨ (cycleGraph 5).Adj i l) →
        (i = m ∨ (cycleGraph 5).Adj i m) →
        (j = k ∨ (cycleGraph 5).Adj j k) →
        (k = l ∨ (cycleGraph 5).Adj k l) →
        (l = m ∨ (cycleGraph 5).Adj l m) →
        j ≠ l → j ≠ m → k ≠ m →
        ¬ (cycleGraph 5).Adj j l → ¬ (cycleGraph 5).Adj j m → ¬ (cycleGraph 5).Adj k m →
        False := by decide
    exact hc_ok z.1 a.1 b.1 c.1 d.1
      (hadj_or_eq _ _ hza) (hadj_or_eq _ _ hzb) (hadj_or_eq _ _ hzc) (hadj_or_eq _ _ hzd)
      (hadj_or_eq _ _ hab) (hadj_or_eq _ _ hbc) (hadj_or_eq _ _ hcd)
      hne_ac hne_ad hne_bd hna_ac hna_ad hna_bd

/-- Exact clique number of a clique blowup of `cycleGraph 5`:
`max_{i : Fin 5} (t i + t (i + 1))`. -/
theorem cliqueNum_cliqueBlowup_cycleFive (t : Fin 5 → ℕ) :
    (cliqueBlowup (cycleGraph 5) t).cliqueNum =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1)) := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cliqueBlowup (cycleGraph 5) t).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    have hcard_le : ∀ i : Fin 5, (s.filter (fun x ↦ x.1 = i)).card ≤ t i := fun i ↦ by
      let g : { x // x ∈ s.filter (fun x ↦ x.1 = i) } → Fin (t i) := fun x ↦
        (Finset.mem_filter.mp x.2).2 ▸ x.1.2
      have hg : Injective g := by
        rintro ⟨⟨a, u⟩, ha⟩ ⟨⟨b, v⟩, hb⟩ h
        have ha' : a = i := (Finset.mem_filter.mp ha).2
        have hb' : b = i := (Finset.mem_filter.mp hb).2
        subst ha'; subst hb'
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq h))
      have hle := Fintype.card_le_of_injective g hg
      simpa only [Fintype.card_coe, Fintype.card_fin] using hle
    have hadj_or_eq : ∀ i j : Fin 5,
        (s.filter (fun x ↦ x.1 = i)).Nonempty → (s.filter (fun x ↦ x.1 = j)).Nonempty →
        i = j ∨ (cycleGraph 5).Adj i j := by
      rintro i j ⟨x, hx⟩ ⟨y, hy⟩
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inl rfl
      · have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
        have hxy : x ≠ y := fun h ↦ hij (hx'.2.symm.trans ((congrArg Sigma.fst h).trans hy'.2))
        have hadj := hs.isClique hx'.1 hy'.1 hxy
        rw [cliqueBlowup_adj] at hadj
        rcases hadj with ⟨heq, _⟩ | ⟨_, hc⟩
        · exact absurd (hx'.2.symm.trans (heq.trans hy'.2)) hij
        · rw [hx'.2, hy'.2] at hc; exact Or.inr hc
    have hsum : s.card = ∑ i : Fin 5, (s.filter (fun x ↦ x.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    have hne_pair : ∀ i j : Fin 5,
        (s.filter (fun x ↦ x.1 = i)).Nonempty → (s.filter (fun x ↦ x.1 = j)).Nonempty →
        i = j ∨ j = i + 1 ∨ i = j + 1 := fun i j hi hj ↦ by
      rcases hadj_or_eq i j hi hj with rfl | hadj
      · exact Or.inl rfl
      · have hc : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → b = a + 1 ∨ a = b + 1 := by decide
        exact Or.inr (hc i j hadj)
    by_cases hs : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hs
      let i₀ := x₀.1
      have hi₀_ne : (s.filter (fun x ↦ x.1 = i₀)).Nonempty :=
        ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
      have hno2 : s.filter (fun x ↦ x.1 = i₀ + 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro y hy
        have h := hne_pair i₀ (i₀ + 2) hi₀_ne ⟨y, hy⟩
        have : ∀ a : Fin 5, a = a + 2 ∨ a + 2 = a + 1 ∨ a = (a + 2) + 1 → False := by decide
        exact this i₀ h
      have hno3 : s.filter (fun x ↦ x.1 = i₀ + 3) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro y hy
        have h := hne_pair i₀ (i₀ + 3) hi₀_ne ⟨y, hy⟩
        have : ∀ a : Fin 5, a = a + 3 ∨ a + 3 = a + 1 ∨ a = (a + 3) + 1 → False := by decide
        exact this i₀ h
      have hsum_i₀ : ∑ i : Fin 5, (s.filter (fun x ↦ x.1 = i)).card =
          (s.filter (fun x ↦ x.1 = i₀)).card + (s.filter (fun x ↦ x.1 = i₀ + 1)).card +
            (s.filter (fun x ↦ x.1 = i₀ + 4)).card := by
        have hbij : ∑ i : Fin 5, (s.filter (fun x ↦ x.1 = i)).card =
            ∑ k : Fin 5, (s.filter (fun x ↦ x.1 = i₀ + k)).card :=
          Finset.sum_bij (fun i _ ↦ i - i₀) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ sub_left_inj.mp h)
            (fun b _ ↦ ⟨i₀ + b, Finset.mem_univ _, by simp⟩)
            (fun a _ ↦ by simp)
        rw [hbij, Fin.sum_univ_five]
        simp only [add_zero]
        rw [hno2, hno3, Finset.card_empty]
        omega
      rw [hsum, hsum_i₀]
      by_cases h4 : (s.filter (fun x ↦ x.1 = i₀ + 4)).Nonempty
      · have h1 : s.filter (fun x ↦ x.1 = i₀ + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro y hy
          have h := hne_pair (i₀ + 1) (i₀ + 4) ⟨y, hy⟩ h4
          have : ∀ a : Fin 5, a + 1 = a + 4 ∨ a + 4 = (a + 1) + 1 ∨ a + 1 = (a + 4) + 1 →
              False := by decide
          exact this i₀ h
        rw [h1, Finset.card_empty, add_zero]
        have hle := Finset.le_sup' (fun j : Fin 5 ↦ t j + t (j + 1)) (Finset.mem_univ (i₀ + 4))
        have hwrap : (i₀ + 4) + 1 = i₀ := by
          calc (i₀ + 4) + 1 = i₀ + (4 + 1) := add_assoc _ _ _
            _ = i₀ := by simp
        rw [hwrap] at hle
        have c0 := hcard_le i₀; have c4 := hcard_le (i₀ + 4)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp h4, Finset.card_empty, add_zero]
        have hle := Finset.le_sup' (fun j : Fin 5 ↦ t j + t (j + 1)) (Finset.mem_univ i₀)
        have c0 := hcard_le i₀; have c1 := hcard_le (i₀ + 1)
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
      exact Nat.zero_le _
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hadj : (cycleGraph 5).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one (by decide) i
    have hcl := isNClique_pair_fibers (B := cycleGraph 5) (t := t) hadj
    rw [← hcl.card_eq]
    exact hcl.isClique.card_le_cliqueNum

private lemma cliqueBlowup_cycleFive_iso_pathFour_of_zero {t : Fin 5 → ℕ} (i₀ : Fin 5)
    (hi₀ : t i₀ = 0) :
    let t' : Fin 4 → ℕ := fun j ↦ t (i₀ + 1 + ⟨j.val, by omega⟩)
    Nonempty (cliqueBlowup (cycleGraph 5) t ≃g cliqueBlowup (pathGraph 4) t') := by
  intro t'
  let f : Fin 4 → Fin 5 := fun j ↦ i₀ + 1 + ⟨j.val, by omega⟩
  have hf_inj : Injective f := fun a b h ↦ by
    have h1 : (⟨a.val, by omega⟩ : Fin 5) = ⟨b.val, by omega⟩ := add_left_cancel h
    exact Fin.ext (Fin.mk.inj h1)
  have hf_adj : ∀ a b : Fin 4, (cycleGraph 5).Adj (f a) (f b) ↔ (pathGraph 4).Adj a b := by
    intro a b
    dsimp [f]
    rw [cycleGraph_adj, pathGraph_adj]
    simp only [add_sub_add_left_eq_sub]
    have hval : ∀ x : Fin 4, (⟨x.val, by omega⟩ : Fin 5) =
        match x with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 := fun x ↦ by
      fin_cases x <;> rfl
    rw [hval a, hval b]
    fin_cases a <;> fin_cases b <;> decide
  let toFin4 : { i : Fin 5 // i ≠ i₀ } → Fin 4 := fun ⟨i, hi⟩ ↦
    ⟨(i - (i₀ + 1)).val, by
      have hne : i - (i₀ + 1) ≠ 4 := fun h ↦ by
        apply hi
        calc i = (i - (i₀ + 1)) + (i₀ + 1) := (sub_add_cancel i (i₀ + 1)).symm
          _ = 4 + (i₀ + 1) := by rw [h]
          _ = i₀ + (4 + 1) := by ac_rfl
          _ = i₀ := by simp
      omega⟩
  have htoFin4 : ∀ (i : Fin 5) (hi : i ≠ i₀), f (toFin4 ⟨i, hi⟩) = i := fun i hi ↦ by
    change i₀ + 1 + ⟨(i - (i₀ + 1)).val, _⟩ = i
    have hfin : (⟨(i - (i₀ + 1)).val, by
        have hne : i - (i₀ + 1) ≠ 4 := fun h ↦ by
          apply hi
          calc i = (i - (i₀ + 1)) + (i₀ + 1) := (sub_add_cancel i (i₀ + 1)).symm
            _ = 4 + (i₀ + 1) := by rw [h]
            _ = i₀ + (4 + 1) := by ac_rfl
            _ = i₀ := by simp
        omega⟩ : Fin 5) = i - (i₀ + 1) := Fin.ext rfl
    rw [hfin, add_sub_cancel]
  have hf_ne : ∀ j : Fin 4, f j ≠ i₀ := fun j h ↦ by
    have h4 : i₀ = i₀ + 1 + 4 := by
      calc i₀ = i₀ + 0 := (add_zero i₀).symm
        _ = i₀ + (1 + 4) := by rw [show (1 : Fin 5) + 4 = 0 by decide]
        _ = i₀ + 1 + 4 := (add_assoc _ _ _).symm
    have h0 : (⟨j.val, by omega⟩ : Fin 5) = 4 := add_left_cancel (h.trans h4)
    have := congrArg Fin.val h0
    dsimp at this; omega
  let eSigma : (Σ i : Fin 5, Fin (t i)) ≃ (Σ j : Fin 4, Fin (t' j)) :=
    { toFun := fun ⟨i, u⟩ ↦
        if hi : i = i₀ then Fin.elim0 ((hi ▸ u).cast hi₀)
        else
          let j := toFin4 ⟨i, hi⟩
          ⟨j, u.cast (congrArg t (htoFin4 i hi).symm)⟩
      invFun := fun x ↦ ⟨f x.1, x.2⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        by_cases hi : i = i₀
        · exact Fin.elim0 ((hi ▸ u).cast hi₀)
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hi)]
          exact Sigma.ext (htoFin4 i hi) ((Fin.heq_ext_iff (congrArg t (htoFin4 i hi))).mpr rfl)
      right_inv := fun ⟨j, v⟩ ↦ by
        have hj : f j ≠ i₀ := hf_ne j
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hj)]
        have hj' : toFin4 ⟨f j, hj⟩ = j := hf_inj (htoFin4 (f j) hj)
        exact Sigma.ext hj' ((Fin.heq_ext_iff (congrArg t' hj')).mpr rfl) }
  refine ⟨⟨eSigma, ?_⟩⟩
  rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
  change (cliqueBlowup (pathGraph 4) t').Adj (eSigma ⟨i₁, u₁⟩) (eSigma ⟨i₂, u₂⟩) ↔
    (cliqueBlowup (cycleGraph 5) t).Adj ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
  by_cases h1 : i₁ = i₀
  · exact Fin.elim0 ((h1 ▸ u₁).cast hi₀)
  by_cases h2 : i₂ = i₀
  · exact Fin.elim0 ((h2 ▸ u₂).cast hi₀)
  set j₁ := toFin4 ⟨i₁, h1⟩
  set j₂ := toFin4 ⟨i₂, h2⟩
  have e1 : eSigma ⟨i₁, u₁⟩ = ⟨j₁, u₁.cast (congrArg t (htoFin4 i₁ h1).symm)⟩ := by
    simp [eSigma, h1, j₁]
  have e2 : eSigma ⟨i₂, u₂⟩ = ⟨j₂, u₂.cast (congrArg t (htoFin4 i₂ h2).symm)⟩ := by
    simp [eSigma, h2, j₂]
  rw [e1, e2]
  rcases eq_or_ne j₁ j₂ with hj | hj
  · have hi : i₁ = i₂ := by
      rw [← htoFin4 i₁ h1, ← htoFin4 i₂ h2]
      exact congrArg f hj
    subst hi
    have e2' : ⟨j₂, u₂.cast (congrArg t (htoFin4 i₁ h2).symm)⟩ =
        (⟨j₁, u₂.cast (congrArg t (htoFin4 i₁ h1).symm)⟩ : Σ j : Fin 4, Fin (t' j)) :=
      Sigma.ext hj.symm ((Fin.heq_ext_iff (congrArg t' hj.symm)).mpr rfl)
    rw [e2']
    simp only [cliqueBlowup_adj_mk_same]
    refine ⟨fun hne hu ↦ hne (Fin.ext (by simpa using congrArg Fin.val hu)),
      fun hne h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))⟩
  · have hi : i₁ ≠ i₂ := fun h ↦ hj (by simp [j₁, j₂, h])
    rw [cliqueBlowup_adj_mk_of_ne hj, cliqueBlowup_adj_mk_of_ne hi, ← hf_adj j₁ j₂,
      htoFin4 i₁ h1, htoFin4 i₂ h2]

private lemma colorable_cliqueBlowup_cycleFive_of_zero {t : Fin 5 → ℕ} {i₀ : Fin 5}
    (hi₀ : t i₀ = 0) :
    (cliqueBlowup (cycleGraph 5) t).Colorable
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1))) := by
  let t' : Fin 4 → ℕ := fun j ↦ t (i₀ + 1 + ⟨j.val, by omega⟩)
  obtain ⟨e⟩ := cliqueBlowup_cycleFive_iso_pathFour_of_zero i₀ hi₀
  have hcol := (colorable_cliqueBlowup_pathFour t').of_hom e.toHom
  refine hcol.mono (max_le ?_ (max_le ?_ ?_))
  · have h := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (i₀ + 1))
    convert h using 1
    dsimp [t']
    rw [add_zero]
  · have h := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (i₀ + 2))
    convert h using 1
    dsimp [t']
    rw [add_assoc i₀ 1 1, show (1 : Fin 5) + 1 = 2 by decide,
      add_assoc i₀ 1 2, show (1 : Fin 5) + 2 = 3 by decide,
      add_assoc i₀ 2 1, show (2 : Fin 5) + 1 = 3 by decide]
  · have h := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (i₀ + 3))
    convert h using 1
    dsimp [t']
    rw [add_assoc i₀ 1 2, show (1 : Fin 5) + 2 = 3 by decide,
      add_assoc i₀ 1 3, show (1 : Fin 5) + 3 = 4 by decide,
      add_assoc i₀ 3 1, show (3 : Fin 5) + 1 = 4 by decide]

private lemma colorable_cliqueBlowup_cycleFive_step {t t' : Fin 5 → ℕ} {i : Fin 5}
    (ht' : t' = fun j ↦ if j = i + 2 ∨ j = i + 4 then t j - 1 else t j)
    (hpos2 : 1 ≤ t (i + 2)) (hpos4 : 1 ≤ t (i + 4))
    {M : ℕ} (hM : 1 ≤ M) (hcol : (cliqueBlowup (cycleGraph 5) t').Colorable (M - 1)) :
    (cliqueBlowup (cycleGraph 5) t).Colorable M := by
  classical
  obtain ⟨c⟩ := hcol
  have hne24 : i + 2 ≠ i + 4 := by intro h; have := add_left_cancel h; revert this; decide
  have ht2 : t' (i + 2) = t (i + 2) - 1 := by rw [ht']; simp
  have ht4 : t' (i + 4) = t (i + 4) - 1 := by rw [ht']; simp
  have ht_other : ∀ {j : Fin 5}, j ≠ i + 2 → j ≠ i + 4 → t' j = t j := fun {j} h2 h4 ↦ by
    rw [ht']; simp [h2, h4]
  let p (x : Σ j : Fin 5, Fin (t j)) : Prop :=
    (x.1 = i + 2 ∧ x.2.val + 1 = t (i + 2)) ∨ (x.1 = i + 4 ∧ x.2.val + 1 = t (i + 4))
  let toSmall : { x : Σ j : Fin 5, Fin (t j) // ¬ p x } → Σ j : Fin 5, Fin (t' j) :=
    fun ⟨⟨j, u⟩, hnp⟩ ↦
      if hj2 : j = i + 2 then
        have hlt : u.val < t' (i + 2) := by
          have : u.val + 1 ≠ t (i + 2) := fun h ↦ hnp (Or.inl ⟨hj2, h⟩)
          have hu_lt : u.val < t (i + 2) := by rw [← hj2]; exact u.isLt
          rw [ht2]; omega
        ⟨i + 2, ⟨u.val, hlt⟩⟩
      else if hj4 : j = i + 4 then
        have hlt : u.val < t' (i + 4) := by
          have : u.val + 1 ≠ t (i + 4) := fun h ↦ hnp (Or.inr ⟨hj4, h⟩)
          have hu_lt : u.val < t (i + 4) := by rw [← hj4]; exact u.isLt
          rw [ht4]; omega
        ⟨i + 4, ⟨u.val, hlt⟩⟩
      else
        ⟨j, u.cast (ht_other hj2 hj4).symm⟩
  have htoSmall_fst : ∀ x, (toSmall x).1 = x.1.1 := fun ⟨⟨j, u⟩, hnp⟩ ↦ by
    dsimp [toSmall]; split_ifs <;> simp [*]
  have htoSmall_val : ∀ x, (toSmall x).2.val = x.1.2.val := fun ⟨⟨j, u⟩, hnp⟩ ↦ by
    dsimp [toSmall]
    rcases eq_or_ne j (i + 2) with rfl | hj2
    · rw [dite_eq_left_of_eq_true (eq_true rfl)]
    · rw [dite_eq_right_of_eq_false (eq_false hj2)]
      rcases eq_or_ne j (i + 4) with rfl | hj4
      · rw [dite_eq_left_of_eq_true (eq_true rfl)]
      · rw [dite_eq_right_of_eq_false (eq_false hj4)]
        rfl
  have htoSmall_adj : ∀ {x y : { x : Σ j : Fin 5, Fin (t j) // ¬ p x }},
      (cliqueBlowup (cycleGraph 5) t).Adj x.1 y.1 →
      (cliqueBlowup (cycleGraph 5) t').Adj (toSmall x) (toSmall y) := by
    intro x y hadj
    rw [cliqueBlowup_adj] at hadj ⊢
    rcases hadj with ⟨hfst, hne⟩ | ⟨hfst, hcyc⟩
    · left
      refine ⟨(htoSmall_fst x).trans (hfst.trans (htoSmall_fst y).symm), fun heq ↦ hne ?_⟩
      apply Sigma.ext hfst
      exact (Fin.heq_ext_iff (congrArg t hfst)).mpr
        ((htoSmall_val x).symm.trans
          ((congrArg (fun z : Σ j : Fin 5, Fin (t' j) ↦ z.2.val) heq).trans
            (htoSmall_val y)))
    · right
      rw [htoSmall_fst x, htoSmall_fst y]
      exact ⟨hfst, hcyc⟩
  let col : (Σ j : Fin 5, Fin (t j)) → Fin M := fun x ↦
    if h : p x then ⟨M - 1, by omega⟩
    else (c (toSmall ⟨x, h⟩)).castLE (by omega)
  refine ⟨Coloring.mk col ?_⟩
  intro x y hadj heq
  dsimp [col] at heq
  split_ifs at heq with hx hy hy'
  · rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨_, hne⟩ | ⟨hne, _⟩
      · exact hne (Sigma.ext (hx1.trans hy1.symm)
          ((Fin.heq_ext_iff (congrArg t (hx1.trans hy1.symm))).mpr (by omega)))
      · exact hne (hx1.trans hy1.symm)
    · rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨hfst, _⟩ | ⟨_, hcyc⟩
      · exact hne24 (hx1.symm.trans (hfst.trans hy1))
      · rw [hx1, hy1] at hcyc
        have hnc : ¬ (cycleGraph 5).Adj (i + 2) (i + 4) := by
          rw [cycleGraph_adj]; simp [add_sub_add_left_eq_sub]
        exact hnc hcyc
    · rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨hfst, _⟩ | ⟨_, hcyc⟩
      · exact hne24.symm (hx1.symm.trans (hfst.trans hy1))
      · rw [hx1, hy1] at hcyc
        have hnc : ¬ (cycleGraph 5).Adj (i + 4) (i + 2) := by
          rw [cycleGraph_adj]; simp [add_sub_add_left_eq_sub]
        exact hnc hcyc
    · rw [cliqueBlowup_adj] at hadj
      rcases hadj with ⟨_, hne⟩ | ⟨hne, _⟩
      · exact hne (Sigma.ext (hx1.trans hy1.symm)
          ((Fin.heq_ext_iff (congrArg t (hx1.trans hy1.symm))).mpr (by omega)))
      · exact hne (hx1.trans hy1.symm)
  · have hv := congrArg Fin.val heq
    dsimp at hv
    have := (c (toSmall ⟨y, hy⟩)).isLt
    omega
  · have hv := congrArg Fin.val heq
    dsimp at hv
    have := (c (toSmall ⟨x, hx⟩)).isLt
    omega
  · apply c.valid (htoSmall_adj (x := ⟨x, hx⟩) (y := ⟨y, hy'⟩) hadj)
    exact Fin.ext (by simpa using congrArg Fin.val heq)

private lemma colorable_cliqueBlowup_cycleFive_aux :
    ∀ S : ℕ, ∀ t : Fin 5 → ℕ, (∑ i : Fin 5, t i) ≤ S →
      (cliqueBlowup (cycleGraph 5) t).Colorable
        (max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1)))
          ((∑ i : Fin 5, t i + 1) / 2))
  | 0, t, hS => by
    have ht0 : ∀ i : Fin 5, t i = 0 := fun i ↦ by
      have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (t j)) (Finset.mem_univ i)
      omega
    have heq : (∑ i : Fin 5, t i + 1) / 2 = 0 := by
      have : ∑ i : Fin 5, t i = 0 := Finset.sum_eq_zero fun i _ ↦ ht0 i
      omega
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1)) = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_; simp [ht0]
      · exact Nat.zero_le _
    rw [heq, hsup, max_self]
    have hempty : IsEmpty (Σ i : Fin 5, Fin (t i)) :=
      ⟨fun ⟨i, u⟩ ↦ by rw [ht0 i] at u; exact u.elim0⟩
    exact Colorable.of_isEmpty 0
  | S + 1, t, hS => by
    by_cases hzero : ∃ i₀ : Fin 5, t i₀ = 0
    · rcases hzero with ⟨i₀, hi₀⟩
      exact (colorable_cliqueBlowup_cycleFive_of_zero hi₀).mono (le_max_left _ _)
    · push Not at hzero
      have hpos : ∀ i : Fin 5, 1 ≤ t i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
      let W := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1))
      let M := max W ((∑ i : Fin 5, t i + 1) / 2)
      have hW2 : 2 ≤ W := by
        have h0 := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (0 : Fin 5))
        change t 0 + t 1 ≤ W at h0
        have p0 := hpos 0; have p1 := hpos 1
        omega
      have hM2 : 2 ≤ M := hW2.trans (le_max_left _ _)
      have hsmall : ∃ i₀ : Fin 5, t i₀ + t (i₀ + 1) ≤ M - 1 := by
        by_contra hall
        push Not at hall
        have hsum5 : ∑ i : Fin 5, (t i + t (i + 1)) ≥ 5 * M := by
          calc 5 * M = ∑ _i : Fin 5, M := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i : Fin 5, (t i + t (i + 1)) := Finset.sum_le_sum fun i _ ↦ by
              have := hall i; omega
        have hsum2 : ∑ i : Fin 5, (t i + t (i + 1)) = 2 * ∑ i : Fin 5, t i := by
          rw [Finset.sum_add_distrib]
          have hshift : (∑ i : Fin 5, t (i + 1)) = ∑ i : Fin 5, t i := by
            refine Finset.sum_bij (fun i _ ↦ i + 1) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ add_right_cancel h)
              (fun b _ ↦ ⟨b - 1, Finset.mem_univ _, sub_add_cancel b 1⟩)
              (fun _ _ ↦ rfl)
          rw [hshift, two_mul]
        have hM_half : (∑ i : Fin 5, t i + 1) / 2 ≤ M := le_max_right _ _
        omega
      rcases hsmall with ⟨i₀, hi₀⟩
      let t' : Fin 5 → ℕ := fun j ↦ if j = i₀ + 2 ∨ j = i₀ + 4 then t j - 1 else t j
      have hsum_t' : ∑ j : Fin 5, t' j + 2 = ∑ j : Fin 5, t j := by
        have hbij : (∑ j : Fin 5, t' j) = ∑ k : Fin 5, t' (i₀ + k) :=
          Finset.sum_bij (fun j _ ↦ j - i₀) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ sub_left_inj.mp h)
            (fun b _ ↦ ⟨i₀ + b, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ by simp)
        have hbij2 : (∑ j : Fin 5, t j) = ∑ k : Fin 5, t (i₀ + k) :=
          Finset.sum_bij (fun j _ ↦ j - i₀) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ sub_left_inj.mp h)
            (fun b _ ↦ ⟨i₀ + b, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ by simp)
        rw [hbij, hbij2, Fin.sum_univ_five, Fin.sum_univ_five]
        have hc0 : ¬ (i₀ + 0 = i₀ + 2 ∨ i₀ + 0 = i₀ + 4) := by
          intro h; rcases h with h | h <;> have := add_left_cancel h <;> revert this <;> decide
        have hc1 : ¬ (i₀ + 1 = i₀ + 2 ∨ i₀ + 1 = i₀ + 4) := by
          intro h; rcases h with h | h <;> have := add_left_cancel h <;> revert this <;> decide
        have hc2 : i₀ + 2 = i₀ + 2 ∨ i₀ + 2 = i₀ + 4 := Or.inl rfl
        have hc3 : ¬ (i₀ + 3 = i₀ + 2 ∨ i₀ + 3 = i₀ + 4) := by
          intro h; rcases h with h | h <;> have := add_left_cancel h <;> revert this <;> decide
        have hc4 : i₀ + 4 = i₀ + 2 ∨ i₀ + 4 = i₀ + 4 := Or.inr rfl
        have ht_neg : ∀ j : Fin 5, ¬ (j = i₀ + 2 ∨ j = i₀ + 4) → t' j = t j := fun j hj ↦ by
          dsimp [t']; simp [hj]
        have ht_pos : ∀ j : Fin 5, (j = i₀ + 2 ∨ j = i₀ + 4) → t' j = t j - 1 := fun j hj ↦ by
          dsimp [t']; simp [hj]
        rw [ht_neg _ hc0, ht_neg _ hc1, ht_pos _ hc2, ht_neg _ hc3, ht_pos _ hc4]
        have p2 := hpos (i₀ + 2); have p4 := hpos (i₀ + 4)
        omega
      have hS' : ∑ j : Fin 5, t' j ≤ S := by omega
      have ih := colorable_cliqueBlowup_cycleFive_aux S t' hS'
      have hbound : max (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 5 ↦ t' j + t' (j + 1)))
          ((∑ j : Fin 5, t' j + 1) / 2) ≤ M - 1 := by
        refine max_le ?_ ?_
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          have hW : t j + t (j + 1) ≤ M :=
            (Finset.le_sup' (fun k : Fin 5 ↦ t k + t (k + 1)) (Finset.mem_univ j)).trans
              (le_max_left _ _)
          rcases eq_or_ne j i₀ with hji | hj
          · rw [hji]
            have hle1 : t' i₀ ≤ t i₀ := by dsimp [t']; split_ifs <;> omega
            have hle2 : t' (i₀ + 1) ≤ t (i₀ + 1) := by dsimp [t']; split_ifs <;> omega
            rw [hji] at hW; omega
          · have hmem : (j = i₀ + 2 ∨ j = i₀ + 4) ∨ (j + 1 = i₀ + 2 ∨ j + 1 = i₀ + 4) := by
              have hc : ∀ a b : Fin 5, a ≠ b →
                  (a = b + 2 ∨ a = b + 4) ∨ (a + 1 = b + 2 ∨ a + 1 = b + 4) := by decide
              exact hc j i₀ hj
            rcases hmem with h | h
            · have hdec : t' j = t j - 1 := by dsimp [t']; simp [h]
              have hle : t' (j + 1) ≤ t (j + 1) := by dsimp [t']; split_ifs <;> omega
              have pj : 1 ≤ t j := hpos j
              omega
            · have hdec : t' (j + 1) = t (j + 1) - 1 := by dsimp [t']; simp [h]
              have hle : t' j ≤ t j := by dsimp [t']; split_ifs <;> omega
              have pj1 : 1 ≤ t (j + 1) := hpos (j + 1)
              omega
        · have hM_half : (∑ i : Fin 5, t i + 1) / 2 ≤ M := le_max_right _ _
          omega
      exact colorable_cliqueBlowup_cycleFive_step rfl (hpos _) (hpos _) (by omega) (ih.mono hbound)

/-- **Geißer's chromatic bound** for every clique blowup of `C₅` (under standard Lean axioms). -/
theorem colorable_cliqueBlowup_cycleFive (t : Fin 5 → ℕ) :
    (cliqueBlowup (cycleGraph 5) t).Colorable
      (max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1)))
        ((∑ i : Fin 5, t i + 1) / 2)) :=
  colorable_cliqueBlowup_cycleFive_aux (∑ i : Fin 5, t i) t le_rfl

private lemma five_mul_sub_one_div_four_eq_ceil {x : ℕ} (hx : 4 ≤ x) :
    (5 * x + 2) / 4 = ⌈((5 : ℚ) * x - 1) / 4⌉₊ := by
  have h1 : (((5 * x + 2) / 4 : ℕ) : ℚ) - 1 < ((5 : ℚ) * x - 1) / 4 := by
    have h4 : (4 * ((5 * x + 2) / 4) : ℕ) ≤ 5 * x + 2 := Nat.mul_div_le _ 4
    have h4q : (4 : ℚ) * ((5 * x + 2) / 4 : ℕ) ≤ 5 * (x : ℚ) + 2 := by exact_mod_cast h4
    linarith
  have h2 : ((5 : ℚ) * x - 1) / 4 ≤ ((5 * x + 2) / 4 : ℕ) := by
    have hmod : (5 * x + 2) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hdiv : 4 * ((5 * x + 2) / 4) + (5 * x + 2) % 4 = 5 * x + 2 := Nat.div_add_mod _ _
    have hdivq : (4 : ℚ) * ((5 * x + 2) / 4 : ℕ) + ((5 * x + 2) % 4 : ℕ) = 5 * (x : ℚ) + 2 := by
      exact_mod_cast hdiv
    have hmodq : ((5 * x + 2) % 4 : ℕ) ≤ (3 : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp hmod
    linarith
  have hceil_le : ⌈((5 : ℚ) * x - 1) / 4⌉₊ ≤ (5 * x + 2) / 4 := Nat.ceil_le.mpr h2
  have hle_ceil : (5 * x + 2) / 4 ≤ ⌈((5 : ℚ) * x - 1) / 4⌉₊ := by
    have hpos : 1 ≤ (5 * x + 2) / 4 := by omega
    by_contra hlt
    push Not at hlt
    have hle1 : ⌈((5 : ℚ) * x - 1) / 4⌉₊ ≤ (5 * x + 2) / 4 - 1 := by omega
    have hq : ((5 : ℚ) * x - 1) / 4 ≤ ⌈((5 : ℚ) * x - 1) / 4⌉₊ := Nat.le_ceil _
    have hq2 : (⌈((5 : ℚ) * x - 1) / 4⌉₊ : ℚ) ≤ ((5 * x + 2) / 4 - 1 : ℕ) := by exact_mod_cast hle1
    have hq3 : ((5 * x + 2) / 4 - 1 : ℕ) = (((5 * x + 2) / 4 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub hpos]; simp
    linarith
  exact le_antisymm hle_ceil hceil_le

/-- **Geißer's bound on class `\mathcal{C}`**: every graph `G ∈ \mathcal{C}` satisfies
`χ(G) ≤ ⌈(5 ω(G) - 1) / 4⌉` (under standard Lean axioms). -/
theorem InClassC.chromaticNumber_le {V : Type*} {G : SimpleGraph V}
    (hG : InClassC G) :
    G.chromaticNumber ≤ (⌈((5 : ℚ) * G.cliqueNum - 1) / 4⌉₊ : ℕ∞) := by
  obtain ⟨ℓ, t, ht, ⟨e⟩⟩ := hG
  rw [chromaticNumber_congr e, cliqueNum_congr e]
  set H := cliqueBlowup (cycleGraph 5) t
  have hcl : ((⊥ : SimpleGraph (Fin ℓ)) ⊕g H).cliqueNum = H.cliqueNum := by
    rw [cliqueNum_sum]
    have h2 : 2 ≤ H.cliqueNum := by
      rw [cliqueNum_cliqueBlowup_cycleFive]
      have h0 := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (0 : Fin 5))
      have p0 := ht 0; have p1 := ht 1; dsimp at h0; omega
    have hbot : (⊥ : SimpleGraph (Fin ℓ)).cliqueNum ≤ 1 := by
      by_cases hl : ℓ = 0
      · subst hl; rw [cliqueNum_of_isEmpty]; omega
      · have : Nonempty (Fin ℓ) := ⟨⟨0, Nat.pos_of_ne_zero hl⟩⟩
        rw [cliqueNum_bot]
    exact max_eq_right (hbot.trans (by omega))
  rw [hcl, chromaticNumber_sum]
  refine max_le ?_ ?_
  · have hbot : (⊥ : SimpleGraph (Fin ℓ)).chromaticNumber ≤ 1 := by
      by_cases hl : ℓ = 0
      · subst hl; rw [chromaticNumber_eq_zero_of_isEmpty]; simp
      · have : Nonempty (Fin ℓ) := ⟨⟨0, Nat.pos_of_ne_zero hl⟩⟩
        rw [chromaticNumber_bot]
    refine hbot.trans (Nat.cast_le.mpr ?_)
    have h2 : 2 ≤ H.cliqueNum := by
      rw [cliqueNum_cliqueBlowup_cycleFive]
      have h0 := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (0 : Fin 5))
      have p0 := ht 0; have p1 := ht 1; dsimp at h0; omega
    have hq : (1 : ℚ) ≤ ((5 : ℚ) * H.cliqueNum - 1) / 4 := by
      have h2q : (2 : ℚ) ≤ (H.cliqueNum : ℚ) := by exact_mod_cast h2
      linarith
    have hc : 1 ≤ ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ := by
      by_contra h0
      have hz : ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ = 0 := by omega
      have hle : ((5 : ℚ) * H.cliqueNum - 1) / 4 ≤ 0 := Nat.ceil_eq_zero.mp hz
      linarith
    exact hc
  · have hcol := colorable_cliqueBlowup_cycleFive t
    have hbound : max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1)))
        ((∑ i : Fin 5, t i + 1) / 2) ≤ ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ := by
      have hw : H.cliqueNum =
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 ↦ t i + t (i + 1)) :=
        cliqueNum_cliqueBlowup_cycleFive t
      rw [← hw]
      have hsum_le : 2 * ∑ i : Fin 5, t i ≤ 5 * H.cliqueNum := by
        have hle : ∀ i : Fin 5, t i + t (i + 1) ≤ H.cliqueNum := fun i ↦ by
          rw [hw]; exact Finset.le_sup' (fun j : Fin 5 ↦ t j + t (j + 1)) (Finset.mem_univ i)
        have hsum5 : ∑ i : Fin 5, (t i + t (i + 1)) ≤ 5 * H.cliqueNum := by
          calc ∑ i : Fin 5, (t i + t (i + 1)) ≤ ∑ _i : Fin 5, H.cliqueNum :=
                Finset.sum_le_sum fun i _ ↦ hle i
            _ = 5 * H.cliqueNum := by simp [Finset.sum_const, smul_eq_mul]
        have hsum2 : ∑ i : Fin 5, (t i + t (i + 1)) = 2 * ∑ i : Fin 5, t i := by
          rw [Finset.sum_add_distrib]
          have hshift : (∑ i : Fin 5, t (i + 1)) = ∑ i : Fin 5, t i := by
            refine Finset.sum_bij (fun i _ ↦ i + 1) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ add_right_cancel h)
              (fun b _ ↦ ⟨b - 1, Finset.mem_univ _, sub_add_cancel b 1⟩)
              (fun _ _ ↦ rfl)
          rw [hshift, two_mul]
        omega
      have hceil_ge_w : H.cliqueNum ≤ ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ := by
        have h2 : 2 ≤ H.cliqueNum := by
          rw [hw]
          have h0 := Finset.le_sup' (fun i : Fin 5 ↦ t i + t (i + 1)) (Finset.mem_univ (0 : Fin 5))
          have p0 := ht 0; have p1 := ht 1; dsimp at h0; omega
        by_contra hlt
        push Not at hlt
        have hle1 : ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ ≤ H.cliqueNum - 1 := by omega
        have hq : ((5 : ℚ) * H.cliqueNum - 1) / 4 ≤ ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ :=
          Nat.le_ceil _
        have hq2 : (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ : ℚ) ≤ ((H.cliqueNum - 1 : ℕ) : ℚ) := by
          exact_mod_cast hle1
        have hq3 : ((H.cliqueNum - 1 : ℕ) : ℚ) = (H.cliqueNum : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        have h2q : (2 : ℚ) ≤ H.cliqueNum := by exact_mod_cast h2
        linarith
      have hceil_ge_half : (∑ i : Fin 5, t i + 1) / 2 ≤ ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ := by
        by_contra hlt
        push Not at hlt
        have h1 : ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ + 1 ≤ (∑ i : Fin 5, t i + 1) / 2 := by omega
        have h2 : 2 * (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ + 1) ≤ ∑ i : Fin 5, t i + 1 := by
          omega
        have h3 : 4 * (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ + 1) ≤ 5 * H.cliqueNum + 2 := by
          omega
        have hq : ((5 : ℚ) * H.cliqueNum - 1) / 4 ≤ ⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ :=
          Nat.le_ceil _
        have h3q :
            (4 : ℚ) * (⌈((5 : ℚ) * H.cliqueNum - 1) / 4⌉₊ + 1) ≤ 5 * (H.cliqueNum : ℚ) + 2 := by
          exact_mod_cast h3
        linarith
      exact max_le hceil_ge_w hceil_ge_half
    exact (hcol.mono hbound).chromaticNumber_le

/-- The optimal `\chi`-binding function `\phi : \mathbb{N} \to \mathbb{N}`:
`\phi(0) = 0`, `\phi(1) = 1`, `\phi(2) = 4`, `\phi(3) = 6`, `\phi(x) = \lceil(5x-1)/4\rceil`
for `x ≥ 4`. -/
@[expose] def optChiBound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 6
  | x + 4 => (5 * (x + 4) + 2) / 4

@[simp] lemma optChiBound_zero : optChiBound 0 = 0 := rfl
@[simp] lemma optChiBound_one : optChiBound 1 = 1 := rfl
@[simp] lemma optChiBound_two : optChiBound 2 = 4 := rfl
@[simp] lemma optChiBound_three : optChiBound 3 = 6 := rfl

lemma optChiBound_of_four_le {x : ℕ} (hx : 4 ≤ x) :
    optChiBound x = ⌈((5 : ℚ) * x - 1) / 4⌉₊ := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 4 := ⟨x - 4, by omega⟩
  exact five_mul_sub_one_div_four_eq_ceil hx

lemma le_optChiBound (x : ℕ) : x ≤ optChiBound x := by
  match x with
  | 0 => simp
  | 1 => simp
  | 2 => decide
  | 3 => decide
  | k + 4 => simp [optChiBound]; omega

lemma add_one_le_optChiBound_of_four_le {x : ℕ} (hx : 4 ≤ x) :
    x + 1 ≤ optChiBound x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 4 := ⟨x - 4, by omega⟩
  simp [optChiBound]; omega

lemma add_one_eq_optChiBound_iff {x : ℕ} (hx : 4 ≤ x) :
    x + 1 = optChiBound x ↔ x = 4 ∨ x = 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 4 := ⟨x - 4, by omega⟩
  simp [optChiBound]; omega

lemma add_one_lt_optChiBound_of_six_le {x : ℕ} (hx : 6 ≤ x) :
    x + 1 < optChiBound x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 6 := ⟨x - 6, by omega⟩
  have heq : k + 6 = (k + 2) + 4 := by omega
  rw [heq]; simp [optChiBound]; omega

/-- The extremal subclass `\mathcal{C}_t` of graphs `G ∈ \mathcal{C}` with `ω(G) = t` and
`χ(G) = ⌈(5t - 1)/4⌉`. -/
@[expose] def InClassCAt (t : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  InClassC G ∧ G.cliqueNum = t ∧ G.chromaticNumber = (⌈((5 : ℚ) * t - 1) / 4⌉₊ : ℕ∞)

lemma inClassCAt_def (t : ℕ) {V : Type*} (G : SimpleGraph V) :
    InClassCAt t G =
      (InClassC G ∧ G.cliqueNum = t ∧ G.chromaticNumber = (⌈((5 : ℚ) * t - 1) / 4⌉₊ : ℕ∞)) := rfl

@[grind =]
theorem inClassCAt_iff (t : ℕ) {V : Type*} (G : SimpleGraph V) :
    InClassCAt t G ↔
      InClassC G ∧ G.cliqueNum = t ∧ G.chromaticNumber = (⌈((5 : ℚ) * t - 1) / 4⌉₊ : ℕ∞) :=
  Iff.rfl

/-- A function `f : \mathbb{N} \to \mathbb{N}` is a **\chi-binding function** for a graph class `P`
if `f 1 = 1`, `x ≤ f x` for all `x ≥ 1`, and every finite nonempty graph `G` in `P` satisfies
`χ(G) ≤ f(ω(G))`. -/
@[expose] def IsChiBindingFunction (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ (∀ x, 1 ≤ x → x ≤ f x) ∧
    ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
      P G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

lemma isChiBindingFunction_def (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (f : ℕ → ℕ) :
    IsChiBindingFunction P f =
      (f 1 = 1 ∧ (∀ x, 1 ≤ x → x ≤ f x) ∧
        ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
          P G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)) := rfl

/-- `f : \mathbb{N} \to \mathbb{N}` is the **smallest \chi-binding function** for `P` if it is a
`\chi`-binding function for `P` and pointwise minimal on `x ≥ 1` among all `\chi`-binding
functions for `P`. -/
@[expose] def IsSmallestChiBindingFunction (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (f : ℕ → ℕ) : Prop :=
  IsChiBindingFunction P f ∧
    ∀ x, 1 ≤ x → ∀ g : ℕ → ℕ, IsChiBindingFunction P g → f x ≤ g x

lemma isSmallestChiBindingFunction_def (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (f : ℕ → ℕ) :
    IsSmallestChiBindingFunction P f =
      (IsChiBindingFunction P f ∧
        ∀ x, 1 ≤ x → ∀ g : ℕ → ℕ, IsChiBindingFunction P g → f x ≤ g x) := rfl

/-- Attainment helper: if `f` is a `\chi`-binding function for `P` and for every `k ≥ 1` some
finite nonempty graph `G ∈ P` with `ω(G) = k` achieves `χ(G) = f k`, then `f` is the smallest
`\chi`-binding function for `P`, and `f k` equals the maximum chromatic number
`sSup { n | ∃ G ∈ P, ω(G) = k ∧ χ(G) = n }`. -/
theorem IsSmallestChiBindingFunction.of_attainment
    {P : ∀ {V : Type}, SimpleGraph V → Prop} {f : ℕ → ℕ}
    (hf : IsChiBindingFunction P f)
    (hatt : ∀ k : ℕ, 1 ≤ k → ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      P G ∧ G.cliqueNum = k ∧ G.chromaticNumber = (f k : ℕ∞)) :
    IsSmallestChiBindingFunction P f ∧
      ∀ k : ℕ, 1 ≤ k →
        sSup { n : ℕ | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
          P G ∧ G.cliqueNum = k ∧ G.chromaticNumber = (n : ℕ∞) } = f k := by
  refine ⟨⟨hf, fun x hx g hg ↦ ?_⟩, fun k hk ↦ ?_⟩
  · obtain ⟨V, _, _, G, hP, hcl, hchi⟩ := hatt x hx
    have hle := hg.2.2 V G hP
    rw [hcl, hchi, Nat.cast_le] at hle
    exact hle
  · let S : Set ℕ :=
      { n : ℕ | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
        P G ∧ G.cliqueNum = k ∧ G.chromaticNumber = (n : ℕ∞) }
    have hne : S.Nonempty := ⟨f k, hatt k hk⟩
    have hbdd : BddAbove S := ⟨f k, by
      rintro n ⟨V, _, _, G, hP, hcl, hchi⟩
      have hle := hf.2.2 V G hP
      rw [hcl, hchi, Nat.cast_le] at hle
      exact hle⟩
    exact le_antisymm (csSup_le hne fun n hn ↦ by
      rcases hn with ⟨V, _, _, G, hP, hcl, hchi⟩
      have hle := hf.2.2 V G hP
      rw [hcl, hchi, Nat.cast_le] at hle
      exact hle) (le_csSup hbdd (hatt k hk))

end CliqueBlowupAndClassC

end Papers.arxiv_2405_17819
