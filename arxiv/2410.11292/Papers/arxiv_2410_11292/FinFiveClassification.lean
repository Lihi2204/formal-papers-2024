module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.FigIrreqDefs

/-!
# Classification of Irreducibly Quantified Five-State Interactions

Formalizes Section 4 (`sec:appendix`, `main.tex:682-683, 694-704`, `irrq.tex`, `not_irreq.tex`)
for `Fin 5`: non-irreducibility on the `interactionNotIrreqA/B/C` classes, 22-catalog
classification of separable `Fin 5` interactions, and completeness of `figIrreqList`.

## Main declarations

- `Papers.arxiv_2410_11292.not_isIrreduciblyQuantified_of_isEquivalent_notIrreqA`,
  `Papers.arxiv_2410_11292.not_isIrreduciblyQuantified_of_isEquivalent_notIrreqB`,
  `Papers.arxiv_2410_11292.not_isIrreduciblyQuantified_of_isEquivalent_notIrreqC`
- `Papers.arxiv_2410_11292.exists_mem_catalog22_isEquivalent`
- `Papers.arxiv_2410_11292.exists_mem_figIrreqList_isEquivalent`
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset Function Relation

/-! ### 1. Equivalence Transfer and Refutation of `fig:not-irreq` Classes -/

private lemma list_getD_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma mem_congr_mapPhi_iff {S S' : Type*} {I : Interaction S} {e : S ≃ S'} {ξ : S' → ℝ} :
    ξ ∈ (I.congr e).mapPhi ↔ (ξ ∘ e) ∈ I.mapPhi := by
  rw [Interaction.mem_mapPhi_iff, Interaction.mem_mapPhi_iff, Interaction.isConserved_iff,
    Interaction.isConserved_iff]
  refine ⟨fun h a b c d hadj ↦ h (e a) (e b) (e c) (e d) ?_, fun h a b c d hadj ↦ ?_⟩
  · rw [Interaction.congr_adj, e.symm_apply_apply, e.symm_apply_apply,
      e.symm_apply_apply, e.symm_apply_apply]; exact hadj
  · rw [Interaction.congr_adj] at hadj; simpa only [comp_apply, e.apply_symm_apply] using
      h (e.symm a) (e.symm b) (e.symm c) (e.symm d) hadj

private lemma completeGraph_connected_fin3 : (⊤ : SimpleGraph (Fin 3)).Connected where
  preconnected a b := (eq_or_ne a b).elim (fun h ↦ h ▸ ⟨.nil⟩) fun h ↦ ⟨.cons h .nil⟩
  nonempty := ⟨0⟩

private lemma conserved_arc_of_mem_mapPhi {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ (ofArcList n L).mapPhi) (a b c d : Fin n) (hne : (a, b) ≠ (c, d))
    (hmem : ((a.1, b.1), (c.1, d.1)) ∈ L) : ξ a + ξ b = ξ c + ξ d :=
  (Interaction.mem_mapPhi_iff _).mp hξ a b c d
    ((ofArcList_adj n L (a, b) (c, d)).mpr ⟨hne, Or.inl hmem⟩)

private lemma intFun_mem_mapPhi_of_check (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : ℕ → ℤ)
    (h : L.all (fun e ↦ f e.1.1 + f e.1.2 == f e.2.1 + f e.2.2) = true) :
    (fun s : Fin 5 ↦ (f s.1 : ℝ)) ∈ (ofArcList 5 L).mapPhi := by
  rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]; intro a b c d hadj
  rcases ((ofArcList_adj 5 L (a, b) (c, d)).mp hadj).2 with hm | hm
  · exact_mod_cast beq_iff_eq.mp (List.all_eq_true.mp h _ hm)
  · exact_mod_cast (beq_iff_eq.mp (List.all_eq_true.mp h _ hm)).symm

private lemma not_irreq_closed_arcs {K : Interaction (Fin 5)} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hK : K = ofArcList 5 L) (w : List ℤ)
    (hw : L.all (fun e ↦ w.getD e.1.1 0 + w.getD e.1.2 0 ==
      w.getD e.2.1 0 + w.getD e.2.2 0) = true) (p : Fin 5 → Bool)
    (hclosed : ((List.finRange 5).filter p).all (fun a ↦ ((List.finRange 5).filter p).all fun b ↦
      (List.finRange 5).all fun c ↦ (List.finRange 5).all fun d ↦
        !(decide (w.getD a.1 0 + w.getD b.1 0 = w.getD c.1 0 + w.getD d.1 0)) ||
          (p c && p d)) = true)
    (η η' : Fin 3 → Fin 5) (hη : ∃ x, p (η x) = false) (hη' : ∀ x, p (η' x) = true)
    (hsum : ∀ ξ : Fin 5 → ℝ, (∀ a b c d : Fin 5, (a, b) ≠ (c, d) →
        ((a.1, b.1), (c.1, d.1)) ∈ L → ξ a + ξ b = ξ c + ξ d) →
      ξ (η 0) + ξ (η 1) + ξ (η 2) = ξ (η' 0) + ξ (η' 1) + ξ (η' 2))
    {I : Interaction (Fin 5)} (heq : I.IsEquivalent K) : ¬ I.IsIrreduciblyQuantified := by
  intro hI; obtain ⟨e, he⟩ := Interaction.isEquivalent_iff.mp heq; let I' := I.congr e
  have hmap : I'.mapPhi = K.mapPhi := by ext ξ; rw [mem_congr_mapPhi_iff, he]
  have hwcc := (I.congr_isIrreduciblyQuantified_iff e).mpr hI (⊤ : SimpleGraph (Fin 3))
    completeGraph_connected_fin3 η' η fun ξ ↦ by
      have hξK : ξ.1 ∈ (ofArcList 5 L).mapPhi := hK ▸ hmap ▸ ξ.2
      simp only [Interaction.configSum_def, Fin.sum_univ_three]
      exact (hsum ξ.1 fun a b c d hn hm ↦ conserved_arc_of_mem_mapPhi hξK a b c d hn hm).symm
  rw [I'.configDigraph_toWCC_eq_iff (⊤ : SimpleGraph (Fin 3))] at hwcc
  have hwI' : (fun s : Fin 5 ↦ (w.getD s.1 0 : ℝ)) ∈ I'.mapPhi :=
    hmap ▸ hK ▸ intFun_mem_mapPhi_of_check L (w.getD · 0) hw
  have hpres : ∀ ζ : Fin 3 → Fin 5,
      ReflTransGen (I'.configDigraph (⊤ : SimpleGraph (Fin 3))).Adj η' ζ →
        ∀ z, p (ζ z) = true := fun ζ hr ↦ by
    induction hr with | refl => exact hη' | @tail b c _ hbc ih =>
      obtain ⟨x, y, _, hadj, hrest⟩ := (I'.configDigraph_adj (⊤ : SimpleGraph (Fin 3)) b c).mp hbc
      have heqW : ((w.getD (b x).1 0 + w.getD (b y).1 0 : ℤ) : ℝ) =
          ((w.getD (c x).1 0 + w.getD (c y).1 0 : ℤ) : ℝ) := by
        simpa only [Int.cast_add] using hwI' (b x) (b y) (c x) (c y) hadj
      have heqZ := Int.cast_injective heqW
      have hc4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hclosed (b x) (List.mem_filter.mpr ⟨List.mem_finRange _, ih x⟩))
        (b y) (List.mem_filter.mpr ⟨List.mem_finRange _, ih y⟩))
        (c x) (List.mem_finRange _)) (c y) (List.mem_finRange _)
      simp only [heqZ, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc4
      intro z; by_cases hzx : z = x; · exact hzx ▸ hc4.1
      · by_cases hzy : z = y; · exact hzy ▸ hc4.2
        · exact hrest z hzx hzy ▸ ih z
  obtain ⟨x, hx⟩ := hη; exact Bool.noConfusion ((hpres η hwcc x).symm.trans hx)

/-- No interaction equivalent to `interactionNotIrreqA` (`fig:not-irreq` (A), `main.tex:699`,
`not_irreq.tex:3-56`) is irreducibly quantified. -/
theorem not_isIrreduciblyQuantified_of_isEquivalent_notIrreqA {I : Interaction (Fin 5)}
    (heq : I.IsEquivalent interactionNotIrreqA) : ¬ I.IsIrreduciblyQuantified :=
  not_irreq_closed_arcs interactionNotIrreqA_def [0, 2, -2, 1, -3]
    (by rw [interactionNotIrreqAArcs_def]; decide) (· == 2) (by decide) ![0, 4, 4] ![2, 2, 2]
    ⟨0, by decide⟩ (fun x ↦ by fin_cases x <;> decide) (fun ξ hL ↦ by
      rw [interactionNotIrreqAArcs_def] at hL
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hL 0 0 1 2 (by decide) (by decide), hL 0 1 3 3 (by decide) (by decide),
        hL 0 2 3 4 (by decide) (by decide)]) heq

/-- No interaction equivalent to `interactionNotIrreqB` (`fig:not-irreq` (B), `main.tex:700`,
`not_irreq.tex:58-110`) is irreducibly quantified. -/
theorem not_isIrreduciblyQuantified_of_isEquivalent_notIrreqB {I : Interaction (Fin 5)}
    (heq : I.IsEquivalent interactionNotIrreqB) : ¬ I.IsIrreduciblyQuantified :=
  not_irreq_closed_arcs interactionNotIrreqB_def [0, 2, -2, 1, 5]
    (by rw [interactionNotIrreqBArcs_def]; decide) (· == 1) (by decide) ![0, 3, 4] ![1, 1, 1]
    ⟨0, by decide⟩ (fun x ↦ by fin_cases x <;> decide) (fun ξ hL ↦ by
      rw [interactionNotIrreqBArcs_def] at hL
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hL 0 0 1 2 (by decide) (by decide), hL 0 1 3 3 (by decide) (by decide),
        hL 1 3 2 4 (by decide) (by decide)]) heq

/-- No interaction equivalent to `interactionNotIrreqC` (`fig:not-irreq` (C), `main.tex:701`,
`not_irreq.tex:112-164`) is irreducibly quantified. -/
theorem not_isIrreduciblyQuantified_of_isEquivalent_notIrreqC {I : Interaction (Fin 5)}
    (heq : I.IsEquivalent interactionNotIrreqC) : ¬ I.IsIrreduciblyQuantified :=
  not_irreq_closed_arcs interactionNotIrreqC_def [0, 2, -2, 1, -5]
    (by rw [interactionNotIrreqCArcs_def]; decide) (fun s ↦ s == 1 || s == 4) (by decide)
    ![0, 2, 3] ![1, 1, 4] ⟨0, by decide⟩ (fun x ↦ by fin_cases x <;> decide) (fun ξ hL ↦ by
      rw [interactionNotIrreqCArcs_def] at hL
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [hL 0 0 1 2 (by decide) (by decide), hL 0 1 3 3 (by decide) (by decide),
        hL 2 2 3 4 (by decide) (by decide)]) heq

/-! ### 2. Disjoint Non-Diagonal Equations and Separability Extraction -/

private def eq4Coord (a b c d j : ℕ) : ℤ :=
  (if j = a then 1 else 0) + (if j = b then 1 else 0) -
    (if j = c then 1 else 0) - (if j = d then 1 else 0)

private def eq4Lin (t : ℕ × ℕ × ℕ × ℕ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun ξ := ∑ j : Fin 5, ((eq4Coord t.1 t.2.1 t.2.2.1 t.2.2.2 j.1 : ℤ) : ℝ) * ξ j
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eq4Lin_apply_fin {a b c d : Fin 5} (ξ : Fin 5 → ℝ) :
    eq4Lin (a.1, b.1, c.1, d.1) ξ = ξ a + ξ b - ξ c - ξ d := by
  have hs (u : Fin 5) : ∑ j : Fin 5, (if j.1 = u.1 then ξ j else 0) = ξ u := by
    rw [Finset.sum_eq_single u (fun j _ hju ↦ ite_eq_right (fun h ↦ hju (Fin.ext h)))
      (fun h ↦ absurd (Finset.mem_univ u) h), ite_eq_left rfl]
  simp only [eq4Lin, LinearMap.coe_mk, AddHom.coe_mk, eq4Coord, Int.cast_sub, Int.cast_add,
    Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]

private def eqs45Tuples : List (ℕ × ℕ × ℕ × ℕ) :=
  let r := List.range 5
  (r.flatMap fun a ↦ r.flatMap fun c ↦
    (r.filter fun d ↦ c < d && a != c && a != d).map fun d ↦ (a, a, c, d)) ++
  (r.flatMap fun a ↦ (r.filter fun b ↦ a < b).flatMap fun b ↦
    (r.filter fun c ↦ a < c && b != c).flatMap fun c ↦
      (r.filter fun d ↦ c < d && a != d && b != d).map fun d ↦ (a, b, c, d))

private lemma eqs45Tuples_length : eqs45Tuples.length = 45 := by decide
private lemma eqs45Tuples_lt {i : ℕ} (hi : i < 45) : i < eqs45Tuples.length :=
  Nat.lt_of_lt_of_eq hi eqs45Tuples_length.symm
private def eq45Tuple (q : Fin 45) : ℕ × ℕ × ℕ × ℕ := eqs45Tuples[q.1]'(eqs45Tuples_lt q.2)

private lemma eq2_mem_eqs45Tuples {a c d : Fin 5} (hcd : c < d) (hac : a ≠ c) (had : a ≠ d) :
    (a.1, a.1, c.1, d.1) ∈ eqs45Tuples := by
  simp only [eqs45Tuples, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact Or.inl ⟨a.1, a.2, c.1, c.2, d.1, ⟨d.2, ⟨hcd, Fin.val_ne_of_ne hac⟩,
    Fin.val_ne_of_ne had⟩, rfl⟩

private lemma eq4_mem_eqs45Tuples {a b c d : Fin 5} (hab : a < b) (hcd : c < d) (hac : a < c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : (a.1, b.1, c.1, d.1) ∈ eqs45Tuples := by
  simp only [eqs45Tuples, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact Or.inr ⟨a.1, a.2, b.1, ⟨b.2, hab⟩, c.1, ⟨c.2, hac, Fin.val_ne_of_ne hbc⟩, d.1,
    ⟨d.2, ⟨hcd, Fin.val_ne_of_ne had⟩, Fin.val_ne_of_ne hbd⟩, rfl⟩

private lemma exists_eq45_of_not_le {I : Interaction (Fin 5)} (hsep : I.IsSeparable)
    {U : Submodule ℝ (Fin 5 → ℝ)} (hnot : ¬ U ≤ I.mapPhi) :
    ∃ q : Fin 45, I.mapPhi ≤ LinearMap.ker (eq4Lin (eq45Tuple q)) ∧
      ¬ U ≤ LinearMap.ker (eq4Lin (eq45Tuple q)) := by
  have hex : ∃ ξ₀ ∈ U, ξ₀ ∉ I.mapPhi := by by_contra h; push Not at h; exact hnot h
  obtain ⟨ξ₀, hξ₀U, hξ₀not⟩ := hex
  rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff] at hξ₀not; push Not at hξ₀not
  obtain ⟨a, b, c, d, hadj, hne⟩ := hξ₀not; have hsep' := I.isSeparable_iff.mp hsep
  have hac : a ≠ c := fun h ↦ I.ne_of_adj hadj
    (Prod.ext h (hsep' b d fun ξ ↦ by have := h ▸ ξ.2 a b c d hadj; linarith))
  have had : a ≠ d := fun h ↦ hne (by
    have hbc' := hsep' b c fun ξ ↦ by have := h ▸ ξ.2 a b c d hadj; linarith
    rw [h, hbc', add_comm])
  have hbc : b ≠ c := fun h ↦ hne (by
    have had' := hsep' a d fun ξ ↦ by have := h ▸ ξ.2 a b c d hadj; linarith
    rw [h, had', add_comm])
  have hbd : b ≠ d := fun h ↦ I.ne_of_adj hadj
    (Prod.ext (hsep' a c fun ξ ↦ by have := h ▸ ξ.2 a b c d hadj; linarith) h)
  have hnboth : ¬ (a = b ∧ c = d) := fun ⟨hab, hcd⟩ ↦ hac (hsep' a c fun ξ ↦ by
    have := ξ.2 a b c d hadj; rw [← hab, ← hcd] at this; linarith)
  have mk2 {x y : Fin 5} (hxy : x ≠ y) : ∃ x' y' : Fin 5, x' < y' ∧
      (∀ ξ : Fin 5 → ℝ, ξ x' + ξ y' = ξ x + ξ y) ∧ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) :=
    (lt_or_gt_of_ne hxy).elim (fun h ↦ ⟨x, y, h, fun _ ↦ rfl, Or.inl ⟨rfl, rfl⟩⟩)
      fun h ↦ ⟨y, x, h, fun _ ↦ add_comm _ _, Or.inr ⟨rfl, rfl⟩⟩
  have hmem : ∃ t ∈ eqs45Tuples, (∀ ξ : Fin 5 → ℝ, eq4Lin t ξ = ξ a + ξ b - ξ c - ξ d) ∨
      (∀ ξ : Fin 5 → ℝ, eq4Lin t ξ = ξ c + ξ d - ξ a - ξ b) := by
    by_cases hab : a = b
    · subst hab; obtain ⟨c₁, d₁, hc₁d₁, hcd₁, hceq⟩ := mk2 fun h ↦ hnboth ⟨rfl, h⟩
      have hd : a ≠ c₁ ∧ a ≠ d₁ := by
        rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hac, had⟩; exact ⟨had, hac⟩]
      exact ⟨(a.1, a.1, c₁.1, d₁.1), eq2_mem_eqs45Tuples hc₁d₁ hd.1 hd.2,
        Or.inl fun ξ ↦ by rw [eq4Lin_apply_fin]; linarith [hcd₁ ξ]⟩
    · by_cases hcd : c = d
      · subst hcd; obtain ⟨a₁, b₁, ha₁b₁, hab₁, haeq⟩ := mk2 hab
        have hd : c ≠ a₁ ∧ c ≠ b₁ := by
          rcases haeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact ⟨hac.symm, hbc.symm⟩; exact ⟨hbc.symm, hac.symm⟩]
        exact ⟨(c.1, c.1, a₁.1, b₁.1), eq2_mem_eqs45Tuples ha₁b₁ hd.1 hd.2,
          Or.inr fun ξ ↦ by rw [eq4Lin_apply_fin]; linarith [hab₁ ξ]⟩
      · obtain ⟨a₁, b₁, ha₁b₁, hab₁, haeq⟩ := mk2 hab
        obtain ⟨c₁, d₁, hc₁d₁, hcd₁, hceq⟩ := mk2 hcd
        have hd : a₁ ≠ c₁ ∧ a₁ ≠ d₁ ∧ b₁ ≠ c₁ ∧ b₁ ≠ d₁ := by
          rcases haeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by assumption, by assumption, by assumption, by assumption⟩
        rcases lt_or_gt_of_ne hd.1 with hlt | hgt
        · exact ⟨(a₁.1, b₁.1, c₁.1, d₁.1), eq4_mem_eqs45Tuples ha₁b₁ hc₁d₁ hlt hd.2.1
            hd.2.2.1 hd.2.2.2, Or.inl fun ξ ↦ by rw [eq4Lin_apply_fin]; linarith [hab₁ ξ, hcd₁ ξ]⟩
        · exact ⟨(c₁.1, d₁.1, a₁.1, b₁.1), eq4_mem_eqs45Tuples hc₁d₁ ha₁b₁ hgt hd.2.2.1.symm
            hd.2.1.symm hd.2.2.2.symm,
            Or.inr fun ξ ↦ by rw [eq4Lin_apply_fin]; linarith [hab₁ ξ, hcd₁ ξ]⟩
  obtain ⟨t, htmem, hlin⟩ := hmem; obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp htmem
  refine ⟨⟨i, Nat.lt_of_lt_of_eq hi eqs45Tuples_length⟩, fun ξ hξ ↦ LinearMap.mem_ker.mpr (by
    rw [eq45Tuple, hit]; rcases hlin with h | h <;> rw [h] <;> linarith [hξ a b c d hadj]),
    fun hU ↦ ?_⟩
  have h0 := LinearMap.mem_ker.mp (hU hξ₀U); rw [eq45Tuple, hit] at h0
  rcases hlin with h | h <;> rw [h] at h0 <;> exact hne (by linarith)

/-! ### 3. Catalog of 22 Five-State Interactions and Verified Bases -/

private structure CatEntry where
  freeCols : List ℕ
  basis : List (List ℤ)
  pivCerts : List (ℕ × List (ℕ × ℤ))

private def emptyCatEntry : CatEntry := ⟨[], [], []⟩

private def catData : List CatEntry := [
  ⟨[0,1,2,3,4], [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]], []⟩,
  ⟨[1,2,3,4], [[1,2,0,0,0],[1,0,2,0,0],[0,0,0,1,0],[0,0,0,0,1]], [(0,[(0,1)])]⟩,
  ⟨[2,3,4], [[0,-1,1,0,0],[1,2,0,2,0],[1,2,0,0,2]], [(0,[(0,1),(6,1)]),(1,[(6,1)])]⟩,
  ⟨[3,4], [[2,3,1,4,0],[2,1,3,0,4]],
   [(0,[(0,1),(2,1)]),(1,[(0,-1),(2,1),(4,2)]),(2,[(0,1),(2,3),(4,-2)])]⟩,
  ⟨[3,4], [[3,4,2,6,0],[3,2,4,0,6]], [(0,[(0,1),(8,1)]),(1,[(6,1),(8,1)]),(2,[(6,-1),(8,2)])]⟩,
  ⟨[2,3,4], [[2,1,3,0,0],[1,2,0,3,0],[0,0,0,0,1]], [(0,[(0,1),(3,1)]),(1,[(0,-1),(3,2)])]⟩,
  ⟨[3,4], [[3,4,2,5,0],[2,1,3,0,5]],
   [(0,[(0,1),(3,1),(5,2)]),(1,[(0,-2),(3,3),(5,1)]),(2,[(0,-1),(3,-1),(5,3)])]⟩,
  ⟨[3,4], [[1,3,-1,5,0],[4,2,6,0,5]],
   [(0,[(0,1),(3,1),(4,2)]),(1,[(0,-2),(3,3),(4,1)]),(2,[(0,-1),(3,-1),(4,3)])]⟩,
  ⟨[3,4], [[4,5,3,6,0],[2,1,3,0,6]],
   [(0,[(0,1),(3,1),(11,1)]),(1,[(0,-2),(3,4),(11,1)]),(2,[(11,1)])]⟩,
  ⟨[2,3,4], [[1,-1,3,0,0],[2,4,0,3,0],[0,0,0,0,1]], [(0,[(0,1),(2,1)]),(1,[(0,-1),(2,2)])]⟩,
  ⟨[3,4], [[-1,3,-5,1,0],[2,-2,6,0,1]], [(0,[(4,1)]),(1,[(2,1),(4,-1)]),(2,[(0,-1),(2,-1),(4,3)])]⟩,
  ⟨[3,4], [[3,-1,7,1,0],[-2,2,-6,0,1]], [(0,[(2,1),(7,-1)]),(1,[(7,1)]),(2,[(0,-1),(2,2),(7,-3)])]⟩,
  ⟨[3,4], [[1,5,-3,3,0],[2,-2,6,0,3]],
   [(0,[(0,1),(2,1),(9,1)]),(1,[(0,-1),(2,2),(9,-1)]),(2,[(9,1)])]⟩,
  ⟨[2,3,4], [[1,-1,3,0,0],[1,2,0,3,0],[1,2,0,0,3]], [(0,[(0,1),(3,1)]),(1,[(0,-1),(3,2)])]⟩,
  ⟨[2,3,4], [[1,1,1,0,0],[1,2,0,1,0],[-1,-2,0,0,1]], [(0,[(6,1)]),(1,[(0,1),(4,-2)])]⟩,
  ⟨[2,3,4], [[0,-1,1,0,0],[-1,-2,0,1,0],[2,4,0,0,1]], [(0,[(4,1)]),(1,[(0,-1),(4,2)])]⟩,
  ⟨[2,3,4], [[1,1,1,0,0],[-1,-2,0,2,0],[1,2,0,0,2]], [(0,[(0,1),(6,1)]),(1,[(6,1)])]⟩,
  ⟨[2,3,4], [[1,0,2,0,0],[-1,-2,0,2,0],[1,2,0,0,1]], [(0,[(0,1),(6,1)]),(1,[(6,1)])]⟩,
  ⟨[1,2,3,4], [[-1,1,0,0,0],[1,0,1,0,0],[1,0,0,1,0],[0,0,0,0,1]], [(0,[(1,1)])]⟩,
  ⟨[3,4], [[3,5,1,4,0],[1,-1,3,0,4]],
   [(0,[(0,1),(2,1),(4,1)]),(1,[(0,-1),(2,3),(4,-1)]),(2,[(0,-1),(2,-1),(4,3)])]⟩,
  ⟨[3,4], [[5,3,7,4,0],[-1,1,-3,0,4]],
   [(0,[(0,1),(2,2),(4,-1)]),(1,[(0,-1),(2,2),(4,1)]),(2,[(0,-1),(2,2),(4,-3)])]⟩,
  ⟨[3,4], [[5,7,3,6,0],[1,-1,3,0,6]],
   [(0,[(0,2),(2,2),(4,1)]),(1,[(0,-2),(2,4),(4,-1)]),(2,[(4,1)])]⟩
]

private def catalogInteractions : List (Interaction (Fin 5)) :=
  [interactionA, interactionB, interactionC, interactionD, interactionE, interactionF,
   interactionG, interactionH, interactionI, interactionJ, interactionK, interactionL,
   interactionM, interactionN, interactionO, interactionP, interactionQ, interactionR,
   interactionS, interactionNotIrreqA, interactionNotIrreqB, interactionNotIrreqC]

private def catalogArcsList : List (List ((ℕ × ℕ) × (ℕ × ℕ))) :=
  [interactionAArcs, interactionBArcs, interactionCArcs, interactionDArcs, interactionEArcs,
   interactionFArcs, interactionGArcs, interactionHArcs, interactionIArcs, interactionJArcs,
   interactionKArcs, interactionLArcs, interactionMArcs, interactionNArcs, interactionOArcs,
   interactionPArcs, interactionQArcs, interactionRArcs, interactionSArcs,
   interactionNotIrreqAArcs, interactionNotIrreqBArcs, interactionNotIrreqCArcs]

private lemma catData_length : catData.length = 22 := by decide
private lemma catData_lt {i : ℕ} (hi : i < 22) : i < catData.length :=
  Nat.lt_of_lt_of_eq hi catData_length.symm
private lemma catalogInteractions_lt {i : ℕ} (hi : i < 22) : i < catalogInteractions.length := hi
private lemma catalogArcsList_lt {i : ℕ} (hi : i < 22) : i < catalogArcsList.length := hi
private lemma figIrreqList_lt {i : ℕ} (hi : i < 19) : i < figIrreqList.length :=
  Nat.lt_of_lt_of_eq hi figIrreqList_length.symm

private def catInteract (m : Fin 22) : Interaction (Fin 5) :=
  catalogInteractions[m.1]'(catalogInteractions_lt m.2)
private def catArcs (m : Fin 22) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  catalogArcsList[m.1]'(catalogArcsList_lt m.2)
private def catEnt (m : Fin 22) : CatEntry := catData[m.1]'(catData_lt m.2)

private lemma catalogInteractions_eq_append : catalogInteractions =
    figIrreqList ++ [interactionNotIrreqA, interactionNotIrreqB, interactionNotIrreqC] := by
  rw [catalogInteractions, figIrreqList_def]; rfl

private lemma catalogInteractions_forall₂ :
    List.Forall₂ (fun I L ↦ I = ofArcList 5 L) catalogInteractions catalogArcsList := by
  rw [catalogInteractions, catalogArcsList, interactionA_def, interactionB_def, interactionC_def,
    interactionD_def, interactionE_def, interactionF_def, interactionG_def, interactionH_def,
    interactionI_def, interactionJ_def, interactionK_def, interactionL_def, interactionM_def,
    interactionN_def, interactionO_def, interactionP_def, interactionQ_def, interactionR_def,
    interactionS_def, interactionNotIrreqA_def, interactionNotIrreqB_def, interactionNotIrreqC_def]
  simp only [List.forall₂_cons, List.Forall₂.nil, and_self]

private def pairsCoord (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (idx, c) :: rest, j =>
    let a := L.getD idx ((0, 0), (0, 0))
    c * eq4Coord a.1.1 a.1.2 a.2.1 a.2.2 j + pairsCoord L rest j

private lemma pairsCoord_sum_eq_zero {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hL : ∀ a ∈ L, a.1.1 < 5 ∧ a.1.2 < 5 ∧ a.2.1 < 5 ∧ a.2.2 < 5)
    {ξ : Fin 5 → ℝ} (hξ : ξ ∈ (ofArcList 5 L).mapPhi) :
    ∀ ws : List (ℕ × ℤ), (∀ p ∈ ws, p.1 < L.length) →
      ∑ u : Fin 5, ((pairsCoord L ws u.1 : ℤ) : ℝ) * ξ u = 0
  | [], _ => by simp [pairsCoord]
  | (idx, c) :: rest, hws => by
    have hidx : idx < L.length := hws (idx, c) List.mem_cons_self
    have ha := hL (L[idx]'hidx) (List.getElem_mem hidx)
    let a₀ : Fin 5 := ⟨(L[idx]'hidx).1.1, ha.1⟩; let a₁ : Fin 5 := ⟨(L[idx]'hidx).1.2, ha.2.1⟩
    let a₂ : Fin 5 := ⟨(L[idx]'hidx).2.1, ha.2.2.1⟩; let a₃ : Fin 5 := ⟨(L[idx]'hidx).2.2, ha.2.2.2⟩
    have harc : ξ a₀ + ξ a₁ = ξ a₂ + ξ a₃ := (eq_or_ne (a₀, a₁) (a₂, a₃)).elim
      (fun h ↦ by rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2])
      (fun h ↦ conserved_arc_of_mem_mapPhi hξ a₀ a₁ a₂ a₃ h (List.getElem_mem hidx))
    have heq1 : ∑ u : Fin 5, ((c * eq4Coord a₀.1 a₁.1 a₂.1 a₃.1 u.1 : ℤ) : ℝ) * ξ u = 0 := by
      have ht (u : Fin 5) : ((c * eq4Coord a₀.1 a₁.1 a₂.1 a₃.1 u.1 : ℤ) : ℝ) * ξ u =
          (c : ℝ) * (((eq4Coord a₀.1 a₁.1 a₂.1 a₃.1 u.1 : ℤ) : ℝ) * ξ u) := by
        simp only [Int.cast_mul]; ring
      simp_rw [ht, ← Finset.mul_sum]; change (c : ℝ) * eq4Lin (a₀.1, a₁.1, a₂.1, a₃.1) ξ = 0
      rw [eq4Lin_apply_fin, harc]; ring
    have heq2 := pairsCoord_sum_eq_zero hL hξ rest fun p hp ↦ hws p (List.mem_cons_of_mem _ hp)
    simp only [pairsCoord, list_getD_eq L hidx ((0, 0), (0, 0)), Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    change (∑ u : Fin 5, ((c * eq4Coord a₀.1 a₁.1 a₂.1 a₃.1 u.1 : ℤ) : ℝ) * ξ u) +
      ∑ u : Fin 5, ((pairsCoord L rest u.1 : ℤ) : ℝ) * ξ u = 0; rw [heq1, heq2, add_zero]

private def checkCatEntry (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (e : CatEntry) : Bool :=
  let k := e.basis.length
  (e.freeCols.length == k) && decide (2 ≤ k ∧ k ≤ 5) && e.freeCols.all (· < 5) &&
  L.all (fun a ↦ decide (a.1.1 < 5 ∧ a.1.2 < 5 ∧ a.2.1 < 5 ∧ a.2.2 < 5)) &&
  ((List.range k).all fun r ↦ (List.range k).all fun s ↦
    let v := (e.basis.getD r []).getD (e.freeCols.getD s 0) 0
    if r == s then v != 0 else v == 0) &&
  (e.basis.all fun b ↦ L.all fun a ↦
    b.getD a.1.1 0 + b.getD a.1.2 0 == b.getD a.2.1 0 + b.getD a.2.2 0) &&
  ((List.range 5).all fun j ↦ e.freeCols.elem j || e.pivCerts.any fun pc ↦
    pc.1 == j && pc.2.all (fun p ↦ p.1 < L.length) && (pairsCoord L pc.2 j != 0) &&
    ((List.range 5).all fun u ↦ u == j || e.freeCols.elem u || pairsCoord L pc.2 u == 0))

private def checkCatData (arcs : List (List ((ℕ × ℕ) × (ℕ × ℕ)))) (data : List CatEntry) : Bool :=
  (arcs.zip data).all fun p ↦ checkCatEntry p.1 p.2

private lemma forall_getElem_of_zip_all {α β : Type*} (p : α × β → Bool) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).all p = true → l₁.length = l₂.length →
      ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), p (l₁[i]'h₁, l₂[i]'h₂) = true
  | [], _, _, _, _, h₁, _ => by cases h₁
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, hall, _, 0, _, _ => (Bool.and_eq_true _ _ |>.mp hall).1
  | _ :: as, _ :: bs, hall, hlen, i + 1, h₁, h₂ => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact forall_getElem_of_zip_all p as bs hall.2 hlen i
      (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private lemma catEntry_spec_of_check {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {e : CatEntry}
    (h : checkCatEntry L e = true) :
    let bVec : Fin e.basis.length → Fin 5 → ℝ := fun r j ↦ ((e.basis[r.1].getD j.1 0 : ℤ) : ℝ)
    (ofArcList 5 L).mapPhi = Submodule.span ℝ (Set.range bVec) ∧
      Module.finrank ℝ (ofArcList 5 L).mapPhi = e.basis.length := by
  simp only [checkCatEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hflen, _⟩, hf5⟩, hL5⟩, hpiv⟩, hbas⟩, hcov⟩ := h; let k := e.basis.length
  let bVec : Fin k → Fin 5 → ℝ := fun r j ↦ ((e.basis[r.1].getD j.1 0 : ℤ) : ℝ)
  have hb_mem (r : Fin k) : bVec r ∈ (ofArcList 5 L).mapPhi := intFun_mem_mapPhi_of_check L
    (fun j ↦ e.basis[r.1].getD j 0) (List.all_eq_true.mp hbas (e.basis[r.1]) (List.getElem_mem r.2))
  have hf_lt (s : Fin k) : e.freeCols.getD s.1 0 < 5 := by
    have hs : s.1 < e.freeCols.length := Nat.lt_of_lt_of_eq s.2 hflen.symm
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hf5 _
      (by rw [list_getD_eq e.freeCols hs 0]; exact List.getElem_mem hs))
  let fCol (s : Fin k) : Fin 5 := ⟨e.freeCols.getD s.1 0, hf_lt s⟩
  have hpiv_diag (r s : Fin k) : if r = s then bVec r (fCol s) ≠ 0 else bVec r (fCol s) = 0 := by
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hpiv r.1 (List.mem_range.mpr r.2)) s.1
      (List.mem_range.mpr s.2); have hget := list_getD_eq e.basis r.2 []
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, bne_iff_ne] at hs
      rw [ite_eq_left rfl]; dsimp only [bVec, fCol]; rw [← hget]; exact Int.cast_ne_zero.mpr hs
    · simp only [beq_iff_eq, Fin.val_ne_of_ne hrs, ↓reduceIte] at hs
      rw [ite_eq_right (fun he ↦ hrs he)]; dsimp only [bVec, fCol]; rw [← hget]
      exact Int.cast_eq_zero.mpr hs
  have hzero (s r : Fin k) (hrs : r ≠ s) : bVec r (fCol s) = 0 := by
    have h := hpiv_diag r s; rwa [ite_eq_right (fun he ↦ hrs he)] at h
  have hli : LinearIndependent ℝ bVec := Fintype.linearIndependent_iff.mpr fun c hc s ↦ by
    have h0 := congrFun hc (fCol s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by rw [hzero s r hrs, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ s) h)] at h0
    have hss := hpiv_diag s s; rw [ite_eq_left rfl] at hss
    exact (mul_eq_zero.mp h0).resolve_right hss
  have hspan_eq : (ofArcList 5 L).mapPhi = Submodule.span ℝ (Set.range bVec) := by
    refine le_antisymm (fun ξ hξ ↦ ?_)
      (Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hb_mem r))
    let rem : Fin 5 → ℝ := ξ - ∑ r : Fin k, (ξ (fCol r) / bVec r (fCol r)) • bVec r
    have hrem_mem : rem ∈ (ofArcList 5 L).mapPhi :=
      Submodule.sub_mem _ hξ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hb_mem r))
    have hrem_free (s : Fin k) : rem (fCol s) = 0 := by
      have hss := hpiv_diag s s; rw [ite_eq_left rfl] at hss
      simp only [rem, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s (fun r _ hrs ↦ by rw [hzero s r hrs, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ s) h), div_mul_cancel₀ _ hss, sub_self]
    have hrem_zero (j : Fin 5) : rem j = 0 := by
      have hj := List.all_eq_true.mp hcov j.1 (List.mem_range.mpr j.2)
      simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hj
      rcases hj with hjf | ⟨pc, _, ⟨⟨⟨_, hpL⟩, hnz⟩, hzero'⟩⟩
      · obtain ⟨s, hs, hfs⟩ := List.mem_iff_getElem.mp hjf
        have hs' : s < k := Nat.lt_of_lt_of_eq hs hflen
        exact (Fin.ext (by simp only [fCol, list_getD_eq e.freeCols hs 0]; exact hfs) :
          fCol ⟨s, hs'⟩ = j) ▸ hrem_free ⟨s, hs'⟩
      · have hsum0 := pairsCoord_sum_eq_zero
          (fun a ha ↦ decide_eq_true_eq.mp (List.all_eq_true.mp hL5 a ha))
          hrem_mem pc.2 (fun p hp ↦ decide_eq_true_eq.mp (List.all_eq_true.mp hpL p hp))
        rw [Finset.sum_eq_single j (fun u _ huj ↦ by
          have hu := List.all_eq_true.mp hzero' u.1 (List.mem_range.mpr u.2)
          simp only [Bool.or_eq_true, beq_iff_eq] at hu
          rcases hu with (huv | huf) | huc
          · exact absurd (Fin.ext huv) huj
          · obtain ⟨s, hs, hfs⟩ := List.mem_iff_getElem.mp (List.mem_of_elem_eq_true huf)
            have hs' : s < k := Nat.lt_of_lt_of_eq hs hflen
            have hfeq : fCol ⟨s, hs'⟩ = u :=
              Fin.ext (by simp only [fCol, list_getD_eq e.freeCols hs 0]; exact hfs)
            rw [← hfeq, hrem_free, mul_zero]
          · rw [huc, Int.cast_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ j) h)] at hsum0
        exact (mul_eq_zero.mp hsum0).resolve_left (Int.cast_ne_zero.mpr hnz)
    rw [show ξ = ∑ r : Fin k, (ξ (fCol r) / bVec r (fCol r)) • bVec r from
      sub_eq_zero.mp (funext hrem_zero)]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  exact ⟨hspan_eq, by rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]⟩

/-! ### 4. Certified Downward Step Table and `Fin 5` Classification -/

private inductive StepCert where | z | n (i j : ℕ) (cv : ℤ) (ws : List (ℕ × ℤ)) | s (m' p : ℕ)

private def perm5 (code : ℕ) : ℕ → ℕ
  | 0 => code / 10000 | 1 => code / 1000 % 10 | 2 => code / 100 % 10
  | 3 => code / 10 % 10 | _ => code % 10

private def checkStepEntry (data : List CatEntry) (Lm : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (em : CatEntry) (t : ℕ × ℕ × ℕ × ℕ) : StepCert → Bool
  | .z => em.basis.all fun b ↦
      b.getD t.1 0 + b.getD t.2.1 0 == b.getD t.2.2.1 0 + b.getD t.2.2.2 0
  | .n i j cv ws =>
      let c (u : ℕ) := cv * eq4Coord t.1 t.2.1 t.2.2.1 t.2.2.2 u + pairsCoord Lm ws u
      i < 5 && j < 5 && i != j && cv != 0 && ws.all (fun p ↦ p.1 < Lm.length) &&
      c i != 0 && c i + c j == 0 && (List.range 5).all fun u ↦ u == i || u == j || c u == 0
  | .s m' code =>
      let em' := data.getD m' emptyCatEntry
      m' < 22 && em'.basis.length + 1 == em.basis.length &&
      (List.range 5).all (fun x ↦ perm5 code x < 5) &&
      (List.range 5).all (fun y ↦ (List.range 5).any (fun x ↦ perm5 code x == y)) &&
      em'.basis.all fun b ↦
        let bAt (x : ℕ) := b.getD (perm5 code x) 0
        bAt t.1 + bAt t.2.1 == bAt t.2.2.1 + bAt t.2.2.2 &&
        Lm.all fun a ↦ bAt a.1.1 + bAt a.1.2 == bAt a.2.1 + bAt a.2.2

private def stepRows : List (ℕ × List StepCert) := [
  (0,[.s 1 1234,.s 1 1324,.s 1 1342,.s 1 3124,.s 1 3142,.s 1 3412,.s 1 10234,.s 1 10324,.s 1 10342,
    .s 1 30124,.s 1 30142,.s 1 30412,.s 1 12034,.s 1 13024,.s 1 13042,.s 1 31024,.s 1 31042,
    .s 1 34012,.s 1 12304,.s 1 13204,.s 1 13402,.s 1 31204,.s 1 31402,.s 1 34102,.s 1 12340,
    .s 1 13240,.s 1 13420,.s 1 31240,.s 1 31420,.s 1 34120,.s 18 1234,.s 18 1243,.s 18 1423,
    .s 18 2134,.s 18 2143,.s 18 4123,.s 18 2314,.s 18 2413,.s 18 4213,.s 18 2341,.s 18 2431,
    .s 18 4231,.s 18 40123,.s 18 40213,.s 18 40231]),
  (1,[.z,.n 2 3 1 [(0,-1)],.n 2 4 1 [(0,-1)],.n 1 3 1 [(0,-1)],.n 1 4 1 [(0,-1)],.s 2 1234,
    .n 0 1 (-1) [(0,1)],.s 5 1234,.s 5 1243,.s 9 30124,.s 9 30142,.s 15 40312,.n 0 1 1 [(0,2)],
    .s 5 2134,.s 5 2143,.s 9 31024,.s 9 31042,.s 15 43012,.s 9 1234,.s 9 2134,.s 15 1243,
    .n 0 3 (-1) [(0,1)],.s 17 1243,.s 17 2143,.s 9 1243,.s 9 2143,.s 15 1234,.n 0 4 (-1) [(0,1)],
    .s 17 1234,.s 17 2134,.s 5 1234,.s 5 1243,.s 13 1234,.s 5 2134,.s 5 2143,.s 13 2134,
    .n 0 3 (-1) [(0,1)],.s 14 1234,.s 14 1243,.n 0 4 (-1) [(0,1)],.s 14 1243,.s 14 1234,.s 2 1234,
    .s 16 1234,.s 16 1243]),
  (2,[.z,.n 1 4 (-1) [(0,1),(6,1)],.n 1 3 (-1) [(0,1),(6,1)],.n 1 3 1 [(0,-1)],.n 1 4 1 [(0,-1)],.z,
    .n 0 1 (-1) [(0,1)],.s 3 1234,.s 3 1243,.s 4 1234,.s 4 1243,.n 0 1 (-1) [(0,1),(6,1)],
    .n 0 1 1 [(0,2)],.s 3 1243,.s 3 1234,.s 4 1243,.s 4 1234,.n 0 1 1 [(0,1),(6,-1)],.s 3 3412,
    .s 3 3421,.n 0 3 (-1) [(0,1),(6,1)],.n 0 3 (-1) [(0,1)],.s 4 3412,.s 4 3421,.s 3 3421,.s 3 3412,
    .n 0 3 1 [(0,2),(6,2)],.n 0 3 1 [(0,1),(6,2)],.s 4 3421,.s 4 3412,.s 3 1234,.s 3 1243,
    .n 0 1 (-1) [(0,1),(6,1)],.s 3 1243,.s 3 1234,.n 0 1 1 [(6,-1)],.n 0 3 (-1) [(0,1)],.s 3 3412,
    .s 3 3421,.n 0 3 1 [(6,1)],.s 3 3421,.s 3 3412,.z,.n 1 4 1 [(6,1)],.n 1 3 1 [(6,1)]]),
  (5,[.z,.n 0 1 1 [(5,1)],.n 2 4 1 [(0,-1)],.n 0 1 1 [(3,-1)],.n 1 4 1 [(0,-1)],.s 3 1234,
    .n 0 1 (-1) [(0,1)],.z,.n 3 4 1 [(5,1)],.n 0 1 (-1) [(3,1)],.s 3 10324,.n 0 4 1 [(5,1)],
    .n 0 1 1 [(0,2)],.n 0 1 1 [(0,3),(3,-1)],.s 3 1234,.n 0 1 1 [(0,3),(3,-1)],.s 6 1234,.s 8 1234,
    .n 0 1 (-1) [(5,2)],.n 0 1 (-1) [(0,3),(3,-2)],.s 6 10324,.n 0 1 (-1) [(0,3),(3,-2)],.s 3 10324,
    .s 8 10324,.s 4 12340,.s 7 1234,.n 1 4 (-1) [(5,-1)],.n 0 4 (-1) [(0,1)],.s 7 10324,.s 4 12340,
    .z,.n 3 4 1 [(3,-1)],.n 2 4 1 [(3,-1)],.n 0 1 1 [(0,2),(3,-1)],.s 3 1234,.s 6 1234,
    .n 0 1 (-1) [(0,2),(3,-1)],.n 1 4 1 [(5,-1)],.s 3 10324,.n 0 4 (-1) [(0,1)],.s 3 10324,
    .n 1 4 (-1) [(3,1)],.s 3 1234,.s 6 10324,.n 0 4 (-1) [(3,1)]]),
  (9,[.z,.n 0 1 2 [(2,-1)],.n 2 4 1 [(0,-1)],.n 0 1 (-2) [(0,2),(2,1)],.n 1 4 1 [(0,-1)],.s 3 3412,
    .n 0 1 (-1) [(0,1)],.n 0 1 (-2) [(2,1)],.s 4 12304,.n 0 1 (-2) [(0,2),(2,1)],.s 10 30142,
    .s 6 21403,.n 0 1 1 [(0,2)],.n 0 1 2 [(0,4),(2,-1)],.s 7 2143,.n 0 1 2 [(0,4),(2,-1)],
    .s 11 31042,.s 21 1234,.z,.n 0 1 (-1) [(0,1),(2,-1)],.n 1 4 1 [(2,1)],
    .n 0 1 (-1) [(0,1),(2,-1)],.n 0 4 1 [(2,1)],.s 4 12304,.n 3 4 (-1) [(2,-1)],.s 3 3412,
    .s 10 1234,.n 0 4 (-1) [(0,1)],.s 11 1234,.s 12 1234,.n 0 1 (-2) [(0,2),(2,1)],.s 4 12304,
    .n 3 4 1 [(2,-1)],.n 0 1 2 [(0,2),(2,-1)],.s 7 2143,.s 19 1234,.n 0 3 (-2) [(0,2)],.s 3 3412,
    .s 6 21403,.n 0 4 (-1) [(0,1)],.s 6 21403,.s 3 3412,.s 3 3412,.s 20 1234,.s 19 1234]),
  (13,[.z,.n 2 3 1 [(0,-1)],.n 2 4 1 [(0,-1)],.n 0 4 (-1) [(0,1),(3,1)],.n 0 3 (-1) [(0,1),(3,1)],
    .n 0 1 1 [(3,-1)],.n 0 1 (-1) [(0,1)],.n 2 4 (-1) [(0,-1),(3,1)],.n 2 3 (-1) [(0,-1),(3,1)],
    .s 6 2143,.s 6 2134,.n 0 1 (-1) [(3,1)],.n 0 1 1 [(0,2)],.s 6 2134,.s 6 2143,.s 20 31024,
    .s 20 31042,.n 0 1 1 [(0,2),(3,-1)],.n 3 4 1 [(3,1)],.s 19 2134,.s 8 23401,.n 0 3 (-1) [(0,1)],
    .s 8 23410,.n 0 3 (-1) [(0,1),(3,1)],.n 3 4 (-1) [(3,-1)],.s 19 2143,.s 8 23410,
    .n 0 4 (-1) [(0,1)],.s 8 23401,.n 0 4 (-1) [(0,1),(3,1)],.n 2 4 (-1) [(3,1)],
    .n 2 3 (-1) [(3,1)],.z,.s 6 2134,.s 6 2143,.n 0 1 1 [(0,1),(3,-1)],.n 0 3 (-1) [(0,1)],
    .n 0 4 1 [(3,1)],.n 0 3 (-1) [(0,1),(3,1)],.n 0 4 (-1) [(0,1)],.n 0 3 1 [(3,1)],
    .n 0 4 (-1) [(0,1),(3,1)],.n 0 1 1 [(0,1),(3,-1)],.s 19 2134,.s 19 2143]),
  (14,[.z,.n 2 3 1 [(0,-1)],.n 0 3 1 [(4,-1)],.n 0 4 1 [(6,-1)],.n 1 4 1 [(0,-1)],.s 3 3412,
    .n 0 1 (-1) [(0,1)],.n 1 4 1 [(4,1)],.s 3 10342,.s 3 10342,.s 19 30142,.s 6 21430,
    .n 0 1 1 [(0,2)],.s 3 13024,.n 2 3 1 [(6,1)],.s 19 31024,.s 3 13024,.s 6 24103,.s 3 3412,
    .s 6 24103,.n 2 3 (-1) [(6,-1)],.n 0 3 (-1) [(0,1)],.n 0 3 (-1) [(4,1)],.s 3 13024,.s 6 21430,
    .s 3 3412,.n 1 4 (-1) [(4,-1)],.n 0 4 (-1) [(0,1)],.s 3 10342,.n 0 4 (-1) [(6,1)],
    .n 1 4 1 [(6,-1)],.s 3 10342,.n 0 4 1 [(4,1)],.s 3 13024,.n 2 3 1 [(4,-1)],.n 0 3 1 [(6,1)],
    .n 0 3 (-1) [(0,1)],.z,.n 0 1 (-1) [(0,1),(4,1)],.n 0 4 (-1) [(0,1)],.n 0 1 1 [(4,1)],.z,
    .s 3 3412,.n 0 1 (-1) [(0,1),(4,1)],.n 0 1 (-1) [(6,1)]]),
  (15,[.z,.n 2 3 1 [(0,-1)],.n 2 4 1 [(0,-1)],.n 1 3 1 [(0,-1)],.n 1 4 1 [(0,-1)],.n 0 3 2 [(4,-1)],
    .n 0 1 (-1) [(0,1)],.n 1 4 1 [(4,1)],.s 6 10342,.s 12 30124,.s 21 30142,.s 21 23410,
    .n 0 1 1 [(0,2)],.n 2 4 1 [(4,1)],.s 6 13042,.s 12 31024,.s 21 31042,.s 21 24310,.s 10 1234,
    .s 10 2134,.n 0 3 (-2) [(4,1)],.n 0 3 (-1) [(0,1)],.s 8 23410,.s 8 24310,.n 1 3 (-1) [(4,-1)],
    .n 2 3 (-1) [(4,-1)],.z,.n 0 3 (-1) [(0,1),(4,-1)],.n 0 1 1 [(4,1)],.n 0 1 (-1) [(0,1),(4,-1)],
    .n 1 4 1 [(0,-1),(4,1)],.s 6 10342,.s 8 23410,.n 2 4 1 [(0,-1),(4,1)],.s 6 13042,.s 8 24310,
    .n 0 3 (-1) [(0,1)],.n 1 4 (-1) [(4,1)],.n 2 4 (-1) [(4,1)],.n 0 3 (-2) [(0,2),(4,-1)],
    .n 2 4 1 [(0,-1),(4,1)],.n 1 4 1 [(0,-1),(4,1)],.n 0 3 2 [(0,2),(4,-1)],.s 6 13042,.s 6 10342]),
  (16,[.z,.n 1 4 1 [(0,-1),(6,1)],.n 2 4 1 [(0,-1)],.n 1 3 1 [(0,-1)],.n 1 4 1 [(0,-1)],
    .n 1 4 1 [(0,-1),(6,1)],.n 0 1 (-1) [(0,1)],.s 6 10324,.n 0 3 1 [(0,1),(6,-1)],.s 7 40213,
    .n 1 3 1 [(6,-1)],.n 0 3 1 [(0,1),(6,-1)],.n 0 1 1 [(0,2)],.n 0 4 1 [(0,1),(6,1)],.s 6 13042,
    .n 2 4 1 [(6,1)],.s 7 42031,.n 0 4 1 [(0,1),(6,1)],.s 20 1234,.s 19 2134,.s 6 10324,
    .n 0 3 (-1) [(0,1)],.s 7 40213,.n 1 3 (-1) [(6,1)],.s 19 1243,.s 20 2143,.s 6 13042,
    .n 0 4 (-1) [(0,1)],.n 2 4 (-1) [(6,-1)],.s 7 42031,.s 6 10324,.n 0 3 1 [(6,-1)],.s 19 2134,
    .n 0 4 1 [(6,1)],.s 6 13042,.s 19 1243,.n 0 3 (-1) [(0,1)],.n 0 1 1 [(0,1),(6,-1)],
    .n 0 1 1 [(6,-1)],.n 0 4 (-1) [(0,1)],.n 0 1 (-1) [(0,1),(6,-1)],.n 0 1 (-1) [(0,2),(6,-1)],
    .n 1 4 1 [(6,1)],.z,.n 0 1 (-1) [(0,2),(6,-1)]]),
  (17,[.z,.n 0 4 1 [(6,1)],.n 2 4 1 [(0,-1)],.n 1 3 1 [(0,-1)],.n 1 3 2 [(0,-2),(6,-1)],.s 4 3421,
    .n 0 1 (-1) [(0,1)],.s 7 10324,.s 3 10342,.s 3 10342,.s 7 40231,.n 1 3 2 [(6,-1)],
    .n 0 1 1 [(0,2)],.s 4 13240,.s 8 13042,.n 2 4 1 [(6,1)],.s 11 41320,.s 12 42310,.s 11 1234,
    .s 12 2134,.s 8 23401,.n 0 3 (-1) [(0,1)],.n 1 3 (-2) [(6,1)],.s 4 3421,.n 0 3 (-1) [(6,-1)],
    .s 4 13240,.n 0 1 (-1) [(6,-1)],.n 0 4 (-1) [(0,1)],.z,.n 0 1 (-1) [(0,1),(6,-1)],.s 7 10324,
    .s 3 10342,.s 8 23401,.s 4 13240,.s 8 13042,.n 0 4 1 [(0,1),(6,1)],.n 0 3 (-1) [(0,1)],
    .s 3 10342,.n 0 4 (-1) [(0,1),(6,1)],.n 0 4 (-1) [(0,1)],.n 0 4 1 [(6,1)],.s 3 10342,.s 4 3421,
    .n 2 4 (-1) [(6,1)],.s 7 40231]),
  (18,[.s 5 1234,.s 5 1324,.s 13 1342,.n 0 1 1 [(1,-1)],.s 14 3142,.s 14 3412,.s 5 1324,.s 5 1234,
    .s 13 10342,.n 0 1 (-1) [(1,1)],.s 14 30142,.s 14 30412,.n 2 3 1 [(1,1)],.s 5 23014,.s 14 14032,
    .s 5 23104,.s 14 32041,.s 13 34012,.n 2 3 (-1) [(1,-1)],.s 5 23104,.s 14 14302,.s 5 23014,
    .s 14 32401,.s 13 34102,.s 2 12340,.s 16 13240,.s 16 13420,.s 16 31240,.s 16 31420,.s 2 12340,
    .z,.n 3 4 1 [(1,-1)],.n 2 4 1 [(1,-1)],.n 0 3 1 [(1,1)],.s 14 3412,.s 14 32041,.n 0 2 1 [(1,1)],
    .s 14 3142,.s 14 32401,.s 14 30412,.s 14 30142,.n 1 4 (-1) [(1,1)],.s 14 14032,.s 14 14302,
    .n 0 4 (-1) [(1,1)]])
]

private def checkStepRow (arcs : List (List ((ℕ × ℕ) × (ℕ × ℕ)))) (data : List CatEntry)
    (r : ℕ × List StepCert) : Bool :=
  let Lm := arcs.getD r.1 []; let em := data.getD r.1 emptyCatEntry
  r.1 < 22 && r.2.length == 45 &&
    (eqs45Tuples.zip r.2).all fun tc ↦ checkStepEntry data Lm em tc.1 tc.2

private def checkStepTable (arcs : List (List ((ℕ × ℕ) × (ℕ × ℕ)))) (data : List CatEntry) : Bool :=
  (List.range 22).all (fun m ↦
    decide ((data.getD m emptyCatEntry).basis.length ≤ 2) || stepRows.any fun r ↦ r.1 == m) &&
  stepRows.all (checkStepRow arcs data)

private lemma tables_ok :
    (checkCatData catalogArcsList catData && checkStepTable catalogArcsList catData) = true := by
  rw [catalogArcsList, interactionAArcs_def, interactionBArcs_def, interactionCArcs_def,
    interactionDArcs_def, interactionEArcs_def, interactionFArcs_def, interactionGArcs_def,
    interactionHArcs_def, interactionIArcs_def, interactionJArcs_def, interactionKArcs_def,
    interactionLArcs_def, interactionMArcs_def, interactionNArcs_def, interactionOArcs_def,
    interactionPArcs_def, interactionQArcs_def, interactionRArcs_def, interactionSArcs_def,
    interactionNotIrreqAArcs_def, interactionNotIrreqBArcs_def, interactionNotIrreqCArcs_def]
  decide

private lemma checkCatData_eq_true : checkCatData catalogArcsList catData = true :=
  (Bool.and_eq_true _ _ |>.mp tables_ok).1
private lemma checkStepTable_eq_true : checkStepTable catalogArcsList catData = true :=
  (Bool.and_eq_true _ _ |>.mp tables_ok).2

private lemma catInteract_eq_ofArcList (m : Fin 22) : catInteract m = ofArcList 5 (catArcs m) :=
  (List.forall₂_iff_get.mp catalogInteractions_forall₂).2 m.1
    (catalogInteractions_lt m.2) (catalogArcsList_lt m.2)

private lemma catEntry_check_ok (m : Fin 22) : checkCatEntry (catArcs m) (catEnt m) = true :=
  forall_getElem_of_zip_all (fun p ↦ checkCatEntry p.1 p.2) catalogArcsList catData
    checkCatData_eq_true (by simp [catalogArcsList, catData_length])
    m.1 (catalogArcsList_lt m.2) (catData_lt m.2)

private lemma catEntry_spec (m : Fin 22) :
    let bVec : Fin (catEnt m).basis.length → Fin 5 → ℝ :=
      fun r j ↦ (((catEnt m).basis[r.1].getD j.1 0 : ℤ) : ℝ)
    (catInteract m).mapPhi = Submodule.span ℝ (Set.range bVec) ∧
      Module.finrank ℝ (catInteract m).mapPhi = (catEnt m).basis.length := by
  have h := catEntry_spec_of_check (catEntry_check_ok m)
  change (ofArcList 5 (catArcs m)).mapPhi = _ ∧ _ at h; rwa [← catInteract_eq_ofArcList m] at h

private lemma cat_arc_lt_five (m : Fin 22) :
    ∀ a ∈ catArcs m, a.1.1 < 5 ∧ a.1.2 < 5 ∧ a.2.1 < 5 ∧ a.2.2 < 5 := by
  have h := catEntry_check_ok m; simp only [checkCatEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fun a ha ↦ decide_eq_true_eq.mp (List.all_eq_true.mp h.1.1.1.2 a ha)

private lemma eq45Tuple_lt (q : Fin 45) : (eq45Tuple q).1 < 5 ∧ (eq45Tuple q).2.1 < 5 ∧
    (eq45Tuple q).2.2.1 < 5 ∧ (eq45Tuple q).2.2.2 < 5 := by
  have hmem : eq45Tuple q ∈ eqs45Tuples := List.getElem_mem (eqs45Tuples_lt q.2)
  simp only [eqs45Tuples, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range] at hmem
  rcases hmem with ⟨_, ha, _, hc, _, ⟨hd, _⟩, he⟩ |
    ⟨_, ha, _, ⟨hb, _⟩, _, ⟨hc, _⟩, _, ⟨hd, _⟩, he⟩ <;>
    rw [← he] <;> exact ⟨ha, by assumption, hc, hd⟩

private lemma eq4Lin_of_int_eq {t : ℕ × ℕ × ℕ × ℕ}
    (ht : t.1 < 5 ∧ t.2.1 < 5 ∧ t.2.2.1 < 5 ∧ t.2.2.2 < 5) (v : ℕ → ℤ)
    (h : v t.1 + v t.2.1 = v t.2.2.1 + v t.2.2.2) :
    eq4Lin t (fun x : Fin 5 ↦ (v x.1 : ℝ)) = 0 := by
  have hlin := eq4Lin_apply_fin (a := ⟨t.1, ht.1⟩) (b := ⟨t.2.1, ht.2.1⟩)
    (c := ⟨t.2.2.1, ht.2.2.1⟩) (d := ⟨t.2.2.2, ht.2.2.2⟩) (fun x ↦ (v x.1 : ℝ))
  change eq4Lin (t.1, t.2.1, t.2.2.1, t.2.2.2) _ = 0; rw [hlin]
  have hR : ((v t.1 + v t.2.1 : ℤ) : ℝ) = ((v t.2.2.1 + v t.2.2.2 : ℤ) : ℝ) := by exact_mod_cast h
  simp only [Int.cast_add] at hR; linarith

private lemma step_z_contra {m : Fin 22} {q : Fin 45}
    (hm_span : (catInteract m).mapPhi = Submodule.span ℝ (Set.range
      fun (r : Fin (catEnt m).basis.length) (j : Fin 5) ↦
        (((catEnt m).basis[r.1].getD j.1 0 : ℤ) : ℝ)))
    (hnotker : ¬ (catInteract m).mapPhi ≤ LinearMap.ker (eq4Lin (eq45Tuple q)))
    (hz : checkStepEntry catData (catArcs m) (catEnt m) (eq45Tuple q) .z = true) : False := by
  simp only [checkStepEntry, List.all_eq_true, beq_iff_eq] at hz
  apply hnotker; rw [hm_span, Submodule.span_le]; rintro _ ⟨r, rfl⟩
  exact LinearMap.mem_ker.mpr (eq4Lin_of_int_eq (eq45Tuple_lt q)
    (fun j ↦ (catEnt m).basis[r.1].getD j 0) (hz _ (List.getElem_mem r.2)))

private lemma step_ns_contra {J : Interaction (Fin 5)} (hJsep : J.IsSeparable)
    {m : Fin 22} {q : Fin 45} (hle : J.mapPhi ≤ (catInteract m).mapPhi)
    (hJker : J.mapPhi ≤ LinearMap.ker (eq4Lin (eq45Tuple q))) {i j : ℕ} {cv : ℤ}
    {ws : List (ℕ × ℤ)}
    (hns : checkStepEntry catData (catArcs m) (catEnt m) (eq45Tuple q) (.n i j cv ws) = true) :
    False := by
  simp only [checkStepEntry, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hns
  obtain ⟨⟨⟨⟨⟨⟨⟨hi5, hj5⟩, hij⟩, _⟩, hwsL⟩, hci⟩, hcij⟩, hcu⟩ := hns
  let fi : Fin 5 := ⟨i, hi5⟩; let fj : Fin 5 := ⟨j, hj5⟩
  have hijF : fi ≠ fj := fun h ↦ hij (congrArg Fin.val h)
  refine hijF ((J.isSeparable_iff).mp hJsep fi fj fun ξ ↦ ?_)
  have hξCm : (ξ : Fin 5 → ℝ) ∈ (ofArcList 5 (catArcs m)).mapPhi :=
    catInteract_eq_ofArcList m ▸ hle ξ.2
  have hws_sum := pairsCoord_sum_eq_zero (cat_arc_lt_five m) hξCm ws fun p hp ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp hwsL p hp)
  have hker_sum : eq4Lin (eq45Tuple q) (ξ : Fin 5 → ℝ) = 0 := LinearMap.mem_ker.mp (hJker ξ.2)
  let cF (u : ℕ) : ℤ :=
    cv * eq4Coord (eq45Tuple q).1 (eq45Tuple q).2.1 (eq45Tuple q).2.2.1 (eq45Tuple q).2.2.2 u +
      pairsCoord (catArcs m) ws u
  have htot : ∑ u : Fin 5, ((cF u.1 : ℤ) : ℝ) * (ξ : Fin 5 → ℝ) u = 0 := by
    have ht (u : Fin 5) : ((cF u.1 : ℤ) : ℝ) * (ξ : Fin 5 → ℝ) u = (cv : ℝ) *
        (((eq4Coord (eq45Tuple q).1 (eq45Tuple q).2.1 (eq45Tuple q).2.2.1
          (eq45Tuple q).2.2.2 u.1 : ℤ) : ℝ) * (ξ : Fin 5 → ℝ) u) +
        ((pairsCoord (catArcs m) ws u.1 : ℤ) : ℝ) * (ξ : Fin 5 → ℝ) u := by
      simp only [cF, Int.cast_add, Int.cast_mul]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (cv : ℝ) * eq4Lin (eq45Tuple q) (ξ : Fin 5 → ℝ) +
      ∑ u : Fin 5, ((pairsCoord _ ws u.1 : ℤ) : ℝ) * (ξ : Fin 5 → ℝ) u = 0
    rw [hker_sum, hws_sum]; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fj),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hijF, Finset.mem_univ fi⟩)] at htot
  have hrest0 : ∑ u ∈ ((Finset.univ : Finset (Fin 5)).erase fj).erase fi,
      ((cF u.1 : ℤ) : ℝ) * (ξ : Fin 5 → ℝ) u = 0 := Finset.sum_eq_zero fun u hu ↦ by
    have hcu' := List.all_eq_true.mp hcu u.1 (List.mem_range.mpr u.2)
    simp only [Bool.or_eq_true, beq_iff_eq] at hcu'
    rcases hcu' with (h1 | h2) | h3
    · exact absurd (Fin.ext h1) (Finset.mem_erase.mp hu).1
    · exact absurd (Fin.ext h2) (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    · have hc0 : cF u.1 = 0 := h3; rw [hc0, Int.cast_zero, zero_mul]
  rw [hrest0, add_zero] at htot
  have hcj : (cF fj.1 : ℝ) = -(cF fi.1 : ℝ) := by
    have hsumZ : (cF i : ℝ) + (cF j : ℝ) = 0 := by exact_mod_cast hcij
    linarith
  have hdiff : (cF i : ℝ) * ((ξ : Fin 5 → ℝ) fi - (ξ : Fin 5 → ℝ) fj) = 0 := by
    rw [hcj] at htot; rw [mul_sub]; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr hci))

private lemma step_st_next {I : Interaction (Fin 5)} {d : ℕ} {m : Fin 22} {e : Fin 5 ≃ Fin 5}
    {q : Fin 45}
    (hJW : (I.congr e).mapPhi ≤ (catInteract m).mapPhi ⊓ LinearMap.ker (eq4Lin (eq45Tuple q)))
    (hW_fin : Module.finrank ℝ ((catInteract m).mapPhi ⊓ LinearMap.ker (eq4Lin (eq45Tuple q)) :
      Submodule ℝ (Fin 5 → ℝ)) < d)
    {m' p : ℕ}
    (hst : checkStepEntry catData (catArcs m) (catEnt m) (eq45Tuple q) (.s m' p) = true)
    (hd : (catEnt m).basis.length = d) :
    ∃ (hm' : m' < 22) (pEquiv : Equiv.Perm (Fin 5)), (catEnt ⟨m', hm'⟩).basis.length < d ∧
      (I.congr (e.trans pEquiv)).mapPhi ≤ (catInteract ⟨m', hm'⟩).mapPhi := by
  simp only [checkStepEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
  obtain ⟨⟨⟨⟨hm', hdim'⟩, hp5⟩, hsurj⟩, hbas'⟩ := hst
  have hget' : catData.getD m' emptyCatEntry = catEnt ⟨m', hm'⟩ :=
    list_getD_eq catData (catData_lt hm') emptyCatEntry
  rw [hget'] at hdim' hbas'
  let pFun : Fin 5 → Fin 5 := fun x ↦ ⟨perm5 p x.1,
    decide_eq_true_eq.mp (List.all_eq_true.mp hp5 x.1 (List.mem_range.mpr x.2))⟩
  have hp_surj : Surjective pFun := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp hsurj y.1 (List.mem_range.mpr y.2))
    rw [List.mem_range] at hx; rw [beq_iff_eq] at hxy; exact ⟨⟨x, hx⟩, Fin.ext hxy⟩
  let pEquiv :=
    Equiv.ofBijective pFun ((Fintype.bijective_iff_surjective_and_card pFun).mpr ⟨hp_surj, rfl⟩)
  let Φ : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := (· ∘ pEquiv), invFun := (· ∘ pEquiv.symm),
      left_inv := fun _ ↦ by ext x; simp, right_inv := fun _ ↦ by ext x; simp,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨hm'_span, hm'_fin⟩ := catEntry_spec ⟨m', hm'⟩
  have hU'W : (catInteract ⟨m', hm'⟩).mapPhi.map Φ.toLinearMap ≤
      (catInteract m).mapPhi ⊓ LinearMap.ker (eq4Lin (eq45Tuple q)) := by
    rw [hm'_span, Submodule.map_span_le]; rintro _ ⟨r, rfl⟩
    have hr := List.all_eq_true.mp hbas' ((catEnt ⟨m', hm'⟩).basis[r.1]) (List.getElem_mem r.2)
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    refine ⟨?_, LinearMap.mem_ker.mpr (eq4Lin_of_int_eq (eq45Tuple_lt q)
      (fun x ↦ (catEnt ⟨m', hm'⟩).basis[r.1].getD (perm5 p x) 0) hr.1)⟩
    rw [catInteract_eq_ofArcList m]; exact intFun_mem_mapPhi_of_check (catArcs m)
      (fun x ↦ (catEnt ⟨m', hm'⟩).basis[r.1].getD (perm5 p x) 0) hr.2
  have hU'_fin : Module.finrank ℝ ((catInteract ⟨m', hm'⟩).mapPhi.map Φ.toLinearMap) = d - 1 := by
    rw [LinearEquiv.finrank_map_eq, hm'_fin]; omega
  have hUW_eq : (catInteract ⟨m', hm'⟩).mapPhi.map Φ.toLinearMap =
      (catInteract m).mapPhi ⊓ LinearMap.ker (eq4Lin (eq45Tuple q)) :=
    Submodule.eq_of_le_of_finrank_eq hU'W (by have := Submodule.finrank_mono hU'W; omega)
  refine ⟨hm', pEquiv, by omega, fun ζ hζ ↦ ?_⟩
  rw [mem_congr_mapPhi_iff] at hζ
  have hζJ : (ζ ∘ pEquiv) ∈ (I.congr e).mapPhi := by rw [mem_congr_mapPhi_iff]; exact hζ
  obtain ⟨ξ, hξCm', hξeq⟩ := hUW_eq ▸ hJW hζJ
  exact (funext fun x ↦ by have := congrFun hξeq (pEquiv.symm x); simpa [Φ] using this :
    ξ = ζ) ▸ hξCm'

private lemma exists_catalog_equiv_of_le {I : Interaction (Fin 5)} (hsep : I.IsSeparable)
    (d : ℕ) (m : Fin 22) (e : Fin 5 ≃ Fin 5) (hd : (catEnt m).basis.length = d)
    (hle : (I.congr e).mapPhi ≤ (catInteract m).mapPhi) :
    ∃ k : Fin 22, I.IsEquivalent (catInteract k) := by
  have hJsep : (I.congr e).IsSeparable := (I.congr_isSeparable_iff e).mpr hsep
  by_cases hrev : (catInteract m).mapPhi ≤ (I.congr e).mapPhi
  · refine ⟨m, Interaction.isEquivalent_iff.mpr ⟨e, fun ξ ↦ ?_⟩⟩
    rw [← mem_congr_mapPhi_iff]; exact ⟨fun h ↦ hle h, fun h ↦ hrev h⟩
  · obtain ⟨q, hJker, hnotker⟩ := exists_eq45_of_not_le hJsep hrev
    let W : Submodule ℝ (Fin 5 → ℝ) := (catInteract m).mapPhi ⊓ LinearMap.ker (eq4Lin (eq45Tuple q))
    have hJW : (I.congr e).mapPhi ≤ W := le_inf hle hJker
    have hWlt : W < (catInteract m).mapPhi :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hnotker (heq ▸ inf_le_right)
    obtain ⟨hm_span, hm_fin⟩ := catEntry_spec m
    have hW_fin : Module.finrank ℝ W < d := by
      rw [← hd, ← hm_fin]; exact Submodule.finrank_lt_finrank_of_lt hWlt
    have hconst_sub : Interaction.constSubmodule (Fin 5) ≤ W :=
      (Interaction.constSubmodule_le_mapPhi (I := I.congr e)).trans hJW
    have hconst_eq : Interaction.constSubmodule (Fin 5) =
        Submodule.span ℝ {Function.const (Fin 5) (1 : ℝ)} := by
      ext ξ; rw [Interaction.mem_constSubmodule_iff, Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by subst hc; ext x; simp⟩,
        fun ⟨c, hc⟩ ↦ ⟨c, by ext x; simpa using (congrFun hc x).symm⟩⟩
    have hconst_fin : Module.finrank ℝ (Interaction.constSubmodule (Fin 5)) = 1 := by
      rw [hconst_eq]; exact finrank_span_singleton (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
    have hW_ge1 : 1 ≤ Module.finrank ℝ W := hconst_fin ▸ Submodule.finrank_mono hconst_sub
    by_cases hd2 : d = 2
    · have hW_const : Interaction.constSubmodule (Fin 5) = W :=
        Submodule.eq_of_le_of_finrank_eq hconst_sub (by omega)
      have h01 : (0 : Fin 5) = 1 := ((I.congr e).isSeparable_iff).mp hJsep 0 1 fun ξ ↦ by
        obtain ⟨c, hc⟩ := Interaction.mem_constSubmodule_iff.mp (hW_const ▸ hJW ξ.2); rw [hc]; rfl
      exact absurd h01 (by decide)
    · have hstep_all := checkStepTable_eq_true
      simp only [checkStepTable, Bool.and_eq_true] at hstep_all
      have hm_in := List.all_eq_true.mp hstep_all.1 m.1 (List.mem_range.mpr m.2)
      have hget_cat : catData.getD m.1 emptyCatEntry = catEnt m :=
        list_getD_eq catData (catData_lt m.2) emptyCatEntry
      rw [hget_cat, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hm_in
      obtain ⟨row, hrow_mem, hrow_fst⟩ := hm_in.resolve_left (by omega); rw [beq_iff_eq] at hrow_fst
      have hrow_ok := List.all_eq_true.mp hstep_all.2 row hrow_mem
      simp only [checkStepRow, Bool.and_eq_true, beq_iff_eq] at hrow_ok
      have hq_row : q.1 < row.2.length := Nat.lt_of_lt_of_eq q.2 hrow_ok.1.2.symm
      have hcert := forall_getElem_of_zip_all
        (fun tc ↦ checkStepEntry catData (catalogArcsList.getD row.1 [])
          (catData.getD row.1 emptyCatEntry) tc.1 tc.2)
        eqs45Tuples row.2 hrow_ok.2 (by rw [eqs45Tuples_length, hrow_ok.1.2])
        q.1 (eqs45Tuples_lt q.2) hq_row
      have hLm : catalogArcsList.getD row.1 [] = catArcs m := by
        rw [hrow_fst]; exact list_getD_eq catalogArcsList (catalogArcsList_lt m.2) []
      rw [hLm, hrow_fst, hget_cat] at hcert
      change checkStepEntry catData (catArcs m) (catEnt m) (eq45Tuple q) (row.2[q.1]'hq_row) =
        true at hcert
      cases hcell : row.2[q.1]'hq_row with
      | z => exact absurd hcert (by rw [hcell]; exact fun h ↦ step_z_contra hm_span hnotker h)
      | n i j cv ws =>
        exact absurd hcert (by rw [hcell]; exact fun h ↦ step_ns_contra hJsep hle hJker h)
      | s m' p =>
        rw [hcell] at hcert; obtain ⟨hm', pEquiv, hlt, hnext⟩ := step_st_next hJW hW_fin hcert hd
        exact exists_catalog_equiv_of_le hsep (catEnt ⟨m', hm'⟩).basis.length ⟨m', hm'⟩
          (e.trans pEquiv) rfl hnext
  termination_by d

/-- Every separable five-state interaction is equivalent to one of the 22 catalog interactions
(`figIrreqList` together with `interactionNotIrreqA/B/C`) (`main.tex:682-683, 694-704`). -/
theorem exists_mem_catalog22_isEquivalent {I : Interaction (Fin 5)} (hsep : I.IsSeparable) :
    (∃ J ∈ figIrreqList, I.IsEquivalent J) ∨ I.IsEquivalent interactionNotIrreqA ∨
      I.IsEquivalent interactionNotIrreqB ∨ I.IsEquivalent interactionNotIrreqC := by
  have hleA : (I.congr (Equiv.refl (Fin 5))).mapPhi ≤ (catInteract 0).mapPhi := by
    intro ξ _; change ξ ∈ interactionA.mapPhi
    rw [interactionA_def, Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
    intro a b c d hadj; rw [ofArcList_adj, interactionAArcs_def] at hadj
    have hswap : ∀ e ∈ [((0, 1), (1, 0)), ((0, 2), (2, 0)), ((0, 3), (3, 0)), ((0, 4), (4, 0)),
        ((1, 2), (2, 1)), ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 3), (3, 2)), ((2, 4), (4, 2)),
        ((3, 4), (4, 3))], e.1.1 = e.2.2 ∧ e.1.2 = e.2.1 := by decide
    rcases hadj.2 with hm | hm
    · obtain ⟨h1, h2⟩ := hswap _ hm
      have ha : a = d := Fin.ext h1; have hb : b = c := Fin.ext h2; rw [ha, hb, add_comm]
    · obtain ⟨h1, h2⟩ := hswap _ hm
      have hc : c = b := Fin.ext h1; have hd : d = a := Fin.ext h2; rw [hc, hd, add_comm]
  obtain ⟨k, hk⟩ := exists_catalog_equiv_of_le hsep 5 0 (Equiv.refl (Fin 5)) rfl hleA
  rcases lt_or_ge k.1 19 with h19 | h19
  · refine Or.inl ⟨catInteract k, ?_, hk⟩
    have hmem : catInteract k = figIrreqList[k.1]'(figIrreqList_lt h19) := by
      simp only [catInteract, catalogInteractions_eq_append]
      exact List.getElem_append_left (figIrreqList_lt h19)
    rw [hmem]; exact List.getElem_mem (figIrreqList_lt h19)
  · have hcases : k.1 = 19 ∨ k.1 = 20 ∨ k.1 = 21 := by omega
    rcases hcases with h | h | h
    · exact Or.inr (Or.inl (by simpa [catInteract, catalogInteractions, h] using hk))
    · exact Or.inr (Or.inr (Or.inl (by simpa [catInteract, catalogInteractions, h] using hk)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [catInteract, catalogInteractions, h] using hk)))

/-- Every irreducibly quantified five-state interaction is equivalent to one of the 19
interactions in `figIrreqList` (`fig:irreq`, `irrq.tex`, `main.tex:682-683`). -/
theorem exists_mem_figIrreqList_isEquivalent {I : Interaction (Fin 5)}
    (hI : I.IsIrreduciblyQuantified) : ∃ J ∈ figIrreqList, I.IsEquivalent J := by
  rcases exists_mem_catalog22_isEquivalent hI.isSeparable with h | h | h | h
  · exact h
  · exact (not_isIrreduciblyQuantified_of_isEquivalent_notIrreqA h hI).elim
  · exact (not_isIrreduciblyQuantified_of_isEquivalent_notIrreqB h hI).elim
  · exact (not_isIrreduciblyQuantified_of_isEquivalent_notIrreqC h hI).elim

end Papers.arxiv_2410_11292
