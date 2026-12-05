module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Anderson, W. Riley Casper, Sam
   Fleyshman, Matt Rathbun, "Disconnected Cliques in Derangement Graphs", arXiv:2407.14155v1,
   https://arxiv.org/abs/2407.14155v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14155.Euler36Setup
import Mathlib.Tactic.FinCases

/-!
# Euler's 36 Officer Problem: `(3,3)`-Cycle Erratum, `(6)`-Cycle Exclusion, and Main Theorems

Formalizes Section 4.2b and the main theorems (`s6proof.tex:847-921`) of *Disconnected Cliques in
Derangement Graphs* (`arXiv:2407.14155`).

## Source correspondence (`s6proof.tex`)
* `s6proof.tex:847-850`: `not_forall_cycleType_ne_three_three_of_isModularQuad` (`R₀` via
  `threeThreeCounterexample{Delta,Eta1,Eta2}`), `not_cliques_containing_threeThreeCounterexample`,
  `IsModularQuad.{eta_sign_eq_one_of_cycleType_three_three,not_cliques_of_cycleType_three_three}`.
* `s6proof.tex:876-921`: `mem_{nearDerangements,derangements}_fin6_cycleType`,
  `IsModularQuad.cycleType_ne_six`, `not_exists_areDisconnected_fin6`,
  `not_exists_areDisconnected_orderedMaximalClique_fin6`,
  `not_exists_orthogonal_latinSquare_fin6`.

## Formalization notes
`s6proof.tex:847-863` erroneously claims no modular quad has $\delta$ of cycle type $(3,3)$,
overlooking $a_1 = \delta^3(a_1) = \delta(c_2) \notin G$. Repair 1 shows every $(3,3)$-quad is
conjugate (up to inversion) to `R₀`, giving $\mathrm{sign}(\eta_1) = \mathrm{sign}(\eta_2) = 1$
for `s6proof.tex:883`; Repair 2 shows no $(3,3)$-quad embeds into disconnected maximal cliques.
-/

public section

namespace Papers.arxiv_2407_14155

open Equiv SimpleGraph
open scoped Pointwise

-- ### Common helpers

private lemma pairwise6_extract {α : Type*} {a b c d e f : α}
    (h : [a, b, c, d, e, f].Pairwise (· ≠ ·)) : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧
      (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧ (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private def isAdj6b (f g : Fin 6 → Fin 6) : Bool :=
  (f 0 != g 0) && (f 1 != g 1) && (f 2 != g 2) && (f 3 != g 3) && (f 4 != g 4) && (f 5 != g 5)
private lemma isAdj6b_true_iff {f g : Fin 6 → Fin 6} : isAdj6b f g = true ↔ ∀ x, f x ≠ g x := by
  simp only [isAdj6b, Bool.and_eq_true, bne_iff_ne]
  exact ⟨fun ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ x ↦ by fin_cases x <;> assumption,
    fun h ↦ ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩⟩
private lemma isAdj6b_false_iff {f g : Fin 6 → Fin 6} : isAdj6b f g = false ↔ ∃ x, f x = g x := by
  rw [← Bool.not_eq_true, isAdj6b_true_iff]; push Not; rfl

private def fp6b (f g : Fin 6 → Fin 6) : ℕ := (if f 0 == g 0 then 1 else 0) +
  (if f 1 == g 1 then 1 else 0) + (if f 2 == g 2 then 1 else 0) +
  (if f 3 == g 3 then 1 else 0) + (if f 4 == g 4 then 1 else 0) + (if f 5 == g 5 then 1 else 0)
private lemma fixedPointCount_eq_fp6b (σ τ : Perm (Fin 6)) : fixedPointCount σ τ = fp6b σ τ := by
  rw [fixedPointCount_def, Finset.card_filter, Fin.sum_univ_six, fp6b]; simp [Fin.isValue]

private lemma cycleType_two_disjoint {c₁ c₂ δ : Perm (Fin 6)} (hc1 : c₁.IsCycle)
    (hc2 : c₂.IsCycle) (hp : [c₁, c₂].prod = δ) (hd : ∀ x, c₁ x = x ∨ c₂ x = x) :
    δ.cycleType = (([c₁, c₂].map (Finset.card ∘ Perm.support) : List ℕ) : Multiset ℕ) :=
  Perm.cycleType_eq [c₁, c₂] hp (by simp [hc1, hc2]) (List.pairwise_cons.mpr ⟨fun _ hy ↦
    (List.mem_singleton.mp hy) ▸ Perm.disjoint_iff_eq_or_eq.mpr hd, List.pairwise_singleton _ _⟩)

-- ### `(3,3)`-cycle counterexample `R₀`

/-- The $(3,3)$-cycle derangement $\delta_0 = (0\ 1\ 2)(3\ 4\ 5)$ in `R₀`
(`s6proof.tex:847-850`). -/
@[expose] def threeThreeCounterexampleDelta : Equiv.Perm (Fin 6) :=
  ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
/-- The first near-derangement $\eta_{1,0} = (1\ 4\ 5\ 2\ 3)$ in `R₀`. -/
@[expose] def threeThreeCounterexampleEta1 : Equiv.Perm (Fin 6) :=
  ⟨![0, 4, 3, 1, 5, 2], ![0, 3, 5, 2, 1, 4], by decide, by decide⟩
/-- The second near-derangement $\eta_{2,0} = (0\ 4\ 1\ 2\ 5)$ in `R₀`. -/
@[expose] def threeThreeCounterexampleEta2 : Equiv.Perm (Fin 6) :=
  ⟨![4, 2, 5, 3, 1, 0], ![5, 4, 1, 3, 0, 2], by decide, by decide⟩

@[simp] lemma threeThreeCounterexampleDelta_apply (x : Fin 6) :
    threeThreeCounterexampleDelta x = ![1, 2, 0, 4, 5, 3] x := rfl
@[simp] lemma threeThreeCounterexampleEta1_apply (x : Fin 6) :
    threeThreeCounterexampleEta1 x = ![0, 4, 3, 1, 5, 2] x := rfl
@[simp] lemma threeThreeCounterexampleEta2_apply (x : Fin 6) :
    threeThreeCounterexampleEta2 x = ![4, 2, 5, 3, 1, 0] x := rfl

/-- `threeThreeCounterexampleDelta` has cycle type `{3, 3}`. -/
theorem threeThreeCounterexampleDelta_cycleType :
    threeThreeCounterexampleDelta.cycleType = {3, 3} := by
  let c₁ : Perm (Fin 6) := ⟨![1,2,0,3,4,5], ![2,0,1,3,4,5], by decide, by decide⟩
  let c₂ : Perm (Fin 6) := ⟨![0,1,2,4,5,3], ![0,1,2,5,3,4], by decide, by decide⟩
  have hc1 : c₁.IsCycle := ⟨0, by decide, fun x hx ↦ by fin_cases x <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact absurd rfl hx⟩
  have hc2 : c₂.IsCycle := ⟨3, by decide, fun x hx ↦ by fin_cases x <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact absurd rfl hx⟩
  rw [cycleType_two_disjoint hc1 hc2 (by decide) fun x ↦ by fin_cases x <;> decide]; decide

private lemma even_sum_threeThreeCounterexample (τ : Perm (Fin 6)) :
    (fixedPointCount 1 τ + fixedPointCount threeThreeCounterexampleDelta τ +
      fixedPointCount threeThreeCounterexampleEta1 τ +
      fixedPointCount threeThreeCounterexampleEta2 τ) % 2 = 0 := by
  let A : Finset (Fin 6) := {0, 1, 3, 4}; let B : Finset (Fin 6) := {1, 4}
  have hpt : ∀ x y : Fin 6, ((if (1 : Perm (Fin 6)) x = y then 1 else 0) +
      (if threeThreeCounterexampleDelta x = y then 1 else 0) +
      (if threeThreeCounterexampleEta1 x = y then 1 else 0) +
      (if threeThreeCounterexampleEta2 x = y then 1 else 0)) % 2 =
      (1 + (if x ∈ A then 1 else 0) + (if y ∈ B then 1 else 0)) % 2 :=
    fun x y ↦ by fin_cases x <;> fin_cases y <;> decide
  simp only [fixedPointCount_def, Finset.card_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun x _ ↦ hpt x (τ x), ← Finset.sum_nat_mod,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, (by decide : (∑ x : Fin 6, if x ∈ A then 1 else 0) = 4),
    (Equiv.sum_comp τ fun y ↦ if y ∈ B then 1 else 0).trans
      (by decide : (∑ y : Fin 6, if y ∈ B then 1 else 0) = 2)]; decide

/-- `R₀` is a genuine modular quad in $S_6$ with a $(3,3)$-cycle derangement $\delta_0$. -/
theorem isModularQuad_threeThreeCounterexample :
    IsModularQuad threeThreeCounterexampleDelta threeThreeCounterexampleEta1
      threeThreeCounterexampleEta2 := by
  refine isModularQuad_iff.mpr ⟨mem_derangements_iff_forall_ne.mpr (by decide),
    mem_nearDerangements_iff.mpr ⟨0, by decide, fun x hx ↦ by revert hx x; decide⟩,
    mem_nearDerangements_iff.mpr ⟨3, by decide, fun x hx ↦ by revert hx x; decide⟩,
    mem_nearDerangements_iff.mpr ⟨5, by decide, fun x hx ↦ by revert hx x; decide⟩,
    mem_nearDerangements_iff.mpr ⟨2, by decide, fun x hx ↦ by revert hx x; decide⟩,
    mem_derangements_iff_forall_ne.mpr (by decide),
    even_sum_threeThreeCounterexample⟩

/-- **Refutation (`s6proof.tex:847-850`)**: the literal claim that no modular quad can have
$\delta$ of cycle type $(3,3)$ is false, witnessed by `R₀`. -/
theorem not_forall_cycleType_ne_three_three_of_isModularQuad :
    ¬ (∀ δ η₁ η₂ : Equiv.Perm (Fin 6), IsModularQuad δ η₁ η₂ →
      δ.cycleType ≠ ({3, 3} : Multiset ℕ)) :=
  fun h ↦ h _ _ _ isModularQuad_threeThreeCounterexample threeThreeCounterexampleDelta_cycleType

-- ### Repair 1: conjugacy classification and equal-sign lemma for `(3,3)`-quads

private def cod1 (i : Fin 4) : Fin 6 := ![1, 2, 3, 4] i
private def cod2 (i : Fin 4) : Fin 6 := ![0, 1, 4, 5] i
private def mkEta1 (l : List (Fin 4)) : Fin 6 → Fin 6 :=
  ![0, cod1 (l.getD 0 0), cod1 (l.getD 1 0), cod1 (l.getD 2 0), 5, cod1 (l.getD 3 0)]
private def mkEta2 (l : List (Fin 4)) : Fin 6 → Fin 6 :=
  ![cod2 (l.getD 0 0), 2, cod2 (l.getD 1 0), 3, cod2 (l.getD 2 0), cod2 (l.getD 3 0)]
private def cand1 : List (List (Fin 4)) := [[2,0,1,3],[2,3,0,1],[2,3,1,0],[3,2,0,1],[3,2,1,0]]
private def cand2 : List (List (Fin 4)) := [[2,3,0,1],[2,3,1,0],[3,1,0,2],[3,2,0,1],[3,2,1,0]]
private def swaps15 : List (Fin 6 → Fin 6) :=
  ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)] :
    List (Fin 6 × Fin 6)).map fun p x ↦ if x == p.1 then p.2 else if x == p.2 then p.1 else x
private def passPairb (l₁ l₂ : List (Fin 4)) : Bool :=
  isAdj6b (mkEta1 l₁) (mkEta2 l₂) && swaps15.all fun t ↦ (fp6b id t +
    fp6b threeThreeCounterexampleDelta t + fp6b (mkEta1 l₁) t + fp6b (mkEta2 l₂) t) % 2 == 0

private lemma perm4_mem_cand {η : Perm (Fin 6)} (a b fa fb : Fin 6) (ha : η a = fa)
    (hb : η b = fb) (dom cod : Fin 4 → Fin 6) (inCod : Fin 6 → Fin 4)
    (hinv : ∀ y, y ≠ fa → y ≠ fb → cod (inCod y) = y) (hdom : ∀ i, dom i ≠ a ∧ dom i ≠ b)
    (hdom_inj : Function.Injective dom) (hsurj : ∀ x, x ≠ a → x ≠ b → ∃ i, dom i = x)
    (mk : List (Fin 4) → Fin 6 → Fin 6) (hmk_a : ∀ l, mk l a = fa) (hmk_b : ∀ l, mk l b = fb)
    (hmk_d : ∀ (q : Perm (Fin 4)) i, mk ((List.finRange 4).map q) (dom i) = cod (q i))
    (L : List (List (Fin 4))) (hall : (List.finRange 4).permutations'.all (fun l ↦
      !(List.finRange 6).all (fun x ↦ (x == a || mk l x != x) &&
        (x == b || mk l x != threeThreeCounterexampleDelta x)) || decide (l ∈ L)) = true)
    (hne1 : ∀ x, x ≠ a → η x ≠ x) (hneD : ∀ x, x ≠ b → η x ≠ threeThreeCounterexampleDelta x) :
    ∃ l ∈ L, ∀ x, mk l x = η x := by
  have hi (i : Fin 4) := hinv _ (ha ▸ η.injective.ne (hdom i).1) (hb ▸ η.injective.ne (hdom i).2)
  let q : Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp fun i j hij ↦
    hdom_inj (η.injective ((hi i).symm.trans ((congrArg cod hij).trans (hi j)))))
  let l := (List.finRange 4).map q
  have hmk : ∀ x, mk l x = η x := fun x ↦ if hxa : x = a then by rw [hxa, hmk_a, ha] else
    if hxb : x = b then by rw [hxb, hmk_b, hb] else
    by obtain ⟨i, rfl⟩ := hsurj x hxa hxb; rw [hmk_d q i]; exact hi i
  have hok : (List.finRange 6).all (fun x ↦ (x == a || mk l x != x) &&
      (x == b || mk l x != threeThreeCounterexampleDelta x)) = true :=
    List.all_eq_true.mpr fun x _ ↦ by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, hmk x]
      exact ⟨if hx : x = a then Or.inl hx else Or.inr (hne1 x hx),
        if hx : x = b then Or.inl hx else Or.inr (hneD x hx)⟩
  have hm := (List.all_eq_true.mp hall) l (List.mem_permutations'.mpr q.map_finRange_perm)
  exact ⟨l, by rw [hok] at hm; simpa using hm, hmk⟩

private lemma unique_cand_threeThree {η₁ η₂ : Perm (Fin 6)}
    (h : IsModularQuad threeThreeCounterexampleDelta η₁ η₂)
    (ha1 : quadA1 h = 0) (hb1 : quadB1 h = 4) (ha2 : quadA2 h = 3) (hb2 : quadB2 h = 1) :
    η₁ = threeThreeCounterexampleEta1 ∧ η₂ = threeThreeCounterexampleEta2 := by
  have h5 : quadC1 h = 5 := by rw [← delta_quadB1 h, hb1]; decide
  have h2 : quadC2 h = 2 := by rw [← delta_quadB2 h, hb2]; decide
  obtain ⟨l₁, hl1_mem, hmk1⟩ := perm4_mem_cand 0 4 0 5 (by rw [← ha1]; exact eta1_quadA1 h)
    (by rw [← hb1, ← h5]; exact eta1_quadB1 h) ![1,2,3,5] cod1 ![0,0,1,2,3,0]
    (fun y ↦ by fin_cases y <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) (by decide) mkEta1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun q i ↦ by fin_cases i <;> rfl) cand1 (by decide)
    (fun x hx e ↦ hx ((eta1_apply_eq_iff_eq_quadA1 h x).mp e |>.trans ha1))
    (fun x hx e ↦ hx ((eta1_eq_delta_iff_eq_quadB1 h x).mp e |>.trans hb1))
  obtain ⟨l₂, hl2_mem, hmk2⟩ := perm4_mem_cand 3 1 3 2 (by rw [← ha2]; exact eta2_quadA2 h)
    (by rw [← hb2, ← h2]; exact eta2_quadB2 h) ![0,2,4,5] cod2 ![0,1,0,0,2,3]
    (fun y ↦ by fin_cases y <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) (by decide) mkEta2
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun q i ↦ by fin_cases i <;> rfl) cand2 (by decide)
    (fun x hx e ↦ hx ((eta2_apply_eq_iff_eq_quadA2 h x).mp e |>.trans ha2))
    (fun x hx e ↦ hx ((eta2_eq_delta_iff_eq_quadB2 h x).mp e |>.trans hb2))
  have hpass : passPairb l₁ l₂ = true := by
    simp only [passPairb, Bool.and_eq_true, isAdj6b_true_iff, List.all_eq_true, beq_iff_eq]
    refine ⟨fun x ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hmk1 x, hmk2 x]; exact fun e ↦ mem_derangements_iff_forall_ne.mp
        h.eta1_mul_eta2_inv_mem_derangements (η₂ x) (by simp [Perm.mul_apply, e])
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp ht
      have hfeq : (fun x : Fin 6 ↦ if x == i then j else if x == j then i else x) =
          ⇑(Equiv.swap i j) :=
        funext fun x ↦ by simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all
      have hfp (σ : Perm (Fin 6)) {f} (hf : ∀ x, f x = σ x) : fp6b f ⇑(Equiv.swap i j) =
          fixedPointCount σ (Equiv.swap i j) := by rw [fixedPointCount_eq_fp6b]; simp [fp6b, hf]
      rw [hfeq, hfp 1 (f := id) (fun _ ↦ rfl), hfp _ (fun _ ↦ rfl), hfp _ hmk1, hfp _ hmk2]
      exact h.even_sum (Equiv.swap i j)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (by
    simpa [hpass] using (List.all_eq_true.mp (by decide : (cand1.product cand2).all (fun p ↦
      !passPairb p.1 p.2 || decide (p = ([3,2,0,1], [2,3,1,0]))) = true))
      _ (List.mem_product.mpr ⟨hl1_mem, hl2_mem⟩) : (l₁, l₂) = ([3,2,0,1], [2,3,1,0]))
  exact ⟨by ext x; rw [← hmk1 x]; fin_cases x <;> decide,
    by ext x; rw [← hmk2 x]; fin_cases x <;> decide⟩

private def sInv33 : Perm (Fin 6) := ⟨![1,0,2,4,3,5], ![1,0,2,4,3,5], by decide, by decide⟩
private def swapHalves33 : Perm (Fin 6) := ⟨![3,4,5,0,1,2], ![3,4,5,0,1,2], by decide, by decide⟩
private def rotA33 : Perm (Fin 6) := ⟨![1,2,0,3,4,5], ![2,0,1,3,4,5], by decide, by decide⟩
private def rotB33 : Perm (Fin 6) := ⟨![0,1,2,4,5,3], ![0,1,2,5,3,4], by decide, by decide⟩

private lemma quad_conj_gen {δ δ' η₁ η₂ γ : Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂)
    (hγ : γ * δ * γ⁻¹ = δ') (hab : δ (quadA1 h) = quadB2 h) :
    ∃ h' : IsModularQuad δ' (γ * η₁ * γ⁻¹) (γ * η₂ * γ⁻¹), quadA1 h' = γ (quadA1 h) ∧
      quadA2 h' = γ (quadA2 h) ∧ quadB2 h' = γ (quadB2 h) ∧ δ' (quadA1 h') = quadB2 h' := by
  subst δ'; exact ⟨h.conj γ, quadA1_conj h γ, quadA2_conj h γ, quadB2_conj h γ, by
    rw [quadA1_conj h γ, quadB2_conj h γ]; simp [Perm.mul_apply, hab]⟩

private lemma normal_form_threeThree {η₁ η₂ : Perm (Fin 6)}
    (h : IsModularQuad threeThreeCounterexampleDelta η₁ η₂)
    (hab : threeThreeCounterexampleDelta (quadA1 h) = quadB2 h) :
    ∃ γ : Perm (Fin 6), γ * threeThreeCounterexampleDelta * γ⁻¹ = threeThreeCounterexampleDelta ∧
      γ * η₁ * γ⁻¹ = threeThreeCounterexampleEta1 ∧
      γ * η₂ * γ⁻¹ = threeThreeCounterexampleEta2 := by
  let γ₁₂ : Perm (Fin 6) := ![1, rotA33⁻¹, rotA33, swapHalves33,
    rotA33⁻¹ * swapHalves33, rotA33 * swapHalves33] (quadA1 h)
  have hγ12 : γ₁₂ * threeThreeCounterexampleDelta * γ₁₂⁻¹ = threeThreeCounterexampleDelta ∧
      γ₁₂ (quadA1 h) = 0 := by dsimp [γ₁₂]; generalize quadA1 h = a; fin_cases a <;> decide
  obtain ⟨h₁, ha1_1, _, _, hab₁⟩ := quad_conj_gen h hγ12.1 hab
  have ha1_eq0 : quadA1 h₁ = 0 := ha1_1.trans hγ12.2
  have hb2 : quadB2 h₁ = 1 := by rw [← hab₁, ha1_eq0]; decide
  have hD₁ := pairwise6_extract h₁.quadD_pairwise_ne
  let γ₃ : Perm (Fin 6) := ![1, 1, 1, 1, rotB33⁻¹, rotB33] (quadA2 h₁)
  have hγ3 : γ₃ * threeThreeCounterexampleDelta * γ₃⁻¹ = threeThreeCounterexampleDelta ∧
      γ₃ 0 = 0 ∧ (quadA2 h₁ ≠ 0 → quadA2 h₁ ≠ 1 → quadA2 h₁ ≠ 2 → γ₃ (quadA2 h₁) = 3) := by
    dsimp [γ₃]; generalize quadA2 h₁ = a; fin_cases a <;> decide
  obtain ⟨h₂, ha1_2, ha2_2, _, hab₂⟩ := quad_conj_gen h₁ hγ3.1 hab₁
  have ha1_f : quadA1 h₂ = 0 := by rw [ha1_2, ha1_eq0, hγ3.2.1]
  have hb2_f : quadB2 h₂ = 1 := by rw [← hab₂, ha1_f]; decide
  have ha2_f : quadA2 h₂ = 3 := ha2_2.trans (hγ3.2.2 (ha1_eq0 ▸ hD₁.1.1.symm) (hb2 ▸ hD₁.2.1.2.1)
    ((by rw [← delta_quadB2 h₁, hb2]; decide : quadC2 h₁ = 2) ▸ hD₁.2.1.2.2.2))
  have hb1_f : quadB1 h₂ = 4 := by
    have hD := pairwise6_extract h₂.quadD_pairwise_ne
    exact (by decide : ∀ x : Fin 6, x ≠ 0 → x ≠ 3 → x ≠ 1 → x ≠ 2 → x ≠ 5 → x = 4) _
      (ha1_f ▸ hD.1.2.1.symm) (ha2_f ▸ hD.2.1.1.symm) (hb2_f ▸ hD.2.2.1.1)
      ((by rw [← delta_quadB2 h₂, hb2_f]; decide : quadC2 h₂ = 2) ▸ hD.2.2.1.2.2)
      fun e ↦ hD.2.1.2.2.1 (by rw [ha2_f, ← delta_quadB1 h₂, e]; decide)
  obtain ⟨hη1_eq, hη2_eq⟩ := unique_cand_threeThree h₂ ha1_f hb1_f ha2_f hb2_f
  exact ⟨γ₃ * γ₁₂, by rw [show (γ₃ * γ₁₂) * threeThreeCounterexampleDelta * (γ₃ * γ₁₂)⁻¹ =
      γ₃ * (γ₁₂ * threeThreeCounterexampleDelta * γ₁₂⁻¹) * γ₃⁻¹ by group, hγ12.1, hγ3.1],
    by convert hη1_eq using 1; group, by convert hη2_eq using 1; group⟩

/-- **Conjugacy classification for `(3,3)`-quads**: any modular quad `(δ, η₁, η₂)` with
`δ.cycleType = {3, 3}` is conjugate, or its inverse `(δ⁻¹, η₁⁻¹, η₂⁻¹)` is conjugate, to `R₀`. -/
theorem IsModularQuad.exists_conj_threeThreeCounterexample_of_cycleType_three_three
    {δ η₁ η₂ : Equiv.Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂) (hcyc : δ.cycleType = {3, 3}) :
    (∃ γ : Equiv.Perm (Fin 6), γ * δ * γ⁻¹ = threeThreeCounterexampleDelta ∧
      γ * η₁ * γ⁻¹ = threeThreeCounterexampleEta1 ∧
      γ * η₂ * γ⁻¹ = threeThreeCounterexampleEta2) ∨
    (∃ γ : Equiv.Perm (Fin 6), γ * δ⁻¹ * γ⁻¹ = threeThreeCounterexampleDelta ∧
      γ * η₁⁻¹ * γ⁻¹ = threeThreeCounterexampleEta1 ∧
      γ * η₂⁻¹ * γ⁻¹ = threeThreeCounterexampleEta2) := by
  obtain ⟨γ₀, hγ₀⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (hcyc.trans threeThreeCounterexampleDelta_cycleType.symm))
  have h₁ := hγ₀ ▸ h.conj γ₀
  rcases h₁.sigma_action.1 with h_eq | h_eq
  · obtain ⟨γ₁, hD, h1, h2⟩ := normal_form_threeThree h₁ h_eq
    exact Or.inl ⟨γ₁ * γ₀, by rw [show (γ₁ * γ₀) * δ * (γ₁ * γ₀)⁻¹ =
      γ₁ * (γ₀ * δ * γ₀⁻¹) * γ₁⁻¹ by group, hγ₀, hD],
      by simpa [mul_assoc] using h1, by simpa [mul_assoc] using h2⟩
  · have hsInv : sInv33 * threeThreeCounterexampleDelta⁻¹ * sInv33⁻¹ =
        threeThreeCounterexampleDelta := by decide
    have hc : threeThreeCounterexampleDelta⁻¹ (quadA1 h₁.inv) = quadB2 h₁.inv := by
      rw [quadA1_inv h₁, quadB2_inv h₁, ← h_eq, Perm.inv_def]; exact Equiv.symm_apply_apply _ _
    obtain ⟨h₂, _, _, _, hab₂⟩ := quad_conj_gen h₁.inv hsInv hc
    obtain ⟨γ₁, hD, h1, h2⟩ := normal_form_threeThree h₂ hab₂
    exact Or.inr ⟨γ₁ * sInv33 * γ₀, by rw [show (γ₁ * sInv33 * γ₀) * δ⁻¹ *
        (γ₁ * sInv33 * γ₀)⁻¹ = γ₁ * (sInv33 * (γ₀ * δ * γ₀⁻¹)⁻¹ * sInv33⁻¹) * γ₁⁻¹ by group,
        hγ₀, hsInv, hD], by convert h1 using 1; group, by convert h2 using 1; group⟩

/-- **Repair 1 (`s6proof.tex:847-850`)**: any modular quad `(δ, η₁, η₂)` with `δ.cycleType =
{3, 3}` has $\mathrm{sign}(\eta_1) = \mathrm{sign}(\eta_2) = 1$. -/
theorem IsModularQuad.eta_sign_eq_one_of_cycleType_three_three
    {δ η₁ η₂ : Equiv.Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂) (hcyc : δ.cycleType = {3, 3}) :
    Equiv.Perm.sign η₁ = 1 ∧ Equiv.Perm.sign η₂ = 1 := by
  have hs1 : Perm.sign threeThreeCounterexampleEta1 = 1 := by decide
  have hs2 : Perm.sign threeThreeCounterexampleEta2 = 1 := by decide
  have hsgn (γ σ : Perm (Fin 6)) : Perm.sign (γ * σ * γ⁻¹) = Perm.sign σ := by
    simp [mul_right_comm, Int.units_mul_self]
  rcases h.exists_conj_threeThreeCounterexample_of_cycleType_three_three hcyc with
    ⟨γ, _, h1, h2⟩ | ⟨γ, _, h1, h2⟩
  · exact ⟨hsgn γ η₁ ▸ h1 ▸ hs1, hsgn γ η₂ ▸ h2 ▸ hs2⟩
  · exact ⟨(Perm.sign_inv η₁).symm.trans (hsgn γ η₁⁻¹ ▸ h1 ▸ hs1),
      (Perm.sign_inv η₂).symm.trans (hsgn γ η₂⁻¹ ▸ h2 ▸ hs2)⟩

-- ### Repair 2: clique-extension obstruction for `(3,3)`-quads

/-- Inversion is an automorphism of `derangementGraph N`. -/
lemma derangementGraph_adj_inv_iff {N : ℕ} {σ τ : Equiv.Perm (Fin N)} :
    (derangementGraph N).Adj σ⁻¹ τ⁻¹ ↔ (derangementGraph N).Adj σ τ := by
  simp only [derangementGraph_adj, ne_eq, inv_inj, and_congr_right_iff]; intro _
  rw [show σ⁻¹ * (τ⁻¹)⁻¹ = τ⁻¹ * (σ * τ⁻¹)⁻¹ * (τ⁻¹)⁻¹ by group,
    ← Perm.IsConj.mem_derangements_iff (isConj_iff.mpr ⟨τ⁻¹, rfl⟩),
    ← Set.mem_inv, inv_derangements_eq]

/-- Inversion preserves `IsMaximalClique` in `derangementGraph N`. -/
lemma isMaximalClique_derangementGraph_image_inv {N : ℕ} {C : Finset (Equiv.Perm (Fin N))}
    (hC : IsMaximalClique (derangementGraph N) C) :
    IsMaximalClique (derangementGraph N) (C.image (·⁻¹)) := by
  rw [isMaximalClique_iff] at hC ⊢; refine ⟨fun a ha b hb hne ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hb
    exact derangementGraph_adj_inv_iff.mpr (hC.1 hσ hτ fun h ↦ hne (congrArg (·⁻¹) h))
  · obtain ⟨u, huC, hnad⟩ := hC.2 v⁻¹ fun hm ↦ hv (Finset.mem_image.mpr ⟨v⁻¹, hm, inv_inv v⟩)
    exact ⟨u⁻¹, Finset.mem_image.mpr ⟨u, huC, rfl⟩,
      fun hadj ↦ hnad (by simpa using derangementGraph_adj_inv_iff.mp (inv_inv v ▸ hadj))⟩

/-- Inversion preserves `AreDisconnected` in `derangementGraph N`. -/
lemma areDisconnected_derangementGraph_image_inv {N : ℕ} {C₁ C₂ : Finset (Equiv.Perm (Fin N))}
    (h : AreDisconnected (derangementGraph N) C₁ C₂) : AreDisconnected (derangementGraph N)
      ((C₁.image (·⁻¹) : Finset _) : Set _) ((C₂.image (·⁻¹) : Finset _) : Set _) := by
  rw [areDisconnected_iff] at h ⊢; intro a ha b hb hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  exact h u hu v hv (derangementGraph_adj_inv_iff.mp hadj)

private def permFromList5 (k : Fin 6) (l : List (Fin 5)) (x : Fin 6) : Fin 6 :=
  if x == 0 then k
  else let ys : Fin 6 := ⟨(l.getD (x.1 - 1) 0).1 + 1, by omega⟩; if ys == k then 0 else ys

private lemma exists_list5_of_perm6_zero_eq {σ : Perm (Fin 6)} {k : Fin 6} (h0 : σ 0 = k) :
    ∃ l ∈ (List.finRange 5).permutations', ∀ x : Fin 6, σ x = permFromList5 k l x := by
  obtain ⟨p, ρ, hdec⟩ : ∃ p ρ, Perm.decomposeFin σ = (p, ρ) := ⟨_, _, rfl⟩
  have hs0 := hdec ▸ Perm.decomposeFin.symm_apply_apply σ
  obtain rfl : p = k := by
    simpa [Perm.decomposeFin_symm_apply_zero, h0] using congrArg (· (0 : Fin 6)) hs0
  refine ⟨(List.finRange 5).map ρ, List.mem_permutations'.mpr ρ.map_finRange_perm,
    Fin.cases (by simp [permFromList5, h0]) fun i ↦ ?_⟩
  have hget : ((List.finRange 5).map ρ).getD i.1 0 = ρ i := by fin_cases i <;> rfl
  simp only [permFromList5, Fin.succ_ne_zero, beq_iff_eq, ↓reduceIte, Fin.val_succ,
    Nat.add_sub_cancel, hget]
  rw [← hs0, Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero _)]; rfl
private def candCL : Fin 4 → List (List (Fin 5))
  | 0 => [[1,2,4,0,3],[1,4,0,2,3],[2,4,0,1,3],[3,0,4,2,1],[3,4,1,2,0],[4,2,1,0,3],[4,3,0,2,1]]
  | 1 => [[2,3,4,0,1],[2,4,0,1,3],[3,0,4,1,2],[3,4,2,1,0],[3,4,1,2,0],[4,3,2,0,1],[4,3,0,1,2]]
  | 2 => [[3,0,4,2,1],[3,2,4,1,0],[2,0,4,3,1],[4,0,3,2,1],[4,2,3,1,0],[4,2,1,3,0]]
  | 3 => [[4,2,1,0,3],[2,3,4,0,1],[2,3,0,1,4],[3,0,1,2,4]]
private def candCpL : Fin 4 → List (List (Fin 5))
  | 0 => [[0,1,4,2,3],[0,3,1,2,4],[2,1,4,0,3],[2,3,0,1,4],[2,3,1,0,4],[4,1,0,2,3]]
  | 1 => [[1,0,3,2,4],[1,0,4,3,2],[0,1,4,2,3],[0,3,4,1,2],[2,1,4,3,0],[2,0,3,1,4],[4,0,1,3,2]]
  | 2 => [[2,0,3,1,4],[0,2,4,1,3],[4,2,1,3,0],[4,1,3,2,0]]
  | 3 => [[4,0,1,3,2],[4,1,3,2,0],[0,4,1,2,3],[0,3,4,1,2],[0,3,1,4,2],[2,4,1,3,0],[2,1,3,4,0]]
private def hasDisjointCpCliqueb (s2 s3 s4 s5 : Fin 6 → Fin 6) : Bool :=
  let filt (k : Fin 6) (i : Fin 4) := ((candCpL i).filter fun l ↦ let t := permFromList5 k l
    !isAdj6b s2 t && !isAdj6b s3 t && !isAdj6b s4 t && !isAdj6b s5 t).map (permFromList5 k)
  (filt 1 0).any fun t1 ↦ (filt 2 1).any fun t2 ↦ isAdj6b t1 t2 && (filt 3 2).any fun t3 ↦
    isAdj6b t1 t3 && isAdj6b t2 t3 && (filt 5 3).any fun t5 ↦
      isAdj6b t1 t5 && isAdj6b t2 t5 && isAdj6b t3 t5

private def noThreeThreeCliqueb : Bool := (candCL 0).all fun l2 ↦ let s2 := permFromList5 2 l2
  (candCL 1).all fun l3 ↦ let s3 := permFromList5 3 l3
  !isAdj6b s2 s3 || (candCL 2).all fun l4 ↦ let s4 := permFromList5 4 l4
  !(isAdj6b s2 s4 && isAdj6b s3 s4) || (candCL 3).all fun l5 ↦ let s5 := permFromList5 5 l5
  !(isAdj6b s2 s5 && isAdj6b s3 s5 && isAdj6b s4 s5) || !hasDisjointCpCliqueb s2 s3 s4 s5

private lemma extract_cand {A B : Finset (Perm (Fin 6))}
    (hA : IsMaximalClique (derangementGraph 6) A) (hB : IsMaximalClique (derangementGraph 6) B)
    (hdisc : AreDisconnected (derangementGraph 6) A B) {a₁ a₂ b₁ b₂ : Perm (Fin 6)}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (k : Fin 6)
    (hk1 : k ≠ a₁ 0) (hk2 : k ≠ a₂ 0) (L : List (List (Fin 5)))
    (hall : (List.finRange 5).permutations'.all (fun l ↦ !(let f := permFromList5 k l
      isAdj6b f a₁ && isAdj6b f a₂ && (fp6b f b₁ == 1) && (fp6b f b₂ == 1)) ||
      decide (l ∈ L)) = true) : ∃ σ ∈ A, ∃ l ∈ L, ∀ x : Fin 6, σ x = permFromList5 k l x := by
  obtain ⟨σ, hσA, hσ0⟩ := (bijOn_eval_of_isClique_card_eq hA.isClique
    (card_eq_of_isMaximalClique hA) 0).surjOn (Set.mem_univ k)
  obtain ⟨l, hl_perm, hl_eq⟩ := exists_list5_of_perm6_zero_eq hσ0
  have hadj {a} (ha : a ∈ A) (hk : k ≠ a 0) x := hl_eq x ▸ derangementGraph_adj_iff_forall_ne.mp
    (hA.isClique hσA ha fun e ↦ hk (by rw [← hσ0, e])) x
  have hfp {b} (hb : b ∈ B) : fp6b (permFromList5 k l) b = 1 := by
    have h1 := (fixedPointCount_eq_one_iff _ _).mpr
      (mul_inv_mem_nearDerangements_of_areDisconnected hB hdisc hσA hb)
    rw [fixedPointCount_eq_fp6b] at h1; simpa [fp6b, hl_eq] using h1
  have hp : (isAdj6b (permFromList5 k l) a₁ && isAdj6b (permFromList5 k l) a₂ &&
      (fp6b (permFromList5 k l) b₁ == 1) && (fp6b (permFromList5 k l) b₂ == 1)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, isAdj6b_true_iff]
    exact ⟨⟨⟨hadj ha₁ hk1, hadj ha₂ hk2⟩, hfp hb₁⟩, hfp hb₂⟩
  exact ⟨σ, hσA, l, by simpa [hp] using (List.all_eq_true.mp hall) l hl_perm, hl_eq⟩

private lemma adj_of_clique {A : Finset (Perm (Fin 6))}
    (hA : IsMaximalClique (derangementGraph 6) A) {σ τ : Perm (Fin 6)} (hσ : σ ∈ A)
    (hτ : τ ∈ A) {k₁ k₂ : Fin 6} {l l' : List (Fin 5)} (heσ : ∀ x, σ x = permFromList5 k₁ l x)
    (heτ : ∀ x, τ x = permFromList5 k₂ l' x) (hk : k₁ ≠ k₂ := by decide) :
    isAdj6b (permFromList5 k₁ l) (permFromList5 k₂ l') = true := by
  rw [isAdj6b_true_iff]; intro x; rw [← heσ x, ← heτ x]
  exact derangementGraph_adj_iff_forall_ne.mp (hA.isClique hσ hτ fun e ↦ hk
    (by simpa [permFromList5] using (heσ 0).symm.trans (congrArg (· (0 : Fin 6)) e ▸ heτ 0))) x

private lemma not_adj_of_disc {A B : Finset (Perm (Fin 6))}
    (hdisc : AreDisconnected (derangementGraph 6) A B) {σ τ : Perm (Fin 6)} (hσ : σ ∈ A)
    (hτ : τ ∈ B) {k₁ k₂ : Fin 6} {l l' : List (Fin 5)}
    (heσ : ∀ x, σ x = permFromList5 k₁ l x) (heτ : ∀ x, τ x = permFromList5 k₂ l' x) :
    (!isAdj6b (permFromList5 k₁ l) (permFromList5 k₂ l')) = true := by
  rw [Bool.not_eq_true', isAdj6b_false_iff]; by_contra! hne
  exact areDisconnected_iff.mp hdisc σ hσ τ hτ (derangementGraph_adj_iff_forall_ne.mpr
    fun x ↦ heσ x ▸ heτ x ▸ hne x)

/-- **Repair 2 (`s6proof.tex:847-850`)**: no disconnected maximal cliques `C, C'` in $X_6$
contain `{1, δ₀}` in `C` and `{η₁₀, η₂₀}` in `C'`. -/
theorem not_cliques_containing_threeThreeCounterexample
    {C C' : Finset (Equiv.Perm (Fin 6))} (hC : IsMaximalClique (derangementGraph 6) C)
    (hC' : IsMaximalClique (derangementGraph 6) C')
    (hdisc : AreDisconnected (derangementGraph 6) C C') (h1 : (1 : Equiv.Perm (Fin 6)) ∈ C)
    (hd0 : threeThreeCounterexampleDelta ∈ C) (he1 : threeThreeCounterexampleEta1 ∈ C')
    (he2 : threeThreeCounterexampleEta2 ∈ C') : False := by
  let exC := extract_cand hC hC' hdisc h1 hd0 he1 he2
  let exCp := extract_cand hC' hC hdisc.symm he1 he2 h1 hd0
  obtain ⟨σ₂, hσ₂, l₂, hl₂, he₂⟩ := exC 2 (by decide) (by decide) (candCL 0) (by decide)
  obtain ⟨σ₃, hσ₃, l₃, hl₃, he₃⟩ := exC 3 (by decide) (by decide) (candCL 1) (by decide)
  obtain ⟨σ₄, hσ₄, l₄, hl₄, he₄⟩ := exC 4 (by decide) (by decide) (candCL 2) (by decide)
  obtain ⟨σ₅, hσ₅, l₅, hl₅, he₅⟩ := exC 5 (by decide) (by decide) (candCL 3) (by decide)
  obtain ⟨τ₁, hτ₁, m₁, hm₁, hf₁⟩ := exCp 1 (by decide) (by decide) (candCpL 0) (by decide)
  obtain ⟨τ₂, hτ₂, m₂, hm₂, hf₂⟩ := exCp 2 (by decide) (by decide) (candCpL 1) (by decide)
  obtain ⟨τ₃, hτ₃, m₃, hm₃, hf₃⟩ := exCp 3 (by decide) (by decide) (candCpL 2) (by decide)
  obtain ⟨τ₅, hτ₅, m₅, hm₅, hf₅⟩ := exCp 5 (by decide) (by decide) (candCpL 3) (by decide)
  have h0 := List.all_eq_true.mp (List.all_eq_true.mp
    (by decide : noThreeThreeCliqueb = true) l₂ hl₂) l₃ hl₃
  simp only [adj_of_clique hC hσ₂ hσ₃ he₂ he₃, Bool.not_true, Bool.false_or] at h0
  have h1' := List.all_eq_true.mp h0 l₄ hl₄
  simp only [adj_of_clique hC hσ₂ hσ₄ he₂ he₄, adj_of_clique hC hσ₃ hσ₄ he₃ he₄,
    Bool.and_self, Bool.not_true, Bool.false_or] at h1'
  have hdisj : hasDisjointCpCliqueb (permFromList5 2 l₂) (permFromList5 3 l₃)
      (permFromList5 4 l₄) (permFromList5 5 l₅) = false := by
    simpa [adj_of_clique hC hσ₂ hσ₅ he₂ he₅, adj_of_clique hC hσ₃ hσ₅ he₃ he₅,
      adj_of_clique hC hσ₄ hσ₅ he₄ he₅] using List.all_eq_true.mp h1' l₅ hl₅
  have hna {k m τ} (hτ : τ ∈ C') (hf : ∀ x, τ x = permFromList5 k m x) :
      (((!isAdj6b (permFromList5 2 l₂) (permFromList5 k m) = true ∧
         !isAdj6b (permFromList5 3 l₃) (permFromList5 k m) = true) ∧
        !isAdj6b (permFromList5 4 l₄) (permFromList5 k m) = true) ∧
       !isAdj6b (permFromList5 5 l₅) (permFromList5 k m) = true) :=
    ⟨⟨⟨not_adj_of_disc hdisc hσ₂ hτ he₂ hf, not_adj_of_disc hdisc hσ₃ hτ he₃ hf⟩,
      not_adj_of_disc hdisc hσ₄ hτ he₄ hf⟩, not_adj_of_disc hdisc hσ₅ hτ he₅ hf⟩
  have htrue : hasDisjointCpCliqueb (permFromList5 2 l₂) (permFromList5 3 l₃)
      (permFromList5 4 l₄) (permFromList5 5 l₅) = true := by
    simp only [hasDisjointCpCliqueb, List.any_eq_true, List.mem_map, List.mem_filter,
      Bool.and_eq_true]
    exact ⟨_, ⟨m₁, ⟨hm₁, hna hτ₁ hf₁⟩, rfl⟩, _, ⟨m₂, ⟨hm₂, hna hτ₂ hf₂⟩, rfl⟩,
      adj_of_clique hC' hτ₁ hτ₂ hf₁ hf₂, _, ⟨m₃, ⟨hm₃, hna hτ₃ hf₃⟩, rfl⟩,
      ⟨adj_of_clique hC' hτ₁ hτ₃ hf₁ hf₃, adj_of_clique hC' hτ₂ hτ₃ hf₂ hf₃⟩,
      _, ⟨m₅, ⟨hm₅, hna hτ₅ hf₅⟩, rfl⟩, ⟨⟨adj_of_clique hC' hτ₁ hτ₅ hf₁ hf₅,
        adj_of_clique hC' hτ₂ hτ₅ hf₂ hf₅⟩, adj_of_clique hC' hτ₃ hτ₅ hf₃ hf₅⟩⟩
  exact absurd (hdisj.symm.trans htrue) (by decide)

/-- **Repair 2 (`s6proof.tex:847-850`)**: no modular quad arising from disconnected maximal
cliques in $X_6$ can have $\delta$ of cycle type $(3,3)$. -/
theorem IsModularQuad.not_cliques_of_cycleType_three_three
    {δ η₁ η₂ : Equiv.Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂)
    {C C' : Finset (Equiv.Perm (Fin 6))} (hC : IsMaximalClique (derangementGraph 6) C)
    (hC' : IsMaximalClique (derangementGraph 6) C')
    (hdisc : AreDisconnected (derangementGraph 6) C C') (h1 : (1 : Equiv.Perm (Fin 6)) ∈ C)
    (hδ : δ ∈ C) (hη₁ : η₁ ∈ C') (hη₂ : η₂ ∈ C') : δ.cycleType ≠ ({3, 3} : Multiset ℕ) := by
  intro hcyc
  have go {D D'} (hD : IsMaximalClique (derangementGraph 6) D)
      (hD' : IsMaximalClique (derangementGraph 6) D')
      (hd : AreDisconnected (derangementGraph 6) D D') {x₂ y₁ y₂}
      (hx1 : (1 : Perm (Fin 6)) ∈ D) (hx2 : x₂ ∈ D) (hy1 : y₁ ∈ D') (hy2 : y₂ ∈ D') {γ}
      (e1 : γ * x₂ * γ⁻¹ = threeThreeCounterexampleDelta)
      (e2 : γ * y₁ * γ⁻¹ = threeThreeCounterexampleEta1)
      (e3 : γ * y₂ * γ⁻¹ = threeThreeCounterexampleEta2) :=
    not_cliques_containing_threeThreeCounterexample
      (isMaximalClique_derangementGraph_image_conj hD γ)
      (isMaximalClique_derangementGraph_image_conj hD' γ)
      (areDisconnected_derangementGraph_image_conj hd γ)
      (Finset.mem_image.mpr ⟨1, hx1, by group⟩) (Finset.mem_image.mpr ⟨x₂, hx2, e1⟩)
      (Finset.mem_image.mpr ⟨y₁, hy1, e2⟩) (Finset.mem_image.mpr ⟨y₂, hy2, e3⟩)
  rcases h.exists_conj_threeThreeCounterexample_of_cycleType_three_three hcyc with
    ⟨γ, hD, h1', h2'⟩ | ⟨γ, hD, h1', h2'⟩
  · exact go hC hC' hdisc h1 hδ hη₁ hη₂ hD h1' h2'
  · exact go (isMaximalClique_derangementGraph_image_inv hC)
      (isMaximalClique_derangementGraph_image_inv hC')
      (areDisconnected_derangementGraph_image_inv hdisc) (Finset.mem_image.mpr ⟨1, h1, inv_one⟩)
      (Finset.mem_image_of_mem _ hδ) (Finset.mem_image_of_mem _ hη₁)
      (Finset.mem_image_of_mem _ hη₂) hD h1' h2'

-- ### `(6)`-cycle exclusion (`s6proof.tex:876-913`)

/-- Every near-derangement of `Fin 6` is either an even $5$-cycle (`cycleType = {5}`) or an odd
$(2,3)$-cycle (`cycleType = {2, 3}`). -/
theorem mem_nearDerangements_fin6_cycleType {η : Equiv.Perm (Fin 6)}
    (hη : η ∈ nearDerangements (Fin 6)) :
    (η.cycleType = {5} ∧ Equiv.Perm.sign η = 1) ∨
      (η.cycleType = {2, 3} ∧ Equiv.Perm.sign η = -1) := by
  have hsum : η.cycleType.sum = 5 := by
    rw [Perm.sum_cycleType, show η.support = Finset.univ.erase (nearFixedPoint η hη) from
      Finset.ext fun x ↦ by simp [nearFixedPoint_eq_iff η hη x]]; simp [Finset.mem_univ]
  have hge : ∀ c ∈ η.cycleType, 2 ≤ c := fun _ hc ↦ Perm.two_le_of_mem_cycleType hc
  have hpos : η.cycleType.card ≠ 0 := fun e ↦ by simp [Multiset.card_eq_zero.mp e] at hsum
  have hle := Multiset.card_nsmul_le_sum hge; simp only [smul_eq_mul, hsum] at hle
  rcases (by omega : η.cycleType.card = 1 ∨ η.cycleType.card = 2) with h1 | h2
  · obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp h1; rw [hc, Multiset.sum_singleton] at hsum
    exact Or.inl ⟨by rw [hc, hsum], by rw [Perm.sign_of_cycleType, hc, hsum]; decide⟩
  · obtain ⟨c, d, hcd⟩ := Multiset.card_eq_two.mp h2
    have := hge c (hcd ▸ by simp); have := hge d (hcd ▸ by simp)
    rw [hcd, Multiset.sum_pair] at hsum
    have h23 : η.cycleType = {2, 3} := by
      rcases (by omega : c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hcd, hcd.trans (Multiset.pair_comm 3 2)]
    exact Or.inr ⟨h23, by rw [Perm.sign_of_cycleType, h23]; decide⟩

/-- Every derangement of `Fin 6` has cycle type `{2, 2, 2}`, `{2, 4}`, `{3, 3}`, or `{6}`. -/
theorem mem_derangements_fin6_cycleType {δ : Equiv.Perm (Fin 6)}
    (hδ : δ ∈ derangements (Fin 6)) :
    δ.cycleType = {2, 2, 2} ∨ δ.cycleType = {2, 4} ∨
      δ.cycleType = {3, 3} ∨ δ.cycleType = {6} := by
  have hsum : δ.cycleType.sum = 6 := by
    simpa only [Fintype.card_fin] using Perm.mem_derangements_iff_sum_cycleType_eq_card.mp hδ
  have hge : ∀ c ∈ δ.cycleType, 2 ≤ c := fun _ hc ↦ Perm.two_le_of_mem_cycleType hc
  have hle := Multiset.card_nsmul_le_sum hge; simp only [smul_eq_mul, hsum] at hle
  have hpos := Perm.card_cycleType_pos_of_mem_derangements hδ
  rcases (by omega : δ.cycleType.card = 1 ∨ δ.cycleType.card = 2 ∨ δ.cycleType.card = 3) with
    h1 | h2 | h3
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1; rw [ha, Multiset.sum_singleton] at hsum
    exact Or.inr (Or.inr (Or.inr (by rw [ha, hsum])))
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
    have := hge a (hab ▸ by simp); have := hge b (hab ▸ by simp)
    rw [hab, Multiset.sum_pair] at hsum
    rcases (by omega : a = 2 ∧ b = 4 ∨ a = 4 ∧ b = 2 ∨ a = 3 ∧ b = 3) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr (Or.inl hab), Or.inr (Or.inl (hab.trans (Multiset.pair_comm 4 2))),
      Or.inr (Or.inr (Or.inl hab))]
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega))
    have hm1 := (Multiset.cons_erase ha).symm
    obtain ⟨b, c, hbc⟩ := Multiset.card_eq_two.mp
      (by rw [Multiset.card_erase_of_mem ha, h3]; rfl : (δ.cycleType.erase a).card = 2)
    have := hge a ha; have := hge b (Multiset.mem_of_mem_erase (by rw [hbc]; simp))
    have := hge c (Multiset.mem_of_mem_erase (by rw [hbc]; simp))
    rw [hm1, hbc, Multiset.sum_cons, Multiset.sum_pair] at hsum
    obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 2 ∧ c = 2 := by omega
    exact Or.inl (hm1.trans (by rw [hbc]; rfl))

private def ref23 : Perm (Fin 6) := ⟨![1,0,3,4,2,5], ![1,0,4,2,3,5], by decide, by decide⟩
private def ref5 : Perm (Fin 6) := ⟨![1,2,3,4,0,5], ![4,0,1,2,3,5], by decide, by decide⟩
private lemma ref23_cycleType : ref23.cycleType = {2, 3} := by
  let c₁ : Perm (Fin 6) := ⟨![1,0,2,3,4,5], ![1,0,2,3,4,5], by decide, by decide⟩
  let c₂ : Perm (Fin 6) := ⟨![0,1,3,4,2,5], ![0,1,4,2,3,5], by decide, by decide⟩
  have hc1 : c₁.IsCycle := ⟨0, by decide, fun x hx ↦ by
    fin_cases x <;> first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact absurd rfl hx⟩
  have hc2 : c₂.IsCycle := ⟨2, by decide, fun x hx ↦ by fin_cases x <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact absurd rfl hx⟩
  rw [cycleType_two_disjoint hc1 hc2 (by decide) fun x ↦ by fin_cases x <;> decide]; decide
private lemma ref5_cycleType : ref5.cycleType = {5} := by
  have hc : ref5.IsCycle := ⟨0, by decide, fun x hx ↦ by fin_cases x <;> first
    | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩ | exact absurd rfl hx⟩
  rw [hc.cycleType]; decide

private lemma six_cycle_props {δ : Perm (Fin 6)} (hcyc : δ.cycleType = {6}) :
    Perm.sign δ = -1 ∧ (∀ a : Fin 6, δ (δ a) ≠ a) ∧ (∀ a : Fin 6, δ (δ (δ a)) ≠ a) ∧
    (∀ a : Fin 6, δ (δ (δ (δ (δ a)))) = δ⁻¹ a) ∧
    (∀ a z : Fin 6, z = a ∨ z = δ a ∨ z = δ (δ a) ∨ z = δ (δ (δ a)) ∨
      z = δ (δ (δ (δ a))) ∨ z = δ⁻¹ a) := by
  obtain ⟨γ, rfl⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (cycleType_finRotate.trans hcyc.symm : (finRotate 6).cycleType = δ.cycleType))
  let r := finRotate 6
  obtain ⟨h2, h3, h5, hall⟩ : (∀ x, r (r x) ≠ x) ∧ (∀ x, r (r (r x)) ≠ x) ∧
      (∀ x, r (r (r (r (r x)))) = r⁻¹ x) ∧ (∀ x y, y = x ∨ y = r x ∨ y = r (r x) ∨
        y = r (r (r x)) ∨ y = r (r (r (r x))) ∨ y = r⁻¹ x) := by decide
  refine ⟨by rw [map_mul, map_mul, Perm.sign_inv, sign_finRotate, mul_right_comm,
      Int.units_mul_self, one_mul]; decide,
    fun a ↦ by simpa [r, Perm.mul_apply] using fun e ↦ h2 (γ⁻¹ a) (γ.injective e),
    fun a ↦ by simpa [r, Perm.mul_apply] using fun e ↦ h3 (γ⁻¹ a) (γ.injective e),
    fun a ↦ by simpa [r, Perm.mul_apply, mul_inv_rev] using congrArg (⇑γ) (h5 (γ⁻¹ a)),
    fun a z ↦ ?_⟩
  rcases hall (γ⁻¹ a) (γ⁻¹ z) with h | h | h | h | h | h <;>
    [left; (right; left); (right; right; left); (right; right; right; left);
      (right; right; right; right; left); (right; right; right; right; right)] <;>
    simpa [r, Perm.mul_apply, mul_inv_rev] using congrArg (⇑γ) h

private lemma two_three_swap_of_distinct {η : Perm (Fin 6)} (hcyc : η.cycleType = {2, 3})
    {a x u v : Fin 6} (ha : η a = a) (hx1 : η x ≠ x) (hx2 : η (η x) ≠ x)
    (hu : u ≠ a ∧ u ≠ x ∧ u ≠ η x ∧ u ≠ η⁻¹ x)
    (hv : v ≠ a ∧ v ≠ x ∧ v ≠ η x ∧ v ≠ η⁻¹ x) (huv : u ≠ v) : η u = v := by
  obtain ⟨γ, rfl⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (ref23_cycleType.trans hcyc.symm))
  have ha5 : a = γ 5 := by simpa using congrArg (⇑γ) ((by decide : ∀ y : Fin 6, ref23 y = y →
    y = 5) (γ⁻¹ a) (by simpa [Perm.mul_apply] using congrArg (⇑γ⁻¹) ha))
  have hm := (by decide : ∀ x₀ u₀ v₀ : Fin 6, (!(ref23 x₀ != x₀ && ref23 (ref23 x₀) != x₀ &&
      u₀ != 5 && u₀ != x₀ && u₀ != ref23 x₀ && u₀ != ref23⁻¹ x₀ && v₀ != 5 && v₀ != x₀ &&
      v₀ != ref23 x₀ && v₀ != ref23⁻¹ x₀ && u₀ != v₀) || (ref23 u₀ == v₀)) = true)
    (γ⁻¹ x) (γ⁻¹ u) (γ⁻¹ v)
  have hc1 {y z} (h : (γ * ref23 * γ⁻¹) y ≠ z) : ref23 (γ⁻¹ y) ≠ γ⁻¹ z :=
    fun e ↦ h (by simpa [Perm.mul_apply] using congrArg (⇑γ) e)
  have hc2 {y z} (h : y ≠ (γ * ref23 * γ⁻¹)⁻¹ z) : γ⁻¹ y ≠ ref23⁻¹ (γ⁻¹ z) :=
    fun e ↦ h (by simpa [Perm.mul_apply, mul_inv_rev] using congrArg (⇑γ) e)
  have hc3 {y z} (h : y ≠ (γ * ref23 * γ⁻¹) z) : γ⁻¹ y ≠ ref23 (γ⁻¹ z) :=
    fun e ↦ h (by simpa [Perm.mul_apply] using congrArg (⇑γ) e)
  have hca {y} (h : y ≠ a) : γ⁻¹ y ≠ 5 := fun e ↦ h (by rw [ha5]; exact γ⁻¹.injective (by simpa))
  have hc : (ref23 (γ⁻¹ x) != γ⁻¹ x && ref23 (ref23 (γ⁻¹ x)) != γ⁻¹ x && γ⁻¹ u != 5 &&
      γ⁻¹ u != γ⁻¹ x && γ⁻¹ u != ref23 (γ⁻¹ x) && γ⁻¹ u != ref23⁻¹ (γ⁻¹ x) && γ⁻¹ v != 5 &&
      γ⁻¹ v != γ⁻¹ x && γ⁻¹ v != ref23 (γ⁻¹ x) && γ⁻¹ v != ref23⁻¹ (γ⁻¹ x) &&
      γ⁻¹ u != γ⁻¹ v) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1 hx1, fun e ↦ hx2 (by simpa [Perm.mul_apply] using congrArg (⇑γ) e)⟩,
      hca hu.1⟩, γ⁻¹.injective.ne hu.2.1⟩, hc3 hu.2.2.1⟩, hc2 hu.2.2.2⟩, hca hv.1⟩,
      γ⁻¹.injective.ne hv.2.1⟩, hc3 hv.2.2.1⟩, hc2 hv.2.2.2⟩, γ⁻¹.injective.ne huv⟩
  simp only [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
  simpa [Perm.mul_apply] using congrArg (⇑γ) hm

private lemma five_cycle_step_props {η : Perm (Fin 6)} (hcyc : η.cycleType = {5})
    {a x : Fin 6} (ha : η a = a) (hxa : x ≠ a) :
    (η (η x) ≠ a ∧ η (η x) ≠ x ∧ η (η x) ≠ η x ∧ η (η x) ≠ η⁻¹ x) ∧
    (η (η (η x)) ≠ a ∧ η (η (η x)) ≠ x ∧ η (η (η x)) ≠ η x ∧
      η (η (η x)) ≠ η⁻¹ x ∧ η (η (η x)) ≠ η (η x)) ∧
    η (η (η (η x))) = η⁻¹ x := by
  obtain ⟨γ, rfl⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (ref5_cycleType.trans hcyc.symm))
  have ha5 : a = γ 5 := by simpa using congrArg (⇑γ) ((by decide : ∀ y : Fin 6, ref5 y = y →
    y = 5) (γ⁻¹ a) (by simpa [Perm.mul_apply] using congrArg (⇑γ⁻¹) ha))
  have hp : ∀ y : Fin 6, y ≠ 5 → (ref5 (ref5 y) ≠ 5 ∧ ref5 (ref5 y) ≠ y ∧ ref5 (ref5 y) ≠ ref5 y ∧
      ref5 (ref5 y) ≠ ref5⁻¹ y) ∧ (ref5 (ref5 (ref5 y)) ≠ 5 ∧ ref5 (ref5 (ref5 y)) ≠ y ∧
      ref5 (ref5 (ref5 y)) ≠ ref5 y ∧ ref5 (ref5 (ref5 y)) ≠ ref5⁻¹ y ∧
      ref5 (ref5 (ref5 y)) ≠ ref5 (ref5 y)) ∧ ref5 (ref5 (ref5 (ref5 y))) = ref5⁻¹ y := by decide
  obtain ⟨h1, h2, h4⟩ := hp (γ⁻¹ x)
    fun e ↦ hxa (by rw [ha5]; exact γ⁻¹.injective (by simpa using e))
  have c0 : (γ * ref5 * γ⁻¹) x = γ (ref5 (γ⁻¹ x)) := rfl
  have c1 (y) : (γ * ref5 * γ⁻¹) (γ y) = γ (ref5 y) := by simp [Perm.mul_apply]
  have ci : (γ * ref5 * γ⁻¹)⁻¹ x = γ (ref5⁻¹ (γ⁻¹ x)) := by simp [Perm.mul_apply, mul_inv_rev]
  simp only [c0, c1, ci, ha5]; have hi {u v} (h : u ≠ v) := γ.injective.ne h
  exact ⟨⟨hi h1.1, by simpa using hi h1.2.1, hi h1.2.2.1, hi h1.2.2.2⟩,
    ⟨hi h2.1, by simpa using hi h2.2.1, hi h2.2.2.1, hi h2.2.2.2.1, hi h2.2.2.2.2⟩,
    congrArg (⇑γ) h4⟩

private lemma cycleType_ne_six_of_delta_a1_eq_b2 {δ η₁ η₂ : Perm (Fin 6)}
    (h : IsModularQuad δ η₁ η₂) (hcyc : δ.cycleType = {6})
    (hab : δ (quadA1 h) = quadB2 h) : False := by
  obtain ⟨hsδ, hδ2, hδ3, hδ5, hδall⟩ := six_cycle_props hcyc
  have hq := h.mul_eta2_inv
  have hq_6 : (η₁ * η₂⁻¹).cycleType = {6} := by
    rcases mem_derangements_fin6_cycleType hq.delta_mem_derangements with h2 | h2 | h3 | h6
    exacts [absurd h2 hq.cycleType_ne_two_two_two, absurd h2 hq.cycleType_ne_two_four,
      absurd h3 (fun h3' ↦ by
        obtain ⟨h1, h2⟩ := hq.eta_sign_eq_one_of_cycleType_three_three h3'
        rw [map_mul, hsδ, h2, mul_one] at h1; exact absurd h1 (by decide)), h6]
  have hs_opp : Perm.sign η₁ ≠ Perm.sign η₂ := fun heq ↦ by
    have hs := (six_cycle_props hq_6).1
    rw [map_mul, Perm.sign_inv, heq, Int.units_mul_self] at hs; exact absurd hs (by decide)
  have hE := pairwise6_extract h.quadE_pairwise_ne
  have hF := pairwise6_extract h.quadF_pairwise_ne
  have hD := pairwise6_extract h.quadD_pairwise_ne
  rcases mem_nearDerangements_fin6_cycleType h.eta1_mem_nearDerangements with
    ⟨_, hs1⟩ | ⟨h1_23, hs1⟩ <;> rcases mem_nearDerangements_fin6_cycleType
    h.eta2_mem_nearDerangements with ⟨h2_5, hs2⟩ | ⟨h2_23, hs2⟩
  · exact hs_opp (hs1.trans hs2.symm)
  · have hη2_sw : η₂ (δ (quadA1 h)) = δ⁻¹ (quadA1 h) :=
      two_three_swap_of_distinct h2_23 (eta2_quadA2 h) hE.2.2.1.2.1
        (fun e ↦ hE.2.2.1.1 (by simpa [Perm.inv_def] using congrArg (⇑η₂⁻¹) e))
        ⟨hE.1.2.2.2.2, hE.1.2.2.2.1, hE.1.2.1, hE.1.2.2.1⟩
        ⟨hE.2.1.2.2.2, hE.2.1.2.2.1, hE.2.1.1, hE.2.1.2.1⟩ hE.1.1
    exact hδ3 (quadA1 h) (by simpa using congrArg (⇑δ) (show δ (δ (quadA1 h)) = δ⁻¹ (quadA1 h) by
      rw [hab, delta_quadB2 h, ← eta2_quadB2 h, ← hab, hη2_sw]))
  · have hFne : η₁ (η₁ (quadA2 h)) ≠ quadA2 h :=
      fun e ↦ hF.2.2.1.1 (by simpa [Perm.inv_def] using congrArg (⇑η₁⁻¹) e)
    have hsw {u v} (hu : u ≠ quadA1 h ∧ u ≠ quadA2 h ∧ u ≠ η₁ (quadA2 h) ∧ u ≠ η₁⁻¹ (quadA2 h))
        (hv : v ≠ quadA1 h ∧ v ≠ quadA2 h ∧ v ≠ η₁ (quadA2 h) ∧ v ≠ η₁⁻¹ (quadA2 h))
        (huv : u ≠ v) :=
      two_three_swap_of_distinct h1_23 (eta1_quadA1 h) hF.2.2.1.2.2 hFne hu hv huv
    have hη1_sw1 := hsw ⟨hF.1.2.2.2.1, hF.1.2.2.2.2, hF.1.2.1, hF.1.2.2.1⟩
      ⟨hF.2.1.2.2.1, hF.2.1.2.2.2, hF.2.1.1, hF.2.1.2.1⟩ hF.1.1
    have hη1_sw2 := hsw ⟨hF.2.1.2.2.1, hF.2.1.2.2.2, hF.2.1.1, hF.2.1.2.1⟩
      ⟨hF.1.2.2.2.1, hF.1.2.2.2.2, hF.1.2.1, hF.1.2.2.1⟩ hF.1.1.symm
    have hda2_ne_b1 : δ (quadA2 h) ≠ quadB1 h := fun e ↦ hδ3 (quadA2 h) (by
      simpa using congrArg (⇑δ) (show δ (δ (quadA2 h)) = δ⁻¹ (quadA2 h) by
        rw [e, delta_quadB1 h, ← eta1_quadB1 h, ← e, hη1_sw1]))
    obtain ⟨h5a, h5b, h5c⟩ := five_cycle_step_props h2_5 (eta2_quadA2 h) hE.2.2.2.2
    have hmemE (z : Fin 6) : z = δ (quadA1 h) ∨ z = δ⁻¹ (quadA1 h) ∨ z = η₂ (quadA1 h) ∨
        z = η₂⁻¹ (quadA1 h) ∨ z = quadA1 h ∨ z = quadA2 h := by
      simpa [quadE_def] using (show z ∈ quadE h from Finset.eq_univ_of_card _
        (h.card_quadE.trans (Fintype.card_fin 6).symm) ▸ Finset.mem_univ z)
    have hE_or {z} : z ≠ quadA2 h → z ≠ quadA1 h → z ≠ η₂ (quadA1 h) → z ≠ η₂⁻¹ (quadA1 h) →
        z = δ (quadA1 h) ∨ z = δ⁻¹ (quadA1 h) := fun h1 h2 h3 h4 ↦ by
      rcases hmemE z with e | e | e | e | e | e
      exacts [Or.inl e, Or.inr e, absurd e h3, absurd e h4, absurd e h2, absurd e h1]
    have hv_mem := hE_or h5b.1 h5b.2.1 h5b.2.2.1 h5b.2.2.2.1
    have hη2_2 : η₂ (η₂ (quadA1 h)) = δ⁻¹ (quadA1 h) := by
      refine (hE_or h5a.1 h5a.2.1 h5a.2.2.1 h5a.2.2.2).resolve_left fun hu ↦ hδ3 (quadA1 h) ?_
      have hv := hv_mem.resolve_left fun e ↦ h5b.2.2.2.2 (e.trans hu.symm)
      simpa using congrArg (⇑δ) (show δ (δ (quadA1 h)) = δ⁻¹ (quadA1 h) by
        rw [hab, delta_quadB2 h, ← eta2_quadB2 h, ← hab, ← hu, hv])
    have hη2_inv : η₂⁻¹ (quadA1 h) = δ (δ (quadA1 h)) := by
      have hv : η₂ (δ⁻¹ (quadA1 h)) = δ (quadA1 h) := by
        rw [← hη2_2]; exact hv_mem.resolve_right fun e ↦ h5b.2.2.2.2 (e.trans hη2_2.symm)
      rw [← h5c, hη2_2, hv, hab, eta2_quadB2 h, ← delta_quadB2 h]
    have ha2_cases : quadA2 h = δ (δ (δ (quadA1 h))) ∨ quadA2 h = δ (δ (δ (δ (quadA1 h)))) := by
      rcases hδall (quadA1 h) (quadA2 h) with h0 | h1 | h2 | h3 | h4 | h5
      exacts [absurd h0.symm hD.1.1, absurd (h1.trans hab) hD.2.1.2.1,
        absurd (h2.trans (by rw [hab, delta_quadB2 h])) hD.2.1.2.2.2,
        Or.inl h3, Or.inr h4, absurd h5.symm hE.2.1.2.2.2]
    rcases ha2_cases with ha2_3 | ha2_4
    · rcases hδall (quadA1 h) (quadB1 h) with hb | hb | hb | hb | hb | hb
      exacts [hD.1.2.1 hb.symm, hD.2.2.1.1 (hb.trans hab),
        hD.2.2.1.2.2 (hb.trans (by rw [hab, delta_quadB2 h])),
        hD.2.1.1 (hb.trans ha2_3.symm).symm, hda2_ne_b1 (hb.trans (by rw [ha2_3])).symm,
        hD.1.2.2.2.1 (by rw [← delta_quadB1 h, hb]; simp)]
    · have hda2_inv : δ⁻¹ (quadA2 h) = δ (δ (δ (quadA1 h))) := by rw [ha2_4]; simp
      have hda2_inv_eq : δ⁻¹ (quadA2 h) = η₂ (quadA1 h) := by
        rcases hmemE (δ⁻¹ (quadA2 h)) with h0 | h1 | h2 | h3 | h4 | h5
        exacts [absurd (δ.injective (δ.injective (ha2_4.symm.trans
            (by simpa using congrArg (⇑δ) h0)))) (hδ2 (quadA1 h)),
          absurd (δ⁻¹.injective h1) hD.1.1.symm, h2,
          absurd (δ.injective (δ.injective (by rwa [hη2_inv, hda2_inv] at h3)))
            (mem_derangements_iff_forall_ne.mp h.delta_mem_derangements (quadA1 h)),
          absurd (by rwa [hda2_inv] at h4) (hδ3 (quadA1 h)),
          absurd h5 (mem_derangements_iff_forall_ne.mp h.delta_inv_mem_derangements _)]
      have hcol : η₁ (η₂ (quadA1 h)) = η₂ (η₂ (quadA1 h)) := by
        nth_rw 1 [← hda2_inv_eq]; rw [hη1_sw2, ha2_4, hδ5 (quadA1 h), ← hη2_2]
      exact mem_derangements_iff_forall_ne.mp h.eta1_mul_eta2_inv_mem_derangements
        (η₂ (η₂ (quadA1 h))) (by simp [Perm.mul_apply, hcol])
  · exact hs_opp (hs1.trans hs2.symm)

/-- **$(6)$-cycle exclusion (`s6proof.tex:880-906`)**: no modular quad has $\delta$ of cycle type
`(6)`. -/
theorem IsModularQuad.cycleType_ne_six {δ η₁ η₂ : Equiv.Perm (Fin 6)}
    (h : IsModularQuad δ η₁ η₂) : δ.cycleType ≠ ({6} : Multiset ℕ) := by
  intro hcyc; obtain ⟨_, _, _, h', _, hcyc', _, hab⟩ := h.exists_wlog_delta_a1_eq_b2
  exact cycleType_ne_six_of_delta_a1_eq_b2 h' (hcyc'.trans hcyc) hab

-- ### Main theorems (`s6proof.tex:915-921`)

/-- **Main theorem (`s6proof.tex:916-918`)**: there do not exist two disconnected maximal cliques
in $X_6$. -/
theorem not_exists_areDisconnected_fin6 :
    ¬ ∃ C C' : Finset (Equiv.Perm (Fin 6)), IsMaximalClique (derangementGraph 6) C ∧
      IsMaximalClique (derangementGraph 6) C' ∧ AreDisconnected (derangementGraph 6) C C' := by
  rintro ⟨C, C', hC, hC', hdisc⟩
  obtain ⟨γ, _, _, _, _, hquad, h1, hδ, hη₁, hη₂⟩ :=
    exists_isModularQuad_of_areDisconnected_fin6 hC hC' hdisc
  rcases mem_derangements_fin6_cycleType hquad.delta_mem_derangements with h222 | h24 | h33 | h6
  exacts [hquad.cycleType_ne_two_two_two h222, hquad.cycleType_ne_two_four h24,
    hquad.not_cliques_of_cycleType_three_three
      (isMaximalClique_derangementGraph_image_mul_right hC γ⁻¹)
      (isMaximalClique_derangementGraph_image_mul_right hC' γ⁻¹)
      (areDisconnected_derangementGraph_image_mul_right hdisc γ⁻¹) h1 hδ hη₁ hη₂ h33,
    hquad.cycleType_ne_six h6]

/-- Ordered maximal clique formulation of `not_exists_areDisconnected_fin6`: there do not exist
two disconnected `OrderedMaximalClique 6` cliques in $X_6$. -/
theorem not_exists_areDisconnected_orderedMaximalClique_fin6 :
    ¬ ∃ C C' : OrderedMaximalClique 6,
      AreDisconnected (derangementGraph 6) (Set.range C) (Set.range C') := by
  rintro ⟨C, C', hdisc⟩
  exact not_exists_areDisconnected_fin6 ⟨C.toFinset, C'.toFinset, C.isMaximalClique,
    C'.isMaximalClique, by simpa [C.coe_toFinset, C'.coe_toFinset] using hdisc⟩

/-- **Euler's 36 Officer Problem (`s6proof.tex:919-921`)**: there do not exist two orthogonal
$6 \times 6$ Latin squares. -/
theorem not_exists_orthogonal_latinSquare_fin6 :
    ¬ ∃ A B : LatinSquare (Fin 6), A.Orthogonal B := fun ⟨A, B, hAB⟩ ↦
  not_exists_areDisconnected_orderedMaximalClique_fin6 ⟨_, _, (gamma ⟨(A, B), hAB⟩).2⟩

end Papers.arxiv_2407_14155
