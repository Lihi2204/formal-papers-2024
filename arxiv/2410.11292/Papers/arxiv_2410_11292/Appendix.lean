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

public import Papers.arxiv_2410_11292.ConfigConnectivity

/-!
# Appendix: Equivalence of Interactions, Five-State Examples, and Small-State Classification

Formalizes Section 4 (`sec:appendix`, `main.tex:669-709`, `irrq.tex`, `not_irreq.tex`) of
Hidetada Wachi, *Decision problem on interactions* (`arXiv:2410.11292v1`).

## Main declarations

- `Papers.arxiv_2410_11292.Interaction.IsEquivalent`,
  `Papers.arxiv_2410_11292.Interaction.IsEquivalent.mapPhiLinearEquiv`,
  `Papers.arxiv_2410_11292.Interaction.IsEquivalent.consvPhiLinearEquiv`: equivalence of
  interactions and induced linear isomorphisms (`main.tex:677-680`).
- `Papers.arxiv_2410_11292.interactionD`, `Papers.arxiv_2410_11292.interactionDMod`,
  `Papers.arxiv_2410_11292.interactionD_isEquivalent_interactionDMod`,
  `Papers.arxiv_2410_11292.not_interactionDMod_isIrreduciblyQuantified`: `subfig:ireq-d` and its
  equivalent modification failing irreducible quantification (`main.tex:687-692`, `irrq.tex`).
- `Papers.arxiv_2410_11292.interactionNotIrreqA`,
  `Papers.arxiv_2410_11292.interactionNotIrreqB`,
  `Papers.arxiv_2410_11292.interactionNotIrreqC`: exchangeable, separable five-state interactions
  failing irreducible quantification on `K_3` (`fig:not-irreq`, `main.tex:694-704`,
  `not_irreq.tex`).
- `Papers.arxiv_2410_11292.isIrreduciblyQuantified_of_card_le_three`,
  `Papers.arxiv_2410_11292.orbit3Counterexample`,
  `Papers.arxiv_2410_11292.not_orbit3Counterexample_isIrreduciblyQuantified`: classification for
  `|S| ≤ 3` and four-state Orbit 3 counterexample (`main.tex:706-709`).

## Source correspondence

- `main.tex:677-680`: `Interaction.IsEquivalent`, `Interaction.IsEquivalent.mapPhiLinearEquiv`,
  `Interaction.IsEquivalent.consvPhiLinearEquiv`.
- `main.tex:687-692`, `irrq.tex:156-211` (`subfig:ireq-d`): `interactionD`, `interactionDMod`,
  `interactionD_isEquivalent_interactionDMod`, `not_interactionDMod_isIrreduciblyQuantified`.
- `main.tex:694-704`, `not_irreq.tex` (`fig:not-irreq`): `interactionNotIrreqA`,
  `interactionNotIrreqB`, `interactionNotIrreqC`, and their `K_3` non-irreducibility theorems.
- `main.tex:706-709`: `isIrreduciblyQuantified_of_card_le_three`, `orbit3Counterexample`,
  `not_orbit3Counterexample_isIrreduciblyQuantified`.

## Formalization Notes

- `main.tex:706-709` asserts that for both `S = {0, 1, 2}` and `S = {0, 1, 2, 3}`, every
  exchangeable and separable interaction is irreducibly quantified. This holds for `|S| ≤ 3`
  (`isIrreduciblyQuantified_of_card_le_three`), whereas on `Fin 4` `orbit3Counterexample` is
  exchangeable and separable yet not irreducibly quantified.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset Function Relation

/-! ### 1. Equivalence of Interactions (`main.tex:677-680`) -/

namespace Interaction

/-- Two interactions `(S, φ)` and `(S', φ')` are equivalent if there is a bijection `e : S ≃ S'`
such that `(· ∘ e)` identifies `Map^{φ'}(S', ℝ)` with `Map^φ(S, ℝ)` (`main.tex:677-680`). -/
def IsEquivalent {S S' : Type*} (I : Interaction S) (I' : Interaction S') : Prop :=
  ∃ e : S ≃ S', ∀ ξ : S' → ℝ, (ξ ∘ e) ∈ I.mapPhi ↔ ξ ∈ I'.mapPhi

lemma isEquivalent_def {S S' : Type*} (I : Interaction S) (I' : Interaction S') :
    I.IsEquivalent I' = ∃ e : S ≃ S', ∀ ξ : S' → ℝ, (ξ ∘ e) ∈ I.mapPhi ↔ ξ ∈ I'.mapPhi := rfl

@[simp, grind =]
lemma isEquivalent_iff {S S' : Type*} {I : Interaction S} {I' : Interaction S'} :
    I.IsEquivalent I' ↔ ∃ e : S ≃ S', ∀ ξ : S' → ℝ, (ξ ∘ e) ∈ I.mapPhi ↔ ξ ∈ I'.mapPhi := Iff.rfl

/-- Linear isomorphism `Map^{φ'}(S', ℝ) ≃ₗ[ℝ] Map^φ(S, ℝ)` induced by an interaction equivalence
(`main.tex:679`). -/
noncomputable def IsEquivalent.mapPhiLinearEquiv {S S' : Type*} {I : Interaction S}
    {I' : Interaction S'} (h : I.IsEquivalent I') : I'.mapPhi ≃ₗ[ℝ] I.mapPhi :=
  let e : S ≃ S' := h.choose
  let he : ∀ ξ : S' → ℝ, (ξ ∘ e) ∈ I.mapPhi ↔ ξ ∈ I'.mapPhi := h.choose_spec
  { toFun := fun ξ ↦ ⟨(ξ : S' → ℝ) ∘ e, (he ξ.1).mpr ξ.2⟩
    invFun := fun η ↦ ⟨(η : S → ℝ) ∘ e.symm, (he ((η : S → ℝ) ∘ e.symm)).mp (by
      have hcomp : ((η : S → ℝ) ∘ e.symm) ∘ e = (η : S → ℝ) := by ext s; simp
      rw [hcomp]; exact η.2)⟩
    left_inv := fun ξ ↦ by ext s'; simp
    right_inv := fun η ↦ by ext s; simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Linear isomorphism `Consv^{φ'}(S') ≃ₗ[ℝ] Consv^φ(S)` on conserved quantities modulo constants
induced by an interaction equivalence (`main.tex:679-680`). -/
noncomputable def IsEquivalent.consvPhiLinearEquiv {S S' : Type*} {I : Interaction S}
    {I' : Interaction S'} (h : I.IsEquivalent I') : I'.consvPhi ≃ₗ[ℝ] I.consvPhi :=
  let f : I'.mapPhi ≃ₗ[ℝ] I.mapPhi := h.mapPhiLinearEquiv
  let p' : Submodule ℝ I'.mapPhi := (constSubmodule S').comap I'.mapPhi.subtype
  let p : Submodule ℝ I.mapPhi := (constSubmodule S).comap I.mapPhi.subtype
  have hp' : p' ≤ p.comap f.toLinearMap := by
    intro ξ hξ
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff] at hξ
    obtain ⟨c, hc⟩ := hξ
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff]
    exact ⟨c, funext fun s ↦ by change (ξ : S' → ℝ) (h.choose s) = c; rw [hc]; rfl⟩
  have hp : p ≤ p'.comap f.symm.toLinearMap := by
    intro η hη
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff] at hη
    obtain ⟨c, hc⟩ := hη
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff]
    exact ⟨c, funext fun s' ↦ by change (η : S → ℝ) (h.choose.symm s') = c; rw [hc]; rfl⟩
  LinearEquiv.ofLinearMap (Submodule.mapQ p' p f.toLinearMap hp')
    (Submodule.mapQ p p' f.symm.toLinearMap hp) (by ext ⟨η, hη⟩; simp) (by ext ⟨ξ, hξ⟩; simp)

end Interaction

/-! ### 2. Computable Finite Verification and Connectivity Helpers -/

private def arcAdjBool (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (u v : ℕ × ℕ) : Bool :=
  u != v && (L.elem (u, v) || L.elem (v, u))

private def arcStepSet (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (cur : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  ((List.range n).product (List.range n)).filter fun v ↦
    cur.any fun u ↦ u == v || arcAdjBool L u v

private def arcIterSet (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (u : ℕ × ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [u]
  | k + 1 => arcStepSet n L (arcIterSet n L u k)

private lemma reflTransGen_of_mem_arcIterSet {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (u : Fin n × Fin n) :
    ∀ {k : ℕ} {w : ℕ × ℕ}, w ∈ arcIterSet n L (u.1.1, u.2.1) k →
      ∃ w' : Fin n × Fin n, (w'.1.1, w'.2.1) = w ∧ ReflTransGen (ofArcList n L).phi.Adj u w'
  | 0, w, hw => by
    simp only [arcIterSet, List.mem_singleton] at hw
    exact ⟨u, hw.symm, .refl⟩
  | k + 1, w, hw => by
    simp only [arcIterSet, arcStepSet, List.mem_filter, List.product, List.mem_flatMap,
      List.mem_map, List.mem_range, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, arcAdjBool,
      Bool.and_eq_true, bne_iff_ne, List.elem_eq_mem, decide_eq_true_eq] at hw
    obtain ⟨⟨a, ha, b, hb, rfl⟩, z, hz, rfl | ⟨hne, hmem⟩⟩ := hw
    · exact reflTransGen_of_mem_arcIterSet u hz
    · obtain ⟨z', hz', hreach⟩ := reflTransGen_of_mem_arcIterSet u hz
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl, hreach.tail ((ofArcList_adj n L _ _).mpr ⟨?_, hz' ▸ hmem⟩)⟩
      exact fun heq ↦ hne (hz' ▸ heq ▸ rfl)

private def checkExchangeableIn (n k : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  ((List.range n).product (List.range n)).all fun p ↦
    (arcIterSet n L (p.1, p.2) k).elem (p.2, p.1)

private lemma isExchangeable_of_checkExchangeableIn {n k : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : checkExchangeableIn n k L = true) : (ofArcList n L).IsExchangeable := by
  rw [Interaction.isExchangeable_iff]
  intro s t
  simp only [checkExchangeableIn, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  have hp : (s.1, t.1) ∈ (List.range n).product (List.range n) := by
    simp only [List.product, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨s.1, s.2, t.1, t.2, rfl⟩
  obtain ⟨w', hw', hreach⟩ := reflTransGen_of_mem_arcIterSet (n := n) (L := L) (s, t) (h _ hp)
  have hw_eq : w' = (t, s) :=
    Prod.ext (Fin.ext (congrArg Prod.fst hw')) (Fin.ext (congrArg Prod.snd hw'))
  rwa [hw_eq] at hreach

private def checkSeparableByVec (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (w : List ℤ) : Bool :=
  (L.all fun e ↦ decide (w.getD e.1.1 0 + w.getD e.1.2 0 = w.getD e.2.1 0 + w.getD e.2.2 0)) &&
    ((List.range n).product (List.range n)).all fun p ↦
      p.1 == p.2 || decide (w.getD p.1 0 ≠ w.getD p.2 0)

private lemma isSeparable_of_checkSeparableByVec {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {w : List ℤ} (h : checkSeparableByVec n L w = true) : (ofArcList n L).IsSeparable := by
  simp only [checkSeparableByVec, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  have hmem : (fun s : Fin n ↦ ((w.getD s.1 0 : ℤ) : ℝ)) ∈ (ofArcList n L).mapPhi := by
    rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
    intro a b c d hadj
    rcases ((ofArcList_adj n L (a, b) (c, d)).mp hadj).2 with hm | hm
    · exact_mod_cast h.1 _ hm
    · exact_mod_cast (h.1 _ hm).symm
  rw [Interaction.isSeparable_iff]
  intro s t hst
  have hpair : (s.1, t.1) ∈ (List.range n).product (List.range n) := by
    simp only [List.product, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨s.1, s.2, t.1, t.2, rfl⟩
  rcases h.2 _ hpair with heq | hne
  · exact Fin.ext heq
  · have hval : ((w.getD s.1 0 : ℤ) : ℝ) = ((w.getD t.1 0 : ℤ) : ℝ) := hst ⟨_, hmem⟩
    exact absurd (Int.cast_injective hval) hne

private lemma conserved_eq_of_mem_arcList {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ (ofArcList n L).mapPhi) (a b c d : Fin n) (hne : (a, b) ≠ (c, d))
    (hmem : ((a.1, b.1), (c.1, d.1)) ∈ L) : ξ a + ξ b = ξ c + ξ d :=
  (Interaction.mem_mapPhi_iff _).mp hξ a b c d ((ofArcList_adj n L (a, b) (c, d)).mpr
    ⟨hne, Or.inl hmem⟩)

private def checkClosedPred (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (p : ℕ → Bool) : Bool :=
  L.all fun e ↦
    (!(p e.1.1 && p e.1.2) || (p e.2.1 && p e.2.2)) &&
    (!(p e.2.1 && p e.2.2) || (p e.1.1 && p e.1.2))

private lemma toWCC_ne_of_checkClosedPred {n : ℕ} {X : Type*} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {G : SimpleGraph X} (p : ℕ → Bool) (hclosed : checkClosedPred L p = true) {η η' : X → Fin n}
    (hη : ∃ x, p (η x).1 = false) (hη' : ∀ x, p (η' x).1 = true) :
    ((ofArcList n L).configDigraph G).toWCC η ≠ ((ofArcList n L).configDigraph G).toWCC η' := by
  intro heq
  have hreach := ((ofArcList n L).configDigraph_toWCC_eq_iff G).mp heq.symm
  have hpres : ∀ ζ : X → Fin n, ReflTransGen ((ofArcList n L).configDigraph G).Adj η' ζ →
      ∀ z, p (ζ z).1 = true := by
    intro ζ hr
    induction hr with
    | refl => exact hη'
    | @tail b c _ hbc ih =>
      obtain ⟨x, y, _, hadj, hrest⟩ := ((ofArcList n L).configDigraph_adj G b c).mp hbc
      have hcxy : p (c x).1 = true ∧ p (c y).1 = true := by
        have hbx := ih x; have hby := ih y
        rcases ((ofArcList_adj n L (b x, b y) (c x, c y)).mp hadj).2 with hm | hm
        · simpa [hbx, hby] using ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hclosed _ hm)).1
        · simpa [hbx, hby] using ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hclosed _ hm)).2
      intro z
      by_cases hzx : z = x
      · exact hzx ▸ hcxy.1
      · by_cases hzy : z = y <;> [exact hzy ▸ hcxy.2; exact hrest z hzx hzy ▸ ih z]
  obtain ⟨x, hx⟩ := hη
  exact Bool.noConfusion ((hpres η hreach x).symm.trans hx)

private lemma completeGraph_connected {m : ℕ} [NeZero m] : (⊤ : SimpleGraph (Fin m)).Connected where
  preconnected a b := (eq_or_ne a b).elim (fun h ↦ h ▸ ⟨.nil⟩) fun h ↦ ⟨.cons h .nil⟩
  nonempty := ⟨0⟩

private lemma not_irreq_of_closed_right {n m : ℕ} [NeZero m] {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (p : ℕ → Bool) (hp : checkClosedPred L p = true) (η η' : Fin m → Fin n)
    (hη : ∃ x, p (η x).1 = false) (hη' : ∀ x, p (η' x).1 = true)
    (hsum : ∀ ξ : (ofArcList n L).mapPhi,
      Interaction.configSum (ξ : Fin n → ℝ) η = Interaction.configSum (ξ : Fin n → ℝ) η') :
    ¬ (ofArcList n L).IsIrreduciblyQuantified := fun h ↦
  toWCC_ne_of_checkClosedPred p hp hη hη'
    (h (⊤ : SimpleGraph (Fin m)) completeGraph_connected η η' hsum)

/-! ### 3. Configuration Permutations and Three-State Reductions -/

private lemma reachable_of_count_eq {S X : Type*} [DecidableEq S] [Fintype X]
    {I : Interaction S} {G : SimpleGraph X} (hex : I.IsExchangeable) (hG : G.Connected)
    {η η' : X → S} (hcnt : ∀ s : S, #{x : X | η x = s} = #{x : X | η' x = s}) :
    ReflTransGen (I.configDigraph G).Adj η η' := by
  let _ : DecidableEq X := Classical.decEq X
  suffices ∀ k : ℕ, ∀ ζ : X → S,
      (∀ s : S, #{x : X | ζ x = s} = #{x : X | η' x = s}) → #{x : X | ζ x ≠ η' x} = k →
      ReflTransGen (I.configDigraph G).Adj ζ η' from this _ η hcnt rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ζ hζ hk
    by_cases hall : ∀ x, ζ x = η' x
    · exact funext hall ▸ .refl
    · push Not at hall; obtain ⟨x, hx⟩ := hall
      let A := Finset.univ.filter fun z : X ↦ ζ z = η' x
      let B := Finset.univ.filter fun z : X ↦ η' z = η' x
      have hsdiff : (A \ B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have heqAB : A = B := Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp hemp) (hζ (η' x)).ge
        have hxB : x ∈ B := by simp [B]
        rw [← heqAB] at hxB
        exact hx (Finset.mem_filter.mp hxB).2
      obtain ⟨y, hy⟩ := hsdiff
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let ζ₁ := Interaction.configSwap ζ x y
      have hζ₁ : ∀ s : S, #{z : X | ζ₁ z = s} = #{z : X | η' z = s} := fun s ↦ by
        rw [← hζ s, Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp (Equiv.swap x y) (fun z ↦ if ζ z = s then 1 else 0)
      have hsub : (Finset.univ.filter fun z : X ↦ ζ₁ z ≠ η' z) ⊆
          (Finset.univ.filter fun z : X ↦ ζ z ≠ η' z).erase x := fun z hz ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hz ⊢
        have hzx : z ≠ x := fun h ↦ by
          subst h
          exact hz (by simp [ζ₁, Interaction.configSwap_apply, Equiv.swap_apply_left, hy.1])
        refine ⟨hzx, ?_⟩
        by_cases hzy : z = y
        · exact hzy ▸ fun heq ↦ hy.2 (heq ▸ hy.1)
        · simpa [ζ₁, Interaction.configSwap_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz
      have hlt : #{z : X | ζ₁ z ≠ η' z} < k := by
        rw [← hk]
        exact lt_of_le_of_lt (Finset.card_le_card hsub)
          (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
      exact (Interaction.configSwap_reachable_of_isExchangeable I hex hG ζ x y).trans
        (ih _ hlt ζ₁ hζ₁ rfl)

private lemma count_eq_of_mapPhi_eq_top {S X : Type*} [DecidableEq S] [Fintype X]
    {I : Interaction S} (htop : I.mapPhi = ⊤) {η η' : X → S}
    (hsum : ∀ ξ : I.mapPhi, Interaction.configSum (ξ : S → ℝ) η =
      Interaction.configSum (ξ : S → ℝ) η') (s : S) :
    #{x : X | η x = s} = #{x : X | η' x = s} := by
  have h := hsum ⟨fun t ↦ if t = s then 1 else 0, htop ▸ Submodule.mem_top⟩
  simp only [Interaction.configSum_def, Finset.sum_boole] at h
  exact Nat.cast_injective h

private lemma fin3_toWCC_eq_of_adj02 {X : Type*} [Fintype X] {I : Interaction (Fin 3)}
    (hex : I.IsExchangeable) (hadj02 : I.phi.Adj (0, 2) (1, 1))
    (hnat : (fun s : Fin 3 ↦ ((s : ℕ) : ℝ)) ∈ I.mapPhi) (G : SimpleGraph X) (hG : G.Connected)
    (η η' : X → Fin 3)
    (hsum : ∀ ξ : I.mapPhi, Interaction.configSum (ξ : Fin 3 → ℝ) η =
      Interaction.configSum (ξ : Fin 3 → ℝ) η') :
    (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' := by
  classical
  have hsumVal : ∑ x : X, ((η x : ℕ) : ℝ) = ∑ x : X, ((η' x : ℕ) : ℝ) := by
    simpa [Interaction.configSum_def] using hsum ⟨_, hnat⟩
  have hsumNat : ∑ x : X, (η x : ℕ) = ∑ x : X, (η' x : ℕ) := by exact_mod_cast hsumVal
  rcases le_or_gt (Fintype.card X) 1 with hcard | hcard
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
    obtain ⟨x₀⟩ := hG.nonempty
    have huniv : (Finset.univ : Finset X) = {x₀} := by ext x; simp [Subsingleton.elim x x₀]
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton] at hsumNat
    rw [show η = η' from funext fun x ↦ by rw [Subsingleton.elim x x₀]; exact Fin.ext hsumNat]
  · rw [I.configDigraph_toWCC_eq_iff G]
    obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : X, G.Adj a b := by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
      obtain ⟨w⟩ := hG.preconnected a b
      cases w with
      | nil => exact absurd rfl hab
      | @cons _ c _ hac _ => exact ⟨a, c, hac⟩
    have hb₀_ne_a₀ : b₀ ≠ a₀ := (G.ne_of_adj hab₀).symm
    let cnt (ζ : X → Fin 3) (v : Fin 3) : ℕ := #{x : X | ζ x = v}
    have hreduce : ∀ m : ℕ, ∀ ζ : X → Fin 3, cnt ζ 2 = m →
        ∃ ζ' : X → Fin 3, ReflTransGen (I.configDigraph G).Adj ζ ζ' ∧
          (cnt ζ' 0 = 0 ∨ cnt ζ' 2 = 0) ∧ ∑ x : X, (ζ' x : ℕ) = ∑ x : X, (ζ x : ℕ) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro ζ hm
        by_cases h02 : cnt ζ 0 = 0 ∨ cnt ζ 2 = 0
        · exact ⟨ζ, .refl, h02, rfl⟩
        · push Not at h02
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h02.1)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h02.2)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hxy : x ≠ y := fun h ↦ by rw [h, hy] at hx; exact absurd hx (by decide)
          let ζ₁ := Interaction.configSwap ζ x a₀
          let y₁ := Equiv.swap x a₀ y
          have hy₁a₀ : y₁ ≠ a₀ := fun h ↦
            hxy ((Equiv.swap x a₀).injective (by simpa [y₁] using h)).symm
          let ζ₂ := Interaction.configSwap ζ₁ y₁ b₀
          have hr₁ := Interaction.configSwap_reachable_of_isExchangeable I hex hG ζ x a₀
          have hr₂ := Interaction.configSwap_reachable_of_isExchangeable I hex hG ζ₁ y₁ b₀
          have hζ₂a₀ : ζ₂ a₀ = 0 := by
            simp [ζ₂, ζ₁, Interaction.configSwap_apply,
              Equiv.swap_apply_of_ne_of_ne hy₁a₀.symm hb₀_ne_a₀.symm, hx]
          have hζ₂b₀ : ζ₂ b₀ = 2 := by simp [ζ₂, ζ₁, y₁, Interaction.configSwap_apply, hy]
          let ζ₃ : X → Fin 3 := fun z ↦ if z = a₀ then 1 else if z = b₀ then 1 else ζ₂ z
          have hr₃ : ReflTransGen (I.configDigraph G).Adj ζ₂ ζ₃ := by
            refine .single ((I.configDigraph_adj G ζ₂ ζ₃).mpr ⟨a₀, b₀, hab₀, ?_, ?_⟩)
            · simpa [ζ₃, hζ₂a₀, hζ₂b₀, hb₀_ne_a₀] using hadj02
            · intro z hza hzb; simp [ζ₃, hza, hzb]
          have hsplit (f : Fin 3 → ℕ) (σ : X → Fin 3) :
              ∑ z : X, f (σ z) = f (σ a₀) + f (σ b₀) +
                ∑ z ∈ (Finset.univ.erase b₀).erase a₀, f (σ z) := by
            have ha₀ : a₀ ∈ Finset.univ.erase b₀ :=
              Finset.mem_erase.mpr ⟨hb₀_ne_a₀.symm, Finset.mem_univ a₀⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀), ← Finset.add_sum_erase _ _ ha₀]
            omega
          have hrest (f : Fin 3 → ℕ) :
              ∑ z ∈ (Finset.univ.erase b₀).erase a₀, f (ζ₃ z) =
                ∑ z ∈ (Finset.univ.erase b₀).erase a₀, f (ζ₂ z) :=
            Finset.sum_congr rfl fun z hz ↦ by
              simp [ζ₃, (Finset.mem_erase.mp hz).1,
                (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1]
          have hswap (f : Fin 3 → ℕ) (p q : X) (σ : X → Fin 3) :
              ∑ z : X, f (Interaction.configSwap σ p q z) = ∑ z : X, f (σ z) :=
            Equiv.sum_comp (Equiv.swap p q) (fun z ↦ f (σ z))
          have hsum₃ : ∑ z : X, (ζ₃ z : ℕ) = ∑ z : X, (ζ z : ℕ) := by
            rw [hsplit (fun s ↦ (s : ℕ)) ζ₃, hrest (fun s ↦ (s : ℕ)),
              ← hswap (fun s ↦ (s : ℕ)) x a₀ ζ, ← hswap (fun s ↦ (s : ℕ)) y₁ b₀ ζ₁,
              hsplit (fun s ↦ (s : ℕ)) ζ₂]
            simp only [ζ₃, ↓reduceIte, hb₀_ne_a₀, hζ₂a₀, hζ₂b₀, Fin.val_zero, Fin.val_one,
              Fin.val_two]
          have hcnt_lt : cnt ζ₃ 2 < m := by
            rw [← hm]; dsimp only [cnt]; simp only [Finset.card_filter]
            rw [hsplit (fun s ↦ if s = 2 then 1 else 0) ζ₃,
              hrest (fun s ↦ if s = 2 then 1 else 0),
              ← hswap (fun s ↦ if s = 2 then 1 else 0) x a₀ ζ,
              ← hswap (fun s ↦ if s = 2 then 1 else 0) y₁ b₀ ζ₁,
              hsplit (fun s ↦ if s = 2 then 1 else 0) ζ₂]
            have ha₃ : (if ζ₃ a₀ = 2 then 1 else 0) = 0 := by simp only [ζ₃, ↓reduceIte]; decide
            have hb₃ : (if ζ₃ b₀ = 2 then 1 else 0) = 0 := by
              simp only [ζ₃, hb₀_ne_a₀, ↓reduceIte]; decide
            have ha₂ : (if ζ₂ a₀ = 2 then 1 else 0) = 0 := by rw [hζ₂a₀]; decide
            have hb₂ : (if ζ₂ b₀ = 2 then 1 else 0) = 1 := by rw [hζ₂b₀]; decide
            rw [ha₃, hb₃, ha₂, hb₂]; omega
          obtain ⟨ζ', hr', h02', hs'⟩ := ih _ hcnt_lt ζ₃ rfl
          exact ⟨ζ', hr₁.trans (hr₂.trans (hr₃.trans hr')), h02', hs'.trans hsum₃⟩
    obtain ⟨η₁, hr₁, h02₁, hs₁⟩ := hreduce _ η rfl
    obtain ⟨η₂, hr₂, h02₂, hs₂⟩ := hreduce _ η' rfl
    have hrel (ζ : X → Fin 3) : ∑ x : X, (ζ x : ℕ) = cnt ζ 1 + 2 * cnt ζ 2 ∧
        cnt ζ 0 + cnt ζ 1 + cnt ζ 2 = Fintype.card X := by
      constructor
      · have hv : ∀ x : X, (ζ x : ℕ) = (if ζ x = 1 then 1 else 0) +
            2 * (if ζ x = 2 then 1 else 0) := fun x ↦ by generalize ζ x = v; fin_cases v <;> simp
        simp only [cnt, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ hv x
      · have hp : ∀ x : X, (if ζ x = 0 then 1 else 0) + (if ζ x = 1 then 1 else 0) +
            (if ζ x = 2 then 1 else 0) = 1 := fun x ↦ by generalize ζ x = v; fin_cases v <;> simp
        simp only [cnt, Finset.card_filter, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun x _ ↦ hp x]; simp
    have h₁ := hrel η₁; have h₂ := hrel η₂
    have hcnts : cnt η₁ 0 = cnt η₂ 0 ∧ cnt η₁ 1 = cnt η₂ 1 ∧ cnt η₁ 2 = cnt η₂ 2 := by
      rcases h02₁ with h10 | h12 <;> rcases h02₂ with h20 | h22 <;> omega
    have hcounts : ∀ v : Fin 3, #{x : X | η₁ x = v} = #{x : X | η₂ x = v} := fun v ↦ by
      change cnt η₁ v = cnt η₂ v; fin_cases v <;> tauto
    have hr₂' : ReflTransGen (I.configDigraph G).Adj η₂ η' :=
      (I.configDigraph_toWCC_eq_iff G).mp ((I.configDigraph_toWCC_eq_iff G).mpr hr₂).symm
    exact hr₁.trans ((reachable_of_count_eq hex hG hcounts).trans hr₂')

/-! ### 4. Equivalence vs Irreducible Quantification: Interaction `(D)` and `(D')` -/

/-- Arc list of interaction `(D)` from `subfig:ireq-d` (`irrq.tex:156-211`). -/
def interactionDArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((1, 2), (3, 4)), ((2, 1), (4, 3)), ((0, 1), (2, 3)),
   ((1, 0), (3, 2)), ((0, 1), (1, 0)), ((0, 2), (1, 4)), ((2, 0), (4, 1)), ((0, 2), (2, 0)),
   ((0, 3), (1, 1)), ((3, 0), (1, 1)), ((0, 4), (2, 2)), ((4, 0), (2, 2)), ((1, 3), (3, 1)),
   ((2, 4), (4, 2))]

/-- Definitional unfolding of `interactionDArcs`. -/
lemma interactionDArcs_def :
    interactionDArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((1, 2), (3, 4)), ((2, 1), (4, 3)), ((0, 1), (2, 3)),
       ((1, 0), (3, 2)), ((0, 1), (1, 0)), ((0, 2), (1, 4)), ((2, 0), (4, 1)), ((0, 2), (2, 0)),
       ((0, 3), (1, 1)), ((3, 0), (1, 1)), ((0, 4), (2, 2)), ((4, 0), (2, 2)), ((1, 3), (3, 1)),
       ((2, 4), (4, 2))] :=
  rfl

/-- Five-state interaction `(D)` from `subfig:ireq-d` (`irrq.tex:156-211`,
`ξ_1 - ξ_2 + 2ξ_3 - 2ξ_4`). -/
def interactionD : Interaction (Fin 5) := ofArcList 5 interactionDArcs

/-- Definitional unfolding of `interactionD`. -/
lemma interactionD_def : interactionD = ofArcList 5 interactionDArcs := rfl

/-- Arc list of modified `(D')` (`main.tex:689`), replacing `(2,2) ↔ (0,4), (4,0)` by
`(0,4) ↔ (4,0)`. -/
def interactionDModArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((1, 2), (3, 4)), ((2, 1), (4, 3)), ((0, 1), (2, 3)),
   ((1, 0), (3, 2)), ((0, 1), (1, 0)), ((0, 2), (1, 4)), ((2, 0), (4, 1)), ((0, 2), (2, 0)),
   ((0, 3), (1, 1)), ((3, 0), (1, 1)), ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((2, 4), (4, 2))]

/-- Modified five-state interaction `(S, φ')` (`main.tex:689-692`). -/
def interactionDMod : Interaction (Fin 5) := ofArcList 5 interactionDModArcs

/-- `interactionD` is exchangeable (`subfig:ireq-d`). -/
theorem interactionD_isExchangeable : interactionD.IsExchangeable :=
  isExchangeable_of_checkExchangeableIn (k := 4) (by decide)

/-- `interactionD` is separable (`subfig:ireq-d`). -/
theorem interactionD_isSeparable : interactionD.IsSeparable :=
  isSeparable_of_checkSeparableByVec (w := [0, 1, -1, 2, -2]) (by decide)

/-- `interactionDMod` is exchangeable (`main.tex:689`). -/
theorem interactionDMod_isExchangeable : interactionDMod.IsExchangeable :=
  isExchangeable_of_checkExchangeableIn (k := 4) (by decide)

/-- `interactionDMod` is separable (`main.tex:689`). -/
theorem interactionDMod_isSeparable : interactionDMod.IsSeparable :=
  isSeparable_of_checkSeparableByVec (w := [0, 1, -1, 2, -2]) (by decide)

private lemma mem_mapPhi_of_arc_imp {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {ξ : Fin n → ℝ}
    (h : ∀ a b c d : Fin n, (a, b) ≠ (c, d) → ((a.1, b.1), (c.1, d.1)) ∈ L →
      ξ a + ξ b = ξ c + ξ d) : ξ ∈ (ofArcList n L).mapPhi := by
  rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
  intro a b c d ⟨hne, hm⟩
  exact hm.elim (h a b c d hne) fun hm' ↦ (h c d a b hne.symm hm').symm

/-- `interactionD` and `interactionDMod` are equivalent via the identity bijection on `Fin 5`
(`main.tex:689-690`). -/
theorem interactionD_isEquivalent_interactionDMod :
    interactionD.IsEquivalent interactionDMod := by
  refine ⟨Equiv.refl (Fin 5), fun ξ ↦ ?_⟩
  change ξ ∈ interactionD.mapPhi ↔ ξ ∈ interactionDMod.mapPhi
  have hsubMod : ∀ e ∈ interactionDModArcs, e ∈ interactionDArcs ∨ e = ((0, 4), (4, 0)) := by
    decide
  have hsubD : ∀ e ∈ interactionDArcs,
      e ∈ interactionDModArcs ∨ e = ((0, 4), (2, 2)) ∨ e = ((4, 0), (2, 2)) := by decide
  constructor
  · intro hξ
    refine mem_mapPhi_of_arc_imp fun a b c d hne hm ↦ ?_
    rcases hsubMod _ hm with hinD | heq
    · exact conserved_eq_of_mem_arcList hξ a b c d hne hinD
    · have ha : a = 0 := Fin.ext (congrArg (·.1.1) heq)
      have hb : b = 4 := Fin.ext (congrArg (·.1.2) heq)
      have hc : c = 4 := Fin.ext (congrArg (·.2.1) heq)
      have hd : d = 0 := Fin.ext (congrArg (·.2.2) heq)
      rw [ha, hb, hc, hd, add_comm]
  · intro hξ
    have h00_12 := conserved_eq_of_mem_arcList hξ 0 0 1 2 (by decide) (by decide)
    have h02_14 := conserved_eq_of_mem_arcList hξ 0 2 1 4 (by decide) (by decide)
    refine mem_mapPhi_of_arc_imp fun a b c d hne hm ↦ ?_
    rcases hsubD _ hm with hinM | heq | heq
    · exact conserved_eq_of_mem_arcList hξ a b c d hne hinM
    · have ha : a = 0 := Fin.ext (congrArg (·.1.1) heq)
      have hb : b = 4 := Fin.ext (congrArg (·.1.2) heq)
      have hc : c = 2 := Fin.ext (congrArg (·.2.1) heq)
      have hd : d = 2 := Fin.ext (congrArg (·.2.2) heq)
      rw [ha, hb, hc, hd]; linarith
    · have ha : a = 4 := Fin.ext (congrArg (·.1.1) heq)
      have hb : b = 0 := Fin.ext (congrArg (·.1.2) heq)
      have hc : c = 2 := Fin.ext (congrArg (·.2.1) heq)
      have hd : d = 2 := Fin.ext (congrArg (·.2.2) heq)
      rw [ha, hb, hc, hd]; linarith

/-- `interactionDMod` is not irreducibly quantified, witnessed on `⊤ : SimpleGraph (Fin 2)` by
`η = ![2, 2]` and `η' = ![0, 4]` (`main.tex:690-692`). -/
theorem not_interactionDMod_isIrreduciblyQuantified :
    ¬ interactionDMod.IsIrreduciblyQuantified := by
  intro h
  have hsum : ∀ ξ : interactionDMod.mapPhi, Interaction.configSum (ξ : Fin 5 → ℝ) ![2, 2] =
      Interaction.configSum (ξ : Fin 5 → ℝ) ![0, 4] := fun ξ ↦ by
    have h00_12 := conserved_eq_of_mem_arcList ξ.2 0 0 1 2 (by decide) (by decide)
    have h02_14 := conserved_eq_of_mem_arcList ξ.2 0 2 1 4 (by decide) (by decide)
    simp only [Interaction.configSum_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  exact toWCC_ne_of_checkClosedPred (L := interactionDModArcs) (· == 2) (by decide)
    (η := ![0, 4]) (η' := ![2, 2]) ⟨0, by decide⟩ (fun x ↦ by fin_cases x <;> decide)
    (h (⊤ : SimpleGraph (Fin 2)) completeGraph_connected ![2, 2] ![0, 4] hsum).symm

/-! ### 5. Figure `fig:not-irreq` (A), (B), (C) (`main.tex:694-704`, `not_irreq.tex`) -/

/-- Arc list of Figure `fig:not-irreq` (A) (`not_irreq.tex:39-55`, `2ξ_1 - 2ξ_2 + ξ_3 - 3ξ_4`). -/
def interactionNotIrreqAArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((1, 0), (3, 3)), ((0, 2), (3, 4)),
   ((2, 0), (4, 3)), ((0, 2), (2, 0)), ((1, 4), (2, 3)), ((4, 1), (3, 2)), ((1, 4), (4, 1)),
   ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((2, 4), (4, 2)), ((0, 3), (3, 0))]

/-- Definitional unfolding of `interactionNotIrreqAArcs`. -/
lemma interactionNotIrreqAArcs_def :
    interactionNotIrreqAArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((1, 0), (3, 3)), ((0, 2), (3, 4)),
       ((2, 0), (4, 3)), ((0, 2), (2, 0)), ((1, 4), (2, 3)), ((4, 1), (3, 2)), ((1, 4), (4, 1)),
       ((0, 4), (4, 0)), ((1, 3), (3, 1)), ((2, 4), (4, 2)), ((0, 3), (3, 0))] := rfl

/-- Five-state interaction (A) from `fig:not-irreq` (`not_irreq.tex:3-56`). -/
def interactionNotIrreqA : Interaction (Fin 5) := ofArcList 5 interactionNotIrreqAArcs

/-- Definitional unfolding of `interactionNotIrreqA`. -/
lemma interactionNotIrreqA_def : interactionNotIrreqA = ofArcList 5 interactionNotIrreqAArcs := rfl

/-- Arc list of Figure `fig:not-irreq` (B) (`not_irreq.tex:94-110`, `2ξ_1 - 2ξ_2 + ξ_3 + 5ξ_4`). -/
def interactionNotIrreqBArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((1, 0), (3, 3)), ((1, 3), (2, 4)),
   ((3, 1), (4, 2)), ((1, 3), (3, 1)), ((0, 4), (4, 0)), ((2, 3), (3, 2)), ((0, 2), (2, 0)),
   ((1, 4), (4, 1)), ((3, 4), (4, 3)), ((0, 3), (3, 0))]

/-- Definitional unfolding of `interactionNotIrreqBArcs`. -/
lemma interactionNotIrreqBArcs_def :
    interactionNotIrreqBArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((1, 0), (3, 3)), ((1, 3), (2, 4)),
       ((3, 1), (4, 2)), ((1, 3), (3, 1)), ((0, 4), (4, 0)), ((2, 3), (3, 2)), ((0, 2), (2, 0)),
       ((1, 4), (4, 1)), ((3, 4), (4, 3)), ((0, 3), (3, 0))] := rfl

/-- Five-state interaction (B) from `fig:not-irreq` (`not_irreq.tex:58-110`). -/
def interactionNotIrreqB : Interaction (Fin 5) := ofArcList 5 interactionNotIrreqBArcs

/-- Definitional unfolding of `interactionNotIrreqB`. -/
lemma interactionNotIrreqB_def : interactionNotIrreqB = ofArcList 5 interactionNotIrreqBArcs := rfl

/-- Arc list of Figure `fig:not-irreq` (C) (`not_irreq.tex:148-164`, `2ξ_1 - 2ξ_2 + ξ_3 - 5ξ_4`). -/
def interactionNotIrreqCArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((1, 0), (3, 3)), ((2, 2), (3, 4)),
   ((2, 2), (4, 3)), ((0, 4), (4, 0)), ((2, 3), (3, 2)), ((1, 3), (3, 1)), ((0, 2), (2, 0)),
   ((2, 4), (4, 2)), ((1, 4), (4, 1)), ((0, 3), (3, 0))]

/-- Definitional unfolding of `interactionNotIrreqCArcs`. -/
lemma interactionNotIrreqCArcs_def :
    interactionNotIrreqCArcs =
      [((0, 0), (1, 2)), ((0, 0), (2, 1)), ((0, 1), (3, 3)), ((1, 0), (3, 3)), ((2, 2), (3, 4)),
       ((2, 2), (4, 3)), ((0, 4), (4, 0)), ((2, 3), (3, 2)), ((1, 3), (3, 1)), ((0, 2), (2, 0)),
       ((2, 4), (4, 2)), ((1, 4), (4, 1)), ((0, 3), (3, 0))] := rfl

/-- Five-state interaction (C) from `fig:not-irreq` (`not_irreq.tex:112-164`). -/
def interactionNotIrreqC : Interaction (Fin 5) := ofArcList 5 interactionNotIrreqCArcs

/-- Definitional unfolding of `interactionNotIrreqC`. -/
lemma interactionNotIrreqC_def : interactionNotIrreqC = ofArcList 5 interactionNotIrreqCArcs := rfl

/-- `interactionNotIrreqA` is exchangeable (`main.tex:694`). -/
theorem interactionNotIrreqA_isExchangeable : interactionNotIrreqA.IsExchangeable :=
  isExchangeable_of_checkExchangeableIn (k := 3) (by decide)

/-- `interactionNotIrreqA` is separable (`main.tex:694`). -/
theorem interactionNotIrreqA_isSeparable : interactionNotIrreqA.IsSeparable :=
  isSeparable_of_checkSeparableByVec (w := [0, 2, -2, 1, -3]) (by decide)

/-- `interactionNotIrreqA` is not irreducibly quantified, witnessed on `⊤ : SimpleGraph (Fin 3)` by
`![0, 4, 4]` and `![2, 2, 2]` (`main.tex:694-699`). -/
theorem not_interactionNotIrreqA_isIrreduciblyQuantified :
    ¬ interactionNotIrreqA.IsIrreduciblyQuantified :=
  not_irreq_of_closed_right (· == 2) (by decide) ![0, 4, 4] ![2, 2, 2] ⟨0, by decide⟩
    (fun x ↦ by fin_cases x <;> decide) fun ξ ↦ by
      have h00_12 := conserved_eq_of_mem_arcList ξ.2 0 0 1 2 (by decide) (by decide)
      have h01_33 := conserved_eq_of_mem_arcList ξ.2 0 1 3 3 (by decide) (by decide)
      have h02_34 := conserved_eq_of_mem_arcList ξ.2 0 2 3 4 (by decide) (by decide)
      simp only [Interaction.configSum_def, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith

/-- `interactionNotIrreqB` is exchangeable (`main.tex:694`). -/
theorem interactionNotIrreqB_isExchangeable : interactionNotIrreqB.IsExchangeable :=
  isExchangeable_of_checkExchangeableIn (k := 3) (by decide)

/-- `interactionNotIrreqB` is separable (`main.tex:694`). -/
theorem interactionNotIrreqB_isSeparable : interactionNotIrreqB.IsSeparable :=
  isSeparable_of_checkSeparableByVec (w := [0, 2, -2, 1, 5]) (by decide)

/-- `interactionNotIrreqB` is not irreducibly quantified, witnessed on `⊤ : SimpleGraph (Fin 3)` by
`![0, 3, 4]` and `![1, 1, 1]` (`main.tex:694-700`). -/
theorem not_interactionNotIrreqB_isIrreduciblyQuantified :
    ¬ interactionNotIrreqB.IsIrreduciblyQuantified :=
  not_irreq_of_closed_right (· == 1) (by decide) ![0, 3, 4] ![1, 1, 1] ⟨0, by decide⟩
    (fun x ↦ by fin_cases x <;> decide) fun ξ ↦ by
      have h00_12 := conserved_eq_of_mem_arcList ξ.2 0 0 1 2 (by decide) (by decide)
      have h01_33 := conserved_eq_of_mem_arcList ξ.2 0 1 3 3 (by decide) (by decide)
      have h13_24 := conserved_eq_of_mem_arcList ξ.2 1 3 2 4 (by decide) (by decide)
      simp only [Interaction.configSum_def, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith

/-- `interactionNotIrreqC` is exchangeable (`main.tex:694`). -/
theorem interactionNotIrreqC_isExchangeable : interactionNotIrreqC.IsExchangeable :=
  isExchangeable_of_checkExchangeableIn (k := 2) (by decide)

/-- `interactionNotIrreqC` is separable (`main.tex:694`). -/
theorem interactionNotIrreqC_isSeparable : interactionNotIrreqC.IsSeparable :=
  isSeparable_of_checkSeparableByVec (w := [0, 2, -2, 1, -5]) (by decide)

/-- `interactionNotIrreqC` is not irreducibly quantified, witnessed on `⊤ : SimpleGraph (Fin 3)` by
`![0, 2, 3]` and `![1, 1, 4]` (`main.tex:694-701`). -/
theorem not_interactionNotIrreqC_isIrreduciblyQuantified :
    ¬ interactionNotIrreqC.IsIrreduciblyQuantified :=
  not_irreq_of_closed_right (fun s ↦ s == 1 || s == 4) (by decide) ![0, 2, 3] ![1, 1, 4]
    ⟨0, by decide⟩ (fun x ↦ by fin_cases x <;> decide) fun ξ ↦ by
      have h00_12 := conserved_eq_of_mem_arcList ξ.2 0 0 1 2 (by decide) (by decide)
      have h01_33 := conserved_eq_of_mem_arcList ξ.2 0 1 3 3 (by decide) (by decide)
      have h22_34 := conserved_eq_of_mem_arcList ξ.2 2 2 3 4 (by decide) (by decide)
      simp only [Interaction.configSum_def, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith

/-! ### 6. Remark 4.3: Classification for `|S| ≤ 3` and `|S| = 4` Counterexample
(`main.tex:706-709`) -/

private lemma toWCC_eq_of_fin_le_three {n : ℕ} (hn : n ≤ 3) (I : Interaction (Fin n))
    (hex : I.IsExchangeable) (hsep : I.IsSeparable) {X : Type*} [Fintype X] (G : SimpleGraph X)
    (hG : G.Connected) (η η' : X → Fin n)
    (hsum : ∀ ξ : I.mapPhi, Interaction.configSum (ξ : Fin n → ℝ) η =
      Interaction.configSum (ξ : Fin n → ℝ) η') :
    (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' := by
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · exact Fin.elim0 (η hG.nonempty.some)
  · rw [show η = η' from funext fun x ↦ Subsingleton.elim (η x) (η' x)]
  · have hnot_all : ¬ ∀ ξ : I.mapPhi, (ξ : Fin 2 → ℝ) 0 = (ξ : Fin 2 → ℝ) 1 :=
      fun hall ↦ absurd (I.isSeparable_iff.mp hsep 0 1 hall) (by decide)
    push Not at hnot_all; obtain ⟨ξ₀, h01⟩ := hnot_all
    have htop : I.mapPhi = ⊤ := by
      rw [eq_top_iff]; intro f _
      let a : ℝ := (f 1 - f 0) / ((ξ₀ : Fin 2 → ℝ) 1 - (ξ₀ : Fin 2 → ℝ) 0)
      let b : ℝ := f 0 - a * (ξ₀ : Fin 2 → ℝ) 0
      have hfeq : f = a • (ξ₀ : Fin 2 → ℝ) + Function.const (Fin 2) b := by
        ext s; fin_cases s
        · simp [b]
        · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply,
            a, b]
          have hne : (ξ₀ : Fin 2 → ℝ) 1 - (ξ₀ : Fin 2 → ℝ) 0 ≠ 0 := sub_ne_zero.mpr h01.symm
          field_simp [hne]; ring
      rw [hfeq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a ξ₀.2) (I.isConserved_const b)
    exact (I.configDigraph_toWCC_eq_iff G).mpr
      (reachable_of_count_eq hex hG (count_eq_of_mapPhi_eq_top htop hsum))
  · by_cases hall_swap : ∀ u v : Fin 3 × Fin 3, I.phi.Adj u v → v = u.swap
    · have htop : I.mapPhi = ⊤ := by
        rw [eq_top_iff]; intro f _
        rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
        intro a b c d hadj
        rcases Prod.mk.inj (hall_swap (a, b) (c, d) hadj) with ⟨rfl, rfl⟩; ring
      exact (I.configDigraph_toWCC_eq_iff G).mpr
        (reachable_of_count_eq hex hG (count_eq_of_mapPhi_eq_top htop hsum))
    · push Not at hall_swap
      obtain ⟨⟨a, b⟩, ⟨c, d⟩, hadj, hnswap⟩ := hall_swap
      have hne_uv : (a, b) ≠ (c, d) := I.ne_of_adj hadj
      have sep (u v : Fin 3) (h : ∀ ξ : I.mapPhi, (ξ : Fin 3 → ℝ) u = (ξ : Fin 3 → ℝ) v) : u = v :=
        I.isSeparable_iff.mp hsep u v h
      have hac : a ≠ c := fun h ↦ hne_uv (Prod.ext h (sep b d fun ξ ↦ by
        have := h ▸ ξ.2 a b c d hadj; linarith))
      have had : a ≠ d := fun h ↦ hnswap (Prod.ext (sep b c fun ξ ↦ by
        have := h ▸ ξ.2 a b c d hadj; linarith).symm h.symm)
      have hbc : b ≠ c := fun h ↦ hnswap (Prod.ext h.symm (sep a d fun ξ ↦ by
        have := h ▸ ξ.2 a b c d hadj; linarith).symm)
      have hbd : b ≠ d := fun h ↦ hne_uv (Prod.ext (sep a c fun ξ ↦ by
        have := h ▸ ξ.2 a b c d hadj; linarith) h)
      have hnot_both : ¬ (a = b ∧ c = d) := fun ⟨hab, hcd⟩ ↦ by
        subst hab; subst hcd
        exact hac (sep a c fun ξ ↦ by have := ξ.2 a a c c hadj; linarith)
      have htriple : ∃ p m q : Fin 3, p ≠ m ∧ p ≠ q ∧ m ≠ q ∧ I.phi.Adj (p, q) (m, m) := by
        rcases eq_or_ne c d with rfl | hcd
        · exact ⟨a, c, b, hac, fun hab ↦ hnot_both ⟨hab, rfl⟩, hbc.symm, hadj⟩
        · have hab : a = b := by
            simp only [ne_eq, Fin.ext_iff] at hac had hbc hbd hcd ⊢; omega
          subst hab
          exact ⟨c, a, d, hac.symm, hcd, had, I.symm hadj⟩
      obtain ⟨p, m, q, hpm, hpq, hmq, hadj_pmq⟩ := htriple
      let f : Fin 3 → Fin 3 := ![p, m, q]
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        all_goals
          first
          | rfl
          | (dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
             exfalso
             first | exact hpm hij | exact hpq hij | exact hmq hij
                   | exact hpm hij.symm | exact hpq hij.symm | exact hmq hij.symm)
      let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      let K := I.congr e.symm
      have hK_ex : K.IsExchangeable := (I.congr_isExchangeable_iff e.symm).mpr hex
      have hK_sep : K.IsSeparable := (I.congr_isSeparable_iff e.symm).mpr hsep
      have hK_adj : K.phi.Adj (0, 2) (1, 1) := by
        simpa [K, Interaction.congr_adj, e, f] using hadj_pmq
      have hnot_01 : ¬ ∀ ξ : K.mapPhi, (ξ : Fin 3 → ℝ) 0 = (ξ : Fin 3 → ℝ) 1 :=
        fun hall ↦ absurd (K.isSeparable_iff.mp hK_sep 0 1 hall) (by decide)
      push Not at hnot_01; obtain ⟨ξ₀, h01⟩ := hnot_01
      have hK_nat : (fun s : Fin 3 ↦ ((s : ℕ) : ℝ)) ∈ K.mapPhi := by
        have heq02 := ξ₀.2 0 2 1 1 hK_adj
        let c : ℝ := ((ξ₀ : Fin 3 → ℝ) 1 - (ξ₀ : Fin 3 → ℝ) 0)⁻¹
        have hlin : (fun s : Fin 3 ↦ ((s : ℕ) : ℝ)) =
            c • ((ξ₀ : Fin 3 → ℝ) - Function.const (Fin 3) ((ξ₀ : Fin 3 → ℝ) 0)) := by
          have hne : (ξ₀ : Fin 3 → ℝ) 1 - (ξ₀ : Fin 3 → ℝ) 0 ≠ 0 := sub_ne_zero.mpr h01.symm
          ext s; fin_cases s
          · simp [c]
          · simp only [Fin.mk_one, Nat.cast_one, Pi.smul_apply, Pi.sub_apply, Function.const_apply,
              smul_eq_mul, c]; field_simp [hne]
          · simp only [Fin.reduceFinMk, Nat.cast_ofNat, Pi.smul_apply, Pi.sub_apply,
              Function.const_apply, smul_eq_mul, c]; field_simp [hne]; linarith
        rw [hlin]
        exact Submodule.smul_mem _ c (Submodule.sub_mem _ ξ₀.2 (K.isConserved_const _))
      have hsumK : ∀ ξ : K.mapPhi, Interaction.configSum (ξ : Fin 3 → ℝ) (e.symm ∘ η) =
          Interaction.configSum (ξ : Fin 3 → ℝ) (e.symm ∘ η') := fun ξ ↦
        hsum ⟨fun s ↦ (ξ : Fin 3 → ℝ) (e.symm s), fun u₁ u₂ v₁ v₂ huv ↦
          ξ.2 _ _ _ _ (by simpa [K, Interaction.congr_adj] using huv)⟩
      have hwccK := fin3_toWCC_eq_of_adj02 hK_ex hK_adj hK_nat G hG (e.symm ∘ η) (e.symm ∘ η')
        hsumK
      rw [K.configDigraph_toWCC_eq_iff G] at hwccK
      rw [I.configDigraph_toWCC_eq_iff G]
      have hback : ∀ ζ₁ ζ₂ : X → Fin 3, ReflTransGen (K.configDigraph G).Adj ζ₁ ζ₂ →
          ReflTransGen (I.configDigraph G).Adj (e ∘ ζ₁) (e ∘ ζ₂) := by
        intro ζ₁ ζ₂ hr
        induction hr with
        | refl => exact .refl
        | @tail u v _ huv ih =>
          obtain ⟨x, y, hxy, hadj', hrest⟩ := (K.configDigraph_adj G u v).mp huv
          exact ih.tail ((I.configDigraph_adj G _ _).mpr ⟨x, y, hxy,
            by simpa [K, Interaction.congr_adj] using hadj',
            fun z hzx hzy ↦ congrArg e (hrest z hzx hzy)⟩)
      simpa [Function.comp_def, e.apply_symm_apply] using hback (e.symm ∘ η) (e.symm ∘ η') hwccK

/-- Every exchangeable and separable interaction on `Fin n` with `n ≤ 3` is irreducibly quantified
(`main.tex:706-709`). -/
theorem isIrreduciblyQuantified_of_card_le_three {n : ℕ} (hn : n ≤ 3) (I : Interaction (Fin n))
    (hex : I.IsExchangeable) (hsep : I.IsSeparable) : I.IsIrreduciblyQuantified :=
  fun {_} _ G hG η η' hsum ↦ toWCC_eq_of_fin_le_three hn I hex hsep G hG η η' hsum

/-- Arc list of the four-state Orbit 3 counterexample on `S = Fin 4` (`main.tex:706-709`). -/
def orbit3CounterexampleArcs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 0)), ((0, 2), (2, 0)), ((0, 3), (3, 0)),
   ((1, 2), (2, 1)), ((1, 3), (3, 1)), ((2, 3), (3, 2)),
   ((0, 3), (1, 2)), ((3, 0), (1, 2)), ((0, 3), (2, 1)), ((3, 0), (2, 1)),
   ((1, 3), (2, 2)), ((3, 1), (2, 2))]

/-- Four-state interaction (`Orbit 3`) on `Fin 4` (`main.tex:707`): it is exchangeable and
separable (`ξ s = s`), yet `![0, 2]` and `![1, 1]` lie in distinct components on `K_2`. -/
def orbit3Counterexample : Interaction (Fin 4) := ofArcList 4 orbit3CounterexampleArcs

/-- `orbit3Counterexample` is exchangeable. -/
theorem orbit3Counterexample_isExchangeable : orbit3Counterexample.IsExchangeable :=
  isExchangeable_of_checkExchangeableIn (k := 1) (by decide)

/-- `orbit3Counterexample` is separable. -/
theorem orbit3Counterexample_isSeparable : orbit3Counterexample.IsSeparable :=
  isSeparable_of_checkSeparableByVec (w := [0, 1, 2, 3]) (by decide)

/-- `orbit3Counterexample` is not irreducibly quantified, witnessed on `⊤ : SimpleGraph (Fin 2)` by
`![0, 2]` and `![1, 1]` (`main.tex:706-709`). -/
theorem not_orbit3Counterexample_isIrreduciblyQuantified :
    ¬ orbit3Counterexample.IsIrreduciblyQuantified :=
  not_irreq_of_closed_right (· == 1) (by decide) ![0, 2] ![1, 1] ⟨0, by decide⟩
    (fun x ↦ by fin_cases x <;> decide) fun ξ ↦ by
      have h03_12 := conserved_eq_of_mem_arcList ξ.2 0 3 1 2 (by decide) (by decide)
      have h13_22 := conserved_eq_of_mem_arcList ξ.2 1 3 2 2 (by decide) (by decide)
      simp only [Interaction.configSum_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith

end Papers.arxiv_2410_11292
