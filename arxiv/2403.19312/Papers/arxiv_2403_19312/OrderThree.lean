module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19312.Defs
public import PaperLib.Combinatorics.Digraph.AntiTraceable

import PaperLib.Combinatorics.Digraph.Grunbaum
import Mathlib.Tactic.FinCases

/-!
# Characterization of $3$-Anti-Traceable Oriented Graphs and Proof that $f(3) = 3$

This module characterizes $3$-anti-traceable oriented graphs and establishes `f(3) = 3` from
Subsection 2.1 of Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and
Yacong Zhou, *On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`).

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isTrans_of_isKAntiTraceable_three`
- `common_out_or_in_of_nonadj_of_isKAntiTraceable_three`
- `isExtendedTransitiveTournamentOfCardLe_two_of_isKAntiTraceable_three`
- `isKAntiTraceable_three_iff_card_and_extendedTransitiveTournament`
- `isKAntiTraceable_three_iff_extendedTransitiveTournament_of_three_le`
- `not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one`
- `isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four`
- `hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even`
- `containsAntiDirectedCycle_sub_one_and_isAntiTraceable_of_isKAntiTraceable_three_of_odd`
- `antiTraceableThreshold_three`

## Source correspondence

- `main.tex:116–127` (`Claim cl:1`, `Claim cl:2`): `isTrans_of_isKAntiTraceable_three`,
  `common_out_or_in_of_nonadj_of_isKAntiTraceable_three`.
- `main.tex:110–133` (`Theorem prop:1`):
  `isKAntiTraceable_three_iff_card_and_extendedTransitiveTournament`,
  `isKAntiTraceable_three_iff_extendedTransitiveTournament_of_three_le`,
  `not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one`.
- `main.tex:136–141` (`Observation obs:order4`):
  `isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four`.
- `main.tex:160–169` (unlabelled theorem for `|V(D)| ≥ 5` and `f(3) = 3`):
  `hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even`,
  `containsAntiDirectedCycle_sub_one_and_isAntiTraceable_of_isKAntiTraceable_three_of_odd`,
  `antiTraceableThreshold_three`.

## Formalization Notes

- `main.tex:110–112` (`Theorem prop:1`): omits `|V(D)| ≥ 3`, whereas `k`-anti-traceability
  (`main.tex:77`) requires `|V(D)| ≥ k`; witnessed on `Fin 1` by
  `not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one`.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Transitivity and Common Neighbors -/

private lemma triple_anti_path_cases {V : Type*} [Fintype V] {D : Digraph V}
    (h3 : D.IsKAntiTraceable 3) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z) ∨
    (D.Adj y x ∧ D.Adj z x) ∨ (D.Adj x y ∧ D.Adj x z) ∨
    (D.Adj x z ∧ D.Adj y z) ∨ (D.Adj z x ∧ D.Adj z y) := by
  classical
  let S : Finset V := {x, y, z}
  have hS : #S = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  obtain ⟨P, hP, hlen⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h3.2 S hS)
  have hlen3 : P.length = 3 := hlen.trans ((Fintype.card_coe S).trans hS)
  rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | d⟩⟩⟩ <;> simp at hlen3
  have hnd := hP.nodup
  have hab : a.1 ≠ b.1 := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [Subtype.ext h])
  have hbc : b.1 ≠ c.1 := fun h ↦
    (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [Subtype.ext h])
  have hac : a.1 ≠ c.1 := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [Subtype.ext h])
  have hmem : ∀ w : (S : Set V), w.1 = x ∨ w.1 = y ∨ w.1 = z := fun w ↦ by simpa [S] using w.2
  obtain ⟨dir, hdir⟩ := hP.2.2
  have hmid : (D.Adj a.1 b.1 ∧ D.Adj c.1 b.1) ∨ (D.Adj b.1 a.1 ∧ D.Adj b.1 c.1) := by
    cases dir
    · simp only [isAlternatingDirs_cons_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        induce_adj, isAlternatingDirs_singleton, and_true] at hdir; exact .inr hdir
    · simp only [isAlternatingDirs_cons_cons, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        induce_adj, isAlternatingDirs_singleton, and_true] at hdir; exact .inl hdir
  rcases hmem a with ha | ha | ha <;> rcases hmem b with hb | hb | hb <;>
    rcases hmem c with hc | hc | hc
  all_goals first | exact (hab (ha.trans hb.symm)).elim | exact (hbc (hb.trans hc.symm)).elim |
    exact (hac (ha.trans hc.symm)).elim | rw [ha, hb, hc] at hmid; tauto

/-- Every `3`-anti-traceable oriented graph is transitive. -/
theorem isTrans_of_isKAntiTraceable_three {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3) : IsTrans V D.Adj := by
  refine ⟨fun v₁ v₂ v₃ h12 h23 ↦ ?_⟩
  by_contra h13_no
  rcases triple_anti_path_cases h3 (hO.isLoopless.ne_of_adj h12)
    (fun heq ↦ hO.not_adj_symm h12 (heq ▸ h23)) (hO.isLoopless.ne_of_adj h23) with
    ⟨_, h32⟩ | ⟨h21, _⟩ | ⟨h21, _⟩ | ⟨_, h13⟩ | ⟨h13, _⟩ | ⟨_, h32⟩ <;>
    first | exact hO.not_adj_symm h23 h32 | exact hO.not_adj_symm h12 h21 | exact h13_no h13

/-- In a `3`-anti-traceable oriented graph, every vertex distinct from two non-adjacent vertices
`u` and `v` is either a common out-neighbor or a common in-neighbor of `u` and `v`. -/
theorem common_out_or_in_of_nonadj_of_isKAntiTraceable_three {V : Type*} [Fintype V]
    {D : Digraph V} (h3 : D.IsKAntiTraceable 3) {u v w : V}
    (huv : u ≠ v) (huv_no : ¬ D.Adj u v) (hvu_no : ¬ D.Adj v u)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (D.Adj u w ∧ D.Adj v w) ∨ (D.Adj w u ∧ D.Adj w v) := by
  rcases triple_anti_path_cases h3 huv hwu.symm hwv.symm with
    ⟨huv', _⟩ | ⟨hvu, _⟩ | ⟨hvu, _⟩ | ⟨huv', _⟩ | ⟨huw, hvw⟩ | ⟨hwu', hwv'⟩ <;>
    first | exact (huv_no huv').elim | exact (hvu_no hvu).elim |
      exact .inl ⟨huw, hvw⟩ | exact .inr ⟨hwu', hwv'⟩

/-! ### Section 2: Structural Characterization of $3$-Anti-Traceable Oriented Graphs -/

private lemma sigma_fin_ext {t : ℕ} {f : Fin t → ℕ} {i j : Fin t}
    {x : Fin (f i)} {y : Fin (f j)} (hij : i = j) (hxy : x.val = y.val) :
    (⟨i, x⟩ : Σ k : Fin t, Fin (f k)) = ⟨j, y⟩ := by
  subst hij; exact congrArg (Sigma.mk _) (Fin.ext hxy)

private lemma isAcyclic_of_isOriented_of_isTrans {V : Type*} {D : Digraph V}
    (hO : D.IsOriented) (htrans : IsTrans V D.Adj) : D.IsAcyclic := fun v hv ↦ by
  have hadj : ∀ {x y : V}, Relation.TransGen D.Adj x y → D.Adj x y := fun hxy ↦ by
    induction hxy with | single h => exact h | tail _ h ih => exact htrans.trans _ _ _ ih h
  exact hO.isLoopless.not_adj_self v (hadj hv)

private lemma iso_compose_ofLinearOrder {V : Type*} {D : Digraph V} {cap : ℕ}
    (h : D.IsExtendedTransitiveTournamentOfCardLe cap) :
    ∃ (t : ℕ) (_ : 0 < t) (parts : Fin t → ℕ),
      (∀ i : Fin t, 1 ≤ parts i ∧ parts i ≤ cap) ∧
      Nonempty (D.Iso ((ofLinearOrder (inferInstance : LinearOrder (Fin t))).compose
        fun i ↦ (⊥ : Digraph (Fin (parts i))))) := by
  rcases h with ⟨t, ht, T, parts, hT, hTtrans, hparts, ⟨φ⟩⟩
  obtain ⟨e₀, he₀⟩ := isAcyclic_iff_exists_equiv_fin.mp
    (isAcyclic_of_isOriented_of_isTrans hT.isOriented hTtrans)
  let e : Fin t ≃ Fin t := e₀.trans (finCongr (Fintype.card_fin t))
  have he : ∀ u v : Fin t, T.Adj u v ↔ e u < e v := fun u v ↦ by
    refine ⟨fun huv ↦ he₀ huv, fun hlt ↦ ?_⟩
    by_contra hno
    rcases eq_or_ne u v with rfl | hne
    · exact hlt.ne rfl
    · exact lt_asymm hlt (he₀ ((hT.adj_iff_not_adj hne.symm).mpr hno))
  let parts' : Fin t → ℕ := fun j ↦ parts (e.symm j)
  let ψ : (T.compose fun i ↦ (⊥ : Digraph (Fin (parts i)))).Iso
      ((ofLinearOrder (inferInstance : LinearOrder (Fin t))).compose
        fun j ↦ (⊥ : Digraph (Fin (parts' j)))) :=
    { toFun := fun ⟨i, x⟩ ↦ ⟨e i, x.cast (congrArg parts (e.symm_apply_apply i).symm)⟩
      invFun := fun ⟨j, y⟩ ↦ ⟨e.symm j, y⟩
      left_inv := fun ⟨i, _⟩ ↦ sigma_fin_ext (e.symm_apply_apply i) rfl
      right_inv := fun ⟨j, _⟩ ↦ sigma_fin_ext (e.apply_symm_apply j) rfl
      map_rel_iff' := by
        rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩; simp only [Equiv.coe_fn_mk]
        rcases eq_or_ne i₁ i₂ with rfl | hne
        · simp [compose_adj_same]
        · have hne' : e i₁ ≠ e i₂ := e.injective.ne hne
          rw [compose_adj_of_ne _ _ hne', compose_adj_of_ne _ _ hne, ofLinearOrder_adj,
            ← he i₁ i₂] }
  exact ⟨t, ht, parts', fun j ↦ hparts (e.symm j), ⟨φ.trans ψ⟩⟩

private lemma extend_extendedTransitiveTournament_sink {V : Type*} [DecidableEq V] [Fintype V]
    {D : Digraph V} {cap k : ℕ} (hO : D.IsOriented) (S : Finset V) (hk1 : 1 ≤ k)
    (hkcap : k ≤ cap) (e : (S : Set V) ≃ Fin k) (hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ D.Adj x y)
    (hS_dom : ∀ y ∉ S, ∀ x ∈ S, D.Adj y x)
    (hsub : (D.induce ((univ \ S : Finset V) : Set V)).IsExtendedTransitiveTournamentOfCardLe
      cap) : D.IsExtendedTransitiveTournamentOfCardLe cap := by
  classical
  obtain ⟨t, _, parts, hparts, ⟨φ⟩⟩ := iso_compose_ofLinearOrder hsub
  let parts' : Fin (t + 1) → ℕ := fun i ↦ if hi : i.val < t then parts ⟨i.val, hi⟩ else k
  have hpcast : ∀ i : Fin t, parts' i.castSucc = parts i := fun i ↦ by simp [parts', i.isLt]
  have hplast : parts' (Fin.last t) = k := by simp [parts']
  let T' := ofLinearOrder (inferInstance : LinearOrder (Fin (t + 1)))
  let C := ((univ \ S : Finset V) : Set V)
  have hC : ∀ v : V, v ∈ C ↔ v ∉ S := fun v ↦ by simp [C]
  let toFun : V → Σ i : Fin (t + 1), Fin (parts' i) := fun v ↦
    if hv : v ∈ S then ⟨Fin.last t, (e ⟨v, hv⟩).cast hplast.symm⟩
    else let p := φ ⟨v, (hC v).mpr hv⟩; ⟨p.1.castSucc, p.2.cast (hpcast p.1).symm⟩
  let invFun : (Σ i : Fin (t + 1), Fin (parts' i)) → V := fun ⟨i, x⟩ ↦
    if hi : i.val < t then (φ.symm ⟨⟨i.val, hi⟩, x.cast (by simp [parts', hi])⟩).1
    else (e.symm (x.cast (by simp [parts', hi]))).1
  refine ⟨t + 1, Nat.succ_pos t, T', parts', isTournament_ofLinearOrder _,
    isTrans_ofLinearOrder _, fun i ↦ ?_, ⟨{
      toFun := toFun, invFun := invFun
      left_inv := fun v ↦ by
        dsimp only [toFun]; by_cases hv : v ∈ S
        · rw [dite_eq_left_of_eq_true (eq_true hv)]; dsimp only [invFun]
          rw [dite_eq_right_of_eq_false (by simp), Fin.cast_cast, Fin.cast_eq_self,
            e.symm_apply_apply]
        · rw [dite_eq_right_of_eq_false (eq_false hv)]; dsimp only [invFun]
          let p := φ ⟨v, (hC v).mpr hv⟩
          have hlt : p.1.castSucc.val < t := by simp [p.1.isLt]
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          have heq : (⟨⟨p.1.castSucc.val, hlt⟩, Fin.cast (by simp [parts'])
              (p.2.cast (hpcast p.1).symm)⟩ : Σ i : Fin t, Fin (parts i)) = p :=
            sigma_fin_ext (Fin.ext rfl) rfl
          rw [heq, φ.symm_apply_apply]
      right_inv := by
        rintro ⟨i, x⟩; dsimp only [invFun]
        by_cases hi : i.val < t
        · rw [dite_eq_left_of_eq_true (eq_true hi)]
          let y := φ.symm ⟨⟨i.val, hi⟩, x.cast (by simp [parts', hi])⟩
          have hy : y.1 ∉ S := (hC y.1).mp y.2
          dsimp only [toFun]; rw [dite_eq_right_of_eq_false (eq_false hy)]
          have hy'' : (⟨y.1, (hC y.1).mpr hy⟩ : C) = y := rfl
          rw [hy'', φ.apply_symm_apply]; exact sigma_fin_ext (Fin.ext rfl) rfl
        · rw [dite_eq_right_of_eq_false (eq_false hi)]
          let y := e.symm (x.cast (by simp [parts', hi]))
          have hy : y.1 ∈ S := y.2
          dsimp only [toFun]; rw [dite_eq_left_of_eq_true (eq_true hy)]
          have hy'' : (⟨y.1, hy⟩ : (S : Set V)) = y := rfl
          rw [hy'', e.apply_symm_apply]; exact sigma_fin_ext (Fin.ext (by simp; omega)) rfl
      map_rel_iff' := by
        intro u v; change (T'.compose _).Adj (toFun u) (toFun v) ↔ D.Adj u v; dsimp only [toFun]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
          simp [compose_adj_same, hS_indep u hu v hv]
        · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv),
            compose_adj_of_ne _ _ (Fin.castSucc_lt_last _).ne', ofLinearOrder_adj]
          exact iff_of_false (Fin.castSucc_lt_last _).not_gt
            fun h ↦ hO.not_adj_symm (hS_dom v hv u hu) h
        · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv),
            compose_adj_of_ne _ _ (Fin.castSucc_lt_last _).ne, ofLinearOrder_adj]
          exact iff_of_true (Fin.castSucc_lt_last _) (hS_dom u hu v hv)
        · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
          have hadjC : D.Adj u v ↔ (D.induce C).Adj ⟨u, (hC u).mpr hu⟩ ⟨v, (hC v).mpr hv⟩ :=
            (induce_adj (D := D) (S := C) (v := ⟨u, (hC u).mpr hu⟩) (w := ⟨v, (hC v).mpr hv⟩)).symm
          rw [hadjC, ← φ.map_rel_iff]
          rcases φ ⟨u, (hC u).mpr hu⟩ with ⟨i, x⟩
          rcases φ ⟨v, (hC v).mpr hv⟩ with ⟨j, y⟩
          rcases eq_or_ne i j with rfl | hne
          · simp [compose_adj_same]
          · rw [compose_adj_of_ne _ _ ((Fin.castSucc_injective t).ne hne),
              compose_adj_of_ne _ _ hne, ofLinearOrder_adj, ofLinearOrder_adj,
              Fin.castSucc_lt_castSucc_iff] }⟩⟩
  dsimp only [parts']; split_ifs with hi
  · exact hparts ⟨i.val, hi⟩
  · exact ⟨hk1, hkcap⟩

private lemma isExtendedTransitiveTournamentOfCardLe_of_indep {V : Type*} [Fintype V]
    {D : Digraph V} {cap : ℕ} (h1 : 1 ≤ Fintype.card V) (hcap : Fintype.card V ≤ cap)
    (hind : ∀ x y : V, ¬ D.Adj x y) : D.IsExtendedTransitiveTournamentOfCardLe cap := by
  let e := Fintype.equivFin V
  refine ⟨1, Nat.one_pos, ⊥, fun _ ↦ Fintype.card V, ?_, ⟨fun _ _ _ h _ ↦ h⟩,
    fun _ ↦ ⟨h1, hcap⟩, ⟨{
      toFun := fun v ↦ ⟨0, e v⟩, invFun := fun p ↦ e.symm p.2
      left_inv := fun v ↦ e.symm_apply_apply v, right_inv := fun ⟨i, _⟩ ↦ by fin_cases i; simp
      map_rel_iff' := by intro u v; simp [hind u v] }⟩⟩
  rw [isTournament_iff_isLoopless_and_forall_ne]
  exact ⟨isLoopless_bot, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

private lemma isExtendedTransitiveTournamentOfCardLe_two_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {D : Digraph V},
      Fintype.card V = n → 1 ≤ Fintype.card V → D.IsOriented → IsTrans V D.Adj →
      (∀ {u v w : V}, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u → w ≠ u → w ≠ v →
        (D.Adj u w ∧ D.Adj v w) ∨ (D.Adj w u ∧ D.Adj w v)) →
      D.IsExtendedTransitiveTournamentOfCardLe 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ D hcard hne hO htrans hclaim2
    by_cases hn1 : n = 1
    · exact isExtendedTransitiveTournamentOfCardLe_of_indep (by omega) (by omega) fun x y ↦ by
        have hxy : x = y := Fintype.card_le_one_iff.mp (by omega) x y
        subst hxy; exact hO.isLoopless.not_adj_self x
    · have hacyc : D.IsAcyclic := isAcyclic_of_isOriented_of_isTrans hO htrans
      obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hacyc
      let vn : V := σ.symm ⟨n - 1, by omega⟩
      have hvn_val : (σ vn).val = n - 1 := by simp [vn]
      have hrec : ∀ S : Finset V, 1 ≤ #S → #S < n →
          (D.induce ((univ \ S : Finset V) : Set V)).IsExtendedTransitiveTournamentOfCardLe 2 :=
          fun S hS1 hSn ↦ by
        have hcardS : Fintype.card ((univ \ S : Finset V) : Set V) = n - #S := by simp [hcard]
        exact ih (n - #S) (by omega) hcardS (by rw [hcardS]; omega) (hO.induce _)
            ⟨fun a b c hab hbc ↦ induce_adj.mpr
              (htrans.trans a.1 b.1 c.1 (induce_adj.mp hab) (induce_adj.mp hbc))⟩
            (fun {u v w} huv h1 h2 hwu hwv ↦ by
              simpa [induce_adj] using hclaim2 (fun h ↦ huv (Subtype.ext h))
                (fun h ↦ h1 (induce_adj.mpr h)) (fun h ↦ h2 (induce_adj.mpr h))
                (fun h ↦ hwu (Subtype.ext h)) (fun h ↦ hwv (Subtype.ext h)))
      by_cases hall_in : ∀ x : V, x ≠ vn → D.Adj x vn
      · let e : (({vn} : Finset V) : Set V) ≃ Fin 1 :=
          { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨vn, by simp⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (mem_singleton.mp (mem_coe.mp hx)).symm
            right_inv := fun i ↦ by fin_cases i; rfl }
        exact extend_extendedTransitiveTournament_sink hO {vn} (k := 1) le_rfl (by decide) e
          (fun x hx y hy ↦ by
            rw [mem_singleton.mp hx, mem_singleton.mp hy]; exact hO.isLoopless.not_adj_self vn)
          (fun y hy x hx ↦ by rw [mem_singleton.mp hx]; exact hall_in y (by simpa using hy))
          (hrec {vn} (by simp) (by simp; omega))
      · push Not at hall_in
        obtain ⟨vs, hvs_ne, hvs_no⟩ := hall_in
        have hvn_vs_no : ¬ D.Adj vn vs := fun hadj ↦ by
          have hlt := Fin.lt_def.mp (hσ hadj)
          have hvs_lt : (σ vs).val < n := (σ vs).isLt.trans_eq hcard
          have hne_val : (σ vs).val ≠ (σ vn).val := fun h ↦ hvs_ne (σ.injective (Fin.ext h))
          rw [hvn_val] at hlt hne_val; omega
        let vn1 : V := σ.symm ⟨n - 2, by omega⟩
        have hvn1_val : (σ vn1).val = n - 2 := by simp [vn1]
        have hne_last : vn1 ≠ vn := fun h ↦ by have := congrArg (fun x ↦ (σ x).val) h; omega
        have hvs_eq : vs = vn1 := by
          by_contra hvs_ne1
          have hlt_vs : (σ vs).val < n - 2 := by
            have := (σ vs).isLt.trans_eq hcard
            have : (σ vs).val ≠ n - 1 :=
              fun h ↦ hvs_ne (σ.injective (Fin.ext (by rw [h, hvn_val])))
            have : (σ vs).val ≠ n - 2 :=
              fun h ↦ hvs_ne1 (σ.injective (Fin.ext (by rw [h, hvn1_val])))
            omega
          rcases hclaim2 hvs_ne hvs_no hvn_vs_no (Ne.symm hvs_ne1) hne_last with
            ⟨_, hvn_vn1⟩ | ⟨hvn1_vs, _⟩ <;> [have := Fin.lt_def.mp (hσ hvn_vn1);
              have := Fin.lt_def.mp (hσ hvn1_vs)] <;> omega
        subst hvs_eq
        by_cases hn2 : n = 2
        · refine isExtendedTransitiveTournamentOfCardLe_of_indep (by omega) (by omega)
            fun x y ↦ ?_
          have htwo : ∀ z : V, z = vn1 ∨ z = vn := fun z ↦ by
            have hz1 : (σ z).val < 2 := (σ z).isLt.trans_eq (hcard.trans hn2)
            rcases show (σ z).val = 0 ∨ (σ z).val = 1 by omega with h0 | h1
            · left; exact σ.injective (Fin.ext (by omega))
            · right; exact σ.injective (Fin.ext (by rw [h1, hvn_val, hn2]))
          rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
            first | exact hO.isLoopless.not_adj_self _ | exact hvs_no | exact hvn_vs_no
        · have hS_dom : ∀ y : V, y ∉ ({vn1, vn} : Finset V) → D.Adj y vn1 ∧ D.Adj y vn := by
            intro y hy; simp only [mem_insert, mem_singleton, not_or] at hy
            have hlt_y : (σ y).val < n - 2 := by
              have := (σ y).isLt.trans_eq hcard
              have : (σ y).val ≠ n - 2 :=
                fun h ↦ hy.1 (σ.injective (Fin.ext (by rw [h, hvn1_val])))
              have : (σ y).val ≠ n - 1 :=
                fun h ↦ hy.2 (σ.injective (Fin.ext (by rw [h, hvn_val])))
              omega
            rcases hclaim2 hne_last hvs_no hvn_vs_no hy.1 hy.2 with ⟨hys, _⟩ | hok
            · exfalso; have := Fin.lt_def.mp (hσ hys); omega
            · exact hok
          let S : Finset V := {vn1, vn}
          have hS_card : #S = 2 := card_pair hne_last
          let e : (S : Set V) ≃ Fin 2 :=
            { toFun := fun ⟨x, _⟩ ↦ if x = vn1 then 0 else 1
              invFun := fun i ↦ if i = 0 then ⟨vn1, by simp [S]⟩ else ⟨vn, by simp [S]⟩
              left_inv := fun ⟨x, hx⟩ ↦ by
                simp only [S, mem_coe, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp [hne_last.symm]
              right_inv := fun i ↦ by fin_cases i <;> simp [hne_last.symm] }
          exact extend_extendedTransitiveTournament_sink hO S (k := 2) (by decide) le_rfl e
            (fun x hx y hy ↦ by
              simp only [S, mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
                first | exact hO.isLoopless.not_adj_self _ | exact hvs_no | exact hvn_vs_no)
            (fun y hy x hx ↦ by
              simp only [S, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact (hS_dom y hy).1; exact (hS_dom y hy).2])
            (hrec S (by omega) (by omega))

/-- Every `3`-anti-traceable oriented graph is an extended transitive tournament with parts of
size at most `2`. -/
theorem isExtendedTransitiveTournamentOfCardLe_two_of_isKAntiTraceable_three {V : Type*}
    [Fintype V] {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3) :
    D.IsExtendedTransitiveTournamentOfCardLe 2 :=
  isExtendedTransitiveTournamentOfCardLe_two_aux (Fintype.card V) rfl (by have := h3.1; omega) hO
    (isTrans_of_isKAntiTraceable_three hO h3)
    (fun {_ _ _} ↦ common_out_or_in_of_nonadj_of_isKAntiTraceable_three h3)

private lemma isKAntiTraceable_three_of_extendedTransitiveTournament {V : Type*} [Fintype V]
    {D : Digraph V} (hcard : 3 ≤ Fintype.card V)
    (hext : D.IsExtendedTransitiveTournamentOfCardLe 2) : D.IsKAntiTraceable 3 := by
  classical
  obtain ⟨t, _, parts, hparts, ⟨φ⟩⟩ := iso_compose_ofLinearOrder hext
  let E := (ofLinearOrder (inferInstance : LinearOrder (Fin t))).compose
    fun i ↦ (⊥ : Digraph (Fin (parts i)))
  rw [φ.isKAntiTraceable_iff]
  refine ⟨(Fintype.card_congr φ.toEquiv) ▸ hcard, fun S hS ↦ ?_⟩
  rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hS
  let T : Finset (Σ i : Fin t, Fin (parts i)) := {p, q, r}
  let TS : Set (Σ i : Fin t, Fin (parts i)) := (T : Set _)
  have hT3 : Fintype.card TS = 3 := by simp [TS, T, hS]
  have hadj : ∀ {a b : Σ i : Fin t, Fin (parts i)}, a.1 < b.1 → E.Adj a b := fun h ↦ by
    rw [compose_adj_of_ne _ _ h.ne, ofLinearOrder_adj]; exact h
  have step : ∀ {x y z : Σ i : Fin t, Fin (parts i)},
      x ≠ y → x ≠ z → y ≠ z → x.1 ≤ y.1 → y.1 ≤ z.1 → x ∈ TS → y ∈ TS → z ∈ TS →
      ∃ Q : List TS, (E.induce TS).IsAntiDirectedPath Q ∧ Q.length = 3 :=
      fun {x y z} hxy hxz hyz hle1 hle2 hx hy hz ↦ by
    have hnot_all : ¬ (x.1 = y.1 ∧ y.1 = z.1) := by
      rintro ⟨h1, h2⟩
      let i := x.1; let xa : Fin (parts i) := x.2
      let xb : Fin (parts i) := y.2.cast (congrArg parts h1.symm)
      let xc : Fin (parts i) := z.2.cast (congrArg parts (h1.trans h2).symm)
      have h12 : xa ≠ xb := fun h ↦ hxy (sigma_fin_ext h1 (congrArg Fin.val h))
      have h13 : xa ≠ xc := fun h ↦ hxz (sigma_fin_ext (h1.trans h2) (congrArg Fin.val h))
      have h23 : xb ≠ xc := fun h ↦ hyz (sigma_fin_ext h2 (congrArg Fin.val h))
      have hle : #({xa, xb, xc} : Finset (Fin (parts i))) ≤ parts i := by
        simpa using card_le_univ ({xa, xb, xc} : Finset (Fin (parts i)))
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hle
      have := (hparts i).2; omega
    rcases lt_or_eq_of_le hle2 with hyz_lt | hyz_eq
    · exact ⟨[⟨x, hx⟩, ⟨z, hz⟩, ⟨y, hy⟩], ⟨by simp, by simp [hxy, hxz, hyz.symm], true,
        by simp [isAlternatingDirs_cons_cons, induce_adj, hadj (lt_of_le_of_lt hle1 hyz_lt),
          hadj hyz_lt]⟩, rfl⟩
    · have hxy_lt : x.1 < y.1 := lt_of_le_of_ne hle1 fun h ↦ hnot_all ⟨h, hyz_eq⟩
      exact ⟨[⟨y, hy⟩, ⟨x, hx⟩, ⟨z, hz⟩], ⟨by simp, by simp [hxy.symm, hyz, hxz], false,
        by simp [isAlternatingDirs_cons_cons, induce_adj, hadj hxy_lt,
          hadj (hyz_eq ▸ hxy_lt)]⟩, rfl⟩
  rw [hT3]
  have hpT : p ∈ TS := by simp [TS, T]
  have hqT : q ∈ TS := by simp [TS, T]
  have hrT : r ∈ TS := by simp [TS, T]
  rcases le_total p.1 q.1 with hpq1 | hqp1 <;> rcases le_total q.1 r.1 with hqr1 | hrq1 <;>
    rcases le_total p.1 r.1 with hpr1 | hrp1
  · exact step hpq hpr hqr hpq1 hqr1 hpT hqT hrT
  · exact step hpq hpr hqr hpq1 hqr1 hpT hqT hrT
  · exact step hpr hpq hqr.symm hpr1 hrq1 hpT hrT hqT
  · exact step hpr.symm hqr.symm hpq hrp1 hpq1 hrT hpT hqT
  · exact step hpq.symm hqr hpr hqp1 hpr1 hqT hpT hrT
  · exact step hqr hpq.symm hpr.symm hqr1 hrp1 hqT hrT hpT
  · exact step hpq.symm hqr hpr hqp1 hpr1 hqT hpT hrT
  · exact step hqr.symm hpr.symm hpq.symm hrq1 hqp1 hrT hqT hpT

/-- Characterization of `3`-anti-traceable oriented graphs on arbitrary finite vertex types. -/
theorem isKAntiTraceable_three_iff_card_and_extendedTransitiveTournament {V : Type*}
    [Fintype V] {D : Digraph V} (hO : D.IsOriented) :
    D.IsKAntiTraceable 3 ↔
      3 ≤ Fintype.card V ∧ D.IsExtendedTransitiveTournamentOfCardLe 2 :=
  ⟨fun h3 ↦ ⟨h3.1, isExtendedTransitiveTournamentOfCardLe_two_of_isKAntiTraceable_three hO h3⟩,
    fun ⟨hcard, hext⟩ ↦ isKAntiTraceable_three_of_extendedTransitiveTournament hcard hext⟩

/-- Characterization of `3`-anti-traceable oriented graphs of order at least `3`. -/
theorem isKAntiTraceable_three_iff_extendedTransitiveTournament_of_three_le {V : Type*}
    [Fintype V] {D : Digraph V} (hO : D.IsOriented) (hcard : 3 ≤ Fintype.card V) :
    D.IsKAntiTraceable 3 ↔ D.IsExtendedTransitiveTournamentOfCardLe 2 :=
  (isKAntiTraceable_three_iff_card_and_extendedTransitiveTournament hO).trans
    (and_iff_right hcard)

/-- Erratum witness on `Fin 1`: the empty `1`-vertex digraph is an oriented extended transitive
tournament with parts of size at most `2`, yet is not `3`-anti-traceable because `3 ≤ 1` fails. -/
theorem not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one :
    (⊥ : Digraph (Fin 1)).IsOriented ∧
      (⊥ : Digraph (Fin 1)).IsExtendedTransitiveTournamentOfCardLe 2 ∧
      ¬ (⊥ : Digraph (Fin 1)).IsKAntiTraceable 3 := by
  refine ⟨isOriented_bot, ?_, fun h ↦ ?_⟩
  · exact isExtendedTransitiveTournamentOfCardLe_of_indep (by decide) (by decide) fun _ _ ↦ id
  · have h3 := h.1; simp at h3

/-! ### Section 3: Classification of $4$-Vertex $3$-Anti-Traceable Oriented Graphs -/

private lemma containsAntiDirectedCycle_of_isAlternatingDirs {V : Type*} {D : Digraph V}
    {P : List V} (h4 : 4 ≤ P.length) (heven : Even P.length) (hnd : P.Nodup)
    (halt : D.IsAlternatingDirs true P) (hwrap : D.Adj P[0] P[P.length - 1]) :
    D.ContainsAntiDirectedCycle P.length := by
  let m := P.length
  have : NeZero m := ⟨by omega⟩; have : Fact (1 < m) := ⟨by omega⟩
  let v : ZMod m → V := fun i ↦ P[i.val]'(ZMod.val_lt i)
  refine containsAntiDirectedCycle_of_fn h4 heven v
    (fun i j hij ↦ ZMod.val_injective m ((List.Nodup.getElem_inj_iff hnd).mp hij)) fun i ↦ ?_
  have halt' := isAlternatingDirs_iff_forall_getElem.mp halt
  have hi_lt : i.val < m := ZMod.val_lt i
  by_cases hlast : i.val + 1 < m
  · have hsucc : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlast]
    have hstep := halt' i.val hlast
    simp only [v, hsucc]; split_ifs with hp
    · simp only [hp] at hstep; exact hstep
    · have hp1 : i.val % 2 = 1 := by omega
      simp only [hp1, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hstep; exact hstep
  · have him : i.val = m - 1 := by omega
    have hmod : (m - 1) % 2 = 1 := by rcases heven with ⟨r, hr⟩; omega
    have hsucc : (i + 1).val = 0 := by
      have hi_eq : i = ((m - 1 : ℕ) : ZMod m) :=
        ZMod.val_injective m (by rw [him, ZMod.val_natCast_of_lt (by omega)])
      rw [hi_eq, show ((m - 1 : ℕ) : ZMod m) + 1 = ((m : ℕ) : ZMod m) by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)], ZMod.natCast_self, ZMod.val_zero]
    simp only [v, him, hmod, Nat.one_ne_zero, ↓reduceIte, hsucc]; exact hwrap

/-- Every `4`-vertex `3`-anti-traceable oriented graph is anti-traceable, and has a Hamiltonian
anti-directed cycle if and only if it is not isomorphic to `graphT4`. -/
theorem isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four {V : Type*} [Fintype V]
    {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3)
    (h4 : Fintype.card V = 4) :
    D.IsAntiTraceable ∧ (D.HasAntiDirectedHamiltonCycle ↔ IsEmpty (D.Iso graphT4)) := by
  have hext := isExtendedTransitiveTournamentOfCardLe_two_of_isKAntiTraceable_three hO h3
  obtain ⟨t, _, parts, hparts, ⟨φ⟩⟩ := iso_compose_ofLinearOrder hext
  let E := (ofLinearOrder (inferInstance : LinearOrder (Fin t))).compose
    fun i ↦ (⊥ : Digraph (Fin (parts i)))
  have hE_card : Fintype.card (Σ i : Fin t, Fin (parts i)) = 4 :=
    (Fintype.card_congr φ.toEquiv).symm.trans h4
  have hsum : ∑ i : Fin t, parts i = 4 := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hE_card
  have ht_le : t ≤ 4 :=
    (Finset.sum_le_sum fun i _ ↦ (hparts i).1).trans_eq' (by simp) |>.trans hsum.le
  have h4_le_2t : 4 ≤ 2 * t :=
    hsum.symm.le.trans ((Finset.sum_le_sum fun i _ ↦ (hparts i).2).trans_eq (by simp [mul_comm]))
  have hnot_iso : D.HasAntiDirectedHamiltonCycle → IsEmpty (D.Iso graphT4) := fun hcyc ↦
    ⟨fun ψ ↦
      not_hasAntiDirectedHamiltonCycle_graphT4 (ψ.hasAntiDirectedHamiltonCycle_iff.mp hcyc)⟩
  have hres : D.IsAntiTraceable ∧ (IsEmpty (D.Iso graphT4) → D.HasAntiDirectedHamiltonCycle) := by
    have mk : ∀ {a₁ a₂ b₁ b₂ : Σ i : Fin t, Fin (parts i)},
        a₁ ≠ a₂ → b₁ ≠ b₂ → a₁.1.val < b₁.1.val → a₁.1.val < b₂.1.val →
        a₂.1.val < b₁.1.val → a₂.1.val < b₂.1.val →
        D.IsAntiTraceable ∧ (IsEmpty (D.Iso graphT4) → D.HasAntiDirectedHamiltonCycle) :=
        fun {a₁ a₂ b₁ b₂} ha hb h11 h12 h21 h22 ↦ by
      have hadj : ∀ {x y : Σ i : Fin t, Fin (parts i)}, x.1.val < y.1.val → E.Adj x y :=
          fun h ↦ by
        rw [compose_adj_of_ne _ _ (Fin.ne_of_val_ne h.ne), ofLinearOrder_adj]; exact h
      have n11 : a₁ ≠ b₁ := fun h ↦ h11.ne (congrArg (fun p ↦ p.1.val) h)
      have n12 : a₁ ≠ b₂ := fun h ↦ h12.ne (congrArg (fun p ↦ p.1.val) h)
      have n21 : a₂ ≠ b₁ := fun h ↦ h21.ne (congrArg (fun p ↦ p.1.val) h)
      have n22 : a₂ ≠ b₂ := fun h ↦ h22.ne (congrArg (fun p ↦ p.1.val) h)
      have hnd : ([a₁, b₁, a₂, b₂] : List _).Nodup := by
        simp [ha, hb, n11, n12, n21.symm, n22]
      have hcycE : E.HasAntiDirectedHamiltonCycle := by
        rw [hasAntiDirectedHamiltonCycle_iff, hE_card]
        refine containsAntiDirectedCycle_of_isAlternatingDirs (P := [a₁, b₁, a₂, b₂]) (by simp)
          ⟨2, rfl⟩ hnd ?_ (hadj h12)
        simp only [isAlternatingDirs_cons_cons, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          Bool.not_false, isAlternatingDirs_singleton, and_true]
        exact ⟨hadj h11, hadj h21, hadj h22⟩
      have hcycD := φ.hasAntiDirectedHamiltonCycle_iff.mpr hcycE
      exact ⟨hcycD.hasAntiDirectedHamiltonPath, fun _ ↦ hcycD⟩
    rcases show t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl | rfl | rfl
    · have hp01 : parts 0 + parts 1 = 4 := by simpa [Fin.sum_univ_two] using hsum
      have := (hparts 0).2; have := (hparts 1).2
      exact mk (a₁ := ⟨0, ⟨0, by omega⟩⟩) (a₂ := ⟨0, ⟨1, by omega⟩⟩) (b₁ := ⟨1, ⟨0, by omega⟩⟩)
        (b₂ := ⟨1, ⟨1, by omega⟩⟩) (fun h ↦ by cases h) (fun h ↦ by cases h)
        (by simp) (by simp) (by simp) (by simp)
    · have hp012 : parts 0 + parts 1 + parts 2 = 4 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum
      have := hparts 0; have := hparts 1; have := hparts 2
      by_cases h0 : parts 0 = 2
      · exact mk (a₁ := ⟨0, ⟨0, by omega⟩⟩) (a₂ := ⟨0, ⟨1, by omega⟩⟩) (b₁ := ⟨1, ⟨0, by omega⟩⟩)
          (b₂ := ⟨2, ⟨0, by omega⟩⟩) (fun h ↦ by cases h) (fun h ↦ by cases h)
          (by simp) (by simp) (by simp) (by simp)
      · by_cases h2 : parts 2 = 2
        · exact mk (a₁ := ⟨0, ⟨0, by omega⟩⟩) (a₂ := ⟨1, ⟨0, by omega⟩⟩)
            (b₁ := ⟨2, ⟨0, by omega⟩⟩) (b₂ := ⟨2, ⟨1, by omega⟩⟩) (fun h ↦ by cases h)
            (fun h ↦ by cases h) (by simp) (by simp) (by simp) (by simp)
        · have hparts_eq : parts = fun i : Fin 3 ↦ if i = 1 then 2 else 1 := by
            funext i; fin_cases i <;> simp <;> omega
          subst hparts_eq; obtain ⟨ψT4⟩ := iso_compose_graphT4
          have ψ : D.Iso graphT4 := φ.trans ψT4.symm
          exact ⟨ψ.isAntiTraceable_iff.mpr isAntiTraceable_graphT4,
            fun hne ↦ False.elim (hne.false ψ)⟩
    · have hp0123 : parts 0 + parts 1 + parts 2 + parts 3 = 4 := by
        simpa [Fin.sum_univ_four, add_assoc] using hsum
      have := hparts 0; have := hparts 1; have := hparts 2; have := hparts 3
      exact mk (a₁ := ⟨0, ⟨0, by omega⟩⟩) (a₂ := ⟨1, ⟨0, by omega⟩⟩) (b₁ := ⟨2, ⟨0, by omega⟩⟩)
        (b₂ := ⟨3, ⟨0, by omega⟩⟩) (fun h ↦ by cases h) (fun h ↦ by cases h)
        (by simp) (by simp) (by simp) (by simp)
  exact ⟨hres.1, ⟨hnot_iso, hres.2⟩⟩

/-! ### Section 4: Hamiltonian Anti-Directed Cycles and Paths for $|V| \ge 5$, and $f(3) = 3$ -/

private lemma source_adj_sink_of_isKAntiTraceable_three {V : Type*} [Fintype V]
    {D : Digraph V} (h3 : D.IsKAntiTraceable 3) {u v : V}
    (hu : D.IsSource u) (hv : D.IsSink v) : u ≠ v ∧ D.Adj u v := by
  classical
  have hcard : 3 ≤ Fintype.card V := h3.1
  have huv : u ≠ v := by
    intro heq; subst heq
    have h1 : #({u} : Finset V) < #(univ : Finset V) := by rw [card_singleton, card_univ]; omega
    obtain ⟨w, _, hwu⟩ := exists_mem_notMem_of_card_lt_card h1; rw [mem_singleton] at hwu
    have h2 : #({u, w} : Finset V) < #(univ : Finset V) := by
      rw [card_pair (Ne.symm hwu), card_univ]; omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card h2
    simp only [mem_insert, mem_singleton, not_or] at hz
    rcases common_out_or_in_of_nonadj_of_isKAntiTraceable_three h3 (Ne.symm hwu)
      (hv w) (hu w) hz.1 hz.2 with ⟨huz, _⟩ | ⟨hzu, _⟩ <;> [exact hv z huz; exact hu z hzu]
  have h2 : #({u, v} : Finset V) < #(univ : Finset V) := by rw [card_pair huv, card_univ]; omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card h2
  simp only [mem_insert, mem_singleton, not_or] at hw
  refine ⟨huv, ?_⟩; by_contra huv_no
  rcases common_out_or_in_of_nonadj_of_isKAntiTraceable_three h3 huv huv_no (hv u)
    hw.1 hw.2 with ⟨_, hvw⟩ | ⟨hwu, _⟩ <;> [exact hv w hvw; exact hu w hwu]

private lemma adj_sink_of_adj_of_isKAntiTraceable_three {V : Type*} [Fintype V]
    {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3) {v u' v' : V}
    (hv : D.IsSink v) (hadj : D.Adj u' v') (hv' : v' ≠ v) : D.Adj u' v := by
  have hu'v : u' ≠ v := fun h ↦ hv v' (h ▸ hadj)
  by_contra hno
  rcases common_out_or_in_of_nonadj_of_isKAntiTraceable_three h3
    hu'v hno (hv u') (hO.isLoopless.ne_of_adj hadj).symm hv' with
    ⟨_, hvv'⟩ | ⟨hv'u', _⟩ <;> [exact hv v' hvv'; exact hO.not_adj_symm hadj hv'u']

private lemma source_adj_of_adj_of_isKAntiTraceable_three {V : Type*} [Fintype V]
    {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3) {u u' v' : V}
    (hu : D.IsSource u) (hadj : D.Adj u' v') (hu' : u' ≠ u) : D.Adj u v' := by
  have huv' : u ≠ v' := fun h ↦ hu u' (h ▸ hadj)
  by_contra hno
  rcases common_out_or_in_of_nonadj_of_isKAntiTraceable_three h3
    huv' hno (hu v') hu' (hO.isLoopless.ne_of_adj hadj) with
    ⟨_, hv'u'⟩ | ⟨hu'u, _⟩ <;> [exact hO.not_adj_symm hadj hv'u'; exact hu u' hu'u]

private lemma orientedCycle_isAntiDirected_succ {m : ℕ} (hm : 3 ≤ m) {dirs : ZMod m → Bool}
    (had : (orientedCycle m dirs).IsAntiDirected) (i : ZMod m) : dirs (i + 1) = !dirs i := by
  have : NeZero m := ⟨by omega⟩
  by_contra hne_d
  have hdir_eq : dirs i = dirs (i + 1) := by
    cases h1 : dirs i <;> cases h2 : dirs (i + 1) <;> simp_all
  rw [isAntiDirected_iff] at had
  cases hd : dirs i
  · have h12 : (orientedCycle m dirs).Adj (i + 2) (i + 1) := by
      rw [orientedCycle_adj]; refine .inr ⟨by rw [add_assoc]; norm_num, ?_⟩; rw [← hdir_eq, hd]
    exact had (i + 2) (i + 1) i ⟨h12, by rw [orientedCycle_adj]; exact .inr ⟨rfl, hd⟩⟩
  · have h12 : (orientedCycle m dirs).Adj (i + 1) (i + 2) := by
      rw [orientedCycle_adj]; refine .inl ⟨by rw [add_assoc]; norm_num, ?_⟩; rw [← hdir_eq, hd]
    exact had i (i + 1) (i + 2) ⟨by rw [orientedCycle_adj]; exact .inl ⟨rfl, hd⟩, h12⟩

private lemma hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {D : Digraph V},
      Fintype.card V = n → 5 ≤ n → Even n → D.IsOriented → D.IsKAntiTraceable 3 →
      D.HasAntiDirectedHamiltonCycle := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ D hcard h5 heven hO h3
    have h6 : 6 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hacyc : D.IsAcyclic :=
      isAcyclic_of_isOriented_of_isTrans hO (isTrans_of_isKAntiTraceable_three hO h3)
    obtain ⟨u, hu⟩ := hacyc.exists_isSource; obtain ⟨v, hv⟩ := hacyc.exists_isSink
    obtain ⟨huv_ne, huv_adj⟩ := source_adj_sink_of_isKAntiTraceable_three h3 hu hv
    let S : Finset V := (univ.erase u).erase v
    have hS_card : #S = n - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ u), card_univ, hcard]; omega
    have hS_fintype : Fintype.card (S : Set V) = n - 2 := (Fintype.card_coe S).trans hS_card
    have hS_3 : (D.induce (S : Set V)).IsKAntiTraceable 3 := h3.induce S (by omega)
    have hS_O : (D.induce (S : Set V)).IsOriented := hO.induce (S : Set V)
    have hne_uv : ∀ x : (S : Set V), x.1 ≠ u ∧ x.1 ≠ v := fun x ↦ by
      have hx := mem_coe.mp x.2; simp only [S, mem_erase, mem_univ, and_true] at hx
      exact ⟨hx.2, hx.1⟩
    by_cases hn6 : n = 6
    · have hS4 : Fintype.card (S : Set V) = 4 := by omega
      obtain ⟨P₀, hP₀, hP₀len⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp
        (isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four hS_O hS_3 hS4).1
      have hP₀_len4 : P₀.length = 4 := hP₀len.trans hS4
      obtain ⟨b, hb⟩ := hP₀.2.2
      obtain ⟨P, hP_alt, hP_nodup, hP_len⟩ : ∃ P : List (S : Set V),
          (D.induce (S : Set V)).IsAlternatingDirs true P ∧ P.Nodup ∧ P.length = 4 := by
        cases b
        · exact ⟨P₀.reverse, by simpa [hP₀_len4] using hb.reverse_list,
            List.nodup_reverse.mpr hP₀.nodup, by simpa using hP₀_len4⟩
        · exact ⟨P₀, hb, hP₀.nodup, hP₀_len4⟩
      rcases P with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | x₅⟩⟩⟩⟩ <;> simp at hP_len
      simp only [isAlternatingDirs_cons_cons, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        Bool.not_false, induce_adj, isAlternatingDirs_singleton, and_true] at hP_alt
      rcases hP_alt with ⟨h12, h32, h34⟩
      have hnd_list : ([u, v, x₁.1, x₂.1, x₃.1, x₄.1] : List V).Nodup := by
        have hmap := (List.nodup_map_iff Subtype.val_injective).mpr hP_nodup
        simp only [List.map_cons, List.map_nil] at hmap
        refine List.nodup_append.mpr
          ⟨List.nodup_cons.mpr ⟨by simpa using huv_ne, List.nodup_singleton v⟩,
            hmap, fun a ha b hb heq ↦ ?_⟩
        subst heq
        rcases (by simpa using ha : a = u ∨ a = v) with rfl | rfl <;>
          rcases (by simpa using hb : a = x₁.1 ∨ a = x₂.1 ∨ a = x₃.1 ∨ a = x₄.1) with
            h | h | h | h
        all_goals first | exact (hne_uv x₁).1 h.symm | exact (hne_uv x₂).1 h.symm |
          exact (hne_uv x₃).1 h.symm | exact (hne_uv x₄).1 h.symm |
          exact (hne_uv x₁).2 h.symm | exact (hne_uv x₂).2 h.symm |
          exact (hne_uv x₃).2 h.symm | exact (hne_uv x₄).2 h.symm
      have h1v := adj_sink_of_adj_of_isKAntiTraceable_three hO h3 hv h12 (hne_uv x₂).2
      have hu4 := source_adj_of_adj_of_isKAntiTraceable_three hO h3 hu h34 (hne_uv x₃).1
      rw [hasAntiDirectedHamiltonCycle_iff, hcard, hn6]
      refine containsAntiDirectedCycle_of_isAlternatingDirs
        (P := [u, v, x₁.1, x₂.1, x₃.1, x₄.1]) (by simp) ⟨3, rfl⟩ hnd_list ?_ hu4
      simp only [isAlternatingDirs_cons_cons, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        Bool.not_false, isAlternatingDirs_singleton, and_true]
      exact ⟨huv_adj, h1v, h12, h32, h34⟩
    · have h8 : 8 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
      let m := n - 2
      have hmeven : Even m := by rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
      have hm_eq : m + 2 = n := by omega
      have hC := ih m (by omega) hS_fintype (by omega) hmeven hS_O hS_3
      rw [hasAntiDirectedHamiltonCycle_iff, hS_fintype, containsAntiDirectedCycle_iff] at hC
      rcases hC with ⟨hm3, dirs, had, ⟨f⟩⟩
      have : NeZero m := ⟨by omega⟩
      have hdir_alt := orientedCycle_isAntiDirected_succ hm3 had
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ZMod m, dirs s₀ = true := by
        cases h0 : dirs 0
        · exact ⟨1, by rw [show (1 : ZMod m) = 0 + 1 by simp, hdir_alt, h0]; rfl⟩
        · exact ⟨0, h0⟩
      have hdir_sub : ∀ k : ℕ, dirs (s₀ - (k : ZMod m)) = decide (k % 2 = 0) := fun k ↦ by
        induction k with
        | zero => simp [hs₀]
        | succ k ihk =>
          have h1 := hdir_alt (s₀ - ((k + 1 : ℕ) : ZMod m))
          have h2 : s₀ - ((k + 1 : ℕ) : ZMod m) + 1 = s₀ - (k : ZMod m) := by
            rw [Nat.cast_succ]; ring
          rw [h2, ihk] at h1
          cases hd : dirs (s₀ - ((k + 1 : ℕ) : ZMod m)) <;>
            rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
            simp_all [Nat.cast_succ, Nat.add_mod]
      have hadj_01 : D.Adj (f s₀).1 (f (s₀ + 1)).1 :=
        induce_adj.mp (f.map_adj (by rw [orientedCycle_adj]; exact .inl ⟨rfl, hs₀⟩))
      have h0v :=
        adj_sink_of_adj_of_isKAntiTraceable_three hO h3 hv hadj_01 (hne_uv (f (s₀ + 1))).2
      have hu1 := source_adj_of_adj_of_isKAntiTraceable_three hO h3 hu hadj_01 (hne_uv (f s₀)).1
      let g : Fin m → V := fun k ↦ (f (s₀ - (k.val : ZMod m))).1
      let P : List V := [u, v] ++ List.ofFn g
      have hPlen : P.length = n := by simp [P, m, hm_eq]
      have hg_inj : Function.Injective g := fun k₁ k₂ hk ↦ by
        have hk' : (f (s₀ - (k₁.val : ZMod m))).1 = (f (s₀ - (k₂.val : ZMod m))).1 := hk
        have hidx := f.injective (Subtype.ext hk')
        have hsub : (k₁.val : ZMod m) = (k₂.val : ZMod m) := by linear_combination -hidx
        have hval := congrArg ZMod.val hsub
        rw [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at hval
        exact Fin.ext hval
      have hPnd : P.Nodup := by
        refine List.nodup_append.mpr ⟨by simp [huv_ne], List.nodup_ofFn.mpr hg_inj,
          fun a ha b hb heq ↦ ?_⟩
        subst heq; obtain ⟨k, hk⟩ := List.mem_ofFn.mp hb; change g k = a at hk
        rcases List.mem_pair.mp (by simpa using ha) with rfl | rfl
        · exact (hne_uv _).1 hk
        · exact (hne_uv _).2 hk
      have hPalt : D.IsAlternatingDirs true P := by
        rw [isAlternatingDirs_iff_forall_getElem]; intro j hj
        rcases j with _ | _ | k
        · simpa [P] using huv_adj
        · simpa [P, g] using h0v
        · simp only [P, List.cons_append, List.nil_append, List.getElem_cons_succ,
            List.getElem_ofFn, g, List.length_cons, List.length_ofFn] at hj ⊢
          let r : ZMod m := s₀ - ((k + 1 : ℕ) : ZMod m)
          have hr_succ : r + 1 = s₀ - (k : ZMod m) := by dsimp only [r]; rw [Nat.cast_succ]; ring
          rw [← hr_succ]
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · have hdr : dirs r = false := by
              dsimp only [r]; rw [hdir_sub (k + 1)]; simp [hk0, Nat.add_mod]
            have hmod : (k + 2) % 2 = 0 := by omega
            simp only [hmod, Nat.zero_ne_one, decide_false, Bool.xor_false, ↓reduceIte]
            exact induce_adj.mp (f.map_adj (by rw [orientedCycle_adj]; exact .inr ⟨rfl, hdr⟩))
          · have hdr : dirs r = true := by
              dsimp only [r]; rw [hdir_sub (k + 1)]; simp [hk1, Nat.add_mod]
            have hmod : (k + 2) % 2 = 1 := by omega
            simp only [hmod, decide_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
            exact induce_adj.mp (f.map_adj (by rw [orientedCycle_adj]; exact .inl ⟨rfl, hdr⟩))
      have hPwrap : D.Adj P[0] P[P.length - 1] := by
        have hsub : m + 1 + 1 - 1 = (m - 1) + 2 := by omega
        have hcast_m1 : s₀ - ((m - 1 : ℕ) : ZMod m) = s₀ + 1 := by
          have hm_eq' : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
            rw [← Nat.cast_add_one, show m - 1 + 1 = m by omega, ZMod.natCast_self]
          linear_combination -hm_eq'
        simp only [P, List.cons_append, List.nil_append, List.length_cons, List.length_ofFn, hsub,
          List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn, g, hcast_m1]
        exact hu1
      rw [hasAntiDirectedHamiltonCycle_iff, hcard, ← hPlen]
      exact containsAntiDirectedCycle_of_isAlternatingDirs (by omega) (hPlen ▸ heven) hPnd hPalt
        hPwrap

/-- Every `3`-anti-traceable oriented graph of even order at least `5` has a Hamiltonian
anti-directed cycle. -/
theorem hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even {V : Type*} [Fintype V]
    {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3)
    (h5 : 5 ≤ Fintype.card V) (heven : Even (Fintype.card V)) :
    D.HasAntiDirectedHamiltonCycle :=
  hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even_aux
    (Fintype.card V) rfl h5 heven hO h3

private lemma graphT4_isSink_eq_three {x : Fin 4} (hx : graphT4.IsSink x) : x = 3 := by
  fin_cases x <;> first | rfl | exact (hx 3 (by simp [graphT4_adj])).elim

private lemma graphT4_out_mid_eq_three {x y : Fin 4} (hx : x = 1 ∨ x = 2)
    (hxy : graphT4.Adj x y) : y = 3 := by
  rw [graphT4_adj] at hxy; fin_cases y <;> rcases hx with rfl | rfl <;> simp at hxy ⊢

private lemma exists_erase_not_iso_graphT4_of_card_five {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3) :
    ∃ v : V, IsEmpty ((D.induce ((univ.erase v : Finset V) : Set V)).Iso graphT4) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := h3.1; omega)
  have hacyc : D.IsAcyclic :=
    isAcyclic_of_isOriented_of_isTrans hO (isTrans_of_isKAntiTraceable_three hO h3)
  obtain ⟨u, hu⟩ := hacyc.exists_isSource; obtain ⟨v, hv⟩ := hacyc.exists_isSink
  by_contra hboth; push Not at hboth
  obtain ⟨φ₁⟩ := hboth u; obtain ⟨φ₂⟩ := hboth v
  obtain ⟨huv_ne, _⟩ := source_adj_sink_of_isKAntiTraceable_three h3 hu hv
  let Su := (univ.erase u : Finset V); let Sv := (univ.erase v : Finset V)
  let v' : (Su : Set V) := ⟨v, by simp [Su, huv_ne.symm]⟩
  have hφv'_eq : φ₁ v' = 3 :=
    graphT4_isSink_eq_three (φ₁.isSink_iff.mpr fun w hvw ↦ hv w.1 (induce_adj.mp hvw))
  let m₁' : (Su : Set V) := φ₁.symm 1; let m₂' : (Su : Set V) := φ₁.symm 2
  have hm_ne : m₁'.1 ≠ v ∧ m₂'.1 ≠ v ∧ m₁'.1 ≠ m₂'.1 := by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have := congrArg φ₁ (Subtype.ext heq : m₁' = v'); simp [m₁', hφv'_eq] at this
    · have := congrArg φ₁ (Subtype.ext heq : m₂' = v'); simp [m₂', hφv'_eq] at this
    · have := congrArg φ₁ (Subtype.ext heq : m₁' = m₂'); simp [m₁', m₂'] at this
  have hno_out : ∀ (k : Fin 4), k = 1 ∨ k = 2 →
      ∀ w : V, w ≠ v → ¬ D.Adj (φ₁.symm k).1 w := fun k hk w hwv hmw ↦ by
    by_cases hwu : w = u
    · exact hu _ (hwu ▸ hmw)
    · let w' : (Su : Set V) := ⟨w, by simp [Su, hwu]⟩
      have hadj : graphT4.Adj k (φ₁ w') := by
        simpa using φ₁.map_rel_iff.mpr (induce_adj.mpr hmw :
          (D.induce (Su : Set V)).Adj (φ₁.symm k) w')
      exact hwv (congrArg Subtype.val (φ₁.injective ((graphT4_out_mid_eq_three hk hadj).trans
        hφv'_eq.symm)))
  let p₁ : (Sv : Set V) := ⟨m₁'.1, by simp [Sv, hm_ne.1]⟩
  let p₂ : (Sv : Set V) := ⟨m₂'.1, by simp [Sv, hm_ne.2.1]⟩
  have hp₁_sink : φ₂ p₁ = 3 := graphT4_isSink_eq_three (φ₂.isSink_iff.mpr fun w hw ↦
    hno_out 1 (.inl rfl) w.1 (by simpa [Sv] using w.2) (induce_adj.mp hw))
  have hp₂_sink : φ₂ p₂ = 3 := graphT4_isSink_eq_three (φ₂.isSink_iff.mpr fun w hw ↦
    hno_out 2 (.inr rfl) w.1 (by simpa [Sv] using w.2) (induce_adj.mp hw))
  exact hm_ne.2.2 (congrArg (fun x : (Sv : Set V) ↦ x.1)
    (φ₂.injective (hp₁_sink.trans hp₂_sink.symm)))

private def addSink {V : Type*} (D : Digraph V) : Digraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => D.Adj u v | some _, none => True | none, _ => False

private lemma addSink_isOriented {V : Type*} {D : Digraph V} (hO : D.IsOriented) :
    (addSink D).IsOriented := by
  rintro (_ | u) (_ | v) h1 h2 <;> [exact h1; exact h1; exact h2; exact hO.not_adj_symm h1 h2]

/-- Every `3`-anti-traceable oriented graph of odd order at least `5` contains an anti-directed
cycle of length `|V| - 1` and is anti-traceable. -/
theorem containsAntiDirectedCycle_sub_one_and_isAntiTraceable_of_isKAntiTraceable_three_of_odd
    {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented) (h3 : D.IsKAntiTraceable 3)
    (h5 : 5 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) :
    D.ContainsAntiDirectedCycle (Fintype.card V - 1) ∧ D.IsAntiTraceable := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hSc, hcyc⟩ : ∃ S : Finset V, #S = Fintype.card V - 1 ∧
        (D.induce (S : Set V)).HasAntiDirectedHamiltonCycle := by
      by_cases h5eq : Fintype.card V = 5
      · obtain ⟨v, hv⟩ := exists_erase_not_iso_graphT4_of_card_five hO h3
        let S : Finset V := univ.erase v
        have hSc : #S = Fintype.card V - 1 := by simp [S]
        have hS4 : Fintype.card (S : Set V) = 4 := by simp [hSc, h5eq]
        exact ⟨S, hSc, (isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four
          (hO.induce _) (h3.induce S (by omega)) hS4).2.mpr hv⟩
      · have h7 : 7 ≤ Fintype.card V := by rcases hodd with ⟨k, hk⟩; omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
        let S : Finset V := univ.erase v
        have hSc : #S = Fintype.card V - 1 := by simp [S]
        have hS_card : Fintype.card (S : Set V) = Fintype.card V - 1 := by simp [hSc]
        have hS_even : Even (Fintype.card (S : Set V)) := by
          rcases hodd with ⟨k, hk⟩; exact ⟨k, by rw [hS_card]; omega⟩
        exact ⟨S, hSc, hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even
          (hO.induce _) (h3.induce S (by omega)) (by omega) hS_even⟩
    have hS_card : Fintype.card (S : Set V) = Fintype.card V - 1 := by simp [hSc]
    rw [hasAntiDirectedHamiltonCycle_iff, hS_card, containsAntiDirectedCycle_iff] at hcyc
    rcases hcyc with ⟨hm, dirs, had, ⟨f⟩⟩
    exact ⟨hm, dirs, had, ⟨(Copy.induce D (S : Set V)).comp f⟩⟩
  · let Dstar := addSink D
    have hOstar : Dstar.IsOriented := addSink_isOriented hO
    let S : Finset (Option V) := {none}
    let φ_sub : D.Iso (Dstar.induce ((univ \ S : Finset (Option V)) : Set (Option V))) :=
      { toFun := fun v ↦ ⟨some v, by simp [S]⟩
        invFun := fun x ↦ match h : x.1 with
          | some v => v | none => False.elim (by have := x.2; simp [S, h] at this)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => simp [S] at hx | some _ => rfl
        map_rel_iff' := by intro u v; simp [Dstar, addSink, induce_adj] }
    have hext_sub := (φ_sub.isExtendedTransitiveTournamentOfCardLe_iff 2).mp
      (isExtendedTransitiveTournamentOfCardLe_two_of_isKAntiTraceable_three hO h3)
    let e : (S : Set (Option V)) ≃ Fin 1 :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨none, by simp [S]⟩
        left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (mem_singleton.mp (by simpa [S] using hx)).symm
        right_inv := fun i ↦ by fin_cases i; rfl }
    have hext_star : Dstar.IsExtendedTransitiveTournamentOfCardLe 2 :=
      extend_extendedTransitiveTournament_sink hOstar S (k := 1) le_rfl (by decide) e
        (fun x hx y hy ↦ by
          rw [mem_singleton.mp hx, mem_singleton.mp hy]
          exact hOstar.isLoopless.not_adj_self none)
        (fun y hy x hx ↦ by
          rw [mem_singleton.mp hx]
          cases y with | none => exact (hy (by simp [S])).elim | some _ => trivial)
        hext_sub
    have hstar_card : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    have hstar_3 : Dstar.IsKAntiTraceable 3 :=
      (isKAntiTraceable_three_iff_extendedTransitiveTournament_of_three_le hOstar
        (by omega)).mpr hext_star
    have hstar_even : Even (Fintype.card (Option V)) := by
      rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    have hcyc := hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even hOstar hstar_3
      (by omega) hstar_even
    rw [hasAntiDirectedHamiltonCycle_iff, hstar_card, containsAntiDirectedCycle_iff] at hcyc
    rcases hcyc with ⟨hm, dirs, had, ⟨f⟩⟩
    let n := Fintype.card V
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hstar_card]⟩
    obtain ⟨i₀, hi₀⟩ := hbij.2 none
    let pdirs := orientedCycleSegment (n + 1) dirs (i₀ + 1) n
    let seg := Copy.orientedCycleSegment dirs (i₀ + 1) (by omega : 1 ≤ n) (by omega)
    have hne_none : ∀ k : Fin (n - 1 + 1), f (seg k) ≠ none := fun k hk ↦ by
      have hseg : seg k = i₀ + 1 + (k.val : ZMod (n + 1)) := rfl
      rw [hseg] at hk
      have hidx := f.injective (hk.trans hi₀.symm)
      have hk_zero : ((k.val + 1 : ℕ) : ZMod (n + 1)) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]; linear_combination hidx
      have hval := congrArg ZMod.val hk_zero
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval; omega
    let vfn : Fin (n - 1 + 1) → V := fun k ↦ match h : f (seg k) with
      | some v => v | none => False.elim (hne_none k h)
    have hvfn_eq : ∀ k : Fin (n - 1 + 1), some (vfn k) = f (seg k) := fun k ↦ by
      dsimp only [vfn]; split
      · next v h => exact h.symm
      · next h => exact (hne_none k h).elim
    rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff, containsAntiDirectedPath_iff]
    refine ⟨Fintype.card_pos_iff.mp (by omega), Nat.le_trans (by decide) h5, pdirs, ?_,
      ⟨⟨⟨vfn, fun {k₁ k₂} hk ↦ ?_⟩, fun {k₁ k₂} hk ↦ ?_⟩⟩⟩
    · rw [isAntiDirected_orientedPath_iff]; intro i hi
      have halt := orientedCycle_isAntiDirected_succ hm had (i₀ + 1 + (i : ZMod (n + 1)))
      simp only [pdirs, orientedCycleSegment_apply, Nat.cast_add, Nat.cast_one, add_assoc]
        at halt ⊢
      rw [halt]; cases dirs (i₀ + (1 + (i : ZMod (n + 1)))) <;> simp
    · have hfeq := f.map_adj (seg.map_adj hk)
      rw [← hvfn_eq k₁, ← hvfn_eq k₂] at hfeq; exact hfeq
    · change vfn k₁ = vfn k₂ at hk
      have hfeq := congrArg Option.some hk; rw [hvfn_eq k₁, hvfn_eq k₂] at hfeq
      exact seg.injective (f.injective hfeq)

/-- Every `3`-anti-traceable oriented graph is anti-traceable (`f(3) = 3`). -/
theorem antiTraceableThreshold_three : Digraph.antiTraceableThreshold 3 = 3 := by
  refine le_antisymm ?_ (le_antiTraceableThreshold fun _ hn _ ↦ hn)
  refine antiTraceableThreshold_le (k := 3) (n := 3) le_rfl fun {N} hN D hO h3 ↦ ?_
  by_cases hN3 : N = 3
  · have hat := h3.2 univ (by rw [card_univ, Fintype.card_fin, hN3])
    let φ : (D.induce ((univ : Finset (Fin N)) : Set (Fin N))).Iso D :=
      { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, by simp⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp [induce_adj] }
    exact φ.isAntiTraceable_iff.mp hat
  · by_cases hN4 : N = 4
    · exact (isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four hO h3
        (by simpa using hN4)).1
    · have hN5 : 5 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
      rcases Nat.even_or_odd (Fintype.card (Fin N)) with heven | hodd
      · exact (hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even
          hO h3 hN5 heven).hasAntiDirectedHamiltonPath
      · exact
          (containsAntiDirectedCycle_sub_one_and_isAntiTraceable_of_isKAntiTraceable_three_of_odd
            hO h3 hN5 hodd).2

end Papers.arxiv_2403_19312
