module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02543.FlowTheoryCore

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Aaronson's Flow Hidden-Variable Theory (`T_flow`): Acyclic `L¹` Perturbation and Robustness

This module establishes the acyclic residual-flow `L¹` Hausdorff perturbation bound for capacity-
constrained transportation polytopes, the quadratic `metricProjection` stability lemma, and full
validity (`IsValidHiddenVariableTheory T_flow`) of Aaronson's Flow hidden-variable theory.

## Main results

* `Papers.arxiv_2403_02543.flowPolytope_l1_near`: `L¹` Hausdorff perturbation bound `(4 d + 1)`.
* `Papers.arxiv_2403_02543.metricProjection_zero_perturbation`: projection stability bound.
* `Papers.arxiv_2403_02543.flowJoint_robustness_sq`: quantitative `L²` robustness of `flowJoint`.
* `Papers.arxiv_2403_02543.robustness_T_flow`,
  `Papers.arxiv_2403_02543.isValidHiddenVariableTheory_T_flow`: full validity of `T_flow`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Matrix Finset Real
open scoped RealInnerProductSpace BigOperators

/-! ### Part 4: Acyclic Flow `L¹` Perturbation and Robustness of `T_flow` -/

/-- Every finite acyclic directed graph has a topological ordering. -/
private theorem exists_topological_order_of_acyclic {V : Type*} [Fintype V]
    (E : V → V → Prop) (hacyc : ∀ (n : ℕ) (p : Fin (n + 1) → V),
      (∀ k : Fin n, E (p k.castSucc) (p k.succ)) → p 0 ≠ p (Fin.last n) ∨ n = 0) :
    ∃ ord : V ≃ Fin (Fintype.card V), ∀ u v, E u v → (ord u).val < (ord v).val := by
  classical
  -- Prove for any Finset S ⊆ univ by strong induction on S.card
  suffices ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∃ f : V → ℕ, (∀ u ∈ S, f u < k) ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u ≠ f v) ∧
        (∀ u ∈ S, ∀ v ∈ S, E u v → f u < f v) by
    obtain ⟨f, hlt, hinj, hmono⟩ := this (Fintype.card V) Finset.univ Finset.card_univ
    let toF : V → Fin (Fintype.card V) := fun v => ⟨f v, hlt v (Finset.mem_univ v)⟩
    have htoF_inj : Function.Injective toF := fun u v h => by
      by_contra hne
      exact hinj u (mem_univ u) v (mem_univ v) hne (congrArg Fin.val h)
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, by simp⟩
    exact ⟨Equiv.ofBijective toF hbij, fun u v huv => hmono u (mem_univ u) v (mem_univ v) huv⟩
  intro k
  induction k with
  | zero =>
    intro S hS
    have h0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst h0
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    -- Find a source v0 ∈ S with no incoming edge from S
    have hsource : ∃ v0 ∈ S, ∀ u ∈ S, ¬ E u v0 := by
      by_contra hnone
      push Not at hnone
      have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s0, hs0⟩ := hneS
      -- Walk backward along incoming edges; after k + 2 steps pigeonhole yields a cycle
      have hpred : ∀ v : {x // x ∈ S}, ∃ u : {x // x ∈ S}, E u.1 v.1 := fun ⟨v, hv⟩ => by
        obtain ⟨u, hu, huv⟩ := hnone v hv
        exact ⟨⟨u, hu⟩, huv⟩
      choose prev hprev using hpred
      let seq : ℕ → {x // x ∈ S} := fun n => prev^[n] ⟨s0, hs0⟩
      have hcard_lt : Fintype.card {x // x ∈ S} < Fintype.card (Fin (k + 2)) := by
        simp [Fintype.card_coe, hS]
      obtain ⟨a, b, hab, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 2) => seq i.val) hcard_lt
      -- Order a < b (or swap)
      have hpair : ∃ i j : ℕ, i < j ∧ seq i = seq j := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact ⟨a.val, b.val, hlt, heq⟩
        · exact ⟨b.val, a.val, hgt, heq.symm⟩
      obtain ⟨i, j, hij, hseq_eq⟩ := hpair
      let len := j - i
      have hlen_pos : 0 < len := by omega
      -- Reverse walk: p(t) = seq (j - t) has E (p t) (p (t + 1)) since seq (m+1) = prev (seq m)!
      let p : Fin (len + 1) → V := fun t => (seq (j - t.val)).1
      have hp_edge : ∀ t : Fin len, E (p t.castSucc) (p t.succ) := fun t => by
        dsimp only [p, Fin.val_castSucc, Fin.val_succ]
        have hstep : j - t.val = (j - (t.val + 1)) + 1 := by omega
        rw [hstep]
        simpa only [seq, Function.iterate_succ_apply'] using hprev (seq (j - (t.val + 1)))
      have hp_end : p 0 = p (Fin.last len) := by
        dsimp only [p, Fin.val_zero, Fin.val_last, Nat.sub_zero]
        have : j - len = i := by omega
        rw [this, hseq_eq]
      rcases hacyc len p hp_edge with hne_end | hlen0
      · exact hne_end hp_end
      · omega
    obtain ⟨v0, hv0_mem, hv0_src⟩ := hsource
    have hcard_er : (S.erase v0).card = k := by
      rw [Finset.card_erase_of_mem hv0_mem, hS]; omega
    obtain ⟨f', hlt', hinj', hmono'⟩ := ih (S.erase v0) hcard_er
    refine ⟨fun v => if v = v0 then 0 else f' v + 1, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hu0 : u = v0
      · simp [hu0]
      · simp only [hu0, ↓reduceIte]
        have := hlt' u (Finset.mem_erase.mpr ⟨hu0, hu⟩); omega
    · intro u hu v hv huv
      by_cases hu0 : u = v0
      · subst hu0
        have hv0 : v ≠ u := huv.symm
        simp [hv0]
      · by_cases hv0 : v = v0
        · subst hv0; simp [hu0]
        · simp only [hu0, hv0, ↓reduceIte]
          have := hinj' u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
          omega
    · intro u hu v hv huv
      by_cases hv0 : v = v0
      · subst hv0; exact absurd huv (hv0_src u hu)
      · by_cases hu0 : u = v0
        · simp [hu0, hv0]
        · simp only [hu0, hv0, ↓reduceIte]
          have := hmono' u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) huv
          omega

/-- Total `L¹` flow on an acyclic directed graph is bounded by `|V|` times total positive
divergence. -/
private theorem dag_flow_l1_le {V : Type*} [Fintype V]
    (f : V → V → ℝ) (hf_nn : ∀ u v, 0 ≤ f u v)
    (hacyc : ∀ (n : ℕ) (p : Fin (n + 1) → V),
      (∀ k : Fin n, 0 < f (p k.castSucc) (p k.succ)) → p 0 ≠ p (Fin.last n) ∨ n = 0) :
    (∑ u : V, ∑ v : V, f u v) ≤
      (Fintype.card V : ℝ) * ∑ v : V, max 0 ((∑ w : V, f v w) - (∑ w : V, f w v)) := by
  classical
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (fun u v => 0 < f u v) hacyc
  let cut (k : Fin (Fintype.card V)) : Finset V := Finset.univ.filter fun v => (ord v).val ≤ k.val
  have hcut_eq (k : Fin (Fintype.card V)) :
      (∑ u ∈ cut k, ∑ v ∈ (cut k)ᶜ, f u v) =
        ∑ v ∈ cut k, ((∑ w : V, f v w) - (∑ w : V, f w v)) := by
    have hno_in (u : V) (hu : u ∈ (cut k)ᶜ) (v : V) (hv : v ∈ cut k) : f u v = 0 := by
      rcases (hf_nn u v).eq_or_lt with h0 | hpos
      · exact h0.symm
      · exfalso
        have hlt := hord u v hpos
        simp only [cut, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hu hv
        omega
    have hsplit1 : (∑ v ∈ cut k, ∑ w : V, f v w) =
        (∑ v ∈ cut k, ∑ w ∈ cut k, f v w) + (∑ v ∈ cut k, ∑ w ∈ (cut k)ᶜ, f v w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl (cut k) (f v)).symm
    have hsplit2 : (∑ v ∈ cut k, ∑ w : V, f w v) = ∑ v ∈ cut k, ∑ w ∈ cut k, f w v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_add_sum_compl (cut k) (fun w => f w v)]
      have h0 : (∑ w ∈ (cut k)ᶜ, f w v) = 0 := Finset.sum_eq_zero fun w hw => hno_in w hw v hv
      rw [h0, add_zero]
    rw [Finset.sum_sub_distrib, hsplit1, hsplit2, Finset.sum_comm (s := cut k) (t := cut k)]
    ring
  have hcut_le (k : Fin (Fintype.card V)) :
      (∑ u ∈ cut k, ∑ v ∈ (cut k)ᶜ, f u v) ≤
        ∑ v : V, max 0 ((∑ w : V, f v w) - (∑ w : V, f w v)) := by
    rw [hcut_eq k]
    calc (∑ v ∈ cut k, ((∑ w : V, f v w) - (∑ w : V, f w v)))
        ≤ ∑ v ∈ cut k, max 0 ((∑ w : V, f v w) - (∑ w : V, f w v)) :=
          Finset.sum_le_sum fun v _ => le_max_right _ _
      _ ≤ ∑ v : V, max 0 ((∑ w : V, f v w) - (∑ w : V, f w v)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_left _ _
  have hedge_le (u v : V) :
      f u v ≤ ∑ k : Fin (Fintype.card V), if u ∈ cut k ∧ v ∈ (cut k)ᶜ then f u v else 0 := by
    rcases (hf_nn u v).eq_or_lt with h0 | hpos
    · rw [← h0]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    · have hlt := hord u v hpos
      have hmem : u ∈ cut (ord u) ∧ v ∈ (cut (ord u))ᶜ := by
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_le]
        exact ⟨le_rfl, hlt⟩
      calc f u v = (if u ∈ cut (ord u) ∧ v ∈ (cut (ord u))ᶜ then f u v else 0) := by simp [hmem]
        _ ≤ ∑ k : Fin (Fintype.card V), if u ∈ cut k ∧ v ∈ (cut k)ᶜ then f u v else 0 :=
            Finset.single_le_sum (f := fun k => if u ∈ cut k ∧ v ∈ (cut k)ᶜ then f u v else 0)
              (fun _ _ => by split_ifs <;> linarith [hf_nn u v])
              (Finset.mem_univ (ord u))
  calc (∑ u : V, ∑ v : V, f u v)
      ≤ ∑ u : V, ∑ v : V,
          ∑ k : Fin (Fintype.card V), if u ∈ cut k ∧ v ∈ (cut k)ᶜ then f u v else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hedge_le u v
    _ = ∑ k : Fin (Fintype.card V),
          ∑ u : V, ∑ v : V, if u ∈ cut k ∧ v ∈ (cut k)ᶜ then f u v else 0 := by
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ k : Fin (Fintype.card V), ∑ u ∈ cut k, ∑ v ∈ (cut k)ᶜ, f u v := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 (u : V) :
            (∑ v : V, if u ∈ cut k ∧ v ∈ (cut k)ᶜ then f u v else 0) =
              if u ∈ cut k then ∑ v ∈ (cut k)ᶜ, f u v else 0 := by
          by_cases hu : u ∈ cut k
          · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter]
            congr 1; ext v; simp
          · simp [hu]
        simp_rw [h1, ← Finset.sum_filter]
        congr 1; ext u; simp
    _ ≤ ∑ _k : Fin (Fintype.card V), ∑ v : V, max 0 ((∑ w : V, f v w) - (∑ w : V, f w v)) :=
        Finset.sum_le_sum fun k _ => hcut_le k
    _ = (Fintype.card V : ℝ) * ∑ v : V, max 0 ((∑ w : V, f v w) - (∑ w : V, f w v)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Exact `L¹` Hausdorff perturbation bound between any two nonempty flow polytopes**:
for any `P ∈ K(p, q, c)` and nonempty `K(p', q', c')`, there exists `Q' ∈ K(p', q', c')` with
`∑_{i, j} |Q'_{i, j} - P_{i, j}| ≤ (4 d + 1) * (‖p' - p‖₁ + ‖q' - q‖₁ + ‖c' - c‖₁)`. -/
theorem flowPolytope_l1_near {d : ℕ}
    {p q p' q' : Fin d → ℝ} {c c' : Fin d → Fin d → ℝ}
    {P : FlowVec d} (hP : P ∈ generalFlowPolytope p q c)
    (hne' : (generalFlowPolytope p' q' c').Nonempty) :
    ∃ Q' ∈ generalFlowPolytope p' q' c',
      (∑ i : Fin d, ∑ j : Fin d, |Q'.ofLp (i, j) - P.ofLp (i, j)|) ≤
        (4 * d + 1 : ℝ) *
          ((∑ i : Fin d, |p' i - p i|) + (∑ j : Fin d, |q' j - q j|) +
            ∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j|) := by
  classical
  let D : FlowVec d → ℝ := fun X => ∑ e : Fin d × Fin d, |X.ofLp e - P.ofLp e|
  have hD_cont : Continuous D :=
    continuous_finset_sum_real _ fun e _ =>
      continuous_abs.comp (((EuclideanSpace.proj e).continuous).sub continuous_const)
  obtain ⟨Q', hQ'_mem, hQ'_min⟩ :=
    (generalFlowPolytope_isCompact p' q' c').exists_isMinOn hne' hD_cont.continuousOn
  refine ⟨Q', hQ'_mem, ?_⟩
  let Δ : Fin d → Fin d → ℝ := fun i j => Q'.ofLp (i, j) - P.ofLp (i, j)
  let sat : Fin d → Fin d → Prop := fun i j => Δ i j < 0 ∧ Q'.ofLp (i, j) = c' i j
  let f : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ := fun u v =>
    match u, v with
    | .inl i, .inr j => if 0 < Δ i j then Δ i j else 0
    | .inr j, .inl i => if Δ i j < 0 ∧ Q'.ofLp (i, j) < c' i j then -Δ i j else 0
    | _, _ => 0
  have hf_nn : ∀ u v, 0 ≤ f u v := by
    intro u v; rcases u with i | j <;> rcases v with i' | j' <;> dsimp only [f]
    · exact le_rfl
    · split_ifs with h <;> linarith
    · split_ifs with h <;> linarith
    · exact le_rfl
  -- Prove f is acyclic: any directed cycle of positive-weight edges yields a strictly closer Q''
  have hacyc : ∀ (n : ℕ) (path : Fin (n + 1) → Fin d ⊕ Fin d),
      (∀ k : Fin n, 0 < f (path k.castSucc) (path k.succ)) →
      path 0 ≠ path (Fin.last n) ∨ n = 0 := by
    intro n path hpos
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨hend, hn0⟩
    -- Take a shortest positive-weight cycle (no repeated intermediate vertices)
    have hex_simple : ∃ (m : ℕ) (cy : Fin (m + 1) → Fin d ⊕ Fin d),
        0 < m ∧ cy 0 = cy (Fin.last m) ∧
        (∀ a b : Fin m, cy a.castSucc = cy b.castSucc → a = b) ∧
        (∀ k : Fin m, 0 < f (cy k.castSucc) (cy k.succ)) := by
      -- Strong induction on n to extract a simple cycle from any closed positive walk
      suffices ∀ (N : ℕ) (m : ℕ), m ≤ N → ∀ (cy : Fin (m + 1) → Fin d ⊕ Fin d),
          0 < m → cy 0 = cy (Fin.last m) →
          (∀ k : Fin m, 0 < f (cy k.castSucc) (cy k.succ)) →
          ∃ (m' : ℕ) (cy' : Fin (m' + 1) → Fin d ⊕ Fin d),
            0 < m' ∧ cy' 0 = cy' (Fin.last m') ∧
            (∀ a b : Fin m', cy' a.castSucc = cy' b.castSucc → a = b) ∧
            (∀ k : Fin m', 0 < f (cy' k.castSucc) (cy' k.succ)) by
        exact this n n le_rfl path (Nat.pos_of_ne_zero hn0) hend hpos
      intro N
      induction N with
      | zero => intro m hm _ hm0; omega
      | succ N ih =>
        intro m hm cy hm0 hce hcp
        by_cases hsim : ∀ a b : Fin m, cy a.castSucc = cy b.castSucc → a = b
        · exact ⟨m, cy, hm0, hce, hsim, hcp⟩
        · push Not at hsim
          obtain ⟨a, b, hab_eq, hab_ne⟩ := hsim
          have hpair : ∃ i j : Fin m, i.val < j.val ∧ cy i.castSucc = cy j.castSucc := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
            · exact ⟨a, b, hlt, hab_eq⟩
            · exact ⟨b, a, hgt, hab_eq.symm⟩
          obtain ⟨i, j, hij, hij_eq⟩ := hpair
          let m' := j.val - i.val
          let cy' : Fin (m' + 1) → Fin d ⊕ Fin d := fun t => cy ⟨i.val + t.val, by omega⟩
          refine ih m' (by omega) cy' (by omega) ?_ ?_
          · have h1 : (⟨i.val + 0, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp)
            have h2 : (⟨i.val + m', by omega⟩ : Fin (m + 1)) = j.castSucc :=
              Fin.ext (by simp [m']; omega)
            dsimp only [cy', Fin.val_zero, Fin.val_last]
            rw [h1, h2]
            exact hij_eq
          · intro k
            have hlt : i.val + k.val < m := by omega
            simpa [cy', Fin.val_castSucc, Fin.val_succ, add_assoc] using hcp ⟨i.val + k.val, hlt⟩
    obtain ⟨m, cy, hm0, hce, hsim, hcp⟩ := hex_simple
    -- Compute positive slack ε along the simple cycle
    let slack (k : Fin m) : ℝ :=
      match cy k.castSucc, cy k.succ with
      | .inl i, .inr j => Δ i j
      | .inr j, .inl i => min (-Δ i j) (c' i j - Q'.ofLp (i, j))
      | _, _ => 0
    have hslack_pos (k : Fin m) : 0 < slack k := by
      have hk := hcp k
      dsimp only [slack, f] at hk ⊢
      cases hu : cy k.castSucc <;> cases hv : cy k.succ <;> simp only [hu, hv] at hk ⊢
      · exact hk
      · split_ifs at hk with h
        · exact h
        · linarith
      · split_ifs at hk with h
        · exact lt_min (by linarith [h.1]) (by linarith [h.2])
        · linarith
      · exact hk
    have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    let ε : ℝ := (Finset.univ.inf' hne_m slack) / 2
    have hε_pos : 0 < ε := by
      have hinf : 0 < Finset.univ.inf' hne_m slack :=
        (Finset.lt_inf'_iff hne_m).mpr fun k _ => hslack_pos k
      dsimp only [ε]; linarith
    have hε_le (k : Fin m) : ε ≤ slack k := by
      have h1 : Finset.univ.inf' hne_m slack ≤ slack k := Finset.inf'_le _ (Finset.mem_univ k)
      dsimp only [ε]; linarith [hslack_pos k]
    -- Define perturbed flow Q'' = Q' - ε * forward + ε * backward along the cycle
    let fwd (i j : Fin d) : Prop :=
      ∃ k : Fin m, cy k.castSucc = .inl i ∧ cy k.succ = .inr j
    let bwd (i j : Fin d) : Prop :=
      ∃ k : Fin m, cy k.castSucc = .inr j ∧ cy k.succ = .inl i
    have hdisj (i j : Fin d) : ¬ (fwd i j ∧ bwd i j) := by
      rintro ⟨⟨k1, hk1a, hk1b⟩, ⟨k2, hk2a, hk2b⟩⟩
      have h1 := hcp k1; rw [hk1a, hk1b] at h1
      have h2 := hcp k2; rw [hk2a, hk2b] at h2
      dsimp only [f] at h1 h2
      split_ifs at h1 h2 <;> linarith
    let Q'' : FlowVec d := WithLp.toLp 2 fun e : Fin d × Fin d =>
      if fwd e.1 e.2 then Q'.ofLp e - ε
      else if bwd e.1 e.2 then Q'.ofLp e + ε
      else Q'.ofLp e
    have hQ''_mem : Q'' ∈ generalFlowPolytope p' q' c' := by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · dsimp only [Q'']
        split_ifs with hf hb
        · obtain ⟨k, hka, hkb⟩ := hf
          have hk := hε_le k
          dsimp only [slack] at hk; rw [hka, hkb] at hk
          have hPnn := (hP.1 i j).1
          have hQle := (hQ'_mem.1 i j).2
          constructor <;> dsimp only [Δ] at hk <;> linarith
        · obtain ⟨k, hka, hkb⟩ := hb
          have hk := hε_le k
          dsimp only [slack] at hk; rw [hka, hkb] at hk
          have hQnn := (hQ'_mem.1 i j).1
          have hle2 := le_trans hk (min_le_right _ _)
          constructor <;> linarith
        · exact hQ'_mem.1 i j
      · -- Row sum at i is preserved because cy visits (.inl i) at most once (simple cycle)
        have hsum_diff : (∑ j : Fin d, (Q''.ofLp (i, j) - Q'.ofLp (i, j))) = 0 := by
          have hstep (j : Fin d) : Q''.ofLp (i, j) - Q'.ofLp (i, j) =
              (if bwd i j then ε else 0) - (if fwd i j then ε else 0) := by
            dsimp only [Q'']
            by_cases hf : fwd i j
            · have hb : ¬ bwd i j := fun h => hdisj i j ⟨hf, h⟩
              simp [hf, hb]
            · by_cases hb : bwd i j <;> simp [hf, hb]
          simp_rw [hstep, Finset.sum_sub_distrib]
          by_cases hvis : ∃ k : Fin m, cy k.castSucc = .inl i
          · obtain ⟨k0, hk0⟩ := hvis
            -- Next vertex cy k0.succ must be (.inr j0) since f (.inl i) (.inl _) = 0
            have hnext : ∃ j0 : Fin d, cy k0.succ = .inr j0 := by
              have h := hcp k0; rw [hk0] at h
              cases hsu : cy k0.succ with
              | inl _ => rw [hsu] at h; simp [f] at h
              | inr j0 => exact ⟨j0, rfl⟩
            obtain ⟨j0, hj0⟩ := hnext
            -- Predecessor index k1 in cyclic order has cy k1.succ = .inl i
            let k1 : Fin m := if h0 : k0.val = 0 then ⟨m - 1, by omega⟩ else ⟨k0.val - 1, by omega⟩
            have hk1_succ : cy k1.succ = .inl i := by
              dsimp only [k1]
              split_ifs with h0
              · have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
                  Fin.ext (by simp; omega)
                rw [hlast, ← hce]
                have hk00 : k0.castSucc = 0 := Fin.ext (by simp [h0])
                rwa [← hk00]
              · have heq : (⟨k0.val - 1, by omega⟩ : Fin m).succ = k0.castSucc :=
                  Fin.ext (by simp; omega)
                rwa [heq]
            have hprev : ∃ j1 : Fin d, cy k1.castSucc = .inr j1 := by
              have h := hcp k1; rw [hk1_succ] at h
              cases hpr : cy k1.castSucc with
              | inl _ => rw [hpr] at h; simp [f] at h
              | inr j1 => exact ⟨j1, rfl⟩
            obtain ⟨j1, hj1⟩ := hprev
            have hfwd_eq (j : Fin d) : fwd i j ↔ j = j0 := by
              refine ⟨fun ⟨k, hka, hkb⟩ => ?_, fun h => h ▸ ⟨k0, hk0, hj0⟩⟩
              have hkk0 : k = k0 := hsim k k0 (hka.trans hk0.symm)
              subst hkk0; exact Sum.inr.inj (hkb.symm.trans hj0)
            have hbwd_eq (j : Fin d) : bwd i j ↔ j = j1 := by
              refine ⟨fun ⟨k, hka, hkb⟩ => ?_, fun h => h ▸ ⟨k1, hj1, hk1_succ⟩⟩
              -- k.succ maps to .inl i, so its cyclic next index is k0
              have hkk1 : k = k1 := by
                by_cases hlast : k.val + 1 = m
                · have hce' : cy k.succ = cy (⟨0, hm0⟩ : Fin m).castSucc := by
                    have : k.succ = Fin.last m := Fin.ext hlast
                    rw [this, ← hce]; rfl
                  have hk0_eq : k0 = ⟨0, hm0⟩ :=
                    hsim k0 ⟨0, hm0⟩ (hk0.trans (hkb.symm.trans hce'))
                  apply Fin.ext; dsimp only [k1]; simp [hk0_eq]; omega
                · let kn : Fin m := ⟨k.val + 1, by omega⟩
                  have hkn : cy kn.castSucc = .inl i := by
                    have : kn.castSucc = k.succ := Fin.ext rfl
                    rwa [this]
                  have hk0_eq : kn = k0 := hsim kn k0 (hkn.trans hk0.symm)
                  have hval : k.val + 1 = k0.val := congrArg Fin.val hk0_eq
                  apply Fin.ext; dsimp only [k1]; split_ifs with h0 <;> (dsimp only; omega)
              subst hkk1; exact Sum.inr.inj (hka.symm.trans hj1)
            simp only [hfwd_eq, hbwd_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
          · have hnfwd (j : Fin d) : ¬ fwd i j := fun ⟨k, hka, _⟩ => hvis ⟨k, hka⟩
            have hnbwd (j : Fin d) : ¬ bwd i j := by
              rintro ⟨k, _, hkb⟩
              by_cases hlast : k.val + 1 = m
              · apply hvis; refine ⟨⟨0, hm0⟩, ?_⟩
                have : k.succ = Fin.last m := Fin.ext hlast
                rw [this] at hkb; exact hce.trans hkb
              · exact hvis ⟨⟨k.val + 1, by omega⟩, hkb⟩
            simp [hnfwd, hnbwd]
        have h2 : (∑ j : Fin d, Q''.ofLp (i, j)) - (∑ j : Fin d, Q'.ofLp (i, j)) = 0 := by
          rw [← Finset.sum_sub_distrib]; exact hsum_diff
        linarith [hQ'_mem.2.1 i]
      · -- Column sum at j is preserved symmetrically
        have hsum_diff : (∑ i : Fin d, (Q''.ofLp (i, j) - Q'.ofLp (i, j))) = 0 := by
          have hstep (i : Fin d) : Q''.ofLp (i, j) - Q'.ofLp (i, j) =
              (if bwd i j then ε else 0) - (if fwd i j then ε else 0) := by
            dsimp only [Q'']
            by_cases hf : fwd i j
            · have hb : ¬ bwd i j := fun h => hdisj i j ⟨hf, h⟩
              simp [hf, hb]
            · by_cases hb : bwd i j <;> simp [hf, hb]
          simp_rw [hstep, Finset.sum_sub_distrib]
          by_cases hvis : ∃ k : Fin m, cy k.castSucc = .inr j
          · obtain ⟨k0, hk0⟩ := hvis
            have hnext : ∃ i0 : Fin d, cy k0.succ = .inl i0 := by
              have h := hcp k0; rw [hk0] at h
              cases hsu : cy k0.succ with
              | inl i0 => exact ⟨i0, rfl⟩
              | inr _ => rw [hsu] at h; simp [f] at h
            obtain ⟨i0, hi0⟩ := hnext
            let k1 : Fin m := if h0 : k0.val = 0 then ⟨m - 1, by omega⟩ else ⟨k0.val - 1, by omega⟩
            have hk1_succ : cy k1.succ = .inr j := by
              dsimp only [k1]
              split_ifs with h0
              · have hlast : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
                  Fin.ext (by simp; omega)
                rw [hlast, ← hce]
                have hk00 : k0.castSucc = 0 := Fin.ext (by simp [h0])
                rwa [← hk00]
              · have heq : (⟨k0.val - 1, by omega⟩ : Fin m).succ = k0.castSucc :=
                  Fin.ext (by simp; omega)
                rwa [heq]
            have hprev : ∃ i1 : Fin d, cy k1.castSucc = .inl i1 := by
              have h := hcp k1; rw [hk1_succ] at h
              cases hpr : cy k1.castSucc with
              | inl i1 => exact ⟨i1, rfl⟩
              | inr _ => rw [hpr] at h; simp [f] at h
            obtain ⟨i1, hi1⟩ := hprev
            have hbwd_eq (i : Fin d) : bwd i j ↔ i = i0 := by
              refine ⟨fun ⟨k, hka, hkb⟩ => ?_, fun h => h ▸ ⟨k0, hk0, hi0⟩⟩
              have hkk0 : k = k0 := hsim k k0 (hka.trans hk0.symm)
              subst hkk0; exact Sum.inl.inj (hkb.symm.trans hi0)
            have hfwd_eq (i : Fin d) : fwd i j ↔ i = i1 := by
              refine ⟨fun ⟨k, hka, hkb⟩ => ?_, fun h => h ▸ ⟨k1, hi1, hk1_succ⟩⟩
              have hkk1 : k = k1 := by
                by_cases hlast : k.val + 1 = m
                · have hce' : cy k.succ = cy (⟨0, hm0⟩ : Fin m).castSucc := by
                    have : k.succ = Fin.last m := Fin.ext hlast
                    rw [this, ← hce]; rfl
                  have hk0_eq : k0 = ⟨0, hm0⟩ :=
                    hsim k0 ⟨0, hm0⟩ (hk0.trans (hkb.symm.trans hce'))
                  apply Fin.ext; dsimp only [k1]; simp [hk0_eq]; omega
                · let kn : Fin m := ⟨k.val + 1, by omega⟩
                  have hkn : cy kn.castSucc = .inr j := by
                    have : kn.castSucc = k.succ := Fin.ext rfl
                    rwa [this]
                  have hk0_eq : kn = k0 := hsim kn k0 (hkn.trans hk0.symm)
                  have hval : k.val + 1 = k0.val := congrArg Fin.val hk0_eq
                  apply Fin.ext; dsimp only [k1]; split_ifs with h0 <;> (dsimp only; omega)
              subst hkk1; exact Sum.inl.inj (hka.symm.trans hi1)
            simp only [hfwd_eq, hbwd_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
          · have hnbwd (i : Fin d) : ¬ bwd i j := fun ⟨k, hka, _⟩ => hvis ⟨k, hka⟩
            have hnfwd (i : Fin d) : ¬ fwd i j := by
              rintro ⟨k, _, hkb⟩
              by_cases hlast : k.val + 1 = m
              · apply hvis; refine ⟨⟨0, hm0⟩, ?_⟩
                have : k.succ = Fin.last m := Fin.ext hlast
                rw [this] at hkb; exact hce.trans hkb
              · exact hvis ⟨⟨k.val + 1, by omega⟩, hkb⟩
            simp [hnfwd, hnbwd]
        have h2 : (∑ i : Fin d, Q''.ofLp (i, j)) - (∑ i : Fin d, Q'.ofLp (i, j)) = 0 := by
          rw [← Finset.sum_sub_distrib]; exact hsum_diff
        linarith [hQ'_mem.2.2 j]
    -- Show D Q'' < D Q', contradicting hQ'_min
    have hlt_D : D Q'' < D Q' := by
      have hterm_le (e : Fin d × Fin d) :
          |Q''.ofLp e - P.ofLp e| ≤
            |Q'.ofLp e - P.ofLp e| - (if fwd e.1 e.2 ∨ bwd e.1 e.2 then ε else 0) := by
        dsimp only [Q'']
        by_cases hf : fwd e.1 e.2
        · have ⟨k, hka, hkb⟩ := hf
          have hk := hε_le k; dsimp only [slack] at hk; rw [hka, hkb] at hk
          have hpos := hslack_pos k; dsimp only [slack] at hpos; rw [hka, hkb] at hpos
          simp only [hf, true_or, ↓reduceIte]
          rw [abs_of_nonneg (by dsimp only [Δ] at hk; linarith),
            abs_of_pos (by dsimp only [Δ] at hpos; exact hpos)]
          linarith
        · by_cases hb : bwd e.1 e.2
          · have ⟨k, hka, hkb⟩ := hb
            have hk := hε_le k; dsimp only [slack] at hk; rw [hka, hkb] at hk
            have hk1 := le_trans hk (min_le_left _ _)
            have hpos := hslack_pos k; dsimp only [slack] at hpos; rw [hka, hkb] at hpos
            have hpos1 := lt_of_lt_of_le hpos (min_le_left _ _)
            simp only [hf, hb, or_true, ↓reduceIte]
            rw [abs_of_nonpos (by dsimp only [Δ] at hk1; linarith),
              abs_of_neg (by dsimp only [Δ] at hpos1; linarith)]
            linarith
          · simp [hf, hb]
      have hex_edge : ∃ e : Fin d × Fin d, fwd e.1 e.2 ∨ bwd e.1 e.2 := by
        have h0 := hcp ⟨0, hm0⟩
        cases ha : cy (⟨0, hm0⟩ : Fin m).castSucc <;> cases hb : cy (⟨0, hm0⟩ : Fin m).succ <;>
          simp only [ha, hb, f] at h0
        · linarith
        · rename_i i j; exact ⟨(i, j), Or.inl ⟨⟨0, hm0⟩, ha, hb⟩⟩
        · rename_i j i; exact ⟨(i, j), Or.inr ⟨⟨0, hm0⟩, ha, hb⟩⟩
        · linarith
      obtain ⟨e0, he0⟩ := hex_edge
      have hsum_pos : (0 : ℝ) <
          ∑ e : Fin d × Fin d, if fwd e.1 e.2 ∨ bwd e.1 e.2 then ε else 0 := by
        calc (0 : ℝ) < ε := hε_pos
          _ = (if fwd e0.1 e0.2 ∨ bwd e0.1 e0.2 then ε else 0) := by simp [he0]
          _ ≤ ∑ e : Fin d × Fin d, if fwd e.1 e.2 ∨ bwd e.1 e.2 then ε else 0 :=
              Finset.single_le_sum
                (f := fun e : Fin d × Fin d => if fwd e.1 e.2 ∨ bwd e.1 e.2 then ε else 0)
                (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ e0)
      have hsum_le : D Q'' ≤ D Q' -
          ∑ e : Fin d × Fin d, if fwd e.1 e.2 ∨ bwd e.1 e.2 then ε else 0 := by
        dsimp only [D]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun e _ => hterm_le e
      linarith
    exact absurd hlt_D (not_lt_of_ge (hQ'_min hQ''_mem))
  -- Apply dag_flow_l1_le to f on Fin d ⊕ Fin d (card = 2 d)
  have hdag := dag_flow_l1_le f hf_nn hacyc
  rw [Fintype.card_sum, Fintype.card_fin] at hdag
  -- Decompose |Δ i j| into saturated part + DAG flow part
  have hsat_bound (i j : Fin d) :
      (if sat i j then -Δ i j else 0) ≤ |c' i j - c i j| := by
    by_cases hs : sat i j
    · simp only [hs, ↓reduceIte]
      have hPle := (hP.1 i j).2
      have h1 : -Δ i j = P.ofLp (i, j) - c' i j := by dsimp only [Δ]; rw [hs.2]; ring
      rw [h1]
      have h2 : P.ofLp (i, j) - c' i j ≤ c i j - c' i j := by linarith
      exact h2.trans (le_trans (by linarith [neg_le_abs (c' i j - c i j)]) le_rfl)
    · simp [hs, abs_nonneg]
  have habs_decomp (i j : Fin d) :
      |Δ i j| = (if sat i j then -Δ i j else 0) + f (.inl i) (.inr j) + f (.inr j) (.inl i) := by
    dsimp only [f, sat]
    have hle := (hQ'_mem.1 i j).2
    by_cases hpos : 0 < Δ i j
    · have hnot : ¬ Δ i j < 0 := not_lt.mpr hpos.le
      simp [hpos, hnot, abs_of_pos hpos]
    · by_cases hneg : Δ i j < 0
      · by_cases heq : Q'.ofLp (i, j) = c' i j
        · simp [hpos, hneg, heq, abs_of_neg hneg]
        · have hlt : Q'.ofLp (i, j) < c' i j := lt_of_le_of_ne hle heq
          simp [hpos, hneg, heq, hlt, abs_of_neg hneg]
      · have h0 : Δ i j = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
        simp [h0]
  have hΔ_eq (i j : Fin d) :
      f (.inl i) (.inr j) - f (.inr j) (.inl i) = Δ i j + (if sat i j then -Δ i j else 0) := by
    dsimp only [f, sat]
    have hle := (hQ'_mem.1 i j).2
    by_cases hpos : 0 < Δ i j
    · have hnot : ¬ Δ i j < 0 := not_lt.mpr hpos.le
      simp [hpos, hnot]
    · by_cases hneg : Δ i j < 0
      · by_cases heq : Q'.ofLp (i, j) = c' i j
        · simp [hpos, hneg, heq]
        · have hlt : Q'.ofLp (i, j) < c' i j := lt_of_le_of_ne hle heq
          simp [hpos, hneg, heq, hlt]
      · have h0 : Δ i j = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
        simp [h0]
  -- Bound total positive divergence of f
  have hdiv_bound :
      (∑ v : Fin d ⊕ Fin d, max 0 ((∑ w, f v w) - (∑ w, f w v))) ≤
        (∑ i : Fin d, |p' i - p i|) + (∑ j : Fin d, |q' j - q j|) +
          2 * ∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j| := by
    rw [Fintype.sum_sum_type]
    have hL (i : Fin d) :
        max 0 ((∑ w, f (.inl i) w) - (∑ w, f w (.inl i))) ≤
          |p' i - p i| + ∑ j : Fin d, |c' i j - c i j| := by
      have hdiv : (∑ w, f (.inl i) w) - (∑ w, f w (.inl i)) =
          (p' i - p i) + ∑ j : Fin d, if sat i j then -Δ i j else 0 := by
        simp only [Fintype.sum_sum_type]
        have hz1 : (∑ i' : Fin d, f (.inl i) (.inl i')) = 0 := by simp [f]
        rw [hz1, zero_add, zero_add, ← Finset.sum_sub_distrib]
        simp_rw [hΔ_eq, Finset.sum_add_distrib]
        congr 1
        simp only [Δ, Finset.sum_sub_distrib, hQ'_mem.2.1 i, hP.2.1 i]
      rw [hdiv]
      refine max_le (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_
      exact add_le_add (le_abs_self _) (Finset.sum_le_sum fun j _ => hsat_bound i j)
    have hR (j : Fin d) :
        max 0 ((∑ w, f (.inr j) w) - (∑ w, f w (.inr j))) ≤
          |q' j - q j| + ∑ i : Fin d, |c' i j - c i j| := by
      have hdiv : (∑ w, f (.inr j) w) - (∑ w, f w (.inr j)) =
          -(q' j - q j) - ∑ i : Fin d, if sat i j then -Δ i j else 0 := by
        simp only [Fintype.sum_sum_type]
        have hz1 : (∑ j' : Fin d, f (.inr j) (.inr j')) = 0 := by simp [f]
        rw [hz1, add_zero, add_zero, ← Finset.sum_sub_distrib]
        have hneg (i : Fin d) : f (.inr j) (.inl i) - f (.inl i) (.inr j) =
            -(Δ i j + if sat i j then -Δ i j else 0) := by linarith [hΔ_eq i j]
        simp_rw [hneg, Finset.sum_neg_distrib, Finset.sum_add_distrib]
        have hcol : (∑ i : Fin d, Δ i j) = q' j - q j := by
          simp only [Δ, Finset.sum_sub_distrib, hQ'_mem.2.2 j, hP.2.2 j]
        rw [hcol]; ring
      rw [hdiv]
      refine max_le (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_
      have hsat_nn : 0 ≤ ∑ i : Fin d, if sat i j then -Δ i j else 0 :=
        Finset.sum_nonneg fun i _ => by
          by_cases hs : sat i j <;> simp [hs]
          linarith [hs.1]
      have h1 : -(q' j - q j) ≤ |q' j - q j| := neg_le_abs _
      have h2 : 0 ≤ ∑ i : Fin d, |c' i j - c i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    calc (∑ i : Fin d, max 0 ((∑ w, f (.inl i) w) - (∑ w, f w (.inl i)))) +
          (∑ j : Fin d, max 0 ((∑ w, f (.inr j) w) - (∑ w, f w (.inr j))))
        ≤ (∑ i : Fin d, (|p' i - p i| + ∑ j : Fin d, |c' i j - c i j|)) +
          (∑ j : Fin d, (|q' j - q j| + ∑ i : Fin d, |c' i j - c i j|)) :=
          add_le_add (Finset.sum_le_sum fun i _ => hL i) (Finset.sum_le_sum fun j _ => hR j)
      _ = (∑ i : Fin d, |p' i - p i|) + (∑ j : Fin d, |q' j - q j|) +
            2 * ∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
          ring
  have hf_sum : (∑ u : Fin d ⊕ Fin d, ∑ v : Fin d ⊕ Fin d, f u v) =
      (∑ i : Fin d, ∑ j : Fin d, f (.inl i) (.inr j)) +
      (∑ i : Fin d, ∑ j : Fin d, f (.inr j) (.inl i)) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have hz : ∀ (a b : Fin d), f (.inl a) (.inl b) = 0 ∧ f (.inr a) (.inr b) = 0 :=
      fun _ _ => ⟨rfl, rfl⟩
    simp only [hz, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_comm (f := fun j i => f (.inr j) (.inl i))]
    exact add_comm _ _
  have hsat_sum : (∑ i : Fin d, ∑ j : Fin d, if sat i j then -Δ i j else 0) ≤
      ∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j| :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsat_bound i j
  have htot : (∑ i : Fin d, ∑ j : Fin d, |Δ i j|) =
      (∑ i : Fin d, ∑ j : Fin d, if sat i j then -Δ i j else 0) +
      (∑ u : Fin d ⊕ Fin d, ∑ v : Fin d ⊕ Fin d, f u v) := by
    rw [hf_sum]
    simp_rw [habs_decomp, Finset.sum_add_distrib]
    ring
  have hcast : ((d + d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  rw [hcast] at hdag
  have hnn1 : 0 ≤ ∑ i : Fin d, |p' i - p i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ ∑ j : Fin d, |q' j - q j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn3 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmain : (∑ i : Fin d, ∑ j : Fin d, |Δ i j|) ≤
      (∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j|) +
      2 * (d : ℝ) * ((∑ i : Fin d, |p' i - p i|) + (∑ j : Fin d, |q' j - q j|) +
        2 * ∑ i : Fin d, ∑ j : Fin d, |c' i j - c i j|) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_bound (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
    linarith
  nlinarith

/-- Perturbation bound for minimum-`L²`-norm projections onto two convex sets inside the unit
ball: if `d(P, K') ≤ η` and `d(P', K) ≤ η`, then `‖P' - P‖ ^ 2 ≤ 2 * η`. -/
theorem metricProjection_zero_perturbation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {K K' : Set E} (hc : IsComplete K) (hK : Convex ℝ K) (hc' : IsComplete K') (hK' : Convex ℝ K')
    {η : ℝ} (hP_le : ‖Cslib.metricProjection K 0‖ ≤ 1) (hP'_le : ‖Cslib.metricProjection K' 0‖ ≤ 1)
    (h1 : ∃ Q' ∈ K', ‖Q' - Cslib.metricProjection K 0‖ ≤ η)
    (h2 : ∃ Q ∈ K, ‖Q - Cslib.metricProjection K' 0‖ ≤ η) :
    ‖Cslib.metricProjection K' 0 - Cslib.metricProjection K 0‖ ^ 2 ≤ 2 * η := by
  set P := Cslib.metricProjection K 0
  set P' := Cslib.metricProjection K' 0
  obtain ⟨Q', hQ', hQ'_dist⟩ := h1
  obtain ⟨Q, hQ, hQ_dist⟩ := h2
  have hv1 : ⟪(0 : E) - P, Q - P⟫ ≤ 0 := Cslib.inner_sub_metricProjection_le_zero hc hK 0 hQ
  have hv2 : ⟪(0 : E) - P', Q' - P'⟫ ≤ 0 := Cslib.inner_sub_metricProjection_le_zero hc' hK' 0 hQ'
  have hP_sq : ‖P‖ ^ 2 ≤ ⟪P, P'⟫ + η := by
    have hrew : ⟪P, Q⟫ = ⟪P, P'⟫ + ⟪P, Q - P'⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪P, Q - P'⟫ ≤ η := by
      calc ⟪P, Q - P'⟫ ≤ ‖P‖ * ‖Q - P'‖ := real_inner_le_norm _ _
        _ ≤ 1 * η := mul_le_mul hP_le hQ_dist (norm_nonneg _) (by norm_num)
        _ = η := one_mul η
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hv1
    linarith
  have hP'_sq : ‖P'‖ ^ 2 ≤ ⟪P', P⟫ + η := by
    have hrew : ⟪P', Q'⟫ = ⟪P', P⟫ + ⟪P', Q' - P⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪P', Q' - P⟫ ≤ η := by
      calc ⟪P', Q' - P⟫ ≤ ‖P'‖ * ‖Q' - P‖ := real_inner_le_norm _ _
        _ ≤ 1 * η := mul_le_mul hP'_le hQ'_dist (norm_nonneg _) (by norm_num)
        _ = η := one_mul η
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hv2
    linarith
  have hnorm : ‖P' - P‖ ^ 2 = ‖P'‖ ^ 2 - 2 * ⟪P', P⟫ + ‖P‖ ^ 2 := norm_sub_sq_real P' P
  rw [real_inner_comm P' P] at hP_sq
  linarith

/-- Entrywise norm bound `‖ρ i j‖ ≤ 1` for any density matrix `ρ`. -/
private theorem density_entry_norm_le_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (i j : Fin d) : ‖ρ i j‖ ≤ 1 := by
  obtain ⟨v, hρ_entry, _, hsum1, _⟩ := density_spectral_vectors hρ
  rw [hρ_entry i j]
  calc ‖∑ k : Fin d, v k i * star (v k j)‖
      ≤ ∑ k : Fin d, ‖v k i * star (v k j)‖ := norm_sum_le _ _
    _ = ∑ k : Fin d, ‖v k i‖ * ‖v k j‖ := by simp_rw [norm_mul, norm_star]
    _ ≤ ∑ k : Fin d, (‖v k i‖ ^ 2 + ‖v k j‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖v k i‖ - ‖v k j‖)]
    _ = ((∑ k : Fin d, ‖v k i‖ ^ 2) + (∑ k : Fin d, ‖v k j‖ ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (1 + 1) / 2 := by
        have h1 : (∑ k : Fin d, ‖v k i‖ ^ 2) ≤ 1 := by
          rw [← hsum1]
          exact Finset.sum_le_sum fun k _ =>
            Finset.single_le_sum (f := fun i' => ‖v k i'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : (∑ k : Fin d, ‖v k j‖ ^ 2) ≤ 1 := by
          rw [← hsum1]
          exact Finset.sum_le_sum fun k _ =>
            Finset.single_le_sum (f := fun j' => ‖v k j'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        linarith
    _ = 1 := by norm_num

/-- Entrywise norm bound `‖U i j‖ ≤ 1` for any unitary matrix `U`. -/
private theorem unitary_entry_norm_le_one {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    ‖(U : Matrix (Fin d) (Fin d) ℂ) i j‖ ≤ 1 := by
  have h1 := unitary_sum_norm_sq U (Pi.single j 1)
  have hcol : (∑ i' : Fin d, ‖(U : Matrix (Fin d) (Fin d) ℂ) i' j‖ ^ 2) = 1 := by
    have hmv : (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ Pi.single j 1 =
        fun i' => (U : Matrix (Fin d) (Fin d) ℂ) i' j := by
      ext i'; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmv] at h1
    have hsing : (∑ i' : Fin d, ‖(Pi.single j (1 : ℂ) : Fin d → ℂ) i'‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
      · intro h; exact absurd (Finset.mem_univ j) h
    linarith
  have hsq : ‖(U : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← hcol]
    exact Finset.single_le_sum (f := fun i' => ‖(U : Matrix (Fin d) (Fin d) ℂ) i' j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (by norm_num)

/-- Perturbation bound for `((U' ρ' U'ᴴ) j j).re - ((U ρ Uᴴ) j j).re`. -/
private theorem abs_unitary_conj_diag_sub_le {d : ℕ}
    {ρ ρ' : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ')
    (U U' : unitaryGroup (Fin d) ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ_d : maxEntryNorm (ρ' - ρ) ≤ δ)
    (hU_d : maxEntryNorm ((U' : Matrix (Fin d) (Fin d) ℂ) - (U : Matrix (Fin d) (Fin d) ℂ)) ≤ δ)
    (j : Fin d) :
    |(((U' : Matrix (Fin d) (Fin d) ℂ) * ρ' * (U' : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re -
      (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re| ≤
      3 * (d : ℝ) ^ 2 * δ := by
  let M : Matrix (Fin d) (Fin d) ℂ := U
  let M' : Matrix (Fin d) (Fin d) ℂ := U'
  have hM (a b : Fin d) : ‖M a b‖ ≤ 1 := unitary_entry_norm_le_one U a b
  have hM' (a b : Fin d) : ‖M' a b‖ ≤ 1 := unitary_entry_norm_le_one U' a b
  have hR (a b : Fin d) : ‖ρ a b‖ ≤ 1 := density_entry_norm_le_one hρ a b
  have hR' (a b : Fin d) : ‖ρ' a b‖ ≤ 1 := density_entry_norm_le_one hρ' a b
  have hdM (a b : Fin d) : ‖M' a b - M a b‖ ≤ δ :=
    (norm_entry_le_maxEntryNorm (M' - M) a b).trans hU_d
  have hdR (a b : Fin d) : ‖ρ' a b - ρ a b‖ ≤ δ :=
    (norm_entry_le_maxEntryNorm (ρ' - ρ) a b).trans hρ_d
  have hre : |((M' * ρ' * M'ᴴ) j j).re - ((M * ρ * Mᴴ) j j).re| ≤
      ‖(M' * ρ' * M'ᴴ) j j - (M * ρ * Mᴴ) j j‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hdiff : (M' * ρ' * M'ᴴ) j j - (M * ρ * Mᴴ) j j =
      ∑ b : Fin d, ∑ a : Fin d,
        ((M' j a - M j a) * ρ' a b * star (M' j b) +
          M j a * (ρ' a b - ρ a b) * star (M' j b) +
          M j a * ρ a b * star (M' j b - M j b)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_sub]; ring
  have hterm (a b : Fin d) :
      ‖(M' j a - M j a) * ρ' a b * star (M' j b) +
        M j a * (ρ' a b - ρ a b) * star (M' j b) +
        M j a * ρ a b * star (M' j b - M j b)‖ ≤ 3 * δ := by
    have t1 : ‖(M' j a - M j a) * ρ' a b * star (M' j b)‖ ≤ δ := by
      rw [norm_mul, norm_mul, norm_star]
      calc ‖M' j a - M j a‖ * ‖ρ' a b‖ * ‖M' j b‖
          ≤ δ * 1 * 1 := mul_le_mul (mul_le_mul (hdM j a) (hR' a b) (norm_nonneg _) hδ)
            (hM' j b) (norm_nonneg _) (by linarith)
        _ = δ := by ring
    have t2 : ‖M j a * (ρ' a b - ρ a b) * star (M' j b)‖ ≤ δ := by
      rw [norm_mul, norm_mul, norm_star]
      calc ‖M j a‖ * ‖ρ' a b - ρ a b‖ * ‖M' j b‖
          ≤ 1 * δ * 1 := mul_le_mul (mul_le_mul (hM j a) (hdR a b) (norm_nonneg _) (by norm_num))
            (hM' j b) (norm_nonneg _) (by linarith)
        _ = δ := by ring
    have t3 : ‖M j a * ρ a b * star (M' j b - M j b)‖ ≤ δ := by
      rw [norm_mul, norm_mul, norm_star]
      calc ‖M j a‖ * ‖ρ a b‖ * ‖M' j b - M j b‖
          ≤ 1 * 1 * δ := mul_le_mul (mul_le_mul (hM j a) (hR a b) (norm_nonneg _) (by norm_num))
            (hdM j b) (norm_nonneg _) (by norm_num)
        _ = δ := by ring
    calc ‖_ + _ + _‖ ≤ ‖(M' j a - M j a) * ρ' a b * star (M' j b) +
            M j a * (ρ' a b - ρ a b) * star (M' j b)‖ +
            ‖M j a * ρ a b * star (M' j b - M j b)‖ := norm_add_le _ _
      _ ≤ ‖(M' j a - M j a) * ρ' a b * star (M' j b)‖ +
            ‖M j a * (ρ' a b - ρ a b) * star (M' j b)‖ +
            ‖M j a * ρ a b * star (M' j b - M j b)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 * δ := by linarith
  calc |((M' * ρ' * M'ᴴ) j j).re - ((M * ρ * Mᴴ) j j).re|
      ≤ ‖(M' * ρ' * M'ᴴ) j j - (M * ρ * Mᴴ) j j‖ := hre
    _ ≤ ∑ b : Fin d, ∑ a : Fin d,
          ‖(M' j a - M j a) * ρ' a b * star (M' j b) +
            M j a * (ρ' a b - ρ a b) * star (M' j b) +
            M j a * ρ a b * star (M' j b - M j b)‖ := by
        rw [hdiff]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _b : Fin d, ∑ _a : Fin d, 3 * δ :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => hterm a b
    _ = 3 * (d : ℝ) ^ 2 * δ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Quantitative robustness bound for `flowJoint`: `‖flowJoint ρ' U' - flowJoint ρ U‖ ^ 2 ≤
70 * (d + 1)^4 * δ`. -/
theorem flowJoint_robustness_sq {d : ℕ}
    {ρ ρ' : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ')
    (U U' : unitaryGroup (Fin d) ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ_d : maxEntryNorm (ρ' - ρ) ≤ δ)
    (hU_d : maxEntryNorm ((U' : Matrix (Fin d) (Fin d) ℂ) - (U : Matrix (Fin d) (Fin d) ℂ)) ≤ δ) :
    ‖flowJoint ρ' U' - flowJoint ρ U‖ ^ 2 ≤ 70 * ((d : ℝ) + 1) ^ 4 * δ := by
  have hnear : ∀ (ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) (U₁ U₂ : unitaryGroup (Fin d) ℂ),
      IsDensityMatrix ρ₁ → IsDensityMatrix ρ₂ →
      maxEntryNorm (ρ₂ - ρ₁) ≤ δ →
      maxEntryNorm ((U₂ : Matrix (Fin d) (Fin d) ℂ) - (U₁ : Matrix (Fin d) (Fin d) ℂ)) ≤ δ →
      ∃ Q ∈ flowPolytope ρ₂ U₂, ‖Q - flowJoint ρ₁ U₁‖ ≤ 35 * ((d : ℝ) + 1) ^ 4 * δ := by
    intro ρ₁ ρ₂ U₁ U₂ h1 h2 hd1 hd2
    obtain ⟨Q, hQ_mem, hQ_l1⟩ :=
      flowPolytope_l1_near (flowJoint_mem h1 U₁) (flowPolytope_nonempty h2 U₂)
    refine ⟨Q, hQ_mem, ?_⟩
    have hl2_le_l1 : ‖Q - flowJoint ρ₁ U₁‖ ≤
        ∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - (flowJoint ρ₁ U₁).ofLp (i, j)| := by
      have hsq : ‖Q - flowJoint ρ₁ U₁‖ ^ 2 ≤
          (∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - (flowJoint ρ₁ U₁).ofLp (i, j)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        calc ∑ i : Fin d, ∑ j : Fin d, ‖(Q - flowJoint ρ₁ U₁).ofLp (i, j)‖ ^ 2
            = ∑ e : Fin d × Fin d, |Q.ofLp e - (flowJoint ρ₁ U₁).ofLp e| ^ 2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp [Real.norm_eq_abs]
          _ ≤ (∑ e : Fin d × Fin d, |Q.ofLp e - (flowJoint ρ₁ U₁).ofLp e|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
          _ = (∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - (flowJoint ρ₁ U₁).ofLp (i, j)|) ^ 2 := by
              rw [Fintype.sum_prod_type]
      exact le_of_sq_le_sq hsq
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hp_sum : (∑ i : Fin d, |(ρ₂ i i).re - (ρ₁ i i).re|) ≤ (d : ℝ) * δ := by
      calc (∑ i : Fin d, |(ρ₂ i i).re - (ρ₁ i i).re|)
          ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ => by
            rw [← Complex.sub_re]
            exact (Complex.abs_re_le_norm _).trans ((norm_entry_le_maxEntryNorm (ρ₂ -
              ρ₁) i i).trans hd1)
        _ = (d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hq_sum : (∑ j : Fin d,
        |(((U₂ : Matrix (Fin d) (Fin d) ℂ) * ρ₂ * (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re -
          (((U₁ : Matrix (Fin d) (Fin d) ℂ) * ρ₁ * (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re|) ≤
        3 * (d : ℝ) ^ 3 * δ := by
      calc _ ≤ ∑ _j : Fin d, 3 * (d : ℝ) ^ 2 * δ :=
            Finset.sum_le_sum fun j _ => abs_unitary_conj_diag_sub_le h1 h2 U₁ U₂ hδ hd1 hd2 j
        _ = 3 * (d : ℝ) ^ 3 * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hc_sum : (∑ i : Fin d, ∑ j : Fin d,
        |3 * ‖(U₂ : Matrix (Fin d) (Fin d) ℂ) j i‖ -
          3 * ‖(U₁ : Matrix (Fin d) (Fin d) ℂ) j i‖|) ≤ 3 * (d : ℝ) ^ 2 * δ := by
      calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, 3 * δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              exact mul_le_mul_of_nonneg_left
                ((abs_norm_sub_norm_le _ _).trans ((norm_entry_le_maxEntryNorm _ j i).trans hd2))
                (by norm_num)
        _ = 3 * (d : ℝ) ^ 2 * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hpoly : (4 * (d : ℝ) + 1) * ((d : ℝ) + 3 * (d : ℝ) ^ 3 + 3 * (d : ℝ) ^ 2) ≤
        35 * ((d : ℝ) + 1) ^ 4 := by
      have hdiff : 35 * ((d : ℝ) + 1) ^ 4 -
          (4 * (d : ℝ) + 1) * ((d : ℝ) + 3 * (d : ℝ) ^ 3 + 3 * (d : ℝ) ^ 2) =
          23 * (d : ℝ) ^ 4 + 125 * (d : ℝ) ^ 3 + 203 * (d : ℝ) ^ 2 + 139 * (d : ℝ) + 35 := by ring
      nlinarith [sq_nonneg (d : ℝ), pow_nonneg hd_nn 3, pow_nonneg hd_nn 4]
    calc ‖Q - flowJoint ρ₁ U₁‖
        ≤ ∑ i : Fin d, ∑ j : Fin d, |Q.ofLp (i, j) - (flowJoint ρ₁ U₁).ofLp (i, j)| := hl2_le_l1
      _ ≤ (4 * (d : ℝ) + 1) * ((d : ℝ) * δ + 3 * (d : ℝ) ^ 3 * δ + 3 * (d : ℝ) ^ 2 * δ) := by
          have h1' : (4 * (d : ℝ) + 1) *
              ((∑ i, |(ρ₂ i i).re - (ρ₁ i i).re|) +
               (∑ j, |(((U₂ : Matrix (Fin d) (Fin d) ℂ) * ρ₂ *
                 (U₂ : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re -
                 (((U₁ : Matrix (Fin d) (Fin d) ℂ) * ρ₁ *
                   (U₁ : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re|) +
               (∑ i, ∑ j, |3 * ‖(U₂ : Matrix (Fin d) (Fin d) ℂ) j i‖ -
                 3 * ‖(U₁ : Matrix (Fin d) (Fin d) ℂ) j i‖|)) ≤
              (4 * (d : ℝ) + 1) * ((d : ℝ) * δ + 3 * (d : ℝ) ^ 3 * δ + 3 * (d : ℝ) ^ 2 * δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact hQ_l1.trans h1'
      _ = ((4 * (d : ℝ) + 1) * ((d : ℝ) + 3 * (d : ℝ) ^ 3 + 3 * (d : ℝ) ^ 2)) * δ := by ring
      _ ≤ (35 * ((d : ℝ) + 1) ^ 4) * δ := mul_le_mul_of_nonneg_right hpoly hδ
  have hsym_ρ : maxEntryNorm (ρ - ρ') ≤ δ := by
    have : ρ - ρ' = -(ρ' - ρ) := by abel
    rw [this, maxEntryNorm_le_iff _ hδ]
    intro i j
    simp only [Matrix.neg_apply, norm_neg]
    exact (norm_entry_le_maxEntryNorm (ρ' - ρ) i j).trans hρ_d
  have hsym_U :
      maxEntryNorm ((U : Matrix (Fin d) (Fin d) ℂ) - (U' : Matrix (Fin d) (Fin d) ℂ)) ≤ δ := by
    have : (U : Matrix (Fin d) (Fin d) ℂ) - (U' : Matrix (Fin d) (Fin d) ℂ) =
        -((U' : Matrix (Fin d) (Fin d) ℂ) - (U : Matrix (Fin d) (Fin d) ℂ)) := by abel
    rw [this, maxEntryNorm_le_iff _ hδ]
    intro i j
    simp only [Matrix.neg_apply, norm_neg]
    exact (norm_entry_le_maxEntryNorm _ i j).trans hU_d
  have hpert := metricProjection_zero_perturbation
    (generalFlowPolytope_isComplete _ _ _) (generalFlowPolytope_convex _ _ _)
    (generalFlowPolytope_isComplete _ _ _) (generalFlowPolytope_convex _ _ _)
    (norm_flowJoint_le_one hρ U) (norm_flowJoint_le_one hρ' U')
    (hnear ρ ρ' U U' hρ hρ' hρ_d hU_d) (hnear ρ' ρ U' U hρ' hρ hsym_ρ hsym_U)
  change ‖flowJoint ρ' U' - flowJoint ρ U‖ ^ 2 ≤ 2 * (35 * ((d : ℝ) + 1) ^ 4 * δ) at hpert
  linarith

theorem robustness_T_flow : RobustnessAxiom T_flow := by
  intro p hp
  let q : Polynomial ℕ := Polynomial.C 70 * (Polynomial.X + 1) ^ 4 * p ^ 2 + 1
  refine ⟨q, fun d => by simp [q], fun d ρ ρ' U U' hρ hρ' hρ_d hU_d => ?_⟩
  have hpd_pos : (0 : ℝ) < ((p.eval d : ℕ) : ℝ) := by exact_mod_cast hp d
  have hqd_pos : (0 : ℝ) < ((q.eval d : ℕ) : ℝ) := by
    have : 0 < q.eval d := by simp [q]
    exact_mod_cast this
  have hsq := flowJoint_robustness_sq hρ hρ' U U' (by positivity) hρ_d hU_d
  rw [maxEntryNorm_le_iff _ (by positivity)]
  intro i j
  have hent : ‖(T_flow.jointProb ρ' U' - T_flow.jointProb ρ U) i j‖ ≤
      ‖flowJoint ρ' U' - flowJoint ρ U‖ := by
    simp only [Matrix.sub_apply, T_flow_jointProb_eq hρ' U', T_flow_jointProb_eq hρ U]
    have h1 : ‖(flowJoint ρ' U' - flowJoint ρ U).ofLp (i, j)‖ ^ 2 ≤
        ‖flowJoint ρ' U' - flowJoint ρ U‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum
        (f := fun e : Fin d × Fin d => ‖(flowJoint ρ' U' - flowJoint ρ U).ofLp e‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, j))
    exact le_of_sq_le_sq h1 (norm_nonneg _)
  have hbound : ‖flowJoint ρ' U' - flowJoint ρ U‖ ≤ 1 / ((p.eval d : ℕ) : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hq_ge : 70 * ((d : ℝ) + 1) ^ 4 * ((p.eval d : ℕ) : ℝ) ^ 2 ≤ ((q.eval d : ℕ) : ℝ) := by
      have : 70 * (d + 1) ^ 4 * (p.eval d) ^ 2 ≤ q.eval d := by simp [q]
      exact_mod_cast this
    calc ‖flowJoint ρ' U' - flowJoint ρ U‖ ^ 2
        ≤ 70 * ((d : ℝ) + 1) ^ 4 * (1 / ((q.eval d : ℕ) : ℝ)) := hsq
      _ ≤ (1 / ((p.eval d : ℕ) : ℝ)) ^ 2 := by
          rw [_root_.one_div_pow, mul_one_div, div_le_div_iff₀ hqd_pos (sq_pos_of_pos hpd_pos),
            one_mul]
          linarith
  exact hent.trans hbound

/-- **Validity of Aaronson's Flow theory**: `T_flow` satisfies Marginalization, Indifference, and
Robustness. -/
theorem isValidHiddenVariableTheory_T_flow : IsValidHiddenVariableTheory T_flow :=
  ⟨marginalization_T_flow, indifference_T_flow, robustness_T_flow⟩

end Papers.arxiv_2403_02543
