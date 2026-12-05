module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Papers.arxiv_2406_05742.MatchingsBase
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Tactic

/-!
# Micro Aggression on Paths (Section 5)

This module formalizes the Path Lemma (`main.tex:1018-1024`) and the `P_5` strict-win remark
(`main.tex:1033`) of Section 5 of arXiv:2406.05742 on `SimpleGraph.pathGraph n`, reusing the path
reversal isomorphism `TauCeti.pathGraphRevIso`:

- `lata_winningStrategy_microAggression_odd_path`: on every odd path `P_{2k+1}` with full-board
  budget `k + 1 ≤ T`, Lata has a strict winning strategy in Micro Aggression.
- `lata_winningStrategy_microAggression_path5`: explicit `P_5` corollary (`3 ≤ T`, `main.tex:1033`).
- `lata_drawingStrategy_microAggression_even_path`: on every even path `P_{2k}` with full-board
  budget `k ≤ T`, Lata has a drawing strategy in Micro Aggression.
- `lata_drawingStrategy_microAggression_pathGraph`: combined Path Lemma (`(n + 1) / 2 ≤ T`).
-/

namespace Papers.arxiv_2406_05742

public section

/-! ### General `{0, 1}`-Board and Mirroring Attack Machinery -/

private theorem totalTroops_eq_territories_of_le_one {V : Type*} [Fintype V] {f : V → ℕ}
    (h : ∀ v, f v ≤ 1) : totalTroops f = territories f := by
  rw [territories_eq_sum_ite]
  simp only [totalTroops_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv := h v
  split_ifs <;> omega

private theorem boardOutcome_of_le_one_ge {V : Type*} [Fintype V] {f₁ f₂ : V → ℕ}
    (h1 : ∀ v, f₁ v ≤ 1) (h2 : ∀ v, f₂ v ≤ 1) (hle : territories f₂ ≤ territories f₁) :
    boardOutcome f₁ f₂ ≠ .rajWin := by
  simp only [boardOutcome_eq_ite]
  rw [totalTroops_eq_territories_of_le_one h1, totalTroops_eq_territories_of_le_one h2]
  split_ifs <;> first | omega | decide

private theorem boardOutcome_of_le_one_gt {V : Type*} [Fintype V] {f₁ f₂ : V → ℕ}
    (hlt : territories f₂ < territories f₁) :
    boardOutcome f₁ f₂ = .lataWin :=
  territoryWin_implies_win (p := .lata) hlt

private theorem neighborSum_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    {f g : V → ℕ} (hfg : ∀ v, f v ≤ g v) (v : V) :
    neighborSum G f v ≤ neighborSum G g v := by
  classical
  simp only [neighborSum_eq_sum_ite]
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs
  · exact hfg u
  · exact le_rfl

private theorem neighborSum_comp_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : G ≃g G) (f : V → ℕ) (v : V) :
    neighborSum G (fun u => f (σ u)) v = neighborSum G f (σ v) := by
  classical
  simp only [neighborSum_eq_sum_ite]
  refine Fintype.sum_equiv σ.toEquiv _ _ fun u => ?_
  simp only [RelIso.coe_fn_toEquiv, σ.map_rel_iff]

private theorem neighborSum_clearAt_of_not_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : V → ℕ) {w u : V} (hnadj : ¬ G.Adj u w) :
    neighborSum G (clearAt f w) u = neighborSum G f u := by
  classical
  simp only [neighborSum_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxw : x = w
  · subst hxw; simp [hnadj]
  · simp [clearAt_of_ne _ hxw]

private theorem neighborSum_eq_sum_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (v : V) :
    neighborSum G f v = ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u), f u := by
  rw [neighborSum_eq_sum_ite, Finset.sum_filter]

private theorem territories_clearAt_lt_micro {V : Type*} [Fintype V] {f : V → ℕ} {v : V}
    (hv : 0 < f v) : territories (clearAt f v) < territories f := by
  have hsub : (Finset.univ.filter fun u => 0 < clearAt f v u) ⊂
      (Finset.univ.filter fun u => 0 < f u) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      by_cases huv : u = v
      · subst huv; simp at hu
      · simpa [clearAt_of_ne _ huv] using hu
    · have hmem : v ∈ Finset.univ.filter (fun u => 0 < f u) := by simp [hv]
      rw [← heq] at hmem
      have hpos : 0 < clearAt f v v := (Finset.mem_filter.mp hmem).2
      simp at hpos
  exact Finset.card_lt_card hsub

/-- General mirroring attack-phase lemma for Micro Aggression: given a graph involution `σ : G ≃g G`
on a `{0, 1}`-board `(f₁, f₂)` where Lata dominates the mirror of Raj (`∀ v, f₂ v ≤ f₁ (σ v)`), no
cross-mirror Raj attack exists (`∀ v, IsVulnerableTo G .raj f₁ f₂ v → ¬ G.Adj v (σ v)`), and any
vertex satisfying `invuln` is permanently invulnerable to Raj under all sub-boards `b ≤ f₂`, Lata
maintains dominance and preserves all `invuln` vertices through the entire attack phase. -/
private theorem attackGoal_micro_mirror_lata {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : G ≃g G) (hinv : ∀ v, σ (σ v) = v)
    (invuln : V → Prop) {f₁ f₂ : V → ℕ}
    (h1 : ∀ v, f₁ v ≤ 1) (h2 : ∀ v, f₂ v ≤ 1)
    (hdom : ∀ v, f₂ v ≤ f₁ (σ v))
    (hnocross : ∀ v, IsVulnerableTo G .raj f₁ f₂ v → ¬ G.Adj v (σ v))
    (hinvuln : ∀ a b v, (∀ x, a x ≤ 1) → (∀ x, b x ≤ f₂ x) → invuln v →
      ¬ IsVulnerableTo G .raj a b v)
    (turn : Player) :
    AttackGoal G (fun g₁ g₂ =>
      (∀ v, g₁ v ≤ 1) ∧ (∀ v, g₂ v ≤ 1) ∧ (∀ v, g₂ v ≤ f₂ v) ∧ (∀ v, g₂ v ≤ g₁ (σ v)) ∧
      (∀ v, invuln v → g₁ v = f₁ v)) .lata turn f₁ f₂ := by
  suffices h : ∀ (m : ℕ) (a b : V → ℕ) (t : Player),
      territories a + territories b = m →
      (∀ v, a v ≤ 1) → (∀ v, b v ≤ 1) → (∀ v, a v ≤ f₁ v) → (∀ v, b v ≤ f₂ v) →
      (∀ v, b v ≤ a (σ v)) →
      (∀ v, IsVulnerableTo G .raj a b v → ¬ G.Adj v (σ v)) →
      (∀ v, invuln v → a v = f₁ v) →
      AttackGoal G (fun g₁ g₂ =>
        (∀ v, g₁ v ≤ 1) ∧ (∀ v, g₂ v ≤ 1) ∧ (∀ v, g₂ v ≤ f₂ v) ∧ (∀ v, g₂ v ≤ g₁ (σ v)) ∧
        (∀ v, invuln v → g₁ v = f₁ v)) .lata t a b by
    exact h _ f₁ f₂ turn rfl h1 h2 (fun _ => le_rfl) (fun _ => le_rfl) hdom hnocross
      (fun _ _ => rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b t hm ha1 hb1 halef hblef hdom' hnc' hkeep
    have hclear_le : ∀ (g : V → ℕ) (w x : V), clearAt g w x ≤ g x := fun g w x => by
      by_cases hxw : x = w
      · subst hxw; simp
      · simp [clearAt_of_ne _ hxw]
    have hstep_raj : (∃ v, IsVulnerableTo G .raj a b v) →
        AttackGoal G (fun g₁ g₂ =>
          (∀ v, g₁ v ≤ 1) ∧ (∀ v, g₂ v ≤ 1) ∧ (∀ v, g₂ v ≤ f₂ v) ∧ (∀ v, g₂ v ≤ g₁ (σ v)) ∧
          (∀ v, invuln v → g₁ v = f₁ v)) .lata .raj a b := by
      intro hR
      refine .moveOpp hR fun w hw => ?_
      have haw_pos : 0 < a w := hw.1
      have haw_eq1 : a w = 1 := by have := ha1 w; omega
      have hwnot_inv : ¬ invuln w := fun hi => hinvuln a b w ha1 hblef hi hw
      simp only [Player.other_lata, applyAttackLata_raj, applyAttackRaj_raj]
      by_cases hbm : b (σ w) = 0
      · have hlt : territories (clearAt a w) + territories b < m := by
          have := territories_clearAt_lt_micro haw_pos; omega
        refine ih _ hlt (clearAt a w) b .lata rfl
          (fun x => le_trans (hclear_le a w x) (ha1 x)) hb1
          (fun x => le_trans (hclear_le a w x) (halef x)) hblef
          (fun x => by
            by_cases hx : σ x = w
            · have hx' : x = σ w := by rw [← hx, hinv]
              rw [hx', hbm]; exact Nat.zero_le _
            · rw [clearAt_of_ne _ hx]; exact hdom' x)
          (fun v hv => by
            apply hnc' v
            have hvw : v ≠ w := fun h => by
              subst h; simp [isVulnerableTo_raj_iff] at hv
            simpa [isVulnerableTo_lata_iff, isVulnerableTo_raj_iff, clearAt_of_ne _ hvw] using hv)
          (fun v hiv => by
            have hvw : v ≠ w := fun h => hwnot_inv (h ▸ hiv)
            rw [clearAt_of_ne _ hvw]; exact hkeep v hiv)
      · have hbm_eq1 : b (σ w) = 1 := by have := hb1 (σ w); omega
        have hns_le : neighborSum G b w ≤ neighborSum G a (σ w) := by
          calc
            neighborSum G b w ≤ neighborSum G (fun u => a (σ u)) w := neighborSum_mono G hdom' w
            _ = neighborSum G a (σ w) := neighborSum_comp_iso σ a w
        have hnadj : ¬ G.Adj (σ w) w := fun hadj => hnc' w hw hadj.symm
        have hns_eq : neighborSum G (clearAt a w) (σ w) = neighborSum G a (σ w) :=
          neighborSum_clearAt_of_not_adj a hnadj
        have hv_mir : IsVulnerableTo G .lata (clearAt a w) b (σ w) := by
          refine ⟨by omega, ?_⟩
          have hw2 : 1 < neighborSum G b w := by simpa [isVulnerableTo_lata_iff,
            isVulnerableTo_raj_iff, haw_eq1] using hw.2
          rw [hns_eq]; omega
        refine .moveOwn (σ w) hv_mir ?_
        simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
        have hlt : territories (clearAt a w) + territories (clearAt b (σ w)) < m := by
          have h1' := territories_clearAt_lt_micro haw_pos
          have h2' := territories_clearAt_lt_micro (by omega : 0 < b (σ w))
          omega
        refine ih _ hlt (clearAt a w) (clearAt b (σ w)) .raj rfl
          (fun x => le_trans (hclear_le a w x) (ha1 x))
          (fun x => le_trans (hclear_le b (σ w) x) (hb1 x))
          (fun x => le_trans (hclear_le a w x) (halef x))
          (fun x => le_trans (hclear_le b (σ w) x) (hblef x))
          (fun x => by
            by_cases hx : x = σ w
            · subst hx; simp
            · have hsx : σ x ≠ w := fun h => hx (by rw [← h, hinv])
              rw [clearAt_of_ne _ hx, clearAt_of_ne _ hsx]; exact hdom' x)
          (fun v hv => by
            apply hnc' v
            have hvw : v ≠ w := fun h => by
              subst h; simp [isVulnerableTo_raj_iff] at hv
            have hv1 : 0 < a v := by simpa [clearAt_of_ne _ hvw] using hv.1
            have hv2 : a v < neighborSum G b v := by
              have hle' := neighborSum_mono G (hclear_le b (σ w)) v
              have hv' : a v < neighborSum G (clearAt b (σ w)) v := by
                simpa [clearAt_of_ne _ hvw] using hv.2
              omega
            exact ⟨hv1, hv2⟩)
          (fun v hiv => by
            have hvw : v ≠ w := fun h => hwnot_inv (h ▸ hiv)
            rw [clearAt_of_ne _ hvw]; exact hkeep v hiv)
    have hstep_lata : (∃ v, IsVulnerableTo G .lata a b v) →
        AttackGoal G (fun g₁ g₂ =>
          (∀ v, g₁ v ≤ 1) ∧ (∀ v, g₂ v ≤ 1) ∧ (∀ v, g₂ v ≤ f₂ v) ∧ (∀ v, g₂ v ≤ g₁ (σ v)) ∧
          (∀ v, invuln v → g₁ v = f₁ v)) .lata .lata a b := by
      intro ⟨u, hu⟩
      refine .moveOwn u hu ?_
      simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
      have hlt : territories a + territories (clearAt b u) < m := by
        have := territories_clearAt_lt_micro hu.1; omega
      refine ih _ hlt a (clearAt b u) .raj rfl ha1
        (fun x => le_trans (hclear_le b u x) (hb1 x))
        halef (fun x => le_trans (hclear_le b u x) (hblef x))
        (fun x => le_trans (hclear_le b u x) (hdom' x))
        (fun v hv => by
          apply hnc' v
          have hle' := neighborSum_mono G (hclear_le b u) v
          exact ⟨hv.1, lt_of_lt_of_le hv.2 hle'⟩)
        hkeep
    cases t
    · by_cases hL : ∃ v, IsVulnerableTo G .lata a b v
      · exact hstep_lata hL
      · push Not at hL
        by_cases hR : ∃ v, IsVulnerableTo G .raj a b v
        · exact .pass hL hR (hstep_raj hR)
        · push Not at hR
          exact .done hL hR ⟨ha1, hb1, hblef, hdom', hkeep⟩
    · by_cases hR : ∃ v, IsVulnerableTo G .raj a b v
      · exact hstep_raj hR
      · push Not at hR
        by_cases hL : ∃ v, IsVulnerableTo G .lata a b v
        · exact .pass hR hL (hstep_lata hL)
        · push Not at hL
          exact .done hL hR ⟨ha1, hb1, hblef, hdom', hkeep⟩

/-! ### Path Lemma (`main.tex:1018-1024`) and `P_5` Strict Win (`main.tex:1033`) -/

private theorem pathGraphRevIso_invol (n : ℕ) (v : Fin n) :
    TauCeti.pathGraphRevIso n (TauCeti.pathGraphRevIso n v) = v := by
  simp [TauCeti.pathGraphRevIso_apply]

private theorem sum_le_of_dom_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : G ≃g G) {g₁ g₂ : V → ℕ} (h1 : ∀ v, g₁ v ≤ 1) (h2 : ∀ v, g₂ v ≤ 1)
    (hdom : ∀ v, g₂ v ≤ g₁ (σ v)) :
    territories g₂ ≤ territories g₁ := by
  rw [← totalTroops_eq_territories_of_le_one h1, ← totalTroops_eq_territories_of_le_one h2]
  simp only [totalTroops_eq_sum]
  calc
    ∑ v : V, g₂ v ≤ ∑ v : V, g₁ (σ v) := Finset.sum_le_sum fun v _ => hdom v
    _ = ∑ v : V, g₁ v := Fintype.sum_equiv σ.toEquiv _ _ fun _ => rfl

private theorem sum_lt_of_dom_iso_extra {V : Type*} [Fintype V] {G : SimpleGraph V}
    (σ : G ≃g G) {g₁ g₂ : V → ℕ} (h1 : ∀ v, g₁ v ≤ 1) (h2 : ∀ v, g₂ v ≤ 1)
    (hdom : ∀ v, g₂ v ≤ g₁ (σ v)) {c : V} (hlt : g₂ c < g₁ (σ c)) :
    territories g₂ < territories g₁ := by
  rw [← totalTroops_eq_territories_of_le_one h1, ← totalTroops_eq_territories_of_le_one h2]
  simp only [totalTroops_eq_sum]
  calc
    ∑ v : V, g₂ v < ∑ v : V, g₁ (σ v) :=
      Finset.sum_lt_sum (fun v _ => hdom v) ⟨c, Finset.mem_univ c, hlt⟩
    _ = ∑ v : V, g₁ v := Fintype.sum_equiv σ.toEquiv _ _ fun _ => rfl

private theorem pathGraph_neighborSum_odd_center_le_one {k : ℕ} {f₁ f₂ : Fin (2 * k + 1) → ℕ}
    (h2 : ∀ v, f₂ v ≤ 1) (hdisj : ∀ v, f₁ v = 0 ∨ f₂ v = 0)
    (hsym : ∀ v, v ≠ ⟨k, by omega⟩ → f₁ v = f₂ (TauCeti.pathGraphRevIso (2 * k + 1) v)) :
    neighborSum (SimpleGraph.pathGraph (2 * k + 1)) f₂ ⟨k, by omega⟩ ≤ 1 := by
  classical
  by_cases hk : k = 0
  · subst hk
    simp only [neighborSum_eq_sum_ite]
    simp
  · set c : Fin (2 * k + 1) := ⟨k, by omega⟩
    set uL : Fin (2 * k + 1) := ⟨k - 1, by omega⟩
    set uR : Fin (2 * k + 1) := ⟨k + 1, by omega⟩
    have hne : uL ≠ uR := by
      intro h; have := congrArg Fin.val h; dsimp only [uL, uR] at this; omega
    have hfilt : (Finset.univ.filter fun u : Fin (2 * k + 1) =>
        (SimpleGraph.pathGraph (2 * k + 1)).Adj c u) = {uL, uR} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c, uL, uR]
      omega
    rw [neighborSum_eq_sum_filter, hfilt, Finset.sum_pair hne]
    have hrev : TauCeti.pathGraphRevIso (2 * k + 1) uR = uL := by
      ext; simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev, uL, uR]; omega
    have huR_ne : uR ≠ c := by
      intro h; have := congrArg Fin.val h; dsimp only [uR, c] at this; omega
    have heq : f₁ uR = f₂ uL := by simpa [hrev] using hsym uR huR_ne
    have hdisjR := hdisj uR
    have h2L := h2 uL
    have h2R := h2 uR
    omega

/-- On every odd path `P_{2k+1}` with full-board budget `k + 1 ≤ T`, Lata has a strict winning
strategy in Micro Aggression (`main.tex:1018-1024`, strengthening the Path Lemma on odd paths and
yielding the `P_5` win remark at `main.tex:1033`). -/
theorem lata_winningStrategy_microAggression_odd_path {k T : ℕ} (hT : k + 1 ≤ T) :
    HasMicroWinningStrategy (SimpleGraph.pathGraph (2 * k + 1)) T T .lata := by
  set σ := TauCeti.pathGraphRevIso (2 * k + 1)
  set c : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hσc : σ c = c := by ext; simp [σ, TauCeti.pathGraphRevIso_apply, Fin.val_rev, c]; omega
  have hσ_ne : ∀ v : Fin (2 * k + 1), v ≠ c → σ v ≠ v := by
    intro v hv h
    apply hv; ext
    have := congrArg Fin.val h
    simp [σ, TauCeti.pathGraphRevIso_apply, Fin.val_rev, c] at this ⊢; omega
  have hσ_nadj : ∀ v : Fin (2 * k + 1), ¬ (SimpleGraph.pathGraph (2 * k + 1)).Adj v (σ v) := by
    intro v hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp [σ, TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hadj; omega
  -- Lata opens at the center `c`
  refine .moveOwn c 1 ⟨rfl, rfl⟩ (by simp [legalTroops_true_iff]; omega) ?_
  simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  -- Mirroring loop on the remaining `2 * k` vertices via `emptyVertexCount` induction
  suffices hloop : ∀ (e : ℕ) (f₁ f₂ : Fin (2 * k + 1) → ℕ) (tl tr : ℕ),
      emptyVertexCount f₁ f₂ = e →
      f₁ c = 1 → f₂ c = 0 →
      (∀ v, f₁ v ≤ 1) → (∀ v, f₂ v ≤ 1) → (∀ v, f₁ v = 0 ∨ f₂ v = 0) →
      (∀ v, v ≠ c → f₁ v = f₂ (σ v)) →
      e ≤ 2 * tl → e ≤ 2 * tr →
      PlacementGoal (SimpleGraph.pathGraph (2 * k + 1)) true
        (fun g₁ g₂ => boardOutcome g₁ g₂ = .lataWin) .lata .raj none false f₁ f₂ tl tr by
    have he0 : emptyVertexCount (placeAt (fun _ => 0) c 1) (fun _ => 0) = 2 * k := by
      rw [emptyVertexCount_eq_card_filter]
      have hfilt : (Finset.univ.filter fun v : Fin (2 * k + 1) =>
          placeAt (fun _ => 0) c 1 v = 0 ∧ (fun _ => 0) v = 0) = Finset.univ.erase c := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        by_cases hvc : v = c
        · subst hvc; simp
        · simp [placeAt_apply, hvc]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      omega
    exact hloop (2 * k) _ _ (T - 1) T he0 (by simp) rfl
      (fun v => by by_cases h : v = c <;> simp [placeAt_apply, h]) (fun _ => Nat.zero_le 1)
      (fun _ => Or.inr rfl) (fun v hv => by simp [placeAt_apply, hv]) (by omega) (by omega)
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro f₁ f₂ tl tr he hfc1 hfc2 h1 h2 hdisj hsym htle htre
    by_cases he0 : e = 0
    · have hno : ∀ rem, ¬ CanPlace f₁ f₂ rem := by
        intro rem ⟨_, v, hv⟩
        have hpos : 0 < emptyVertexCount f₁ f₂ :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, hv.2⟩⟩
        omega
      refine .pass (hno _) (.toAttack (hno _) ?_)
      have hns_c : neighborSum (SimpleGraph.pathGraph (2 * k + 1)) f₂ c ≤ 1 :=
        pathGraph_neighborSum_odd_center_le_one h2 hdisj hsym
      have hdom : ∀ v, f₂ v ≤ f₁ (σ v) := by
        intro v
        by_cases hvc : v = c
        · subst hvc; rw [hfc2]; exact Nat.zero_le _
        · have hne : σ v ≠ c := fun h => hvc (by rw [← hσc, ← h, pathGraphRevIso_invol])
          have := hsym (σ v) hne
          rw [pathGraphRevIso_invol] at this; omega
      have hatt := attackGoal_micro_mirror_lata σ (pathGraphRevIso_invol (2 * k + 1))
        (fun v => v = c) h1 h2 hdom (fun v _ => hσ_nadj v)
        (fun a b v ha1 hblef hv hvn => by
          subst hv
          have hle := neighborSum_mono (SimpleGraph.pathGraph (2 * k + 1)) hblef c
          have h1' := ha1 c
          have h2' := hvn.2
          have h1pos := hvn.1
          omega) .raj
      refine hatt.mono fun g₁ g₂ ⟨hg1, hg2, hgle, hgdom, hgkeep⟩ => ?_
      have hgc1 : g₁ c = 1 := by rw [hgkeep c rfl, hfc1]
      have hgc2 : g₂ c = 0 := by have := hgle c; omega
      exact boardOutcome_of_le_one_gt
        (sum_lt_of_dom_iso_extra σ hg1 hg2 hgdom (by rw [hσc]; omega))
    · have hcanR : CanPlace f₁ f₂ (budgetOf .raj tl tr) := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < emptyVertexCount f₁ f₂)
        rcases Finset.mem_filter.mp hv with ⟨_, h1v, h2v⟩
        exact ⟨by simp; omega, v, h1v, h2v⟩
      refine .moveOpp hcanR fun v kv hv hkv => ?_
      simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hkv
      obtain ⟨rfl, _⟩ := hkv
      simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj]
      have hvc : v ≠ c := fun h => by subst h; have := hv.1; omega
      have hσv_ne_v : σ v ≠ v := hσ_ne v hvc
      have hσv_ne_c : σ v ≠ c := fun h => hvc (by rw [← hσc, ← h, pathGraphRevIso_invol])
      have hσv_emp : IsEmptyVertex f₁ (placeAt f₂ v 1) (σ v) := by
        refine ⟨?_, ?_⟩
        · rw [hsym (σ v) hσv_ne_c, pathGraphRevIso_invol]; exact hv.2
        · rw [placeAt_of_ne _ hσv_ne_v]
          have := hsym v hvc; rw [← this]; exact hv.1
      -- Lata mirrors at `σ v`
      have htl_pos : 1 ≤ tl := by omega
      refine .moveOwn (σ v) 1 hσv_emp (by simp [legalTroops_true_iff, htl_pos]) ?_
      simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata]
      have he' : emptyVertexCount (placeAt f₁ (σ v) 1) (placeAt f₂ v 1) = e - 2 := by
        simp only [emptyVertexCount_eq_card_filter] at he ⊢
        have hv_mem : v ∈ Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, hv.2⟩
        have hσv_mem : σ v ∈ (Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0)).erase v := by
          refine Finset.mem_erase.mpr ⟨hσv_ne_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · exact hσv_emp.1
          · have := hσv_emp.2; rwa [placeAt_of_ne _ hσv_ne_v] at this
        have hfilt : (Finset.univ.filter fun u =>
              placeAt f₁ (σ v) 1 u = 0 ∧ placeAt f₂ v 1 u = 0) =
            ((Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase v).erase (σ v) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hu1 : u = σ v
          · subst hu1; simp [placeAt_apply]
          · by_cases hu2 : u = v
            · subst hu2; simp [placeAt_apply]
            · simp [hu1, hu2, placeAt_of_ne _ hu1, placeAt_of_ne _ hu2]
        rw [hfilt, Finset.card_erase_of_mem hσv_mem, Finset.card_erase_of_mem hv_mem, he]
        omega
      refine ih (e - 2) (by omega) _ _ (tl - 1) (tr - 1) he'
        (by rw [placeAt_of_ne _ hσv_ne_c.symm, hfc1])
        (by rw [placeAt_of_ne _ hvc.symm, hfc2])
        (fun u => by by_cases h : u = σ v <;> simp [placeAt_apply, h, h1 u])
        (fun u => by by_cases h : u = v <;> simp [placeAt_apply, h, h2 u])
        (fun u => by
          by_cases hu1 : u = σ v
          · subst hu1; right; exact hσv_emp.2
          · by_cases hu2 : u = v
            · subst hu2; left; rw [placeAt_of_ne _ hu1]; exact hv.1
            · rw [placeAt_of_ne _ hu1, placeAt_of_ne _ hu2]; exact hdisj u)
        (fun u hu => by
          by_cases hu1 : u = σ v
          · subst hu1; rw [pathGraphRevIso_invol]; simp
          · by_cases hu2 : u = v
            · rw [hu2, placeAt_of_ne _ (hu2 ▸ hu1), placeAt_of_ne _ hσv_ne_v]
              exact hsym v hvc
            · have hsu : σ u ≠ v := fun h => hu1 (by rw [← h, pathGraphRevIso_invol])
              rw [placeAt_of_ne _ hu1, placeAt_of_ne _ hsu]; exact hsym u hu)
        (by omega) (by omega)

/-- Explicit remark (`main.tex:1033`): Lata has a winning strategy in Micro Aggression on `P_5`
for every full-board budget `3 ≤ T`. -/
theorem lata_winningStrategy_microAggression_path5 {T : ℕ} (hT : 3 ≤ T) :
    HasMicroWinningStrategy (SimpleGraph.pathGraph 5) T T .lata :=
  lata_winningStrategy_microAggression_odd_path (k := 2) hT

/-- On every even path `P_{2k}` with full-board budget `k ≤ T`, Lata has a drawing strategy in
Micro Aggression (`main.tex:1018-1024`). -/
theorem lata_drawingStrategy_microAggression_even_path {k T : ℕ} (hT : k ≤ T) :
    HasMicroDrawingStrategy (SimpleGraph.pathGraph (2 * k)) T T .lata := by
  by_cases hk0 : k = 0
  · subst hk0
    have hno : ∀ rem, ¬ CanPlace (fun _ : Fin 0 => 0) (fun _ => 0) rem := fun _ ⟨_, v, _⟩ => v.elim0
    refine .pass (hno _) (.toAttack (hno _) ?_)
    refine .done (fun v => v.elim0) (fun v => v.elim0) ?_
    simp [boardOutcome_eq_ite, territories_eq_card_filter, totalTroops_eq_sum]
  · set σ := TauCeti.pathGraphRevIso (2 * k)
    have hσ_ne : ∀ v : Fin (2 * k), σ v ≠ v := by
      intro v h
      have := congrArg Fin.val h
      simp [σ, TauCeti.pathGraphRevIso_apply, Fin.val_rev] at this; omega
    set mL : Fin (2 * k) := ⟨k - 1, by omega⟩
    set mR : Fin (2 * k) := ⟨k, by omega⟩
    have hσmL : σ mL = mR := by
      ext; simp [σ, TauCeti.pathGraphRevIso_apply, Fin.val_rev, mL, mR]; omega
    have hσmR : σ mR = mL := by rw [← hσmL, pathGraphRevIso_invol]
    have hadj_cross : ∀ v : Fin (2 * k),
        (SimpleGraph.pathGraph (2 * k)).Adj v (σ v) → v = mL ∨ v = mR := by
      intro v hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      simp only [σ, TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hadj
      rcases hadj with h | h
      · left; ext; simp [mL]; omega
      · right; ext; simp [mR]; omega
    -- Helper: terminal antisymmetric board on `P_{2k}` with Lata attacking first
    have hterm_even : ∀ f₁ f₂ : Fin (2 * k) → ℕ,
        (∀ v, f₁ v ≤ 1) → (∀ v, f₂ v ≤ 1) → (∀ v, f₁ v = 0 ∨ f₂ v = 0) →
        (∀ v, f₁ v = f₂ (σ v)) →
        AttackGoal (SimpleGraph.pathGraph (2 * k))
          (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin) .lata .lata f₁ f₂ := by
      intro f₁ f₂ h1 h2 hdisj hsym
      have hdom : ∀ v, f₂ v ≤ f₁ (σ v) := fun v => by
        have := hsym (σ v); rw [pathGraphRevIso_invol] at this; omega
      have hclear_cross : ∀ m : Fin (2 * k), (m = mL ∨ m = mR) →
          IsVulnerableTo (SimpleGraph.pathGraph (2 * k)) .lata f₁ f₂ m →
          AttackGoal (SimpleGraph.pathGraph (2 * k))
            (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin) .lata .lata f₁ f₂ := by
        intro m hm hv
        refine .moveOwn m hv ?_
        simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
        have hdom' : ∀ v, clearAt f₂ m v ≤ f₁ (σ v) := fun v => by
          by_cases hvm : v = m
          · subst hvm; simp
          · rw [clearAt_of_ne _ hvm]; exact hdom v
        have h2' : ∀ v, clearAt f₂ m v ≤ 1 := fun v => by
          by_cases hvm : v = m
          · subst hvm; simp
          · rw [clearAt_of_ne _ hvm]; exact h2 v
        have hnc' : ∀ v, IsVulnerableTo (SimpleGraph.pathGraph (2 * k)) .raj f₁ (clearAt f₂ m) v →
            ¬ (SimpleGraph.pathGraph (2 * k)).Adj v (σ v) := by
          intro v hvr hadj
          have hvm_cases := hadj_cross v hadj
          have hfm_pos : 0 < f₂ m := hv.1
          have hf1m : f₁ m = 0 := (hdisj m).resolve_right (by omega)
          have hσm_eq : v = σ m := by
            rcases hm with rfl | rfl <;> rcases hvm_cases with rfl | rfl
            · exact (by have := hvr.1; omega)
            · exact hσmL.symm
            · exact hσmR.symm
            · exact (by have := hvr.1; omega)
          subst hσm_eq
          -- `σ m` has neighbor `m` with `clearAt f₂ m m = 0`, so its neighbor sum is `≤ 1`
          have hns_le1 : neighborSum (SimpleGraph.pathGraph (2 * k)) (clearAt f₂ m) (σ m) ≤ 1 := by
            classical
            rw [neighborSum_eq_sum_filter]
            set w0 : Fin (2 * k) :=
              if m = mL then ⟨min (k + 1) (2 * k - 1), by omega⟩ else ⟨k - 2, by omega⟩
            have hmne : mR ≠ mL := by
              intro h; have := congrArg Fin.val h; dsimp only [mR, mL] at this; omega
            have hsub : (Finset.univ.filter fun u : Fin (2 * k) =>
                (SimpleGraph.pathGraph (2 * k)).Adj (σ m) u) ⊆
                ({m, w0} : Finset (Fin (2 * k))) := by
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj,
                Finset.mem_insert, Finset.mem_singleton] at hu ⊢
              rcases hm with rfl | rfl
              · rw [hσmL] at hu
                have hw0 : w0 = ⟨min (k + 1) (2 * k - 1), by omega⟩ := by simp [w0]
                rcases hu with h | h
                · right; rw [hw0]; ext; simp [mR] at h ⊢; omega
                · left; ext; simp [mR, mL] at h ⊢; omega
              · rw [hσmR] at hu
                have hw0 : w0 = ⟨k - 2, by omega⟩ := by simp [w0, hmne]
                rcases hu with h | h
                · left; ext; simp [mL, mR] at h ⊢; omega
                · right; rw [hw0]; ext; simp [mL] at h ⊢; omega
            have hle_sum := Finset.sum_le_sum_of_subset hsub (f := clearAt f₂ m)
            by_cases hmw : m = w0
            · have hpair : ({m, w0} : Finset (Fin (2 * k))) = {w0} := by
                rw [hmw, Finset.pair_eq_singleton]
              rw [hpair, Finset.sum_singleton] at hle_sum
              have := h2' w0; omega
            · rw [Finset.sum_pair hmw, clearAt_self, zero_add] at hle_sum
              have := h2' w0; omega
          have h1v := h1 (σ m)
          have := hvr.1; have := hvr.2; omega
        have hatt := attackGoal_micro_mirror_lata σ (pathGraphRevIso_invol (2 * k))
          (fun _ => False) h1 h2' hdom' hnc' (fun _ _ _ _ _ hf => hf.elim) .raj
        exact hatt.mono fun g₁ g₂ ⟨hg1, hg2, _, hgdom, _⟩ =>
          boardOutcome_of_le_one_ge hg1 hg2 (sum_le_of_dom_iso σ hg1 hg2 hgdom)
      by_cases hvL : IsVulnerableTo (SimpleGraph.pathGraph (2 * k)) .lata f₁ f₂ mL
      · exact hclear_cross mL (Or.inl rfl) hvL
      · by_cases hvR : IsVulnerableTo (SimpleGraph.pathGraph (2 * k)) .lata f₁ f₂ mR
        · exact hclear_cross mR (Or.inr rfl) hvR
        · have hnc : ∀ v, IsVulnerableTo (SimpleGraph.pathGraph (2 * k)) .raj f₁ f₂ v →
              ¬ (SimpleGraph.pathGraph (2 * k)).Adj v (σ v) := by
            intro v hvr hadj
            have hvm : IsVulnerableTo (SimpleGraph.pathGraph (2 * k)) .lata f₁ f₂ (σ v) := by
              have h1v : f₁ v = f₂ (σ v) := hsym v
              have hns : neighborSum (SimpleGraph.pathGraph (2 * k)) f₂ v =
                  neighborSum (SimpleGraph.pathGraph (2 * k)) f₁ (σ v) := by
                have hfun : (fun u => f₁ (σ u)) = f₂ := by
                  funext u; rw [hsym (σ u), pathGraphRevIso_invol]
                rw [← hfun, neighborSum_comp_iso σ f₁ v]
              exact ⟨by rw [← h1v]; exact hvr.1, by rw [← h1v, ← hns]; exact hvr.2⟩
            rcases hadj_cross v hadj with rfl | rfl
            · rw [hσmL] at hvm; exact hvR hvm
            · rw [hσmR] at hvm; exact hvL hvm
          have hatt := attackGoal_micro_mirror_lata σ (pathGraphRevIso_invol (2 * k))
            (fun _ => False) h1 h2 hdom hnc (fun _ _ _ _ _ hf => hf.elim) .lata
          exact hatt.mono fun g₁ g₂ ⟨hg1, hg2, _, hgdom, _⟩ =>
            boardOutcome_of_le_one_ge hg1 hg2 (sum_le_of_dom_iso σ hg1 hg2 hgdom)
    -- Placement phase induction on `emptyVertexCount f₁ f₂` (both Lata-turn and Raj-turn states)
    suffices hplace : ∀ (e : ℕ) (f₁ f₂ : Fin (2 * k) → ℕ) (tl tr : ℕ),
        emptyVertexCount f₁ f₂ = e →
        (∀ v, f₁ v ≤ 1) → (∀ v, f₂ v ≤ 1) → (∀ v, f₁ v = 0 ∨ f₂ v = 0) →
        (((∀ v, f₁ v = f₂ (σ v)) ∧ e ≤ 2 * tl ∧ e ≤ 2 * tr) →
          PlacementGoal (SimpleGraph.pathGraph (2 * k)) true
            (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin) .lata .lata none false f₁ f₂ tl tr) ∧
        (∀ u₀ : Fin (2 * k), f₁ u₀ = 1 → f₂ u₀ = 0 → IsEmptyVertex f₁ f₂ (σ u₀) →
          (∀ v, v ≠ u₀ → v ≠ σ u₀ → f₁ v = f₂ (σ v)) →
          e ≤ 2 * tl + 1 → e + 1 ≤ 2 * tr →
          PlacementGoal (SimpleGraph.pathGraph (2 * k)) true
            (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin) .lata .raj none false f₁ f₂ tl tr) by
      have he0 : emptyVertexCount (fun _ : Fin (2 * k) => 0) (fun _ => 0) = 2 * k := by
        simp [emptyVertexCount_eq_card_filter]
      exact (hplace (2 * k) _ _ T T he0 (fun _ => Nat.zero_le 1) (fun _ => Nat.zero_le 1)
        (fun _ => Or.inl rfl)).1 ⟨fun _ => rfl, by omega, by omega⟩
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro f₁ f₂ tl tr he h1 h2 hdisj
      constructor
      · -- Lata's turn on a perfectly antisymmetric board
        rintro ⟨hsym, htle, htre⟩
        by_cases he0 : e = 0
        · have hno : ∀ rem, ¬ CanPlace f₁ f₂ rem := by
            intro rem ⟨_, v, hv⟩
            have hpos : 0 < emptyVertexCount f₁ f₂ :=
              Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, hv.2⟩⟩
            omega
          exact .pass (hno _) (.toAttack (hno _) (hterm_even f₁ f₂ h1 h2 hdisj hsym))
        · obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < emptyVertexCount f₁ f₂)
          rcases Finset.mem_filter.mp hu₀_mem with ⟨_, hu0_1, hu0_2⟩
          have htl_pos : 1 ≤ tl := by omega
          refine .moveOwn u₀ 1 ⟨hu0_1, hu0_2⟩ (by simp [legalTroops_true_iff, htl_pos]) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata]
          have he' : emptyVertexCount (placeAt f₁ u₀ 1) f₂ = e - 1 := by
            simp only [emptyVertexCount_eq_card_filter] at he ⊢
            have hfilt : (Finset.univ.filter fun u => placeAt f₁ u₀ 1 u = 0 ∧ f₂ u = 0) =
                (Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase u₀ := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hu : u = u₀
              · subst hu; simp
              · simp [hu, placeAt_of_ne _ hu]
            rw [hfilt, Finset.card_erase_of_mem hu₀_mem, he]
          have hσu0_emp : IsEmptyVertex (placeAt f₁ u₀ 1) f₂ (σ u₀) := by
            refine ⟨?_, ?_⟩
            · rw [placeAt_of_ne _ (hσ_ne u₀), hsym (σ u₀), pathGraphRevIso_invol]; exact hu0_2
            · have := hsym u₀; rw [← this]; exact hu0_1
          exact (ih (e - 1) (by omega) (placeAt f₁ u₀ 1) f₂ (tl - 1) tr he'
            (fun u => by by_cases h : u = u₀ <;> simp [placeAt_apply, h, h1 u]) h2
            (fun u => by
              by_cases h : u = u₀
              · subst h; right; exact hu0_2
              · rw [placeAt_of_ne _ h]; exact hdisj u)).2 u₀
            (by simp) hu0_2 hσu0_emp
            (fun v hv1 _ => by rw [placeAt_of_ne _ hv1]; exact hsym v) (by omega) (by omega)
      · -- Raj's turn with unique unpaired Lata vertex `u₀` (whose mirror `σ u₀` is empty)
        intro u₀ hu0_1 hu0_2 hσu0_emp hsym htle htre
        have hpos_e : 0 < e := by
          rw [← he]
          exact Finset.card_pos.mpr ⟨σ u₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hσu0_emp.1, hσu0_emp.2⟩⟩
        have hcanR : CanPlace f₁ f₂ (budgetOf .raj tl tr) :=
          ⟨by simp; omega, σ u₀, hσu0_emp⟩
        refine .moveOpp hcanR fun w kw hw hkw => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hkw
        obtain ⟨rfl, _⟩ := hkw
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj]
        have hw_mem : w ∈ Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw.1, hw.2⟩
        by_cases hwm : w = σ u₀
        · -- Raj closed `σ u₀`: return to perfectly antisymmetric board on Lata's turn
          subst hwm
          have he' : emptyVertexCount f₁ (placeAt f₂ (σ u₀) 1) = e - 1 := by
            simp only [emptyVertexCount_eq_card_filter] at he ⊢
            have hfilt : (Finset.univ.filter fun u => f₁ u = 0 ∧ placeAt f₂ (σ u₀) 1 u = 0) =
                (Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase (σ u₀) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hu : u = σ u₀
              · subst hu; simp
              · simp [hu, placeAt_of_ne _ hu]
            rw [hfilt, Finset.card_erase_of_mem hw_mem, he]
          exact (ih (e - 1) (by omega) f₁ (placeAt f₂ (σ u₀) 1) tl (tr - 1) he' h1
            (fun u => by by_cases h : u = σ u₀ <;> simp [placeAt_apply, h, h2 u])
            (fun u => by
              by_cases h : u = σ u₀
              · subst h; left; exact hσu0_emp.1
              · rw [placeAt_of_ne _ h]; exact hdisj u)).1
            ⟨fun v => by
              by_cases hv1 : v = u₀
              · subst hv1; simp [hu0_1]
              · by_cases hv2 : v = σ u₀
                · subst hv2; rw [pathGraphRevIso_invol, placeAt_of_ne _ (hσ_ne u₀).symm, hu0_2]
                  exact hσu0_emp.1
                · have hsv : σ v ≠ σ u₀ := fun h => hv1 (σ.injective h)
                  rw [placeAt_of_ne _ hsv]; exact hsym v hv1 hv2,
              by omega, by omega⟩
        · -- Raj played `w ≠ σ u₀`: Lata mirrors at `σ w` (which is empty and ≠ u₀, ≠ σ u₀, ≠ w)
          have hw_ne_u0 : w ≠ u₀ := fun h => by subst h; have := hw.1; omega
          have hσw_ne_u0 : σ w ≠ u₀ := fun h => hwm (by rw [← h, pathGraphRevIso_invol])
          have hσw_ne_σu0 : σ w ≠ σ u₀ := fun h => hw_ne_u0 (σ.injective h)
          have hσw_ne_w : σ w ≠ w := hσ_ne w
          have hσw_emp : IsEmptyVertex f₁ (placeAt f₂ w 1) (σ w) := by
            refine ⟨?_, ?_⟩
            · rw [hsym (σ w) hσw_ne_u0 hσw_ne_σu0, pathGraphRevIso_invol]; exact hw.2
            · rw [placeAt_of_ne _ hσw_ne_w]
              have := hsym w hw_ne_u0 hwm; rw [← this]; exact hw.1
          have h3_le_e : 3 ≤ e := by
            have hsub : ({σ u₀, w, σ w} : Finset (Fin (2 * k))) ⊆
                Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσu0_emp.1, hσu0_emp.2⟩
              · exact hw_mem
              · have h2' := hσw_emp.2; rw [placeAt_of_ne _ hσw_ne_w] at h2'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσw_emp.1, h2'⟩
            have hcard : ({σ u₀, w, σ w} : Finset (Fin (2 * k))).card = 3 := by
              have h1' : σ u₀ ∉ ({w, σ w} : Finset (Fin (2 * k))) := by
                simp [Ne.symm hwm, Ne.symm hσw_ne_σu0]
              have h2' : w ∉ ({σ w} : Finset (Fin (2 * k))) := by simp [Ne.symm hσw_ne_w]
              rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2',
                Finset.card_singleton]
            have := Finset.card_le_card hsub
            change (Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0)).card = e at he
            omega
          have htl_pos : 1 ≤ tl := by omega
          refine .moveOwn (σ w) 1 hσw_emp (by simp [legalTroops_true_iff, htl_pos]) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata]
          have he' : emptyVertexCount (placeAt f₁ (σ w) 1) (placeAt f₂ w 1) = e - 2 := by
            simp only [emptyVertexCount_eq_card_filter] at he ⊢
            have hσw_mem : σ w ∈ (Finset.univ.filter (fun u => f₁ u = 0 ∧ f₂ u = 0)).erase w := by
              refine Finset.mem_erase.mpr
                ⟨hσw_ne_w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
              · exact hσw_emp.1
              · have := hσw_emp.2; rwa [placeAt_of_ne _ hσw_ne_w] at this
            have hfilt : (Finset.univ.filter fun u =>
                  placeAt f₁ (σ w) 1 u = 0 ∧ placeAt f₂ w 1 u = 0) =
                ((Finset.univ.filter fun u => f₁ u = 0 ∧ f₂ u = 0).erase w).erase (σ w) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hu1 : u = σ w
              · subst hu1; simp [placeAt_apply]
              · by_cases hu2 : u = w
                · subst hu2; simp [placeAt_apply]
                · simp [hu1, hu2, placeAt_of_ne _ hu1, placeAt_of_ne _ hu2]
            rw [hfilt, Finset.card_erase_of_mem hσw_mem, Finset.card_erase_of_mem hw_mem, he]
            omega
          exact (ih (e - 2) (by omega) (placeAt f₁ (σ w) 1) (placeAt f₂ w 1) (tl - 1) (tr - 1) he'
            (fun u => by by_cases h : u = σ w <;> simp [placeAt_apply, h, h1 u])
            (fun u => by by_cases h : u = w <;> simp [placeAt_apply, h, h2 u])
            (fun u => by
              by_cases hu1 : u = σ w
              · subst hu1; right; exact hσw_emp.2
              · by_cases hu2 : u = w
                · subst hu2; left; rw [placeAt_of_ne _ hu1]; exact hw.1
                · rw [placeAt_of_ne _ hu1, placeAt_of_ne _ hu2]; exact hdisj u)).2 u₀
            (by rw [placeAt_of_ne _ hσw_ne_u0.symm, hu0_1])
            (by rw [placeAt_of_ne _ hw_ne_u0.symm, hu0_2])
            ⟨by rw [placeAt_of_ne _ hσw_ne_σu0.symm]; exact hσu0_emp.1,
              by rw [placeAt_of_ne _ (Ne.symm hwm)]; exact hσu0_emp.2⟩
            (fun v hv1 hv2 => by
              by_cases hv3 : v = σ w
              · subst hv3; rw [pathGraphRevIso_invol]; simp
              · by_cases hv4 : v = w
                · rw [hv4, placeAt_of_ne _ (hv4 ▸ hv3), placeAt_of_ne _ hσw_ne_w]
                  exact hsym w (hv4 ▸ hv1) (hv4 ▸ hv2)
                · have hsv : σ v ≠ w := fun h => hv3 (by rw [← h, pathGraphRevIso_invol])
                  rw [placeAt_of_ne _ hv3, placeAt_of_ne _ hsv]; exact hsym v hv1 hv2)
            (by omega) (by omega)

/-- Combined Path Lemma (`main.tex:1018-1024`): Lata has a drawing strategy in Micro Aggression on
every path `P_n` under full-board troop budget `(n + 1) / 2 ≤ T`. -/
theorem lata_drawingStrategy_microAggression_pathGraph {n T : ℕ} (hT : (n + 1) / 2 ≤ T) :
    HasMicroDrawingStrategy (SimpleGraph.pathGraph n) T T .lata := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k] at hT ⊢
    exact lata_drawingStrategy_microAggression_even_path (by omega)
  · exact (lata_winningStrategy_microAggression_odd_path (by omega)).mono fun a b h =>
      win_implies_not_loss (p := .lata) h

end

end Papers.arxiv_2406_05742
