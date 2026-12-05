module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.VertexSpan.Metric
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# General Position Polynomials of Standard Graph Families

Section 2, Proposition 2.1 (`prop:examples`, lines 117–142) of `arXiv:2401.05696` (*General
Position Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite) under standard
Lean axioms: exact general position polynomials of complete graphs `K_n`, path graphs `P_n`,
odd and even cycle graphs `C_n`, and complete bipartite graphs `K_{m,n}`.

## Main declarations

- `Papers.arxiv_2401_05696.generalPositionPoly_top_eq`
- `Papers.arxiv_2401_05696.generalPositionPoly_completeGraph`
- `Papers.arxiv_2401_05696.card_le_two_of_isGeneralPositionSet_pathGraph`
- `Papers.arxiv_2401_05696.generalPositionPoly_pathGraph`
- `Papers.arxiv_2401_05696.card_le_three_of_isGeneralPositionSet_cycleGraph`
- `Papers.arxiv_2401_05696.generalPositionPoly_cycleGraph_odd`
- `Papers.arxiv_2401_05696.generalPositionPoly_cycleGraph_even`
- `Papers.arxiv_2401_05696.generalPositionPoly_completeBipartiteGraph`

## Source correspondence

- `main.tex` (Section 2, lines 117–142):
  Proposition 2.1 (`prop:examples`): (i) `generalPositionPoly_completeGraph`,
  (ii) `generalPositionPoly_pathGraph`, (iii) `generalPositionPoly_cycleGraph_odd`,
  (iv) `generalPositionPoly_cycleGraph_even`, (v) `generalPositionPoly_completeBipartiteGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

/-! ### Proposition 2.1: Standard Graph Families -/

section StandardExamples

private lemma sum_X_pow_card_powerset {V : Type*} (A : Finset V) :
    ∑ S ∈ A.powerset, (Polynomial.X : Polynomial ℤ) ^ S.card = (1 + Polynomial.X) ^ A.card := by
  classical
  ext k
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, add_comm (1 : Polynomial ℤ),
    Polynomial.coeff_X_add_one_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : A.powerset.filter (fun S ↦ k = S.card) = A.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, eq_comm]
  rw [h, Finset.card_powersetCard]

/-- The general position polynomial of the complete graph on any finite vertex type `V` is
`(1 + X) ^ Nat.card V`. -/
theorem generalPositionPoly_top_eq {V : Type*} [Finite V] :
    generalPositionPoly (⊤ : SimpleGraph V) = (1 + Polynomial.X) ^ Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [generalPositionPoly_eq_sum_filter, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← sum_X_pow_card_powerset]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simpa using IsClique.isGeneralPositionSet (fun _ _ _ _ h ↦ h)

/-- The general position polynomial of the complete graph on `Fin n` is `(1 + X) ^ n`. -/
theorem generalPositionPoly_completeGraph {n : ℕ} :
    generalPositionPoly (⊤ : SimpleGraph (Fin n)) = (1 + Polynomial.X) ^ n := by
  simpa using (generalPositionPoly_top_eq (V := Fin n))

private lemma exists_lt_lt_of_three_le_card {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : 3 ≤ S.card) : ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1; have ha : a ∈ S := Finset.min'_mem S h1
  let S₁ := S.erase a
  have h2 : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  let b := S₁.min' h2; have hb₁ : b ∈ S₁ := Finset.min'_mem S₁ h2
  have hb : b ∈ S := Finset.mem_of_mem_erase hb₁
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.ne_of_mem_erase hb₁).symm
  have hS₂ : 0 < (S₁.erase b).card := by
    rw [Finset.card_erase_of_mem hb₁, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc₂⟩ := Finset.card_pos.mp hS₂
  have hc₁ : c ∈ S₁ := Finset.mem_of_mem_erase hc₂
  exact ⟨a, b, c, ha, hb, Finset.mem_of_mem_erase hc₁, hab,
    lt_of_le_of_ne (Finset.min'_le S₁ c hc₁) (Finset.ne_of_mem_erase hc₂).symm⟩

private lemma eq_triple_of_card_three {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 3) : ∃ a b c, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_lt_lt_of_three_le_card (le_of_eq hS.symm)
  refine ⟨a, b, c, hab, hbc, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hS, Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc)]),
      Finset.card_pair (ne_of_lt hbc)]

private lemma exists_lt_lt_lt_of_four_le_card {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : 4 ≤ S.card) :
    ∃ a b c d, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ b < c ∧ c < d := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1; have ha : a ∈ S := Finset.min'_mem S h1
  have hS₁ : 3 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, c, d, hb₁, hc₁, hd₁, hbc, hcd⟩ := exists_lt_lt_of_three_le_card hS₁
  have hb : b ∈ S := Finset.mem_of_mem_erase hb₁
  exact ⟨a, b, c, d, ha, hb, Finset.mem_of_mem_erase hc₁, Finset.mem_of_mem_erase hd₁,
    lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.ne_of_mem_erase hb₁).symm, hbc, hcd⟩

/-- Every general position set of `pathGraph n` has cardinality at most `2`. -/
theorem card_le_two_of_isGeneralPositionSet_pathGraph {n : ℕ} {S : Finset (Fin n)}
    (hS : IsGeneralPositionSet (pathGraph n) (S : Set (Fin n))) : S.card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_lt_lt_of_three_le_card hgt
  have hconn : (pathGraph n).Connected :=
    (isTree_pathGraph.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) a.isLt))).connected
  rw [isGeneralPositionSet_iff_dist] at hS
  refine hS ha hc hb (ne_of_lt (hab.trans hbc)) (ne_of_lt hab) (ne_of_gt hbc) ⟨hconn a c, ?_⟩
  rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist]
  have h1 : a.val < b.val := hab; have h2 : b.val < c.val := hbc
  simp only [Nat.dist]; omega

/-- The general position polynomial of `pathGraph n` is `1 + n X + n.choose 2 X^2`. -/
theorem generalPositionPoly_pathGraph {n : ℕ} :
    generalPositionPoly (pathGraph n) =
      1 + (n : ℤ) • Polynomial.X + ((n.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 := by
  classical
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero]
    rw [generalPositionPoly_coeff_eq_card_filter, Finset.filter_eq_empty_iff.mpr (fun S hS ↦ by
      rintro ⟨hgp, hcard⟩; have := card_le_two_of_isGeneralPositionSet_pathGraph hgp; omega)]
    simp

private lemma fin_sub_val_of_le {n : ℕ} {a b : Fin n} (h : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  rw [Fin.val_sub]; have hb := b.isLt; have ha := a.isLt
  rw [show n - a.val + b.val = n + (b.val - a.val) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_val_of_lt {n : ℕ} {a b : Fin n} (h : a.val < b.val) :
    (a - b).val = n + a.val - b.val := by
  rw [Fin.val_sub]; have hb := b.isLt
  rw [show n - b.val + a.val = n + a.val - b.val by omega, Nat.mod_eq_of_lt (by omega)]

private lemma cycleDist_of_lt {n : ℕ} {a b : Fin n} (h : a.val < b.val) :
    cycleDist n a b = min (b.val - a.val) (n + a.val - b.val) := by
  rw [cycleDist_def, fin_sub_val_of_le (le_of_lt h), fin_sub_val_of_lt h]

private lemma cycleDist_eq_sub_of_le_half {n : ℕ} {a b : Fin n} (h : a.val < b.val)
    (hle : b.val - a.val ≤ n / 2) : cycleDist n a b = b.val - a.val := by
  rw [cycleDist_of_lt h]; have hb := b.isLt; exact min_eq_left (by omega)

private lemma cycleDist_eq_wrap_of_le_half {n : ℕ} {a b : Fin n} (h : a.val < b.val)
    (hle : n + a.val - b.val ≤ n / 2) : cycleDist n a b = n + a.val - b.val := by
  rw [cycleDist_of_lt h]; have hb := b.isLt; exact min_eq_right (by omega)

/-- Every general position set of `cycleGraph n` (`n ≥ 3`) has cardinality at most `3`. -/
theorem card_le_three_of_isGeneralPositionSet_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (Fin n)} (hS : IsGeneralPositionSet (cycleGraph n) (S : Set (Fin n))) :
    S.card ≤ 3 := by
  by_contra hgt; push Not at hgt
  obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃, h01, h12, h23⟩ :=
    exists_lt_lt_lt_of_four_le_card hgt
  have hconn : (cycleGraph n).Connected := connected_cycleGraph (by omega)
  rw [isGeneralPositionSet_iff_dist] at hS
  have h01' : v₀.val < v₁.val := h01; have h12' : v₁.val < v₂.val := h12
  have h23' : v₂.val < v₃.val := h23; have hv₃lt := v₃.isLt
  by_cases hsum : v₂.val - v₀.val ≤ n / 2
  · refine hS hv₀ hv₂ hv₁ (ne_of_lt (h01.trans h12)) (ne_of_lt h01) (ne_of_gt h12)
      ⟨hconn v₀ v₂, ?_⟩
    rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph,
      cycleDist_eq_sub_of_le_half h01' (by omega), cycleDist_eq_sub_of_le_half h12' (by omega),
      cycleDist_eq_sub_of_le_half (lt_trans h01' h12') hsum]; omega
  · refine hS hv₂ hv₀ hv₃ (ne_of_gt (h01.trans h12)) (ne_of_lt h23)
      (ne_of_lt (h01.trans (h12.trans h23))) ⟨hconn v₂ v₀, ?_⟩
    rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph,
      cycleDist_eq_sub_of_le_half h23' (by omega), cycleDist_comm v₃ v₀,
      cycleDist_eq_wrap_of_le_half (lt_trans (lt_trans h01' h12') h23') (by omega),
      cycleDist_comm v₂ v₀, cycleDist_eq_wrap_of_le_half (lt_trans h01' h12') (by omega)]; omega

private lemma cycleTriple_not_gp_iff {n : ℕ} (hn : 3 ≤ n) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) :
    ¬ IsGeneralPositionSet (cycleGraph n) ({a, b, c} : Finset (Fin n)) ↔
      n ≤ 2 * (b.val - a.val) ∨ n ≤ 2 * (c.val - b.val) ∨ n ≤ 2 * (n + a.val - c.val) := by
  have hconn : (cycleGraph n).Connected := connected_cycleGraph (by omega)
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
  have h_ab : cycleDist n a b = min (b.val - a.val) (n + a.val - b.val) := cycleDist_of_lt hab'
  have h_bc : cycleDist n b c = min (c.val - b.val) (n + b.val - c.val) := cycleDist_of_lt hbc'
  have h_ac : cycleDist n a c = min (c.val - a.val) (n + a.val - c.val) :=
    cycleDist_of_lt (lt_trans hab' hbc')
  have h_ba : cycleDist n b a = min (b.val - a.val) (n + a.val - b.val) := by
    rw [cycleDist_comm, h_ab]
  have h_cb : cycleDist n c b = min (c.val - b.val) (n + b.val - c.val) := by
    rw [cycleDist_comm, h_bc]
  have h_ca : cycleDist n c a = min (c.val - a.val) (n + a.val - c.val) := by
    rw [cycleDist_comm, h_ac]
  rw [isGeneralPositionSet_iff_dist]
  constructor
  · intro hnot; push Not at hnot
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw, _, hdist⟩ := hnot
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv hw
    rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph] at hdist
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      (try exact absurd rfl huv) <;> (try exact absurd rfl huw) <;>
      (try exact absurd rfl hvw) <;>
      (simp only [h_ab, h_bc, h_ac, h_ba, h_cb, h_ca] at hdist; omega)
  · intro hgap hgp
    have ha_m : a ∈ (({a, b, c} : Finset (Fin n)) : Set (Fin n)) := by simp
    have hb_m : b ∈ (({a, b, c} : Finset (Fin n)) : Set (Fin n)) := by simp
    have hc_m : c ∈ (({a, b, c} : Finset (Fin n)) : Set (Fin n)) := by simp
    rcases hgap with h1 | h2 | h3
    · refine hgp hb_m ha_m hc_m (ne_of_gt hab) (ne_of_lt hbc) (ne_of_lt (hab.trans hbc))
        ⟨hconn b a, ?_⟩
      rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph, h_bc, h_ca, h_ba]; omega
    · refine hgp hc_m hb_m ha_m (ne_of_gt hbc) (ne_of_gt (hab.trans hbc)) (ne_of_gt hab)
        ⟨hconn c b, ?_⟩
      rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph, h_ca, h_ab, h_cb]; omega
    · refine hgp ha_m hc_m hb_m (ne_of_lt (hab.trans hbc)) (ne_of_lt hab) (ne_of_gt hbc)
        ⟨hconn a c, ?_⟩
      rw [dist_cycleGraph, dist_cycleGraph, dist_cycleGraph, h_ab, h_bc, h_ac]; omega

private def finShift (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩

private lemma finShift_val {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    (finShift n k).val = k := Nat.mod_eq_of_lt hk

private lemma cycleGap_strict_bij {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (hm : 2 * m < n)
    [DecidablePred (fun S : Finset (Fin n) ↦
      ∃ u : Fin n, ∃ s r : ℕ, 1 ≤ s ∧ s < r ∧ r ≤ m ∧
        S = {u, u + finShift n s, u + finShift n r})] :
    ((Finset.univ : Finset (Fin n)).powersetCard 3 |>.filter (fun S : Finset (Fin n) ↦
      ∃ u : Fin n, ∃ s r : ℕ, 1 ≤ s ∧ s < r ∧ r ≤ m ∧
        S = {u, u + finShift n s, u + finShift n r})).card = n * m.choose 2 := by
  let dom := (Finset.univ : Finset (Fin n)) ×ˢ ((Finset.Icc 1 m).powersetCard 2)
  have hdom_card : dom.card = n * m.choose 2 := by
    simp [dom, Finset.card_product, Finset.card_powersetCard, Nat.card_Icc]
  have hshift_ne : ∀ (u : Fin n) {k : ℕ}, 1 ≤ k → k ≤ m → u ≠ u + finShift n k :=
    fun u k hk1 hkm h ↦ by
      have hv := congrArg (fun z : Fin n ↦ (z - u).val) h.symm
      rw [add_sub_cancel_left, sub_self, Fin.val_zero, finShift_val (by omega)] at hv; omega
  have hgap_unique : ∀ (u : Fin n) (s r : ℕ), 1 ≤ s → s < r → r ≤ m →
      let S : Finset (Fin n) := {u, u + finShift n s, u + finShift n r}
      ∀ x ∈ S, (∀ y ∈ S, y ≠ x → (y - x).val ≤ m) ↔ x = u := by
    intro u s r hs hsr hrm S x hx
    have hback : ∀ k, 1 ≤ k → k ≤ m → (u - (u + finShift n k)).val = n - k := fun k hk1 hkm ↦ by
      rw [sub_add_cancel_left, Fin.val_neg]
      have hk := finShift_val (by omega : k < n)
      split_ifs with h0
      · have hv := congrArg Fin.val h0; rw [hk, Fin.val_zero] at hv; omega
      · rw [hk]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨fun _ ↦ rfl, fun _ y hy hne_y ↦ ?_⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne_y
      · rw [add_sub_cancel_left, finShift_val (by omega)]; omega
      · rw [add_sub_cancel_left, finShift_val (by omega)]; omega
    · refine ⟨fun hall ↦ ?_, fun h ↦ absurd h (hshift_ne u (by omega) (by omega)).symm⟩
      have := hall u (by simp [S]) (hshift_ne u (by omega) (by omega))
      rw [hback s (by omega) (by omega)] at this; omega
    · refine ⟨fun hall ↦ ?_, fun h ↦ absurd h (hshift_ne u (by omega) (by omega)).symm⟩
      have := hall u (by simp [S]) (hshift_ne u (by omega) (by omega))
      rw [hback r (by omega) (by omega)] at this; omega
  let mk : Fin n × Finset ℕ → Finset (Fin n) := fun p ↦
    {p.1} ∪ p.2.image (fun k ↦ p.1 + finShift n k)
  have hparse : ∀ {u A}, (u, A) ∈ dom →
      ∃ s r, 1 ≤ s ∧ s < r ∧ r ≤ m ∧ A = {s, r} ∧
        mk (u, A) = {u, u + finShift n s, u + finShift n r} := by
    intro u A hp
    simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
      true_and] at hp
    obtain ⟨s, r, hsr, hA⟩ := Finset.card_eq_two.mp hp.2
    rcases lt_or_gt_of_ne hsr with hlt | hlt
    · exact ⟨s, r, (Finset.mem_Icc.mp (hp.1 (hA ▸ by simp))).1, hlt,
        (Finset.mem_Icc.mp (hp.1 (hA ▸ by simp))).2, hA, by rw [hA]; ext x; simp [mk]⟩
    · rw [Finset.pair_comm] at hA
      exact ⟨r, s, (Finset.mem_Icc.mp (hp.1 (hA ▸ by simp))).1, hlt,
        (Finset.mem_Icc.mp (hp.1 (hA ▸ by simp))).2, hA, by rw [hA]; ext x; simp [mk]⟩
  rw [← hdom_card]; symm
  refine Finset.card_bij (fun p _ ↦ mk p) ?_ ?_ ?_
  · rintro ⟨u, A⟩ hp
    obtain ⟨s, r, hs, hlt, hr, _, hmk⟩ := hparse hp
    have hne3 : u + finShift n s ≠ u + finShift n r := fun h ↦ by
      have hv := congrArg (fun z : Fin n ↦ (z - u).val) h
      rw [add_sub_cancel_left, add_sub_cancel_left, finShift_val (by omega),
        finShift_val (by omega)] at hv; omega
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, u, s, r, hs, hlt, hr, hmk⟩
    rw [hmk, Finset.card_insert_of_notMem (by simp [hshift_ne u hs (by omega),
      hshift_ne u (by omega) hr]), Finset.card_pair hne3]
  · rintro ⟨u₁, A₁⟩ hp₁ ⟨u₂, A₂⟩ hp₂ heq
    obtain ⟨s₁, r₁, hs1, hlt1, hr1, hA₁, hmk1⟩ := hparse hp₁
    obtain ⟨s₂, r₂, hs2, hlt2, hr2, hA₂, hmk2⟩ := hparse hp₂
    rw [hmk1, hmk2] at heq
    have hu : u₁ = u₂ := by
      have hall := (hgap_unique u₁ s₁ r₁ hs1 hlt1 hr1 u₁ (by simp)).mpr rfl
      rw [heq] at hall
      exact (hgap_unique u₂ s₂ r₂ hs2 hlt2 hr2 u₁ (heq ▸ by simp)).mp hall
    subst hu
    have himg := congrArg (Finset.image (fun z : Fin n ↦ (z - u₁).val)) heq
    simp only [Finset.image_insert, Finset.image_singleton, sub_self, Fin.val_zero,
      add_sub_cancel_left, finShift_val (by omega : s₁ < n), finShift_val (by omega : r₁ < n),
      finShift_val (by omega : s₂ < n), finShift_val (by omega : r₂ < n)] at himg
    refine Prod.ext rfl (by
      rw [hA₁, hA₂]; ext x
      have hmem := congrArg (fun S : Finset ℕ ↦ x ∈ S) himg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      exact ⟨fun hx ↦ (hmem.mp (Or.inr hx)).resolve_left (by rcases hx with rfl | rfl <;> omega),
        fun hx ↦ (hmem.mpr (Or.inr hx)).resolve_left (by rcases hx with rfl | rfl <;> omega)⟩)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    obtain ⟨_, u, s, r, hs, hsr, hrm, rfl⟩ := hS
    refine ⟨(u, {s, r}), ?_, by ext x; simp [mk]⟩
    simp only [dom, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, true_and]
    exact ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> omega, Finset.card_pair (ne_of_lt hsr)⟩

private lemma cycleTriple_has_strict_gap_iff {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (hm : 2 * m < n)
    {S : Finset (Fin n)} (hS : S.card = 3) :
    (∃ u : Fin n, ∃ s r : ℕ, 1 ≤ s ∧ s < r ∧ r ≤ m ∧
      S = {u, u + finShift n s, u + finShift n r}) ↔
      ∃ a b c, a < b ∧ b < c ∧ S = {a, b, c} ∧
        (n - m ≤ b.val - a.val ∨ n - m ≤ c.val - b.val ∨ n - m ≤ n + a.val - c.val) := by
  have add_shift_eq : ∀ (x y : Fin n) (k : ℕ), x.val + k = y.val → x + finShift n k = y :=
    fun x y k h ↦ Fin.ext (by
      have hy := y.isLt; rw [Fin.val_add, finShift_val (by omega), h, Nat.mod_eq_of_lt hy])
  have add_wrap_eq : ∀ (x y : Fin n) (k : ℕ), x.val + k = n + y.val → k < n →
      x + finShift n k = y := fun x y k h hk ↦ Fin.ext (by
    have hy := y.isLt; rw [Fin.val_add, finShift_val hk, h, Nat.add_mod_left, Nat.mod_eq_of_lt hy])
  constructor
  · rintro ⟨u, s, r, hs, hsr, hrm, hSu⟩
    obtain ⟨a, b, c, hab, hbc, hSeq⟩ := eq_triple_of_card_three hS
    refine ⟨a, b, c, hab, hbc, hSeq, ?_⟩
    have hu_mem : u ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hSeq, hSu]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    have hbound : ∀ x ∈ S, (x - u).val ≤ m := fun x hx ↦ by
      rw [hSu] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · rw [add_sub_cancel_left, finShift_val (by omega)]; omega
      · rw [add_sub_cancel_left, finShift_val (by omega)]; omega
    rcases hu_mem with rfl | rfl | rfl
    · have h1 := hbound c (hSeq ▸ by simp)
      rw [fin_sub_val_of_le (le_of_lt (lt_trans hab' hbc'))] at h1; right; right; omega
    · have h1 := hbound a (hSeq ▸ by simp); rw [fin_sub_val_of_lt hab'] at h1; left; omega
    · have h1 := hbound b (hSeq ▸ by simp); rw [fin_sub_val_of_lt hbc'] at h1; right; left; omega
  · rintro ⟨a, b, c, hab, hbc, hSeq, hgap⟩
    have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    rcases hgap with h1 | h2 | h3
    · refine ⟨b, c.val - b.val, n + a.val - b.val, by omega, by omega, by omega, ?_⟩
      rw [hSeq, add_shift_eq b c _ (by omega), add_wrap_eq b a _ (by omega) (by omega),
        Finset.insert_comm a b, Finset.pair_comm a c]
    · refine ⟨c, n + a.val - c.val, n + b.val - c.val, by omega, by omega, by omega, ?_⟩
      rw [hSeq, add_wrap_eq c a _ (by omega) (by omega), add_wrap_eq c b _ (by omega) (by omega),
        Finset.pair_comm b c, Finset.insert_comm a c]
    · refine ⟨a, b.val - a.val, c.val - a.val, by omega, by omega, by omega, ?_⟩
      rw [hSeq, add_shift_eq a b _ (by omega), add_shift_eq a c _ (by omega)]

private lemma cycleGraph_poly_eq_of_coeff3 {n : ℕ} (hn : 3 ≤ n) (c3 : ℤ)
    (hc3 : (generalPositionPoly (cycleGraph n)).coeff 3 = c3) :
    generalPositionPoly (cycleGraph n) =
      1 + (n : ℤ) • Polynomial.X + ((n.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        c3 • Polynomial.X ^ 3 := by
  classical
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simpa using hc3
  · simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero]
    rw [generalPositionPoly_coeff_eq_card_filter, Finset.filter_eq_empty_iff.mpr (fun S _ ↦ by
      rintro ⟨hS, hcard⟩; have := card_le_three_of_isGeneralPositionSet_cycleGraph hn hS; omega)]
    simp

/-- For odd `n ≥ 3`, the general position polynomial of `cycleGraph n` is
`1 + n X + n.choose 2 X^2 + (n.choose 3 - n * (n / 2).choose 2) X^3`. -/
theorem generalPositionPoly_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    generalPositionPoly (cycleGraph n) =
      1 + (n : ℤ) • Polynomial.X + ((n.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        (((n.choose 3 : ℤ) - (n : ℤ) * ((n / 2).choose 2 : ℤ)) • Polynomial.X ^ 3) := by
  classical
  obtain ⟨d, rfl⟩ := hodd
  have : NeZero (2 * d + 1) := ⟨by omega⟩
  have h2d : 2 * ((2 * d + 1) / 2) < 2 * d + 1 := by omega
  apply cycleGraph_poly_eq_of_coeff3 hn
  rw [generalPositionPoly_coeff_eq_card_filter]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * d + 1))).powersetCard 3)
    (p := fun S : Finset (Fin (2 * d + 1)) ↦
      IsGeneralPositionSet (cycleGraph (2 * d + 1)) (S : Set (Fin (2 * d + 1))))
  have hgood :
      Finset.univ.filter (fun S : Finset (Fin (2 * d + 1)) ↦
        IsGeneralPositionSet (cycleGraph (2 * d + 1)) (S : Set (Fin (2 * d + 1))) ∧
          S.card = 3) =
      ((Finset.univ : Finset (Fin (2 * d + 1))).powersetCard 3).filter
        (fun S : Finset (Fin (2 * d + 1)) ↦
          IsGeneralPositionSet (cycleGraph (2 * d + 1)) (S : Set (Fin (2 * d + 1)))) := by
    ext S; simp [Finset.mem_powersetCard, and_comm]
  have hbad :
      ((Finset.univ : Finset (Fin (2 * d + 1))).powersetCard 3).filter
        (fun S : Finset (Fin (2 * d + 1)) ↦
          ¬ IsGeneralPositionSet (cycleGraph (2 * d + 1)) (S : Set (Fin (2 * d + 1)))) =
      ((Finset.univ : Finset (Fin (2 * d + 1))).powersetCard 3).filter (fun S ↦
        ∃ u : Fin (2 * d + 1), ∃ s r : ℕ, 1 ≤ s ∧ s < r ∧ r ≤ (2 * d + 1) / 2 ∧
          S = {u, u + finShift (2 * d + 1) s, u + finShift (2 * d + 1) r}) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor <;> rintro ⟨hcard, hprop⟩ <;> refine ⟨hcard, ?_⟩
    · rw [cycleTriple_has_strict_gap_iff hn h2d hcard]
      obtain ⟨a, b, c, hab, hbc, hSeq⟩ := eq_triple_of_card_three hcard
      rw [hSeq] at hprop
      have hgap := (cycleTriple_not_gp_iff hn hab hbc).mp hprop
      exact ⟨a, b, c, hab, hbc, hSeq, by omega⟩
    · rw [cycleTriple_has_strict_gap_iff hn h2d hcard] at hprop
      obtain ⟨a, b, c, hab, hbc, rfl, hgap⟩ := hprop
      rw [cycleTriple_not_gp_iff hn hab hbc]; omega
  rw [hgood]; rw [hbad, cycleGap_strict_bij hn h2d, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hpart
  have hcast :
      ((((Finset.univ : Finset (Fin (2 * d + 1))).powersetCard 3).filter
        (fun S : Finset (Fin (2 * d + 1)) ↦
          IsGeneralPositionSet (cycleGraph (2 * d + 1)) (S : Set (Fin (2 * d + 1))))).card : ℤ) +
        ((2 * d + 1 : ℕ) * ((2 * d + 1) / 2).choose 2 : ℤ) =
        ((2 * d + 1).choose 3 : ℤ) := by exact_mod_cast hpart
  linarith

private def cycleLo (d : ℕ) (u : Fin d) : Fin (2 * d) := ⟨u.val, by have := u.isLt; omega⟩
private def cycleHi (d : ℕ) (u : Fin d) : Fin (2 * d) := ⟨u.val + d, by have := u.isLt; omega⟩

private lemma cycleAntipodal_bij {d : ℕ} (hd : 2 ≤ d)
    [DecidablePred (fun S : Finset (Fin (2 * d)) ↦
      ∃ u : Fin d, cycleLo d u ∈ S ∧ cycleHi d u ∈ S)] :
    ((Finset.univ : Finset (Fin (2 * d))).powersetCard 3 |>.filter (fun S : Finset (Fin (2 * d)) ↦
      ∃ u : Fin d, cycleLo d u ∈ S ∧ cycleHi d u ∈ S)).card = d * (2 * d - 2) := by
  let dom : Finset (Fin d × Fin (2 * d)) :=
    Finset.univ.filter (fun p : Fin d × Fin (2 * d) ↦ p.2 ≠ cycleLo d p.1 ∧ p.2 ≠ cycleHi d p.1)
  have hAB : ∀ u : Fin d, cycleLo d u ≠ cycleHi d u := fun u h ↦ by
    have := congrArg Fin.val h; dsimp [cycleLo, cycleHi] at this; omega
  have hdom_card : dom.card = d * (2 * d - 2) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin d)))
      (f := (Prod.fst : Fin d × Fin (2 * d) → Fin d)) (fun _ _ ↦ Finset.mem_univ _)]
    have hterm : ∀ u : Fin d, (dom.filter (fun p ↦ p.1 = u)).card = 2 * d - 2 := by
      intro u
      have hcard := Finset.card_sdiff_of_subset
        (Finset.subset_univ ({cycleLo d u, cycleHi d u} : Finset (Fin (2 * d))))
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair (hAB u)] at hcard
      rw [← hcard]
      refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h2 ↦ ?_)
        (fun w hw ↦ ?_)
      · simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp.2] at hp; simp [hp.1]
      · simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hw
        exact ⟨(u, w), by simp [dom, hw], rfl⟩
    simp [hterm]
  rw [← hdom_card]; symm
  refine Finset.card_bij (fun p _ ↦ ({cycleLo d p.1, cycleHi d p.1, p.2} : Finset (Fin (2 * d))))
      ?_ ?_ ?_
  · intro p hp
    simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, p.1, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hAB p.1, hp.1.symm]), Finset.card_pair hp.2.symm]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hu : p₁.1 = p₂.1 := by
      by_contra hne
      have hA₁ : cycleLo d p₁.1 ∈ ({cycleLo d p₂.1, cycleHi d p₂.1, p₂.2} : Finset _) :=
        heq ▸ by simp
      have hB₁ : cycleHi d p₁.1 ∈ ({cycleLo d p₂.1, cycleHi d p₂.1, p₂.2} : Finset _) :=
        heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA₁ hB₁
      have h1 : cycleLo d p₁.1 ≠ cycleLo d p₂.1 := fun h ↦
        hne (Fin.ext (by have := congrArg Fin.val h; exact this))
      have h2 : cycleLo d p₁.1 ≠ cycleHi d p₂.1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [cycleLo, cycleHi] at this; omega
      have h3 : cycleHi d p₁.1 ≠ cycleLo d p₂.1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [cycleLo, cycleHi] at this; omega
      have h4 : cycleHi d p₁.1 ≠ cycleHi d p₂.1 := fun h ↦
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp [cycleHi] at this; omega))
      have h5 : cycleLo d p₁.1 = p₂.2 := by tauto
      have h6 : cycleHi d p₁.1 = p₂.2 := by tauto
      have hv := congrArg Fin.val (h5.trans h6.symm); dsimp [cycleLo, cycleHi] at hv; omega
    rw [hu] at heq hp₁
    have hmem : p₁.2 ∈ ({cycleLo d p₂.1, cycleHi d p₂.1, p₂.2} : Finset _) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact Prod.ext hu (by tauto)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    obtain ⟨hcard, u, hA, hB⟩ := hS
    have hsub : ({cycleLo d u, cycleHi d u} : Finset (Fin (2 * d))) ⊆ S := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hsub, hcard,
      Finset.card_pair (hAB u)])
    have hw_mem := hw ▸ Finset.mem_singleton_self w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
    refine ⟨(u, w), by simp [dom, hw_mem.2], Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> [exact hA; exact hB; exact hw_mem.1]
    · rw [hcard, Finset.card_insert_of_notMem (by simp [hAB u, Ne.symm hw_mem.2.1]),
        Finset.card_pair (Ne.symm hw_mem.2.2)]

/-- For even `n ≥ 4`, the general position polynomial of `cycleGraph n` is
`1 + n X + n.choose 2 X^2 + (n.choose 3 - n * (n/2 - 1).choose 2 - n*(n-2)/2) X^3`. -/
theorem generalPositionPoly_cycleGraph_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    generalPositionPoly (cycleGraph n) =
      1 + (n : ℤ) • Polynomial.X + ((n.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        (((n.choose 3 : ℤ) - (n : ℤ) * ((n / 2 - 1).choose 2 : ℤ) -
          ((n * (n - 2) / 2 : ℕ) : ℤ)) • Polynomial.X ^ 3) := by
  classical
  obtain ⟨d, rfl⟩ := heven
  have hd : 2 ≤ d := by omega
  rw [show d + d = 2 * d by omega] at hn ⊢
  have hn3 : 3 ≤ 2 * d := by omega
  have hm : 2 * (d - 1) < 2 * d := by omega
  have : NeZero (2 * d) := ⟨by omega⟩
  apply cycleGraph_poly_eq_of_coeff3 hn3
  rw [generalPositionPoly_coeff_eq_card_filter]
  let P3 := (Finset.univ : Finset (Fin (2 * d))).powersetCard 3
  let A := P3.filter (fun S : Finset (Fin (2 * d)) ↦
    ∃ u : Fin (2 * d), ∃ s r : ℕ, 1 ≤ s ∧ s < r ∧ r ≤ d - 1 ∧
      S = {u, u + finShift (2 * d) s, u + finShift (2 * d) r})
  let B := P3.filter (fun S : Finset (Fin (2 * d)) ↦
    ∃ u : Fin d, cycleLo d u ∈ S ∧ cycleHi d u ∈ S)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun S hSA hSB ↦ by
    simp only [A, B, P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hSA hSB
    obtain ⟨a, b, c, hab, hbc, hSeq, hgap⟩ := (cycleTriple_has_strict_gap_iff hn3 hm hSA.1).mp hSA.2
    obtain ⟨u, h1, h2⟩ := hSB.2
    rw [hSeq] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      have h1v := congrArg Fin.val h1 <;> have h2v := congrArg Fin.val h2 <;>
      dsimp [cycleLo, cycleHi] at h1v h2v <;> omega
  have hbad :
      P3.filter (fun S : Finset (Fin (2 * d)) ↦
        ¬ IsGeneralPositionSet (cycleGraph (2 * d)) (S : Set (Fin (2 * d)))) = A ∪ B := by
    ext S
    simp only [A, B, P3, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hnot⟩
      obtain ⟨a, b, c, hab, hbc, hSeq⟩ := eq_triple_of_card_three hcard
      rw [hSeq] at hnot
      have hgap := (cycleTriple_not_gp_iff hn3 hab hbc).mp hnot
      by_cases hstrict : d + 1 ≤ b.val - a.val ∨ d + 1 ≤ c.val - b.val ∨
          d + 1 ≤ 2 * d + a.val - c.val
      · exact Or.inl ⟨hcard, (cycleTriple_has_strict_gap_iff hn3 hm hcard).mpr
          ⟨a, b, c, hab, hbc, hSeq, by omega⟩⟩
      · right; refine ⟨hcard, ?_⟩
        have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
        have hc_lt := c.isLt
        rcases (by omega : b.val - a.val = d ∨ c.val - b.val = d ∨ 2 * d + a.val - c.val = d)
            with h1 | h2 | h3
        · exact ⟨⟨a.val, by omega⟩, by rw [hSeq]; simp [cycleLo, Fin.ext_iff],
            by rw [hSeq, show cycleHi d ⟨a.val, by omega⟩ = b from
              Fin.ext (by dsimp [cycleHi]; omega)]; simp⟩
        · exact ⟨⟨b.val, by omega⟩, by rw [hSeq]; simp [cycleLo, Fin.ext_iff],
            by rw [hSeq, show cycleHi d ⟨b.val, by omega⟩ = c from
              Fin.ext (by dsimp [cycleHi]; omega)]; simp⟩
        · exact ⟨⟨a.val, by omega⟩, by rw [hSeq]; simp [cycleLo, Fin.ext_iff],
            by rw [hSeq, show cycleHi d ⟨a.val, by omega⟩ = c from
              Fin.ext (by dsimp [cycleHi]; omega)]; simp⟩
    · rintro (⟨hcard, hA⟩ | ⟨hcard, u, h1, h2⟩)
      · obtain ⟨a, b, c, hab, hbc, rfl, hgap⟩ := (cycleTriple_has_strict_gap_iff hn3 hm hcard).mp hA
        exact ⟨hcard, (cycleTriple_not_gp_iff hn3 hab hbc).mpr (by omega)⟩
      · refine ⟨hcard, ?_⟩
        obtain ⟨a, b, c, hab, hbc, hSeq⟩ := eq_triple_of_card_three hcard
        rw [hSeq] at h1 h2 ⊢; rw [cycleTriple_not_gp_iff hn3 hab hbc]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          have h1v := congrArg Fin.val h1 <;> have h2v := congrArg Fin.val h2 <;>
          dsimp [cycleLo, cycleHi] at h1v h2v <;> omega
  have hpart := Finset.card_filter_add_card_filter_not (s := P3)
    (p := fun S : Finset (Fin (2 * d)) ↦
      IsGeneralPositionSet (cycleGraph (2 * d)) (S : Set (Fin (2 * d))))
  have hgood :
      Finset.univ.filter (fun S : Finset (Fin (2 * d)) ↦
        IsGeneralPositionSet (cycleGraph (2 * d)) (S : Set (Fin (2 * d))) ∧ S.card = 3) =
      P3.filter (fun S : Finset (Fin (2 * d)) ↦
        IsGeneralPositionSet (cycleGraph (2 * d)) (S : Set (Fin (2 * d)))) := by
    ext S; simp [P3, Finset.mem_powersetCard, and_comm]
  rw [hgood]
  rw [hbad, Finset.card_union_of_disjoint hdisj, cycleGap_strict_bij hn3 hm,
    cycleAntipodal_bij hd, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hpart
  have hdiv2 : 2 * d * (2 * d - 2) / 2 = d * (2 * d - 2) := by
    rw [show 2 * d * (2 * d - 2) = 2 * (d * (2 * d - 2)) by ring]; omega
  rw [show 2 * d / 2 = d by omega, hdiv2]
  have hcast :
      ((P3.filter (fun S : Finset (Fin (2 * d)) ↦
        IsGeneralPositionSet (cycleGraph (2 * d)) (S : Set (Fin (2 * d))))).card : ℤ) +
      (((2 * d : ℕ) * (d - 1).choose 2 : ℤ) + ((d * (2 * d - 2) : ℕ) : ℤ)) =
      ((2 * d).choose 3 : ℤ) := by exact_mod_cast hpart
  linarith

private lemma isGeneralPositionSet_completeBipartiteGraph_iff_of_three_le {m n : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) {S : Finset (Fin m ⊕ Fin n)} (hcard : 3 ≤ S.card) :
    IsGeneralPositionSet (completeBipartiteGraph (Fin m) (Fin n)) (S : Set (Fin m ⊕ Fin n)) ↔
      (∀ x ∈ S, x.isLeft) ∨ (∀ x ∈ S, x.isRight) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (completeBipartiteGraph (Fin m) (Fin n)).Connected :=
    connected_completeBipartiteGraph
  rw [isGeneralPositionSet_iff_dist]
  constructor
  · intro hgp; by_contra hnot; push Not at hnot
    obtain ⟨⟨x, hxS, hxL⟩, ⟨y, hyS, hyR⟩⟩ := hnot
    rcases x with a | b; · simp at hxL
    rcases y with a' | b'; swap; · simp at hyR
    have hne : (Sum.inl a' : Fin m ⊕ Fin n) ≠ Sum.inr b := by simp
    have hsub_ne : ¬ S ⊆ ({Sum.inl a', Sum.inr b} : Finset (Fin m ⊕ Fin n)) := fun h ↦ by
      have := (Finset.card_le_card h).trans (Finset.card_pair hne).le; omega
    obtain ⟨z, hzS, hz_not⟩ := Finset.not_subset.mp hsub_ne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    rcases z with a'' | b''
    · have haa : a' ≠ a'' := fun h ↦ hz_not.1 (by simp [h])
      refine hgp hyS hzS hxS (Sum.inl_injective.ne haa) hne (by simp) ⟨hconn _ _, ?_⟩
      rw [dist_completeBipartiteGraph_inl_inr, dist_completeBipartiteGraph_inr_inl,
        dist_completeBipartiteGraph_inl_inl_of_ne haa]
    · have hbb : b ≠ b'' := fun h ↦ hz_not.2 (by simp [h])
      refine hgp hxS hzS hyS (Sum.inr_injective.ne hbb) hne.symm (by simp) ⟨hconn _ _, ?_⟩
      rw [dist_completeBipartiteGraph_inr_inl, dist_completeBipartiteGraph_inl_inr,
        dist_completeBipartiteGraph_inr_inr_of_ne hbb]
  · rintro (hL | hR) u v w hu hv hw huv huw hvw ⟨_, hd⟩
    · rcases u with a₁ | b₁; swap; · exact absurd (hL _ hu) (by simp)
      rcases v with a₂ | b₂; swap; · exact absurd (hL _ hv) (by simp)
      rcases w with a₃ | b₃; swap; · exact absurd (hL _ hw) (by simp)
      rw [dist_completeBipartiteGraph_inl_inl_of_ne (fun h ↦ huw (by simp [h])),
        dist_completeBipartiteGraph_inl_inl_of_ne (fun h ↦ hvw (by simp [h])),
        dist_completeBipartiteGraph_inl_inl_of_ne (fun h ↦ huv (by simp [h]))] at hd; omega
    · rcases u with a₁ | b₁; · exact absurd (hR _ hu) (by simp)
      rcases v with a₂ | b₂; · exact absurd (hR _ hv) (by simp)
      rcases w with a₃ | b₃; · exact absurd (hR _ hw) (by simp)
      rw [dist_completeBipartiteGraph_inr_inr_of_ne (fun h ↦ huw (by simp [h])),
        dist_completeBipartiteGraph_inr_inr_of_ne (fun h ↦ hvw (by simp [h])),
        dist_completeBipartiteGraph_inr_inr_of_ne (fun h ↦ huv (by simp [h]))] at hd; omega

/-- For `1 ≤ n ≤ m`, the general position polynomial of
`completeBipartiteGraph (Fin m) (Fin n)` is
`1 + (m + n) X + (m + n).choose 2 X^2 + ∑ i ∈ Icc 3 m, (m.choose i + n.choose i) X^i`. -/
theorem generalPositionPoly_completeBipartiteGraph {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    generalPositionPoly (completeBipartiteGraph (Fin m) (Fin n)) =
      1 + ((m + n : ℕ) : ℤ) • Polynomial.X + (((m + n).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ∑ i ∈ Finset.Icc 3 m, (((m.choose i + n.choose i : ℕ) : ℤ) • Polynomial.X ^ i) := by
  classical
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Polynomial.finsetSum_coeff]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, eq_comm (a := k + 3),
      Finset.sum_ite_eq', Finset.mem_Icc, Nat.le_add_left, true_and]
    rw [generalPositionPoly_coeff_eq_card_filter]
    let embL : Fin m ↪ Fin m ⊕ Fin n := ⟨Sum.inl, Sum.inl_injective⟩
    let embR : Fin n ↪ Fin m ⊕ Fin n := ⟨Sum.inr, Sum.inr_injective⟩
    let L := ((Finset.univ : Finset (Fin m)).powersetCard (k + 3)).map
      (Finset.mapEmbedding embL).toEmbedding
    let R := ((Finset.univ : Finset (Fin n)).powersetCard (k + 3)).map
      (Finset.mapEmbedding embR).toEmbedding
    have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun S hSL hSR ↦ by
      simp only [L, R, Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hSL hSR
      obtain ⟨A, hA, rfl⟩ := hSL; obtain ⟨B, _, hEq⟩ := hSR
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hmem : Sum.inl a ∈ B.map embR := hEq ▸ Finset.mem_map_of_mem embL ha
      simp [embR] at hmem
    have hEq :
        Finset.univ.filter (fun S : Finset (Fin m ⊕ Fin n) ↦
          IsGeneralPositionSet (completeBipartiteGraph (Fin m) (Fin n))
            (S : Set (Fin m ⊕ Fin n)) ∧ S.card = k + 3) = L ∪ R := by
      ext S
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ,
        RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨hgp, hcard⟩
        rcases (isGeneralPositionSet_completeBipartiteGraph_iff_of_three_le hn hnm
            (by omega : 3 ≤ S.card)).mp hgp with hL | hR
        · left
          let A : Finset (Fin m) := Finset.univ.filter (fun a ↦ Sum.inl a ∈ S)
          have hSA : A.map embL = S := by
            ext x; rcases x with a | b
            · simp [A, embL]
            · constructor
              · intro h; rcases Finset.mem_map.mp h with ⟨_, _, hh⟩; cases hh
              · intro h; exact absurd (hL _ h) (by simp)
          exact ⟨A, by rw [← Finset.card_map embL, hSA, hcard], hSA⟩
        · right
          let B : Finset (Fin n) := Finset.univ.filter (fun b ↦ Sum.inr b ∈ S)
          have hSB : B.map embR = S := by
            ext x; rcases x with a | b
            · constructor
              · intro h; rcases Finset.mem_map.mp h with ⟨_, _, hh⟩; cases hh
              · intro h; exact absurd (hR _ h) (by simp)
            · simp [B, embR]
          exact ⟨B, by rw [← Finset.card_map embR, hSB, hcard], hSB⟩
      · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
        · exact ⟨(isGeneralPositionSet_completeBipartiteGraph_iff_of_three_le hn hnm
            (by simp [hA])).mpr (Or.inl fun x hx ↦ by
              rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; simp [embL]), by simp [hA]⟩
        · exact ⟨(isGeneralPositionSet_completeBipartiteGraph_iff_of_three_le hn hnm
            (by simp [hB])).mpr (Or.inr fun x hx ↦ by
              rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; simp [embR]), by simp [hB]⟩
    rw [hEq, Finset.card_union_of_disjoint hdisj]
    simp only [L, R, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    split_ifs with hle
    · rfl
    · push Not at hle
      rw [Nat.choose_eq_zero_of_lt hle, Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hnm hle)]; simp

end StandardExamples

end Papers.arxiv_2401_05696
