module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.Multiplicity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration of $4 \times 4$ Diagonalizable Matrix Types over $\mathbb{Z}_{p^k}$

Formalization of Section 7 (Tables 1–3, lines 777–932) of Falvey, Hah, Sheppard, Sittinger,
and Vicente, *Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Valuation pigeonhole bound**: `card_le_prime_of_pairwise_pVal_eq`.
* **Canonical $4 \times 4$ matrix types**: `typeFourScalar`, `typeFourThreeOne`,
  `typeFourTwoTwo`, `typeFourGOne`, `typeFourGTwo`, `typeFourGThree`, `typeFourKOne`,
  `typeFourKTwo`, `typeFourKThree`, `typeFourKFour`, `typeFourKFive`, `typeFourKSix`.
* **Type counts and centralizer orders**: `typeClassCount_*`, `typeClassCount_rat_*`,
  `typeCentralizerCard_*`, `typeFourGTwo_aut_relIndex`, `typeFourGThree_aut_relIndex`, and
  `tableTwo_erratum_zmod_nine`.

## Source correspondence

* Section 7 (`arXiv:2412.11358v1`, lines 777–932):
  * Table 1 (`4`, `3 + 1`, `2 + 2`): `typeFourScalar`, `typeFourThreeOne`, `typeFourTwoTwo`, and
    their `typeClassCount` / `typeCentralizerCard` evaluations.
  * Table 2 (`2 + 1 + 1`): `typeFourGOne`, `typeFourGTwo`, `typeFourGThree`, their
    `typeClassCount` / `typeCentralizerCard` evaluations, and `tableTwo_erratum_zmod_nine`.
  * Table 3 (`1 + 1 + 1 + 1`): `typeFourKOne` through `typeFourKSix` and their `typeClassCount` /
    `typeCentralizerCard` evaluations.

## Formalization Notes

* Section 7, Table 2 rows 2–3 (`arXiv:2412.11358v1`, lines 852–871): both rows list
  $t(T) = \frac{3}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$ via Proposition 5.3, whereas individually
  $t(g_2) = p^k \phi(p^{k-i}) \phi(p^{k-j})$ and
  $t(g_3) = \frac{1}{2} p^k \phi(p^{k-i}) \phi(p^{k-j})$ (`tableTwo_erratum_zmod_nine`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Private Valuation, Pattern-Graph, and Multiset Helpers -/

section Helpers
private theorem pVal_prime_pow {p k l : ℕ} [Fact p.Prime] (hl : l < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ l) = l :=
  pVal_zmod_eq_of_val hl (by
    rw [← Nat.cast_pow, one_mul]
    exact ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hl))
    (Fact.out : p.Prime).not_dvd_one
private theorem pVal_mul_prime_pow {p k c l : ℕ} [Fact p.Prime]
    (hc0 : 1 ≤ c) (hcp : c < p) (hl : l < k) :
    pVal p k ((c : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l) = l :=
  pVal_zmod_eq_of_val hl (by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right hcp
      (pow_pos (Fact.out : p.Prime).pos l)).trans_le (by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hl)))
    (Nat.not_dvd_of_pos_of_lt hc0 hcp)
private theorem pVal_two_mul_pow {p k a : ℕ} [Fact p.Prime] (hp2 : 2 < p) (ha : a < k) :
    pVal p k ((2 : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ a) = a := by
  simpa only [Nat.cast_ofNat] using pVal_mul_prime_pow (c := 2) (by decide) hp2 ha
private theorem pVal_sub_of_ne {p k : ℕ} [Fact p.Prime] {x y : ZMod (p ^ k)}
    (hne : pVal p k x ≠ pVal p k y) : pVal p k (x - y) = min (pVal p k x) (pVal p k y) := by
  simpa only [zero_sub, pVal_neg] using pVal_sub_eq_min_of_ne
    (show pVal p k (0 - x) ≠ pVal p k (0 - y) by simpa only [zero_sub, pVal_neg] using hne)
private theorem pVal_add_of_ne {p k : ℕ} [Fact p.Prime] {x y : ZMod (p ^ k)}
    (hne : pVal p k x ≠ pVal p k y) : pVal p k (x + y) = min (pVal p k x) (pVal p k y) := by
  rw [show x + y = x - (-y) by ring, pVal_sub_of_ne (by simpa only [pVal_neg] using hne), pVal_neg]
private theorem pVal_zsub_pow {p k a : ℕ} [Fact p.Prime] (ha : a < k) :
    pVal p k ((0 : ZMod (p ^ k)) - (p : ZMod (p ^ k)) ^ a) = a := by
  rw [zero_sub, pVal_neg]; exact pVal_prime_pow ha
private theorem pVal_pow_sub_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ b - (p : ZMod (p ^ k)) ^ a) = a := by
  rw [pVal_sub_of_ne (by rw [pVal_prime_pow hb, pVal_prime_pow (hab.trans hb)]; exact hab.ne'),
    pVal_prime_pow hb, pVal_prime_pow (hab.trans hb), min_eq_right hab.le]
private theorem pVal_add_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((p : ZMod (p ^ k)) ^ a + (p : ZMod (p ^ k)) ^ b) = a := by
  rw [pVal_add_of_ne (by rw [pVal_prime_pow (hab.trans hb), pVal_prime_pow hb]; exact hab.ne),
    pVal_prime_pow (hab.trans hb), pVal_prime_pow hb, min_eq_left hab.le]

private theorem pVal_zsub_add_pow {p k a b : ℕ} [Fact p.Prime] (hab : a < b) (hb : b < k) :
    pVal p k ((0 : ZMod (p ^ k)) - ((p : ZMod (p ^ k)) ^ a + (p : ZMod (p ^ k)) ^ b)) = a := by
  rw [zero_sub, pVal_neg]; exact pVal_add_pow hab hb

private theorem ne_of_pVal_sub_lt {p k : ℕ} {x y : ZMod (p ^ k)} (hlt : pVal p k (x - y) < k) :
    x ≠ y := by rintro rfl; rw [sub_self, pVal_zero] at hlt; omega

private theorem phiFactor_one_eq_totient {p j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) :
    phiFactor 1 p j = Nat.totient (p ^ j) := by
  rw [phiFactor_def, one_mul, Nat.totient_prime_pow Fact.out hj, Nat.mul_sub_left_distrib,
    mul_one, ← pow_succ, Nat.sub_add_cancel hj]

private theorem prod_Icc_phiFactor_one {p j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) :
    ∏ r ∈ Finset.Icc 1 1, phiFactor r p j = Nat.totient (p ^ j) := by
  simp [phiFactor_one_eq_totient hj]

private theorem prod_Icc_phiFactor_two {p j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) :
    ∏ r ∈ Finset.Icc 1 2, phiFactor r p j = Nat.totient (p ^ j) * phiFactor 2 p j := by
  rw [show Finset.Icc 1 2 = insert 2 (Finset.Icc 1 1) from by decide,
    Finset.prod_insert (by decide), prod_Icc_phiFactor_one hj, mul_comm]

private theorem prod_Icc_phiFactor_three {p j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) :
    ∏ r ∈ Finset.Icc 1 3, phiFactor r p j =
      Nat.totient (p ^ j) * phiFactor 2 p j * phiFactor 3 p j := by
  rw [show Finset.Icc 1 3 = insert 3 (Finset.Icc 1 2) from by decide,
    Finset.prod_insert (by decide), prod_Icc_phiFactor_two hj, mul_comm (phiFactor 3 p j)]

private theorem natCard_GL_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (GL (Fin 1) (ZMod (p ^ k))) = Nat.totient (p ^ k) := by
  rw [card_GL_fin_zmod_prime_pow 1 p k hk, one_pow, one_mul, Finset.Icc_self,
    Finset.prod_singleton, Nat.sub_self, pow_zero, pow_one,
    Nat.totient_prime_pow Fact.out hk, mul_comm]

/-- Any `m`-tuple in `ZMod (p ^ k)` whose distinct entries all have pairwise `pVal` equal to
`l < k` has size `m ≤ p`. -/
theorem card_le_prime_of_pairwise_pVal_eq {m p k l : ℕ} [Fact p.Prime] (hl : l < k)
    (u : Fin m → ZMod (p ^ k)) (hu : ∀ a b, a ≠ b → pVal p k (u a - u b) = l) : m ≤ p := by
  cases m with
  | zero => exact Nat.zero_le p
  | succ m' =>
    have hp : p.Prime := Fact.out
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have _ : NeZero (p ^ (l + 1)) := ⟨(pow_pos hp.pos (l + 1)).ne'⟩
    let q : Fin (m' + 1) → ℕ := fun a ↦ (u a - u 0).val / p ^ l
    have hq_eq : ∀ a, u a - u 0 = ((q a * p ^ l : ℕ) : ZMod (p ^ k)) := fun a ↦ by
      have hle : l ≤ pVal p k (u a - u 0) := by
        by_cases ha : a = 0; · subst ha; rw [sub_self, pVal_zero]; exact hl.le
        · rw [hu a 0 ha]
      rw [Nat.div_mul_cancel ((pVal_le_iff_pow_dvd_val hl.le _).mp hle), ZMod.natCast_zmod_val]
    have hinj : Function.Injective (fun a ↦ (q a : ZMod p)) := fun a b hfab ↦ by
      by_contra hab
      let φ := ZMod.castHom (pow_dvd_pow p (by omega : l + 1 ≤ k)) (ZMod (p ^ (l + 1)))
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((q a : ℤ) - (q b : ℤ)) p).mp
        (by push_cast; simpa [sub_eq_zero] using hfab)
      have hφ_sub : φ (u a - u b) = 0 := by
        rw [show u a - u b = (u a - u 0) - (u b - u 0) by ring, map_sub, hq_eq a, hq_eq b,
          map_natCast, map_natCast]
        have hzt := congrArg (Int.cast : ℤ → ZMod (p ^ (l + 1))) ht; push_cast at hzt ⊢
        calc ((q a : ZMod (p ^ (l + 1))) * (p : ZMod (p ^ (l + 1))) ^ l -
              (q b : ZMod (p ^ (l + 1))) * (p : ZMod (p ^ (l + 1))) ^ l)
            = (t : ZMod (p ^ (l + 1))) * (p : ZMod (p ^ (l + 1))) ^ (l + 1) := by
              linear_combination (p : ZMod (p ^ (l + 1))) ^ l * hzt
          _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero]
      have hdv : p ^ (l + 1) ∣ (u a - u b).val := by
        rw [← ZMod.natCast_eq_zero_iff]; rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hφ_sub
      have hge := (pVal_le_iff_pow_dvd_val (by omega : l + 1 ≤ k) (u a - u b)).mpr hdv
      rw [hu a b hab] at hge; omega
    simpa only [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective _ hinj

private theorem multSym_coe_eq_sum_replicate {g : ℕ} {α : Type*} (m : Fin g → ℕ) (d : Fin g → α) :
    (multSym m d : Multiset α) = ∑ i : Fin g, Multiset.replicate (m i) (d i) := by
  classical
  ext x; rw [multSym_count]; generalize (Finset.univ : Finset (Fin g)) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.count_add, Multiset.count_replicate, ih]
    simp only [eq_comm]

private theorem multSym_fin2_three_one_coe {α : Type*} (a b : α) :
    (multSym ![3, 1] ![a, b] : Multiset α) = (diagSym ![a, a, a, b] : Multiset α) := by
  rw [multSym_coe_eq_sum_replicate, Fin.sum_univ_two, diagSym_coe,
    show (Finset.univ : Finset (Fin 4)).val = (0 : Fin 4) ::ₘ 1 ::ₘ 2 ::ₘ {3} from by decide]
  simp [Multiset.replicate_succ, Multiset.cons_add]

private theorem multSym_fin2_two_two_coe {α : Type*} (a b : α) :
    (multSym ![2, 2] ![a, b] : Multiset α) = (diagSym ![a, a, b, b] : Multiset α) := by
  rw [multSym_coe_eq_sum_replicate, Fin.sum_univ_two, diagSym_coe,
    show (Finset.univ : Finset (Fin 4)).val = (0 : Fin 4) ::ₘ 1 ::ₘ 2 ::ₘ {3} from by decide]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add, zero_add,
    Multiset.map_cons, Multiset.map_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; rfl

private theorem multSym_fin3_two_one_one_coe {α : Type*} (a b c : α) :
    (multSym ![2, 1, 1] ![a, b, c] : Multiset α) = (diagSym ![a, a, b, c] : Multiset α) := by
  rw [multSym_coe_eq_sum_replicate, Fin.sum_univ_three, diagSym_coe,
    show (Finset.univ : Finset (Fin 4)).val = (0 : Fin 4) ::ₘ 1 ::ₘ 2 ::ₘ {3} from by decide]
  simp [Multiset.replicate_succ, Multiset.cons_add]

private theorem natCard_GL_congr (a b m : ℕ) (h : a = b) :
    Nat.card (GL (Fin a) (ZMod m)) = Nat.card (GL (Fin b) (ZMod m)) := by subst h; rfl

private def patThreshold {g : ℕ} (pat : Fin g → Fin g → Fin 3) (t : Fin 3) :
    SimpleGraph (Fin g) where
  Adj u v := u ≠ v ∧ t ≤ pat u v ∧ t ≤ pat v u
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelPatThreshold {g : ℕ} (pat : Fin g → Fin g → Fin 3)
    (t : Fin 3) : DecidableRel (patThreshold pat t).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def reachLe3 {g : ℕ} (H : SimpleGraph (Fin g)) [DecidableRel H.Adj] (x y : Fin g) : Bool :=
  decide (x = y ∨ H.Adj x y ∨ (∃ z, H.Adj x z ∧ H.Adj z y) ∨
    (∃ z w, H.Adj x z ∧ H.Adj z w ∧ H.Adj w y))

private theorem reachLe3_sound {g : ℕ} {H : SimpleGraph (Fin g)} [DecidableRel H.Adj]
    {x y : Fin g} (h : reachLe3 H x y = true) : H.Reachable x y := by
  simp only [reachLe3, decide_eq_true_eq] at h
  rcases h with rfl | h1 | ⟨z, h1, h2⟩ | ⟨z, w, h1, h2, h3⟩
  exacts [.refl _, h1.reachable, h1.reachable.trans h2.reachable,
    (h1.reachable.trans h2.reachable).trans h3.reachable]

private def adjGraph {g : ℕ} (adj : Fin g → Fin g → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hdiag : ∀ u, adj u u = false) : SimpleGraph (Fin g) where
  Adj u v := adj u v = true
  symm := ⟨fun _ _ h ↦ (hsym _ _).symm ▸ h⟩
  loopless := ⟨fun x h ↦ by simp [hdiag] at h⟩

private instance instDecidableRelAdjGraph {g : ℕ} (adj : Fin g → Fin g → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hdiag : ∀ u, adj u u = false) :
    DecidableRel (adjGraph adj hsym hdiag).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private theorem adjGraph_isTree {g : ℕ} (hg : 0 < g) (adj : Fin g → Fin g → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hdiag : ∀ u, adj u u = false)
    (hconn : ∀ u v : Fin g, reachLe3 (adjGraph adj hsym hdiag) u v = true)
    (hedge : (adjGraph adj hsym hdiag).edgeFinset.card + 1 = g) :
    (adjGraph adj hsym hdiag).IsTree :=
  let _ : Nonempty (Fin g) := Fin.pos_iff_nonempty.mp hg
  SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ reachLe3_sound (hconn u v)⟩, by
    simpa only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Fintype.card_fin]
      using hedge⟩

private theorem weightedAut_inter_multiplicityAut_card_of_pat {g : ℕ}
    {G : ValuationGraph (Fin g)} (pat : Fin g → Fin g → Fin 3) (val : Fin 3 → ℕ)
    (hval : StrictMono val) (hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v)) (m : Fin g → ℕ) :
    Nat.card ↥(WeightedAut G ⊓ MultiplicityAut m) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin g) ↦
        (∀ u v : Fin g, u ≠ v → pat (σ u) (σ v) = pat u v) ∧ ∀ x, m (σ x) = m x).card := by
  classical
  rw [Nat.card_congr (⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ, fun u v huv ↦ by
        have hwt := (mem_weightedAut_iff G σ).mp h1 u v
        rw [hw (σ u) (σ v) (σ.injective.ne huv), hw u v huv] at hwt; exact hval.injective hwt,
      (mem_multiplicityAut_iff m σ).mp h2⟩,
    fun ⟨σ, h1, h2⟩ ↦ ⟨σ, (mem_weightedAut_iff G σ).mpr fun u v ↦ by
        by_cases huv : u = v; · subst huv; simp
        · rw [hw (σ u) (σ v) (σ.injective.ne huv), hw u v huv, h1 u v huv],
      (mem_multiplicityAut_iff m σ).mpr h2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      ↥(WeightedAut G ⊓ MultiplicityAut m) ≃
        {σ : Equiv.Perm (Fin g) //
          (∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v) ∧ ∀ x, m (σ x) = m x}),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem weightedAut_card_of_pat {g : ℕ} {G : ValuationGraph (Fin g)}
    (pat : Fin g → Fin g → Fin 3) (val : Fin 3 → ℕ) (hval : StrictMono val)
    (hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v)) :
    Nat.card (WeightedAut G) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin g) ↦
        ∀ u v : Fin g, u ≠ v → pat (σ u) (σ v) = pat u v).card := by
  have h := weightedAut_inter_multiplicityAut_card_of_pat pat val hval hw (fun _ ↦ 0)
  have htop : MultiplicityAut (fun _ : Fin g ↦ 0) = ⊤ :=
    Subgroup.ext fun σ ↦ by simp [mem_multiplicityAut_iff]
  simpa [htop] using h

private theorem patThreshold_zero_eq_top {g : ℕ} (T : SimpleGraph (Fin g))
    (pat : Fin g → Fin g → Fin 3) : T ⊓ patThreshold pat 0 = T := by
  ext x y; simp only [Fin.isValue, SimpleGraph.inf_adj, and_iff_left_iff_imp]
  exact fun h ↦ ⟨T.ne_of_adj h, Fin.zero_le _, Fin.zero_le _⟩

private theorem isPermissible_of_pat {g : ℕ} {G : ValuationGraph (Fin g)}
    (pat : Fin g → Fin g → Fin 3) (hpat : ∀ u v, pat u v = pat v u) (val : Fin 3 → ℕ)
    (hval : StrictMono val) (hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v))
    {T : SimpleGraph (Fin g)} (hT : T.IsTree)
    (hreach : ∀ t : Fin 3, ∀ x y : Fin g,
      (patThreshold pat t).Adj x y → (T ⊓ patThreshold pat t).Reachable x y) :
    IsPermissibleSpanningTree G T := by
  rw [isPermissibleSpanningTree_def]
  refine ⟨hT, fun a u v ↦ ⟨fun hr ↦ ?_, fun hr ↦ hr.mono inf_le_right⟩⟩
  by_cases ha2 : a ≤ val 2
  · let c₀ : Fin 3 := if a ≤ val 0 then 0 else if a ≤ val 1 then 1 else 2
    have hc₀ : ∀ c : Fin 3, c₀ ≤ c ↔ a ≤ val c := fun c ↦ by
      fin_cases c <;> dsimp only [c₀] <;> split_ifs with h0 h1 <;>
        exact ⟨fun h ↦ by first | exact h0 | exact h1 | exact ha2 |
            exact h0.trans (hval.monotone (by decide)) | exact absurd h (by decide),
          fun h ↦ by first | exact Fin.zero_le _ | exact le_rfl | exact Fin.le_last _ |
            exact absurd h h0 | exact absurd h h1⟩
    have heq : G.thresholdGraph a = patThreshold pat c₀ := by
      ext x y; simp only [ValuationGraph.thresholdGraph_adj, patThreshold]
      exact and_congr_right fun hxy ↦ by rw [hw x y hxy, hpat y x, and_self, hc₀]
    rw [heq]; obtain ⟨w⟩ := hr; induction w with
    | nil => exact .refl _ | cons h _ ih => exact (hreach c₀ _ _ (heq ▸ h)).trans ih
  · obtain ⟨w⟩ := hr; cases w with
    | nil => exact .refl _
    | cons h _ =>
      rw [ValuationGraph.thresholdGraph_adj, hw _ _ h.1] at h
      exact absurd (h.2.trans (hval.monotone (Fin.le_last _))) ha2

private theorem linkedProd_of_pat {g m p k : ℕ} [Fact p.Prime] {lam : Fin g → ZMod (p ^ k)}
    (hlam : Function.Injective lam) (pat : Fin g → Fin g → Fin 3) (hpat : ∀ u v, pat u v = pat v u)
    (val : Fin 3 → ℕ) (hval : StrictMono val)
    (hpv : ∀ u v, u ≠ v → pVal p k (lam u - lam v) = val (pat u v))
    {T : SimpleGraph (Fin g)} [DecidableRel T.Adj] (c₀ : Fin 3) (comp : Fin g → Fin m)
    (hsurj : Function.Surjective comp)
    (hreach : ∀ u v, (T ⊓ patThreshold pat c₀).Reachable u v ↔ comp u = comp v)
    (cellSize : Fin m → ℕ) (hcell : ∀ q : Fin m, ((Finset.univ.filter fun e : Sym2 (Fin g) ↦
      e ∈ T.edgeFinset ∧ Sym2.lift ⟨pat, hpat⟩ e = c₀).filter
      fun e ↦ ∀ v ∈ e, comp v = q).card = cellSize q) :
    ∏ L ∈ linkedCells (diagonalValuationGraph lam hlam) T (val c₀),
        ∏ r ∈ Finset.Icc 1 L.card, phiFactor r p (k - val c₀) =
      ∏ q : Fin m, ∏ r ∈ Finset.Icc 1 (cellSize q), phiFactor r p (k - val c₀) := by
  let G := diagonalValuationGraph lam hlam
  have hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v) := fun u v huv ↦ by
    rw [diagonalValuationGraph_weight_of_ne hlam huv]; exact hpv u v huv
  have hth : G.thresholdGraph (val c₀) = patThreshold pat c₀ := by
    ext u v; simp only [ValuationGraph.thresholdGraph_adj, patThreshold]
    exact and_congr_right fun huv ↦ by rw [hw u v huv, hpat v u, and_self, hval.le_iff_le]
  rw [← hth] at hreach
  rw [prod_linkedCells_eq_prod_of_map (val c₀) (G := G) (T := T)
    (fun L ↦ ∏ r ∈ Finset.Icc 1 L.card, phiFactor r p (k - val c₀)) (by simp) comp hsurj hreach]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hfilt : (Finset.univ.filter fun e : Sym2 (Fin g) ↦
      e ∈ T.edgeFinset ∧ G.symWeight e = val c₀) = Finset.univ.filter fun e : Sym2 (Fin g) ↦
        e ∈ T.edgeFinset ∧ Sym2.lift ⟨pat, hpat⟩ e = c₀ := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, Finset.mem_univ, SimpleGraph.mem_edgeFinset, true_and,
      ValuationGraph.symWeight_mk, Sym2.lift_mk]
    exact and_congr_right fun heT ↦ by rw [hw u v heT.ne, hval.injective.eq_iff]
  rw [hfilt, hcell q]

private theorem distinctWeights_of_pat {g : ℕ} {G : ValuationGraph (Fin g)}
    (pat : Fin g → Fin g → Fin 3) (val : Fin 3 → ℕ)
    (hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v)) :
    distinctWeights G =
      ((Finset.univ : Finset (Fin g)).offDiag.image fun uv ↦ pat uv.1 uv.2).image val := by
  ext w; rw [mem_distinctWeights_iff, Finset.mem_image]; constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨pat u v, Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, huv⟩, rfl⟩, (hw u v huv).symm⟩
  · rintro ⟨c, hc, rfl⟩; obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨u, v, (Finset.mem_offDiag.mp huv).2.2, hw u v (Finset.mem_offDiag.mp huv).2.2⟩

private theorem inj_of_pVal_sub_lt {g p k : ℕ} {lam : Fin g → ZMod (p ^ k)}
    (h : ∀ u v : Fin g, u ≠ v → pVal p k (lam u - lam v) < k) : Function.Injective lam := by
  intro u v huv; by_contra hne; exact ne_of_pVal_sub_lt (h u v hne) huv

private def tree2 : SimpleGraph (Fin 2) :=
  adjGraph (fun u v : Fin 2 ↦ decide (u ≠ v)) (by decide) (by decide)
private instance : DecidableRel tree2.Adj := instDecidableRelAdjGraph _ (by decide) (by decide)
private theorem tree2_isTree : tree2.IsTree :=
  adjGraph_isTree (by decide) _ (by decide) (by decide) (by decide) (by decide)
private def tree3Star : SimpleGraph (Fin 3) :=
  adjGraph (fun u v : Fin 3 ↦ decide (u ≠ v ∧ (u = 0 ∨ v = 0))) (by decide) (by decide)
private instance : DecidableRel tree3Star.Adj := instDecidableRelAdjGraph _ (by decide) (by decide)
private theorem tree3Star_isTree : tree3Star.IsTree :=
  adjGraph_isTree (by decide) _ (by decide) (by decide) (by decide) (by decide)
private def tree4Star : SimpleGraph (Fin 4) :=
  adjGraph (fun u v : Fin 4 ↦ decide (u ≠ v ∧ (u = 0 ∨ v = 0))) (by decide) (by decide)
private instance : DecidableRel tree4Star.Adj := instDecidableRelAdjGraph _ (by decide) (by decide)
private theorem tree4Star_isTree : tree4Star.IsTree :=
  adjGraph_isTree (by decide) _ (by decide) (by decide) (by decide) (by decide)
private def tree4Path : SimpleGraph (Fin 4) :=
  adjGraph (fun u v : Fin 4 ↦ decide ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2)) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) (by decide) (by decide)
private instance : DecidableRel tree4Path.Adj := instDecidableRelAdjGraph _ (by decide) (by decide)
private theorem tree4Path_isTree : tree4Path.IsTree :=
  adjGraph_isTree (by decide) _ (by decide) (by decide) (by decide) (by decide)
private def patK2 (_ _ : Fin 2) : Fin 3 := 0
private def patK3Equi (_ _ : Fin 3) : Fin 3 := 0
private def patK3Iso01 (u v : Fin 3) : Fin 3 := if u.1 + v.1 = 1 then 1 else 0
private def patK3Iso12 (u v : Fin 3) : Fin 3 := if u.1 + v.1 = 3 then 1 else 0

private theorem evalDiagIso {g p k A : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam)
    (pat : Fin g → Fin g → Fin 3) (hpat : ∀ u v, pat u v = pat v u) (val : Fin 3 → ℕ)
    (hval : StrictMono val) (hpv : ∀ u v, u ≠ v → pVal p k (lam u - lam v) = val (pat u v))
    (hAut : (Finset.univ.filter fun σ : Equiv.Perm (Fin g) ↦
      ∀ u v : Fin g, u ≠ v → pat (σ u) (σ v) = pat u v).card = A)
    {T : SimpleGraph (Fin g)} (hT : T.IsTree)
    (hreach : ∀ t : Fin 3, ∀ x y : Fin g,
      (patThreshold pat t).Adj x y → (T ⊓ patThreshold pat t).Reachable x y)
    (S : Finset (Fin 3))
    (hdw_pat : (Finset.univ : Finset (Fin g)).offDiag.image (fun uv ↦ pat uv.1 uv.2) = S)
    (f : Fin 3 → ℕ) (hf : ∀ c ∈ S, ∏ L ∈ linkedCells (diagonalValuationGraph lam hlam) T (val c),
        ∏ r ∈ Finset.Icc 1 L.card, phiFactor r p (k - val c) = f c) :
    A * isoClassCount (diagonalValuationGraph lam hlam) p k = p ^ k * ∏ c ∈ S, f c := by
  let G := diagonalValuationGraph lam hlam
  have hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v) := fun u v huv ↦ by
    rw [diagonalValuationGraph_weight_of_ne hlam huv]; exact hpv u v huv
  have hprod := card_isoClassCount_eq_linked_prod G p k hk
    (fun u v huv ↦ diagonalValuationGraph_weight_lt hlam huv)
    (isPermissible_of_pat pat hpat val hval hw hT hreach)
  rw [weightedAut_card_of_pat pat val hval hw, hAut, distinctWeights_of_pat pat val hw, hdw_pat,
    Finset.prod_image (fun a _ b _ hab ↦ hval.injective hab)] at hprod
  rw [hprod]; congr 1
  exact Finset.prod_congr rfl fun c hc ↦ by simpa only [phiFactor_def] using hf c hc

private theorem isoClassCount_k2 {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    let lam : Fin 2 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ i]
    have hlam : Function.Injective lam := inj_of_pVal_sub_lt fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl h | simpa [lam, pVal_neg, pVal_prime_pow (p := p) hi] using hi
    2 * isoClassCount (diagonalValuationGraph lam hlam) p k =
      p ^ k * Nat.totient (p ^ (k - i)) := by
  intro lam hlam; let val : Fin 3 → ℕ := ![i, i + 1, i + 2]
  have hval : StrictMono val := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val]
  have hpv : ∀ u v : Fin 2, u ≠ v → pVal p k (lam u - lam v) = val (patK2 u v) := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv | simpa [lam, val, patK2, pVal_neg] using pVal_prime_pow (p := p) hi
  have hev := evalDiagIso (p := p) (A := 2) hk hlam patK2 (by decide) val hval hpv (by decide)
    tree2_isTree (fun t x y h ↦ reachLe3_sound (by revert t x y h; decide)) {0} (by decide)
    (fun _ ↦ Nat.totient (p ^ (k - i))) fun c hc ↦ by
      obtain rfl := Finset.mem_singleton.mp hc
      rw [linkedProd_of_pat hlam patK2 (by decide) val hval hpv (T := tree2) 0 (fun _ ↦ (0 : Fin 1))
        (fun q ↦ ⟨0, by fin_cases q; rfl⟩)
        (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ reachLe3_sound (by revert u v; decide)⟩)
        (fun _ ↦ 1) (fun q ↦ by fin_cases q; decide), Fintype.prod_unique]
      exact prod_Icc_phiFactor_one (by dsimp only [val, Matrix.cons_val_zero]; omega)
  simpa only [Finset.prod_singleton] using hev

end Helpers

/-! ### 2. Table 1: $4 \times 4$ Types with at Most Two Distinct Eigenvalues -/

section TableOne

/-- Scalar $4 \times 4$ diagonal matrix type `diag(λ, λ, λ, λ)`. -/
def typeFourScalar (p k : ℕ) : MatrixType 4 p k := typeOfSym (diagSym ![0, 0, 0, 0])
/-- Definitional unfolding of `typeFourScalar`. -/
theorem typeFourScalar_def (p k : ℕ) :
    typeFourScalar p k = typeOfSym (diagSym ![0, 0, 0, 0]) := rfl

/-- Partition `(3, 1)` type `diag(λ₁, λ₁, λ₁, λ₂)` with `p ^ i ‖ (λ₁ - λ₂)`. -/
def typeFourThreeOne (p k i : ℕ) : MatrixType 4 p k :=
  typeOfSym (diagSym ![0, 0, 0, (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourThreeOne`. -/
theorem typeFourThreeOne_def (p k i : ℕ) :
    typeFourThreeOne p k i = typeOfSym (diagSym ![0, 0, 0, (p : ZMod (p ^ k)) ^ i]) := rfl

/-- Partition `(2, 2)` type `diag(λ₁, λ₁, λ₂, λ₂)` with `p ^ i ‖ (λ₁ - λ₂)`. -/
def typeFourTwoTwo (p k i : ℕ) : MatrixType 4 p k :=
  typeOfSym (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourTwoTwo`. -/
theorem typeFourTwoTwo_def (p k i : ℕ) : typeFourTwoTwo p k i =
    typeOfSym (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i]) := rfl

/-- Class count `t(typeFourScalar) = p ^ k`. -/
theorem typeClassCount_typeFourScalar (p k : ℕ) [Fact p.Prime] :
    typeClassCount 4 p k (typeFourScalar p k) = p ^ k := by
  classical
  have _ : NeZero (p ^ k) := ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩
  rw [typeClassCount_def, typeFourScalar_def]
  let mk : ZMod (p ^ k) → Sym (ZMod (p ^ k)) 4 := fun x ↦ diagSym ![x, x, x, x]
  have hcnt : ∀ x y : ZMod (p ^ k), (mk x : Multiset (ZMod (p ^ k))).count y =
      if y = x then 4 else 0 := fun x y ↦ by
    rw [diagSym_coe, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter,
      Fin.sum_univ_four]; by_cases hy : y = x <;> simp [hy]
  have hinj : Function.Injective mk := fun x y hxy ↦ by
    have h := congrArg (fun s : Sym (ZMod (p ^ k)) 4 ↦ (s : Multiset (ZMod (p ^ k))).count x) hxy
    rw [hcnt x x, hcnt y x, ite_eq_left rfl] at h; by_contra hne; rw [ite_eq_right hne] at h; omega
  have hset : ∀ x : ZMod (p ^ k), (mk x : Multiset (ZMod (p ^ k))).toFinset = {x} := fun x ↦ by
    ext z; rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcnt x z, Finset.mem_singleton]
    by_cases hz : z = x <;> simp [hz]
  have h0 : (diagSym (![0, 0, 0, 0] : Fin 4 → ZMod (p ^ k)) :
      Multiset (ZMod (p ^ k))).toFinset = {0} := hset 0
  have hfilt : (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) 4 ↦
      typeOfSym s = typeOfSym (diagSym ![0, 0, 0, 0])) = Finset.univ.image mk := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and,
      typeOfSym_eq_iff, hasSameType_iff]; constructor
    · rintro ⟨e, _⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by
        rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, h0, Finset.card_singleton])
      have hcx : (s : Multiset (ZMod (p ^ k))).count x = 4 := by
        have hs4 := Multiset.toFinset_sum_count_eq (s : Multiset (ZMod (p ^ k)))
        rw [hx, Finset.sum_singleton] at hs4; exact hs4.trans s.2
      refine ⟨x, Sym.ext (Multiset.ext.mpr fun y ↦ ?_)⟩
      rw [hcnt x y]; split_ifs with hy
      · exact (hy ▸ hcx).symm
      · symm; rw [Multiset.count_eq_zero, ← Multiset.mem_toFinset, hx, Finset.mem_singleton]
        exact hy
    · rintro ⟨x, rfl⟩; have hx : (mk x : Multiset (ZMod (p ^ k))).toFinset = {x} := hset x
      refine ⟨⟨fun _ ↦ ⟨0, by rw [h0]; simp⟩, fun _ ↦ ⟨x, by rw [hx]; simp⟩,
          fun ⟨z, hz⟩ ↦ Subtype.ext (by simpa [hx, eq_comm] using hz),
          fun ⟨z, hz⟩ ↦ Subtype.ext (by simpa [h0, eq_comm] using hz)⟩,
        fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ ?_⟩
      · have hax : a = x := by simpa [hx] using ha
        change (mk 0 : Multiset (ZMod (p ^ k))).count 0 = (mk x : Multiset (ZMod (p ^ k))).count a
        rw [hax, hcnt 0 0, hcnt x x]; simp
      · have hax : a = x := by simpa [hx] using ha
        have hbx : b = x := by simpa [hx] using hb
        exact absurd (Subtype.ext (hax.trans hbx.symm)) hab
  rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

/-- Centralizer order `c(typeFourScalar) = |GL_4(ZMod (p ^ k))|`. -/
theorem typeCentralizerCard_typeFourScalar (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    typeCentralizerCard 4 p k hk (typeFourScalar p k) =
      Nat.card (GL (Fin 4) (ZMod (p ^ k))) := by
  rw [typeFourScalar_def, typeCentralizerCard_typeOfSym,
    diagSymCentralizerCard_eq (d := ![0, 0, 0, 0]) rfl]
  have hd : (Finset.univ.val.map (![0, 0, 0, 0] : Fin 4 → ZMod (p ^ k)) : Multiset (ZMod (p ^ k))) =
      ∑ i : Fin 1, Multiset.replicate ((![4] : Fin 1 → ℕ) i) ((![0] : Fin 1 → ZMod (p ^ k)) i) := by
    ext x; rw [Multiset.count_map, Fin.sum_univ_one, Multiset.count_replicate, ← Finset.filter_val,
      Finset.card_val, Finset.card_filter, Fin.sum_univ_four]
    by_cases hx : x = 0 <;> simp [hx, eq_comm]
  rw [card_centralizerGL_diagonal_block hk (Function.injective_of_subsingleton ![0]) ![4] hd,
    Fin.prod_univ_one, Fin.prod_univ_one, show Finset.Iio (0 : Fin 1) = ∅ from by decide,
    Finset.prod_empty, mul_one, natCard_GL_congr ((![4] : Fin 1 → ℕ) 0) 4 (p ^ k) rfl]

private theorem k2_typeClassCount_of_mul {p k i A_m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k)
    (m : Fin 2 → ℕ) (hm : ∀ a, 1 ≤ m a) (hsum : ∑ a, m a = 4)
    (hAM : (Finset.univ.filter fun σ : Equiv.Perm (Fin 2) ↦ ∀ x, m (σ x) = m x).card = A_m) :
    A_m * typeClassCount 4 p k (typeOfSym (hsum ▸ multSym m ![0, (p : ZMod (p ^ k)) ^ i])) =
      p ^ k * Nat.totient (p ^ (k - i)) := by
  let lam : Fin 2 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ i]
  have hlam : Function.Injective lam := inj_of_pVal_sub_lt fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl h | simpa [lam, pVal_neg, pVal_prime_pow (p := p) hi] using hi
  have ht := card_typeClassCount_eq_relIndex_mul (p := p) (k := k) hlam hm
  let G := diagonalValuationGraph lam hlam; let val : Fin 3 → ℕ := ![i, i + 1, i + 2]
  have hval : StrictMono val := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val]
  have hw : ∀ u v : Fin 2, u ≠ v → G.weight u v = val (patK2 u v) := fun u v huv ↦ by
    rw [diagonalValuationGraph_weight_of_ne hlam huv]
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv | simpa [lam, val, patK2, pVal_neg] using pVal_prime_pow (p := p) hi
  have hAut : Nat.card (WeightedAut G) = 2 := by
    rw [weightedAut_card_of_pat patK2 val hval hw]; decide
  have hAM' : Nat.card ↥(WeightedAut G ⊓ MultiplicityAut m) = A_m := by
    rw [weightedAut_inter_multiplicityAut_card_of_pat patK2 val hval hw m]; simpa [patK2] using hAM
  have hidx := Subgroup.relIndex_mul_card (MultiplicityAut m) (WeightedAut G)
  rw [inf_comm, hAM', hAut] at hidx
  have hiso := isoClassCount_k2 (p := p) hk hi; change 2 * isoClassCount G p k = _ at hiso
  have cast_tc : ∀ {n : ℕ} (h : n = 4) (s : Sym (ZMod (p ^ k)) n),
      typeClassCount 4 p k (typeOfSym (h ▸ s)) = typeClassCount n p k (typeOfSym s) := by
    rintro _ rfl _; rfl
  rw [cast_tc hsum, ht, ← mul_assoc, mul_comm A_m, hidx, hiso]

/-- Class count `t(typeFourThreeOne i) = p ^ k * φ(p ^ (k - i))`. -/
theorem typeClassCount_typeFourThreeOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    typeClassCount 4 p k (typeFourThreeOne p k i) = p ^ k * Nat.totient (p ^ (k - i)) := by
  have h := k2_typeClassCount_of_mul (p := p) (A_m := 1) hk hi ![3, 1]
    (fun a ↦ by fin_cases a <;> decide) rfl (by decide)
  rw [one_mul, show (typeOfSym (multSym ![3, 1] ![0, (p : ZMod (p ^ k)) ^ i]) :
    MatrixType 4 p k) = typeFourThreeOne p k i from by
      rw [typeFourThreeOne_def, Sym.ext (multSym_fin2_three_one_coe _ _)]] at h; exact h

private theorem k2_centralizer {p k i m0 m1 : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k)
    (d : Fin 4 → ZMod (p ^ k)) (hd : (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) =
      ∑ a : Fin 2, Multiset.replicate ((![m0, m1] : Fin 2 → ℕ) a)
        ((![0, (p : ZMod (p ^ k)) ^ i] : Fin 2 → ZMod (p ^ k)) a)) :
    typeCentralizerCard 4 p k hk (typeOfSym (diagSym d)) =
      p ^ (2 * m0 * m1 * i) * Nat.card (GL (Fin m0) (ZMod (p ^ k))) *
        Nat.card (GL (Fin m1) (ZMod (p ^ k))) := by
  let lam : Fin 2 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ i]
  have hlam : Function.Injective lam := inj_of_pVal_sub_lt fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl h | simpa [lam, pVal_neg, pVal_prime_pow (p := p) hi] using hi
  rw [typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq rfl,
    card_centralizerGL_diagonal_block hk hlam ![m0, m1] hd, Fin.prod_univ_two, Fin.prod_univ_two,
    show Finset.Iio (0 : Fin 2) = ∅ from by decide,
    show Finset.Iio (1 : Fin 2) = {0} from by decide, Finset.prod_empty, Finset.prod_singleton,
    one_mul, natCard_GL_congr ((![m0, m1] : Fin 2 → ℕ) 0) m0 (p ^ k) rfl,
    natCard_GL_congr ((![m0, m1] : Fin 2 → ℕ) 1) m1 (p ^ k) rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lam]
  rw [zero_sub, pVal_neg, pVal_prime_pow (p := p) hi]; ring

/-- Centralizer order `c(typeFourThreeOne i) = p ^ (6 * i) * φ(p ^ k) * |GL_3(ZMod (p ^ k))|`. -/
theorem typeCentralizerCard_typeFourThreeOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    typeCentralizerCard 4 p k hk (typeFourThreeOne p k i) =
      p ^ (6 * i) * Nat.totient (p ^ k) * Nat.card (GL (Fin 3) (ZMod (p ^ k))) := by
  have hd : (Finset.univ.val.map ![0, 0, 0, (p : ZMod (p ^ k)) ^ i] : Multiset (ZMod (p ^ k))) =
      ∑ a : Fin 2, Multiset.replicate ((![3, 1] : Fin 2 → ℕ) a)
        ((![0, (p : ZMod (p ^ k)) ^ i] : Fin 2 → ZMod (p ^ k)) a) := by
    rw [← diagSym_coe, ← multSym_fin2_three_one_coe, multSym_coe_eq_sum_replicate]
  rw [typeFourThreeOne_def, k2_centralizer hk hi _ hd, natCard_GL_one hk]; ring

/-- Integral class-count identity `2 * t(typeFourTwoTwo i) = p ^ k * φ(p ^ (k - i))`. -/
theorem typeClassCount_typeFourTwoTwo {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    2 * typeClassCount 4 p k (typeFourTwoTwo p k i) = p ^ k * Nat.totient (p ^ (k - i)) := by
  have h := k2_typeClassCount_of_mul (p := p) (A_m := 2) hk hi ![2, 2]
    (fun a ↦ by fin_cases a <;> decide) rfl (by decide)
  rw [show (typeOfSym (multSym ![2, 2] ![0, (p : ZMod (p ^ k)) ^ i]) : MatrixType 4 p k) =
    typeFourTwoTwo p k i from by
      rw [typeFourTwoTwo_def, Sym.ext (multSym_fin2_two_two_coe _ _)]] at h; exact h

/-- Rational class count `t(typeFourTwoTwo i) = p ^ k * φ(p ^ (k - i)) / 2`. -/
theorem typeClassCount_rat_typeFourTwoTwo {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    (typeClassCount 4 p k (typeFourTwoTwo p k i) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourTwoTwo (p := p) hk hi)
  push_cast at h; linarith

/-- Centralizer order `c(typeFourTwoTwo i) = p ^ (8 * i) * |GL_2(ZMod (p ^ k))| ^ 2`. -/
theorem typeCentralizerCard_typeFourTwoTwo {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hi : i < k) :
    typeCentralizerCard 4 p k hk (typeFourTwoTwo p k i) =
      p ^ (8 * i) * Nat.card (GL (Fin 2) (ZMod (p ^ k))) ^ 2 := by
  have hd : (Finset.univ.val.map ![(0 : ZMod (p ^ k)), 0, (p : ZMod (p ^ k)) ^ i,
      (p : ZMod (p ^ k)) ^ i] : Multiset (ZMod (p ^ k))) = ∑ a : Fin 2,
      Multiset.replicate ((![2, 2] : Fin 2 → ℕ) a)
        ((![0, (p : ZMod (p ^ k)) ^ i] : Fin 2 → ZMod (p ^ k)) a) := by
    rw [← diagSym_coe, ← multSym_fin2_two_two_coe, multSym_coe_eq_sum_replicate]
  rw [typeFourTwoTwo_def, k2_centralizer hk hi _ hd]; ring
end TableOne

/-! ### 3. Table 2: $4 \times 4$ Types with Three Distinct Eigenvalues (`(2, 1, 1)`) -/
section TableTwo
/-- Partition `(2, 1, 1)` equilateral type `diag(0, 0, p^i, 2p^i)`. -/
def typeFourGOne (p k i : ℕ) : MatrixType 4 p k :=
  typeOfSym (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourGOne`. -/
theorem typeFourGOne_def (p k i : ℕ) : typeFourGOne p k i =
    typeOfSym (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i]) := rfl
/-- Partition `(2, 1, 1)` isosceles type `diag(0, 0, p^j, p^i)` (`i < j`, heavy edge on double
root). -/
def typeFourGTwo (p k i j : ℕ) : MatrixType 4 p k :=
  typeOfSym (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourGTwo`. -/
theorem typeFourGTwo_def (p k i j : ℕ) : typeFourGTwo p k i j =
    typeOfSym (diagSym ![0, 0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i]) := rfl
/-- Partition `(2, 1, 1)` isosceles type `diag(0, 0, p^i, p^i + p^j)` (`i < j`, heavy edge on
simple roots). -/
def typeFourGThree (p k i j : ℕ) : MatrixType 4 p k := typeOfSym (diagSym
  ![0, 0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j])
/-- Definitional unfolding of `typeFourGThree`. -/
theorem typeFourGThree_def (p k i j : ℕ) : typeFourGThree p k i j = typeOfSym (diagSym
    ![0, 0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j]) := rfl

private theorem pVal_eq_of_lt {g p k : ℕ} [Fact p.Prime] {lam : Fin g → ZMod (p ^ k)}
    {pat : Fin g → Fin g → Fin 3} (hpat : ∀ u v, pat u v = pat v u) {val : Fin 3 → ℕ}
    (h : ∀ u v : Fin g, u < v → pVal p k (lam u - lam v) = val (pat u v)) :
    ∀ u v : Fin g, u ≠ v → pVal p k (lam u - lam v) = val (pat u v) := fun u v huv ↦ by
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact h u v hlt
  · rw [← neg_sub, pVal_neg, hpat u v]; exact h v u hlt

private theorem centralizer_two_one_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {a b c : ZMod (p ^ k)} (hab : pVal p k (a - b) < k) (hac : pVal p k (a - c) < k)
    (hbc : pVal p k (b - c) < k) :
    typeCentralizerCard 4 p k hk (typeOfSym (diagSym ![a, a, b, c])) =
      p ^ (4 * pVal p k (a - b) + 4 * pVal p k (a - c) + 2 * pVal p k (b - c)) *
        Nat.totient (p ^ k) ^ 2 * Nat.card (GL (Fin 2) (ZMod (p ^ k))) := by
  let lam : Fin 3 → ZMod (p ^ k) := ![a, b, c]
  have hlam : Function.Injective lam := inj_of_pVal_sub_lt fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> dsimp [lam] at huv ⊢ <;> first
      | exact absurd rfl huv | exact hab | exact hac | exact hbc
      | (rw [← neg_sub, pVal_neg]; first | exact hab | exact hac | exact hbc)
  have hd : (Finset.univ.val.map ![a, a, b, c] : Multiset (ZMod (p ^ k))) =
      ∑ q : Fin 3, Multiset.replicate ((![2, 1, 1] : Fin 3 → ℕ) q) (lam q) := by
    rw [← diagSym_coe, ← multSym_fin3_two_one_one_coe, multSym_coe_eq_sum_replicate]
  rw [typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq rfl,
    card_centralizerGL_diagonal_block hk hlam ![2, 1, 1] hd, Fin.prod_univ_three,
    Fin.prod_univ_three, show Finset.Iio (0 : Fin 3) = ∅ from by decide,
    show Finset.Iio (1 : Fin 3) = {0} from by decide,
    show Finset.Iio (2 : Fin 3) = {0, 1} from by decide, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), one_mul,
    natCard_GL_congr ((![2, 1, 1] : Fin 3 → ℕ) 0) 2 (p ^ k) rfl,
    natCard_GL_congr ((![2, 1, 1] : Fin 3 → ℕ) 1) 1 (p ^ k) rfl,
    natCard_GL_congr ((![2, 1, 1] : Fin 3 → ℕ) 2) 1 (p ^ k) rfl, natCard_GL_one hk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lam, ← pow_add]; ring

private theorem k3_aut {p k : ℕ} [Fact p.Prime] (lam : Fin 3 → ZMod (p ^ k))
    (pat : Fin 3 → Fin 3 → Fin 3) (hpat : ∀ u v, pat u v = pat v u) (val : Fin 3 → ℕ)
    (hval : StrictMono val) (C : Fin 3) (hpat_le : ∀ u v, u ≠ v → pat u v ≤ C) (hC : val C < k)
    (hpv_lt : ∀ u v : Fin 3, u < v → pVal p k (lam u - lam v) = val (pat u v)) (A_G A_m : ℕ)
    (hAut_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      ∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v).card = A_G)
    (hAM_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      (∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v) ∧
      ∀ x, (![2, 1, 1] : Fin 3 → ℕ) (σ x) = ![2, 1, 1] x).card = A_m) :
    ∃ hlam : Function.Injective lam,
      Nat.card (WeightedAut (diagonalValuationGraph lam hlam)) = A_G ∧
      Nat.card ↥(WeightedAut (diagonalValuationGraph lam hlam) ⊓ MultiplicityAut ![2, 1, 1]) = A_m ∧
      (MultiplicityAut ![2, 1, 1]).relIndex (WeightedAut (diagonalValuationGraph lam hlam)) * A_m =
        A_G := by
  have hpv := pVal_eq_of_lt hpat hpv_lt
  have hlam : Function.Injective lam := inj_of_pVal_sub_lt fun u v huv ↦
    (hpv u v huv).symm ▸ (hval.monotone (hpat_le u v huv)).trans_lt hC
  let G := diagonalValuationGraph lam hlam
  have hw : ∀ u v, u ≠ v → G.weight u v = val (pat u v) := fun u v huv ↦ by
    rw [diagonalValuationGraph_weight_of_ne hlam huv]; exact hpv u v huv
  have hAut : Nat.card (WeightedAut G) = A_G := by
    rw [weightedAut_card_of_pat pat val hval hw, hAut_c]
  have hAM : Nat.card ↥(WeightedAut G ⊓ MultiplicityAut ![2, 1, 1]) = A_m := by
    rw [weightedAut_inter_multiplicityAut_card_of_pat pat val hval hw ![2, 1, 1], hAM_c]
  have hidx := Subgroup.relIndex_mul_card (MultiplicityAut ![2, 1, 1]) (WeightedAut G)
  rw [inf_comm, hAM, hAut] at hidx; exact ⟨hlam, hAut, hAM, hidx⟩

private theorem k3_count {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (A_G A_m : ℕ)
    (lam : Fin 3 → ZMod (p ^ k)) (pat : Fin 3 → Fin 3 → Fin 3) (hpat : ∀ u v, pat u v = pat v u)
    (val : Fin 3 → ℕ) (hval : StrictMono val) (C : Fin 3) (hpat_le : ∀ u v, u ≠ v → pat u v ≤ C)
    (hC : val C < k) (hpv_lt : ∀ u v : Fin 3, u < v → pVal p k (lam u - lam v) = val (pat u v))
    (hAut_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      ∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v).card = A_G)
    (hAM_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      (∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v) ∧
      ∀ x, (![2, 1, 1] : Fin 3 → ℕ) (σ x) = ![2, 1, 1] x).card = A_m)
    {T : SimpleGraph (Fin 3)} (hT : T.IsTree)
    (hreachT : ∀ t x y, (patThreshold pat t).Adj x y → (T ⊓ patThreshold pat t).Reachable x y)
    (S : Finset (Fin 3))
    (hdw_pat : (Finset.univ : Finset (Fin 3)).offDiag.image (fun uv ↦ pat uv.1 uv.2) = S)
    (f : Fin 3 → ℕ) (hf : ∀ c ∈ S, ∏ L ∈ linkedCells (diagonalValuationGraph lam
        (inj_of_pVal_sub_lt fun u v huv ↦ (pVal_eq_of_lt hpat hpv_lt u v huv).symm ▸
          (hval.monotone (hpat_le u v huv)).trans_lt hC)) T (val c),
      ∏ r ∈ Finset.Icc 1 L.card, phiFactor r p (k - val c) = f c) :
    A_m * typeClassCount 4 p k (typeOfSym (multSym ![2, 1, 1] lam)) = p ^ k * ∏ c ∈ S, f c := by
  obtain ⟨hlam, _, _, hrel⟩ := k3_aut lam pat hpat val hval C hpat_le hC hpv_lt A_G A_m hAut_c hAM_c
  have ht := card_typeClassCount_eq_relIndex_mul (p := p) (k := k) (m := ![2, 1, 1]) hlam
    (fun a ↦ by fin_cases a <;> decide)
  change typeClassCount 4 p k (typeOfSym (multSym ![2, 1, 1] lam)) = _ at ht
  rw [ht, ← mul_assoc, mul_comm A_m, hrel]
  exact evalDiagIso hk hlam pat hpat val hval (pVal_eq_of_lt hpat hpv_lt) hAut_c hT hreachT S
    hdw_pat f hf

/-- Matrix-type formula (`ℕ` form, `2 < p`): `2 * t(g1(i)) = p ^ k * φ(p ^ (k - i)) * φ₂(p ^ (k
- i))`. -/
theorem typeClassCount_typeFourGOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hi : i < k) : 2 * typeClassCount 4 p k (typeFourGOne p k i) =
      p ^ k * Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i) := by
  let lam : Fin 3 → ZMod (p ^ k) := ![0, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i]
  let val : Fin 3 → ℕ := ![i, i + 1, i + 2]
  have hval : StrictMono val := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val]
  have hpv_lt : ∀ u v : Fin 3, u < v → pVal p k (lam u - lam v) = val (patK3Equi u v) :=
    fun u v huv ↦ by fin_cases u <;> fin_cases v <;> dsimp [lam, val, patK3Equi] at huv ⊢ <;> first
      | exact absurd huv (by decide) | exact pVal_zsub_pow hi
      | (rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hi)
      | (rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i = -((p : ZMod (p ^ k)) ^ i)
          by ring, pVal_neg]; exact pVal_prime_pow hi)
  have h := k3_count (p := p) hk 6 2 lam patK3Equi (by decide) val hval 0 (by decide) hi hpv_lt
    (by decide) (by decide) tree3Star_isTree
    (fun t x y h ↦ reachLe3_sound (by revert t x y h; decide)) {0} (by decide)
    ![Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i), 0, 0] fun c hc ↦ by
      obtain rfl := Finset.mem_singleton.mp hc
      rw [linkedProd_of_pat _ patK3Equi (by decide) val hval (pVal_eq_of_lt (by decide) hpv_lt)
        (T := tree3Star) 0 (fun _ ↦ (0 : Fin 1)) (fun q ↦ ⟨0, by fin_cases q; rfl⟩)
        (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ reachLe3_sound (by revert u v; decide)⟩)
        (fun _ ↦ 2) (fun q ↦ by fin_cases q; decide), Fintype.prod_unique]
      exact prod_Icc_phiFactor_two (by dsimp [val]; omega)
  simp only [Finset.prod_singleton, Matrix.cons_val_zero] at h
  rw [typeFourGOne_def, ← Sym.ext (multSym_fin3_two_one_one_coe _ _ _), h, mul_assoc]

/-- Matrix-type formula (`ℚ` form, `2 < p`): `t(g1(i)) = p ^ k * φ(p ^ (k - i)) * φ₂(p ^ (k -
i)) / 2`. -/
theorem typeClassCount_rat_typeFourGOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hi : i < k) : (typeClassCount 4 p k (typeFourGOne p k i) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (phiFactor 2 p (k - i) : ℚ) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourGOne (p := p) hk hp2 hi)
  push_cast at h; linarith

/-- Matrix-type formula (`2 < p`): `c(g1(i)) = p ^ (10 * i) * φ(p ^ k) ^ 2 * |GL_2(ZMod (p ^
k))|`. -/
theorem typeCentralizerCard_typeFourGOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hi : i < k) : typeCentralizerCard 4 p k hk (typeFourGOne p k i) =
      p ^ (10 * i) * Nat.totient (p ^ k) ^ 2 * Nat.card (GL (Fin 2) (ZMod (p ^ k))) := by
  have hw01 : pVal p k ((0 : ZMod (p ^ k)) - (p : ZMod (p ^ k)) ^ i) = i := pVal_zsub_pow hi
  have hw02 : pVal p k ((0 : ZMod (p ^ k)) - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  have hw12 : pVal p k ((p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i) = i := by
    rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i = -((p : ZMod (p ^ k)) ^ i)
      by ring, pVal_neg]; exact pVal_prime_pow hi
  rw [typeFourGOne_def, centralizer_two_one_one hk (hw01.symm ▸ hi) (hw02.symm ▸ hi)
    (hw12.symm ▸ hi), hw01, hw02, hw12, show 4 * i + 4 * i + 2 * i = 10 * i by omega]

private theorem k3_iso_count {p k i j A_m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) (lam : Fin 3 → ZMod (p ^ k)) (pat : Fin 3 → Fin 3 → Fin 3)
    (hpat : ∀ u v, pat u v = pat v u) (hpat_le : ∀ u v, u ≠ v → pat u v ≤ 1)
    (hpv_lt : ∀ u v, u < v → pVal p k (lam u - lam v) = (![i, j, j + 1] : Fin 3 → ℕ) (pat u v))
    (hAM_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      (∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v) ∧
      ∀ x, (![2, 1, 1] : Fin 3 → ℕ) (σ x) = ![2, 1, 1] x).card = A_m)
    {T : SimpleGraph (Fin 3)} [DecidableRel T.Adj] (hT : T.IsTree)
    (hreachT : ∀ t x y, (patThreshold pat t).Adj x y → (T ⊓ patThreshold pat t).Reachable x y)
    (hdw_pat : (Finset.univ : Finset (Fin 3)).offDiag.image (fun uv ↦ pat uv.1 uv.2) = {0, 1})
    (hcell0 : ∀ q : Fin 1, ((Finset.univ.filter fun e : Sym2 (Fin 3) ↦
      e ∈ T.edgeFinset ∧ Sym2.lift ⟨pat, hpat⟩ e = 0).filter
      fun e ↦ ∀ v ∈ e, (0 : Fin 1) = q).card = 1)
    (comp1 : Fin 3 → Fin 2) (hsurj1 : Function.Surjective comp1)
    (hreach1 : ∀ u v, (T ⊓ patThreshold pat 1).Reachable u v ↔ comp1 u = comp1 v)
    (cell1 : Fin 2 → ℕ) (hcell1 : ∀ q : Fin 2, ((Finset.univ.filter fun e : Sym2 (Fin 3) ↦
      e ∈ T.edgeFinset ∧ Sym2.lift ⟨pat, hpat⟩ e = 1).filter
      fun e ↦ ∀ v ∈ e, comp1 v = q).card = cell1 q)
    (hc1 : (cell1 0 = 1 ∧ cell1 1 = 0) ∨ (cell1 0 = 0 ∧ cell1 1 = 1))
    (hAut_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      ∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v).card = 2) :
    A_m * typeClassCount 4 p k (typeOfSym (multSym ![2, 1, 1] lam)) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) := by
  let val : Fin 3 → ℕ := ![i, j, j + 1]
  have h := k3_count hk 2 A_m lam pat hpat val
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val, hij]) 1 hpat_le hj hpv_lt
    hAut_c hAM_c hT hreachT {0, 1} hdw_pat
    ![Nat.totient (p ^ (k - i)), Nat.totient (p ^ (k - j)), 0] fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · rw [linkedProd_of_pat _ pat hpat val (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
          fin_cases a <;> simp [val, hij]) (pVal_eq_of_lt hpat hpv_lt) (T := T) 0
          (fun _ ↦ (0 : Fin 1)) (fun q ↦ ⟨0, by fin_cases q; rfl⟩)
          (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ by
            rw [patThreshold_zero_eq_top]; exact hT.connected.1 u v⟩) (fun _ ↦ 1) hcell0,
          Fintype.prod_unique]
        exact prod_Icc_phiFactor_one (by dsimp [val]; omega)
      · obtain rfl := Finset.mem_singleton.mp hc'
        rw [linkedProd_of_pat _ pat hpat val (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by
          fin_cases a <;> simp [val, hij]) (pVal_eq_of_lt hpat hpv_lt) (T := T) 1 comp1 hsurj1
          hreach1 cell1 hcell1, Fin.prod_univ_two]
        rcases hc1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          (rw [h0, h1, Finset.Icc_self, Finset.prod_singleton,
            show Finset.Icc 1 0 = ∅ from by decide, Finset.prod_empty];
           dsimp only [val, Matrix.cons_val_one, Matrix.cons_val_zero];
           rw [phiFactor_one_eq_totient (by omega)]; simp only [mul_one, one_mul])
  rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h; rw [h]; ring

private theorem k3Iso01_weights {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k)
    (u v : Fin 3) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i] u) -
      ![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i] v) =
      (![i, j, j + 1] : Fin 3 → ℕ) (patK3Iso01 u v) := by
  fin_cases u <;> fin_cases v <;> dsimp [patK3Iso01] at huv ⊢ <;> first
    | exact absurd huv (by decide) | exact pVal_zsub_pow hj
    | exact pVal_zsub_pow (hij.trans hj) | exact pVal_pow_sub_pow hij hj

/-- Weighted-automorphism relative-index data: `|Aut(G)| = 2`, `|Aut(G) ∩ S_m| = 1`, and
`[Aut(G) : Aut(G) ∩ S_m] = 2`. -/
theorem typeFourGTwo_aut_relIndex {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    ∃ hlam : Function.Injective ![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i],
      Nat.card (WeightedAut (diagonalValuationGraph _ hlam)) = 2 ∧
      Nat.card ↥(WeightedAut (diagonalValuationGraph _ hlam) ⊓ MultiplicityAut ![2, 1, 1]) = 1 ∧
      (MultiplicityAut ![2, 1, 1]).relIndex (WeightedAut (diagonalValuationGraph _ hlam)) = 2 := by
  obtain ⟨hlam, h1, h2, h3⟩ := k3_aut _ patK3Iso01 (by decide) ![i, j, j + 1]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij]) 1 (by decide) hj
    (k3Iso01_weights (p := p) hij hj) 2 1 (by decide) (by decide)
  exact ⟨hlam, h1, h2, by omega⟩

/-- Matrix-type formula (repaired): `t(g2(i, j)) = p ^ k * φ(p ^ (k - i)) * φ(p ^ (k - j))`. -/
theorem typeClassCount_typeFourGTwo {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : typeClassCount 4 p k (typeFourGTwo p k i j) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) := by
  have h := k3_iso_count (p := p) (A_m := 1) hk hij hj
    ![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i] patK3Iso01 (by decide) (by decide)
    (k3Iso01_weights (p := p) hij hj) (by decide) tree3Star_isTree
    (fun t x y h ↦ reachLe3_sound (by revert t x y h; decide)) (by decide)
    (fun q ↦ by fin_cases q; decide) ![0, 0, 1]
    (fun q ↦ by fin_cases q; exacts [⟨0, rfl⟩, ⟨2, rfl⟩])
    (fun u v ↦ ⟨walk_comp_eq_of_adj ![0, 0, 1] fun x y hxy ↦ by
      have h' : (tree3Star ⊓ patThreshold patK3Iso01 1).Adj x y := hxy; revert x y h'; decide,
      fun he ↦ reachLe3_sound (by revert u v he; decide)⟩)
    ![1, 0] (fun q ↦ by fin_cases q <;> decide) (Or.inl ⟨rfl, rfl⟩) (by decide)
  simpa only [one_mul, typeFourGTwo_def, ← Sym.ext (multSym_fin3_two_one_one_coe _ _ _)] using h

/-- Matrix-type formula (`ℚ` form, repaired): `t(g2(i, j)) = p ^ k * φ(p ^ (k - i)) * φ(p ^ (k
- j))`. -/
theorem typeClassCount_rat_typeFourGTwo {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : (typeClassCount 4 p k (typeFourGTwo p k i j) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourGTwo (p := p) hk hij hj)
  push_cast at h; exact h

/-- Centralizer order: `c(g2(i, j)) = p ^ (6 * i + 4 * j) * φ(p ^ k) ^ 2 * |GL_2(ZMod (p ^ k))|`. -/
theorem typeCentralizerCard_typeFourGTwo {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : typeCentralizerCard 4 p k hk (typeFourGTwo p k i j) =
      p ^ (6 * i + 4 * j) * Nat.totient (p ^ k) ^ 2 * Nat.card (GL (Fin 2) (ZMod (p ^ k))) := by
  have h1 := pVal_zsub_pow (p := p) hj; have h2 := pVal_zsub_pow (p := p) (hij.trans hj)
  have h3 := pVal_pow_sub_pow (p := p) hij hj
  rw [typeFourGTwo_def, centralizer_two_one_one hk (h1.symm ▸ hj) (h2.symm ▸ hij.trans hj)
    (h3.symm ▸ hij.trans hj), h1, h2, h3, show 4 * j + 4 * i + 2 * i = 6 * i + 4 * j by omega]

private def tree3Path12 : SimpleGraph (Fin 3) :=
  adjGraph (fun u v : Fin 3 ↦ decide (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) (by decide) (by decide)
private instance : DecidableRel tree3Path12.Adj :=
  instDecidableRelAdjGraph _ (by decide) (by decide)
private theorem tree3Path12_isTree : tree3Path12.IsTree :=
  adjGraph_isTree (by decide) _ (by decide) (by decide) (by decide) (by decide)

private theorem k3Iso12_weights {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k)
    (u v : Fin 3) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j] u) -
      ![0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j] v) =
      (![i, j, j + 1] : Fin 3 → ℕ) (patK3Iso12 u v) := by
  fin_cases u <;> fin_cases v <;> dsimp [patK3Iso12] at huv ⊢ <;> first
    | exact absurd huv (by decide)
    | exact pVal_zsub_pow (hij.trans hj) | exact pVal_zsub_add_pow hij hj
    | (rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
        -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj)

/-- Weighted-automorphism relative-index data: `|Aut(G)| = 2`, `Aut(G) ≤ S_m`, and relative
index `1`. -/
theorem typeFourGThree_aut_relIndex {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k) :
    ∃ hlam : Function.Injective
        ![0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j],
      Nat.card (WeightedAut (diagonalValuationGraph _ hlam)) = 2 ∧
      WeightedAut (diagonalValuationGraph _ hlam) ≤ MultiplicityAut ![2, 1, 1] ∧
      (MultiplicityAut ![2, 1, 1]).relIndex (WeightedAut (diagonalValuationGraph _ hlam)) = 1 := by
  obtain ⟨hlam, h1, h2, h3⟩ := k3_aut _ patK3Iso12 (by decide) ![i, j, j + 1]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij]) 1 (by decide) hj
    (k3Iso12_weights (p := p) hij hj) 2 2 (by decide) (by decide)
  have hle : WeightedAut (diagonalValuationGraph _ hlam) ≤ MultiplicityAut ![2, 1, 1] := by
    have hin := Subgroup.eq_of_le_of_card_ge (inf_le_left :
      WeightedAut (diagonalValuationGraph _ hlam) ⊓ MultiplicityAut ![2, 1, 1] ≤ _) (by rw [h1, h2])
    rw [← hin]; exact inf_le_right
  exact ⟨hlam, h1, hle, by omega⟩

/-- Matrix-type formula (`ℕ` form, repaired): `2 * t(g3(i, j)) = p ^ k * φ(p ^ (k - i)) * φ(p ^
(k - j))`. -/
theorem typeClassCount_typeFourGThree {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : 2 * typeClassCount 4 p k (typeFourGThree p k i j) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) := by
  have h := k3_iso_count (p := p) (A_m := 2) hk hij hj
    ![0, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j]
    patK3Iso12 (by decide) (by decide) (k3Iso12_weights (p := p) hij hj) (by decide)
    tree3Path12_isTree (fun t x y h ↦ reachLe3_sound (by revert t x y h; decide)) (by decide)
    (fun q ↦ by fin_cases q; decide) ![0, 1, 1]
    (fun q ↦ by fin_cases q; exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
    (fun u v ↦ ⟨walk_comp_eq_of_adj ![0, 1, 1] fun x y hxy ↦ by
      have h' : (tree3Path12 ⊓ patThreshold patK3Iso12 1).Adj x y := hxy; revert x y h'; decide,
      fun he ↦ reachLe3_sound (by revert u v he; decide)⟩)
    ![0, 1] (fun q ↦ by fin_cases q <;> decide) (Or.inr ⟨rfl, rfl⟩) (by decide)
  rw [typeFourGThree_def, ← Sym.ext (multSym_fin3_two_one_one_coe _ _ _)]; exact h

/-- Matrix-type formula (`ℚ` form, repaired): `t(g3(i, j)) = p ^ k * φ(p ^ (k - i)) * φ(p ^ (k
- j)) / 2`. -/
theorem typeClassCount_rat_typeFourGThree {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : (typeClassCount 4 p k (typeFourGThree p k i j) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourGThree (p := p) hk hij hj)
  push_cast at h; linarith

/-- Centralizer order: `c(g3(i, j)) = p ^ (8 * i + 2 * j) * φ(p ^ k) ^ 2 * |GL_2(ZMod (p ^ k))|`. -/
theorem typeCentralizerCard_typeFourGThree {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : typeCentralizerCard 4 p k hk (typeFourGThree p k i j) =
      p ^ (8 * i + 2 * j) * Nat.totient (p ^ k) ^ 2 * Nat.card (GL (Fin 2) (ZMod (p ^ k))) := by
  have h1 := pVal_zsub_pow (p := p) (hij.trans hj); have h2 := pVal_zsub_add_pow (p := p) hij hj
  have h3 : pVal p k ((p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j)) =
      j := by
    rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj
  rw [typeFourGThree_def, centralizer_two_one_one hk (h1.symm ▸ hij.trans hj)
    (h2.symm ▸ hij.trans hj) (h3.symm ▸ hj), h1, h2, h3,
    show 4 * i + 4 * i + 2 * j = 8 * i + 2 * j by omega]

/-- Concrete witness in `M_4(ZMod 9)` (`p = 3, k = 2, i = 0, j = 1`):
`((3 : ℚ) / 2) * 3 ^ 2 * φ(9) * φ(3) = 162`, whereas `t(typeFourGTwo 3 2 0 1) = 108` and
`t(typeFourGThree 3 2 0 1) = 54` (summing to `162`). -/
theorem tableTwo_erratum_zmod_nine :
    let lit : ℚ := ((3 : ℚ) / 2) * (3 : ℚ) ^ 2 * (Nat.totient (3 ^ (2 - 0)) : ℚ) *
      (Nat.totient (3 ^ (2 - 1)) : ℚ)
    lit = 162 ∧ typeClassCount 4 3 2 (typeFourGTwo 3 2 0 1) = 108 ∧
      typeClassCount 4 3 2 (typeFourGThree 3 2 0 1) = 54 ∧
      (typeClassCount 4 3 2 (typeFourGTwo 3 2 0 1) : ℚ) ≠ lit ∧
      (typeClassCount 4 3 2 (typeFourGThree 3 2 0 1) : ℚ) ≠ lit ∧
      typeClassCount 4 3 2 (typeFourGTwo 3 2 0 1) +
        typeClassCount 4 3 2 (typeFourGThree 3 2 0 1) = 162 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hg2 := typeClassCount_typeFourGTwo (p := 3) (k := 2) (i := 0) (j := 1)
    (by decide) (by decide) (by decide)
  have hg3 := typeClassCount_typeFourGThree (p := 3) (k := 2) (i := 0) (j := 1)
    (by decide) (by decide) (by decide)
  have ht9 : Nat.totient (3 ^ 2) = 6 := by
    rw [Nat.totient_prime_pow (by decide) (by decide)]; norm_num
  have ht3 : Nat.totient (3 ^ 1) = 2 := by
    rw [Nat.totient_prime_pow (by decide) (by decide)]; norm_num
  simp only [Nat.sub_zero, Nat.reduceSub, ht9, ht3] at hg2 hg3; norm_num at hg2 hg3
  refine ⟨?_, hg2, by omega, ?_, ?_, by omega⟩
  · simp only [Nat.sub_zero, Nat.reduceSub, ht9, ht3]; norm_num
  · simp only [Nat.sub_zero, Nat.reduceSub, ht9, ht3, hg2]; norm_num
  · simp only [Nat.sub_zero, Nat.reduceSub, ht9, ht3, show typeClassCount 4 3 2
      (typeFourGThree 3 2 0 1) = 54 by omega]; norm_num
end TableTwo

/-! ### 4. Table 3: $4 \times 4$ Types with Four Distinct Eigenvalues (`(1, 1, 1, 1)`) -/

section TableThree

private def patK4One (_ _ : Fin 4) : Fin 3 := 0
private def patK4Two (u v : Fin 4) : Fin 3 := if u ≠ v ∧ u.1 < 3 ∧ v.1 < 3 then 1 else 0
private def patK4Three (u v : Fin 4) : Fin 3 := if u.1 + v.1 = 1 ∨ u.1 + v.1 = 5 then 1 else 0
private def patK4Four (u v : Fin 4) : Fin 3 := if u.1 + v.1 = 1 then 1 else 0
private def patK4Five (u v : Fin 4) : Fin 3 :=
  if u.1 + v.1 = 1 then 2 else if u ≠ v ∧ u.1 < 3 ∧ v.1 < 3 then 1 else 0
private def patK4Six (u v : Fin 4) : Fin 3 :=
  if u.1 + v.1 = 1 then 2 else if u.1 + v.1 = 5 then 1 else 0

/-- Matrix-type formula (`k4-1`, `3 < p`): `diag(0, p^i, 2p^i, 3p^i)`. -/
def typeFourKOne (p k i : ℕ) : MatrixType 4 p k := typeOfSym (diagSym
  ![0, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i, 3 * (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourKOne`. -/
theorem typeFourKOne_def (p k i : ℕ) : typeFourKOne p k i = typeOfSym (diagSym
    ![0, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i, 3 * (p : ZMod (p ^ k)) ^ i]) := rfl

/-- Matrix-type formula (`k4-2`, `2 < p`, `i < j`): `diag(0, p^j, 2p^j, p^i)`. -/
def typeFourKTwo (p k i j : ℕ) : MatrixType 4 p k := typeOfSym (diagSym
  ![0, (p : ZMod (p ^ k)) ^ j, 2 * (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourKTwo`. -/
theorem typeFourKTwo_def (p k i j : ℕ) : typeFourKTwo p k i j = typeOfSym (diagSym
    ![0, (p : ZMod (p ^ k)) ^ j, 2 * (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i]) := rfl

/-- Matrix-type formula (`k4-3`, `i < j`): `diag(0, p^j, p^i, p^i + p^j)`. -/
def typeFourKThree (p k i j : ℕ) : MatrixType 4 p k := typeOfSym (diagSym ![0,
  (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j])
/-- Definitional unfolding of `typeFourKThree`. -/
theorem typeFourKThree_def (p k i j : ℕ) : typeFourKThree p k i j = typeOfSym (diagSym ![0,
    (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i,
    (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j]) := rfl

/-- Matrix-type formula (`k4-4`, `2 < p`, `i < j`): `diag(0, p^j, p^i, 2p^i)`. -/
def typeFourKFour (p k i j : ℕ) : MatrixType 4 p k := typeOfSym (diagSym
  ![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourKFour`. -/
theorem typeFourKFour_def (p k i j : ℕ) : typeFourKFour p k i j = typeOfSym (diagSym
    ![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i]) := rfl

/-- Matrix-type formula (`k4-5`, `i < j < m`): `diag(0, p^m, p^j, p^i)`. -/
def typeFourKFive (p k i j m : ℕ) : MatrixType 4 p k := typeOfSym (diagSym
  ![0, (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i])
/-- Definitional unfolding of `typeFourKFive`. -/
theorem typeFourKFive_def (p k i j m : ℕ) : typeFourKFive p k i j m = typeOfSym (diagSym
    ![0, (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i]) := rfl

/-- Matrix-type formula (`k4-6`, `i < j < m`): `diag(0, p^m, p^i, p^i + p^j)`. -/
def typeFourKSix (p k i j m : ℕ) : MatrixType 4 p k := typeOfSym (diagSym ![0,
  (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j])
/-- Definitional unfolding of `typeFourKSix`. -/
theorem typeFourKSix_def (p k i j m : ℕ) : typeFourKSix p k i j m = typeOfSym (diagSym ![0,
    (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ i,
    (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j]) := rfl

private theorem fin4_lt_cases {u v : Fin 4} (h : u < v) :
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by revert u v h; decide

private theorem centralizer_four_of_pat {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (d : Fin 4 → ZMod (p ^ k)) (pat : Fin 4 → Fin 4 → Fin 3) (hpat : ∀ u v, pat u v = pat v u)
    (val : Fin 3 → ℕ) (hval : StrictMono val) (C : Fin 3) (hpat_le : ∀ u v, u ≠ v → pat u v ≤ C)
    (hC : val C < k) (hpv_lt : ∀ u v : Fin 4, u < v → pVal p k (d u - d v) = val (pat u v)) :
    typeCentralizerCard 4 p k hk (typeOfSym (diagSym d)) =
      p ^ (2 * (val (pat 0 1) + val (pat 0 2) + val (pat 1 2) +
        val (pat 0 3) + val (pat 1 3) + val (pat 2 3))) * Nat.totient (p ^ k) ^ 4 := by
  have hpv := pVal_eq_of_lt hpat hpv_lt
  rw [typeCentralizerCard_typeOfSym, diagSymCentralizerCard_eq rfl,
    card_centralizerGL_diagonal_distinct hk (inj_of_pVal_sub_lt fun u v huv ↦
      (hpv u v huv).symm ▸ (hval.monotone (hpat_le u v huv)).trans_lt hC),
    Fin.prod_univ_four, show Finset.Iio (0 : Fin 4) = ∅ from by decide,
    show Finset.Iio (1 : Fin 4) = {0} from by decide,
    show Finset.Iio (2 : Fin 4) = {0, 1} from by decide,
    show Finset.Iio (3 : Fin 4) = {0, 1, 2} from by decide,
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2), one_mul, mul_comm (Nat.totient (p ^ k) ^ 4)]
  congr 1; simp only [← pow_add]; congr 1
  rw [hpv_lt 0 1 (by decide), hpv_lt 0 2 (by decide), hpv_lt 1 2 (by decide),
    hpv_lt 0 3 (by decide), hpv_lt 1 3 (by decide), hpv_lt 2 3 (by decide)]; omega

private theorem k4_count {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (A : ℕ)
    (lam : Fin 4 → ZMod (p ^ k)) (pat : Fin 4 → Fin 4 → Fin 3) (hpat : ∀ u v, pat u v = pat v u)
    (val : Fin 3 → ℕ) (hval : StrictMono val) (C : Fin 3) (hpat_le : ∀ u v, u ≠ v → pat u v ≤ C)
    (hC : val C < k) (hpv_lt : ∀ u v : Fin 4, u < v → pVal p k (lam u - lam v) = val (pat u v))
    (hAut : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      ∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v).card = A)
    {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj] (hT : T.IsTree)
    (hreach : ∀ t x y, (patThreshold pat t).Adj x y →
      reachLe3 (T ⊓ patThreshold pat t) x y = true) (S : Finset (Fin 3))
    (hdw_pat : (Finset.univ : Finset (Fin 4)).offDiag.image (fun uv ↦ pat uv.1 uv.2) = S)
    (f : Fin 3 → ℕ) (hf : ∀ c ∈ S, ∏ L ∈ linkedCells (diagonalValuationGraph lam
        (inj_of_pVal_sub_lt fun u v huv ↦ (pVal_eq_of_lt hpat hpv_lt u v huv).symm ▸
          (hval.monotone (hpat_le u v huv)).trans_lt hC)) T (val c),
      ∏ r ∈ Finset.Icc 1 L.card, phiFactor r p (k - val c) = f c) :
    A * typeClassCount 4 p k (typeOfSym (diagSym lam)) = p ^ k * ∏ c ∈ S, f c := by
  have hpv := pVal_eq_of_lt hpat hpv_lt
  have hlam : Function.Injective lam := inj_of_pVal_sub_lt fun u v huv ↦
    (hpv u v huv).symm ▸ (hval.monotone (hpat_le u v huv)).trans_lt hC
  rw [← isoClassCount_eq_typeClassCount hlam]
  exact evalDiagIso hk hlam pat hpat val hval hpv hAut hT
    (fun t x y hxy ↦ reachLe3_sound (hreach t x y hxy)) S hdw_pat f hf

private theorem k4_count_two {m p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (A c0 : ℕ)
    (lam : Fin 4 → ZMod (p ^ k)) (pat : Fin 4 → Fin 4 → Fin 3) (hpat : ∀ u v, pat u v = pat v u)
    (val : Fin 3 → ℕ) (hval : StrictMono val) (hpat_le : ∀ u v, u ≠ v → pat u v ≤ 1)
    (h1 : val 1 < k) (hpv_lt : ∀ u v : Fin 4, u < v → pVal p k (lam u - lam v) = val (pat u v))
    (hAut : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      ∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v).card = A)
    {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj] (hT : T.IsTree)
    (hreach : ∀ t x y, (patThreshold pat t).Adj x y →
      reachLe3 (T ⊓ patThreshold pat t) x y = true)
    (hdw_pat : (Finset.univ : Finset (Fin 4)).offDiag.image (fun uv ↦ pat uv.1 uv.2) = {0, 1})
    (hcell0 : ∀ q : Fin 1, ((Finset.univ.filter fun e : Sym2 (Fin 4) ↦ e ∈ T.edgeFinset ∧
      Sym2.lift ⟨pat, hpat⟩ e = 0).filter fun e ↦ ∀ v ∈ e, (0 : Fin 1) = q).card = c0)
    (comp1 : Fin 4 → Fin m) (hsurj1 : ∀ q : Fin m, ∃ u : Fin 4, comp1 u = q)
    (hadj1 : ∀ x y : Fin 4, (T ⊓ patThreshold pat 1).Adj x y → comp1 x = comp1 y)
    (hconn1 : ∀ u v : Fin 4, comp1 u = comp1 v → reachLe3 (T ⊓ patThreshold pat 1) u v = true)
    (cell1 : Fin m → ℕ) (hcell1 : ∀ q : Fin m, ((Finset.univ.filter fun e : Sym2 (Fin 4) ↦
      e ∈ T.edgeFinset ∧ Sym2.lift ⟨pat, hpat⟩ e = 1).filter
      fun e ↦ ∀ v ∈ e, comp1 v = q).card = cell1 q)
    (f0 f1 : ℕ) (hf0 : ∏ r ∈ Finset.Icc 1 c0, phiFactor r p (k - val 0) = f0)
    (hf1 : ∏ q : Fin m, ∏ r ∈ Finset.Icc 1 (cell1 q), phiFactor r p (k - val 1) = f1) :
    A * typeClassCount 4 p k (typeOfSym (diagSym lam)) = p ^ k * f0 * f1 := by
  have h := k4_count hk A lam pat hpat val hval 1 hpat_le h1 hpv_lt hAut hT hreach {0, 1} hdw_pat
    ![f0, f1, 0] fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · rw [linkedProd_of_pat _ pat hpat val hval (pVal_eq_of_lt hpat hpv_lt) 0
          (fun _ ↦ (0 : Fin 1)) (fun q ↦ ⟨0, by fin_cases q; rfl⟩)
          (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ by
            rw [patThreshold_zero_eq_top]; exact hT.connected.1 u v⟩) (fun _ ↦ c0) hcell0,
          Fintype.prod_unique, hf0]; rfl
      · obtain rfl := Finset.mem_singleton.mp hc'
        rw [linkedProd_of_pat _ pat hpat val hval (pVal_eq_of_lt hpat hpv_lt) 1 comp1 hsurj1
          (fun u v ↦ ⟨walk_comp_eq_of_adj comp1 hadj1, fun h ↦ reachLe3_sound (hconn1 u v h)⟩)
          cell1 hcell1, hf1]; rfl
  rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h; rw [h]; ring

private theorem k4_count_three {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (A : ℕ)
    (lam : Fin 4 → ZMod (p ^ k)) (pat : Fin 4 → Fin 4 → Fin 3) (hpat : ∀ u v, pat u v = pat v u)
    (val : Fin 3 → ℕ) (hval : StrictMono val) (h2 : val 2 < k)
    (hpv_lt : ∀ u v : Fin 4, u < v → pVal p k (lam u - lam v) = val (pat u v))
    (hAut : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      ∀ u v, u ≠ v → pat (σ u) (σ v) = pat u v).card = A)
    {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj] (hT : T.IsTree)
    (hreach : ∀ t x y, (patThreshold pat t).Adj x y →
      reachLe3 (T ⊓ patThreshold pat t) x y = true)
    (hdw_pat : (Finset.univ : Finset (Fin 4)).offDiag.image (fun uv ↦ pat uv.1 uv.2) = {0, 1, 2})
    (hcell0 : ∀ q : Fin 1, ((Finset.univ.filter fun e : Sym2 (Fin 4) ↦ e ∈ T.edgeFinset ∧
      Sym2.lift ⟨pat, hpat⟩ e = 0).filter fun e ↦ ∀ v ∈ e, (0 : Fin 1) = q).card = 1)
    (comp1 : Fin 4 → Fin 2) (hsurj1 : ∀ q : Fin 2, ∃ u : Fin 4, comp1 u = q)
    (hadj1 : ∀ x y : Fin 4, (T ⊓ patThreshold pat 1).Adj x y → comp1 x = comp1 y)
    (hconn1 : ∀ u v : Fin 4, comp1 u = comp1 v → reachLe3 (T ⊓ patThreshold pat 1) u v = true)
    (cell1 : Fin 2 → ℕ) (hcell1 : ∀ q : Fin 2, ((Finset.univ.filter fun e : Sym2 (Fin 4) ↦
      e ∈ T.edgeFinset ∧ Sym2.lift ⟨pat, hpat⟩ e = 1).filter
      fun e ↦ ∀ v ∈ e, comp1 v = q).card = cell1 q)
    (hc1 : (cell1 0 = 1 ∧ cell1 1 = 0) ∨ (cell1 0 = 0 ∧ cell1 1 = 1))
    (comp2 : Fin 4 → Fin 3) (hsurj2 : ∀ q : Fin 3, ∃ u : Fin 4, comp2 u = q)
    (hadj2 : ∀ x y : Fin 4, (T ⊓ patThreshold pat 2).Adj x y → comp2 x = comp2 y)
    (hconn2 : ∀ u v : Fin 4, comp2 u = comp2 v → reachLe3 (T ⊓ patThreshold pat 2) u v = true)
    (hcell2 : ∀ q : Fin 3, ((Finset.univ.filter fun e : Sym2 (Fin 4) ↦ e ∈ T.edgeFinset ∧
      Sym2.lift ⟨pat, hpat⟩ e = 2).filter fun e ↦ ∀ v ∈ e, comp2 v = q).card = ![1, 0, 0] q) :
    A * typeClassCount 4 p k (typeOfSym (diagSym lam)) =
      p ^ k * Nat.totient (p ^ (k - val 0)) * Nat.totient (p ^ (k - val 1)) *
        Nat.totient (p ^ (k - val 2)) := by
  have hv0 : val 0 < k := (hval (by decide : (0 : Fin 3) < 2)).trans h2
  have hv1 : val 1 < k := (hval (by decide : (1 : Fin 3) < 2)).trans h2
  have h := k4_count hk A lam pat hpat val hval 2 (fun _ _ _ ↦ Fin.le_last _) h2 hpv_lt hAut hT
    hreach {0, 1, 2} hdw_pat ![Nat.totient (p ^ (k - val 0)), Nat.totient (p ^ (k - val 1)),
      Nat.totient (p ^ (k - val 2))] fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · rw [linkedProd_of_pat _ pat hpat val hval (pVal_eq_of_lt hpat hpv_lt) 0
          (fun _ ↦ (0 : Fin 1)) (fun q ↦ ⟨0, by fin_cases q; rfl⟩)
          (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ by
            rw [patThreshold_zero_eq_top]; exact hT.connected.1 u v⟩) (fun _ ↦ 1) hcell0,
          Fintype.prod_unique]
        exact prod_Icc_phiFactor_one (by omega)
      · rcases Finset.mem_insert.mp hc' with rfl | hc''
        · rw [linkedProd_of_pat _ pat hpat val hval (pVal_eq_of_lt hpat hpv_lt) 1 comp1 hsurj1
            (fun u v ↦ ⟨walk_comp_eq_of_adj comp1 hadj1, fun h ↦ reachLe3_sound (hconn1 u v h)⟩)
            cell1 hcell1, Fin.prod_univ_two]
          rcases hc1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            (rw [h0, h1, Finset.Icc_self, Finset.prod_singleton,
              show Finset.Icc 1 0 = ∅ from by decide, Finset.prod_empty];
             simp only [Fin.isValue, Matrix.cons_val_one];
             rw [phiFactor_one_eq_totient (by omega)];
             first | (rw [mul_one]; rfl) | (rw [one_mul]; rfl))
        · obtain rfl := Finset.mem_singleton.mp hc''
          rw [linkedProd_of_pat _ pat hpat val hval (pVal_eq_of_lt hpat hpv_lt) 2 comp2 hsurj2
            (fun u v ↦ ⟨walk_comp_eq_of_adj comp2 hadj2, fun h ↦ reachLe3_sound (hconn2 u v h)⟩)
            ![1, 0, 0] hcell2, Fin.prod_univ_three]
          simp only [Fin.isValue, Matrix.cons_val_zero, Finset.Icc_self, Finset.prod_singleton,
            Matrix.cons_val_one, Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.prod_empty,
            mul_one, Matrix.cons_val]
          exact phiFactor_one_eq_totient (by omega)
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; rw [h]; ring

private theorem k4One_weights {p k i : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hi : i < k)
    (u v : Fin 4) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i,
        3 * (p : ZMod (p ^ k)) ^ i] u) - ![0, (p : ZMod (p ^ k)) ^ i,
        2 * (p : ZMod (p ^ k)) ^ i, 3 * (p : ZMod (p ^ k)) ^ i] v) =
      (![i, i + 1, i + 2] : Fin 3 → ℕ) (patK4One u v) := by
  have hp2 : 2 < p := by omega
  rcases fin4_lt_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [patK4One]
  · exact pVal_zsub_pow hi
  · rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  · rw [zero_sub, pVal_neg]; exact pVal_mul_prime_pow (c := 3) (by decide) hp3 hi
  · rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i = -((p : ZMod (p ^ k)) ^ i)
      by ring, pVal_neg]; exact pVal_prime_pow hi
  · rw [show (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i = -(2 * (p : ZMod (p ^ k)) ^ i)
      by ring, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  · rw [show 2 * (p : ZMod (p ^ k)) ^ i - 3 * (p : ZMod (p ^ k)) ^ i = -((p : ZMod (p ^ k)) ^ i)
      by ring, pVal_neg]; exact pVal_prime_pow hi

/-- Matrix-type formula (`ℕ` form, `3 < p`): `24 * t(k1(i)) = p ^ k * φ(p ^ (k-i)) * φ₂ * φ₃`. -/
theorem typeClassCount_typeFourKOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp3 : 3 < p)
    (hi : i < k) :
    24 * typeClassCount 4 p k (typeFourKOne p k i) =
      p ^ k * Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i) * phiFactor 3 p (k - i) := by
  let val : Fin 3 → ℕ := ![i, i + 1, i + 2]
  have hval : StrictMono val := Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val]
  have h := k4_count (p := p) hk 24 _ patK4One (by decide) val hval 0 (by decide) hi
    (k4One_weights hp3 hi) (by decide) tree4Star_isTree (by decide) {0} (by decide)
    ![Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i) * phiFactor 3 p (k - i), 0, 0]
    fun c hc ↦ by
      obtain rfl := Finset.mem_singleton.mp hc
      rw [linkedProd_of_pat _ patK4One (by decide) val hval
        (pVal_eq_of_lt (by decide) (k4One_weights hp3 hi)) 0 (fun _ ↦ (0 : Fin 1))
        (fun q ↦ ⟨0, by fin_cases q; rfl⟩) (fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ by
          rw [patThreshold_zero_eq_top]; exact tree4Star_isTree.connected.1 u v⟩)
        (fun _ ↦ 3) (by decide), Fintype.prod_unique]
      exact prod_Icc_phiFactor_three (by dsimp [val]; omega)
  simp only [Finset.prod_singleton, Matrix.cons_val_zero] at h; rw [typeFourKOne_def, h]; ring

/-- Matrix-type formula (`ℚ` form, `3 < p`): `t(k1(i)) = p ^ k * φ(p ^ (k-i)) * φ₂ * φ₃ / 24`. -/
theorem typeClassCount_rat_typeFourKOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp3 : 3 < p)
    (hi : i < k) : (typeClassCount 4 p k (typeFourKOne p k i) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (phiFactor 2 p (k - i) : ℚ) *
        (phiFactor 3 p (k - i) : ℚ) / 24 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourKOne (p := p) hk hp3 hi)
  push_cast at h; linarith

/-- Matrix-type formula (`3 < p`): `c(k1(i)) = p ^ (12 * i) * φ(p ^ k) ^ 4`. -/
theorem typeCentralizerCard_typeFourKOne {p k i : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp3 : 3 < p)
    (hi : i < k) :
    typeCentralizerCard 4 p k hk (typeFourKOne p k i) = p ^ (12 * i) * Nat.totient (p ^ k) ^ 4 := by
  rw [typeFourKOne_def, centralizer_four_of_pat hk _ patK4One (by decide) ![i, i + 1, i + 2]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp) 0 (by decide) hi
    (k4One_weights hp3 hi)]
  congr 2; dsimp [patK4One]; ring

private theorem k4Two_weights {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hij : i < j)
    (hj : j < k) (u v : Fin 4) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ j, 2 * (p : ZMod (p ^ k)) ^ j,
        (p : ZMod (p ^ k)) ^ i] u) - ![0, (p : ZMod (p ^ k)) ^ j,
        2 * (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i] v) =
      (![i, j, j + 1] : Fin 3 → ℕ) (patK4Two u v) := by
  have hi : i < k := hij.trans hj
  rcases fin4_lt_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [patK4Two]
  · exact pVal_zsub_pow hj
  · rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hj
  · exact pVal_zsub_pow hi
  · rw [show (p : ZMod (p ^ k)) ^ j - 2 * (p : ZMod (p ^ k)) ^ j = -((p : ZMod (p ^ k)) ^ j)
      by ring, pVal_neg]; exact pVal_prime_pow hj
  · exact pVal_pow_sub_pow hij hj
  · rw [pVal_sub_of_ne (by rw [pVal_two_mul_pow hp2 hj, pVal_prime_pow hi]; exact hij.ne'),
      pVal_two_mul_pow hp2 hj, pVal_prime_pow hi, min_eq_right hij.le]

/-- Matrix-type formula (`ℕ` form, `2 < p`, `i < j`): `6 * t(k2(i, j)) = p ^ k * φ(p ^ (k-i)) *
φ(p ^ (k-j)) * φ₂(p ^ (k-j))`. -/
theorem typeClassCount_typeFourKTwo {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) : 6 * typeClassCount 4 p k (typeFourKTwo p k i j) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) * phiFactor 2 p (k - j) := by
  let val : Fin 3 → ℕ := ![i, j, j + 1]
  have h := k4_count_two (p := p) hk 6 1 _ patK4Two (by decide) val
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val, hij]) (by decide) hj
    (k4Two_weights hp2 hij hj) (by decide) tree4Star_isTree (by decide) (by decide) (by decide)
    ![0, 0, 0, 1] (by decide) (by decide) (by decide) ![2, 0] (by decide)
    (Nat.totient (p ^ (k - i))) (Nat.totient (p ^ (k - j)) * phiFactor 2 p (k - j))
    (prod_Icc_phiFactor_one (by dsimp [val]; omega))
    (by rw [Fin.prod_univ_two]; simp [val, prod_Icc_phiFactor_two (by omega : 1 ≤ k - j)])
  rw [typeFourKTwo_def, h]; ring

/-- Matrix-type formula (`ℚ` form, `2 < p`, `i < j`): `t(k2(i, j)) = p ^ k * φ(p ^ (k-i)) * φ(p
^ (k-j)) * φ₂(p ^ (k-j)) / 6`. -/
theorem typeClassCount_rat_typeFourKTwo {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) : (typeClassCount 4 p k (typeFourKTwo p k i j) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) *
        (phiFactor 2 p (k - j) : ℚ) / 6 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourKTwo (p := p) hk hp2 hij hj)
  push_cast at h; linarith

/-- Matrix-type formula (`2 < p`, `i < j`): `c(k2(i, j)) = p ^ (6 * i + 6 * j) * φ(p ^ k) ^ 4`. -/
theorem typeCentralizerCard_typeFourKTwo {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) : typeCentralizerCard 4 p k hk (typeFourKTwo p k i j) =
      p ^ (6 * i + 6 * j) * Nat.totient (p ^ k) ^ 4 := by
  rw [typeFourKTwo_def, centralizer_four_of_pat hk _ patK4Two (by decide) ![i, j, j + 1]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij]) 1 (by decide) hj
    (k4Two_weights hp2 hij hj)]; congr 2; dsimp [patK4Two]; ring

private theorem k4Three_weights {p k i j : ℕ} [Fact p.Prime] (hij : i < j) (hj : j < k)
    (u v : Fin 4) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i,
        (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j] u) - ![0, (p : ZMod (p ^ k)) ^ j,
        (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j] v) =
      (![i, j, j + 1] : Fin 3 → ℕ) (patK4Three u v) := by
  have hi : i < k := hij.trans hj
  rcases fin4_lt_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [patK4Three]
  · exact pVal_zsub_pow hj
  · exact pVal_zsub_pow hi
  · exact pVal_zsub_add_pow hij hj
  · exact pVal_pow_sub_pow hij hj
  · rw [show (p : ZMod (p ^ k)) ^ j - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ i) by ring, pVal_neg]; exact pVal_prime_pow hi
  · rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj

/-- Matrix-type formula (`ℕ` form, `i < j`): `8 * t(k3(i, j)) = p ^ k * φ(p ^ (k-i)) * φ(p ^
(k-j))^2`. -/
theorem typeClassCount_typeFourKThree {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : 8 * typeClassCount 4 p k (typeFourKThree p k i j) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) ^ 2 := by
  let val : Fin 3 → ℕ := ![i, j, j + 1]
  have h := k4_count_two (p := p) hk 8 1 _ patK4Three (by decide) val
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val, hij]) (by decide) hj
    (k4Three_weights hij hj) (by decide) tree4Path_isTree (by decide) (by decide) (by decide)
    ![0, 0, 1, 1] (by decide) (by decide) (by decide) ![1, 1] (by decide)
    (Nat.totient (p ^ (k - i))) (Nat.totient (p ^ (k - j)) ^ 2)
    (prod_Icc_phiFactor_one (by dsimp [val]; omega))
    (by rw [Fin.prod_univ_two]; simp [val, phiFactor_one_eq_totient (by omega : 1 ≤ k - j), sq])
  rw [typeFourKThree_def]; exact h

/-- Matrix-type formula (`ℚ` form, `i < j`): `t(k3(i, j)) = p ^ k * φ(p ^ (k-i)) * φ(p ^
(k-j))^2 / 8`. -/
theorem typeClassCount_rat_typeFourKThree {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : (typeClassCount 4 p k (typeFourKThree p k i j) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) ^ 2 / 8 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourKThree (p := p) hk hij hj)
  push_cast at h; linarith

/-- Matrix-type formula (`i < j`): `c(k3(i, j)) = p ^ (8 * i + 4 * j) * φ(p ^ k) ^ 4`. -/
theorem typeCentralizerCard_typeFourKThree {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hj : j < k) : typeCentralizerCard 4 p k hk (typeFourKThree p k i j) =
      p ^ (8 * i + 4 * j) * Nat.totient (p ^ k) ^ 4 := by
  rw [typeFourKThree_def, centralizer_four_of_pat hk _ patK4Three (by decide) ![i, j, j + 1]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij]) 1 (by decide) hj
    (k4Three_weights hij hj)]; congr 2; dsimp [patK4Three]; ring

private theorem k4Four_weights {p k i j : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hij : i < j)
    (hj : j < k) (u v : Fin 4) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i,
        2 * (p : ZMod (p ^ k)) ^ i] u) - ![0, (p : ZMod (p ^ k)) ^ j,
        (p : ZMod (p ^ k)) ^ i, 2 * (p : ZMod (p ^ k)) ^ i] v) =
      (![i, j, j + 1] : Fin 3 → ℕ) (patK4Four u v) := by
  have hi : i < k := hij.trans hj
  rcases fin4_lt_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [patK4Four]
  · exact pVal_zsub_pow hj
  · exact pVal_zsub_pow hi
  · rw [zero_sub, pVal_neg]; exact pVal_two_mul_pow hp2 hi
  · exact pVal_pow_sub_pow hij hj
  · rw [pVal_sub_of_ne (by rw [pVal_prime_pow hj, pVal_two_mul_pow hp2 hi]; exact hij.ne'),
      pVal_prime_pow hj, pVal_two_mul_pow hp2 hi, min_eq_right hij.le]
  · rw [show (p : ZMod (p ^ k)) ^ i - 2 * (p : ZMod (p ^ k)) ^ i = -((p : ZMod (p ^ k)) ^ i)
      by ring, pVal_neg]; exact pVal_prime_pow hi

/-- Matrix-type formula (`ℕ` form, `2 < p`, `i < j`): `4 * t(k4(i, j)) = p ^ k * φ(p ^ (k-i)) *
φ₂(p ^ (k-i)) * φ(p ^ (k-j))`. -/
theorem typeClassCount_typeFourKFour {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) : 4 * typeClassCount 4 p k (typeFourKFour p k i j) =
      p ^ k * Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i) * Nat.totient (p ^ (k - j)) := by
  let val : Fin 3 → ℕ := ![i, j, j + 1]
  have h := k4_count_two (p := p) hk 4 2 _ patK4Four (by decide) val
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val, hij]) (by decide) hj
    (k4Four_weights hp2 hij hj) (by decide) tree4Star_isTree (by decide) (by decide) (by decide)
    ![0, 0, 1, 2] (by decide) (by decide) (by decide) ![1, 0, 0] (by decide)
    (Nat.totient (p ^ (k - i)) * phiFactor 2 p (k - i)) (Nat.totient (p ^ (k - j)))
    (prod_Icc_phiFactor_two (by dsimp [val]; omega))
    (by rw [Fin.prod_univ_three]; simp [val, phiFactor_one_eq_totient (by omega : 1 ≤ k - j)])
  rw [typeFourKFour_def, h]; ring

/-- Matrix-type formula (`ℚ` form, `2 < p`, `i < j`): `t(k4(i, j)) = p ^ k * φ(p ^ (k-i)) *
φ₂(p ^ (k-i)) * φ(p ^ (k-j)) / 4`. -/
theorem typeClassCount_rat_typeFourKFour {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) : (typeClassCount 4 p k (typeFourKFour p k i j) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (phiFactor 2 p (k - i) : ℚ) *
        (Nat.totient (p ^ (k - j)) : ℚ) / 4 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourKFour (p := p) hk hp2 hij hj)
  push_cast at h; linarith

/-- Matrix-type formula (`2 < p`, `i < j`): `c(k4(i, j)) = p ^ (10 * i + 2 * j) * φ(p ^ k) ^ 4`. -/
theorem typeCentralizerCard_typeFourKFour {p k i j : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hp2 : 2 < p)
    (hij : i < j) (hj : j < k) : typeCentralizerCard 4 p k hk (typeFourKFour p k i j) =
      p ^ (10 * i + 2 * j) * Nat.totient (p ^ k) ^ 4 := by
  rw [typeFourKFour_def, centralizer_four_of_pat hk _ patK4Four (by decide) ![i, j, j + 1]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij]) 1 (by decide) hj
    (k4Four_weights hp2 hij hj)]; congr 2; dsimp [patK4Four]; ring

private theorem k4Five_weights {p k i j m : ℕ} [Fact p.Prime] (hij : i < j) (hjm : j < m)
    (hm : m < k) (u v : Fin 4) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ j,
        (p : ZMod (p ^ k)) ^ i] u) - ![0, (p : ZMod (p ^ k)) ^ m,
        (p : ZMod (p ^ k)) ^ j, (p : ZMod (p ^ k)) ^ i] v) =
      (![i, j, m] : Fin 3 → ℕ) (patK4Five u v) := by
  rcases fin4_lt_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [patK4Five]
  · exact pVal_zsub_pow hm
  · exact pVal_zsub_pow (hjm.trans hm)
  · exact pVal_zsub_pow (hij.trans (hjm.trans hm))
  · exact pVal_pow_sub_pow hjm hm
  · exact pVal_pow_sub_pow (hij.trans hjm) hm
  · exact pVal_pow_sub_pow hij (hjm.trans hm)

/-- Matrix-type formula (`ℕ` form, `i < j < m`): `2 * t(k5(i, j, m)) = p ^ k * φ(p ^ (k-i)) *
φ(p ^ (k-j)) * φ(p ^ (k-m))`. -/
theorem typeClassCount_typeFourKFive {p k i j m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hjm : j < m) (hm : m < k) : 2 * typeClassCount 4 p k (typeFourKFive p k i j m) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) *
        Nat.totient (p ^ (k - m)) := by
  let val : Fin 3 → ℕ := ![i, j, m]
  have h := k4_count_three (p := p) hk 2 _ patK4Five (by decide) val
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val, hij, hjm]) hm
    (k4Five_weights hij hjm hm) (by decide) tree4Star_isTree (by decide) (by decide) (by decide)
    ![0, 0, 0, 1] (by decide) (by decide) (by decide) ![1, 0] (by decide) (Or.inl ⟨rfl, rfl⟩)
    ![0, 0, 1, 2] (by decide) (by decide) (by decide) (by decide)
  rw [typeFourKFive_def]
  simpa only [val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

/-- Matrix-type formula (`ℚ` form, `i < j < m`): `t(k5(i, j, m)) = p ^ k * φ(p ^ (k-i)) * φ(p ^
(k-j)) * φ(p ^ (k-m)) / 2`. -/
theorem typeClassCount_rat_typeFourKFive {p k i j m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hjm : j < m) (hm : m < k) : (typeClassCount 4 p k (typeFourKFive p k i j m) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) *
        (Nat.totient (p ^ (k - m)) : ℚ) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourKFive (p := p) hk hij hjm hm)
  push_cast at h; linarith

/-- Matrix-type formula (`i < j < m`): `c(k5(i, j, m)) = p ^ (6*i + 4*j + 2*m) * φ(p ^ k) ^ 4`. -/
theorem typeCentralizerCard_typeFourKFive {p k i j m : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hij : i < j) (hjm : j < m) (hm : m < k) :
    typeCentralizerCard 4 p k hk (typeFourKFive p k i j m) =
      p ^ (6 * i + 4 * j + 2 * m) * Nat.totient (p ^ k) ^ 4 := by
  rw [typeFourKFive_def, centralizer_four_of_pat hk _ patK4Five (by decide) ![i, j, m]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij, hjm]) 2 (by decide) hm
    (k4Five_weights hij hjm hm)]; congr 2; dsimp [patK4Five]; ring

private theorem k4Six_weights {p k i j m : ℕ} [Fact p.Prime] (hij : i < j) (hjm : j < m)
    (hm : m < k) (u v : Fin 4) (huv : u < v) :
    pVal p k ((![0, (p : ZMod (p ^ k)) ^ m, (p : ZMod (p ^ k)) ^ i,
        (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j] u) - ![0, (p : ZMod (p ^ k)) ^ m,
        (p : ZMod (p ^ k)) ^ i, (p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j] v) =
      (![i, j, m] : Fin 3 → ℕ) (patK4Six u v) := by
  have hi : i < k := hij.trans (hjm.trans hm)
  have hj : j < k := hjm.trans hm; have hijm : i < m := hij.trans hjm
  rcases fin4_lt_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [patK4Six]
  · exact pVal_zsub_pow hm
  · exact pVal_zsub_pow hi
  · exact pVal_zsub_add_pow hij hj
  · exact pVal_pow_sub_pow hijm hm
  · rw [pVal_sub_of_ne (by rw [pVal_prime_pow hm, pVal_add_pow hij hj]; exact hijm.ne'),
      pVal_prime_pow hm, pVal_add_pow hij hj, min_eq_right hijm.le]
  · rw [show (p : ZMod (p ^ k)) ^ i - ((p : ZMod (p ^ k)) ^ i + (p : ZMod (p ^ k)) ^ j) =
      -((p : ZMod (p ^ k)) ^ j) by ring, pVal_neg]; exact pVal_prime_pow hj

/-- Matrix-type formula (`ℕ` form, `i < j < m`): `4 * t(k6(i, j, m)) = p ^ k * φ(p ^ (k-i)) *
φ(p ^ (k-j)) * φ(p ^ (k-m))`. -/
theorem typeClassCount_typeFourKSix {p k i j m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hjm : j < m) (hm : m < k) : 4 * typeClassCount 4 p k (typeFourKSix p k i j m) =
      p ^ k * Nat.totient (p ^ (k - i)) * Nat.totient (p ^ (k - j)) *
        Nat.totient (p ^ (k - m)) := by
  let val : Fin 3 → ℕ := ![i, j, m]
  have h := k4_count_three (p := p) hk 4 _ patK4Six (by decide) val
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [val, hij, hjm]) hm
    (k4Six_weights hij hjm hm) (by decide) tree4Path_isTree (by decide) (by decide) (by decide)
    ![0, 0, 1, 1] (by decide) (by decide) (by decide) ![0, 1] (by decide) (Or.inr ⟨rfl, rfl⟩)
    ![0, 0, 1, 2] (by decide) (by decide) (by decide) (by decide)
  rw [typeFourKSix_def]
  simpa only [val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h

/-- Matrix-type formula (`ℚ` form, `i < j < m`): `t(k6(i, j, m)) = p ^ k * φ(p ^ (k-i)) * φ(p ^
(k-j)) * φ(p ^ (k-m)) / 4`. -/
theorem typeClassCount_rat_typeFourKSix {p k i j m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hij : i < j)
    (hjm : j < m) (hm : m < k) : (typeClassCount 4 p k (typeFourKSix p k i j m) : ℚ) =
      (p : ℚ) ^ k * (Nat.totient (p ^ (k - i)) : ℚ) * (Nat.totient (p ^ (k - j)) : ℚ) *
        (Nat.totient (p ^ (k - m)) : ℚ) / 4 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (typeClassCount_typeFourKSix (p := p) hk hij hjm hm)
  push_cast at h; linarith

/-- Matrix-type formula (`i < j < m`): `c(k6(i, j, m)) = p ^ (8*i + 2*j + 2*m) * φ(p ^ k) ^ 4`. -/
theorem typeCentralizerCard_typeFourKSix {p k i j m : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hij : i < j) (hjm : j < m) (hm : m < k) :
    typeCentralizerCard 4 p k hk (typeFourKSix p k i j m) =
      p ^ (8 * i + 2 * j + 2 * m) * Nat.totient (p ^ k) ^ 4 := by
  rw [typeFourKSix_def, centralizer_four_of_pat hk _ patK4Six (by decide) ![i, j, m]
    (Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a <;> simp [hij, hjm]) 2 (by decide) hm
    (k4Six_weights hij hjm hm)]; congr 2; dsimp [patK4Six]; ring

end TableThree

end Papers.arxiv_2412_11358
