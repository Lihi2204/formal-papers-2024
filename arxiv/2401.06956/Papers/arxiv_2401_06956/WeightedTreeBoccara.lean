module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wei, Yingyi Wu, Bin Xu, "A note on
   Rational Maps with three branching points on the Riemann sphere", arXiv:2401.06956,
   https://arxiv.org/abs/2401.06956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06956.Defs
public import TauCeti.Combinatorics.PermutationTriple.Basic
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Multiset.Fold
import Mathlib.GroupTheory.Perm.Fin

/-!
# Weighted Bipartite Tree Boccara Existence and Trivial Orbifold Coverings

Proves genus-0 Boccara existence for pairs of partitions `(a, b)` of `k ≥ 1` with
`a.card + b.card = x + 1` and `x ≤ k / gcd(a + b)` via inductive leaf insertion on weighted
bipartite trees, together with the trivial-orbifold-covering property
`HasTrivialOrbifoldCoverings`.

## Main declarations

- `Papers.«arxiv-2401.06956».exists_connected_permutationTriple_with_trivialOrbifoldCoverings`:
  constructs a connected degree-`k` permutation triple `T` realizing cycle types
  `(a, b, x ::ₘ replicate (k - x) 1)` with `HasTrivialOrbifoldCoverings T`.

## Source correspondence

Corresponds to the genus-0 case of Boccara's cycle-product theorem (Boccara 1982, cited in
Section 3 of `arXiv:2401.06956v1`, `main.tex`), used to establish
the sufficiency directions of Theorems 4–5 and Examples 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2401_06956

open Equiv Equiv.Perm Function Multiset

/-! ### Section 1: Multiset GCD and Weighted Bipartite Tree Arithmetic -/

private def mgcd (s : Multiset ℕ) : ℕ := s.fold Nat.gcd 0

private lemma dvd_mgcd_iff {d : ℕ} {s : Multiset ℕ} : d ∣ mgcd s ↔ ∀ x ∈ s, d ∣ x := by
  induction s using Multiset.induction_on with
  | empty => simp [mgcd]
  | cons a s ih =>
    rw [mgcd, Multiset.fold_cons_left, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨h1, h2⟩ x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ h1) (ih.mp h2 x),
      fun h => ⟨h a (Multiset.mem_cons_self _ _),
        ih.mpr fun x hx => h x (Multiset.mem_cons_of_mem hx)⟩⟩

private lemma mgcd_dvd_of_mem {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : mgcd s ∣ x :=
  dvd_mgcd_iff.mp dvd_rfl x hx

private lemma mgcd_dvd_sum (s : Multiset ℕ) : mgcd s ∣ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact Nat.dvd_add (mgcd_dvd_of_mem (Multiset.mem_cons_self a s))
      (dvd_trans (dvd_mgcd_iff.mpr fun x hx => mgcd_dvd_of_mem (Multiset.mem_cons_of_mem hx)) ih)

private lemma mgcd_pos_of_nonempty {s : Multiset ℕ} (hne : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < mgcd s :=
  let ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  Nat.pos_of_dvd_of_pos (mgcd_dvd_of_mem hx) (hpos x hx)

private lemma add_ne_zero_left {s t : Multiset ℕ} (hs : s ≠ 0) : s + t ≠ 0 := fun h => by
  have hc := congrArg Multiset.card h; rw [Multiset.card_add, Multiset.card_zero] at hc
  exact hs (Multiset.card_eq_zero.mp (by omega))

private lemma mgcd_map_div {s : Multiset ℕ} (hpos : 0 < mgcd s) :
    mgcd (s.map (· / mgcd s)) = 1 := by
  set g := mgcd s; set c := mgcd (s.map (· / g))
  have ⟨q, hq⟩ : g * c ∣ g := dvd_mgcd_iff.mpr fun x hx => by
    have hmul := Nat.mul_dvd_mul_left g (mgcd_dvd_of_mem (Multiset.mem_map_of_mem (· / g) hx))
    rwa [Nat.mul_div_cancel' (mgcd_dvd_of_mem hx)] at hmul
  exact Nat.dvd_one.mp ⟨q, Nat.eq_of_mul_eq_mul_left hpos (by linarith)⟩

private lemma map_mul_div_eq {s : Multiset ℕ} {g : ℕ} (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' s]
  exact Multiset.map_congr rfl fun x hx => Nat.mul_div_cancel' (hdvd x hx)

private lemma sum_map_div {s : Multiset ℕ} {g : ℕ} (hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).sum = s.sum / g := by
  have hmul : g * (s.map (· / g)).sum = s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add,
        ih fun x hx => hdvd x (Multiset.mem_cons_of_mem hx),
        Nat.mul_div_cancel' (hdvd a (Multiset.mem_cons_self a s)), Multiset.sum_cons]
  rw [← hmul, Nat.mul_div_cancel_left _ hg]

private lemma mul_card_le_sum {s : Multiset ℕ} {c : ℕ} (hle : ∀ x ∈ s, c ≤ x) :
    c * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hle a (Multiset.mem_cons_self a s)
    have := ih fun x hx => hle x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, Multiset.sum_cons, mul_add, mul_one]; omega

private lemma map_erase_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s : Multiset α) (a : α) :
    (s.erase a).map f = (s.map f).erase (f a) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [Multiset.erase_cons_tail _ hxa, Multiset.map_cons, Multiset.map_cons,
        Multiset.erase_cons_tail _ (fun h => hxa (hf h)), ih]

private inductive IsTreeRealizable : Multiset ℕ → Multiset ℕ → Prop
  | base (m : ℕ) (hm : 1 ≤ m) : IsTreeRealizable {m} {m}
  | dual {a b : Multiset ℕ} : IsTreeRealizable a b → IsTreeRealizable b a
  | addWhiteLeaf {a b : Multiset ℕ} (h : IsTreeRealizable a b) (v m : ℕ)
      (hv : v ∈ b) (hm : 1 ≤ m) : IsTreeRealizable (m ::ₘ a) ((v + m) ::ₘ (b.erase v))

private lemma IsTreeRealizable.scale {a b : Multiset ℕ} (h : IsTreeRealizable a b)
    {g : ℕ} (hg : 1 ≤ g) : IsTreeRealizable (a.map (g * ·)) (b.map (g * ·)) := by
  induction h with
  | base m hm => simpa using IsTreeRealizable.base (g * m) (Nat.mul_pos hg hm)
  | dual _ ih => exact ih.dual
  | @addWhiteLeaf a' b' _ v m hv hm ih =>
    rw [Multiset.map_cons, Multiset.map_cons, mul_add,
      map_erase_of_injective (mul_right_injective₀ (by omega)) b' v]
    exact ih.addWhiteLeaf (g * v) (g * m) (Multiset.mem_map_of_mem _ hv) (Nat.mul_pos hg hm)

private lemma isTreeRealizable_star {a : Multiset ℕ} (hne : a ≠ 0) (hpos : ∀ p ∈ a, 0 < p) :
    IsTreeRealizable a {a.sum} := by
  induction a using Multiset.induction_on with
  | empty => contradiction
  | cons m s ih =>
    have hm : 1 ≤ m := hpos m (Multiset.mem_cons_self m s)
    by_cases hs : s = 0
    · subst hs; simpa using IsTreeRealizable.base m hm
    · simpa [Multiset.sum_cons, add_comm] using
        (ih hs fun p hp => hpos p (Multiset.mem_cons_of_mem hp)).addWhiteLeaf s.sum m
          (Multiset.mem_singleton_self _) hm

private lemma isTreeRealizable_step_white {a b : Multiset ℕ}
    (ih : ∀ a' b' : Multiset ℕ, a'.card + b'.card < a.card + b.card →
      a'.sum = b'.sum → 0 < a'.sum → (∀ p ∈ a', 0 < p) → (∀ p ∈ b', 0 < p) →
      a'.card + b'.card - 1 ≤ a'.sum / mgcd (a' + b') → IsTreeRealizable a' b')
    (hsum : a.sum = b.sum) (ha_pos : ∀ p ∈ a, 0 < p) (hb_pos : ∀ p ∈ b, 0 < p)
    (ha2 : 2 ≤ a.card) (hb2 : 2 ≤ b.card)
    (hgcd1 : mgcd (a + b) = 1) (hk : a.card + b.card - 1 ≤ a.sum)
    {m : ℕ} (hm_a : m ∈ a) (hm_min : ∀ x ∈ a + b, m ≤ x) (hv_ex : ∃ v ∈ b, m < v) :
    IsTreeRealizable a b := by
  set k := a.sum; have hm_pos : 0 < m := ha_pos m hm_a; set a₁ := a.erase m
  have ha₁_card : a₁.card = a.card - 1 := by
    rw [Multiset.card_erase_of_mem hm_a, Nat.pred_eq_sub_one]
  have ha₁_sum : a₁.sum = k - m := by
    have h1 := Multiset.sum_cons m a₁; rw [Multiset.cons_erase hm_a] at h1; omega
  have ha₁_pos : ∀ p ∈ a₁, 0 < p := fun p hp => ha_pos p (Multiset.mem_of_mem_erase hp)
  have ha₁_ne : a₁ ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at ha₁_card; omega
  have hkm_pos : 0 < k - m := by
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero ha₁_ne
    have := Multiset.le_sum_of_mem hu; have := ha₁_pos u hu; omega
  let b₁ : ℕ → Multiset ℕ := fun v => (v - m) ::ₘ b.erase v
  have hb₁_props : ∀ v ∈ b, m < v →
      (b₁ v).card = b.card ∧ (b₁ v).sum = k - m ∧ ∀ p ∈ b₁ v, 0 < p := fun v hv hmv => by
    have h1 := Multiset.sum_cons v (b.erase v); rw [Multiset.cons_erase hv] at h1
    refine ⟨by simp only [b₁, Multiset.card_cons, Multiset.card_erase_of_mem hv,
        Nat.pred_eq_sub_one]; omega, by simp only [b₁, Multiset.sum_cons]; omega, fun p hp =>
      (Multiset.mem_cons.mp hp).elim (fun h => by omega)
        (fun h => hb_pos p (Multiset.mem_of_mem_erase h))⟩
  have finish : ∀ v ∈ b, m < v →
      a₁.card + (b₁ v).card - 1 ≤ (k - m) / mgcd (a₁ + b₁ v) → IsTreeRealizable a b := by
    intro v hv hmv hq; obtain ⟨hbc, hbs, hbp⟩ := hb₁_props v hv hmv
    have hstep := (ih a₁ (b₁ v) (by omega) (by rw [ha₁_sum, hbs]) (by omega) ha₁_pos hbp
      (by rwa [ha₁_sum])).addWhiteLeaf (v - m) m (Multiset.mem_cons_self _ _) hm_pos
    rwa [Multiset.cons_erase hm_a, Nat.sub_add_cancel (le_of_lt hmv), Multiset.erase_cons_head,
      Multiset.cons_erase hv] at hstep
  have hdvd_ab_one : ∀ {d v : ℕ}, v ∈ b → d ∣ mgcd (a₁ + b₁ v) → d ∣ m → d ∣ v → d = 1 := by
    intro d v hv hd hdm hdv
    have hall : d ∣ mgcd (a + b) := dvd_mgcd_iff.mpr fun x hx => by
      rcases Multiset.mem_add.mp hx with hx | hx
      · by_cases hxm : x = m
        · exact hxm ▸ hdm
        · exact dvd_trans hd (mgcd_dvd_of_mem (Multiset.mem_add.mpr
            (.inl ((Multiset.mem_erase_of_ne hxm).mpr hx))))
      · by_cases hxv : x = v
        · exact hxv ▸ hdv
        · exact dvd_trans hd (mgcd_dvd_of_mem (Multiset.mem_add.mpr
            (.inr (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hxv).mpr hx)))))
    rwa [hgcd1, Nat.dvd_one] at hall
  by_cases hcaseA : ∃ v ∈ b, m < v ∧ mgcd (a₁ + b₁ v) = 1
  · obtain ⟨v, hv, hmv, hg1⟩ := hcaseA; obtain ⟨hbc, -, -⟩ := hb₁_props v hv hmv
    refine finish v hv hmv ?_; rw [hg1, Nat.div_one]
    by_cases hm1 : m = 1
    · omega
    · have hm2 : 2 ≤ m := by omega
      have hma : m * a.card ≤ k :=
        mul_card_le_sum fun x hx => hm_min x (Multiset.mem_add.mpr (.inl hx))
      have hmb : m * b.card ≤ k :=
        hsum ▸ mul_card_le_sum fun x hx => hm_min x (Multiset.mem_add.mpr (.inr hx))
      have := Nat.mul_le_mul_right (a.card - 1) hm2
      have := Nat.mul_le_mul_right (b.card - 1) hm2
      have : m * (a.card - 1) ≤ k - m := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      have : m * (b.card - 1) ≤ k - m := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      omega
  · push Not at hcaseA
    have hge2 : ∀ v ∈ b, m < v → 2 ≤ mgcd (a₁ + b₁ v) := fun v hv hmv => by
      obtain ⟨-, -, hbp⟩ := hb₁_props v hv hmv
      have hpos_g := mgcd_pos_of_nonempty (add_ne_zero_left ha₁_ne)
        fun x hx => (Multiset.mem_add.mp hx).elim (ha₁_pos x) (hbp x)
      have := hcaseA v hv hmv; omega
    obtain ⟨v₁, hv₁, hmv₁⟩ := hv_ex
    have hbe_ne : b.erase v₁ ≠ 0 := fun h0 => by
      have hc := Multiset.card_erase_of_mem hv₁
      rw [h0, Multiset.card_zero, Nat.pred_eq_sub_one] at hc; omega
    obtain ⟨v₂, hv₂e⟩ := Multiset.exists_mem_of_ne_zero hbe_ne
    have hv₂ : v₂ ∈ b := Multiset.mem_of_mem_erase hv₂e
    have herase_sym : ∀ {x y : ℕ}, x ∈ b → y ∈ b.erase x → x ∈ b.erase y := fun {x y} hx hy =>
      if hxy : x = y then hxy ▸ hy else (Multiset.mem_erase_of_ne hxy).mpr hx
    have hmv₂ : m < v₂ := by
      have hle := hm_min v₂ (Multiset.mem_add.mpr (.inr hv₂)); by_contra hnot
      have heq : v₂ = m := (by omega); have hg₁2 := hge2 v₁ hv₁ hmv₁
      have hg₁m : mgcd (a₁ + b₁ v₁) ∣ m :=
        heq ▸ mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem hv₂e)))
      have hg₁v₁ : mgcd (a₁ + b₁ v₁) ∣ v₁ := by
        have hvm : mgcd (a₁ + b₁ v₁) ∣ v₁ - m :=
          mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _)))
        have := Nat.dvd_add hvm hg₁m; rwa [Nat.sub_add_cancel (le_of_lt hmv₁)] at this
      have := hdvd_ab_one hv₁ dvd_rfl hg₁m hg₁v₁; omega
    have hfinish_pair : ∀ u₁ u₂ : ℕ, u₁ ∈ b → m < u₁ → u₂ ∈ b.erase u₁ → m < u₂ →
        mgcd (a₁ + b₁ u₁) ≤ mgcd (a₁ + b₁ u₂) → IsTreeRealizable a b := by
      intro u₁ u₂ hu₁ hmu₁ hu₂e hmu₂ hle
      have hu₂ : u₂ ∈ b := Multiset.mem_of_mem_erase hu₂e
      set g₁ := mgcd (a₁ + b₁ u₁); set g₂ := mgcd (a₁ + b₁ u₂)
      have hg₁2 := hge2 u₁ hu₁ hmu₁; have hg₂2 := hge2 u₂ hu₂ hmu₂
      have hcop : Nat.Coprime g₁ g₂ := by
        set d := Nat.gcd g₁ g₂
        have hd1 : d ∣ g₁ := Nat.gcd_dvd_left _ _; have hd2 : d ∣ g₂ := Nat.gcd_dvd_right _ _
        have hdu₁ : d ∣ u₁ := dvd_trans hd2 (mgcd_dvd_of_mem (Multiset.mem_add.mpr
          (.inr (Multiset.mem_cons_of_mem (herase_sym hu₁ hu₂e)))))
        have hdu₁m : d ∣ u₁ - m :=
          dvd_trans hd1 (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))))
        have hdm : d ∣ m := by
          have := Nat.dvd_sub hdu₁ hdu₁m; rwa [Nat.sub_sub_self (le_of_lt hmu₁)] at this
        exact hdvd_ab_one hu₁ hd1 hdm hdu₁
      have hg₂3 : 3 ≤ g₂ := by
        by_contra hlt; have : g₁ = 2 := (by omega); have : g₂ = 2 := (by omega)
        simp [‹g₁ = 2›, ‹g₂ = 2›] at hcop
      have hmul3 : ∀ x, 0 < x → g₁ ∣ x → g₂ ∣ x → 3 * g₁ ≤ x := fun x hx h1 h2 => by
        have := Nat.le_of_dvd hx (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
        have : 3 * g₁ ≤ g₁ * g₂ := by rw [mul_comm]; exact Nat.mul_le_mul_left g₁ hg₂3
        omega
      have ha₁_bound : 3 * g₁ * a₁.card ≤ k - m := by
        rw [← ha₁_sum]; exact mul_card_le_sum fun x hx => hmul3 x (ha₁_pos x hx)
          (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inl hx)))
          (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inl hx)))
      set brest := (b.erase u₁).erase u₂
      have hbrest_card : brest.card = b.card - 2 := by
        rw [Multiset.card_erase_of_mem hu₂e, Multiset.card_erase_of_mem hu₁,
          Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
      have hbrest_bound : 3 * g₁ * brest.card ≤ brest.sum := mul_card_le_sum fun x hx => by
        have hx1 := Multiset.mem_of_mem_erase hx
        have hx2 : x ∈ b.erase u₂ :=
          Multiset.mem_of_mem_erase (by rwa [Multiset.erase_comm] : x ∈ (b.erase u₂).erase u₁)
        exact hmul3 x (hb_pos x (Multiset.mem_of_mem_erase hx1))
          (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem hx1))))
          (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem hx2))))
      have hu₁m_ge : g₁ ≤ u₁ - m := Nat.le_of_dvd (by omega)
        (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))))
      have hu₂_ge : g₁ ≤ u₂ := Nat.le_of_dvd (hb_pos u₂ hu₂)
        (mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem hu₂e))))
      obtain ⟨hbc, hbs, -⟩ := hb₁_props u₁ hu₁ hmu₁
      have hb₁_bound : 2 * g₁ + 3 * g₁ * brest.card ≤ k - m := by
        have h1 : b.erase u₁ = u₂ ::ₘ brest := (Multiset.cons_erase hu₂e).symm
        have h2 : (b₁ u₁).sum = (u₁ - m) + u₂ + brest.sum := by
          simp only [b₁, h1, Multiset.sum_cons]; omega
        omega
      have hg₁_dvd_km : g₁ ∣ k - m := ha₁_sum ▸ dvd_trans (dvd_mgcd_iff.mpr fun x hx =>
        mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inl hx))) (mgcd_dvd_sum a₁)
      set q := (k - m) / g₁; have hq_eq : g₁ * q = k - m := Nat.mul_div_cancel' hg₁_dvd_km
      have hq1 : 3 * (a.card - 1) ≤ q :=
        Nat.le_of_mul_le_mul_left (by rw [hq_eq, ← ha₁_card]; linarith) (by omega)
      have hq2 : 2 + 3 * (b.card - 2) ≤ q :=
        Nat.le_of_mul_le_mul_left (by rw [hq_eq, ← hbrest_card]; linarith) (by omega)
      exact finish u₁ hu₁ hmu₁ (by change a₁.card + (b₁ u₁).card - 1 ≤ q; omega)
    by_cases hle : mgcd (a₁ + b₁ v₁) ≤ mgcd (a₁ + b₁ v₂)
    · exact hfinish_pair v₁ v₂ hv₁ hmv₁ hv₂e hmv₂ hle
    · exact hfinish_pair v₂ v₁ hv₂ hmv₂ (herase_sym hv₁ hv₂e) hmv₁ (by omega)

private theorem isTreeRealizable_of_gcd_le
    {a b : Multiset ℕ} (hsum : a.sum = b.sum) (hpos_sum : 0 < a.sum)
    (ha_pos : ∀ p ∈ a, 0 < p) (hb_pos : ∀ p ∈ b, 0 < p)
    (hgcd : a.card + b.card - 1 ≤ a.sum / mgcd (a + b)) :
    IsTreeRealizable a b := by
  classical
  induction hn : a.card + b.card using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    have ha_ne : a ≠ 0 := fun h0 => by rw [h0, Multiset.sum_zero] at hpos_sum; omega
    have hb_ne : b ≠ 0 := fun h0 => by rw [h0, Multiset.sum_zero] at hsum; omega
    set g := mgcd (a + b)
    have hg_pos : 0 < g := mgcd_pos_of_nonempty (add_ne_zero_left ha_ne)
      fun x hx => (Multiset.mem_add.mp hx).elim (ha_pos x) (hb_pos x)
    have hdvd_a : ∀ x ∈ a, g ∣ x := fun x hx => mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inl hx))
    have hdvd_b : ∀ x ∈ b, g ∣ x := fun x hx => mgcd_dvd_of_mem (Multiset.mem_add.mpr (.inr hx))
    set a' := a.map (· / g); set b' := b.map (· / g)
    have ha'_sum : a'.sum = a.sum / g := sum_map_div hg_pos hdvd_a
    have hb'_sum : b'.sum = b.sum / g := sum_map_div hg_pos hdvd_b
    have hdiv_pos : ∀ {s : Multiset ℕ}, (∀ p ∈ s, 0 < p) → (∀ x ∈ s, g ∣ x) →
        ∀ p ∈ s.map (· / g), 0 < p := fun hps hds p hp => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
      exact Nat.div_pos (Nat.le_of_dvd (hps x hx) (hds x hx)) hg_pos
    have ha'_pos := hdiv_pos ha_pos hdvd_a; have hb'_pos := hdiv_pos hb_pos hdvd_b
    have hmgcd' : mgcd (a' + b') = 1 :=
      (Multiset.map_add _ a b).symm ▸ mgcd_map_div hg_pos
    have ha'_ne : a' ≠ 0 := by simp [a', ha_ne]
    have hb'_ne : b' ≠ 0 := by simp [b', hb_ne]
    have hsum' : a'.sum = b'.sum := by rw [ha'_sum, hb'_sum, hsum]
    have hk' : a'.card + b'.card - 1 ≤ a'.sum := by simpa [a', b', ha'_sum] using hgcd
    have hreal' : IsTreeRealizable a' b' := by
      by_cases hbc1 : b'.card = 1
      · obtain ⟨k₀, hk₀⟩ := Multiset.card_eq_one.mp hbc1
        rw [hk₀, (by rw [hk₀] at hsum'; simpa using hsum'.symm : k₀ = a'.sum)]
        exact isTreeRealizable_star ha'_ne ha'_pos
      · by_cases hac1 : a'.card = 1
        · obtain ⟨k₀, hk₀⟩ := Multiset.card_eq_one.mp hac1
          rw [hk₀, (by rw [hk₀] at hsum'; simpa using hsum' : k₀ = b'.sum)]
          exact (isTreeRealizable_star hb'_ne hb'_pos).dual
        · have ha'2 : 2 ≤ a'.card := by have := Multiset.card_pos.mpr ha'_ne; omega
          have hb'2 : 2 ≤ b'.card := by have := Multiset.card_pos.mpr hb'_ne; omega
          have hab_ne : (a' + b').toFinset.Nonempty := by
            obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero ha'_ne
            exact ⟨x, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hx))⟩
          set m := (a' + b').toFinset.min' hab_ne
          have hm_mem : m ∈ a' + b' := Multiset.mem_toFinset.mp (Finset.min'_mem _ hab_ne)
          have hm_min : ∀ x ∈ a' + b', m ≤ x := fun x hx =>
            Finset.min'_le _ x (Multiset.mem_toFinset.mpr hx)
          have hex_gt : ∃ y ∈ a' + b', m < y := by
            by_contra hall; push Not at hall
            have heq : ∀ y ∈ a' + b', y = m := fun y hy => le_antisymm (hall y hy) (hm_min y hy)
            have hm1 : m = 1 :=
              Nat.dvd_one.mp (hmgcd' ▸ dvd_mgcd_iff.mpr fun y hy => by rw [heq y hy])
            have hall_one : ∀ s : Multiset ℕ, (∀ y ∈ s, y = 1) → s.sum = s.card := fun s hs => by
              conv_lhs => rw [Multiset.eq_replicate.mpr ⟨rfl, hs⟩]; simp
            have hca := hall_one a' fun y hy => (heq y (Multiset.mem_add.mpr (.inl hy))).trans hm1
            have hcb := hall_one b' fun y hy => (heq y (Multiset.mem_add.mpr (.inr hy))).trans hm1
            omega
          have hsym : (m ∈ a' ∧ ∃ v ∈ b', m < v) ∨ (m ∈ b' ∧ ∃ u ∈ a', m < u) := by
            by_cases hvb : ∃ v ∈ b', m < v
            · by_cases hma : m ∈ a'
              · exact Or.inl ⟨hma, hvb⟩
              · have hmb : m ∈ b' := (Multiset.mem_add.mp hm_mem).resolve_left hma
                obtain ⟨u₀, hu₀⟩ := Multiset.exists_mem_of_ne_zero ha'_ne
                exact Or.inr ⟨hmb, u₀, hu₀, lt_of_le_of_ne
                  (hm_min u₀ (Multiset.mem_add.mpr (.inl hu₀))) (fun h => hma (h ▸ hu₀))⟩
            · push Not at hvb; obtain ⟨v₀, hv₀⟩ := Multiset.exists_mem_of_ne_zero hb'_ne
              have hmb : m ∈ b' := by
                have := le_antisymm (hvb v₀ hv₀) (hm_min v₀ (Multiset.mem_add.mpr (.inr hv₀)))
                rwa [← this]
              obtain ⟨y, hy, hmy⟩ := hex_gt
              exact (Multiset.mem_add.mp hy).elim (fun hya => Or.inr ⟨hmb, y, hya, hmy⟩)
                (fun hyb => absurd (hvb y hyb) (not_le_of_gt hmy))
          have ih' : ∀ c d : Multiset ℕ, c.card + d.card < a'.card + b'.card →
              c.sum = d.sum → 0 < c.sum → (∀ p ∈ c, 0 < p) → (∀ p ∈ d, 0 < p) →
              c.card + d.card - 1 ≤ c.sum / mgcd (c + d) → IsTreeRealizable c d :=
            fun c d hlt hs hp hc hd hg =>
              ih (c.card + d.card) (by simp [a', b'] at hlt; omega) hs hp hc hd hg rfl
          rcases hsym with ⟨hma, hvb⟩ | ⟨hmb, hua⟩
          · exact isTreeRealizable_step_white ih' hsum' ha'_pos hb'_pos ha'2 hb'2 hmgcd' hk'
              hma hm_min hvb
          · exact (isTreeRealizable_step_white (fun c d hlt => ih' c d (by omega)) hsum'.symm
              hb'_pos ha'_pos hb'2 ha'2 (by rwa [add_comm]) (by omega) hmb
              (by simpa [add_comm] using hm_min) hua).dual
    have hscaled := hreal'.scale hg_pos
    rwa [map_mul_div_eq hdvd_a, map_mul_div_eq hdvd_b] at hscaled

/-! ### Section 2: Cycle Helpers, `GoodTriple`, Base Case, and Duality -/

private lemma perm_pow_inv_apply_eq_iff {α : Type*} (σ : Perm α) (n : ℕ) (x : α) :
    (σ⁻¹ ^ n) x = x ↔ (σ ^ n) x = x := by
  constructor <;> intro h
  · have h1 := congrArg (σ ^ n) h
    rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply] at h1; exact h1.symm
  · have h1 := congrArg (σ⁻¹ ^ n) h
    rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply] at h1; exact h1.symm

private lemma minimalPeriod_eq_of_isPeriodicPt_iff {α β : Type*} {f : α → α} {g : β → β}
    {x : α} {y : β} (h : ∀ n, IsPeriodicPt f n x ↔ IsPeriodicPt g n y) :
    minimalPeriod f x = minimalPeriod g y := by
  classical
  simp only [minimalPeriod, show x ∈ periodicPts f ↔ y ∈ periodicPts g by simp [mem_periodicPts, h]]
  split_ifs with hx
  · congr 1; funext n; exact propext (and_congr_right fun _ => h n)
  · rfl

private lemma minimalPeriod_perm_inv {α : Type*} (σ : Perm α) (x : α) :
    minimalPeriod (⇑(σ⁻¹)) x = minimalPeriod (⇑σ) x :=
  minimalPeriod_eq_of_isPeriodicPt_iff fun n => by
    simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow]; exact perm_pow_inv_apply_eq_iff σ n x

private lemma sameCycle_minimalPeriod_eq {α : Type*} {σ : Perm α} {x y : α}
    (h : σ.SameCycle x y) : minimalPeriod (⇑σ) x = minimalPeriod (⇑σ) y := by
  obtain ⟨k, rfl⟩ := h
  refine (minimalPeriod_eq_of_isPeriodicPt_iff fun n => ?_).symm
  simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow]
  rw [show (σ ^ n) ((σ ^ k) x) = (σ ^ k) ((σ ^ n) x) by
    rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast σ n, ← zpow_add, ← zpow_add, add_comm]]
  exact (σ ^ k).injective.eq_iff

private lemma minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (x : α) :
    minimalPeriod (⇑(e.permCongr σ)) (e x) = minimalPeriod (⇑σ) x :=
  minimalPeriod_eq_of_isPeriodicPt_iff fun n => by
    simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow,
      show (e.permCongr σ) ^ n = e.permCongr (σ ^ n) from (map_pow e.permCongrHom σ n).symm,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

private lemma sameCycle_apply_iff {α : Type*} (σ : Perm α) (x y : α) :
    σ.SameCycle x (σ y) ↔ σ.SameCycle x y :=
  ⟨fun h => h.trans (SameCycle.refl σ y).apply_right.symm,
   fun h => h.trans (SameCycle.refl σ y).apply_right⟩

private lemma sameCycle_inv_iff {α : Type*} {σ : Perm α} {x y : α} :
    σ⁻¹.SameCycle x y ↔ σ.SameCycle x y := ⟨fun h => by simpa using h.inv, SameCycle.inv⟩

private lemma card_subtype_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x : α) :
    Fintype.card {y : α // σ.SameCycle x y} = minimalPeriod (⇑σ) x := by
  classical
  rw [← ncard_setOf_sameCycle, Set.ncard_eq_toFinset_card', Fintype.card_subtype]
  congr 1; ext y; simp

private lemma map_pow_of_comm {α β : Type*} (π : α → β) (f : Perm α) (g : Perm β)
    (h : ∀ x, π (f x) = g (π x)) (n : ℕ) (x : α) : π ((f ^ n) x) = (g ^ n) (π x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih, pow_succ']; rfl

private lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x
private lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_zpow_mod {α : Type*} {m : ℕ} (hm : 0 < m) (g : Perm α) (hgm : g ^ m = 1)
    (t : ℤ) : g ^ t = g ^ (t % (m : ℤ)).toNat := by
  have hdiv : t = (m : ℤ) * (t / (m : ℤ)) + t % (m : ℤ) := by
    linarith [Int.mul_ediv_add_emod t (m : ℤ)]
  conv_lhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, hgm, one_zpow, one_mul, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))]

private lemma map_inv_of_comm {α β : Type*} (π : α → β) (f : Perm α) (g : Perm β)
    (h : ∀ x, π (f x) = g (π x)) (x : α) : π (f⁻¹ x) = g⁻¹ (π x) := by
  have h1 := h (f⁻¹ x); rw [perm_apply_inv] at h1
  have h2 := congrArg (fun z => g⁻¹ z) h1; rw [perm_inv_apply] at h2; exact h2.symm

private lemma map_zpow_of_comm {α β : Type*} (π : α → β) (f : Perm α) (g : Perm β)
    (h : ∀ x, π (f x) = g (π x)) (n : ℤ) (x : α) : π ((f ^ n) x) = (g ^ n) (π x) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Perm.mul_apply, ih, h, zpow_add_one]; rfl
  | pred n ih => rw [zpow_sub_one, Perm.mul_apply, ih, map_inv_of_comm π f g h, zpow_sub_one]; rfl

private lemma exists_minimalPeriod_eq_of_mem_fullCycleType {α : Type*} [Fintype α]
    [DecidableEq α] {σ : Perm α} {v : ℕ} (hv : v ∈ fullCycleType σ) :
    ∃ x : α, minimalPeriod (⇑σ) x = v := by
  classical
  let f : Quotient (SameCycle.setoid σ) → ℕ :=
    Quotient.lift (minimalPeriod (⇑σ)) fun _ _ h => sameCycle_minimalPeriod_eq h
  rw [fullCycleType_eq_map_univ σ (Equiv.refl _) (f := f) fun _ => rfl, Multiset.mem_map] at hv
  obtain ⟨q, -, hq⟩ := hv; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨x, hq⟩

private lemma finRotate_pow_zero {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((finRotate m) ^ i.val) ⟨0, hm⟩ = i := by
  rcases i with ⟨n, hn⟩; induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hne : (⟨n, by omega⟩ : Fin (m' + 1)) ≠ Fin.last m' := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    ext; rw [coe_finRotate_of_ne_last hne]

private lemma finRotate_sameCycle {m : ℕ} (x y : Fin m) : (finRotate m).SameCycle x y :=
  SameCycle.symm (⟨x.val, by simpa using finRotate_pow_zero (Fin.pos x) x⟩ :
    (finRotate m).SameCycle ⟨0, Fin.pos x⟩ x) |>.trans
    ⟨y.val, by simpa using finRotate_pow_zero (Fin.pos x) y⟩

private lemma minimalPeriod_finRotate {m : ℕ} (x : Fin m) :
    minimalPeriod (⇑(finRotate m)) x = m := by
  rw [minimalPeriod_eq_natCard_of_forall_sameCycle (finRotate m) (finRotate_sameCycle x) x,
    Nat.card_fin]

private lemma fullCycleType_finRotate {m : ℕ} (hm : 0 < m) : fullCycleType (finRotate m) = {m} := by
  simpa using fullCycleType_of_forall_sameCycle (finRotate m) (x := (⟨0, hm⟩ : Fin m))
    (finRotate_sameCycle ⟨0, hm⟩)

/-- Stronger inductive invariant for permutation triples realized by weighted bipartite trees. -/
private structure GoodTriple (k : ℕ) (a b : Multiset ℕ) where
  triple : TauCeti.PermutationTriple k
  connected : triple.IsConnected
  fullCycleType_σ0 : fullCycleType triple.σ0 = a
  fullCycleType_σ1 : fullCycleType triple.σ1 = b
  trivialCover : HasTrivialOrbifoldCoverings triple
  hub : Fin k
  minimalPeriod_hub : minimalPeriod (⇑triple.σinf) hub = a.card + b.card - 1
  fixed_outside_hub : ∀ i : Fin k, ¬ triple.σinf.SameCycle hub i → triple.σinf i = i
  σ0_meets_hub : ∀ i : Fin k, ∃ c : Fin k, triple.σinf.SameCycle hub c ∧ triple.σ0.SameCycle i c
  σ1_meets_hub : ∀ i : Fin k, ∃ c : Fin k, triple.σinf.SameCycle hub c ∧ triple.σ1.SameCycle i c

private lemma GoodTriple.fullCycleType_σinf {k : ℕ} {a b : Multiset ℕ} (G : GoodTriple k a b) :
    fullCycleType G.triple.σinf =
      (a.card + b.card - 1) ::ₘ Multiset.replicate (k - (a.card + b.card - 1)) 1 := by
  classical
  set σ := G.triple.σinf; have hp := sameCycle_apply_iff σ G.hub
  rw [fullCycleType_eq_add_subtypePerm σ _ hp]
  have hcard_p : Fintype.card {i : Fin k // σ.SameCycle G.hub i} = a.card + b.card - 1 := by
    rw [card_subtype_sameCycle, G.minimalPeriod_hub]
  have hleft : (σ.subtypePerm hp).fullCycleType = {a.card + b.card - 1} := by
    rw [fullCycleType_of_forall_sameCycle (σ.subtypePerm hp)
      (x := (⟨G.hub, SameCycle.refl σ G.hub⟩ : {i : Fin k // σ.SameCycle G.hub i}))
      fun y => (sameCycle_subtypePerm (f := σ) (h := hp)).mpr y.2, hcard_p]
  have hright_one : σ.subtypePerm (p := fun i => ¬ σ.SameCycle G.hub i)
      (fun i => not_congr (hp i)) = 1 := by
    ext ⟨i, hi⟩; exact congrArg Fin.val (G.fixed_outside_hub i hi)
  rw [hleft, hright_one, fullCycleType_one, Fintype.card_subtype_compl, Fintype.card_fin,
    hcard_p, Multiset.singleton_add]

private def goodTriple_base (m : ℕ) (hm : 1 ≤ m) : GoodTriple m {m} {m} := by
  set σ0 : Perm (Fin m) := finRotate m
  let T : TauCeti.PermutationTriple m :=
    { σ0 := σ0, σ1 := σ0⁻¹, σinf := 1, product_eq_one := by simp }
  have hconn : T.IsConnected := by
    rw [TauCeti.PermutationTriple.isConnected_iff]; refine ⟨by omega, ⟨fun i j => ?_⟩⟩
    obtain ⟨t, ht⟩ := finRotate_sameCycle i j
    exact ⟨⟨σ0 ^ t, zpow_mem T.σ0_mem_monodromyGroup t⟩, ht⟩
  have htriv : HasTrivialOrbifoldCoverings T := fun F γ₀ γ₁ π hne htrans hπ0 _ hper0 _ hperinf => by
    have hγ₁ : γ₁ = γ₀⁻¹ := by
      ext y; have h1 : ((γ₁ * γ₀)⁻¹) (γ₀⁻¹ y) = γ₀⁻¹ y := by simpa [T] using hperinf (γ₀⁻¹ y)
      have h2 := congrArg (γ₁ * γ₀) h1
      rw [perm_apply_inv, Perm.mul_apply, perm_apply_inv] at h2; exact h2.symm
    have hclos : Subgroup.closure ({γ₀, γ₁} : Set (Perm F)) = Subgroup.zpowers γ₀ := by
      rw [hγ₁]; refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
      rw [Subgroup.closure_le]; rintro g (hg | hg)
      · exact hg ▸ Subgroup.mem_zpowers γ₀
      · exact hg ▸ inv_mem (Subgroup.mem_zpowers γ₀)
    have hγ₀_pow : γ₀ ^ m = 1 := by ext y; exact (minimalPeriod_finRotate (π y)) ▸ hper0 y
    have hσ_pow : σ0 ^ m = 1 := by
      ext x; have hp := isPeriodicPt_minimalPeriod (⇑σ0) x
      rw [minimalPeriod_finRotate, IsPeriodicPt, IsFixedPt, ← Perm.coe_pow] at hp
      exact congrArg Fin.val hp
    refine ⟨fun y₁ y₂ heq => ?_, fun i => ?_⟩
    · obtain ⟨⟨g, hg⟩, hgy⟩ := htrans.exists_smul_eq y₁ y₂
      rw [hclos, Subgroup.mem_zpowers_iff] at hg; obtain ⟨t, rfl⟩ := hg
      change (γ₀ ^ t) y₁ = y₂ at hgy; rw [perm_zpow_mod hm γ₀ hγ₀_pow t] at hgy
      have hper : IsPeriodicPt (⇑T.σ0) (t % (m : ℤ)).toNat (π y₁) := by
        rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, ← map_pow_of_comm π γ₀ T.σ0 hπ0, hgy, heq]
      have hdvd : m ∣ (t % (m : ℤ)).toNat := by
        simpa [T, σ0, minimalPeriod_finRotate] using hper.minimalPeriod_dvd
      have hlt : (t % (m : ℤ)).toNat < m := by
        have := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < m); omega
      rw [Nat.eq_zero_of_dvd_of_lt hdvd hlt, pow_zero, Perm.one_apply] at hgy; exact hgy
    · obtain ⟨y₀⟩ := hne; obtain ⟨t, ht⟩ := finRotate_sameCycle (π y₀) i
      refine ⟨(γ₀ ^ (t % (m : ℤ)).toNat) y₀, ?_⟩
      rw [map_pow_of_comm π γ₀ T.σ0 hπ0]; change (σ0 ^ (t % (m : ℤ)).toNat) (π y₀) = i
      rwa [← perm_zpow_mod hm σ0 hσ_pow t]
  exact
    { triple := T, connected := hconn, fullCycleType_σ0 := fullCycleType_finRotate hm
      fullCycleType_σ1 := by
        change fullCycleType σ0⁻¹ = {m}; rw [fullCycleType_inv, fullCycleType_finRotate hm]
      trivialCover := htriv, hub := ⟨0, hm⟩, minimalPeriod_hub := by simp [T]
      fixed_outside_hub := fun _ _ => rfl
      σ0_meets_hub := fun i => ⟨⟨0, hm⟩, SameCycle.refl _ _, finRotate_sameCycle i ⟨0, hm⟩⟩
      σ1_meets_hub := fun i => ⟨⟨0, hm⟩, SameCycle.refl _ _, (finRotate_sameCycle i ⟨0, hm⟩).inv⟩ }

private def GoodTriple.dual {k : ℕ} {a b : Multiset ℕ} (G : GoodTriple k a b) :
    GoodTriple k b a := by
  set T := G.triple
  let Td : TauCeti.PermutationTriple k :=
    { σ0 := T.σ1⁻¹, σ1 := T.σ0⁻¹, σinf := T.σinf⁻¹
      product_eq_one := by
        simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv T.σ1_mul_σ0_mul_σinf_eq_one }
  have hconn : Td.IsConnected := by
    have hmono : Td.monodromyGroup = T.monodromyGroup := by
      rw [← Td.closure_pair_eq_monodromyGroup, ← T.closure_inv_pair_eq_monodromyGroup]
      exact congrArg Subgroup.closure (Set.pair_comm _ _)
    rw [TauCeti.PermutationTriple.isConnected_iff, hmono]
    exact TauCeti.PermutationTriple.isConnected_iff.mp G.connected
  have htriv : HasTrivialOrbifoldCoverings Td :=
    fun F γ₀ γ₁ π hne htrans hπ0 hπ1 hper0 hper1 hperinf => by
      have hclos : Subgroup.closure ({γ₁⁻¹, γ₀⁻¹} : Set (Perm F)) =
          Subgroup.closure ({γ₀, γ₁} : Set (Perm F)) := by
        rw [Set.pair_comm]
        simpa [Set.inv_insert, Set.inv_singleton] using
          Subgroup.closure_inv ({γ₀, γ₁} : Set (Perm F))
      refine G.trivialCover F γ₁⁻¹ γ₀⁻¹ π hne (by rwa [hclos])
        (fun y => by simpa using map_inv_of_comm π γ₁ T.σ0⁻¹ hπ1 y)
        (fun y => by simpa using map_inv_of_comm π γ₀ T.σ1⁻¹ hπ0 y)
        (fun y => by rw [perm_pow_inv_apply_eq_iff, ← minimalPeriod_perm_inv]; exact hper1 y)
        (fun y => by rw [perm_pow_inv_apply_eq_iff, ← minimalPeriod_perm_inv]; exact hper0 y)
        (fun y => by
          rw [show (γ₀⁻¹ * γ₁⁻¹)⁻¹ = ((γ₁ * γ₀)⁻¹)⁻¹ by group,
            perm_pow_inv_apply_eq_iff, ← minimalPeriod_perm_inv]; exact hperinf y)
  exact
    { triple := Td, connected := hconn, trivialCover := htriv, hub := G.hub
      fullCycleType_σ0 := by
        change fullCycleType T.σ1⁻¹ = b; rw [fullCycleType_inv, G.fullCycleType_σ1]
      fullCycleType_σ1 := by
        change fullCycleType T.σ0⁻¹ = a; rw [fullCycleType_inv, G.fullCycleType_σ0]
      minimalPeriod_hub := by
        change minimalPeriod (⇑(T.σinf⁻¹)) G.hub = b.card + a.card - 1
        rw [minimalPeriod_perm_inv, G.minimalPeriod_hub, add_comm]
      fixed_outside_hub := fun i hi => by
        have h1 := congrArg (fun x => T.σinf⁻¹ x) (G.fixed_outside_hub i fun h => hi h.inv)
        rw [perm_inv_apply] at h1; exact h1.symm
      σ0_meets_hub := fun i => by obtain ⟨c, h1, h2⟩ := G.σ1_meets_hub i; exact ⟨c, h1.inv, h2.inv⟩
      σ1_meets_hub := fun i => by
        obtain ⟨c, h1, h2⟩ := G.σ0_meets_hub i; exact ⟨c, h1.inv, h2.inv⟩ }

/-! ### Section 3: Cycle Splicing, Leaf Insertion, and Main Theorem -/

private lemma fullCycleType_sumCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Perm α) (τ : Perm β) :
    fullCycleType (Equiv.Perm.sumCongr σ τ) = fullCycleType σ + fullCycleType τ := by
  classical
  have hp : ∀ x : α ⊕ β, (Equiv.Perm.sumCongr σ τ x).isLeft ↔ x.isLeft := by rintro (a | b) <;> simp
  rw [fullCycleType_eq_add_subtypePerm (Equiv.Perm.sumCongr σ τ) (fun x => x.isLeft) hp]
  congr 1
  · let eL : {x : α ⊕ β // x.isLeft} ≃ α :=
      { toFun := fun ⟨x, hx⟩ => match x, hx with | .inl a, _ => a
        invFun := fun a => ⟨.inl a, rfl⟩, right_inv := fun _ => rfl
        left_inv := fun ⟨x, hx⟩ => by cases x with | inl _ => rfl | inr _ => simp at hx }
    rw [← fullCycleType_permCongr eL]; congr 1
  · let eR : {x : α ⊕ β // ¬ x.isLeft} ≃ β :=
      { toFun := fun ⟨x, hx⟩ => match x, hx with | .inr b, _ => b
        invFun := fun b => ⟨.inr b, by simp⟩, right_inv := fun _ => rfl
        left_inv := fun ⟨x, hx⟩ => by cases x with | inl _ => simp at hx | inr _ => rfl }
    rw [← fullCycleType_permCongr eR]; congr 1

private lemma minimalPeriod_pos_of_finite {α : Type*} [Finite α] (σ : Perm α) (x : α) :
    0 < minimalPeriod (⇑σ) x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts.mpr ⟨orderOf σ, orderOf_pos σ, by
    rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one, Perm.one_apply]⟩)

private lemma exists_pow_lt_minimalPeriod {α : Type*} [Finite α] {σ : Perm α} {x y : α}
    (h : σ.SameCycle x y) : ∃ t < minimalPeriod (⇑σ) x, (σ ^ t) x = y := by
  have hd_pos := minimalPeriod_pos_of_finite σ x
  obtain ⟨k, rfl⟩ := h; set d := minimalPeriod (⇑σ) x; set r : ℤ := k % (d : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg k (by omega)
  have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos k (by omega)
  have hpow_d1 : (σ ^ (d : ℤ)) x = x := by
    rw [zpow_natCast]; have hp := isPeriodicPt_minimalPeriod (⇑σ) x
    rwa [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow] at hp
  have hpow_d : ∀ q : ℤ, ((σ ^ (d : ℤ)) ^ q) x = x := fun q => by
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih => rw [zpow_add_one, Perm.mul_apply, hpow_d1, ih]
    | pred q ih =>
      rw [zpow_sub_one, Perm.mul_apply]
      have h1 := congrArg (fun z => (σ ^ (d : ℤ))⁻¹ z) hpow_d1; rw [perm_inv_apply] at h1
      rw [← h1, ih]
  refine ⟨r.toNat, by omega, ?_⟩
  rw [show k = r + (d : ℤ) * (k / (d : ℤ)) by linarith [Int.mul_ediv_add_emod k (d : ℤ)],
    zpow_add, Perm.mul_apply, zpow_mul, hpow_d, ← zpow_natCast, Int.toNat_of_nonneg hr_nn]

private lemma splice_sameCycle_iff {α β : Type*} [Finite α] [DecidableEq α]
    [Finite β] [DecidableEq β]
    (τ₁ : Perm α) (τ₂ : Perm β) (a₀ : α) (b₀ : β) (hτ₂ : ∀ y : β, τ₂.SameCycle b₀ y) :
    let σ : Perm (α ⊕ β) := Equiv.swap (Sum.inl a₀) (Sum.inr b₀) * Equiv.Perm.sumCongr τ₁ τ₂
    ∀ x : α ⊕ β, σ.SameCycle (Sum.inl a₀) x ↔
      match x with | Sum.inl i => τ₁.SameCycle a₀ i | Sum.inr _ => True := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  intro σ; set v := minimalPeriod (⇑τ₁) a₀; set r := Fintype.card β
  have hv_pos := minimalPeriod_pos_of_finite τ₁ a₀
  have hr_eq : minimalPeriod (⇑τ₂) b₀ = r := by
    rw [minimalPeriod_eq_natCard_of_forall_sameCycle τ₂ hτ₂ b₀, Nat.card_eq_fintype_card]
  have hpow_inl : ∀ t < v, (σ ^ t) (Sum.inl a₀) = Sum.inl ((τ₁ ^ t) a₀) := fun t => by
    induction t with
    | zero => exact fun _ => by simp
    | succ t ih =>
      intro ht; rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hne : (τ₁ ^ (t + 1)) a₀ ≠ a₀ := fun heq => by
        have hper : IsPeriodicPt (⇑τ₁) (t + 1) a₀ := by
          rwa [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow]
        have := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd; omega
      simp only [σ, Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
      rw [← Perm.mul_apply, ← pow_succ', swap_apply_of_ne_of_ne (by simp [hne]) (by simp)]
  have hpow_v : (σ ^ v) (Sum.inl a₀) = Sum.inr b₀ := by
    have hv1 : v = (v - 1) + 1 := by omega
    rw [hv1, pow_succ', Perm.mul_apply, hpow_inl (v - 1) (by omega)]
    simp only [σ, Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    rw [← Perm.mul_apply, ← pow_succ', ← hv1]
    have hp := isPeriodicPt_minimalPeriod (⇑τ₁) a₀
    rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow] at hp; rw [hp, swap_apply_left]
  have hpow_inr : ∀ s < r, (σ ^ (v + s)) (Sum.inl a₀) = Sum.inr ((τ₂ ^ s) b₀) := fun s => by
    induction s with
    | zero => exact fun _ => by simpa using hpow_v
    | succ s ih =>
      intro hs; rw [← add_assoc, pow_succ', Perm.mul_apply, ih (by omega)]
      have hne : (τ₂ ^ (s + 1)) b₀ ≠ b₀ := fun heq => by
        have hper : IsPeriodicPt (⇑τ₂) (s + 1) b₀ := by
          rwa [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow]
        have := Nat.le_of_dvd (by omega) (hr_eq ▸ hper.minimalPeriod_dvd); omega
      simp only [σ, Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr]
      rw [← Perm.mul_apply, ← pow_succ', swap_apply_of_ne_of_ne (by simp) (by simp [hne])]
  set P : α ⊕ β → Prop := fun | Sum.inl i => τ₁.SameCycle a₀ i | Sum.inr _ => True
  have hP_step : ∀ x, P (σ x) ↔ P x := by
    rintro (i | y) <;>
      simp only [σ, Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    · by_cases hi : τ₁ i = a₀
      · rw [hi, swap_apply_left]; exact (true_iff _).mpr ⟨-1, by simp [← hi]⟩
      · rw [swap_apply_of_ne_of_ne (by simp [hi]) (by simp)]; exact sameCycle_apply_iff τ₁ a₀ i
    · by_cases hy : τ₂ y = b₀
      · rw [hy, swap_apply_right]; exact iff_true_intro (SameCycle.refl τ₁ a₀)
      · rw [swap_apply_of_ne_of_ne (by simp) (by simp [hy])]
  have hP_zpow : ∀ (k : ℤ) (x : α ⊕ β), P ((σ ^ k) x) ↔ P x := fun k => by
    induction k using Int.induction_on with
    | zero => exact fun _ => by simp
    | succ k ih => exact fun x => by rw [zpow_add_one, Perm.mul_apply, ih, hP_step]
    | pred k ih =>
      exact fun x => by
        rw [zpow_sub_one, Perm.mul_apply, ih]; have h1 := (hP_step (σ⁻¹ x)).symm
        rwa [perm_apply_inv] at h1
  intro x; refine ⟨fun ⟨k, hk⟩ => hk ▸ (hP_zpow k (Sum.inl a₀)).mpr (SameCycle.refl τ₁ a₀), ?_⟩
  cases x with
  | inl i =>
    intro hi; obtain ⟨t, ht, hti⟩ := exists_pow_lt_minimalPeriod hi
    exact ⟨(t : ℤ), by rw [zpow_natCast, hpow_inl t ht, hti]⟩
  | inr y =>
    intro _; obtain ⟨s, hs, hsy⟩ := exists_pow_lt_minimalPeriod (hτ₂ y); rw [hr_eq] at hs
    exact ⟨((v + s : ℕ) : ℤ), by rw [zpow_natCast, hpow_inr s hs, hsy]⟩

private lemma minimalPeriod_splice {α β : Type*} [Finite α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (τ₁ : Perm α) (τ₂ : Perm β) (a₀ : α) (b₀ : β) (hτ₂ : ∀ y : β, τ₂.SameCycle b₀ y) :
    let σ : Perm (α ⊕ β) := Equiv.swap (Sum.inl a₀) (Sum.inr b₀) * Equiv.Perm.sumCongr τ₁ τ₂
    minimalPeriod (⇑σ) (Sum.inl a₀) = minimalPeriod (⇑τ₁) a₀ + Fintype.card β := by
  classical
  have := Fintype.ofFinite α; intro σ; have hsc := splice_sameCycle_iff τ₁ τ₂ a₀ b₀ hτ₂
  rw [← card_subtype_sameCycle, ← card_subtype_sameCycle]
  let eP : {x : α ⊕ β // σ.SameCycle (Sum.inl a₀) x} ≃ {i : α // τ₁.SameCycle a₀ i} ⊕ β :=
    { toFun := fun ⟨x, hx⟩ => match x, hx with
        | .inl i, hi => .inl ⟨i, (hsc (.inl i)).mp hi⟩ | .inr y, _ => .inr y
      invFun := fun | .inl ⟨i, hi⟩ => ⟨.inl i, (hsc (.inl i)).mpr hi⟩
                    | .inr y => ⟨.inr y, (hsc (.inr y)).mpr trivial⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | _ <;> rfl }
  rw [Fintype.card_congr eP, Fintype.card_sum]

private lemma fullCycleType_splice {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (τ₁ : Perm α) (τ₂ : Perm β) (a₀ : α) (b₀ : β) (hτ₂ : ∀ y : β, τ₂.SameCycle b₀ y) :
    let σ : Perm (α ⊕ β) := Equiv.swap (Sum.inl a₀) (Sum.inr b₀) * Equiv.Perm.sumCongr τ₁ τ₂
    fullCycleType σ = (minimalPeriod (⇑τ₁) a₀ + Fintype.card β) ::ₘ
      (fullCycleType τ₁).erase (minimalPeriod (⇑τ₁) a₀) := by
  classical
  intro σ; have hsc := splice_sameCycle_iff τ₁ τ₂ a₀ b₀ hτ₂
  have hp := sameCycle_apply_iff σ (Sum.inl a₀); have hq := sameCycle_apply_iff τ₁ a₀
  have hleft_σ : (σ.subtypePerm hp).fullCycleType = {minimalPeriod (⇑τ₁) a₀ + Fintype.card β} := by
    rw [fullCycleType_of_forall_sameCycle (σ.subtypePerm hp)
      (x := (⟨Sum.inl a₀, SameCycle.refl σ _⟩ : {x : α ⊕ β // σ.SameCycle (Sum.inl a₀) x}))
      fun y => (sameCycle_subtypePerm (f := σ) (h := hp)).mpr y.2,
      card_subtype_sameCycle, minimalPeriod_splice τ₁ τ₂ a₀ b₀ hτ₂]
  have hleft_τ : (τ₁.subtypePerm hq).fullCycleType = {minimalPeriod (⇑τ₁) a₀} := by
    rw [fullCycleType_of_forall_sameCycle (τ₁.subtypePerm hq)
      (x := (⟨a₀, SameCycle.refl τ₁ _⟩ : {i : α // τ₁.SameCycle a₀ i}))
      fun y => (sameCycle_subtypePerm (f := τ₁) (h := hq)).mpr y.2, card_subtype_sameCycle]
  have hright_eq :
      (σ.subtypePerm (p := fun x => ¬ σ.SameCycle (Sum.inl a₀) x)
        (fun x => not_congr (hp x))).fullCycleType =
      (τ₁.subtypePerm (p := fun i => ¬ τ₁.SameCycle a₀ i)
        (fun i => not_congr (hq i))).fullCycleType := by
    let eN : {i : α // ¬ τ₁.SameCycle a₀ i} ≃ {x : α ⊕ β // ¬ σ.SameCycle (Sum.inl a₀) x} :=
      { toFun := fun ⟨i, hi⟩ => ⟨Sum.inl i, fun h => hi ((hsc (Sum.inl i)).mp h)⟩
        invFun := fun ⟨x, hx⟩ => match x, hx with
          | .inl i, hi => ⟨i, fun h => hi ((hsc (Sum.inl i)).mpr h)⟩
          | .inr y, hy => absurd ((hsc (Sum.inr y)).mpr trivial) hy
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨x, hx⟩ => by
          cases x with | inl _ => rfl | inr y => exact absurd ((hsc (Sum.inr y)).mpr trivial) hx }
    rw [← fullCycleType_permCongr eN]; congr 1; ext ⟨x, hx⟩
    cases x with
    | inr y => exact absurd ((hsc (Sum.inr y)).mpr trivial) hx
    | inl i =>
      have hi_ne : τ₁ i ≠ a₀ := fun heq => hx ((hsc (Sum.inl i)).mpr ⟨-1, by simp [← heq]⟩)
      change σ (Sum.inl i) = Sum.inl (τ₁ i)
      simp only [σ, Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
      rw [swap_apply_of_ne_of_ne (by simp [hi_ne]) (by simp)]
  have hτ₁_split := fullCycleType_eq_add_subtypePerm τ₁ _ hq
  rw [hleft_τ, Multiset.singleton_add] at hτ₁_split
  rw [fullCycleType_eq_add_subtypePerm σ _ hp, hleft_σ, hright_eq, Multiset.singleton_add,
    hτ₁_split, Multiset.erase_cons_head]

private lemma sameCycle_inl_of_splice {α β : Type*} [Finite α] [DecidableEq α]
    [Finite β] [DecidableEq β]
    (τ₁ : Perm α) (τ₂ : Perm β) (a₀ : α) (b₀ : β) (hτ₂ : ∀ y : β, τ₂.SameCycle b₀ y)
    {i j : α} (hij : τ₁.SameCycle i j) :
    (Equiv.swap (Sum.inl a₀) (Sum.inr b₀) * Equiv.Perm.sumCongr τ₁ τ₂).SameCycle
      (Sum.inl i) (Sum.inl j) := by
  set σ : Perm (α ⊕ β) := Equiv.swap (Sum.inl a₀) (Sum.inr b₀) * Equiv.Perm.sumCongr τ₁ τ₂
  have hsc := splice_sameCycle_iff τ₁ τ₂ a₀ b₀ hτ₂
  by_cases hi : τ₁.SameCycle a₀ i
  · exact ((hsc (.inl i)).mpr hi).symm.trans ((hsc (.inl j)).mpr (hi.trans hij))
  · obtain ⟨t, -, rfl⟩ := exists_pow_lt_minimalPeriod hij
    have hpow : ∀ n : ℕ, (σ ^ n) (Sum.inl i) = Sum.inl ((τ₁ ^ n) i) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        have hne : (τ₁ ^ (n + 1)) i ≠ a₀ := fun heq => hi ⟨-(n + 1 : ℤ), by
          have := congrArg (τ₁ ^ (-(n + 1 : ℤ))) heq
          simpa [← Perm.mul_apply, ← zpow_natCast, ← zpow_add] using this.symm⟩
        simp only [σ, Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
        rw [← Perm.mul_apply, ← pow_succ', swap_apply_of_ne_of_ne (by simp [hne]) (by simp)]
    exact ⟨t, by simpa using hpow t⟩

private lemma pow_eq_of_one_jump {α α' β : Type*} [Finite β]
    (ι : α → α') (f : Perm α) (F' : Perm α') (g : Perm β) (π : α → β)
    (hπ : ∀ x, π (f x) = g (π x)) (b₀ : β) (e : ℕ)
    (hstep_ne : ∀ x, π x ≠ b₀ → ι (f x) = F' (ι x))
    (hstep_eq : ∀ x, π x = b₀ → ι (f x) = (F' ^ (e + 1)) (ι x)) (x : α) :
    (¬ g.SameCycle b₀ (π x) → ι ((f ^ minimalPeriod (⇑g) (π x)) x) =
      (F' ^ minimalPeriod (⇑g) (π x)) (ι x)) ∧
    (g.SameCycle b₀ (π x) → ι ((f ^ minimalPeriod (⇑g) (π x)) x) =
      (F' ^ (minimalPeriod (⇑g) (π x) + e)) (ι x)) := by
  classical
  set d := minimalPeriod (⇑g) (π x); refine ⟨fun hnot => ?_, fun hsc => ?_⟩
  · have hwalk : ∀ s : ℕ, ι ((f ^ s) x) = (F' ^ s) (ι x) := fun s => by
      induction s with
      | zero => simp
      | succ s ih =>
        have hne : π ((f ^ s) x) ≠ b₀ := by
          rw [map_pow_of_comm π f g hπ]; intro heq; exact hnot ⟨-(s : ℤ), by
            have := congrArg (g ^ (-(s : ℤ))) heq
            simpa [← Perm.mul_apply, ← zpow_natCast, ← zpow_add] using this.symm⟩
        rw [pow_succ', Perm.mul_apply, hstep_ne _ hne, ih, pow_succ', Perm.mul_apply]
    exact hwalk d
  · obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := exists_pow_lt_minimalPeriod hsc.symm
    have hne_lt : ∀ a b, a < b → b < d → (g ^ a) (π x) ≠ (g ^ b) (π x) := fun a b hab hbd heq => by
      have h1 : (g ^ a) ((g ^ (b - a)) (π x)) = (g ^ a) (π x) := by
        rw [← Perm.mul_apply, ← pow_add, add_comm, Nat.sub_add_cancel (le_of_lt hab), heq]
      have hper : IsPeriodicPt (⇑g) (b - a) (π x) := by
        rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow]; exact (g ^ a).injective h1
      have := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd; omega
    have huniq : ∀ s < d, s ≠ s₀ → (g ^ s) (π x) ≠ b₀ := fun s hs hne heq =>
      (lt_or_gt_of_ne hne).elim (fun hlt => hne_lt s s₀ hlt hs₀_lt (heq.trans hs₀_eq.symm))
        (fun hgt => hne_lt s₀ s hgt hs (hs₀_eq.trans heq.symm))
    have hwalk : ∀ s ≤ d,
        ι ((f ^ s) x) = if s ≤ s₀ then (F' ^ s) (ι x) else (F' ^ (s + e)) (ι x) := fun s => by
      induction s with
      | zero => exact fun _ => by simp
      | succ s ih =>
        intro hs; have hih := ih (by omega); rw [pow_succ', Perm.mul_apply]
        by_cases hlt : s < s₀
        · have hne : π ((f ^ s) x) ≠ b₀ :=
            (map_pow_of_comm π f g hπ s x).symm ▸ huniq s (by omega) (by omega)
          rw [hstep_ne _ hne, hih, ite_eq_left (by omega), ite_eq_left (by omega), pow_succ',
            Perm.mul_apply]
        · by_cases heq : s = s₀
          · subst heq; rw [hstep_eq _ ((map_pow_of_comm π f g hπ s x).trans hs₀_eq), hih,
              ite_eq_left le_rfl, ite_eq_right (by omega), ← Perm.mul_apply, ← pow_add]
            congr 2; omega
          · have hne : π ((f ^ s) x) ≠ b₀ :=
              (map_pow_of_comm π f g hπ s x).symm ▸ huniq s (by omega) heq
            rw [hstep_ne _ hne, hih, ite_eq_right (by omega), ite_eq_right (by omega),
              show s + 1 + e = (s + e) + 1 by omega, pow_succ', Perm.mul_apply]
    simpa [ite_eq_right (by omega : ¬ d ≤ s₀)] using hwalk d le_rfl

private lemma sumCongr_mul {α β : Type*} (σ₁ σ₂ : Perm α) (τ₁ τ₂ : Perm β) :
    Equiv.Perm.sumCongr σ₁ τ₁ * Equiv.Perm.sumCongr σ₂ τ₂ =
      Equiv.Perm.sumCongr (σ₁ * σ₂) (τ₁ * τ₂) := by ext (a | b) <;> rfl

private lemma sumCongr_pow {α β : Type*} (σ : Perm α) (τ : Perm β) (n : ℕ) :
    Equiv.Perm.sumCongr σ τ ^ n = Equiv.Perm.sumCongr (σ ^ n) (τ ^ n) := by
  induction n with
  | zero => ext (a | b) <;> rfl
  | succ n ih => rw [pow_succ, ih, sumCongr_mul, ← pow_succ, ← pow_succ]

private lemma sumCongr_zpow {α β : Type*} (σ : Perm α) (τ : Perm β) (n : ℤ) :
    Equiv.Perm.sumCongr σ τ ^ n = Equiv.Perm.sumCongr (σ ^ n) (τ ^ n) := by
  induction n using Int.induction_on with
  | zero => ext (a | b) <;> rfl
  | succ n ih => rw [zpow_add_one, ih, sumCongr_mul, ← zpow_add_one, ← zpow_add_one]
  | pred n ih =>
    rw [zpow_sub_one, ih, show (Equiv.Perm.sumCongr σ τ)⁻¹ = Equiv.Perm.sumCongr σ⁻¹ τ⁻¹ by
      ext (a | b) <;> rfl, sumCongr_mul, ← zpow_sub_one, ← zpow_sub_one]

private lemma minimalPeriod_sumCongr_inl {α β : Type*} (σ : Perm α) (τ : Perm β) (a : α) :
    minimalPeriod (⇑(Equiv.Perm.sumCongr σ τ)) (Sum.inl a) = minimalPeriod (⇑σ) a :=
  minimalPeriod_eq_of_isPeriodicPt_iff fun n => by
    simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, sumCongr_pow, Equiv.Perm.sumCongr_apply,
      Sum.map_inl, Sum.inl.injEq]

private lemma minimalPeriod_sumCongr_inr {α β : Type*} (σ : Perm α) (τ : Perm β) (b : β) :
    minimalPeriod (⇑(Equiv.Perm.sumCongr σ τ)) (Sum.inr b) = minimalPeriod (⇑τ) b :=
  minimalPeriod_eq_of_isPeriodicPt_iff fun n => by
    simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, sumCongr_pow, Equiv.Perm.sumCongr_apply,
      Sum.map_inr, Sum.inr.injEq]

private noncomputable def GoodTriple.addWhiteLeaf {k : ℕ} {a b : Multiset ℕ} (G : GoodTriple k a b)
    {v m : ℕ} (hv : v ∈ b) (hm : 1 ≤ m) :
    GoodTriple (k + m) (m ::ₘ a) ((v + m) ::ₘ (b.erase v)) := by
  classical
  cases m with
  | zero => omega
  | succ m' =>
    set T := G.triple; set last : Fin (m' + 1) := Fin.last m'
    set rot : Perm (Fin (m' + 1)) := finRotate (m' + 1)
    set e : Fin k ⊕ Fin (m' + 1) ≃ Fin (k + (m' + 1)) := finSumFinEquiv
    have hi₀_ex := exists_minimalPeriod_eq_of_mem_fullCycleType (G.fullCycleType_σ1 ▸ hv)
    let i₀ : Fin k := hi₀_ex.choose; have hq_ex := G.σ1_meets_hub i₀
    let q : Fin k := hq_ex.choose; have hq_hub : T.σinf.SameCycle G.hub q := hq_ex.choose_spec.1
    have hq_per : minimalPeriod (⇑T.σ1) q = v :=
      (sameCycle_minimalPeriod_eq hq_ex.choose_spec.2).symm.trans hi₀_ex.choose_spec
    let p : Fin k := T.σ1⁻¹ q; have hTp : T.σ1 p = q := perm_apply_inv T.σ1 q
    have hT0p : T.σ0⁻¹ p = T.σinf q := by
      change (T.σ0⁻¹ * T.σ1⁻¹) q = T.σinf q; rw [← T.σinf_eq_inv_mul_inv]
    let σ0' : Perm (Fin k ⊕ Fin (m' + 1)) := Equiv.Perm.sumCongr T.σ0 rot
    let σ1' : Perm (Fin k ⊕ Fin (m' + 1)) :=
      Equiv.swap (Sum.inl q) (Sum.inr last) * Equiv.Perm.sumCongr T.σ1 rot⁻¹
    let σinf' : Perm (Fin k ⊕ Fin (m' + 1)) := (σ1' * σ0')⁻¹
    let T' : TauCeti.PermutationTriple (k + (m' + 1)) :=
      TauCeti.PermutationTriple.ofTwo (e.permCongr σ0') (e.permCongr σ1')
    have hT'_σinf : T'.σinf = e.permCongr σinf' := by
      rw [TauCeti.PermutationTriple.ofTwo_σinf]
      change (e.permCongrHom σ1' * e.permCongrHom σ0')⁻¹ = e.permCongrHom (σ1' * σ0')⁻¹
      rw [← map_mul, ← map_inv]
    have hσinf_inv : σinf'⁻¹ =
        Equiv.swap (Sum.inl q) (Sum.inr last) * Equiv.Perm.sumCongr T.σinf⁻¹ 1 := by
      change (σ1' * σ0')⁻¹⁻¹ = _; rw [inv_inv]
      change Equiv.swap (Sum.inl q) (Sum.inr last) * Equiv.Perm.sumCongr T.σ1 rot⁻¹ *
        Equiv.Perm.sumCongr T.σ0 rot = _
      rw [mul_assoc, sumCongr_mul, inv_mul_cancel, T.σ1_mul_σ0_eq_σinf_inv]
    have hrot_inv_sc : ∀ y : Fin (m' + 1), rot⁻¹.SameCycle last y :=
      fun y => (finRotate_sameCycle last y).inv
    have hσ0'_full : fullCycleType σ0' = (m' + 1) ::ₘ a := by
      rw [fullCycleType_sumCongr, G.fullCycleType_σ0, fullCycleType_finRotate (by omega),
        add_comm, Multiset.singleton_add]
    have hσ1'_full : fullCycleType σ1' = (v + (m' + 1)) ::ₘ b.erase v := by
      have hsp := fullCycleType_splice T.σ1 rot⁻¹ q last hrot_inv_sc
      dsimp only at hsp; rwa [hq_per, G.fullCycleType_σ1, Fintype.card_fin] at hsp
    let eSub : (Fin k ⊕ Unit) ⊕ {t : Fin (m' + 1) // t ≠ last} ≃ Fin k ⊕ Fin (m' + 1) :=
      { toFun := fun
          | .inl (.inl i) => .inl i | .inl (.inr ()) => .inr last | .inr ⟨t, _⟩ => .inr t
        invFun := fun
          | .inl i => .inl (.inl i)
          | .inr t => if ht : t = last then .inl (.inr ()) else .inr ⟨t, ht⟩
        left_inv := fun
          | .inl (.inl _) => rfl | .inl (.inr ()) => by simp | .inr ⟨_, ht⟩ => by simp [ht]
        right_inv := fun
          | .inl _ => rfl | .inr t => by by_cases ht : t = last <;> simp [ht] }
    let τinf : Perm (Fin k ⊕ Unit) :=
      Equiv.swap (Sum.inl q) (Sum.inr ()) * Equiv.Perm.sumCongr T.σinf⁻¹ 1
    have hσinf_conj : σinf'⁻¹ = eSub.permCongr (Equiv.Perm.sumCongr τinf 1) := by
      ext (i | t) <;> rw [hσinf_inv]
      · change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inl (T.σinf⁻¹ i)) =
          eSub (Sum.inl ((Equiv.swap (Sum.inl q) (Sum.inr ())) (Sum.inl (T.σinf⁻¹ i))))
        by_cases hi : T.σinf⁻¹ i = q
        · rw [hi, swap_apply_left, swap_apply_left]; rfl
        · rw [swap_apply_of_ne_of_ne (fun h => hi (Sum.inl.inj h)) Sum.inl_ne_inr,
            swap_apply_of_ne_of_ne (fun h => hi (Sum.inl.inj h)) Sum.inl_ne_inr]; rfl
      · by_cases ht : t = last
        · subst ht; simp [eSub, τinf]
        · change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inr t) =
            eSub (Equiv.Perm.sumCongr τinf 1 (eSub.symm (Sum.inr t)))
          rw [swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => ht (Sum.inr.inj h))]; simp [eSub, ht]
    have hτinf_sc :=
      splice_sameCycle_iff T.σinf⁻¹ (1 : Perm Unit) q () fun _ => SameCycle.refl _ _
    dsimp only at hτinf_sc
    have hσinf_sc_q : ∀ x : Fin k ⊕ Fin (m' + 1), σinf'.SameCycle (Sum.inl q) x ↔
        (x = Sum.inr last ∨ ∃ i, T.σinf.SameCycle q i ∧ x = Sum.inl i) := fun x => by
      rw [← sameCycle_inv_iff, hσinf_conj]
      change (eSub.permCongr (Equiv.Perm.sumCongr τinf 1)).SameCycle (eSub (.inl (.inl q))) x ↔ _
      conv_lhs => rw [← Equiv.apply_symm_apply eSub x, sameCycle_permCongr]
      cases x with
      | inl i =>
        simp only [eSub, Equiv.coe_fn_symm_mk]
        refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ?_⟩
        · rw [sumCongr_zpow] at hn
          exact Or.inr ⟨i, sameCycle_inv_iff.mp ((hτinf_sc (.inl i)).mp ⟨n, Sum.inl.inj hn⟩), rfl⟩
        · rcases h with h | ⟨j, hj, hji⟩
          · simp at h
          · cases Sum.inl.inj hji
            obtain ⟨n, hn⟩ := (hτinf_sc (.inl i)).mpr (sameCycle_inv_iff.mpr hj)
            exact ⟨n, by rw [sumCongr_zpow]; exact congrArg Sum.inl hn⟩
      | inr t =>
        by_cases ht : t = last
        · subst ht; simp only [eSub, Equiv.coe_fn_symm_mk, dite_true, true_or, iff_true]
          obtain ⟨n, hn⟩ := (hτinf_sc (.inr ())).mpr trivial
          exact ⟨n, by rw [sumCongr_zpow]; exact congrArg Sum.inl hn⟩
        · simp only [eSub, Equiv.coe_fn_symm_mk, ht, ↓reduceDIte, Sum.inr.injEq, false_or,
            reduceCtorEq, and_false, exists_false, iff_false]
          rintro ⟨n, hn⟩; rw [sumCongr_zpow] at hn; simp at hn
    have hσinf_sc : ∀ x, σinf'.SameCycle (Sum.inl G.hub) x ↔
        (x = Sum.inr last ∨ ∃ i, T.σinf.SameCycle G.hub i ∧ x = Sum.inl i) := fun x => by
      have hhq : σinf'.SameCycle (Sum.inl G.hub) (Sum.inl q) :=
        ((hσinf_sc_q (.inl G.hub)).mpr (.inr ⟨G.hub, hq_hub.symm, rfl⟩)).symm
      rw [show σinf'.SameCycle (.inl G.hub) x ↔ σinf'.SameCycle (.inl q) x from
        ⟨hhq.symm.trans, hhq.trans⟩, hσinf_sc_q]
      exact ⟨fun h => h.imp id fun ⟨i, hi, heq⟩ => ⟨i, hq_hub.trans hi, heq⟩,
             fun h => h.imp id fun ⟨i, hi, heq⟩ => ⟨i, hq_hub.symm.trans hi, heq⟩⟩
    have hσinf_q_per : minimalPeriod (⇑σinf') (Sum.inl q) = minimalPeriod (⇑T.σinf) q + 1 := by
      rw [← minimalPeriod_perm_inv, hσinf_conj]
      change minimalPeriod (⇑(eSub.permCongr (Equiv.Perm.sumCongr τinf 1)))
        (eSub (.inl (.inl q))) = _
      rw [minimalPeriod_permCongr, minimalPeriod_sumCongr_inl]
      have hsp := minimalPeriod_splice T.σinf⁻¹ (1 : Perm Unit) q () (fun _ => SameCycle.refl _ _)
      dsimp only at hsp; rw [hsp, minimalPeriod_perm_inv, Fintype.card_unit]
    have hσinf_hub_per : minimalPeriod (⇑σinf') (Sum.inl G.hub) =
        ((m' + 1) ::ₘ a).card + ((v + (m' + 1)) ::ₘ b.erase v).card - 1 := by
      have hhq := (hσinf_sc (.inl q)).mpr (.inr ⟨q, hq_hub, rfl⟩)
      rw [sameCycle_minimalPeriod_eq hhq, hσinf_q_per, ← sameCycle_minimalPeriod_eq hq_hub,
        G.minimalPeriod_hub]
      have hbc : 1 ≤ b.card := Multiset.card_pos.mpr fun h0 => by simp [h0] at hv
      have hac : 1 ≤ a.card := Multiset.card_pos.mpr fun h0 => by
        have h1 : fullCycleType T.σ0 = 0 := h0 ▸ G.fullCycleType_σ0
        rw [fullCycleType_eq_zero_iff, Fintype.card_fin] at h1; exact G.connected.ne_zero h1
      simp only [Multiset.card_cons, Multiset.card_erase_of_mem hv, Nat.pred_eq_sub_one]; omega
    have hσinf_fix : ∀ x, ¬ σinf'.SameCycle (Sum.inl G.hub) x → σinf' x = x := fun x hx => by
      have hx' : σinf'⁻¹ x = x := by
        rw [hσinf_inv]; cases x with
        | inl i =>
          have hnot := fun h => hx ((hσinf_sc (.inl i)).mpr (.inr ⟨i, h, rfl⟩))
          have hfix_inv : T.σinf⁻¹ i = i := by
            have h1 := congrArg (fun z => T.σinf⁻¹ z) (G.fixed_outside_hub i hnot)
            rw [perm_inv_apply] at h1; exact h1.symm
          have hiq : i ≠ q := fun heq => hnot (heq ▸ hq_hub)
          change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inl (T.σinf⁻¹ i)) = Sum.inl i
          rw [hfix_inv, swap_apply_of_ne_of_ne (fun h => hiq (Sum.inl.inj h)) Sum.inl_ne_inr]
        | inr t =>
          have htl : t ≠ last := fun heq => hx ((hσinf_sc _).mpr (.inl (congrArg Sum.inr heq)))
          change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inr t) = Sum.inr t
          rw [swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => htl (Sum.inr.inj h))]
      have h1 := congrArg σinf' hx'; rw [perm_apply_inv] at h1; exact h1.symm
    -- Stepping formulas for `rot⁻¹` and `σ1'`.
    have hrot_inv_zero : rot⁻¹ 0 = last := by
      rw [← (by simp [rot, last] : rot last = 0), perm_inv_apply]
    have hrot_inv_pos : ∀ t : Fin (m' + 1), 0 < t.val → rot⁻¹ t = ⟨t.val - 1, by omega⟩ :=
      fun t ht => by
        have hne : (⟨t.val - 1, by omega⟩ : Fin (m' + 1)) ≠ last := fun heq => by
          have := congrArg Fin.val heq; simp [last] at this; omega
        have h1 : rot ⟨t.val - 1, by omega⟩ = t := by
          ext; rw [coe_finRotate_of_ne_last hne]; dsimp; omega
        conv_lhs => rw [← h1]
        exact perm_inv_apply rot _
    have hσ1'_inl_p : σ1' (Sum.inl p) = Sum.inr last := by
      change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inl (T.σ1 p)) = _
      rw [hTp, swap_apply_left]
    have hσ1'_inl_ne : ∀ i : Fin k, i ≠ p → σ1' (Sum.inl i) = Sum.inl (T.σ1 i) := fun i hi => by
      have hne : T.σ1 i ≠ q := fun h => hi (T.σ1.injective (h.trans hTp.symm))
      change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inl (T.σ1 i)) = _
      rw [swap_apply_of_ne_of_ne (fun h => hne (Sum.inl.inj h)) Sum.inl_ne_inr]
    have hσ1'_inr_zero : σ1' (Sum.inr 0) = Sum.inl q := by
      change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inr (rot⁻¹ 0)) = _
      rw [hrot_inv_zero, swap_apply_right]
    have hσ1'_inr_pos : ∀ t : Fin (m' + 1), 0 < t.val →
        σ1' (Sum.inr t) = Sum.inr ⟨t.val - 1, by omega⟩ := fun t ht => by
      have hne : (⟨t.val - 1, by omega⟩ : Fin (m' + 1)) ≠ last := fun heq => by
        have := congrArg Fin.val heq; simp [last] at this; omega
      change (Equiv.swap (Sum.inl q) (Sum.inr last)) (Sum.inr (rot⁻¹ t)) = _
      rw [hrot_inv_pos t ht, swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hne (Sum.inr.inj h))]
    have hσ1'_pow_inr : ∀ (t : Fin (m' + 1)) (s : ℕ), s ≤ t.val →
        (σ1' ^ s) (Sum.inr t) = Sum.inr ⟨t.val - s, by omega⟩ := fun t s => by
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs; rw [pow_succ', Perm.mul_apply, ih (by omega), hσ1'_inr_pos _ (by dsimp; omega)]
        rfl
    have hσ1'_pow_inr_exit : ∀ t : Fin (m' + 1), (σ1' ^ (t.val + 1)) (Sum.inr t) = Sum.inl q :=
      fun t => by
        rw [pow_succ', Perm.mul_apply, hσ1'_pow_inr t t.val le_rfl,
          show (⟨t.val - t.val, by omega⟩ : Fin (m' + 1)) = 0 from Fin.ext (by simp), hσ1'_inr_zero]
    have hσ1'_pow_p : (σ1' ^ (m' + 2)) (Sum.inl p) = Sum.inl q := by
      rw [show m' + 2 = (last.val + 1) + 1 from by simp [last], pow_succ, Perm.mul_apply,
        hσ1'_inl_p, hσ1'_pow_inr_exit last]
    -- Connectedness of `T'`.
    have hconn : T'.IsConnected := by
      rw [TauCeti.PermutationTriple.isConnected_iff]; refine ⟨by omega, ⟨fun a₁ a₂ => ?_⟩⟩
      let H := Subgroup.closure ({σ0', σ1'} : Set (Perm (Fin k ⊕ Fin (m' + 1))))
      have hH_inl : ∀ g ∈ T.monodromyGroup, ∀ i : Fin k,
          ∃ h ∈ H, h (Sum.inl i) = Sum.inl (g i) := by
        intro g hg; rw [← T.closure_pair_eq_monodromyGroup] at hg
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl
          · exact fun i => ⟨σ0', Subgroup.subset_closure (by simp), rfl⟩
          · intro i; by_cases hip : i = p
            · subst hip; exact ⟨σ1' ^ (m' + 2), pow_mem (Subgroup.subset_closure (by simp)) _,
                hσ1'_pow_p.trans (congrArg Sum.inl hTp.symm)⟩
            · exact ⟨σ1', Subgroup.subset_closure (by simp), hσ1'_inl_ne i hip⟩
        | one => exact fun i => ⟨1, one_mem H, rfl⟩
        | mul u v _ _ ihu ihv =>
          intro i; obtain ⟨hv', hhv', hveq⟩ := ihv i; obtain ⟨hu', hhu', hueq⟩ := ihu (v i)
          exact ⟨hu' * hv', mul_mem hhu' hhv', by rw [Perm.mul_apply, hveq, hueq]; rfl⟩
        | inv u _ ihu =>
          intro i; obtain ⟨hu', hhu', hueq⟩ := ihu (u⁻¹ i); rw [perm_apply_inv] at hueq
          have h2 := congrArg (fun z => hu'⁻¹ z) hueq; rw [perm_inv_apply] at h2
          exact ⟨hu'⁻¹, inv_mem hhu', h2.symm⟩
      have hreach : ∀ x : Fin k ⊕ Fin (m' + 1), ∃ h ∈ H, h (Sum.inl G.hub) = x := by
        rintro (i | t)
        · obtain ⟨⟨g, hg⟩, hgi⟩ := G.connected.isPretransitive.exists_smul_eq G.hub i
          obtain ⟨h, hh, hhi⟩ := hH_inl g hg G.hub; exact ⟨h, hh, hhi.trans (congrArg Sum.inl hgi)⟩
        · obtain ⟨⟨gp, hgp⟩, hgpeq⟩ := G.connected.isPretransitive.exists_smul_eq G.hub p
          change gp G.hub = p at hgpeq; obtain ⟨h1, hh1, hh1p⟩ := hH_inl gp hgp G.hub
          obtain ⟨n, hn⟩ := finRotate_sameCycle last t
          refine ⟨σ0' ^ n * σ1' * h1, mul_mem (mul_mem (zpow_mem (Subgroup.subset_closure (by simp))
            n) (Subgroup.subset_closure (by simp))) hh1, ?_⟩
          rw [Perm.mul_apply, Perm.mul_apply, hh1p, hgpeq, hσ1'_inl_p, sumCongr_zpow]
          exact congrArg Sum.inr hn
      obtain ⟨h1, hh1, heq1⟩ := hreach (e.symm a₁); obtain ⟨h2, hh2, heq2⟩ := hreach (e.symm a₂)
      have hH_map : ∀ h ∈ H, e.permCongr h ∈ T'.monodromyGroup := fun h hh => by
        induction hh using Subgroup.closure_induction with
        | mem u hu => exact hu.elim (· ▸ T'.σ0_mem_monodromyGroup) (· ▸ T'.σ1_mem_monodromyGroup)
        | one => rw [show e.permCongr 1 = 1 from map_one e.permCongrHom]; exact one_mem _
        | mul u v _ _ ihu ihv =>
          rw [show e.permCongr (u * v) = e.permCongr u * e.permCongr v from
            map_mul e.permCongrHom u v]; exact mul_mem ihu ihv
        | inv u _ ihu =>
          rw [show e.permCongr u⁻¹ = (e.permCongr u)⁻¹ from map_inv e.permCongrHom u]
          exact inv_mem ihu
      refine ⟨⟨e.permCongr (h2 * h1⁻¹), hH_map _ (mul_mem hh2 (inv_mem hh1))⟩, ?_⟩
      change e ((h2 * h1⁻¹) (e.symm a₁)) = a₂
      rw [Perm.mul_apply, ← heq1, perm_inv_apply, heq2, Equiv.apply_symm_apply]
    -- Trivial orbifold coverings for `T'`.
    have htriv : HasTrivialOrbifoldCoverings T' := by
      intro F γ₀ γ₁ π_fin hne htrans hπ0_f hπ1_f hper0_f hper1_f hperinf_f
      let π : F → Fin k ⊕ Fin (m' + 1) := e.symm ∘ π_fin
      have hπ0 : ∀ z, π (γ₀ z) = σ0' (π z) := fun z => by
        simp only [π, Function.comp_apply, hπ0_f z, T', TauCeti.PermutationTriple.ofTwo_σ0,
          Equiv.permCongr_apply, Equiv.symm_apply_apply]
      have hπ1 : ∀ z, π (γ₁ z) = σ1' (π z) := fun z => by
        simp only [π, Function.comp_apply, hπ1_f z, T', TauCeti.PermutationTriple.ofTwo_σ1,
          Equiv.permCongr_apply, Equiv.symm_apply_apply]
      have hper_e : ∀ {γ : Perm F} {τ : Perm (Fin k ⊕ Fin (m' + 1))} (z : F),
          (γ ^ minimalPeriod (⇑(e.permCongr τ)) (π_fin z)) z = z →
          (γ ^ minimalPeriod (⇑τ) (π z)) z = z := fun z h => by
        rwa [← Equiv.apply_symm_apply e (π_fin z), minimalPeriod_permCongr] at h
      have hper0 : ∀ z, (γ₀ ^ minimalPeriod (⇑σ0') (π z)) z = z := fun z =>
        hper_e z (by simpa [T'] using hper0_f z)
      have hper1 : ∀ z, (γ₁ ^ minimalPeriod (⇑σ1') (π z)) z = z := fun z =>
        hper_e z (by simpa [T'] using hper1_f z)
      have hperinf : ∀ z, (((γ₁ * γ₀)⁻¹) ^ minimalPeriod (⇑σinf') (π z)) z = z := fun z =>
        hper_e z (hT'_σinf ▸ hperinf_f z)
      have hπ0_pow := map_pow_of_comm π γ₀ σ0' hπ0; have hπ1_pow := map_pow_of_comm π γ₁ σ1' hπ1
      have hπ1_inv := map_inv_of_comm π γ₁ σ1' hπ1; have hπ1_zpow := map_zpow_of_comm π γ₁ σ1' hπ1
      have hfix_inr : ∀ z : F, ∀ t : Fin (m' + 1), t ≠ last → π z = Sum.inr t → γ₁ (γ₀ z) = z :=
        fun z t htl hz => by
          have h1 : σinf' (π z) = π z := hz ▸ hσinf_fix _ fun h =>
            htl (((hσinf_sc _).mp h).elim Sum.inr.inj fun ⟨_, _, h'⟩ => by simp at h')
          have h2 := hperinf z; rw [minimalPeriod_eq_one_iff_isFixedPt.mpr h1, pow_one] at h2
          have h3 := congrArg (γ₁ * γ₀) h2; rw [perm_apply_inv, Perm.mul_apply] at h3; exact h3.symm
      have hper0_inr : ∀ z : F, ∀ t : Fin (m' + 1), π z = Sum.inr t → (γ₀ ^ (m' + 1)) z = z :=
        fun z t hz => by
          rw [show m' + 1 = minimalPeriod (⇑σ0') (π z) by
            rw [hz, minimalPeriod_sumCongr_inr, minimalPeriod_finRotate]]; exact hper0 z
      have hcancel : ∀ j ≤ m', ∀ y : F, π y = Sum.inr 0 → (γ₁ ^ j) ((γ₀ ^ j) y) = y := fun j => by
        induction j with
        | zero => exact fun _ _ _ => by simp
        | succ j ih =>
          intro hj y hy
          have hπy : π ((γ₀ ^ j) y) = Sum.inr ⟨j, by omega⟩ := by
            rw [hπ0_pow, hy]; change (Equiv.Perm.sumCongr T.σ0 rot ^ j) (Sum.inr 0) = _
            rw [sumCongr_pow]; exact congrArg Sum.inr (finRotate_pow_zero (by omega) ⟨j, by omega⟩)
          have hne : (⟨j, by omega⟩ : Fin (m' + 1)) ≠ last := fun heq => by
            have := congrArg Fin.val heq; simp [last] at this; omega
          rw [pow_succ, pow_succ', Perm.mul_apply, Perm.mul_apply, hfix_inr _ _ hne hπy]
          exact ih (by omega) y hy
      have hlast_eq : ∀ z : F, π z = Sum.inr last → (γ₁ ^ m') z = γ₀ z := fun z hz => by
        have hzy : (γ₀ ^ m') (γ₀ z) = z := by rw [← Perm.mul_apply, ← pow_succ, hper0_inr z last hz]
        conv_lhs => rw [← hzy]
        exact hcancel m' le_rfl (γ₀ z) (by rw [hπ0, hz]; simp [σ0', rot, last])
      have hjump_p : ∀ z : F, π z = Sum.inl p → (γ₁ ^ (m' + 2)) z = γ₁ (γ₀ (γ₁ z)) := fun z hz => by
        rw [pow_succ', Perm.mul_apply, pow_succ, Perm.mul_apply,
          hlast_eq (γ₁ z) (by rw [hπ1, hz, hσ1'_inl_p])]
      -- Restrict to `F_old`.
      let F_old := {z : F // (π z).isLeft}
      let π_old : F_old → Fin k := fun z => match h : π z.1 with
        | .inl i => i | .inr _ => absurd (by simp [h] : (π z.1).isLeft = false) (by simp [z.2])
      have hπ_old_eq : ∀ z : F_old, π z.1 = Sum.inl (π_old z) := fun z => by
        dsimp only [π_old]; split; · assumption
        rename_i t ht; exact absurd (by simp [ht] : (π z.1).isLeft = false) (by simp [z.2])
      have hne_old : Nonempty F_old := by
        obtain ⟨z₀⟩ := hne; cases h : π z₀ with
        | inl _ => exact ⟨⟨z₀, by simp [h]⟩⟩
        | inr t => exact ⟨⟨(γ₁ ^ (t.val + 1)) z₀, by rw [hπ1_pow, h, hσ1'_pow_inr_exit]; simp⟩⟩
      let γ₀_old : Perm F_old := γ₀.subtypePerm fun z => by rw [hπ0]; cases π z <;> simp [σ0']
      have hσ1'_pow_p_inv : (σ1' ^ (-(m' + 2 : ℤ))) (Sum.inl q) = Sum.inl p := by
        have h1 := congrArg (σ1' ^ (-(m' + 2 : ℤ))) hσ1'_pow_p
        rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add] at h1; simpa using h1.symm
      have hσ1'_inv_inl : ∀ i : Fin k, i ≠ q → σ1'⁻¹ (Sum.inl i) = Sum.inl (T.σ1⁻¹ i) :=
        fun i hi => by
          have hne : T.σ1⁻¹ i ≠ p := fun heq => hi (by
            have h1 := congrArg T.σ1 heq; rwa [perm_apply_inv, hTp] at h1)
          have h2 := hσ1'_inl_ne (T.σ1⁻¹ i) hne; rw [perm_apply_inv] at h2
          have h3 := congrArg (fun x => σ1'⁻¹ x) h2; rw [perm_inv_apply] at h3; exact h3.symm
      have hγ₁_step_π : ∀ z : F_old,
          π (if π_old z = p then (γ₁ ^ (m' + 2)) z.1 else γ₁ z.1) = Sum.inl (T.σ1 (π_old z)) :=
        fun z => by
          split_ifs with hpz
          · rw [hπ1_pow, hπ_old_eq z, hpz, hσ1'_pow_p, hTp]
          · rw [hπ1, hπ_old_eq z, hσ1'_inl_ne _ hpz]
      have hγ₁_inv_π : ∀ z : F_old,
          π (if π_old z = q then (γ₁ ^ (-(m' + 2 : ℤ))) z.1 else γ₁⁻¹ z.1) =
            Sum.inl (T.σ1⁻¹ (π_old z)) := fun z => by
        split_ifs with hqz
        · rw [hπ1_zpow, hπ_old_eq z, hqz, hσ1'_pow_p_inv]
        · rw [hπ1_inv, hπ_old_eq z, hσ1'_inv_inl _ hqz]
      let γ₁_to : F_old → F_old := fun z =>
        ⟨if π_old z = p then (γ₁ ^ (m' + 2)) z.1 else γ₁ z.1, by rw [hγ₁_step_π]; rfl⟩
      let γ₁_inv : F_old → F_old := fun z =>
        ⟨if π_old z = q then (γ₁ ^ (-(m' + 2 : ℤ))) z.1 else γ₁⁻¹ z.1, by rw [hγ₁_inv_π]; rfl⟩
      have hπ_to : ∀ z : F_old, π_old (γ₁_to z) = T.σ1 (π_old z) := fun z =>
        Sum.inl.inj ((hπ_old_eq (γ₁_to z)).symm.trans (hγ₁_step_π z))
      have hπ_inv : ∀ z : F_old, π_old (γ₁_inv z) = T.σ1⁻¹ (π_old z) := fun z =>
        Sum.inl.inj ((hπ_old_eq (γ₁_inv z)).symm.trans (hγ₁_inv_π z))
      let γ₁_old : Perm F_old :=
        { toFun := γ₁_to, invFun := γ₁_inv
          left_inv := fun z => by
            ext; dsimp only [γ₁_inv, γ₁_to]; rw [hπ_to]; by_cases hpz : π_old z = p
            · rw [ite_eq_left (by rw [hpz, hTp]), ite_eq_left hpz, ← Perm.mul_apply,
                ← zpow_natCast, ← zpow_add]; simp
            · have hne : T.σ1 (π_old z) ≠ q := fun h => hpz (T.σ1.injective (h.trans hTp.symm))
              rw [ite_eq_right hne, ite_eq_right hpz, perm_inv_apply]
          right_inv := fun z => by
            ext; dsimp only [γ₁_to, γ₁_inv]; rw [hπ_inv]; by_cases hqz : π_old z = q
            · rw [ite_eq_left (by rw [hqz]), ite_eq_left hqz, ← Perm.mul_apply,
                ← zpow_natCast, ← zpow_add]; simp
            · have hne : T.σ1⁻¹ (π_old z) ≠ p := fun h => hqz (by
                have h1 := congrArg T.σ1 h; rwa [perm_apply_inv, hTp] at h1)
              rw [ite_eq_right hne, ite_eq_right hqz, perm_apply_inv] }
      have hπ0_old : ∀ z : F_old, π_old (γ₀_old z) = T.σ0 (π_old z) := fun z =>
        Sum.inl.inj ((hπ_old_eq _).symm.trans ((hπ0 z.1).trans (by rw [hπ_old_eq z]; rfl)))
      have hπ1_old : ∀ z : F_old, π_old (γ₁_old z) = T.σ1 (π_old z) := hπ_to
      -- Retraction `ρ : F → F_old` proving transitivity.
      let ρ : F → F_old := fun z => match h : π z with
        | .inl _ => ⟨z, by simp [h]⟩
        | .inr t => ⟨(γ₁ ^ (t.val + 1)) z, by rw [hπ1_pow, h, hσ1'_pow_inr_exit]; simp⟩
      have hρ_inl : ∀ (z : F) (i : Fin k), π z = Sum.inl i → (ρ z).1 = z := fun z i hz => by
        dsimp only [ρ]; split; · rfl
        rename_i t ht; rw [hz] at ht; simp at ht
      have hρ_inr : ∀ (z : F) (t : Fin (m' + 1)),
          π z = Sum.inr t → (ρ z).1 = (γ₁ ^ (t.val + 1)) z := fun z t hz => by
        dsimp only [ρ]; split
        · rename_i i hi; rw [hz] at hi; simp at hi
        · rename_i t' ht'; rw [hz] at ht'; cases Sum.inr.inj ht'; rfl
      have hρ_old : ∀ z : F_old, ρ z.1 = z :=
        fun z => Subtype.ext (hρ_inl z.1 (π_old z) (hπ_old_eq z))
      have hρ_γ0 : ∀ z : F, ρ (γ₀ z) = ρ z ∨ ρ (γ₀ z) = γ₀_old (ρ z) := fun z => by
        cases hz : π z with
        | inl i =>
          right; ext; rw [hρ_inl _ (T.σ0 i) (by rw [hπ0, hz]; rfl)]; change γ₀ z = γ₀ (ρ z).1
          rw [hρ_inl z i hz]
        | inr t =>
          left; ext; rw [hρ_inr z t hz]; by_cases htl : t = last
          · subst htl; rw [hρ_inr _ 0 (by rw [hπ0, hz]; simp [σ0', rot, last]), Fin.val_zero,
              zero_add, pow_one, show last.val + 1 = m' + 1 from rfl, pow_succ', Perm.mul_apply,
              hlast_eq z hz]
          · have hlt : t.val < m' := by
              have := t.isLt; have : t.val ≠ m' := fun h => htl (Fin.ext h); omega
            have h1 : π (γ₀ z) = Sum.inr ⟨t.val + 1, by omega⟩ := by
              rw [hπ0, hz]; change Sum.inr (rot t) = _; congr 1; ext
              exact coe_finRotate_of_ne_last htl
            rw [hρ_inr _ _ h1, pow_succ, Perm.mul_apply, hfix_inr z t htl hz]
      have hρ_γ1 : ∀ z : F, ρ (γ₁ z) = ρ z ∨ ρ (γ₁ z) = γ₁_old (ρ z) := fun z => by
        cases hz : π z with
        | inl i =>
          right; ext
          have hpo : π_old (ρ z) = i :=
            Sum.inl.inj ((hπ_old_eq (ρ z)).symm.trans (by rw [hρ_inl z i hz, hz]))
          change (ρ (γ₁ z)).1 = if π_old (ρ z) = p then (γ₁ ^ (m' + 2)) (ρ z).1 else γ₁ (ρ z).1
          rw [hpo, hρ_inl z i hz]; by_cases hip : i = p
          · subst hip; rw [ite_eq_left rfl, hρ_inr _ last (by rw [hπ1, hz, hσ1'_inl_p]),
              show last.val + 1 = m' + 1 from rfl, ← Perm.mul_apply, ← pow_succ]
          · rw [ite_eq_right hip, hρ_inl _ (T.σ1 i) (by rw [hπ1, hz, hσ1'_inl_ne i hip])]
        | inr t =>
          left; ext; rw [hρ_inr z t hz]; by_cases ht0 : t.val = 0
          · have ht0' : t = 0 := Fin.ext ht0; subst ht0'
            rw [hρ_inl _ q (by rw [hπ1, hz, hσ1'_inr_zero]), Fin.val_zero, zero_add, pow_one]
          · rw [hρ_inr _ ⟨t.val - 1, by omega⟩ (by rw [hπ1, hz, hσ1'_inr_pos t (by omega)])]
            dsimp; rw [Nat.sub_add_cancel (by omega), ← Perm.mul_apply, ← pow_succ]
      let G_old := Subgroup.closure ({γ₀_old, γ₁_old} : Set (Perm F_old))
      have htrans_old : MulAction.IsPretransitive G_old F_old := ⟨fun z₁ z₂ => by
        let S : Set F := {w : F | ρ w ∈ MulAction.orbit G_old z₁}
        have hstep_orb : ∀ {g₀ : Perm F_old}, g₀ ∈ G_old → ∀ {w₁ w₂ : F_old},
            w₂ = g₀ w₁ → (w₂ ∈ MulAction.orbit G_old z₁ ↔ w₁ ∈ MulAction.orbit G_old z₁) := by
          rintro g₀ hg₀ w₁ _ rfl
          exact ⟨fun ⟨⟨g, hg⟩, hgw⟩ => ⟨⟨g₀⁻¹ * g, mul_mem (inv_mem hg₀) hg⟩, by
              change (g₀⁻¹ * g) z₁ = w₁; change g z₁ = g₀ w₁ at hgw
              rw [Perm.mul_apply, hgw, perm_inv_apply]⟩,
            fun ⟨⟨g, hg⟩, hgw⟩ => ⟨⟨g₀ * g, mul_mem hg₀ hg⟩, by
              change (g₀ * g) z₁ = g₀ w₁; change g z₁ = w₁ at hgw; rw [Perm.mul_apply, hgw]⟩⟩
        have hS_inv : ∀ g ∈ Subgroup.closure ({γ₀, γ₁} : Set (Perm F)),
            ∀ w : F, g w ∈ S ↔ w ∈ S := fun g hg => by
          induction hg using Subgroup.closure_induction with
          | mem u hu =>
            rcases hu with rfl | rfl
            · exact fun w => (hρ_γ0 w).elim (fun h => by simp [S, h])
                (hstep_orb (Subgroup.subset_closure (by simp)))
            · exact fun w => (hρ_γ1 w).elim (fun h => by simp [S, h])
                (hstep_orb (Subgroup.subset_closure (by simp)))
          | one => exact fun _ => by simp
          | mul u v _ _ ihu ihv => exact fun w => by rw [Perm.mul_apply, ihu, ihv]
          | inv u _ ihu =>
            exact fun w => by have h1 := (ihu (u⁻¹ w)).symm; rwa [perm_apply_inv] at h1
        obtain ⟨⟨g, hg⟩, hgz⟩ := htrans.exists_smul_eq z₁.1 z₂.1
        have hz1 : z₁.1 ∈ S := by
          change ρ z₁.1 ∈ MulAction.orbit G_old z₁; rw [hρ_old]; exact MulAction.mem_orbit_self z₁
        have hz2 : z₂.1 ∈ S := by rw [← hgz]; exact (hS_inv g hg z₁.1).mpr hz1
        change ρ z₂.1 ∈ MulAction.orbit G_old z₁ at hz2; rwa [hρ_old] at hz2⟩
      -- Cycle-power hypotheses on `F_old`.
      have hper0_old : ∀ z : F_old, (γ₀_old ^ minimalPeriod (⇑T.σ0) (π_old z)) z = z := fun z => by
        ext; rw [map_pow_of_comm Subtype.val γ₀_old γ₀ (fun _ => rfl),
          ← minimalPeriod_sumCongr_inl T.σ0 rot (π_old z), ← hπ_old_eq z]; exact hper0 z.1
      have hper1_old : ∀ z : F_old, (γ₁_old ^ minimalPeriod (⇑T.σ1) (π_old z)) z = z := fun z => by
        ext
        have hj := pow_eq_of_one_jump Subtype.val γ₁_old γ₁ T.σ1 π_old hπ1_old p (m' + 1)
          (fun w hw => by change (if π_old w = p then _ else _) = _; rw [ite_eq_right hw])
          (fun w hw => by change (if π_old w = p then _ else _) = _; rw [ite_eq_left hw]) z
        by_cases hsc : T.σ1.SameCycle p (π_old z)
        · rw [hj.2 hsc]
          have hsc_q : T.σ1.SameCycle q (π_old z) :=
            (hTp ▸ (SameCycle.refl T.σ1 p).apply_right).symm.trans hsc
          have hmp : minimalPeriod (⇑σ1') (π z.1) = minimalPeriod (⇑T.σ1) (π_old z) + (m' + 1) := by
            rw [hπ_old_eq z, ← sameCycle_minimalPeriod_eq hsc_q,
              ← sameCycle_minimalPeriod_eq ((splice_sameCycle_iff T.σ1 rot⁻¹ q last hrot_inv_sc
                (Sum.inl (π_old z))).mpr hsc_q)]
            have hsp := minimalPeriod_splice T.σ1 rot⁻¹ q last hrot_inv_sc
            dsimp only at hsp; rwa [Fintype.card_fin] at hsp
          rw [← hmp]; exact hper1 z.1
        · rw [hj.1 hsc]
          have hpow : ∀ n : ℕ, (σ1' ^ n) (Sum.inl (π_old z)) = Sum.inl ((T.σ1 ^ n) (π_old z)) :=
            fun n => by
              induction n with
              | zero => simp
              | succ n ih =>
                rw [pow_succ', Perm.mul_apply, ih]
                have hne : (T.σ1 ^ n) (π_old z) ≠ p := fun heq => hsc ⟨-(n : ℤ), by
                  have := congrArg (T.σ1 ^ (-(n : ℤ))) heq
                  simpa [← Perm.mul_apply, ← zpow_natCast, ← zpow_add] using this.symm⟩
                rw [hσ1'_inl_ne _ hne, ← Perm.mul_apply, ← pow_succ']
          have hmp : minimalPeriod (⇑σ1') (π z.1) = minimalPeriod (⇑T.σ1) (π_old z) := by
            rw [hπ_old_eq z]; refine minimalPeriod_eq_of_isPeriodicPt_iff fun n => ?_
            simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, hpow, Sum.inl.injEq]
          rw [← hmp]; exact hper1 z.1
      have hperinf_old : ∀ z : F_old,
          (((γ₁_old * γ₀_old)⁻¹) ^ minimalPeriod (⇑T.σinf) (π_old z)) z = z := fun z => by
        rw [perm_pow_inv_apply_eq_iff, ← minimalPeriod_perm_inv]; ext
        have hπ_prod : ∀ w : F_old, π_old ((γ₁_old * γ₀_old) w) = T.σinf⁻¹ (π_old w) := fun w => by
          rw [Perm.mul_apply, hπ1_old, hπ0_old, ← Perm.mul_apply, T.σ1_mul_σ0_eq_σinf_inv]
        have hj := pow_eq_of_one_jump Subtype.val (γ₁_old * γ₀_old) (γ₁ * γ₀) T.σinf⁻¹ π_old
          hπ_prod (T.σ0⁻¹ p) 1
          (fun w hw => by
            have hne : π_old (γ₀_old w) ≠ p := fun heq => hw (by
              rw [hπ0_old] at heq; have h1 := congrArg (fun x => T.σ0⁻¹ x) heq
              rwa [perm_inv_apply] at h1)
            change (if π_old (γ₀_old w) = p then _ else γ₁ (γ₀ w.1)) = _
            rw [ite_eq_right hne]; rfl)
          (fun w hw => by
            have heq : π_old (γ₀_old w) = p := by rw [hπ0_old, hw, perm_apply_inv]
            have hz : π (γ₀ w.1) = Sum.inl p := by
              rw [show γ₀ w.1 = (γ₀_old w).1 from rfl, hπ_old_eq, heq]
            change (if π_old (γ₀_old w) = p then (γ₁ ^ (m' + 2)) (γ₀ w.1) else _) = _
            rw [ite_eq_left heq, hjump_p (γ₀ w.1) hz]; rfl) z
        by_cases hsc : T.σinf⁻¹.SameCycle (T.σ0⁻¹ p) (π_old z)
        · rw [hj.2 hsc]
          have hsc_q : T.σinf.SameCycle q (π_old z) :=
            (hT0p ▸ (SameCycle.refl T.σinf q).apply_right).trans (sameCycle_inv_iff.mp hsc)
          have hmp : minimalPeriod (⇑σinf') (π z.1) = minimalPeriod (⇑T.σinf⁻¹) (π_old z) + 1 := by
            rw [hπ_old_eq z, minimalPeriod_perm_inv T.σinf,
              ← sameCycle_minimalPeriod_eq ((hσinf_sc_q _).mpr (Or.inr ⟨π_old z, hsc_q, rfl⟩)),
              hσinf_q_per, sameCycle_minimalPeriod_eq hsc_q]
          rw [← hmp]; exact (perm_pow_inv_apply_eq_iff (γ₁ * γ₀) _ z.1).mp (hperinf z.1)
        · rw [hj.1 hsc]
          have hnot_hub : ¬ T.σinf.SameCycle G.hub (π_old z) := fun h =>
            hsc (sameCycle_inv_iff.mpr ((hT0p ▸ (SameCycle.refl T.σinf q).apply_right).symm.trans
              (hq_hub.symm.trans h)))
          have hfix2 : σinf' (Sum.inl (π_old z)) = Sum.inl (π_old z) := hσinf_fix _ fun h =>
            ((hσinf_sc _).mp h).elim (by simp) fun ⟨i, hi, heq⟩ => hnot_hub (Sum.inl.inj heq ▸ hi)
          have hmp : minimalPeriod (⇑σinf') (π z.1) = minimalPeriod (⇑T.σinf⁻¹) (π_old z) := by
            rw [minimalPeriod_perm_inv T.σinf, hπ_old_eq z,
              Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (G.fixed_outside_hub _ hnot_hub),
              Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix2]
          rw [← hmp]; exact (perm_pow_inv_apply_eq_iff (γ₁ * γ₀) _ z.1).mp (hperinf z.1)
      -- Apply IH on `T` and lift bijectivity from `π_old` to `π_fin`.
      have hbij_old := G.trivialCover F_old γ₀_old γ₁_old π_old hne_old htrans_old hπ0_old hπ1_old
        hper0_old hper1_old hperinf_old
      have h_inl_inj : ∀ {z₁ z₂ : F} {i : Fin k},
          π z₁ = Sum.inl i → π z₂ = Sum.inl i → z₁ = z₂ := fun {z₁ z₂ _} h1 h2 =>
        congrArg Subtype.val (hbij_old.1 (Sum.inl.inj
          (by rw [← hπ_old_eq, ← hπ_old_eq, h1, h2] :
            Sum.inl (π_old ⟨z₁, by simp [h1]⟩) = Sum.inl (π_old ⟨z₂, by simp [h2]⟩))))
      have hbij_π : Function.Bijective π := ⟨fun z₁ z₂ heq => by
        cases hz1 : π z₁ with
        | inl i => exact h_inl_inj hz1 (heq.symm.trans hz1)
        | inr t =>
          exact (γ₁ ^ (t.val + 1)).injective (h_inl_inj (by rw [hπ1_pow, hz1, hσ1'_pow_inr_exit])
            (by rw [hπ1_pow, heq.symm.trans hz1, hσ1'_pow_inr_exit])), by
        rintro (i | t)
        · obtain ⟨z, hz⟩ := hbij_old.2 i; exact ⟨z.1, (hπ_old_eq z).trans (congrArg Sum.inl hz)⟩
        · obtain ⟨z, hz⟩ := hbij_old.2 q; refine ⟨(γ₁ ^ (-(t.val + 1 : ℤ))) z.1, ?_⟩
          rw [hπ1_zpow, hπ_old_eq z, hz]
          have h1 := congrArg (σ1' ^ (-(t.val + 1 : ℤ))) (hσ1'_pow_inr_exit t)
          rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add] at h1; simpa using h1.symm⟩
      rw [show π_fin = e ∘ π from by ext z; simp [π]]; exact e.bijective.comp hbij_π
    have hhub_inl : ∀ c, T.σinf.SameCycle G.hub c →
        T'.σinf.SameCycle (e (Sum.inl G.hub)) (e (Sum.inl c)) := fun c hc => by
      rw [hT'_σinf, sameCycle_permCongr]; exact (hσinf_sc _).mpr (Or.inr ⟨c, hc, rfl⟩)
    have hhub_last : T'.σinf.SameCycle (e (Sum.inl G.hub)) (e (Sum.inr last)) := by
      rw [hT'_σinf, sameCycle_permCongr]; exact (hσinf_sc _).mpr (Or.inl rfl)
    refine
      { triple := T', connected := hconn, trivialCover := htriv, hub := e (Sum.inl G.hub)
        fullCycleType_σ0 := by
          rw [TauCeti.PermutationTriple.ofTwo_σ0, fullCycleType_permCongr, hσ0'_full]
        fullCycleType_σ1 := by
          rw [TauCeti.PermutationTriple.ofTwo_σ1, fullCycleType_permCongr, hσ1'_full]
        minimalPeriod_hub := by rw [hT'_σinf, minimalPeriod_permCongr, hσinf_hub_per]
        fixed_outside_hub := fun j hj => by
          rw [hT'_σinf, Equiv.permCongr_apply]
          exact (congrArg e (hσinf_fix (e.symm j) fun h => hj (by
            rw [hT'_σinf, ← Equiv.apply_symm_apply e j, sameCycle_permCongr]; exact h))).trans
            (Equiv.apply_symm_apply e j)
        σ0_meets_hub := fun j => by
          cases hx : e.symm j with
          | inl i =>
            obtain ⟨c, hc1, n, hn⟩ := G.σ0_meets_hub i
            refine ⟨e (Sum.inl c), hhub_inl c hc1, ?_⟩
            rw [TauCeti.PermutationTriple.ofTwo_σ0, ← Equiv.apply_symm_apply e j, hx,
              sameCycle_permCongr]; exact ⟨n, by rw [sumCongr_zpow]; exact congrArg Sum.inl hn⟩
          | inr t =>
            refine ⟨e (Sum.inr last), hhub_last, ?_⟩
            rw [TauCeti.PermutationTriple.ofTwo_σ0, ← Equiv.apply_symm_apply e j, hx,
              sameCycle_permCongr]; obtain ⟨n, hn⟩ := finRotate_sameCycle t last
            exact ⟨n, by rw [sumCongr_zpow]; exact congrArg Sum.inr hn⟩
        σ1_meets_hub := fun j => by
          cases hx : e.symm j with
          | inl i =>
            obtain ⟨c, hc1, hc2⟩ := G.σ1_meets_hub i
            refine ⟨e (Sum.inl c), hhub_inl c hc1, ?_⟩
            rw [TauCeti.PermutationTriple.ofTwo_σ1, ← Equiv.apply_symm_apply e j, hx,
              sameCycle_permCongr]
            exact sameCycle_inl_of_splice T.σ1 rot⁻¹ q last hrot_inv_sc hc2
          | inr t =>
            refine ⟨e (Sum.inr last), hhub_last, ?_⟩
            rw [TauCeti.PermutationTriple.ofTwo_σ1, ← Equiv.apply_symm_apply e j, hx,
              sameCycle_permCongr]
            have hsc := splice_sameCycle_iff T.σ1 rot⁻¹ q last hrot_inv_sc
            exact ((hsc (.inr t)).mpr trivial).symm.trans ((hsc (.inr last)).mpr trivial) }

private lemma nonempty_goodTriple_of_isTreeRealizable {a b : Multiset ℕ}
    (h : IsTreeRealizable a b) : Nonempty (GoodTriple a.sum a b) := by
  induction h with
  | base m hm => exact ⟨by simpa using goodTriple_base m hm⟩
  | @dual a' b' _ ih =>
    obtain ⟨G⟩ := ih
    exact ⟨(by rw [← Fintype.card_fin a'.sum, ← sum_fullCycleType G.triple.σ1,
      G.fullCycleType_σ1] : a'.sum = b'.sum) ▸ G.dual⟩
  | @addWhiteLeaf a' b' _ v m hv hm ih =>
    obtain ⟨G⟩ := ih
    exact ⟨(by rw [Multiset.sum_cons, add_comm] : (m ::ₘ a').sum = a'.sum + m).symm ▸
      G.addWhiteLeaf hv hm⟩

/-- **Genus-0 Boccara existence via weighted bipartite trees**: given two partitions `a`, `b`
of `k ≥ 1` with positive parts, `a.card + b.card = x + 1`, and
`k / (a + b).fold Nat.gcd 0 ≥ x`, there exists a connected permutation triple `T` of degree `k`
with `fullCycleType T.σ0 = a`, `fullCycleType T.σ1 = b`,
`fullCycleType T.σinf = x ::ₘ Multiset.replicate (k - x) 1`, and
`HasTrivialOrbifoldCoverings T`. -/
theorem exists_connected_permutationTriple_with_trivialOrbifoldCoverings
    {k x : ℕ} {a b : Multiset ℕ}
    (hk : 1 ≤ k) (hx : 1 ≤ x)
    (ha_sum : a.sum = k) (ha_pos : ∀ p ∈ a, 0 < p)
    (hb_sum : b.sum = k) (hb_pos : ∀ p ∈ b, 0 < p)
    (hcard : a.card + b.card = x + 1)
    (hgcd : x ≤ k / (a + b).fold Nat.gcd 0) :
    ∃ T : TauCeti.PermutationTriple k,
      T.IsConnected ∧
      Equiv.Perm.fullCycleType T.σ0 = a ∧
      Equiv.Perm.fullCycleType T.σ1 = b ∧
      Equiv.Perm.fullCycleType T.σinf = x ::ₘ Multiset.replicate (k - x) 1 ∧
      HasTrivialOrbifoldCoverings T := by
  obtain ⟨G⟩ := nonempty_goodTriple_of_isTreeRealizable <| isTreeRealizable_of_gcd_le
    (ha_sum.trans hb_sum.symm) (by omega) ha_pos hb_pos (by simpa [mgcd, ha_sum, hcard] using hgcd)
  subst ha_sum
  exact ⟨G.triple, G.connected, G.fullCycleType_σ0, G.fullCycleType_σ1,
    by simpa [show a.card + b.card - 1 = x by omega] using G.fullCycleType_σinf, G.trivialCover⟩

end Papers.arxiv_2401_06956
