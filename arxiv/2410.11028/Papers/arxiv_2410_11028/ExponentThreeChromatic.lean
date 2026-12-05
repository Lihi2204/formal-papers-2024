module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Maya Sankar,
"Abelian groups without 3-chromatic Cayley graphs",
arXiv:2410.11028, https://arxiv.org/abs/2410.11028.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.GroupTheory.Exponent
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases

/-!
# Groups of Exponent Not Dividing 4 Admit 3-Chromatic Cayley Graphs

This module formalizes Section 2 of Mike Krebs and Maya Sankar,
*"Abelian groups without 3-chromatic Cayley graphs"* (`arXiv:2410.11028`).

For any (not necessarily abelian) group `G` whose exponent is not in `{1, 2, 4}`, we construct an
explicit finite, symmetric, loopless subset `S` such that the Cayley graph `Cay(G, S)` has chromatic
number `3`. We also formalize the companion remark in Section 2 showing that if `y` has even finite
order `m ≥ 6`, then `Cay(⟨y⟩, {y, y⁻¹, y⁴, y⁻⁴})` and `Cay(G, {y, y⁻¹, y⁴, y⁻⁴})` have chromatic
number `3`. Both multiplicative (`Group`) and additive (`AddGroup`) formulations are provided.

## Main declarations

* `Papers.arxiv_2410_11028.exponent_mem_one_two_four_iff_dvd_four`: `e ∈ {1, 2, 4} ↔ e ∣ 4`.
* `Papers.arxiv_2410_11028.addCayleyIsoMulCayley`: graph isomorphism between `addCayley S` on `G`
  and `mulCayley (Multiplicative.ofAdd '' S)` on `Multiplicative G`.
* `Papers.arxiv_2410_11028.exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem`:
  multiplicative existence of a symmetric loopless `3`-chromatic Cayley graph when
  `Monoid.exponent G ∉ {1, 2, 4}`.
* `Papers.arxiv_2410_11028.exists_three_chromatic_mulCayley_of_exponent_not_mem`:
  multiplicative existence of a symmetric `3`-chromatic Cayley graph when
  `Monoid.exponent G ∉ {1, 2, 4}`.
* `Papers.arxiv_2410_11028.exists_loopless_three_chromatic_addCayley_of_exponent_not_mem`:
  additive existence of a symmetric loopless `3`-chromatic Cayley graph when
  `AddMonoid.exponent G ∉ {1, 2, 4}`.
* `Papers.arxiv_2410_11028.exists_three_chromatic_addCayley_of_exponent_not_mem`:
  additive existence of a symmetric `3`-chromatic Cayley graph when
  `AddMonoid.exponent G ∉ {1, 2, 4}`.
* `Papers.arxiv_2410_11028.chromaticNumber_mulCayley_zpowers_pair_one_four_of_even_orderOf`:
  even-order `m ≥ 6` circulant Cayley graph on `⟨y⟩` has chromatic number `3`.
* `Papers.arxiv_2410_11028.chromaticNumber_mulCayley_pair_one_four_of_even_orderOf`:
  even-order `m ≥ 6` Cayley graph `Cay(G, {y, y⁻¹, y⁴, y⁻⁴})` has chromatic number `3`.
* `Papers.arxiv_2410_11028.chromaticNumber_addCayley_pair_one_four_of_even_addOrderOf`:
  additive counterpart of the even-order `m ≥ 6` remark.

## Source correspondence

* `lem:3-chromatic` (`revision-to-main.tex:205`):
  `exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem`,
  `exists_three_chromatic_mulCayley_of_exponent_not_mem`,
  `exists_loopless_three_chromatic_addCayley_of_exponent_not_mem`,
  `exists_three_chromatic_addCayley_of_exponent_not_mem`.
* Section 2 second remark (`revision-to-main.tex:233`):
  `chromaticNumber_mulCayley_zpowers_pair_one_four_of_even_orderOf`,
  `chromaticNumber_mulCayley_pair_one_four_of_even_orderOf`,
  `chromaticNumber_addCayley_pair_one_four_of_even_addOrderOf`.

## Formalization notes

None.
-/

public section

noncomputable section

open Set SimpleGraph

universe u

namespace Papers.arxiv_2410_11028

open scoped Pointwise

/-- A natural number belongs to `{1, 2, 4}` if and only if it divides `4` (including `0 ∉ {1, 2, 4}`
matching `¬ 0 ∣ 4`). -/
theorem exponent_mem_one_two_four_iff_dvd_four {e : ℕ} :
    e ∈ ({1, 2, 4} : Set ℕ) ↔ e ∣ 4 := by
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> norm_num
  · intro hdvd
    have hpos : 0 < e := Nat.pos_of_dvd_of_pos hdvd (by positivity)
    have hle : e ≤ 4 := Nat.le_of_dvd (by positivity) hdvd
    interval_cases e <;> simp_all

/-- Graph isomorphism identifying an additive Cayley graph `addCayley S` on `G` with the
corresponding multiplicative Cayley graph `mulCayley (Multiplicative.ofAdd '' S)` on
`Multiplicative G`. -/
def addCayleyIsoMulCayley {G : Type u} [AddGroup G] (S : Set G) :
    addCayley S ≃g mulCayley (Multiplicative.ofAdd '' S) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' {u v} := by
    rw [mulCayley_adj, addCayley_adj]
    simp [← ofAdd_neg, ← ofAdd_add]

private theorem chromaticNumber_eq_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.chromaticNumber = G₂.chromaticNumber := by
  have hcol : ∀ k : ℕ, G₁.Colorable k ↔ G₂.Colorable k := fun k ↦
    ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩
  simp only [chromaticNumber_eq_biInf, Set.mem_ofPred, hcol]

private theorem inv_pair_eq {G : Type u} [Group G] (a : G) :
    ({a, a⁻¹} : Set G)⁻¹ = {a, a⁻¹} := by
  ext g
  simp only [mem_inv, mem_insert_iff, mem_singleton_iff, inv_eq_iff_eq_inv, inv_inv]
  tauto

private theorem inv_quad_eq {G : Type u} [Group G] (a b : G) :
    ({a, a⁻¹, b, b⁻¹} : Set G)⁻¹ = {a, a⁻¹, b, b⁻¹} := by
  ext g
  simp only [mem_inv, mem_insert_iff, mem_singleton_iff, inv_eq_iff_eq_inv, inv_inv]
  tauto

private theorem neg_quad_eq {G : Type u} [AddGroup G] (a b : G) :
    -({a, -a, b, -b} : Set G) = {a, -a, b, -b} := by
  ext g
  simp only [mem_neg, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
  tauto

private def leftCosetSetoid {G : Type u} [Group G] (H : Subgroup G) : Setoid G where
  r u v := u⁻¹ * v ∈ H
  iseqv := {
    refl u := by simp
    symm {u v} h := by simpa using H.inv_mem h
    trans {u v w} h₁ h₂ := by
      have hm := H.mul_mem h₁ h₂
      simpa [mul_assoc] using hm
  }

private theorem colorable_mulCayley_of_subgroup {G : Type u} [Group G] (H : Subgroup G)
    {S : Set G} (hSH : ∀ s ∈ S, s ∈ H) {k : ℕ}
    (hc : (mulCayley {h : H | (h : G) ∈ S}).Colorable k) :
    (mulCayley S).Colorable k := by
  obtain ⟨C₀⟩ := hc
  let s := leftCosetSetoid H
  let rep (g : G) : G := @Quotient.out G s (@Quotient.mk G s g)
  have hrep_mem : ∀ g : G, (rep g)⁻¹ * g ∈ H := fun g ↦
    @Quotient.exact G s (rep g) g (@Quotient.out_eq G s (@Quotient.mk G s g))
  have hrep_eq : ∀ {u v : G}, u⁻¹ * v ∈ H → rep u = rep v := by
    intro u v huv
    dsimp only [rep]
    congr 1
    exact @Quotient.sound G s u v huv
  refine ⟨Coloring.mk (fun g ↦ C₀ ⟨(rep g)⁻¹ * g, hrep_mem g⟩) ?_⟩
  intro u v hadj
  rw [mulCayley_adj] at hadj
  obtain ⟨hne, hmem | hmem⟩ := hadj
  · have hr : rep u = rep v := hrep_eq (hSH _ hmem)
    apply C₀.valid
    rw [mulCayley_adj]
    refine ⟨?_, Or.inl ?_⟩
    · intro heq
      have hval : (rep u)⁻¹ * u = (rep v)⁻¹ * v := congr_arg Subtype.val heq
      rw [hr, mul_left_cancel_iff] at hval
      exact hne hval
    · change ((rep u)⁻¹ * u)⁻¹ * ((rep v)⁻¹ * v) ∈ S
      rw [hr, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (rep v) (rep v)⁻¹,
        mul_inv_cancel, one_mul]
      exact hmem
  · have hvuH : v⁻¹ * u ∈ H := hSH _ hmem
    have hr : rep u = rep v := hrep_eq (by simpa using H.inv_mem hvuH)
    apply C₀.valid
    rw [mulCayley_adj]
    refine ⟨?_, Or.inr ?_⟩
    · intro heq
      have hval : (rep u)⁻¹ * u = (rep v)⁻¹ * v := congr_arg Subtype.val heq
      rw [hr, mul_left_cancel_iff] at hval
      exact hne hval
    · change ((rep v)⁻¹ * v)⁻¹ * ((rep u)⁻¹ * u) ∈ S
      rw [hr, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (rep v) (rep v)⁻¹,
        mul_inv_cancel, one_mul]
      exact hmem

private theorem not_colorable_two_of_odd_loop {V : Type u} {X : SimpleGraph V} {v : V}
    (w : X.Walk v v) (hodd : Odd w.length) : ¬ X.Colorable 2 := by
  exact fun h ↦ Nat.not_even_iff_odd.mpr hodd (isBipartite_iff_forall_walk_even_length.mp h v w)

private theorem zpow_injective_of_not_isOfFinOrder {G : Type u} [Group G] {y : G}
    (hy : ¬ IsOfFinOrder y) : Function.Injective (fun n : ℤ ↦ y ^ n) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hdiff : y ^ (a - b).natAbs = 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ((b - a).natAbs : ℤ) = b - a := Int.natAbs_of_nonneg (by omega)
      have heq : (a - b).natAbs = (b - a).natAbs := by omega
      rw [heq, ← zpow_natCast, hsub, zpow_sub, hab, mul_inv_cancel]
    · have hsub : ((a - b).natAbs : ℤ) = a - b := Int.natAbs_of_nonneg (by omega)
      rw [← zpow_natCast, hsub, zpow_sub, hab, mul_inv_cancel]
  exact hy (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨(a - b).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr hne), hdiff⟩)

private theorem chromaticNumber_mulCayley_of_not_isOfFinOrder {G : Type u} [Group G] {y : G}
    (hy : ¬ IsOfFinOrder y) :
    let S : Set G := {y, y⁻¹, y ^ 2, (y ^ 2)⁻¹}
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).chromaticNumber = 3 := by
  intro S
  have hinj := zpow_injective_of_not_isOfFinOrder hy
  have hz_ne : ∀ {a b : ℤ}, a ≠ b → y ^ a ≠ y ^ b := fun hne h ↦ hne (hinj h)
  have hnot1 : (1 : G) ∉ S := by
    simp only [S, mem_insert_iff, mem_singleton_iff]
    rintro (h | h | h | h)
    · exact hz_ne (by decide : (0 : ℤ) ≠ 1) (by simpa using h)
    · exact hz_ne (by decide : (0 : ℤ) ≠ -1) (by simpa using h)
    · exact hz_ne (by decide : (0 : ℤ) ≠ 2) (by simpa using h)
    · exact hz_ne (by decide : (0 : ℤ) ≠ -2) (by simpa [zpow_neg] using h)
  refine ⟨inv_quad_eq y (y ^ 2), hnot1, ?_⟩
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · apply colorable_mulCayley_of_subgroup (Subgroup.zpowers y)
    · intro s hs
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with hs | hs | hs | hs <;> rw [hs]
      · exact Subgroup.mem_zpowers y
      · exact inv_mem (Subgroup.mem_zpowers y)
      · exact pow_mem (Subgroup.mem_zpowers y) 2
      · exact inv_mem (pow_mem (Subgroup.mem_zpowers y) 2)
    · let expOf (h : Subgroup.zpowers y) : ℤ := (Subgroup.mem_zpowers_iff.mp h.2).choose
      have hexp : ∀ h : Subgroup.zpowers y, y ^ expOf h = (h : G) :=
        fun h ↦ (Subgroup.mem_zpowers_iff.mp h.2).choose_spec
      let col (h : Subgroup.zpowers y) : Fin 3 :=
        ⟨(expOf h % 3).toNat, by
          have h0 : 0 ≤ expOf h % 3 := Int.emod_nonneg _ (by decide)
          have h3 : expOf h % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
          omega⟩
      have hstep : ∀ {a b : Subgroup.zpowers y},
          (a : G)⁻¹ * (b : G) ∈ S → col a ≠ col b := by
        intro a b hm
        have hmul : y ^ (expOf b - expOf a) = (a : G)⁻¹ * (b : G) := by
          rw [sub_eq_neg_add, zpow_add, zpow_neg, hexp a, hexp b]
        rw [← hmul] at hm
        simp only [S, mem_insert_iff, mem_singleton_iff] at hm
        have hdiff : expOf b - expOf a = 1 ∨ expOf b - expOf a = -1 ∨
            expOf b - expOf a = 2 ∨ expOf b - expOf a = -2 := by
          rcases hm with h | h | h | h
          · exact Or.inl (hinj (by simpa using h))
          · exact Or.inr (Or.inl (hinj (by simpa using h)))
          · exact Or.inr (Or.inr (Or.inl (hinj (by simpa using h))))
          · exact Or.inr (Or.inr (Or.inr (hinj (by simpa [zpow_neg] using h))))
        intro hceq
        have hveq : (expOf a % 3).toNat = (expOf b % 3).toNat := congr_arg Fin.val hceq
        have ha0 : 0 ≤ expOf a % 3 := Int.emod_nonneg _ (by decide)
        have hb0 : 0 ≤ expOf b % 3 := Int.emod_nonneg _ (by decide)
        omega
      refine ⟨Coloring.mk col ?_⟩
      intro u v hadj
      rw [mulCayley_adj] at hadj
      rcases hadj.2 with hm | hm
      · exact hstep hm
      · exact (hstep hm).symm
  · have e1 : (mulCayley S).Adj 1 y := by
      rw [mulCayley_adj]
      exact ⟨by simpa using hz_ne (by decide : (0 : ℤ) ≠ 1), Or.inl (by simp [S])⟩
    have e2 : (mulCayley S).Adj y (y ^ 2) := by
      rw [mulCayley_adj]
      refine ⟨?_, Or.inl ?_⟩
      · simpa using hz_ne (by decide : (1 : ℤ) ≠ 2)
      · rw [sq, inv_mul_cancel_left]
        simp [S]
    have e3 : (mulCayley S).Adj (y ^ 2) 1 := by
      rw [mulCayley_adj]
      refine ⟨?_, Or.inl ?_⟩
      · simpa using hz_ne (by decide : (2 : ℤ) ≠ 0)
      · simp [S]
    exact not_colorable_two_of_odd_loop (.cons e1 (.cons e2 (.cons e3 .nil))) ⟨1, rfl⟩

private def zpowersIdx {G : Type u} [Group G] {x : G} {d : ℕ} (hdpos : 0 < d)
    (h : Subgroup.zpowers x) : Fin d :=
  let n : ℤ := (Subgroup.mem_zpowers_iff.mp h.2).choose
  ⟨(n % (d : ℤ)).toNat, by
    have h0 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private theorem pow_zpowersIdx {G : Type u} [Group G] {x : G} {d : ℕ} (hd : orderOf x = d)
    (hdpos : 0 < d) (h : Subgroup.zpowers x) :
    x ^ (zpowersIdx hdpos h : ℕ) = (h : G) := by
  set n : ℤ := (Subgroup.mem_zpowers_iff.mp h.2).choose
  have hn : x ^ n = (h : G) := (Subgroup.mem_zpowers_iff.mp h.2).choose_spec
  have h0 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have hcast : ((zpowersIdx hdpos h : ℕ) : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg h0
  rw [← zpow_natCast, hcast]
  have hdiv : (d : ℤ) * (n / (d : ℤ)) + n % (d : ℤ) = n := Int.mul_ediv_add_emod n d
  have hxd : x ^ (d : ℤ) = 1 := by rw [zpow_natCast, ← hd, pow_orderOf_eq_one]
  calc
    x ^ (n % (d : ℤ)) = (x ^ (d : ℤ)) ^ (n / (d : ℤ)) * x ^ (n % (d : ℤ)) := by simp [hxd]
    _ = x ^ ((d : ℤ) * (n / (d : ℤ)) + n % (d : ℤ)) := by rw [← zpow_mul, ← zpow_add]
    _ = (h : G) := by rw [hdiv, hn]

private theorem pow_inj_lt_orderOf {G : Type u} [Group G] {x : G} {d : ℕ} (hd : orderOf x = d)
    {i j : ℕ} (hi : i < d) (hj : j < d) (heq : x ^ i = x ^ j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : x ^ (j - i) * x ^ i = 1 * x ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq]
    have h1 : x ^ (j - i) = 1 := mul_right_cancel hsub
    have hle : d ≤ j - i := hd ▸ orderOf_le_of_pow_eq_one (by omega) h1
    omega
  · have hsub : x ^ (i - j) * x ^ j = 1 * x ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, heq]
    have h1 : x ^ (i - j) = 1 := mul_right_cancel hsub
    have hle : d ≤ i - j := hd ▸ orderOf_le_of_pow_eq_one (by omega) h1
    omega

private theorem zpowersIdx_step {G : Type u} [Group G] {x : G} {d : ℕ} (hd : orderOf x = d)
    (hdpos : 0 < d) {a b : Subgroup.zpowers x} {s : ℕ}
    (hs : (a : G)⁻¹ * (b : G) = x ^ s) :
    ((zpowersIdx hdpos a : ℕ) + s) % d = zpowersIdx hdpos b := by
  apply pow_inj_lt_orderOf hd (Nat.mod_lt _ hdpos) (zpowersIdx hdpos b).2
  have hmod : x ^ (((zpowersIdx hdpos a : ℕ) + s) % d) = x ^ ((zpowersIdx hdpos a : ℕ) + s) := by
    have hm := pow_mod_orderOf x ((zpowersIdx hdpos a : ℕ) + s)
    rw [hd] at hm
    exact hm
  rw [hmod, pow_add, pow_zpowersIdx hd hdpos a, pow_zpowersIdx hd hdpos b, ← hs,
    mul_inv_cancel_left]

private theorem pow_ne_of_lt_orderOf {G : Type u} [Group G] {x : G} {d : ℕ} (hd : orderOf x = d)
    {i j : ℕ} (hi : i < d) (hj : j < d) (hne : i ≠ j) : x ^ i ≠ x ^ j :=
  fun heq ↦ hne (pow_inj_lt_orderOf hd hi hj heq)

private def powChainWalk {G : Type u} [Group G] {x : G} {d : ℕ} (hd : orderOf x = d)
    {S : Set G} (hx : x ∈ S) : ∀ (j : ℕ), j < d → (mulCayley S).Walk (x ^ 0) (x ^ j)
  | 0, _ => .nil
  | j + 1, hj =>
    have hj' : j < d := by omega
    have hadj : (mulCayley S).Adj (x ^ j) (x ^ (j + 1)) := by
      rw [mulCayley_adj]
      refine ⟨pow_ne_of_lt_orderOf hd hj' hj (by omega), Or.inl ?_⟩
      rw [pow_succ, inv_mul_cancel_left]
      exact hx
    (powChainWalk hd hx j hj').append (.cons hadj .nil)

private theorem length_powChainWalk {G : Type u} [Group G] {x : G} {d : ℕ} (hd : orderOf x = d)
    {S : Set G} (hx : x ∈ S) :
    ∀ (j : ℕ) (hj : j < d), (powChainWalk hd hx j hj).length = j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [powChainWalk, Walk.length_append, length_powChainWalk hd hx j (by omega)]
    rfl

private theorem orderOf_pow_div {G : Type u} [Group G] {y : G} {d : ℕ}
    (hy : IsOfFinOrder y) (hdpos : 0 < d) (hdvd : d ∣ orderOf y) :
    orderOf (y ^ (orderOf y / d)) = d := by
  have hmpos : 0 < orderOf y := orderOf_pos_iff.mpr hy
  have hqd : (orderOf y / d) * d = orderOf y := Nat.div_mul_cancel hdvd
  have hqpos : 0 < orderOf y / d := by
    rcases Nat.eq_zero_or_pos (orderOf y / d) with h0 | hpos
    · rw [h0, zero_mul] at hqd
      omega
    · exact hpos
  let x := y ^ (orderOf y / d)
  have hxd : x ^ d = 1 := by rw [← pow_mul, hqd, pow_orderOf_eq_one]
  have hox_pos : 0 < orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hdpos, hxd⟩)
  have hle1 : orderOf x ≤ d := Nat.le_of_dvd hdpos (orderOf_dvd_of_pow_eq_one hxd)
  have hy_pow : y ^ ((orderOf y / d) * orderOf x) = 1 := by rw [pow_mul, pow_orderOf_eq_one]
  have hle2 : orderOf y ≤ (orderOf y / d) * orderOf x :=
    orderOf_le_of_pow_eq_one (Nat.mul_pos hqpos hox_pos) hy_pow
  have hle2' : (orderOf y / d) * d ≤ (orderOf y / d) * orderOf x := by
    calc
      (orderOf y / d) * d = orderOf y := hqd
      _ ≤ (orderOf y / d) * orderOf x := hle2
  have hge : d ≤ orderOf x := Nat.le_of_mul_le_mul_left hle2' hqpos
  exact le_antisymm hle1 hge

private theorem dvd_eight_or_odd_gt_one_of_pos_not_dvd_four :
    ∀ m : ℕ, 0 < m → ¬ m ∣ 4 → 8 ∣ m ∨ ∃ k : ℕ, 1 ≤ k ∧ (2 * k + 1) ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm h4
    by_cases hodd : Odd m
    · obtain ⟨k, rfl⟩ := hodd
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exfalso; exact h4 (by norm_num)
      · exact Or.inr ⟨k, hk, dvd_refl _⟩
    · have hev : Even m := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m', hm'⟩ := hev
      have hm'_eq : m = 2 * m' := by omega
      have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m := by omega
      by_cases hm'4 : m' ∣ 4
      · have hm'_mem := exponent_mem_one_two_four_iff_dvd_four.mpr hm'4
        simp only [mem_insert_iff, mem_singleton_iff] at hm'_mem
        rcases hm'_mem with rfl | rfl | rfl
        · exfalso; rw [hm'_eq] at h4; exact h4 (by norm_num)
        · exfalso; rw [hm'_eq] at h4; exact h4 (by norm_num)
        · exact Or.inl ⟨1, by omega⟩
      · rcases ih m' hm'_lt hm'_pos hm'4 with h8 | ⟨k, hk, hkd⟩
        · exact Or.inl (dvd_trans h8 ⟨2, by omega⟩)
        · exact Or.inr ⟨k, hk, dvd_trans hkd ⟨2, by omega⟩⟩

private theorem chromaticNumber_mulCayley_of_orderOf_eq_eight {G : Type u} [Group G] {x : G}
    (hx : orderOf x = 8) :
    let S : Set G := {x, x⁻¹, x ^ 4}
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).chromaticNumber = 3 := by
  intro S
  have hx8 : x ^ 8 = 1 := hx ▸ pow_orderOf_eq_one x
  have hx4_inv : (x ^ 4)⁻¹ = x ^ 4 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact hx8
  have hsymm : S⁻¹ = S := by
    ext g
    simp only [S, mem_inv, mem_insert_iff, mem_singleton_iff, inv_eq_iff_eq_inv, inv_inv, hx4_inv]
    tauto
  have hnot1 : (1 : G) ∉ S := by
    simp only [S, mem_insert_iff, mem_singleton_iff]
    rintro (h | h | h)
    · exact pow_ne_of_lt_orderOf hx (by decide : 0 < 8) (by decide : 1 < 8) (by decide)
        (by simpa using h)
    · have hx1 : x = 1 := inv_eq_one.mp h.symm
      exact pow_ne_of_lt_orderOf hx (by decide : 1 < 8) (by decide : 0 < 8) (by decide)
        (by simpa using hx1)
    · exact pow_ne_of_lt_orderOf hx (by decide : 0 < 8) (by decide : 4 < 8) (by decide)
        (by simpa using h)
  refine ⟨hsymm, hnot1, ?_⟩
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · apply colorable_mulCayley_of_subgroup (Subgroup.zpowers x)
    · intro s hs
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact Subgroup.mem_zpowers x
      · exact inv_mem (Subgroup.mem_zpowers x)
      · exact pow_mem (Subgroup.mem_zpowers x) 4
    · have hdpos : 0 < 8 := by decide
      let col (h : Subgroup.zpowers x) : Fin 3 :=
        ⟨(zpowersIdx hdpos h : ℕ) % 3, Nat.mod_lt _ (by decide)⟩
      have hx_inv_pow : x⁻¹ = x ^ 7 := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ']
        exact hx8
      have hstep : ∀ {a b : Subgroup.zpowers x},
          (a : G)⁻¹ * (b : G) ∈ S → col a ≠ col b := by
        intro a b hm
        simp only [S, mem_insert_iff, mem_singleton_iff] at hm
        let ia := (zpowersIdx hdpos a : ℕ)
        let ib := (zpowersIdx hdpos b : ℕ)
        have hia : ia < 8 := (zpowersIdx hdpos a).2
        have hib : ib < 8 := (zpowersIdx hdpos b).2
        intro hceq
        have hmod : ia % 3 = ib % 3 := congr_arg Fin.val hceq
        rcases hm with h1 | h7 | h4
        · have hs := zpowersIdx_step hx hdpos (s := 1) (by simpa using h1)
          change (ia + 1) % 8 = ib at hs
          omega
        · have hs := zpowersIdx_step hx hdpos (s := 7) (h7.trans hx_inv_pow)
          change (ia + 7) % 8 = ib at hs
          omega
        · have hs := zpowersIdx_step hx hdpos (s := 4) h4
          change (ia + 4) % 8 = ib at hs
          omega
      refine ⟨Coloring.mk col ?_⟩
      intro u v hadj
      rw [mulCayley_adj] at hadj
      rcases hadj.2 with hm | hm
      · exact hstep hm
      · exact (hstep hm).symm
  · let w4 := powChainWalk hx (S := S) (by simp [S]) 4 (by decide)
    have e_back : (mulCayley S).Adj (x ^ 4) (x ^ 0) := by
      rw [mulCayley_adj]
      refine ⟨pow_ne_of_lt_orderOf hx (by decide : 4 < 8) (by decide : 0 < 8) (by decide),
        Or.inl ?_⟩
      rw [pow_zero, mul_one, hx4_inv]
      simp [S]
    have hlen : (w4.append (.cons e_back .nil)).length = 5 := by
      rw [Walk.length_append, length_powChainWalk]
      rfl
    exact not_colorable_two_of_odd_loop (w4.append (.cons e_back .nil)) ⟨2, hlen⟩

private theorem chromaticNumber_mulCayley_of_orderOf_odd {G : Type u} [Group G] {x : G} {k : ℕ}
    (hk : 1 ≤ k) (hx : orderOf x = 2 * k + 1) :
    let S : Set G := {x, x⁻¹}
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).chromaticNumber = 3 := by
  intro S
  have hdpos : 0 < 2 * k + 1 := by omega
  have hxd : x ^ (2 * k + 1) = 1 := hx ▸ pow_orderOf_eq_one x
  have hnot1 : (1 : G) ∉ S := by
    simp only [S, mem_insert_iff, mem_singleton_iff]
    rintro (h | h)
    · exact pow_ne_of_lt_orderOf hx hdpos (by omega : 1 < 2 * k + 1) (by omega)
        (by simpa using h)
    · have hx1 : x = 1 := inv_eq_one.mp h.symm
      exact pow_ne_of_lt_orderOf hx (by omega : 1 < 2 * k + 1) hdpos (by omega)
        (by simpa using hx1)
  refine ⟨inv_pair_eq x, hnot1, ?_⟩
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · apply colorable_mulCayley_of_subgroup (Subgroup.zpowers x)
    · intro s hs
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with hs | hs <;> rw [hs]
      · exact Subgroup.mem_zpowers x
      · exact inv_mem (Subgroup.mem_zpowers x)
    · let colVal (i : ℕ) : ℕ := if i = 2 * k then 2 else i % 2
      let col (h : Subgroup.zpowers x) : Fin 3 :=
        ⟨colVal (zpowersIdx hdpos h : ℕ), by dsimp only [colVal]; split_ifs <;> omega⟩
      have hstep : ∀ {a b : Subgroup.zpowers x},
          (a : G)⁻¹ * (b : G) = x → col a ≠ col b := by
        intro a b hs
        have hidx := zpowersIdx_step hx hdpos (s := 1) (by simpa using hs)
        let ia := (zpowersIdx hdpos a : ℕ)
        let ib := (zpowersIdx hdpos b : ℕ)
        have hia : ia < 2 * k + 1 := (zpowersIdx hdpos a).2
        have hib : ib < 2 * k + 1 := (zpowersIdx hdpos b).2
        change (ia + 1) % (2 * k + 1) = ib at hidx
        intro hceq
        have hveq : colVal ia = colVal ib := congr_arg Fin.val hceq
        dsimp only [colVal] at hveq
        by_cases hlt : ia + 1 < 2 * k + 1
        · rw [Nat.mod_eq_of_lt hlt] at hidx
          split_ifs at hveq <;> omega
        · have hia_eq : ia = 2 * k := by omega
          have hib_eq : ib = 0 := by
            rw [hia_eq, Nat.mod_self] at hidx
            exact hidx.symm
          split_ifs at hveq <;> omega
      refine ⟨Coloring.mk col ?_⟩
      intro u v hadj
      rw [mulCayley_adj] at hadj
      have hsymm_step : ∀ {a b : Subgroup.zpowers x},
          (a : G)⁻¹ * (b : G) ∈ S → col a ≠ col b := by
        intro a b hm
        simp only [S, mem_insert_iff, mem_singleton_iff] at hm
        rcases hm with h1 | hinv
        · exact hstep h1
        · have hrev : (b : G)⁻¹ * (a : G) = x := by
            have := congr_arg Inv.inv hinv
            simpa [mul_inv_rev, inv_inv] using this
          exact (hstep hrev).symm
      rcases hadj.2 with hm | hm
      · exact hsymm_step hm
      · exact (hsymm_step hm).symm
  · let w2k := powChainWalk hx (S := S) (by simp [S]) (2 * k) (by omega)
    have e_back : (mulCayley S).Adj (x ^ (2 * k)) (x ^ 0) := by
      rw [mulCayley_adj]
      refine ⟨pow_ne_of_lt_orderOf hx (by omega : 2 * k < 2 * k + 1) hdpos (by omega),
        Or.inl ?_⟩
      have hinv : (x ^ (2 * k))⁻¹ = x := by
        apply inv_eq_of_mul_eq_one_left
        rw [← pow_succ']
        exact hxd
      rw [pow_zero, mul_one, hinv]
      simp [S]
    have hlen : (w2k.append (.cons e_back .nil)).length = 2 * k + 1 := by
      rw [Walk.length_append, length_powChainWalk]
      rfl
    exact not_colorable_two_of_odd_loop (w2k.append (.cons e_back .nil)) ⟨k, hlen⟩

/-- For any group `G` with `Monoid.exponent G ∉ {1, 2, 4}`, there exists a symmetric loopless
subset `S : Set G` (`S⁻¹ = S` and `(1 : G) ∉ S`) whose Cayley graph `mulCayley S` has chromatic
number `3`. -/
theorem exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem {G : Type u} [Group G]
    (hexp : Monoid.exponent G ∉ ({1, 2, 4} : Set ℕ)) :
    ∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).chromaticNumber = 3 := by
  rw [exponent_mem_one_two_four_iff_dvd_four, Monoid.exponent_dvd_iff_forall_pow_eq_one] at hexp
  push Not at hexp
  obtain ⟨y, hy4⟩ := hexp
  by_cases hfin : IsOfFinOrder y
  · have hmpos : 0 < orderOf y := orderOf_pos_iff.mpr hfin
    have hndvd : ¬ orderOf y ∣ 4 := fun hd ↦ hy4 (orderOf_dvd_iff_pow_eq_one.mp hd)
    rcases dvd_eight_or_odd_gt_one_of_pos_not_dvd_four (orderOf y) hmpos hndvd with
      h8 | ⟨k, hk, hkd⟩
    · have hx8 : orderOf (y ^ (orderOf y / 8)) = 8 := orderOf_pow_div hfin (by decide) h8
      exact ⟨_, chromaticNumber_mulCayley_of_orderOf_eq_eight hx8⟩
    · have hxodd : orderOf (y ^ (orderOf y / (2 * k + 1))) = 2 * k + 1 :=
        orderOf_pow_div hfin (by omega) hkd
      exact ⟨_, chromaticNumber_mulCayley_of_orderOf_odd hk hxodd⟩
  · exact ⟨_, chromaticNumber_mulCayley_of_not_isOfFinOrder hfin⟩

/-- For any group `G` with `Monoid.exponent G ∉ {1, 2, 4}`, there exists a symmetric subset
`S : Set G` (`S⁻¹ = S`) whose Cayley graph `mulCayley S` has chromatic number `3`. -/
theorem exists_three_chromatic_mulCayley_of_exponent_not_mem {G : Type u} [Group G]
    (hexp : Monoid.exponent G ∉ ({1, 2, 4} : Set ℕ)) :
    ∃ S : Set G, S⁻¹ = S ∧ (mulCayley S).chromaticNumber = 3 := by
  obtain ⟨S, hsymm, _, hchi⟩ :=
    exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem hexp
  exact ⟨S, hsymm, hchi⟩

/-- For any additive group `G` with `AddMonoid.exponent G ∉ {1, 2, 4}`, there exists a symmetric
loopless subset `S : Set G` (`S = -S` and `(0 : G) ∉ S`) whose Cayley graph `addCayley S` has
chromatic number `3`. -/
theorem exists_loopless_three_chromatic_addCayley_of_exponent_not_mem {G : Type u} [AddGroup G]
    (hexp : AddMonoid.exponent G ∉ ({1, 2, 4} : Set ℕ)) :
    ∃ S : Set G, S = -S ∧ (0 : G) ∉ S ∧ (addCayley S).chromaticNumber = 3 := by
  have hexp_mul : Monoid.exponent (Multiplicative G) ∉ ({1, 2, 4} : Set ℕ) := by
    rwa [Monoid.exponent_multiplicative]
  obtain ⟨Sm, hsymm, hnot1, hchi⟩ :=
    exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem hexp_mul
  let S : Set G := Multiplicative.toAdd '' Sm
  refine ⟨S, ?_, ?_, ?_⟩
  · ext g
    simp only [S, mem_neg, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x⁻¹, ?_, by simp⟩
      rw [← hsymm]
      exact inv_mem_inv.mpr hx
    · rintro ⟨x, hx, heq⟩
      refine ⟨x⁻¹, ?_, ?_⟩
      · rw [← hsymm]
        exact inv_mem_inv.mpr hx
      · rw [toAdd_inv, heq, neg_neg]
  · intro h0
    simp only [S, mem_image] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    have hx1 : x = 1 := Multiplicative.toAdd.injective hx0
    exact hnot1 (hx1 ▸ hx)
  · have himg : Multiplicative.ofAdd '' S = Sm := by
      ext x
      simp [S]
    rw [chromaticNumber_eq_of_iso (addCayleyIsoMulCayley S), himg]
    exact hchi

/-- For any additive group `G` with `AddMonoid.exponent G ∉ {1, 2, 4}`, there exists a symmetric
subset `S : Set G` (`S = -S`) whose Cayley graph `addCayley S` has chromatic number `3`. -/
theorem exists_three_chromatic_addCayley_of_exponent_not_mem {G : Type u} [AddGroup G]
    (hexp : AddMonoid.exponent G ∉ ({1, 2, 4} : Set ℕ)) :
    ∃ S : Set G, S = -S ∧ (addCayley S).chromaticNumber = 3 := by
  obtain ⟨S, hsymm, _, hchi⟩ :=
    exists_loopless_three_chromatic_addCayley_of_exponent_not_mem hexp
  exact ⟨S, hsymm, hchi⟩

private def evenOrderColVal (m i : ℕ) : ℕ :=
  if m % 3 ≠ 1 then i % 3
  else if i < 10 then
    if i % 5 = 4 then 2 else (i % 5) % 2
  else (i - 10) % 3

private theorem evenOrderColVal_lt_three (m i : ℕ) : evenOrderColVal m i < 3 := by
  dsimp only [evenOrderColVal]
  split_ifs <;> omega

private theorem evenOrderColVal_ne {m i j : ℕ} (hev : Even m) (hm6 : 6 ≤ m)
    (hi : i < m) (hj : j < m) (hstep : (i + 1) % m = j ∨ (i + 4) % m = j) :
    evenOrderColVal m i ≠ evenOrderColVal m j := by
  obtain ⟨r, rfl⟩ := hev
  intro hval
  dsimp only [evenOrderColVal] at hval
  rcases hstep with hs1 | hs4
  · by_cases hlt : i + 1 < r + r
    · rw [Nat.mod_eq_of_lt hlt] at hs1
      split_ifs at hval <;> omega
    · have hi_eq : i = r + r - 1 := by omega
      have hj_eq : j = 0 := by
        have hsum : i + 1 = r + r := by omega
        rw [hsum, Nat.mod_self] at hs1
        exact hs1.symm
      split_ifs at hval <;> omega
  · by_cases hlt : i + 4 < r + r
    · rw [Nat.mod_eq_of_lt hlt] at hs4
      split_ifs at hval <;> omega
    · have hs4' : i + 4 - (r + r) = j := by
        have hm := Nat.mod_eq_sub_mod (by omega : r + r ≤ i + 4)
        rw [Nat.mod_eq_of_lt (by omega : i + 4 - (r + r) < r + r)] at hm
        omega
      split_ifs at hval <;> omega

private theorem colorable_three_zpowers_pair_one_four_of_even_orderOf {G : Type u} [Group G]
    {y : G} (hev : Even (orderOf y)) (hm6 : 6 ≤ orderOf y) :
    let S : Set G := {y, y⁻¹, y ^ 4, (y ^ 4)⁻¹}
    (mulCayley {h : Subgroup.zpowers y | (h : G) ∈ S}).Colorable 3 := by
  intro S
  let m := orderOf y
  have hmpos : 0 < m := by omega
  let col (h : Subgroup.zpowers y) : Fin 3 :=
    ⟨evenOrderColVal m (zpowersIdx hmpos h : ℕ), evenOrderColVal_lt_three m _⟩
  have hfwd : ∀ {a b : Subgroup.zpowers y},
      (a : G)⁻¹ * (b : G) = y ∨ (a : G)⁻¹ * (b : G) = y ^ 4 → col a ≠ col b := by
    intro a b hst hceq
    have hv := congr_arg Fin.val hceq
    rcases hst with h1 | h4
    · have hs := zpowersIdx_step (rfl : orderOf y = m) hmpos (s := 1) (by simpa using h1)
      exact evenOrderColVal_ne hev hm6 (zpowersIdx hmpos a).2 (zpowersIdx hmpos b).2
        (Or.inl hs) hv
    · have hs := zpowersIdx_step (rfl : orderOf y = m) hmpos (s := 4) h4
      exact evenOrderColVal_ne hev hm6 (zpowersIdx hmpos a).2 (zpowersIdx hmpos b).2
        (Or.inr hs) hv
  have hmem_col : ∀ {a b : Subgroup.zpowers y},
      (a : G)⁻¹ * (b : G) ∈ S → col a ≠ col b := by
    intro a b hm
    simp only [S, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h1 | h1i | h4 | h4i
    · exact hfwd (Or.inl h1)
    · have hrev : (b : G)⁻¹ * (a : G) = y := by
        have := congr_arg Inv.inv h1i
        simpa [mul_inv_rev, inv_inv] using this
      exact (hfwd (Or.inl hrev)).symm
    · exact hfwd (Or.inr h4)
    · have hrev : (b : G)⁻¹ * (a : G) = y ^ 4 := by
        have := congr_arg Inv.inv h4i
        simpa [mul_inv_rev, inv_inv] using this
      exact (hfwd (Or.inr hrev)).symm
  refine ⟨Coloring.mk col ?_⟩
  intro u v hadj
  rw [mulCayley_adj] at hadj
  rcases hadj.2 with hm | hm
  · exact hmem_col hm
  · exact (hmem_col hm).symm

/-- If `y : G` has even finite order `m ≥ 6`, then the circulant Cayley graph on
`Subgroup.zpowers y` generated by `{y, y⁻¹, y⁴, (y⁴)⁻¹}` has chromatic number `3`. -/
theorem chromaticNumber_mulCayley_zpowers_pair_one_four_of_even_orderOf {G : Type u} [Group G]
    {y : G} (hev : Even (orderOf y)) (hm6 : 6 ≤ orderOf y) :
    (mulCayley {h : Subgroup.zpowers y |
      (h : G) ∈ ({y, y⁻¹, y ^ 4, (y ^ 4)⁻¹} : Set G)}).chromaticNumber = 3 := by
  let S : Set G := {y, y⁻¹, y ^ 4, (y ^ 4)⁻¹}
  let SH : Set (Subgroup.zpowers y) := {h | (h : G) ∈ S}
  let yh : Subgroup.zpowers y := ⟨y, Subgroup.mem_zpowers y⟩
  have hyh_ord : orderOf yh = orderOf y := Subgroup.orderOf_mk y (Subgroup.mem_zpowers y)
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨colorable_three_zpowers_pair_one_four_of_even_orderOf hev hm6, ?_⟩
  have hyh_mem : yh ∈ SH := by simp [SH, S, yh]
  let w4 := powChainWalk hyh_ord (S := SH) hyh_mem 4 (by omega)
  have e_back : (mulCayley SH).Adj (yh ^ 4) (yh ^ 0) := by
    rw [mulCayley_adj]
    refine ⟨pow_ne_of_lt_orderOf hyh_ord (by omega : 4 < orderOf y) (by omega : 0 < orderOf y)
      (by omega), Or.inl ?_⟩
    change ((yh ^ 4 : Subgroup.zpowers y)⁻¹ * (yh ^ 0 : Subgroup.zpowers y) :
      Subgroup.zpowers y).1 ∈ S
    simp [S, yh]
  have hlen : (w4.append (.cons e_back .nil)).length = 5 := by
    rw [Walk.length_append, length_powChainWalk]
    rfl
  exact not_colorable_two_of_odd_loop (w4.append (.cons e_back .nil)) ⟨2, hlen⟩

/-- If `y : G` has even finite order `m ≥ 6`, then `S = {y, y⁻¹, y⁴, (y⁴)⁻¹}` is symmetric and
loopless, and `Cay(G, S)` has chromatic number `3`. -/
theorem chromaticNumber_mulCayley_pair_one_four_of_even_orderOf {G : Type u} [Group G]
    {y : G} (hev : Even (orderOf y)) (hm6 : 6 ≤ orderOf y) :
    let S : Set G := {y, y⁻¹, y ^ 4, (y ^ 4)⁻¹}
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).chromaticNumber = 3 := by
  intro S
  have hnot1 : (1 : G) ∉ S := by
    simp only [S, mem_insert_iff, mem_singleton_iff]
    rintro (h | h | h | h)
    · exact pow_ne_of_lt_orderOf rfl (by omega : 0 < orderOf y) (by omega : 1 < orderOf y)
        (by omega) (by simpa using h)
    · have hy1 : y = 1 := inv_eq_one.mp h.symm
      exact pow_ne_of_lt_orderOf rfl (by omega : 1 < orderOf y) (by omega : 0 < orderOf y)
        (by omega) (by simpa using hy1)
    · exact pow_ne_of_lt_orderOf rfl (by omega : 0 < orderOf y) (by omega : 4 < orderOf y)
        (by omega) (by simpa using h)
    · have hy4 : y ^ 4 = 1 := inv_eq_one.mp h.symm
      exact pow_ne_of_lt_orderOf rfl (by omega : 4 < orderOf y) (by omega : 0 < orderOf y)
        (by omega) (by simpa using hy4)
  refine ⟨inv_quad_eq y (y ^ 4), hnot1, ?_⟩
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · apply colorable_mulCayley_of_subgroup (Subgroup.zpowers y)
    · intro s hs
      simp only [S, mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with hs | hs | hs | hs <;> rw [hs]
      · exact Subgroup.mem_zpowers y
      · exact inv_mem (Subgroup.mem_zpowers y)
      · exact pow_mem (Subgroup.mem_zpowers y) 4
      · exact inv_mem (pow_mem (Subgroup.mem_zpowers y) 4)
    · exact colorable_three_zpowers_pair_one_four_of_even_orderOf hev hm6
  · let w4 := powChainWalk (rfl : orderOf y = orderOf y) (S := S) (by simp [S]) 4 (by omega)
    have e_back : (mulCayley S).Adj (y ^ 4) (y ^ 0) := by
      rw [mulCayley_adj]
      refine ⟨pow_ne_of_lt_orderOf rfl (by omega : 4 < orderOf y) (by omega : 0 < orderOf y)
        (by omega), Or.inl ?_⟩
      simp [S]
    have hlen : (w4.append (.cons e_back .nil)).length = 5 := by
      rw [Walk.length_append, length_powChainWalk]
      rfl
    exact not_colorable_two_of_odd_loop (w4.append (.cons e_back .nil)) ⟨2, hlen⟩

/-- Additive counterpart of `chromaticNumber_mulCayley_pair_one_four_of_even_orderOf`: if `y : G`
has even additive order `m ≥ 6`, then `S = {y, -y, 4 • y, -(4 • y)}` is symmetric and loopless, and
`addCayley S` has chromatic number `3`. -/
theorem chromaticNumber_addCayley_pair_one_four_of_even_addOrderOf {G : Type u} [AddGroup G]
    {y : G} (hev : Even (addOrderOf y)) (hm6 : 6 ≤ addOrderOf y) :
    let S : Set G := {y, -y, 4 • y, -(4 • y)}
    S = -S ∧ (0 : G) ∉ S ∧ (addCayley S).chromaticNumber = 3 := by
  intro S
  let ym : Multiplicative G := Multiplicative.ofAdd y
  have hord : orderOf ym = addOrderOf y := orderOf_ofAdd_eq_addOrderOf y
  have hm_res := chromaticNumber_mulCayley_pair_one_four_of_even_orderOf
    (y := ym) (hord.symm ▸ hev) (hord.symm ▸ hm6)
  have himg : Multiplicative.ofAdd '' S = {ym, ym⁻¹, ym ^ 4, (ym ^ 4)⁻¹} := by
    ext z
    simp only [S, mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ofAdd_neg y))
      · exact Or.inr (Or.inr (Or.inl (ofAdd_nsmul 4 y)))
      · exact Or.inr (Or.inr (Or.inr
          ((ofAdd_neg (4 • y)).trans (congr_arg Inv.inv (ofAdd_nsmul 4 y)))))
    · rintro (hz | hz | hz | hz) <;> rw [hz]
      · exact ⟨y, Or.inl rfl, rfl⟩
      · exact ⟨-y, Or.inr (Or.inl rfl), ofAdd_neg y⟩
      · exact ⟨4 • y, Or.inr (Or.inr (Or.inl rfl)), ofAdd_nsmul 4 y⟩
      · exact ⟨-(4 • y), Or.inr (Or.inr (Or.inr rfl)),
          (ofAdd_neg (4 • y)).trans (congr_arg Inv.inv (ofAdd_nsmul 4 y))⟩
  refine ⟨(neg_quad_eq y (4 • y)).symm, ?_, ?_⟩
  · intro h0
    have h1 : (1 : Multiplicative G) ∈ Multiplicative.ofAdd '' S := ⟨0, h0, rfl⟩
    rw [himg] at h1
    exact hm_res.2.1 h1
  · rw [chromaticNumber_eq_of_iso (addCayleyIsoMulCayley S), himg]
    exact hm_res.2.2

end Papers.arxiv_2410_11028
