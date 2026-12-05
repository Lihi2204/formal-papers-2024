module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Spherically
   orderable groups", arXiv:2407.13600, https://arxiv.org/abs/2407.13600. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2407_13600.CriterionAndSpectrum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spherical Spectra of Finite Groups and Cyclic Groups $\mathbb{Z}_m$

This module formalizes all results in `arXiv:2407.13600` concerning finite groups, torsion
obstructions, element-order obstructions, and the spherical spectra
$\mathrm{Sp}_{\mathrm{so}}(\mathbb{Z}_m)$ of finite cyclic groups:
- Finite-group spectrum lower bound `{n | Nat.card G < n} ⊆ sphericalSpectrum G` and almost total
  spherical orderability of every finite group (`Remark \label{rem_spher1}`,
  `Proposition \label{pr_sp_fin}`).
- Characterization of finite $2$-spherically orderable groups as trivial (`Nat.card G = 1`) and
  torsion-freeness of $2$-spherically orderable groups (`Proposition \label{pr_lo}`,
  `Corollary \label{cor_lo1}`).
- Even element-order obstruction `Even (orderOf g) → orderOf g ∉ sphericalSpectrum G` and odd-only
  spectrum bound for groups realizing all even element orders (`Remark \label{rem_Z_m}`,
  `Proposition \label{pr_so_sp1}`).
- Repaired analysis of `Proposition \label{pr_so1}` and `Theorem \label{th_Z_m}` on $\mathbb{Z}_m$:
  1. Every odd `n ≥ 3` belongs to `addSphericalSpectrum (ZMod m)` (`1 ≤ m`) via the canonical
     `<`-coordinated `linearSphericalOrder`.
  2. Two general infinite families of obstructions for even `n ≥ 2`:
     - **Coset-parity ($2$-adic) obstruction**: if `n = q * k` with `2 ≤ k`, `Even k`, `Odd q`,
       `k ∣ m`, and `n ≤ m`, then `n ∉ addSphericalSpectrum (ZMod m)` (e.g. `6 ∉ Sp_so(ℤ_8)`).
     - **Hyperplane `(nso3)` obstruction**: for odd `d ≥ 3`,
       `d - 1 ∉ addSphericalSpectrum (ZMod d)`,
       and hence `(n + 1) ∣ m → Even n → n ∉ addSphericalSpectrum (ZMod m)` (e.g. `4 ∉ Sp_so(ℤ_5)`).
  3. Non-`<`-coordinated even-$n$ positive constructions (`4 ∈ addSphericalSpectrum (ZMod 6)` and
     `4 ∈ addSphericalSpectrum (ZMod 7)`), yielding exact closed-form spherical spectra for
     `ZMod m` (`1 ≤ m ≤ 8`) and for all $2$-power cyclic groups `ZMod (2 ^ k)` (`1 ≤ k`).

## Main declarations

- `Papers.arxiv_2407_13600.sphericalSpectrum_superset_gt_card`,
  `Papers.arxiv_2407_13600.isAlmostTotallySphericallyOrderable_of_finite`.
- `Papers.arxiv_2407_13600.isMulTorsionFree_of_mem_sphericalSpectrum_two`,
  `Papers.arxiv_2407_13600.not_mem_sphericalSpectrum_two_of_isOfFinOrder`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_two_iff_card_eq_one_of_finite`.
- `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_self_of_even`,
  `Papers.arxiv_2407_13600.not_mem_sphericalSpectrum_orderOf_of_even`,
  `Papers.arxiv_2407_13600.odd_of_mem_sphericalSpectrum_of_forall_even_order`.
- `Papers.arxiv_2407_13600.mem_addSphericalSpectrum_zmod_of_odd`,
  `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_zmod_of_odd_mul_even_dvd`,
  `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_pred_zmod_of_odd`,
  `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_zmod_of_even_of_succ_dvd`.
- `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod_subset_and_superset`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod_pow_two`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod2`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod3`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod4`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod5`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod6`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod7`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod8`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.13600`, Section 2,
lines 369–490).

## Formalization notes

See `Papers/arxiv_2407_13600/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13600

/-! ### Finite groups (`Remark \label{rem_spher1}` and `Proposition \label{pr_sp_fin}`) -/

private lemma val_finRotate {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hilast : i = Fin.last m
  · subst hilast
    rw [finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]
  · have hi_lt : i.val < m := by
      have hne : i.val ≠ m := fun h ↦ hilast (Fin.ext h)
      have := i.isLt
      omega
    rw [coe_finRotate_of_ne_last hilast, Nat.mod_eq_of_lt (by omega)]

private lemma val_add_one_of_lt_pred {n : ℕ} [NeZero n] (i : Fin n) (h : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlt : i < Fin.last m := Fin.mk_lt_mk.mpr (by omega)
  exact Fin.val_add_one_of_lt hlt

/-- When `X` is finite with `Nat.card X < n` (`2 ≤ n`), no $n$-tuple in `X` is injective, so
`repeatedTupleRelation X n` is an $n$-spherical order (`Remark \label{rem_spher1}`). -/
theorem isSphericalOrder_repeatedTupleRelation_of_card_lt {X : Type*} [Finite X] {n : ℕ}
    (hn : 2 ≤ n) (hcard : Nat.card X < n) :
    IsSphericalOrder hn (repeatedTupleRelation X n) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hninj : ∀ x : Fin n → X, ¬ Function.Injective x := fun x hx ↦ by
    have hle : Fintype.card (Fin n) ≤ Fintype.card X := Fintype.card_le_of_injective x hx
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
    omega
  exact
    { perm_even := fun _ _ x _ ↦ hninj _
      swap_iff_not_injective := fun _ x ↦ ⟨fun _ ↦ hninj x, fun h ↦ ⟨h, hninj _⟩⟩
      exists_update := fun _ _ _ ↦ ⟨⟨0, by omega⟩, hninj _⟩
      mem_or_swap := fun _ x ↦ Or.inl (hninj x) }

/-- When `G` is a finite group with `Nat.card G < n` (`2 ≤ n`), `repeatedTupleRelation G n` is a
bi-invariant $n$-spherical order on `G` (`Remark \label{rem_spher1}`, `main.tex:369–375`). -/
@[to_additive isAddBiInvariantSphericalOrder_repeatedTupleRelation_of_card_lt
  /-- Additive form of `isBiInvariantSphericalOrder_repeatedTupleRelation_of_card_lt`. -/]
theorem isBiInvariantSphericalOrder_repeatedTupleRelation_of_card_lt {G : Type*} [Group G]
    [Finite G] {n : ℕ} (hn : 2 ≤ n) (hcard : Nat.card G < n) :
    IsBiInvariantSphericalOrder hn (repeatedTupleRelation G n) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hord := isSphericalOrder_repeatedTupleRelation_of_card_lt (X := G) hn hcard
  refine ⟨hord, fun x y _ ↦ ?_, fun x y _ ↦ ?_⟩ <;>
    exact fun hinj ↦ by
      have hle : Fintype.card (Fin n) ≤ Fintype.card G := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
      omega

/-- **`Proposition \label{pr_sp_fin}` (`main.tex:379–383`, spectrum containment)**:
for any finite group `G`, `{n : ℕ | Nat.card G < n} ⊆ sphericalSpectrum G`. -/
@[to_additive addSphericalSpectrum_superset_gt_card
  /-- Additive form of `sphericalSpectrum_superset_gt_card`. -/]
theorem sphericalSpectrum_superset_gt_card (G : Type*) [Group G] [Finite G] :
    {n : ℕ | Nat.card G < n} ⊆ sphericalSpectrum G := by
  intro n hn
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hn2 : 2 ≤ n := by dsimp at hn; omega
  exact ⟨hn2, repeatedTupleRelation G n,
    isBiInvariantSphericalOrder_repeatedTupleRelation_of_card_lt hn2 hn⟩

/-- **`Proposition \label{pr_sp_fin}` (`main.tex:381–382`, almost total orderability)**:
every finite group is almost totally spherically orderable. -/
@[to_additive isAddAlmostTotallySphericallyOrderable_of_finite
  /-- Every finite additive group is almost totally spherically orderable. -/]
theorem isAlmostTotallySphericallyOrderable_of_finite (G : Type*) [Group G] [Finite G] :
    IsAlmostTotallySphericallyOrderable G := by
  rw [isAlmostTotallySphericallyOrderable_iff]
  refine (Finset.finite_toSet (Finset.range (Nat.card G + 1))).subset fun n hn ↦ ?_
  simp only [Set.mem_compl_iff] at hn
  have hle : n ≤ Nat.card G := not_lt.mp fun hgt ↦ hn (sphericalSpectrum_superset_gt_card G hgt)
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))

/-! ### Finite $2$-spherical orderability and torsion-freeness (`Proposition \label{pr_lo}` and
`Corollary \label{cor_lo1}`) -/

/-- **`Corollary \label{cor_lo1}` (`main.tex:407–411`, torsion-free form)**:
every $2$-spherically orderable group is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_of_mem_sphericalSpectrum_two {G : Type*} [Group G]
    (h2 : 2 ∈ sphericalSpectrum G) : IsMulTorsionFree G :=
  ((mem_sphericalSpectrum_two_iff_isBiOrderable G).mp h2).isLeftOrderable.isMulTorsionFree

/-- Every $2$-spherically orderable additive group is torsion-free (`IsAddTorsionFree`). -/
theorem isAddTorsionFree_of_mem_addSphericalSpectrum_two {G : Type*} [AddGroup G]
    (h2 : 2 ∈ addSphericalSpectrum G) : IsAddTorsionFree G := by
  rw [addSphericalSpectrum_eq] at h2
  have _ : IsMulTorsionFree (Multiplicative G) :=
    isMulTorsionFree_of_mem_sphericalSpectrum_two h2
  exact ⟨eq_of_pow_eq_pow_of_commute (M := Multiplicative G)⟩

/-- **`Corollary \label{cor_lo1}` (`main.tex:407–411`, element-order form)**:
if `G` contains a non-identity element `g ≠ 1` of finite order (`IsOfFinOrder g`), then
`2 ∉ sphericalSpectrum G`. -/
theorem not_mem_sphericalSpectrum_two_of_isOfFinOrder {G : Type*} [Group G] {g : G}
    (hg1 : g ≠ 1) (hfin : IsOfFinOrder g) : 2 ∉ sphericalSpectrum G := by
  intro h2
  have _ : IsMulTorsionFree G := isMulTorsionFree_of_mem_sphericalSpectrum_two h2
  have hpos : 0 < orderOf g := orderOf_pos_iff.mpr hfin
  have hpow : g ^ orderOf g = (1 : G) ^ orderOf g := by rw [pow_orderOf_eq_one, one_pow]
  exact hg1 (eq_of_pow_eq_pow_of_commute hpos.ne' (Commute.one_right g) hpow)

/-- If an additive group `G` contains `g ≠ 0` with `IsOfFinAddOrder g`, then
`2 ∉ addSphericalSpectrum G`. -/
theorem not_mem_addSphericalSpectrum_two_of_isOfFinAddOrder {G : Type*} [AddGroup G] {g : G}
    (hg0 : g ≠ 0) (hfin : IsOfFinAddOrder g) : 2 ∉ addSphericalSpectrum G := by
  rw [addSphericalSpectrum_eq]
  refine not_mem_sphericalSpectrum_two_of_isOfFinOrder (g := Multiplicative.ofAdd g) ?_
    (isOfFinOrder_ofAdd_iff.mpr hfin)
  intro h
  exact hg0 (Multiplicative.ofAdd.injective h)

/-- **`Proposition \label{pr_lo}` (`main.tex:388–390`)**:
a finite group `G` is $2$-spherically orderable if and only if `Nat.card G = 1`. -/
theorem mem_sphericalSpectrum_two_iff_card_eq_one_of_finite (G : Type*) [Group G] [Finite G] :
    2 ∈ sphericalSpectrum G ↔ Nat.card G = 1 := by
  refine ⟨fun h2 ↦ ?_, fun h1 ↦ sphericalSpectrum_superset_gt_card G (by dsimp; omega)⟩
  by_contra hne1
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hgt1 : 1 < Nat.card G := by omega
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  exact not_mem_sphericalSpectrum_two_of_isOfFinOrder hg1 (isOfFinOrder_of_finite g) h2

/-- A finite additive group `G` is $2$-spherically orderable if and only if `Nat.card G = 1`. -/
theorem mem_addSphericalSpectrum_two_iff_card_eq_one_of_finite (G : Type*) [AddGroup G]
    [Finite G] : 2 ∈ addSphericalSpectrum G ↔ Nat.card G = 1 := by
  rw [addSphericalSpectrum_eq, mem_sphericalSpectrum_two_iff_card_eq_one_of_finite]
  have hcard : Nat.card (Multiplicative G) = Nat.card G := Nat.card_congr Multiplicative.toAdd
  rw [hcard]

/-- A trivial (`Subsingleton`) group is totally spherically orderable (`Nat.card G = 1`). -/
theorem isTotallySphericallyOrderable_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsTotallySphericallyOrderable G := by
  rw [← mem_sphericalSpectrum_two_iff_isTotallySphericallyOrderable,
    mem_sphericalSpectrum_two_iff_card_eq_one_of_finite]
  exact Nat.card_unique

/-- A trivial (`Subsingleton`) additive group is totally spherically orderable. -/
theorem isAddTotallySphericallyOrderable_of_subsingleton (G : Type*) [AddGroup G]
    [Subsingleton G] : IsAddTotallySphericallyOrderable G := by
  rw [isAddTotallySphericallyOrderable_iff, addSphericalSpectrum_eq,
    ← isTotallySphericallyOrderable_iff]
  exact isTotallySphericallyOrderable_of_subsingleton (Multiplicative G)

/-! ### Coset-parity ($2$-adic) and even element-order obstructions
(`Remark \label{rem_Z_m}` and `Proposition \label{pr_so_sp1}`) -/

/-- **General Coset-Parity Obstruction on $\mathbb{Z}_m$**:
if `n = q * k` with `2 ≤ k`, `Even k`, `Odd q`, `k ∣ m`, and `q * k ≤ m`, then
`n ∉ addSphericalSpectrum (ZMod m)`. Taking `q = 1` recovers `m ∉ addSphericalSpectrum (ZMod m)`
for all even `m ≥ 2`, while `(q, k, m) = (3, 2, 8)` gives `6 ∉ addSphericalSpectrum (ZMod 8)`. -/
theorem not_mem_addSphericalSpectrum_zmod_of_odd_mul_even_dvd {m q k : ℕ}
    (hk2 : 2 ≤ k) (hkeven : Even k) (hqodd : Odd q) (hdvd : k ∣ m) (hle : q * k ≤ m) :
    q * k ∉ addSphericalSpectrum (ZMod m) := by
  have hq_pos : 1 ≤ q := by obtain ⟨r, rfl⟩ := hqodd; omega
  have hn2 : 2 ≤ q * k := by nlinarith
  have hm_pos : 1 ≤ m := by omega
  have _ : NeZero m := ⟨by omega⟩
  have _ : NeZero k := ⟨by omega⟩
  let d : ℕ := m / k
  have hkd : k * d = m := Nat.mul_div_cancel' hdvd
  have hqd : q ≤ d := by
    have : q * k ≤ d * k := by linarith [mul_comm k d]
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hd_pos : 0 < d := by omega
  let e : Fin q × Fin k ≃ Fin (q * k) := finProdFinEquiv
  let x : Fin (q * k) → ZMod m := fun idx ↦
    (((e.symm idx).1.val + (e.symm idx).2.val * d : ℕ) : ZMod m)
  have hx_lt : ∀ p : Fin q × Fin k, p.1.val + p.2.val * d < m := by
    intro ⟨r, s⟩
    dsimp only
    have hr : r.val < d := lt_of_lt_of_le r.isLt hqd
    have hs : s.val ≤ k - 1 := by omega
    have hmul : s.val * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hs
    have hsum : d + (k - 1) * d = m := by
      calc d + (k - 1) * d = (1 + (k - 1)) * d := by ring
        _ = k * d := by congr 1; omega
        _ = m := hkd
    omega
  have hx_inj : Function.Injective x := by
    intro u v huv
    set p₁ := e.symm u
    set p₂ := e.symm v
    have hval := congrArg ZMod.val huv
    dsimp only [x] at hval
    rw [ZMod.val_natCast_of_lt (hx_lt p₁), ZMod.val_natCast_of_lt (hx_lt p₂)] at hval
    have hr1 : p₁.1.val < d := lt_of_lt_of_le p₁.1.isLt hqd
    have hr2 : p₂.1.val < d := lt_of_lt_of_le p₂.1.isLt hqd
    have hmod := congrArg (· % d) hval
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
    have hdiv := congrArg (· / d) hval
    rw [Nat.add_mul_div_right _ _ hd_pos, Nat.add_mul_div_right _ _ hd_pos,
      Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, zero_add, zero_add] at hdiv
    have hp : p₁ = p₂ := Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
    exact e.symm.injective hp
  let τ : Equiv.Perm (Fin (q * k)) :=
    e.permCongr (Equiv.prodCongrRight fun _ : Fin q ↦ finRotate k)
  have hstab : (fun idx ↦ x idx + ((d : ℕ) : ZMod m)) = x ∘ τ := by
    ext idx
    obtain ⟨⟨r, s⟩, rfl⟩ := e.surjective idx
    simp only [Function.comp_apply, τ, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.prodCongrRight_apply, x]
    rw [val_finRotate (by omega) s]
    by_cases hslast : s.val + 1 = k
    · have hs_eq : s.val = k - 1 := by omega
      rw [hslast, Nat.mod_self, hs_eq, zero_mul, add_zero]
      have hcast : ((r.val + (k - 1) * d : ℕ) : ZMod m) + ((d : ℕ) : ZMod m) =
          ((r.val : ℕ) : ZMod m) + (((k - 1) * d + d : ℕ) : ZMod m) := by
        push_cast; ring
      have hkd' : (k - 1) * d + d = m := by
        calc (k - 1) * d + d = ((k - 1) + 1) * d := by ring
          _ = k * d := by congr 1; omega
          _ = m := hkd
      rw [hcast, hkd', ZMod.natCast_self, add_zero]
    · have hs_lt : s.val + 1 < k := by have := s.isLt; omega
      rw [Nat.mod_eq_of_lt hs_lt]
      push_cast
      ring
  have hsign_τ : Equiv.Perm.sign τ = -1 := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sign_finRotate]
    have hk_odd : Odd (k - 1) := by
      obtain ⟨c, hc⟩ := hkeven
      exact ⟨c - 1, by omega⟩
    rw [hk_odd.neg_one_pow, hqodd.neg_one_pow]
  rw [addSphericalSpectrum_eq, mem_sphericalSpectrum_iff, isNSphericallyOrderable_iff]
  rintro ⟨hn', K, hK⟩
  let xM : Fin (q * k) → Multiplicative (ZMod m) := fun idx ↦ Multiplicative.ofAdd (x idx)
  have hxM_inj : Function.Injective xM := Multiplicative.ofAdd.injective.comp hx_inj
  have hstabM : (fun idx ↦ xM idx * Multiplicative.ofAdd ((d : ℕ) : ZMod m)) = xM ∘ τ := by
    ext idx
    simp only [xM, Function.comp_apply, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (congrFun hstab idx)
  have hsign1 := hK.sign_eq_one_of_stabilizer hxM_inj (Or.inl hstabM)
  rw [hsign_τ] at hsign1
  exact absurd hsign1 (by decide)

/-- **`Remark \label{rem_Z_m}` (`main.tex:420–427`, even $m$ case)**:
for every even `m ≥ 2`, `m ∉ addSphericalSpectrum (ZMod m)`. -/
theorem not_mem_addSphericalSpectrum_self_of_even {m : ℕ} (hm2 : 2 ≤ m) (hmeven : Even m) :
    m ∉ addSphericalSpectrum (ZMod m) := by
  simpa only [one_mul] using
    not_mem_addSphericalSpectrum_zmod_of_odd_mul_even_dvd hm2 hmeven odd_one dvd_rfl
      (by simp)

/-- Every even `n ≥ 2` admits a decomposition `n = q * 2 ^ r` with `1 ≤ r` and `Odd q`. -/
private lemma exists_odd_mul_pow_two_of_even {n : ℕ} (hn2 : 2 ≤ n) (hneven : Even n) :
    ∃ r q : ℕ, 1 ≤ r ∧ Odd q ∧ n = q * 2 ^ r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := hneven
    have hm1 : 1 ≤ m := by omega
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hm2 : 2 ≤ m := by
        obtain ⟨c, rfl⟩ := hm_ev; omega
      obtain ⟨r, q, hr, hq, hmq⟩ := ih m (by omega) hm2 hm_ev
      exact ⟨r + 1, q, by omega, hq, by rw [pow_succ]; linarith⟩
    · exact ⟨1, m, le_rfl, hm_odd, by ring⟩

/-- **$2$-Adic Power Form of the Coset-Parity Obstruction**:
if `2 ≤ n ≤ m`, `Even n`, and `2 ^ r ∣ m` where `n = q * 2 ^ r` with `Odd q` and `1 ≤ r`, then
`n ∉ addSphericalSpectrum (ZMod m)`. -/
theorem not_mem_addSphericalSpectrum_zmod_of_pow_two_dvd {m n r q : ℕ}
    (hr1 : 1 ≤ r) (hqodd : Odd q) (hn_eq : n = q * 2 ^ r) (hle : n ≤ m) (hdvd : 2 ^ r ∣ m) :
    n ∉ addSphericalSpectrum (ZMod m) := by
  subst hn_eq
  have hk2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
    simpa using this
  have hkeven : Even (2 ^ r) := ⟨2 ^ (r - 1), by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_succ']
    ring⟩
  exact not_mem_addSphericalSpectrum_zmod_of_odd_mul_even_dvd hk2 hkeven hqodd hdvd hle

/-- **`Proposition \label{pr_so_sp1}` (`main.tex:450–453`)**:
for any group `G` and any element `g : G`, if `orderOf g` is even, then
`orderOf g ∉ sphericalSpectrum G`. -/
theorem not_mem_sphericalSpectrum_orderOf_of_even {G : Type*} [Group G] (g : G)
    (heven : Even (orderOf g)) : orderOf g ∉ sphericalSpectrum G := by
  by_cases h0 : orderOf g = 0
  · rw [h0]
    intro hmem
    have := two_le_of_mem_sphericalSpectrum hmem
    omega
  · have hm2 : 2 ≤ orderOf g := by
      obtain ⟨c, hc⟩ := heven; omega
    set m := orderOf g
    have _ : NeZero m := ⟨h0⟩
    let f : Multiplicative (ZMod m) →* G :=
      { toFun := fun x ↦ g ^ (Multiplicative.toAdd x).val
        map_one' := by change g ^ (0 : ZMod m).val = 1; simp
        map_mul' := fun x y ↦ by
          change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
            g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
          rw [ZMod.val_add, pow_mod_orderOf, pow_add] }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD m] :=
        pow_eq_pow_iff_modEq.mp hxy
      have hval_eq : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val :=
        hmod.eq_of_lt_of_lt (Multiplicative.toAdd x).val_lt (Multiplicative.toAdd y).val_lt
      exact Multiplicative.toAdd.injective (ZMod.val_injective m hval_eq)
    intro hmem
    have hmem_zmod : m ∈ addSphericalSpectrum (ZMod m) := by
      rw [addSphericalSpectrum_eq]
      exact sphericalSpectrum_antitone_of_injective f hf_inj hmem
    exact not_mem_addSphericalSpectrum_self_of_even hm2 heven hmem_zmod

/-- For any additive group `G` and `g : G`, if `addOrderOf g` is even, then
`addOrderOf g ∉ addSphericalSpectrum G`. -/
theorem not_mem_addSphericalSpectrum_addOrderOf_of_even {G : Type*} [AddGroup G] (g : G)
    (heven : Even (addOrderOf g)) : addOrderOf g ∉ addSphericalSpectrum G := by
  rw [addSphericalSpectrum_eq, ← orderOf_ofAdd_eq_addOrderOf]
  rw [← orderOf_ofAdd_eq_addOrderOf] at heven
  exact not_mem_sphericalSpectrum_orderOf_of_even (Multiplicative.ofAdd g) heven

/-- **`Remark \label{rem_Z_m}` (`main.tex:435–438`)**:
if for every even `m ≥ 2`, `G` contains an element of order `m` (equivalently a cyclic subgroup of
order `m`), then `sphericalSpectrum G` is contained in `{n : ℕ | Odd n}`. -/
theorem odd_of_mem_sphericalSpectrum_of_forall_even_order {G : Type*} [Group G]
    (hall : ∀ m : ℕ, 2 ≤ m → Even m → ∃ g : G, orderOf g = m) :
    sphericalSpectrum G ⊆ {n : ℕ | Odd n} := by
  intro n hn
  have hn2 : 2 ≤ n := two_le_of_mem_sphericalSpectrum hn
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨g, hg⟩ := hall n hn2 hev
    rw [← hg] at hn hev
    exact False.elim (not_mem_sphericalSpectrum_orderOf_of_even g hev hn)
  · exact hodd

/-! ### Positive odd-$n$ orderability of $\mathbb{Z}_m$ (`Remark \label{rem_Z_m}` and repaired
`Proposition \label{pr_so1}`) -/

/-- Canonical linear order on `ZMod m` (`1 ≤ m`) lifted from `ZMod.val : ZMod m → ℕ`
(`0 < 1 < ... < m - 1`). -/
@[instance_reducible]
def zmodValLinearOrder (m : ℕ) [NeZero m] : LinearOrder (ZMod m) :=
  LinearOrder.lift' ZMod.val (ZMod.val_injective m)

/-- For every odd `n ≥ 3` and every `m ≥ 1`, Sudoplatov's `<`-coordinated `linearSphericalOrder`
on `(ZMod m, zmodValLinearOrder m)` is a bi-invariant $n$-spherical order. -/
theorem isAddBiInvariantSphericalOrder_linearSphericalOrder_zmod_of_odd {m n : ℕ} [NeZero m]
    (hn3 : 3 ≤ n) (hodd : Odd n) :
    @IsAddBiInvariantSphericalOrder (ZMod m) _ n (by omega)
      (@linearSphericalOrder n (ZMod m) (zmodValLinearOrder m)) := by
  let _ : LinearOrder (ZMod m) := zmodValLinearOrder m
  have hlt_iff : ∀ u v : ZMod m, u < v ↔ u.val < v.val := fun _ _ ↦ Iff.rfl
  have hstep1 : ∀ x : Fin n → ZMod m,
      linearSphericalOrder n (ZMod m) x →
      linearSphericalOrder n (ZMod m) (fun i ↦ x i + 1) := by
    intro x hx
    simp only [linearSphericalOrder_iff] at hx ⊢
    rcases hx with hninj | ⟨σ, hσ, hmono⟩
    · exact Or.inl fun hinj ↦ hninj fun a b hab ↦ hinj (congrArg (· + 1) hab)
    · set a : Fin n → ZMod m := x ∘ σ
      have hm_pos : 0 < m := NeZero.pos m
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      by_cases hwrap : (a lastIdx).val + 1 < m
      · refine Or.inr ⟨σ, hσ, fun u v huv ↦ ?_⟩
        change (a u + 1).val < (a v + 1).val
        have huv_lt : (a u).val < (a v).val := hmono huv
        have hv_le : (a v).val ≤ (a lastIdx).val := by
          rcases eq_or_lt_of_le (show v.val ≤ n - 1 by omega) with heq | hlt
          · have hv_eq : v = lastIdx := Fin.ext heq
            rw [hv_eq]
          · exact (hmono (Fin.mk_lt_mk.mpr hlt)).le
        have hval_succ : ∀ z : ZMod m, z.val + 1 < m → (z + 1).val = z.val + 1 := by
          intro z hz
          have _ : Fact (1 < m) := ⟨by omega⟩
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hz]
        rw [hval_succ (a u) (by omega), hval_succ (a v) (by omega)]
        omega
      · have halast_lt : (a lastIdx).val < m := (a lastIdx).val_lt
        have halast_eq : (a lastIdx).val + 1 = m := by omega
        have hm2 : 1 < m := by
          have ha0_lt : (a ⟨0, by omega⟩).val < (a lastIdx).val :=
            hmono (Fin.mk_lt_mk.mpr (by omega))
          omega
        have _ : Fact (1 < m) := ⟨hm2⟩
        have hval_succ_lt : ∀ u : Fin n, u < lastIdx → (a u + 1).val = (a u).val + 1 := by
          intro u hu
          have hau : (a u).val < (a lastIdx).val := hmono hu
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
        have hval_last : (a lastIdx + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one, halast_eq, Nat.mod_self]
        have hrot0 : (finRotate n).symm ⟨0, by omega⟩ = lastIdx := by
          apply (finRotate n).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          rw [val_finRotate (by omega) lastIdx]
          dsimp only [lastIdx]
          rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        have hrot_pos : ∀ j : Fin n, 0 < j.val →
            (finRotate n).symm j = ⟨j.val - 1, by omega⟩ := by
          intro j hj
          apply (finRotate n).injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          rw [val_finRotate (by omega)]
          dsimp only
          have := j.isLt
          rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt this]
        refine Or.inr ⟨σ * (finRotate n)⁻¹, ?_, fun u v huv ↦ ?_⟩
        · rw [map_mul, map_inv, hσ, (sign_finRotate_eq_one_iff_odd (by omega)).mpr hodd]
          simp
        · change (a ((finRotate n).symm u) + 1).val < (a ((finRotate n).symm v) + 1).val
          by_cases hu0 : u.val = 0
          · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
            have hv_pos : 0 < v.val := by
              have : u.val < v.val := huv; omega
            rw [hu_eq, hrot0, hval_last, hrot_pos v hv_pos]
            have hv1_lt : (⟨v.val - 1, by omega⟩ : Fin n) < lastIdx := by
              change v.val - 1 < n - 1
              have := v.isLt; omega
            rw [hval_succ_lt _ hv1_lt]
            omega
          · have hu_pos : 0 < u.val := by omega
            have hv_pos : 0 < v.val := by have : u.val < v.val := huv; omega
            rw [hrot_pos u hu_pos, hrot_pos v hv_pos]
            have hu1_lt : (⟨u.val - 1, by omega⟩ : Fin n) < lastIdx := by
              change u.val - 1 < n - 1; have := u.isLt; omega
            have hv1_lt : (⟨v.val - 1, by omega⟩ : Fin n) < lastIdx := by
              change v.val - 1 < n - 1; have := v.isLt; omega
            rw [hval_succ_lt _ hu1_lt, hval_succ_lt _ hv1_lt]
            have huv1 : (⟨u.val - 1, by omega⟩ : Fin n) < ⟨v.val - 1, by omega⟩ := by
              change u.val - 1 < v.val - 1; have : u.val < v.val := huv; omega
            have hlt_a : (a ⟨u.val - 1, by omega⟩).val < (a ⟨v.val - 1, by omega⟩).val :=
              hmono huv1
            omega
  have hstep_nat : ∀ (k : ℕ) (x : Fin n → ZMod m),
      linearSphericalOrder n (ZMod m) x →
      linearSphericalOrder n (ZMod m) (fun i ↦ x i + (k : ZMod m)) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have h1 := hstep1 _ (ih x hx)
      simpa only [Nat.cast_succ, ← add_assoc] using h1
  refine
    { isSphericalOrder := isSphericalOrder_linearSphericalOrder (by omega) (ZMod m)
      add_right := fun x y hx ↦ by
        have hy : (y.val : ZMod m) = y := ZMod.natCast_zmod_val y
        simpa only [hy] using hstep_nat y.val x hx
      add_left := fun x y hx ↦ by
        have hy : (y.val : ZMod m) = y := ZMod.natCast_zmod_val y
        have heq : (fun i ↦ y + x i) = fun i ↦ x i + (y.val : ZMod m) := by
          ext i; rw [hy, add_comm]
        rw [heq]
        exact hstep_nat y.val x hx }

/-- **Repaired `Proposition \label{pr_so1}` (Odd-$n$ Theorem, `main.tex:414–418, 455–458`)**:
for every `1 ≤ m` and every odd `n ≥ 3`, `n ∈ addSphericalSpectrum (ZMod m)`. -/
theorem mem_addSphericalSpectrum_zmod_of_odd {m n : ℕ} (hm1 : 1 ≤ m) (hn3 : 3 ≤ n)
    (hodd : Odd n) : n ∈ addSphericalSpectrum (ZMod m) := by
  have _ : NeZero m := ⟨by omega⟩
  exact ⟨by omega, @linearSphericalOrder n (ZMod m) (zmodValLinearOrder m),
    isAddBiInvariantSphericalOrder_linearSphericalOrder_zmod_of_odd hn3 hodd⟩

/-! ### Hyperplane `(nso3)` obstruction for `n = d - 1` (`Odd d`) and `(n + 1) ∣ m` -/

/-- **Hyperplane `(nso3)` Obstruction on $\mathbb{Z}_d$ for Odd $d \ge 3$**:
`d - 1 ∉ addSphericalSpectrum (ZMod d)` (`4 ∉ Sp_so(ℤ_5)`, `6 ∉ Sp_so(ℤ_7)`, etc., refuting
`Proposition \label{pr_so1}` and `Theorem \label{th_Z_m}` for all odd `m ≥ 5`). -/
theorem not_mem_addSphericalSpectrum_pred_zmod_of_odd {d : ℕ} (hd3 : 3 ≤ d) (hdodd : Odd d) :
    d - 1 ∉ addSphericalSpectrum (ZMod d) := by
  set n := d - 1
  have hn2 : 2 ≤ n := by omega
  have hneven : Even n := by
    obtain ⟨k, hk⟩ := hdodd
    exact ⟨k, by omega⟩
  have hn_odd_pred : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := hneven
    exact ⟨k - 1, by omega⟩
  have hd_eq : d = n + 1 := by omega
  have _ : NeZero d := ⟨by omega⟩
  have _ : NeZero n := ⟨by omega⟩
  rintro ⟨_, K0, hK0⟩
  let x₀ : Fin n → ZMod d := fun j ↦ (j.val : ZMod d)
  have hx₀_inj : Function.Injective x₀ := by
    intro u v huv
    have hval := congrArg ZMod.val huv
    dsimp only [x₀] at hval
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext hval
  obtain ⟨K, hK, hKx₀⟩ : ∃ K : (Fin n → ZMod d) → Prop,
      IsAddBiInvariantSphericalOrder hn2 K ∧ K x₀ := by
    by_cases h : K0 x₀
    · exact ⟨K0, hK0, h⟩
    · exact ⟨dualSphericalOrder K0, hK0.dual, Or.inl h⟩
  obtain ⟨i, hKi_upd⟩ := hK.isSphericalOrder.exists_update x₀ hKx₀ (n : ZMod d)
  have hKi_tr : K (fun j : Fin n ↦ x₀ j + ((i.val + 1 : ℕ) : ZMod d)) :=
    hK.add_right x₀ ((i.val + 1 : ℕ) : ZMod d) hKx₀
  let s_i : Fin n → ZMod d := fun j ↦
    if j.val < i.val then (j.val : ZMod d) else ((j.val + 1 : ℕ) : ZMod d)
  have hs_inj : Function.Injective s_i := by
    intro u v huv
    have hs_val : ∀ k : Fin n, (s_i k).val = if k.val < i.val then k.val else k.val + 1 := by
      intro k
      dsimp only [s_i]
      split_ifs with hk
      · exact ZMod.val_natCast_of_lt (by omega)
      · exact ZMod.val_natCast_of_lt (by have := k.isLt; omega)
    have hval := congrArg ZMod.val huv
    rw [hs_val u, hs_val v] at hval
    have := u.isLt; have := v.isLt; have := i.isLt
    split_ifs at hval <;> exact Fin.ext (by omega)
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hi_le_last : i ≤ lastIdx := Fin.mk_le_mk.mpr (by have := i.isLt; omega)
  let σ_u : Equiv.Perm (Fin n) := (Fin.cycleIcc i lastIdx)⁻¹
  have hu_eq : Function.update x₀ i (n : ZMod d) = s_i ∘ σ_u := by
    ext k
    simp only [Function.comp_apply]
    obtain ⟨m, rfl⟩ := (Fin.cycleIcc i lastIdx).surjective k
    have hinv : σ_u (Fin.cycleIcc i lastIdx m) = m :=
      (Fin.cycleIcc i lastIdx).symm_apply_apply m
    rw [hinv]
    rcases lt_or_ge m i with hmi | him
    · have hcyc : Fin.cycleIcc i lastIdx m = m := Fin.cycleIcc_of_lt hmi
      rw [hcyc, Function.update_of_ne hmi.ne]
      dsimp only [x₀, s_i]
      have hmi_val : m.val < i.val := hmi
      split_ifs
      rfl
    · rcases lt_or_eq_of_le (show m ≤ lastIdx from Fin.mk_le_mk.mpr (by have := m.isLt; omega))
          with hmlast | rfl
      · have hcyc : Fin.cycleIcc i lastIdx m = m + 1 := Fin.cycleIcc_of_ge_of_lt him hmlast
        have hm_lt_pred : m.val + 1 < n := by
          have : m.val < n - 1 := hmlast
          omega
        have hm1_val : (m + 1).val = m.val + 1 := val_add_one_of_lt_pred m hm_lt_pred
        have hm1_ne : m + 1 ≠ i := by
          intro heq
          have := congrArg Fin.val heq
          rw [hm1_val] at this
          have : i.val ≤ m.val := him
          omega
        rw [hcyc, Function.update_of_ne hm1_ne]
        dsimp only [x₀, s_i]
        have hnot_lt : ¬ m.val < i.val := not_lt.mpr him
        split_ifs
        rw [hm1_val]
      · have hcyc : Fin.cycleIcc i lastIdx lastIdx = i := Fin.cycleIcc_of_last hi_le_last
        rw [hcyc, Function.update_self]
        have hnot_lt : ¬ lastIdx.val < i.val := not_lt.mpr hi_le_last
        dsimp only [s_i, lastIdx]
        split_ifs with hlt
        · exact absurd hlt hnot_lt
        · congr 1
          omega
  let σ_y : Equiv.Perm (Fin n) := (finRotate n) ^ i.val
  have hrot_pow_val : ∀ (r : ℕ) (j : Fin n), (((finRotate n) ^ r) j).val = (j.val + r) % n := by
    intro r
    induction r with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ r ih =>
      intro j
      rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate (by omega), ih j]
      rw [← Nat.add_assoc, Nat.add_mod]
      simp
  have hy_eq : (fun j : Fin n ↦ x₀ j + ((i.val + 1 : ℕ) : ZMod d)) = s_i ∘ σ_y := by
    ext j
    simp only [Function.comp_apply, x₀, s_i]
    have hσj : (σ_y j).val = (j.val + i.val) % n := hrot_pow_val i.val j
    have hj_lt := j.isLt
    have hi_lt := i.isLt
    by_cases hsum_lt : j.val + i.val < n
    · have hmod : (j.val + i.val) % n = j.val + i.val := Nat.mod_eq_of_lt hsum_lt
      rw [hσj, hmod]
      split_ifs with hlt
      · omega
      · push_cast; ring
    · have hsum_lt2 : j.val + i.val < 2 * n := by omega
      have hmod : (j.val + i.val) % n = j.val + i.val - n := by
        have hsub : j.val + i.val = (j.val + i.val - n) + n := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hσj, hmod]
      split_ifs with hlt
      · have hcast : ((j.val : ZMod d) + ((i.val + 1 : ℕ) : ZMod d)) =
            ((j.val + i.val - n : ℕ) : ZMod d) + ((n + 1 : ℕ) : ZMod d) := by
          have hnat : j.val + (i.val + 1) = (j.val + i.val - n) + (n + 1) := by omega
          rw [← Nat.cast_add, ← Nat.cast_add, hnat]
        rw [hcast, ← hd_eq, ZMod.natCast_self, add_zero]
      · omega
  rw [hu_eq] at hKi_upd
  rw [hy_eq] at hKi_tr
  have hsign_u : Equiv.Perm.sign σ_u = (-1) ^ (n - 1 - i.val) := by
    simp only [σ_u, map_inv, Fin.sign_cycleIcc_of_le hi_le_last, lastIdx, Int.units_inv_eq_self]
  have hsign_y : Equiv.Perm.sign σ_y = (-1) ^ i.val := by
    simp only [σ_y, map_pow, sign_finRotate, hn_odd_pred.neg_one_pow]
  have hiff_u := (hK.isSphericalOrder.perm_iff_sign_eq_one hs_inj σ_u).mp hKi_upd
  have hiff_y := (hK.isSphericalOrder.perm_iff_sign_eq_one hs_inj σ_y).mp hKi_tr
  have hprod_neg : Equiv.Perm.sign σ_u * Equiv.Perm.sign σ_y = -1 := by
    rw [hsign_u, hsign_y, ← pow_add, show n - 1 - i.val + i.val = n - 1 by
      have := i.isLt; omega]
    exact hn_odd_pred.neg_one_pow
  by_cases hKs : K s_i
  · have hu1 := hiff_u.mp hKs
    have hy1 := hiff_y.mp hKs
    rw [hu1, hy1] at hprod_neg
    exact absurd hprod_neg (by decide)
  · have hu_ne : Equiv.Perm.sign σ_u ≠ 1 := fun h1 ↦ hKs (hiff_u.mpr h1)
    have hy_ne : Equiv.Perm.sign σ_y ≠ 1 := fun h1 ↦ hKs (hiff_y.mpr h1)
    have hu_neg : Equiv.Perm.sign σ_u = -1 :=
      (Int.units_eq_one_or _).resolve_left hu_ne
    have hy_neg : Equiv.Perm.sign σ_y = -1 :=
      (Int.units_eq_one_or _).resolve_left hy_ne
    rw [hu_neg, hy_neg] at hprod_neg
    exact absurd hprod_neg (by decide)

/-- **Divisibility Corollary of the Hyperplane Obstruction**:
for any `1 ≤ m` and any even `n ≥ 2` with `(n + 1) ∣ m`, `n ∉ addSphericalSpectrum (ZMod m)`
(e.g. `4 ∉ addSphericalSpectrum (ZMod 10)` since `5 ∣ 10`). -/
theorem not_mem_addSphericalSpectrum_zmod_of_even_of_succ_dvd {m n : ℕ}
    (hm1 : 1 ≤ m) (hn2 : 2 ≤ n) (hneven : Even n) (hdvd : (n + 1) ∣ m) :
    n ∉ addSphericalSpectrum (ZMod m) := by
  have _ : NeZero m := ⟨by omega⟩
  have _ : NeZero (n + 1) := ⟨by omega⟩
  have hd3 : 3 ≤ n + 1 := by omega
  have hdodd : Odd (n + 1) := hneven.add_one
  let q : ℕ := m / (n + 1)
  have hmul : (n + 1) * q = m := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hpos
    · rw [hq0, mul_zero] at hmul; omega
    · exact hpos
  let ι : ZMod (n + 1) →+ ZMod m :=
    { toFun := fun c ↦ ((c.val * q : ℕ) : ZMod m)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [ZMod.val_add]
        have hdiv := Nat.div_add_mod (a.val + b.val) (n + 1)
        set k := (a.val + b.val) / (n + 1)
        set r := (a.val + b.val) % (n + 1)
        have hmul_eq : (a.val + b.val) * q = m * k + r * q := by
          calc (a.val + b.val) * q = ((n + 1) * k + r) * q := by rw [hdiv]
            _ = (n + 1) * q * k + r * q := by ring
            _ = m * k + r * q := by rw [hmul]
        have hcast : ((a.val * q : ℕ) : ZMod m) + ((b.val * q : ℕ) : ZMod m) =
            (((a.val + b.val) * q : ℕ) : ZMod m) := by
          push_cast; ring
        rw [hcast, hmul_eq]
        push_cast
        rw [ZMod.natCast_self, zero_mul, zero_add] }
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have hval_ι : ∀ c : ZMod (n + 1), (ι c).val = c.val * q := fun c ↦ by
      dsimp only [ι]
      refine ZMod.val_natCast_of_lt ?_
      calc c.val * q < (n + 1) * q := Nat.mul_lt_mul_of_pos_right c.val_lt hq_pos
        _ = m := hmul
    have hv := congrArg ZMod.val hab
    rw [hval_ι a, hval_ι b] at hv
    exact ZMod.val_injective (n + 1) (Nat.eq_of_mul_eq_mul_right hq_pos hv)
  intro hmem
  have hmem_sub : n ∈ addSphericalSpectrum (ZMod (n + 1)) :=
    addSphericalSpectrum_antitone_of_injective ι hι_inj hmem
  exact not_mem_addSphericalSpectrum_pred_zmod_of_odd hd3 hdodd hmem_sub

/-! ### Signed-base construction for concrete even-$n$ spherical orders on $\mathbb{Z}_m$ -/

/-- General $n$-spherical order on `X` parameterized by a sign choice `ε : (Fin n → X) → ℤˣ`
evaluated on strictly increasing $n$-tuples. -/
def signedLinearSphericalOrder {n : ℕ} {X : Type*} [LinearOrder X]
    (ε : (Fin n → X) → ℤˣ) (x : Fin n → X) : Prop :=
  ¬ Function.Injective x ∨
    ∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) ∧ Equiv.Perm.sign σ = ε (x ∘ σ)

private lemma exists_perm_strictMono_fin {n : ℕ} {X : Type*} [LinearOrder X]
    {x : Fin n → X} (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) := by
  let s : Finset X := Finset.univ.image x
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o s := s.orderIsoOfFin hcard
  let f : Fin n → Fin n := fun i ↦ Classical.choose (Finset.mem_image.mp (e i).2)
  have hf_spec : ∀ i : Fin n, x (f i) = (e i).1 := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (e i).2)).2
  have hf_inj : Function.Injective f := fun i j hij ↦ e.injective <| Subtype.ext <| by
    rw [← hf_spec i, ← hf_spec j, hij]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  change x (f i) < x (f j)
  rw [hf_spec i, hf_spec j]
  exact e.strictMono hij

private lemma strictMono_perm_unique {n : ℕ} {X : Type*} [LinearOrder X]
    {x : Fin n → X} {σ τ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (x ∘ σ)) (hτ : StrictMono (x ∘ τ)) : σ = τ := by
  let e : Fin n ≃o Fin n :=
    { toEquiv := τ.trans σ.symm
      map_rel_iff' := fun {a b} ↦ by
        change σ.symm (τ a) ≤ σ.symm (τ b) ↔ a ≤ b
        rw [← hσ.le_iff_le]
        simpa [Function.comp_apply] using hτ.le_iff_le }
  have he : e = OrderIso.refl (Fin n) := Subsingleton.elim e (OrderIso.refl (Fin n))
  refine Equiv.ext fun i ↦ ?_
  have hi : σ.symm (τ i) = i := congrArg (fun f : Fin n ≃o Fin n ↦ f i) he
  exact σ.eq_symm_apply.mp hi.symm

private lemma signedLinearSphericalOrder_perm_even {n : ℕ} {X : Type*} [LinearOrder X]
    (ε : (Fin n → X) → ℤˣ) (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1)
    (x : Fin n → X) (hx : signedLinearSphericalOrder ε x) :
    signedLinearSphericalOrder ε (x ∘ σ) := by
  rcases hx with hninj | ⟨τ, hm, hsign⟩
  · exact Or.inl fun hinj ↦ hninj (hinj.of_comp_right σ.surjective)
  · refine Or.inr ⟨σ⁻¹ * τ, ?_, ?_⟩
    · have heq : (x ∘ σ) ∘ ⇑(σ⁻¹ * τ) = x ∘ τ := by ext k; simp [Function.comp_apply]
      rwa [heq]
    · have heq : (x ∘ σ) ∘ ⇑(σ⁻¹ * τ) = x ∘ τ := by ext k; simp [Function.comp_apply]
      rw [heq, map_mul, map_inv, hσ, inv_one, one_mul, hsign]

private lemma signedLinearSphericalOrder_mem_or_swap {n : ℕ} {X : Type*} [LinearOrder X]
    (ε : (Fin n → X) → ℤˣ) {i j : Fin n} (hij : i ≠ j) (x : Fin n → X) :
    signedLinearSphericalOrder ε x ∨ signedLinearSphericalOrder ε (x ∘ Equiv.swap i j) := by
  by_cases hinj : Function.Injective x
  · obtain ⟨σ, hm⟩ := exists_perm_strictMono_fin hinj
    by_cases hsign : Equiv.Perm.sign σ = ε (x ∘ σ)
    · exact Or.inl (Or.inr ⟨σ, hm, hsign⟩)
    · refine Or.inr (Or.inr ⟨Equiv.swap i j * σ, ?_, ?_⟩)
      · have heq : (x ∘ Equiv.swap i j) ∘ ⇑(Equiv.swap i j * σ) = x ∘ σ := by
          ext k; simp [Function.comp_apply]
        rwa [heq]
      · have heq : (x ∘ Equiv.swap i j) ∘ ⇑(Equiv.swap i j * σ) = x ∘ σ := by
          ext k; simp [Function.comp_apply]
        rw [heq, map_mul, Equiv.Perm.sign_swap hij]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          rcases Int.units_eq_one_or (ε (x ∘ σ)) with he | he <;> simp_all
  · exact Or.inl (Or.inl hinj)

/-- Compact finite verification principle for `signedLinearSphericalOrder` on `Fin m`:
if `(nso3)` and `+1` translation invariance hold on the $\binom{m}{n}$ strictly increasing
representatives, then `signedLinearSphericalOrder` transfers to a bi-invariant $n$-spherical
order on `ZMod m`. -/
private lemma mem_addSphericalSpectrum_zmod_of_signed_fin {m n : ℕ} (hm1 : 1 ≤ m) (hn2 : 2 ≤ n)
    (ε : (Fin n → Fin m) → ℤˣ)
    (hnso3 : ∀ a : Fin n → Fin m, StrictMono a →
      let x₀ : Fin n → Fin m :=
        if ε a = 1 then a else a ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      ∀ t : Fin m, (∀ k : Fin n, a k ≠ t) →
        ∃ i : Fin n, signedLinearSphericalOrder ε (Function.update x₀ i t))
    (htrans : ∀ a : Fin n → Fin m, StrictMono a →
      let x₀ : Fin n → Fin m :=
        if ε a = 1 then a else a ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      signedLinearSphericalOrder ε (fun i ↦ ⟨(x₀ i + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    n ∈ addSphericalSpectrum (ZMod m) := by
  have _ : NeZero m := ⟨by omega⟩
  have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  have h10_ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  have hord : IsSphericalOrder hn2 (signedLinearSphericalOrder ε) :=
    { perm_even := signedLinearSphericalOrder_perm_even ε
      swap_iff_not_injective := fun {i j} hij x ↦ by
        constructor
        · rintro ⟨h1, h2⟩ hinj
          obtain ⟨σ₁, hm₁, hs₁⟩ := h1.resolve_left (not_not.mpr hinj)
          obtain ⟨σ₂, hm₂, hs₂⟩ :=
            h2.resolve_left (not_not.mpr (hinj.comp (Equiv.injective _)))
          have heq : σ₁ = Equiv.swap i j * σ₂ := strictMono_perm_unique hm₁ hm₂
          have hcomp : (x ∘ Equiv.swap i j) ∘ σ₂ = x ∘ σ₁ := by
            rw [heq]; ext k; simp [Function.comp_apply]
          have hsign : Equiv.Perm.sign σ₁ = Equiv.Perm.sign (Equiv.swap i j * σ₂) := by rw [heq]
          rw [map_mul, Equiv.Perm.sign_swap hij.ne, hs₁, hs₂, hcomp] at hsign
          rcases Int.units_eq_one_or (ε (x ∘ σ₁)) with he | he <;> rw [he] at hsign <;>
            exact absurd hsign (by decide)
        · intro hninj
          exact ⟨Or.inl hninj,
            Or.inl fun hinj ↦ hninj (hinj.of_comp_right (Equiv.surjective _))⟩
      exists_update := fun x hx t ↦ by
        by_cases hinj : Function.Injective x
        · obtain ⟨σ, hm, hsign⟩ := hx.resolve_left (not_not.mpr hinj)
          set a := x ∘ σ
          by_cases ht : ∃ k : Fin n, a k = t
          · obtain ⟨k, rfl⟩ := ht
            obtain ⟨j, hjk⟩ : ∃ j : Fin n, j ≠ σ k := by
              by_cases hk0 : σ k = ⟨0, by omega⟩
              · exact ⟨⟨1, by omega⟩, by rw [hk0]; exact h10_ne⟩
              · exact ⟨⟨0, by omega⟩, Ne.symm hk0⟩
            refine ⟨j, Or.inl fun hinj' ↦ hjk (hinj' ?_)⟩
            simp [a, Function.update_of_ne hjk.symm]
          · push Not at ht
            let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
            let x₀ : Fin n → Fin m := if ε a = 1 then a else a ∘ s
            obtain ⟨τ, hτ_sign, hx_eq⟩ :
                ∃ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = 1 ∧ x = x₀ ∘ τ := by
              rcases Int.units_eq_one_or (ε a) with he | he
              · refine ⟨σ⁻¹, ?_, ?_⟩
                · rw [map_inv, hsign, he, inv_one]
                · simp only [x₀, he, ↓reduceIte, a]
                  ext k; simp [Function.comp_apply]
              · have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap h01_ne
                refine ⟨s * σ⁻¹, ?_, ?_⟩
                · rw [map_mul, map_inv, hs_sign, hsign, he]; decide
                · have h_x0 : x₀ = a ∘ s := by
                    dsimp only [x₀]
                    rw [he]
                    rfl
                  rw [h_x0]
                  ext k; simp [a, s, Function.comp_apply]
            obtain ⟨i, hi⟩ := hnso3 a hm t ht
            refine ⟨τ.symm i, ?_⟩
            have hupd_eq : Function.update x (τ.symm i) t = (Function.update x₀ i t) ∘ τ := by
              rw [hx_eq]
              ext k
              simp only [Function.comp_apply]
              by_cases hk : k = τ.symm i
              · subst hk; simp
              · have hτk : τ k ≠ i := fun h ↦ hk (τ.eq_symm_apply.mpr h)
                simp [Function.update_of_ne hk, Function.update_of_ne hτk]
            rw [hupd_eq]
            exact signedLinearSphericalOrder_perm_even ε τ hτ_sign _ hi
        · obtain ⟨u, v, huv_eq, huv_ne⟩ : ∃ u v : Fin n, x u = x v ∧ u ≠ v := by
            by_contra hall; push Not at hall; exact hinj fun u v h ↦ hall u v h
          have hmem := signedLinearSphericalOrder_mem_or_swap ε huv_ne (Function.update x u t)
          have hswap_upd : (Function.update x u t) ∘ Equiv.swap u v = Function.update x v t := by
            ext k
            simp only [Function.comp_apply]
            by_cases hku : k = u
            · subst hku
              rw [Equiv.swap_apply_left, Function.update_of_ne huv_ne.symm,
                Function.update_of_ne huv_ne, huv_eq]
            · by_cases hkv : k = v
              · subst hkv; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hku hkv, Function.update_of_ne hku,
                  Function.update_of_ne hkv]
          rw [hswap_upd] at hmem
          rcases hmem with hu | hv
          · exact ⟨u, hu⟩
          · exact ⟨v, hv⟩
      mem_or_swap := fun hij x ↦ signedLinearSphericalOrder_mem_or_swap ε hij.ne x }
  let toFin : ZMod m → Fin m := fun z ↦ ⟨z.val, z.val_lt⟩
  have htoFin_inj : Function.Injective toFin := fun u v h ↦
    ZMod.val_injective m (congrArg Fin.val h)
  let Kz : (Fin n → ZMod m) → Prop := fun x ↦ signedLinearSphericalOrder ε (toFin ∘ x)
  have hKz_ord : IsSphericalOrder hn2 Kz := hord.comp_injective htoFin_inj
  have hKz_step1 : ∀ x : Fin n → ZMod m, Kz x → Kz (fun i ↦ x i + 1) := by
    intro x hx
    have hsucc_toFin : toFin ∘ (fun i ↦ x i + 1) =
        fun i ↦ ⟨((toFin (x i)).val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext i
      simp only [Function.comp_apply, toFin]
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        have hlt1 : (x i + 1).val < 1 := (x i + 1).val_lt
        omega
      · have _ : Fact (1 < m) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    dsimp only [Kz] at hx ⊢
    rw [hsucc_toFin]
    set y := toFin ∘ x
    change signedLinearSphericalOrder ε
      (fun i ↦ ⟨((y i).val + 1) % m, Nat.mod_lt _ (by omega)⟩)
    by_cases hinj : Function.Injective y
    · obtain ⟨σ, hm, hsign⟩ := hx.resolve_left (not_not.mpr hinj)
      set a := y ∘ σ
      let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      let x₀ : Fin n → Fin m := if ε a = 1 then a else a ∘ s
      obtain ⟨τ, hτ_sign, hy_eq⟩ :
          ∃ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = 1 ∧ y = x₀ ∘ τ := by
        rcases Int.units_eq_one_or (ε a) with he | he
        · refine ⟨σ⁻¹, ?_, ?_⟩
          · rw [map_inv, hsign, he, inv_one]
          · simp only [x₀, he, ↓reduceIte, a]; ext k; simp [Function.comp_apply]
        · have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap h01_ne
          refine ⟨s * σ⁻¹, ?_, ?_⟩
          · rw [map_mul, map_inv, hs_sign, hsign, he]; decide
          · have h_x0 : x₀ = a ∘ s := by
              dsimp only [x₀]
              rw [he]
              rfl
            rw [h_x0]
            ext k; simp [a, s, Function.comp_apply]
      have hcomm : (fun i ↦ (⟨((y i).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) =
          (fun i ↦ ⟨((x₀ i).val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∘ τ := by
        rw [hy_eq]; rfl
      rw [hcomm]
      exact signedLinearSphericalOrder_perm_even ε τ hτ_sign _ (htrans a hm)
    · refine Or.inl fun hinj' ↦ hinj fun u v huv ↦ ?_
      have hxu : x u = x v := htoFin_inj huv
      have hmod : (⟨((y u).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨((y v).val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        have hu := congrFun hsucc_toFin u
        have hv := congrFun hsucc_toFin v
        dsimp only [Function.comp_apply, y] at hu hv ⊢
        rw [← hu, ← hv, hxu]
      exact hinj' hmod
  have hKz_nat : ∀ (k : ℕ) (x : Fin n → ZMod m), Kz x → Kz (fun i ↦ x i + (k : ZMod m)) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      simpa only [Nat.cast_succ, ← add_assoc] using hKz_step1 _ (ih x hx)
  refine ⟨hn2, Kz, ⟨hKz_ord, fun x b hx ↦ ?_, fun x b hx ↦ ?_⟩⟩
  · have hb : (b.val : ZMod m) = b := ZMod.natCast_zmod_val b
    simpa only [hb] using hKz_nat b.val x hx
  · have hb : (b.val : ZMod m) = b := ZMod.natCast_zmod_val b
    have heq : (fun i ↦ b + x i) = fun i ↦ x i + (b.val : ZMod m) := by
      ext i; rw [hb, add_comm]
    rw [heq]
    exact hKz_nat b.val x hx

/-- Sign assignment `Fin 4 → Fin m` induced by a computable 4-variable Boolean table. -/
private def εOfBool4 {m : ℕ} (s : Fin m → Fin m → Fin m → Fin m → Bool)
    (a : Fin 4 → Fin m) : ℤˣ :=
  if s (a 0) (a 1) (a 2) (a 3) then 1 else -1

/-- 6-comparison sorting network on `Fin 4` tracking the exact permutation and its sign. -/
private def sortPermSign4 {m : ℕ} (y : Fin 4 → Fin m) : Equiv.Perm (Fin 4) × ℤˣ :=
  let s0 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y 1 < y 0 then (Equiv.swap 0 1, -1) else (1, 1)
  let s1 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s0.1 2) < y (s0.1 1) then (s0.1 * Equiv.swap 1 2, -s0.2) else s0
  let s2 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s1.1 3) < y (s1.1 2) then (s1.1 * Equiv.swap 2 3, -s1.2) else s1
  let s3 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s2.1 1) < y (s2.1 0) then (s2.1 * Equiv.swap 0 1, -s2.2) else s2
  let s4 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s3.1 2) < y (s3.1 1) then (s3.1 * Equiv.swap 1 2, -s3.2) else s3
  if y (s4.1 1) < y (s4.1 0) then (s4.1 * Equiv.swap 0 1, -s4.2) else s4

private lemma sortPermSign4_step {p : Equiv.Perm (Fin 4) × ℤˣ}
    (hp : Equiv.Perm.sign p.1 = p.2) {i j : Fin 4} (hij : i ≠ j) (c : Prop) [Decidable c] :
    Equiv.Perm.sign (if c then (p.1 * Equiv.swap i j, -p.2) else p).1 =
      (if c then (p.1 * Equiv.swap i j, -p.2) else p).2 := by
  split_ifs
  · rw [map_mul, hp, Equiv.Perm.sign_swap hij, mul_neg_one]
  · exact hp

private lemma sortPermSign4_sign {m : ℕ} (y : Fin 4 → Fin m) :
    Equiv.Perm.sign (sortPermSign4 y).1 = (sortPermSign4 y).2 := by
  dsimp only [sortPermSign4]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  set s0 : Equiv.Perm (Fin 4) × ℤˣ := if y 1 < y 0 then (Equiv.swap 0 1, -1) else (1, 1)
  have hs0 : Equiv.Perm.sign s0.1 = s0.2 := by
    dsimp only [s0]
    split_ifs
    · exact Equiv.Perm.sign_swap h01
    · exact map_one _
  set s1 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s0.1 2) < y (s0.1 1) then (s0.1 * Equiv.swap 1 2, -s0.2) else s0
  have hs1 : Equiv.Perm.sign s1.1 = s1.2 := sortPermSign4_step hs0 h12 _
  set s2 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s1.1 3) < y (s1.1 2) then (s1.1 * Equiv.swap 2 3, -s1.2) else s1
  have hs2 : Equiv.Perm.sign s2.1 = s2.2 := sortPermSign4_step hs1 h23 _
  set s3 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s2.1 1) < y (s2.1 0) then (s2.1 * Equiv.swap 0 1, -s2.2) else s2
  have hs3 : Equiv.Perm.sign s3.1 = s3.2 := sortPermSign4_step hs2 h01 _
  set s4 : Equiv.Perm (Fin 4) × ℤˣ :=
    if y (s3.1 2) < y (s3.1 1) then (s3.1 * Equiv.swap 1 2, -s3.2) else s3
  have hs4 : Equiv.Perm.sign s4.1 = s4.2 := sortPermSign4_step hs3 h12 _
  exact sortPermSign4_step hs4 h01 _

/-- Fast pure-Boolean sufficient test for `signedLinearSphericalOrder (εOfBool4 s) y`. -/
private def witnessSigned4 {m : ℕ} (s : Fin m → Fin m → Fin m → Fin m → Bool)
    (y : Fin 4 → Fin m) : Bool :=
  let sp := sortPermSign4 y
  let σ := sp.1
  decide (y (σ 0) < y (σ 1)) && decide (y (σ 1) < y (σ 2)) && decide (y (σ 2) < y (σ 3)) &&
    (s (y (σ 0)) (y (σ 1)) (y (σ 2)) (y (σ 3)) == decide (sp.2 = 1))

private lemma witnessSigned4_sound {m : ℕ} (s : Fin m → Fin m → Fin m → Fin m → Bool)
    (y : Fin 4 → Fin m) (hw : witnessSigned4 s y = true) :
    signedLinearSphericalOrder (εOfBool4 s) y := by
  dsimp only [witnessSigned4] at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨h01, h12⟩, h23⟩, hs_eq⟩
  set sp := sortPermSign4 y
  refine Or.inr ⟨sp.1, ?_, ?_⟩
  · intro i j hij
    change y (sp.1 i) < y (sp.1 j)
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | exact h01
      | exact h12
      | exact h23
      | exact lt_trans h01 h12
      | exact lt_trans h12 h23
      | exact lt_trans (lt_trans h01 h12) h23
  · rw [sortPermSign4_sign y]
    dsimp only [εOfBool4, Function.comp_apply]
    rcases Int.units_eq_one_or sp.2 with hp | hp
    · rw [hp] at hs_eq ⊢
      have hb : s (y (sp.1 0)) (y (sp.1 1)) (y (sp.1 2)) (y (sp.1 3)) = true := by
        simpa using hs_eq
      simp [hb]
    · rw [hp] at hs_eq ⊢
      have hb : s (y (sp.1 0)) (y (sp.1 1)) (y (sp.1 2)) (y (sp.1 3)) = false := by
        simpa using hs_eq
      simp [hb]

/-- Pure-Boolean verifier checking `+1` translation invariance and `(nso3)` on all $\binom{m}{4}$
strictly increasing 4-tuples via `List.finRange` (zero `Multiset.Pi` enumeration). -/
private def checkAllSigned4 (m : ℕ) (hm1 : 1 ≤ m)
    (s : Fin m → Fin m → Fin m → Fin m → Bool) : Bool :=
  let L := List.finRange m
  L.all fun i0 ↦ L.all fun i1 ↦
    if ¬ (i0 < i1) then true else
    L.all fun i2 ↦
      if ¬ (i1 < i2) then true else
      L.all fun i3 ↦
        if ¬ (i2 < i3) then true else
        let x0 : Fin 4 → Fin m :=
          if s i0 i1 i2 i3 then ![i0, i1, i2, i3] else ![i1, i0, i2, i3]
        witnessSigned4 s (fun k ↦ ⟨((x0 k).val + 1) % m, Nat.mod_lt _ (by omega)⟩) &&
        L.all fun t ↦
          if t == i0 || t == i1 || t == i2 || t == i3 then true else
          (List.finRange 4).any fun idx ↦ witnessSigned4 s (Function.update x0 idx t)

private lemma mem_addSphericalSpectrum_four_zmod_of_check {m : ℕ} (hm1 : 1 ≤ m)
    (s : Fin m → Fin m → Fin m → Fin m → Bool) (hchk : checkAllSigned4 m hm1 s = true) :
    4 ∈ addSphericalSpectrum (ZMod m) := by
  have hextract : ∀ a : Fin 4 → Fin m, StrictMono a →
      let x₀ : Fin 4 → Fin m :=
        if εOfBool4 s a = 1 then a else a ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      signedLinearSphericalOrder (εOfBool4 s)
          (fun i ↦ ⟨(x₀ i + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
        ∀ t : Fin m, (∀ k : Fin 4, a k ≠ t) →
          ∃ i : Fin 4, signedLinearSphericalOrder (εOfBool4 s) (Function.update x₀ i t) := by
    intro a hm
    set i0 := a 0
    set i1 := a 1
    set i2 := a 2
    set i3 := a 3
    have h01 : i0 < i1 := hm (by decide)
    have h12 : i1 < i2 := hm (by decide)
    have h23 : i2 < i3 := hm (by decide)
    have h0 := (List.all_eq_true.mp hchk) i0 (List.mem_finRange i0)
    have h1 := (List.all_eq_true.mp h0) i1 (List.mem_finRange i1)
    simp only [h01, not_true_eq_false, ↓reduceIte] at h1
    have h2 := (List.all_eq_true.mp h1) i2 (List.mem_finRange i2)
    simp only [h12, not_true_eq_false, ↓reduceIte] at h2
    have h3 := (List.all_eq_true.mp h2) i3 (List.mem_finRange i3)
    simp only [h23, not_true_eq_false, ↓reduceIte, Bool.and_eq_true] at h3
    rcases h3 with ⟨hw_tr, hall_t⟩
    have hx0_eq : (if εOfBool4 s a = 1 then a else a ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) =
        if s i0 i1 i2 i3 then ![i0, i1, i2, i3] else ![i1, i0, i2, i3] := by
      dsimp only [εOfBool4]
      change (if (if s i0 i1 i2 i3 = true then (1 : ℤˣ) else -1) = 1 then a
          else a ∘ Equiv.swap 0 1) =
        if s i0 i1 i2 i3 = true then ![i0, i1, i2, i3] else ![i1, i0, i2, i3]
      cases hs : s i0 i1 i2 i3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [hneg, ↓reduceIte]
        ext k; fin_cases k <;> rfl
      · simp only [↓reduceIte]
        ext k; fin_cases k <;> rfl
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [hx0_eq]
      exact witnessSigned4_sound s _ hw_tr
    · rw [hx0_eq]
      have ht_chk := (List.all_eq_true.mp hall_t) t (List.mem_finRange t)
      have hne0 : (t == i0) = false := beq_false_of_ne (ht 0).symm
      have hne1 : (t == i1) = false := beq_false_of_ne (ht 1).symm
      have hne2 : (t == i2) = false := beq_false_of_ne (ht 2).symm
      have hne3 : (t == i3) = false := beq_false_of_ne (ht 3).symm
      rw [hne0, hne1, hne2, hne3] at ht_chk
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at ht_chk
      obtain ⟨idx, _, hidx⟩ := ht_chk
      exact ⟨idx, witnessSigned4_sound s _ hidx⟩
  exact mem_addSphericalSpectrum_zmod_of_signed_fin hm1 (by omega) (εOfBool4 s)
    (fun a hm ↦ (hextract a hm).2) (fun a hm ↦ (hextract a hm).1)

/-- Computable orientation table for $n = 4$ on `Fin 6` realizing `4 ∈ Sp_so(ℤ_6)`. -/
private def boolZMod6Four (i0 i1 i2 i3 : Fin 6) : Bool :=
  let a := i0.val
  let b := i1.val
  let c := i2.val
  let d := i3.val
  !((a == 0 && b == 1 && c == 2 && d == 4) ||
    (a == 0 && b == 1 && c == 2 && d == 5) ||
    (a == 0 && b == 2 && c == 3 && d == 5) ||
    (a == 0 && b == 2 && c == 4 && d == 5) ||
    (a == 0 && b == 3 && c == 4 && d == 5) ||
    (a == 1 && b == 2 && c == 3 && d == 5))

/-- Computable orientation table for $n = 4$ on `Fin 7` realizing `4 ∈ Sp_so(ℤ_7)`. -/
private def boolZMod7Four (i0 i1 i2 i3 : Fin 7) : Bool :=
  let a := i0.val
  let b := i1.val
  let c := i2.val
  let d := i3.val
  !((a == 0 && b == 1 && c == 2 && d == 4) ||
    (a == 0 && b == 1 && c == 2 && d == 5) ||
    (a == 0 && b == 1 && c == 2 && d == 6) ||
    (a == 0 && b == 2 && c == 3 && d == 5) ||
    (a == 0 && b == 2 && c == 3 && d == 6) ||
    (a == 0 && b == 2 && c == 4 && d == 6) ||
    (a == 0 && b == 2 && c == 5 && d == 6) ||
    (a == 0 && b == 3 && c == 4 && d == 6) ||
    (a == 0 && b == 3 && c == 5 && d == 6) ||
    (a == 0 && b == 4 && c == 5 && d == 6) ||
    (a == 1 && b == 2 && c == 3 && d == 5) ||
    (a == 1 && b == 2 && c == 3 && d == 6) ||
    (a == 1 && b == 3 && c == 4 && d == 6) ||
    (a == 2 && b == 3 && c == 4 && d == 6))

/-- **Non-`<`-coordinated Even-$n$ Witness on $\mathbb{Z}_6$**:
`4 ∈ addSphericalSpectrum (ZMod 6)`. -/
theorem mem_addSphericalSpectrum_four_zmod6 : 4 ∈ addSphericalSpectrum (ZMod 6) :=
  mem_addSphericalSpectrum_four_zmod_of_check (by omega) boolZMod6Four (by decide)

/-- **Non-`<`-coordinated Even-$n$ Witness on $\mathbb{Z}_7$**:
`4 ∈ addSphericalSpectrum (ZMod 7)`. -/
theorem mem_addSphericalSpectrum_four_zmod7 : 4 ∈ addSphericalSpectrum (ZMod 7) :=
  mem_addSphericalSpectrum_four_zmod_of_check (by omega) boolZMod7Four (by decide)

/-! ### Repaired `Theorem \label{th_Z_m}` bounds and exact closed-form spectra -/

/-- **Repaired `Theorem \label{th_Z_m}` (General Lower and Upper Bounds on
$\mathrm{Sp}_{\mathrm{so}}(\mathbb{Z}_m)`)**:
for every `2 ≤ m`,
1. `addSphericalSpectrum (ZMod m)` contains `{n | (3 ≤ n ∧ Odd n) ∨ m < n}`;
2. Every `n ∈ addSphericalSpectrum (ZMod m)` satisfies `3 ≤ n`, excludes `(n + 1) ∣ m` when
   `Even n`, and excludes `2 ^ r ∣ m` whenever `n = q * 2 ^ r` (`1 ≤ r`, `Odd q`, `n ≤ m`). -/
theorem addSphericalSpectrum_zmod_subset_and_superset {m : ℕ} (hm2 : 2 ≤ m) :
    {n : ℕ | (3 ≤ n ∧ Odd n) ∨ m < n} ⊆ addSphericalSpectrum (ZMod m) ∧
    addSphericalSpectrum (ZMod m) ⊆
      {n : ℕ | 3 ≤ n ∧
        (Even n → ¬ ((n + 1) ∣ m) ∧
          ∀ r q : ℕ, 1 ≤ r → Odd q → n = q * 2 ^ r → n ≤ m → ¬ (2 ^ r ∣ m))} := by
  have _ : NeZero m := ⟨by omega⟩
  have hcard : Nat.card (ZMod m) = m := Nat.card_zmod m
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rcases hn with ⟨hn3, hodd⟩ | hgt
    · exact mem_addSphericalSpectrum_zmod_of_odd (by omega) hn3 hodd
    · exact addSphericalSpectrum_superset_gt_card (ZMod m) (by dsimp; rw [hcard]; exact hgt)
  · have hn2 : 2 ≤ n := two_le_of_mem_addSphericalSpectrum hn
    have hne2 : n ≠ 2 := fun h2 ↦ by
      rw [h2, mem_addSphericalSpectrum_two_iff_card_eq_one_of_finite, hcard] at hn
      omega
    refine ⟨by omega, fun hev ↦ ⟨fun hdvd ↦ ?_, fun r q hr hq hn_eq hle hdvd2 ↦ ?_⟩⟩
    · exact not_mem_addSphericalSpectrum_zmod_of_even_of_succ_dvd (by omega) hn2 hev hdvd hn
    · exact not_mem_addSphericalSpectrum_zmod_of_pow_two_dvd hr hq hn_eq hle hdvd2 hn

/-- **Exact Spherical Spectrum of $\mathbb{Z}_1$**:
`addSphericalSpectrum (ZMod 1) = {n : ℕ | 2 ≤ n}`. -/
theorem addSphericalSpectrum_zmod1 :
    addSphericalSpectrum (ZMod 1) = {n : ℕ | 2 ≤ n} :=
  isAddTotallySphericallyOrderable_of_subsingleton (ZMod 1)

/-- **Exact Spherical Spectrum of $2$-Power Cyclic Groups $\mathbb{Z}_{2^k}$ (`1 ≤ k`)**:
`addSphericalSpectrum (ZMod (2 ^ k)) = {n : ℕ | (3 ≤ n ∧ Odd n) ∨ 2 ^ k < n}`. -/
theorem addSphericalSpectrum_zmod_pow_two {k : ℕ} (hk1 : 1 ≤ k) :
    addSphericalSpectrum (ZMod (2 ^ k)) = {n : ℕ | (3 ≤ n ∧ Odd n) ∨ 2 ^ k < n} := by
  have hm2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
    simpa using this
  obtain ⟨hsub_lo, hsub_hi⟩ := addSphericalSpectrum_zmod_subset_and_superset hm2
  refine Set.Subset.antisymm (fun n hn ↦ ?_) hsub_lo
  obtain ⟨hn3, hev_obs⟩ := hsub_hi hn
  rcases Nat.even_or_odd n with hev | hodd
  · refine Or.inr ?_
    by_contra hle
    push Not at hle
    obtain ⟨r, q, hr1, hqodd, hn_eq⟩ := exists_odd_mul_pow_two_of_even (by omega) hev
    have hr_le_k : r ≤ k := by
      by_contra hgt
      have hpow : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hq_pos : 1 ≤ q := by obtain ⟨c, rfl⟩ := hqodd; omega
      have : 2 ^ (k + 1) ≤ n := by
        rw [hn_eq]
        calc 2 ^ (k + 1) ≤ 1 * 2 ^ r := by simpa using hpow
          _ ≤ q * 2 ^ r := Nat.mul_le_mul_right _ hq_pos
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    exact (hev_obs hev).2 r q hr1 hqodd hn_eq hle (Nat.pow_dvd_pow 2 hr_le_k)
  · exact Or.inl ⟨hn3, hodd⟩

/-- **Exact Spherical Spectrum of $\mathbb{Z}_2$** (`Remark \label{rem_Z_m}`, `main.tex:417–418`):
`addSphericalSpectrum (ZMod 2) = {n : ℕ | 3 ≤ n}`. -/
theorem addSphericalSpectrum_zmod2 :
    addSphericalSpectrum (ZMod 2) = {n : ℕ | 3 ≤ n} := by
  have h : addSphericalSpectrum (ZMod 2) = {n : ℕ | (3 ≤ n ∧ Odd n) ∨ 2 < n} :=
    addSphericalSpectrum_zmod_pow_two (k := 1) le_rfl
  rw [h]
  ext n
  change ((3 ≤ n ∧ Odd n) ∨ 2 < n) ↔ 3 ≤ n
  refine ⟨fun h1 ↦ by rcases h1 with ⟨hn3, _⟩ | hgt <;> omega, fun hn3 ↦ ?_⟩
  rcases eq_or_lt_of_le hn3 with rfl | hgt
  · exact Or.inl ⟨le_rfl, by decide⟩
  · exact Or.inr (by omega)

/-- **Exact Spherical Spectrum of $\mathbb{Z}_3$** (`Remark \label{rem_Z_m}`, `main.tex:417–418`):
`addSphericalSpectrum (ZMod 3) = {n : ℕ | 3 ≤ n}`. -/
theorem addSphericalSpectrum_zmod3 :
    addSphericalSpectrum (ZMod 3) = {n : ℕ | 3 ≤ n} := by
  obtain ⟨hlo, hhi⟩ := addSphericalSpectrum_zmod_subset_and_superset (m := 3) (by omega)
  refine Set.Subset.antisymm (fun n hn ↦ (hhi hn).1) fun n hn3 ↦ hlo ?_
  dsimp at hn3 ⊢
  rcases eq_or_lt_of_le hn3 with rfl | hgt
  · exact Or.inl ⟨le_rfl, by decide⟩
  · exact Or.inr hgt

/-- **Exact Spherical Spectrum of $\mathbb{Z}_4$** (`Remark \label{rem_Z_m}`, `main.tex:428–429`):
`addSphericalSpectrum (ZMod 4) = {n : ℕ | 3 ≤ n ∧ n ≠ 4}`. -/
theorem addSphericalSpectrum_zmod4 :
    addSphericalSpectrum (ZMod 4) = {n : ℕ | 3 ≤ n ∧ n ≠ 4} := by
  have h : addSphericalSpectrum (ZMod 4) = {n : ℕ | (3 ≤ n ∧ Odd n) ∨ 4 < n} :=
    addSphericalSpectrum_zmod_pow_two (k := 2) (by omega)
  rw [h]
  ext n
  change ((3 ≤ n ∧ Odd n) ∨ 4 < n) ↔ 3 ≤ n ∧ n ≠ 4
  constructor
  · rintro (⟨hn3, hodd⟩ | hgt)
    · refine ⟨hn3, ?_⟩
      rintro rfl
      exact absurd hodd (by decide)
    · omega
  · rintro ⟨hn3, hne4⟩
    by_cases hn3_eq : n = 3
    · subst hn3_eq; exact Or.inl ⟨le_rfl, by decide⟩
    · exact Or.inr (by omega)

/-- **Exact Spherical Spectrum of $\mathbb{Z}_5$** (refuting `Theorem \label{th_Z_m}` at $m = 5$):
`addSphericalSpectrum (ZMod 5) = {n : ℕ | 3 ≤ n ∧ n ≠ 4}`. -/
theorem addSphericalSpectrum_zmod5 :
    addSphericalSpectrum (ZMod 5) = {n : ℕ | 3 ≤ n ∧ n ≠ 4} := by
  obtain ⟨hlo, hhi⟩ := addSphericalSpectrum_zmod_subset_and_superset (m := 5) (by omega)
  refine Set.Subset.antisymm (fun n hn ↦ ?_) fun n ⟨hn3, hne4⟩ ↦ hlo ?_
  · obtain ⟨hn3, hev_obs⟩ := hhi hn
    refine ⟨hn3, ?_⟩
    rintro rfl
    exact (hev_obs (by decide)).1 (by decide)
  · by_cases hn5 : n ≤ 5
    · have : n = 3 ∨ n = 5 := by omega
      rcases this with rfl | rfl <;> exact Or.inl ⟨by omega, by decide⟩
    · exact Or.inr (by omega)

/-- **Exact Spherical Spectrum of $\mathbb{Z}_6$**:
`addSphericalSpectrum (ZMod 6) = {n : ℕ | 3 ≤ n ∧ n ≠ 6}`. -/
theorem addSphericalSpectrum_zmod6 :
    addSphericalSpectrum (ZMod 6) = {n : ℕ | 3 ≤ n ∧ n ≠ 6} := by
  obtain ⟨hlo, hhi⟩ := addSphericalSpectrum_zmod_subset_and_superset (m := 6) (by omega)
  refine Set.Subset.antisymm (fun n hn ↦ ?_) fun n ⟨hn3, hne6⟩ ↦ ?_
  · refine ⟨(hhi hn).1, ?_⟩
    rintro rfl
    exact not_mem_addSphericalSpectrum_self_of_even (by omega) (by decide) hn
  · by_cases hn4 : n = 4
    · subst hn4; exact mem_addSphericalSpectrum_four_zmod6
    · refine hlo ?_
      by_cases hn6 : n ≤ 6
      · have : n = 3 ∨ n = 5 := by omega
        rcases this with rfl | rfl <;> exact Or.inl ⟨by omega, by decide⟩
      · exact Or.inr (by omega)

/-- **Exact Spherical Spectrum of $\mathbb{Z}_7$**:
`addSphericalSpectrum (ZMod 7) = {n : ℕ | 3 ≤ n ∧ n ≠ 6}`. -/
theorem addSphericalSpectrum_zmod7 :
    addSphericalSpectrum (ZMod 7) = {n : ℕ | 3 ≤ n ∧ n ≠ 6} := by
  obtain ⟨hlo, hhi⟩ := addSphericalSpectrum_zmod_subset_and_superset (m := 7) (by omega)
  refine Set.Subset.antisymm (fun n hn ↦ ?_) fun n ⟨hn3, hne6⟩ ↦ ?_
  · obtain ⟨hn3, hev_obs⟩ := hhi hn
    refine ⟨hn3, ?_⟩
    rintro rfl
    exact (hev_obs (by decide)).1 (by decide)
  · by_cases hn4 : n = 4
    · subst hn4; exact mem_addSphericalSpectrum_four_zmod7
    · refine hlo ?_
      by_cases hn7 : n ≤ 7
      · have : n = 3 ∨ n = 5 ∨ n = 7 := by omega
        rcases this with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by decide⟩
      · exact Or.inr (by omega)

/-- **Exact Spherical Spectrum of $\mathbb{Z}_8$** (refuting `Theorem \label{th_Z_m}` at $m = 8$,
since `6 ∉ Sp_so(ℤ_8)` even though `6 ∤ 8`):
`addSphericalSpectrum (ZMod 8) = {n : ℕ | 3 ≤ n ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8}`. -/
theorem addSphericalSpectrum_zmod8 :
    addSphericalSpectrum (ZMod 8) = {n : ℕ | 3 ≤ n ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8} := by
  have h : addSphericalSpectrum (ZMod 8) = {n : ℕ | (3 ≤ n ∧ Odd n) ∨ 8 < n} :=
    addSphericalSpectrum_zmod_pow_two (k := 3) (by omega)
  rw [h]
  ext n
  change ((3 ≤ n ∧ Odd n) ∨ 8 < n) ↔ 3 ≤ n ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8
  constructor
  · rintro (⟨hn3, hodd⟩ | hgt)
    · refine ⟨hn3, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hodd (by decide))
    · omega
  · rintro ⟨hn3, h4, h6, h8⟩
    by_cases hn_le : n ≤ 8
    · have : n = 3 ∨ n = 5 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by decide⟩
    · exact Or.inr (by omega)

end Papers.arxiv_2407_13600
