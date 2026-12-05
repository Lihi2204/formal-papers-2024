module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Barbieri, Kamilla Rekvényi,
   "Elementary proofs of the diameter bounds for the power graphs", arXiv:2411.05429,
   https://arxiv.org/abs/2411.05429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Complement
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Diameter Sharpness Witnesses and Direct-Product Counterexample

This module formalizes concrete diameter sharpness witnesses and the direct-product diameter `2`
counterexample accompanying `arXiv:2411.05429v1` (`arXiv:2411.05429`, Marco Barbieri and Kamilla
Rekvényi, *Elementary proofs of the diameter bounds for the power graphs*) under standard Lean
axioms:

1. **Sharpness of diameter `3` (`main.tex:85`)**:
   `Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 12))` and
   `Group.nonIsolatedEnhancedPowerGraphCompl SemidirectProductC6C4` ($C_6 \rtimes_{-1} C_4$,
   order `24`) are connected of extended and integer diameter `3`.
2. **Direct-product diameter `2` counterexample (`main.tex:85`)**: at `p = 2, r = 3`, both
   `Group.nonIsolatedEnhancedPowerGraphCompl` and `Group.nonIsolatedPowerGraphCompl` on
   `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_{pr} \times C_{p^2}$) are connected
   of diameter `2` rather than `3`.

## Main declarations

- `Papers.arxiv_2411_05429.ediam_nonIsolatedPowerGraphCompl_zmod_twelve`,
  `Papers.arxiv_2411_05429.diam_nonIsolatedPowerGraphCompl_zmod_twelve`,
  `Papers.arxiv_2411_05429.connected_nonIsolatedPowerGraphCompl_zmod_twelve`.
- `Papers.arxiv_2411_05429.semidirectC6C4Act`,
  `Papers.arxiv_2411_05429.semidirectC6C4Act_def`,
  `Papers.arxiv_2411_05429.semidirectC6C4Act_apply`,
  `Papers.arxiv_2411_05429.SemidirectProductC6C4`,
  `Papers.arxiv_2411_05429.ediam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4`,
  `Papers.arxiv_2411_05429.diam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4`,
  `Papers.arxiv_2411_05429.connected_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4`.
- `Papers.arxiv_2411_05429.ediam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4`,
  `Papers.arxiv_2411_05429.diam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4`,
  `Papers.arxiv_2411_05429.connected_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4`,
  `Papers.arxiv_2411_05429.ediam_nonIsolatedPowerGraphCompl_c6_prod_c4`,
  `Papers.arxiv_2411_05429.diam_nonIsolatedPowerGraphCompl_c6_prod_c4`,
  `Papers.arxiv_2411_05429.connected_nonIsolatedPowerGraphCompl_c6_prod_c4`.

## Source correspondence

- `main.tex` (`arXiv:2411.05429v1`, `main.tex:85`): sharpness of
  diameter `3` for `\label{thm:main}` and `\label{corollary}`, and the diameter `2` discrepancy
  on $C_{pr} \times C_{p^2}$.

## Formalization Notes

Documents one localized example discrepancy in `arXiv:2411.05429v1` (while `\label{thm:main}`
and `\label{corollary}` hold unconditionally): `main.tex:85` states that $C_{pr} \times C_{p^2}$
has complement diameter `3` for distinct primes $p, r$; at $p = 2, r = 3$ ($C_6 \times C_4$),
both non-isolated complements have diameter `2`, whereas $C_6 \rtimes_{-1} C_4$ and $C_{12}$
attain diameter `3`.
-/

public section

namespace Papers.arxiv_2411_05429

/-! ### Private Graph-Diameter and Cyclic-Order Helpers -/

section PrivateHelpers

private lemma nonIsolatedPower_adj_iff {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInPowerGraphCompl g}} :
    (Group.nonIsolatedPowerGraphCompl G).Adj x y ↔ ((Group.powerGraph G)ᶜ).Adj x.1 y.1 := by
  simp only [Group.nonIsolatedPowerGraphCompl_adj, SimpleGraph.compl_adj, Group.powerGraph_adj,
    not_and, not_or]
  exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne, fun _ ↦ ⟨h1, h2⟩⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩⟩

private lemma nonIsolatedEnhanced_adj_iff {G : Type*} [Group G]
    {x y : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}} :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Adj x y ↔
      ((Group.enhancedPowerGraph G)ᶜ).Adj x.1 y.1 := by
  simp only [Group.nonIsolatedEnhancedPowerGraphCompl_adj, SimpleGraph.compl_adj,
    Group.enhancedPowerGraph_adj, not_and]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩⟩

private lemma connected_of_ediam_eq_nat {V : Type*} {Γ : SimpleGraph V} {n : ℕ}
    (v : V) (h : Γ.ediam = n) : Γ.Connected :=
  have : Nonempty V := ⟨v⟩
  SimpleGraph.connected_of_ediam_ne_top (by rw [h]; exact ENat.natCast_ne_top n)

private lemma ediam_le_three_of_two_hubs {V : Type*} {Γ : SimpleGraph V} {a b : V}
    (hab : Γ.Adj a b) (hcover : ∀ x : V, (Γ.Adj x a ∨ x = a) ∨ (Γ.Adj x b ∨ x = b)) :
    Γ.ediam ≤ 3 := by
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  have h1 : ∀ z, Γ.edist z a ≤ 1 ∨ Γ.edist z b ≤ 1 := fun z ↦ by
    simpa only [SimpleGraph.edist_le_one_iff_adj_or_eq] using hcover z
  have hab' : Γ.edist a b = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hab
  have hsame {c : V} (hx : Γ.edist x c ≤ 1) (hy : Γ.edist y c ≤ 1) : Γ.edist x y ≤ 3 :=
    le_trans (le_trans (by rw [SimpleGraph.edist_comm (u := y)]; exact Γ.edist_triangle)
      (add_le_add hx hy)) (by decide)
  have hcross {c₁ c₂ : V} (hc : Γ.edist c₁ c₂ = 1)
      (hx : Γ.edist x c₁ ≤ 1) (hy : Γ.edist y c₂ ≤ 1) : Γ.edist x y ≤ 3 := by
    have hy' : Γ.edist c₂ y ≤ 1 := by rwa [SimpleGraph.edist_comm]
    have h2 : Γ.edist c₁ y ≤ 1 + 1 :=
      le_trans Γ.edist_triangle (add_le_add (le_of_eq hc) hy')
    exact le_trans Γ.edist_triangle (add_le_add hx h2)
  rcases h1 x with hxa | hxb <;> rcases h1 y with hya | hyb
  · exact hsame hxa hya
  · exact hcross hab' hxa hyb
  · exact hcross (by rw [SimpleGraph.edist_comm, hab']) hxb hya
  · exact hsame hxb hyb

private lemma three_le_ediam_of_no_common_neighbor {V : Type*} {Γ : SimpleGraph V} (u v : V)
    (hne : u ≠ v) (hnadj : ¬ Γ.Adj u v) (hcn : ∀ w : V, ¬ (Γ.Adj u w ∧ Γ.Adj w v)) :
    3 ≤ Γ.ediam := by
  have hempty : Γ.commonNeighbors u v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hcn w ⟨hw.1, hw.2.symm⟩
  have hlt : 2 < Γ.edist u v := SimpleGraph.two_lt_edist_iff.mpr ⟨hne, hnadj, hempty⟩
  exact le_trans (Order.add_one_le_of_lt hlt) SimpleGraph.edist_le_ediam

private lemma two_le_ediam_of_ne_of_not_adj {V : Type*} {Γ : SimpleGraph V} (u v : V)
    (hne : u ≠ v) (hnadj : ¬ Γ.Adj u v) : 2 ≤ Γ.ediam := by
  have h0 : Γ.edist u v ≠ 0 := mt SimpleGraph.edist_eq_zero_iff.mp hne
  have h1 : Γ.edist u v ≠ 1 := mt SimpleGraph.edist_eq_one_iff_adj.mp hnadj
  exact le_trans (Order.add_one_le_of_lt
    (lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0)) h1.symm))
    SimpleGraph.edist_le_ediam

private lemma edist_le_two_of_adj {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (h : Γ.Adj u v) : Γ.edist u v ≤ 2 :=
  le_trans (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr h)) (by decide)

private lemma edist_le_two_of_adj_adj {V : Type*} {Γ : SimpleGraph V} {u : V} (w : V) {v : V}
    (huw : Γ.Adj u w) (hwv : Γ.Adj w v) : Γ.edist u v ≤ 2 := by
  have h := Γ.edist_triangle (u := u) (v := w) (w := v)
  rwa [SimpleGraph.edist_eq_one_iff_adj.mpr huw, SimpleGraph.edist_eq_one_iff_adj.mpr hwv] at h

private lemma exists_fin_pow_eq_zpow {G : Type*} [Group G] {z : G} {n : ℕ} (hn : 0 < n)
    (hz : z ^ n = 1) (k : ℤ) : ∃ r : Fin n, z ^ r.val = z ^ k := by
  have hnn : (0 : ℤ) ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
  have hlt : (k % (n : ℤ)).toNat < n := by
    have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n); omega
  refine ⟨⟨(k % (n : ℤ)).toNat, hlt⟩, ?_⟩
  have hk : k = ((k % (n : ℤ)).toNat : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
    rw [Int.toNat_of_nonneg hnn]; exact (Int.emod_add_mul_ediv k (n : ℤ)).symm
  conv_rhs => rw [hk]
  rw [zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hz, one_zpow, mul_one]

private lemma ofAdd_mem_zpowers_iff {n : ℕ} [NeZero n] {a b : ZMod n} :
    Multiplicative.ofAdd a ∈ Subgroup.zpowers (Multiplicative.ofAdd b) ↔
      Nat.gcd b.val n ∣ a.val := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨(q : ℤ) * Nat.gcdA b.val n, ?_⟩⟩
  · have hsmul : k • b = a :=
      Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using hk)
    have hcast : ((a.val : ℤ) : ZMod n) = ((k * (b.val : ℤ) : ℤ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← zsmul_eq_mul, hsmul]
    have hd_b : ((Nat.gcd b.val n : ℕ) : ℤ) ∣ k * (b.val : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b.val n)) k
    have hd_n : ((Nat.gcd b.val n : ℕ) : ℤ) ∣ k * (b.val : ℤ) - (a.val : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b.val n))
        ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast)
    exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hd_b hd_n)
  · have hbez : (a.val : ℤ) =
        ((q : ℤ) * Nat.gcdA b.val n) * b.val + ((q : ℤ) * Nat.gcdB b.val n) * n := by
      have hg := Nat.gcd_eq_gcd_ab b.val n; push_cast [hq]; rw [hg]; ring
    have hmod : a = ((q : ℤ) * Nat.gcdA b.val n) • b := by
      simpa [zsmul_eq_mul, ZMod.natCast_zmod_val] using congr_arg (Int.cast : ℤ → ZMod n) hbez
    simpa [← ofAdd_zsmul] using congr_arg Multiplicative.ofAdd hmod.symm

private lemma zmod_powerGraph_compl_adj_iff {n : ℕ} [NeZero n] {a b : ZMod n} :
    ((Group.powerGraph (Multiplicative (ZMod n)))ᶜ).Adj
        (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      a ≠ b ∧ ¬ (Nat.gcd b.val n ∣ a.val) ∧ ¬ (Nat.gcd a.val n ∣ b.val) := by
  simp only [SimpleGraph.compl_adj, Group.powerGraph_adj, ofAdd_mem_zpowers_iff,
    not_and, not_or]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne, fun _ ↦ ⟨h1, h2⟩⟩⟩

end PrivateHelpers

/-! ### 1. Sharpness Witness on `Multiplicative (ZMod 12)` (`nonIsolatedPowerGraphCompl`) -/

section ZModTwelveSharpness

private abbrev V12 := {g : Multiplicative (ZMod 12) // Group.IsNonIsolatedInPowerGraphCompl g}

private lemma zmod12_nonIso {a b : ZMod 12}
    (h : a ≠ b ∧ ¬ (Nat.gcd b.val 12 ∣ a.val) ∧ ¬ (Nat.gcd a.val 12 ∣ b.val)) :
    Group.IsNonIsolatedInPowerGraphCompl (Multiplicative.ofAdd a) :=
  ⟨Multiplicative.ofAdd b, zmod_powerGraph_compl_adj_iff.mpr h⟩

private lemma zmod12_ediam_le_three :
    (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 12))).ediam ≤ 3 := by
  let v₃ : V12 := ⟨Multiplicative.ofAdd 3, zmod12_nonIso (b := 4) (by decide)⟩
  let v₄ : V12 := ⟨Multiplicative.ofAdd 4, zmod12_nonIso (b := 3) (by decide)⟩
  refine ediam_le_three_of_two_hubs (a := v₃) (b := v₄)
    (nonIsolatedPower_adj_iff.mpr (zmod_powerGraph_compl_adj_iff.mpr (by decide))) fun x ↦ ?_
  obtain ⟨g, ⟨h, hh⟩⟩ := x
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
  obtain ⟨-, hb, ha⟩ := zmod_powerGraph_compl_adj_iff.mp hh
  have hnot_iso : a ≠ 0 ∧ Nat.gcd a.val 12 ≠ 1 :=
    ⟨fun h0 ↦ hb (h0 ▸ by simp), fun hg1 ↦ ha (hg1 ▸ Nat.one_dvd b.val)⟩
  have hhub :=
    (by decide : ∀ x : ZMod 12, x ≠ 0 ∧ Nat.gcd x.val 12 ≠ 1 →
      ((x ≠ 3 ∧ ¬ (Nat.gcd (3 : ZMod 12).val 12 ∣ x.val) ∧
          ¬ (Nat.gcd x.val 12 ∣ (3 : ZMod 12).val)) ∨ x = 3) ∨
      ((x ≠ 4 ∧ ¬ (Nat.gcd (4 : ZMod 12).val 12 ∣ x.val) ∧
          ¬ (Nat.gcd x.val 12 ∣ (4 : ZMod 12).val)) ∨ x = 4)) a hnot_iso
  rcases hhub with (h3 | rfl) | (h4 | rfl)
  · exact Or.inl (Or.inl (nonIsolatedPower_adj_iff.mpr (zmod_powerGraph_compl_adj_iff.mpr h3)))
  · exact Or.inl (Or.inr (Subtype.ext rfl))
  · exact Or.inr (Or.inl (nonIsolatedPower_adj_iff.mpr (zmod_powerGraph_compl_adj_iff.mpr h4)))
  · exact Or.inr (Or.inr (Subtype.ext rfl))

private lemma zmod12_three_le_ediam :
    3 ≤ (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 12))).ediam := by
  refine three_le_ediam_of_no_common_neighbor
    ⟨Multiplicative.ofAdd 6, zmod12_nonIso (b := 4) (by decide)⟩
    ⟨Multiplicative.ofAdd 2, zmod12_nonIso (b := 3) (by decide)⟩
    (fun h ↦ absurd (Multiplicative.ofAdd.injective (congr_arg Subtype.val h :
      Multiplicative.ofAdd (6 : ZMod 12) = Multiplicative.ofAdd 2)) (by decide))
    (by rw [nonIsolatedPower_adj_iff, zmod_powerGraph_compl_adj_iff]; decide)
    fun ⟨wval, _⟩ ⟨huw, hwv⟩ ↦ by
      obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective wval
      rw [nonIsolatedPower_adj_iff, zmod_powerGraph_compl_adj_iff] at huw hwv
      exact (by decide : ∀ c : ZMod 12,
        ¬ ((6 ≠ c ∧ ¬ (Nat.gcd c.val 12 ∣ (6 : ZMod 12).val) ∧
              ¬ (Nat.gcd (6 : ZMod 12).val 12 ∣ c.val)) ∧
           (c ≠ 2 ∧ ¬ (Nat.gcd (2 : ZMod 12).val 12 ∣ c.val) ∧
              ¬ (Nat.gcd c.val 12 ∣ (2 : ZMod 12).val)))) c ⟨huw, hwv⟩

/-- The non-isolated power graph complement of `Multiplicative (ZMod 12)` has extended diameter
equal to `3`, witnessing sharpness of the general upper bound `3` for finite groups. -/
theorem ediam_nonIsolatedPowerGraphCompl_zmod_twelve :
    (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 12))).ediam = 3 :=
  le_antisymm zmod12_ediam_le_three zmod12_three_le_ediam

/-- The non-isolated power graph complement of `Multiplicative (ZMod 12)` has integer diameter
equal to `3`. -/
theorem diam_nonIsolatedPowerGraphCompl_zmod_twelve :
    (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 12))).diam = 3 := by
  rw [SimpleGraph.diam, ediam_nonIsolatedPowerGraphCompl_zmod_twelve]; rfl

/-- The non-isolated power graph complement of `Multiplicative (ZMod 12)` is connected. -/
theorem connected_nonIsolatedPowerGraphCompl_zmod_twelve :
    (Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 12))).Connected :=
  connected_of_ediam_eq_nat (n := 3)
    ⟨Multiplicative.ofAdd 3, zmod12_nonIso (b := 4) (by decide)⟩
    ediam_nonIsolatedPowerGraphCompl_zmod_twelve

end ZModTwelveSharpness

/-! ### 2. Sharpness Witness on $C_6 \rtimes_{-1} C_4$ (`nonIsolatedEnhancedPowerGraphCompl`) -/

section SemidirectSharpness

/-- Group homomorphism `Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 6))` acting
trivially on even residues and by group inversion `MulEquiv.inv` on odd residues. -/
def semidirectC6C4Act : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 6)) where
  toFun b :=
    if (Multiplicative.toAdd b).val % 2 = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 6))
  map_one' := rfl
  map_mul' b₁ b₂ := by
    let x : ZMod 4 := Multiplicative.toAdd b₁
    let y : ZMod 4 := Multiplicative.toAdd b₂
    have hpar : (x + y).val % 2 = (x.val + y.val) % 2 := by
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
    have hinv : MulEquiv.inv (Multiplicative (ZMod 6)) *
        MulEquiv.inv (Multiplicative (ZMod 6)) = 1 := MulEquiv.ext fun a ↦ inv_inv a
    change (if (x + y).val % 2 = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 6))) =
      (if x.val % 2 = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 6))) *
        (if y.val % 2 = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 6)))
    rw [hpar]
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with hy | hy <;>
      simp [hx, hy, Nat.add_mod, hinv]

/-- Defining formula for `semidirectC6C4Act`. -/
lemma semidirectC6C4Act_def (b : Multiplicative (ZMod 4)) :
    semidirectC6C4Act b =
      if (Multiplicative.toAdd b).val % 2 = 0 then 1
      else MulEquiv.inv (Multiplicative (ZMod 6)) := by rfl

/-- Evaluation formula for `semidirectC6C4Act`. -/
@[simp]
theorem semidirectC6C4Act_apply (b : Multiplicative (ZMod 4)) (a : Multiplicative (ZMod 6)) :
    semidirectC6C4Act b a = if (Multiplicative.toAdd b).val % 2 = 0 then a else a⁻¹ := by
  rw [semidirectC6C4Act_def]; split_ifs <;> rfl

/-- The non-abelian semidirect product `Multiplicative (ZMod 6) ⋊ Multiplicative (ZMod 4)` of
order `24`, where a generator of `Multiplicative (ZMod 4)` inverts `Multiplicative (ZMod 6)`. -/
abbrev SemidirectProductC6C4 : Type :=
  Multiplicative (ZMod 6) ⋊[semidirectC6C4Act] Multiplicative (ZMod 4)

private abbrev V24 :=
  {g : SemidirectProductC6C4 // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}

private def mk24 (a : ZMod 6) (b : ZMod 4) : SemidirectProductC6C4 :=
  ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd b⟩

private lemma mk24_surjective (x : SemidirectProductC6C4) :
    ∃ (a : ZMod 6) (b : ZMod 4), x = mk24 a b :=
  ⟨Multiplicative.toAdd x.left, Multiplicative.toAdd x.right, rfl⟩

private lemma mk24_inj {a₁ a₂ : ZMod 6} {b₁ b₂ : ZMod 4} :
    mk24 a₁ b₁ = mk24 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by simp [mk24, SemidirectProduct.ext_iff]

private lemma mk24_mul (a₁ : ZMod 6) (b₁ : ZMod 4) (a₂ : ZMod 6) (b₂ : ZMod 4) :
    mk24 a₁ b₁ * mk24 a₂ b₂ =
      mk24 (if b₁.val % 2 = 0 then a₁ + a₂ else a₁ - a₂) (b₁ + b₂) := by
  ext
  · simp only [mk24, SemidirectProduct.mul_left, semidirectC6C4Act_apply, toAdd_ofAdd]
    split_ifs <;> simp [sub_eq_add_neg, ← ofAdd_neg, ← ofAdd_add]
  · simp [mk24, ← ofAdd_add]

private lemma mk24_sq_of_odd (a : ZMod 6) {b : ZMod 4} (hb : b.val % 2 = 1) :
    mk24 a b ^ 2 = mk24 0 2 := by
  rw [sq, mk24_mul]
  simp [hb, (by decide : ∀ x : ZMod 4, x.val % 2 = 1 → x + x = 2) b hb]

private lemma mk24_mem_zpowers_odd {x : SemidirectProductC6C4} {a : ZMod 6} {b : ZMod 4}
    (hb : b.val % 2 = 1) (hx : x ∈ Subgroup.zpowers (mk24 a b)) :
    x = mk24 0 0 ∨ x = mk24 a b ∨ x = mk24 0 2 ∨ x = mk24 a (b + 2) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hpow4 : mk24 a b ^ 4 = 1 := by
    have h4 : mk24 a b ^ 4 = (mk24 a b ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, mk24_sq_of_odd a hb, sq, mk24_mul]; decide
  obtain ⟨r, hr⟩ := exists_fin_pow_eq_zpow (by decide : 0 < 4) hpow4 k
  rw [← hr]
  rcases (by decide : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) r with
    rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (pow_one _))
  · exact Or.inr (Or.inr (Or.inl (mk24_sq_of_odd a hb)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [show (3 : Fin 4).val = 2 + 1 from rfl, pow_add, pow_one, mk24_sq_of_odd a hb, mk24_mul]
    simp [show (2 : ZMod 4).val % 2 = 0 by decide, add_comm]

private lemma mk24_pow_of_even (a : ZMod 6) {b : ZMod 4} (hb : b.val % 2 = 0) (m : ℕ) :
    mk24 a b ^ m = mk24 (m • a) (m • b) := by
  have hev (k : ℕ) : (k • b).val % 2 = 0 := by
    have hm : (k • b).val = (k * b.val) % 4 := by
      rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hm, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mul_mod, hb, mul_zero]; rfl
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, mk24_mul, hev m, succ_nsmul, succ_nsmul]; simp

private lemma mk24_mem_zpowers_of_even {a₁ a₂ : ZMod 6} {b₁ b₂ : ZMod 4}
    (hb : b₂.val % 2 = 0) (m : ℕ) (ha : m • a₂ = a₁) (hb' : m • b₂ = b₁) :
    mk24 a₁ b₁ ∈ Subgroup.zpowers (mk24 a₂ b₂) :=
  Subgroup.mem_zpowers_iff.mpr
    ⟨(m : ℤ), by rw [zpow_natCast, mk24_pow_of_even a₂ hb m, ha, hb']⟩

private lemma mk24_mem_zpowers_even {x : SemidirectProductC6C4} {a : ZMod 6} {b : ZMod 4}
    (hb : b.val % 2 = 0) (hx : x ∈ Subgroup.zpowers (mk24 a b)) :
    ∃ r : Fin 6, x = mk24 (r.val • a) (r.val • b) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hpow6 : mk24 a b ^ 6 = 1 := by
    rw [mk24_pow_of_even a hb 6,
      show (6 : ℕ) • a = 0 by simp [nsmul_eq_mul, show (6 : ZMod 6) = 0 from rfl],
      (by decide : ∀ x : ZMod 4, x.val % 2 = 0 → (6 : ℕ) • x = 0) b hb]; rfl
  obtain ⟨r, hr⟩ := exists_fin_pow_eq_zpow (by decide : 0 < 6) hpow6 k
  exact ⟨r, by rw [← hr, mk24_pow_of_even a hb]⟩

private lemma semidirect_adj_zero_one_of_left_ne_zero {a : ZMod 6} (ha : a ≠ 0) (b : ZMod 4) :
    ((Group.enhancedPowerGraph SemidirectProductC6C4)ᶜ).Adj (mk24 a b) (mk24 0 1) := by
  rw [SimpleGraph.compl_adj, Group.enhancedPowerGraph_adj, not_and]
  refine ⟨fun h ↦ ha (mk24_inj.mp h).1, fun _ ⟨z, hx, h01⟩ ↦ ?_⟩
  obtain ⟨za, zb, rfl⟩ := mk24_surjective z
  rcases Nat.mod_two_eq_zero_or_one zb.val with hzb | hzb
  · obtain ⟨r, hr⟩ := mk24_mem_zpowers_even hzb h01
    exact (by decide : ∀ (x : ZMod 4) (r : Fin 6), x.val % 2 = 0 → r.val • x ≠ 1)
      zb r hzb (mk24_inj.mp hr).2.symm
  · have hza0 : za = 0 := by
      rcases mk24_mem_zpowers_odd hzb h01 with h | h | h | h <;>
        first | exact (mk24_inj.mp h).1.symm | exact absurd (mk24_inj.mp h).2 (by decide)
    rcases mk24_mem_zpowers_odd hzb (hza0 ▸ hx) with h | h | h | h <;>
      exact ha (mk24_inj.mp h).1

private lemma semidirect_adj_three_zero_of_left_zero {c : ZMod 4} (hc : c ≠ 0) :
    ((Group.enhancedPowerGraph SemidirectProductC6C4)ᶜ).Adj (mk24 0 c) (mk24 3 0) := by
  rw [SimpleGraph.compl_adj, Group.enhancedPowerGraph_adj, not_and]
  refine ⟨fun h ↦ absurd (mk24_inj.mp h).1 (by decide), fun _ ⟨z, hc_mem, h30⟩ ↦ ?_⟩
  obtain ⟨za, zb, rfl⟩ := mk24_surjective z
  rcases Nat.mod_two_eq_zero_or_one zb.val with hzb | hzb
  · obtain ⟨r₁, hr₁⟩ := mk24_mem_zpowers_even hzb hc_mem
    obtain ⟨r₂, hr₂⟩ := mk24_mem_zpowers_even hzb h30
    rcases (by decide : ∀ x : ZMod 4, x.val % 2 = 0 → x = 0 ∨ x = 2) zb hzb with rfl | rfl
    · have hc0 := (mk24_inj.mp hr₁).2.symm; rw [smul_zero] at hc0; exact hc hc0.symm
    · exact (by decide : ∀ (x : ZMod 6) (r : Fin 6),
        ¬ (r.val • x = 3 ∧ r.val • (2 : ZMod 4) = 0)) za r₂
        ⟨(mk24_inj.mp hr₂).1.symm, (mk24_inj.mp hr₂).2.symm⟩
  · have hodd := (by decide : ∀ x : ZMod 4, x.val % 2 = 1 → x ≠ 0 ∧ x + 2 ≠ 0) zb hzb
    rcases mk24_mem_zpowers_odd hzb h30 with h | h | h | h <;>
      first | exact absurd (mk24_inj.mp h).1 (by decide)
            | exact hodd.1 (mk24_inj.mp h).2.symm | exact hodd.2 (mk24_inj.mp h).2.symm

private lemma semidirect_ediam_le_three :
    (Group.nonIsolatedEnhancedPowerGraphCompl SemidirectProductC6C4).ediam ≤ 3 := by
  have hadj := semidirect_adj_three_zero_of_left_zero (c := 1) (by decide)
  refine ediam_le_three_of_two_hubs
    (a := (⟨mk24 0 1, ⟨mk24 3 0, hadj⟩⟩ : V24)) (b := ⟨mk24 3 0, ⟨mk24 0 1, hadj.symm⟩⟩)
    (nonIsolatedEnhanced_adj_iff.mpr hadj) fun x ↦ ?_
  obtain ⟨a, b, hx⟩ := mk24_surjective x.1
  by_cases ha : a = 0
  · refine Or.inr (Or.inl (nonIsolatedEnhanced_adj_iff.mpr ?_))
    rw [hx, ha]
    exact semidirect_adj_three_zero_of_left_zero fun h0 ↦ x.2.ne_one (by rw [hx, ha, h0]; rfl)
  · exact Or.inl (Or.inl (nonIsolatedEnhanced_adj_iff.mpr
      (hx ▸ semidirect_adj_zero_one_of_left_ne_zero ha b)))

private lemma semidirect_three_le_ediam :
    3 ≤ (Group.nonIsolatedEnhancedPowerGraphCompl SemidirectProductC6C4).ediam := by
  refine three_le_ediam_of_no_common_neighbor
    (⟨mk24 0 2, ⟨mk24 3 0, semidirect_adj_three_zero_of_left_zero (by decide)⟩⟩ : V24)
    ⟨mk24 2 0, ⟨mk24 0 1, semidirect_adj_zero_one_of_left_ne_zero (by decide) 0⟩⟩
    (fun h ↦ absurd (mk24_inj.mp (congr_arg Subtype.val h : mk24 0 2 = mk24 2 0)).1 (by decide))
    (by
      rw [Group.nonIsolatedEnhancedPowerGraphCompl_adj]; rintro ⟨-, hno⟩
      exact hno ⟨mk24 2 2, mk24_mem_zpowers_of_even (by decide) 3 (by decide) (by decide),
        mk24_mem_zpowers_of_even (by decide) 4 (by decide) (by decide)⟩)
    fun w ⟨huw, hwv⟩ ↦ ?_
  obtain ⟨a, b, hw_eq⟩ := mk24_surjective w.1
  rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb
  · rw [Group.nonIsolatedEnhancedPowerGraphCompl_adj] at hwv
    refine hwv.2 ?_; rw [hw_eq]
    rcases (by decide : ∀ x : ZMod 4, x.val % 2 = 0 → x = 0 ∨ x = 2) b hb with rfl | rfl
    · exact ⟨mk24 1 0,
        mk24_mem_zpowers_of_even (by decide) a.val (by simp [nsmul_eq_mul]) (by simp),
        mk24_mem_zpowers_of_even (by decide) 2 (by decide) (by decide)⟩
    · rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
      · exact ⟨mk24 2 2, mk24_mem_zpowers_of_even (by decide) (2 * a.val + 3)
          ((by decide : ∀ x : ZMod 6, x.val % 2 = 0 → (2 * x.val + 3) • (2 : ZMod 6) = x) a ha)
          ((by decide : ∀ x : ZMod 6, x.val % 2 = 0 → (2 * x.val + 3) • (2 : ZMod 4) = 2) a ha),
          mk24_mem_zpowers_of_even (by decide) 4 (by decide) (by decide)⟩
      · exact ⟨mk24 1 2, mk24_mem_zpowers_of_even (by decide) a.val (by simp [nsmul_eq_mul])
          ((by decide : ∀ x : ZMod 6, x.val % 2 = 1 → x.val • (2 : ZMod 4) = 2) a ha),
          mk24_mem_zpowers_of_even (by decide) 2 (by decide) (by decide)⟩
  · rw [Group.nonIsolatedEnhancedPowerGraphCompl_adj] at huw
    exact huw.2 ⟨mk24 a b, Subgroup.mem_zpowers_iff.mpr
      ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]; exact mk24_sq_of_odd a hb⟩,
      by rw [hw_eq]; exact Subgroup.mem_zpowers _⟩

/-- The non-isolated enhanced power graph complement of `SemidirectProductC6C4`
($C_6 \rtimes_{-1} C_4$) has extended diameter equal to `3`, witnessing sharpness of the
general upper bound `3` for finite groups. -/
theorem ediam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4 :
    (Group.nonIsolatedEnhancedPowerGraphCompl SemidirectProductC6C4).ediam = 3 :=
  le_antisymm semidirect_ediam_le_three semidirect_three_le_ediam

/-- The non-isolated enhanced power graph complement of `SemidirectProductC6C4`
($C_6 \rtimes_{-1} C_4$) has integer diameter equal to `3`. -/
theorem diam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4 :
    (Group.nonIsolatedEnhancedPowerGraphCompl SemidirectProductC6C4).diam = 3 := by
  rw [SimpleGraph.diam, ediam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4]; rfl

/-- The non-isolated enhanced power graph complement of `SemidirectProductC6C4`
($C_6 \rtimes_{-1} C_4$) is connected. -/
theorem connected_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4 :
    (Group.nonIsolatedEnhancedPowerGraphCompl SemidirectProductC6C4).Connected :=
  connected_of_ediam_eq_nat (n := 3)
    ⟨mk24 0 1, ⟨mk24 3 0, semidirect_adj_three_zero_of_left_zero (by decide)⟩⟩
    ediam_nonIsolatedEnhancedPowerGraphCompl_semidirect_c6_c4

end SemidirectSharpness

/-! ### 3. Direct-Product Diameter `2` Counterexample on $C_6 \times C_4$ -/

section DirectProductCounterexample

private abbrev ProdC6C4 : Type := Multiplicative (ZMod 6) × Multiplicative (ZMod 4)
private abbrev VE := {g : ProdC6C4 // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}
private abbrev VP := {g : ProdC6C4 // Group.IsNonIsolatedInPowerGraphCompl g}

private def mkP (a : ZMod 6) (b : ZMod 4) : ProdC6C4 :=
  (Multiplicative.ofAdd a, Multiplicative.ofAdd b)

private lemma mkP_surjective (x : ProdC6C4) : ∃ (a : ZMod 6) (b : ZMod 4), x = mkP a b :=
  ⟨Multiplicative.toAdd x.1, Multiplicative.toAdd x.2, rfl⟩

private lemma mkP_inj {a₁ a₂ : ZMod 6} {b₁ b₂ : ZMod 4} :
    mkP a₁ b₁ = mkP a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by simp [mkP]

private lemma mkP_zpow (a : ZMod 6) (b : ZMod 4) (k : ℤ) :
    mkP a b ^ k = mkP (k • a) (k • b) := by simp [mkP, Prod.pow_def, ← ofAdd_zsmul]

private lemma mkP_mem_zpowers {a₁ a₂ : ZMod 6} {b₁ b₂ : ZMod 4} (k : ℤ)
    (ha : k • a₂ = a₁) (hb : k • b₂ = b₁) : mkP a₁ b₁ ∈ Subgroup.zpowers (mkP a₂ b₂) :=
  Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [mkP_zpow, ha, hb]⟩

private lemma mod2_of_odd_zsmul {a za : ZMod 6} {m : ℤ} (ha : a.val % 2 = 1) (hm : m • za = a) :
    (m : ZMod 2) = 1 ∧ (za.cast : ZMod 2) = 1 := by
  have hfa : (a.cast : ZMod 2) = 1 :=
    (by decide : ∀ x : ZMod 6, x.val % 2 = 1 → (x.cast : ZMod 2) = 1) a ha
  have hm2 : (m : ZMod 2) * (za.cast : ZMod 2) = 1 := by
    simpa [zsmul_eq_mul, hfa] using congr_arg (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) hm
  exact (by decide : ∀ x y : ZMod 2, x * y = 1 → x = 1 ∧ y = 1) _ _ hm2

private lemma mkP_adj_zero_one_of_odd {a : ZMod 6} (ha : a.val % 2 = 1) (b : ZMod 4) :
    ((Group.enhancedPowerGraph ProdC6C4)ᶜ).Adj (mkP a b) (mkP 0 1) := by
  rw [SimpleGraph.compl_adj, Group.enhancedPowerGraph_adj, not_and]
  have hne : mkP a b ≠ mkP 0 1 := fun h ↦ by
    have ha0 := (mkP_inj.mp h).1; subst ha0; simp +decide at ha
  refine ⟨hne, fun _ ⟨z, hab, h01⟩ ↦ ?_⟩
  obtain ⟨za, zb, rfl⟩ := mkP_surjective z
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hab
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h01
  rw [mkP_zpow, mkP_inj] at hm hk
  have hk0 : (k : ZMod 2) = 0 := by
    simpa [zsmul_eq_mul, (mod2_of_odd_zsmul ha hm.1).2] using
      congr_arg (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) hk.1
  have h10 : (0 : ZMod 2) = 1 := by
    simpa [zsmul_eq_mul, hk0] using congr_arg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hk.2
  exact zero_ne_one h10

private lemma mkP_adj_of_odd_zero_of_ne_zero (a : ZMod 6) (ha : a.val % 2 = 1)
    (c : ZMod 6) {d : ZMod 4} (hd : d ≠ 0) :
    ((Group.enhancedPowerGraph ProdC6C4)ᶜ).Adj (mkP a 0) (mkP c d) := by
  rw [SimpleGraph.compl_adj, Group.enhancedPowerGraph_adj, not_and]
  refine ⟨fun h ↦ hd (mkP_inj.mp h).2.symm, fun _ ⟨z, ha0, hcd⟩ ↦ ?_⟩
  obtain ⟨za, zb, rfl⟩ := mkP_surjective z
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha0
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcd
  rw [mkP_zpow, mkP_inj] at hm hk
  have hzb0 : zb = 0 :=
    (by decide : ∀ x y : ZMod 4, (x.cast : ZMod 2) = 1 → x * y = 0 → y = 0)
      (m : ZMod 4) zb (by simpa using (mod2_of_odd_zsmul ha hm.1).1)
      (by simpa [zsmul_eq_mul] using hm.2)
  rw [hzb0, smul_zero] at hk; exact hd hk.2.symm

private lemma mkP_adj_30_01 : ((Group.enhancedPowerGraph ProdC6C4)ᶜ).Adj (mkP 3 0) (mkP 0 1) :=
  mkP_adj_zero_one_of_odd (by decide) 0

private lemma mkP_even_zero_not_isNonIsolatedEnhanced {a : ZMod 6} (ha : a.val % 2 = 0) :
    ¬ Group.IsNonIsolatedInEnhancedPowerGraphCompl (mkP a 0) := by
  rintro ⟨y, hy⟩
  rw [SimpleGraph.compl_adj, Group.enhancedPowerGraph_adj, not_and] at hy
  obtain ⟨c, d, rfl⟩ := mkP_surjective y
  refine hy.2 hy.1 ⟨mkP (2 + 3 * c) d,
    mkP_mem_zpowers (2 * (a.val : ℤ))
      ((by decide : ∀ x y : ZMod 6, x.val % 2 = 0 → (2 * (x.val : ℤ)) • (2 + 3 * y) = x) a c ha)
      ((by decide : ∀ (x : ZMod 6) (w : ZMod 4), x.val % 2 = 0 →
          (2 * (x.val : ℤ)) • w = 0) a d ha),
    mkP_mem_zpowers ((9 : ℤ) - 4 * ((c.val % 3 : ℕ) : ℤ))
      ((by decide : ∀ y : ZMod 6, ((9 : ℤ) - 4 * ((y.val % 3 : ℕ) : ℤ)) • (2 + 3 * y) = y) c)
      ((by decide : ∀ (y : ZMod 6) (w : ZMod 4),
          ((9 : ℤ) - 4 * ((y.val % 3 : ℕ) : ℤ)) • w = w) c d)⟩

private lemma c6_prod_c4_enhanced_ediam_le_two :
    (Group.nonIsolatedEnhancedPowerGraphCompl ProdC6C4).ediam ≤ 2 := by
  let w₁ : VE := ⟨mkP 0 1, ⟨mkP 3 0, mkP_adj_30_01.symm⟩⟩
  let w₂ : VE := ⟨mkP 3 0, ⟨mkP 0 1, mkP_adj_30_01⟩⟩
  have hA {x : VE} {a : ZMod 6} {b : ZMod 4} (hx : x.1 = mkP a b) (ha : a.val % 2 = 1) :
      (Group.nonIsolatedEnhancedPowerGraphCompl ProdC6C4).Adj x w₁ :=
    nonIsolatedEnhanced_adj_iff.mpr (hx ▸ mkP_adj_zero_one_of_odd ha b)
  have hB {x : VE} {a : ZMod 6} {b : ZMod 4} (hx : x.1 = mkP a b) (hb : b ≠ 0) :
      (Group.nonIsolatedEnhancedPowerGraphCompl ProdC6C4).Adj x w₂ :=
    nonIsolatedEnhanced_adj_iff.mpr
      (hx ▸ (mkP_adj_of_odd_zero_of_ne_zero 3 (by decide) a hb).symm)
  have hne0 {x : VE} {a : ZMod 6} {b : ZMod 4} (hx : x.1 = mkP a b) (ha : a.val % 2 = 0) :
      b ≠ 0 := fun h0 ↦ mkP_even_zero_not_isNonIsolatedEnhanced ha (h0 ▸ hx ▸ x.2)
  have hmix {x y : VE} {xa ya : ZMod 6} {xb yb : ZMod 4} (hx : x.1 = mkP xa xb)
      (hy : y.1 = mkP ya yb) (hxa : xa.val % 2 = 0) (hya : ya.val % 2 = 1) :
      (Group.nonIsolatedEnhancedPowerGraphCompl ProdC6C4).edist x y ≤ 2 := by
    have hxb := hne0 hx hxa
    by_cases hyb : yb = 0
    · exact edist_le_two_of_adj (nonIsolatedEnhanced_adj_iff.mpr
        (by rw [hx, hy, hyb]; exact (mkP_adj_of_odd_zero_of_ne_zero ya hya xa hxb).symm))
    · exact edist_le_two_of_adj_adj w₂ (hB hx hxb) (hB hy hyb).symm
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨ua, ub, hu_eq⟩ := mkP_surjective u.1
  obtain ⟨va, vb, hv_eq⟩ := mkP_surjective v.1
  rcases Nat.mod_two_eq_zero_or_one ua.val with hua | hua <;>
    rcases Nat.mod_two_eq_zero_or_one va.val with hva | hva
  · exact edist_le_two_of_adj_adj w₂
      (hB hu_eq (hne0 hu_eq hua)) (hB hv_eq (hne0 hv_eq hva)).symm
  · exact hmix hu_eq hv_eq hua hva
  · rw [SimpleGraph.edist_comm]; exact hmix hv_eq hu_eq hva hua
  · exact edist_le_two_of_adj_adj w₁ (hA hu_eq hua) (hA hv_eq hva).symm

private lemma c6_prod_c4_two_le_enhanced_ediam :
    2 ≤ (Group.nonIsolatedEnhancedPowerGraphCompl ProdC6C4).ediam :=
  two_le_ediam_of_ne_of_not_adj
    ⟨mkP 0 1, ⟨mkP 3 0, mkP_adj_30_01.symm⟩⟩
    ⟨mkP 0 2, ⟨mkP 3 0, (mkP_adj_of_odd_zero_of_ne_zero 3 (by decide) 0 (by decide)).symm⟩⟩
    (fun h ↦ absurd (mkP_inj.mp (congr_arg Subtype.val h : mkP 0 1 = mkP 0 2)).2 (by decide))
    fun h ↦ (Group.nonIsolatedEnhancedPowerGraphCompl_adj.mp h).2
      ⟨mkP 0 1, Subgroup.mem_zpowers _, mkP_mem_zpowers 2 (by decide) (by decide)⟩

/-- On the direct product `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_6 \times C_4$,
i.e., $C_{pr} \times C_{p^2}$ at `p = 2, r = 3`), the non-isolated enhanced power graph
complement has extended diameter `2`. -/
theorem ediam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4 :
    (Group.nonIsolatedEnhancedPowerGraphCompl
      (Multiplicative (ZMod 6) × Multiplicative (ZMod 4))).ediam = 2 :=
  le_antisymm c6_prod_c4_enhanced_ediam_le_two c6_prod_c4_two_le_enhanced_ediam

/-- On `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_6 \times C_4$), the non-isolated
enhanced power graph complement has integer diameter `2`. -/
theorem diam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4 :
    (Group.nonIsolatedEnhancedPowerGraphCompl
      (Multiplicative (ZMod 6) × Multiplicative (ZMod 4))).diam = 2 := by
  rw [SimpleGraph.diam, ediam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4]; rfl

/-- On `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_6 \times C_4$), the non-isolated
enhanced power graph complement is connected. -/
theorem connected_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4 :
    (Group.nonIsolatedEnhancedPowerGraphCompl
      (Multiplicative (ZMod 6) × Multiplicative (ZMod 4))).Connected :=
  connected_of_ediam_eq_nat (n := 2) ⟨mkP 0 1, ⟨mkP 3 0, mkP_adj_30_01.symm⟩⟩
    ediam_nonIsolatedEnhancedPowerGraphCompl_c6_prod_c4

private lemma mkP_power_adj_of_enhanced_adj {x y : ProdC6C4}
    (h : ((Group.enhancedPowerGraph ProdC6C4)ᶜ).Adj x y) :
    ((Group.powerGraph ProdC6C4)ᶜ).Adj x y := by
  rw [SimpleGraph.compl_adj] at h ⊢
  exact ⟨h.1, fun hadj ↦ h.2 (Group.powerGraph_le_enhancedPowerGraph ProdC6C4 hadj)⟩

private lemma mkP_even_zero_adj_three_zero {a : ZMod 6} (ha : a.val % 2 = 0) (ha0 : a ≠ 0) :
    ((Group.powerGraph ProdC6C4)ᶜ).Adj (mkP a 0) (mkP 3 0) := by
  have h6 := zmod_powerGraph_compl_adj_iff.mpr ((by decide : ∀ x : ZMod 6, x.val % 2 = 0 →
    x ≠ 0 → x ≠ 3 ∧ ¬ (Nat.gcd (3 : ZMod 6).val 6 ∣ x.val) ∧
      ¬ (Nat.gcd x.val 6 ∣ (3 : ZMod 6).val)) a ha ha0)
  rw [SimpleGraph.compl_adj, Group.powerGraph_adj, not_and, not_or] at h6 ⊢
  refine ⟨fun h ↦ h6.1 (congr_arg Multiplicative.ofAdd (mkP_inj.mp h).1), fun _ ↦ ?_⟩
  have hno := h6.2 h6.1
  exact ⟨fun ⟨k, hk⟩ ↦ hno.1 ⟨k, congr_arg Prod.fst hk⟩,
    fun ⟨k, hk⟩ ↦ hno.2 ⟨k, congr_arg Prod.fst hk⟩⟩

private lemma mkP_nz_zero_adj_zero_one {a : ZMod 6} (ha0 : a ≠ 0) :
    ((Group.powerGraph ProdC6C4)ᶜ).Adj (mkP a 0) (mkP 0 1) := by
  rw [SimpleGraph.compl_adj, Group.powerGraph_adj, not_and, not_or,
    Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  refine ⟨fun h ↦ ha0 (mkP_inj.mp h).1, fun _ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
  · rw [mkP_zpow, smul_zero, mkP_inj] at hk; exact ha0 hk.1.symm
  · rw [mkP_zpow, smul_zero, mkP_inj] at hk; exact absurd hk.2 (by decide)

private lemma c6_prod_c4_power_ediam_le_two :
    (Group.nonIsolatedPowerGraphCompl ProdC6C4).ediam ≤ 2 := by
  let w₁ : VP := ⟨mkP 0 1, ⟨mkP 3 0, mkP_power_adj_of_enhanced_adj mkP_adj_30_01.symm⟩⟩
  let w₂ : VP := ⟨mkP 3 0, ⟨mkP 0 1, mkP_power_adj_of_enhanced_adj mkP_adj_30_01⟩⟩
  have hE {x y : VP} (h : ((Group.enhancedPowerGraph ProdC6C4)ᶜ).Adj x.1 y.1) :
      (Group.nonIsolatedPowerGraphCompl ProdC6C4).Adj x y :=
    nonIsolatedPower_adj_iff.mpr (mkP_power_adj_of_enhanced_adj h)
  have hA {x : VP} {a : ZMod 6} {b : ZMod 4} (hx : x.1 = mkP a b) (ha : a.val % 2 = 1) :
      (Group.nonIsolatedPowerGraphCompl ProdC6C4).Adj x w₁ :=
    hE (hx ▸ mkP_adj_zero_one_of_odd ha b)
  have hB {x : VP} {a : ZMod 6} {b : ZMod 4} (hx : x.1 = mkP a b) (ha : a.val % 2 = 0) :
      (Group.nonIsolatedPowerGraphCompl ProdC6C4).Adj x w₂ := by
    by_cases hb : b = 0
    · exact nonIsolatedPower_adj_iff.mpr (by
        rw [hx, hb]
        exact mkP_even_zero_adj_three_zero ha (fun h0 ↦ x.2.ne_one (by rw [hx, h0, hb]; rfl)))
    · exact hE (hx ▸ (mkP_adj_of_odd_zero_of_ne_zero 3 (by decide) a hb).symm)
  have hmix {x y : VP} {xa ya : ZMod 6} {xb yb : ZMod 4} (hx : x.1 = mkP xa xb)
      (hy : y.1 = mkP ya yb) (hxa : xa.val % 2 = 0) (hya : ya.val % 2 = 1) :
      (Group.nonIsolatedPowerGraphCompl ProdC6C4).edist x y ≤ 2 := by
    by_cases hyb : yb = 0
    · by_cases hxb : xb = 0
      · exact edist_le_two_of_adj_adj w₁ (nonIsolatedPower_adj_iff.mpr (by
            rw [hx, hxb]
            exact mkP_nz_zero_adj_zero_one (fun h0 ↦ x.2.ne_one (by rw [hx, h0, hxb]; rfl))))
          (hA hy hya).symm
      · exact edist_le_two_of_adj (hE
          (by rw [hx, hy, hyb]; exact (mkP_adj_of_odd_zero_of_ne_zero ya hya xa hxb).symm))
    · exact edist_le_two_of_adj_adj w₂ (hB hx hxa)
        (hE (hy ▸ mkP_adj_of_odd_zero_of_ne_zero 3 (by decide) ya hyb))
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨ua, ub, hu_eq⟩ := mkP_surjective u.1
  obtain ⟨va, vb, hv_eq⟩ := mkP_surjective v.1
  rcases Nat.mod_two_eq_zero_or_one ua.val with hua | hua <;>
    rcases Nat.mod_two_eq_zero_or_one va.val with hva | hva
  · exact edist_le_two_of_adj_adj w₂ (hB hu_eq hua) (hB hv_eq hva).symm
  · exact hmix hu_eq hv_eq hua hva
  · rw [SimpleGraph.edist_comm]; exact hmix hv_eq hu_eq hva hua
  · exact edist_le_two_of_adj_adj w₁ (hA hu_eq hua) (hA hv_eq hva).symm

private lemma c6_prod_c4_two_le_power_ediam :
    2 ≤ (Group.nonIsolatedPowerGraphCompl ProdC6C4).ediam :=
  two_le_ediam_of_ne_of_not_adj
    ⟨mkP 0 1, ⟨mkP 3 0, mkP_power_adj_of_enhanced_adj mkP_adj_30_01.symm⟩⟩
    ⟨mkP 0 2, ⟨mkP 3 0, mkP_power_adj_of_enhanced_adj
      (mkP_adj_of_odd_zero_of_ne_zero 3 (by decide) 0 (by decide)).symm⟩⟩
    (fun h ↦ absurd (mkP_inj.mp (congr_arg Subtype.val h : mkP 0 1 = mkP 0 2)).2 (by decide))
    fun h ↦ (Group.nonIsolatedPowerGraphCompl_adj.mp h).2.2
      (mkP_mem_zpowers 2 (by decide) (by decide))

/-- On the direct product `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_6 \times C_4$,
corresponding to $C_{pr} \times C_{p^2}$ at `p = 2, r = 3`), the non-isolated power graph
complement has extended diameter `2`. -/
theorem ediam_nonIsolatedPowerGraphCompl_c6_prod_c4 :
    (Group.nonIsolatedPowerGraphCompl
      (Multiplicative (ZMod 6) × Multiplicative (ZMod 4))).ediam = 2 :=
  le_antisymm c6_prod_c4_power_ediam_le_two c6_prod_c4_two_le_power_ediam

/-- On `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_6 \times C_4$), the non-isolated
power graph complement has integer diameter `2`. -/
theorem diam_nonIsolatedPowerGraphCompl_c6_prod_c4 :
    (Group.nonIsolatedPowerGraphCompl
      (Multiplicative (ZMod 6) × Multiplicative (ZMod 4))).diam = 2 := by
  rw [SimpleGraph.diam, ediam_nonIsolatedPowerGraphCompl_c6_prod_c4]; rfl

/-- On `Multiplicative (ZMod 6) × Multiplicative (ZMod 4)` ($C_6 \times C_4$), the non-isolated
power graph complement is connected. -/
theorem connected_nonIsolatedPowerGraphCompl_c6_prod_c4 :
    (Group.nonIsolatedPowerGraphCompl
      (Multiplicative (ZMod 6) × Multiplicative (ZMod 4))).Connected :=
  connected_of_ediam_eq_nat (n := 2)
    ⟨mkP 0 1, ⟨mkP 3 0, mkP_power_adj_of_enhanced_adj mkP_adj_30_01.symm⟩⟩
    ediam_nonIsolatedPowerGraphCompl_c6_prod_c4

end DirectProductCounterexample

end Papers.arxiv_2411_05429
