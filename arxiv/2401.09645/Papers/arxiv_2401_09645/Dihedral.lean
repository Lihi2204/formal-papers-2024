module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Conjugacy Diameters of Finite and Infinite Dihedral Groups

This module formalizes the exact conjugacy diameters of finite dihedral groups (`DihedralGroup n`
for $n \ge 3$) and of the infinite dihedral group (`DihedralGroup 0`), corresponding to Section 1.2
of Aseeri--Kaspczyk (`arXiv:2401.09645v1`):

- **Finite dihedral groups**: for every natural number $n \ge 3$,
  $$\Delta(D_{2n}) = \begin{cases}
    2 & \text{if } n \ge 3 \text{ is odd, or } n = 4,\\
    3 & \text{if } n \ge 6 \text{ is even.}
  \end{cases}$$
- **Infinite dihedral group**: $\Delta(D_\infty) = 3$, and in particular $\Delta(D_\infty) \le 4$.

## Main declarations

- `Papers.«arxiv-2401.09645».Dihedral.conjugacyDiameter_eq`: unified formula for
  $\Delta(\mathrm{DihedralGroup}\ n)$ across all $n \ge 3$.
- `Papers.«arxiv-2401.09645».Dihedral.conjugacyDiameter_eq_two_of_odd`:
  $\Delta(\mathrm{DihedralGroup}\ n) = 2$ for odd $n \ge 3$.
- `Papers.«arxiv-2401.09645».Dihedral.conjugacyDiameter_four`:
  $\Delta(\mathrm{DihedralGroup}\ 4) = 2$.
- `Papers.«arxiv-2401.09645».Dihedral.conjugacyDiameter_eq_three_of_even`:
  $\Delta(\mathrm{DihedralGroup}\ n) = 3$ for even $n \ge 6$.
- `Papers.«arxiv-2401.09645».Dihedral.conjugacyDiameter_zero_eq`:
  $\Delta(\mathrm{DihedralGroup}\ 0) = 3$.
- `Papers.«arxiv-2401.09645».Dihedral.conjugacyDiameter_zero_le_four`:
  $\Delta(\mathrm{DihedralGroup}\ 0) \le 4$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.2, `\label{FawazResult}` (`\label{diemaeterofdihedralgroup}`) —
  `Dihedral.conjugacyDiameter_eq`, `Dihedral.conjugacyDiameter_eq_two_of_odd`,
  `Dihedral.conjugacyDiameter_four`, `Dihedral.conjugacyDiameter_eq_three_of_even`.
- Section 1.2, infinite dihedral bound ($\Delta(D_\infty) \le 4$) —
  `Dihedral.conjugacyDiameter_zero_eq`, `Dihedral.conjugacyDiameter_zero_le_four`.
-/

public section

namespace Papers.arxiv_2401_09645

open scoped Pointwise

namespace Dihedral

open DihedralGroup

/-! ### 1. Conjugation Formulas and Normal Generation in `DihedralGroup n` -/

section Helpers

private lemma conj_r_sr {n : ℕ} (m i : ZMod n) :
    (r m : DihedralGroup n)⁻¹ * sr i * r m = sr (i + 2 * m) := by
  rw [inv_r, r_mul_sr, sr_mul_r]
  exact congrArg sr (by ring)

private lemma conj_sr_r {n : ℕ} (m j : ZMod n) :
    (sr m : DihedralGroup n)⁻¹ * r j * sr m = r (-j) := by
  rw [inv_sr, sr_mul_r, sr_mul_sr]
  exact congrArg r (by ring)

private lemma conj_r_r {n : ℕ} (m j : ZMod n) :
    (r m : DihedralGroup n)⁻¹ * r j * r m = r j := by
  rw [inv_r, r_mul_r, r_mul_r]
  exact congrArg r (by ring)

private lemma conj_any_r {n : ℕ} (h : DihedralGroup n) (j : ZMod n) :
    h⁻¹ * r j * h = r j ∨ h⁻¹ * r j * h = r (-j) := by
  rcases h with m | m
  · exact Or.inl (conj_r_r m j)
  · exact Or.inr (conj_sr_r m j)

private lemma r_one_pow_eq {n : ℕ} (k : ℕ) :
    (r 1 : DihedralGroup n) ^ k = r (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, r_mul_r, Nat.cast_add, Nat.cast_one]

private lemma r_one_zpow_eq {n : ℕ} (z : ℤ) :
    (r 1 : DihedralGroup n) ^ z = r (z : ZMod n) := by
  cases z with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, r_one_pow_eq, Int.cast_natCast]
  | negSucc k =>
    rw [zpow_negSucc, r_one_pow_eq, inv_r]
    exact congrArg r (by push_cast; ring)

private lemma exists_sr_mem_of_normallyGenerates {n : ℕ} {S : Set (DihedralGroup n)}
    (hS : Group.NormallyGenerates S) : ∃ i₀ : ZMod n, sr i₀ ∈ S := by
  by_contra hnone
  push Not at hnone
  have hsub : S ⊆ (TauCeti.dihedralRotations n : Set (DihedralGroup n)) := by
    rintro (i | i) hi
    · exact TauCeti.r_mem_dihedralRotations i
    · exact absurd hi (hnone i)
  have hle : Subgroup.normalClosure S ≤ TauCeti.dihedralRotations n :=
    Subgroup.normalClosure_le_normal hsub
  rw [Group.normallyGenerates_iff.mp hS] at hle
  exact TauCeti.sr_notMem_dihedralRotations (0 : ZMod n) (hle (Subgroup.mem_top _))

private lemma mem_normalGenSets_sr_zero_r_one (n : ℕ) :
    ({sr 0, r 1} : Set (DihedralGroup n)) ∈ Group.normalGenSets (DihedralGroup n) := by
  rw [Group.mem_normalGenSets_iff]
  refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  rw [Group.normallyGenerates_iff, eq_top_iff]
  have hsr0 : (sr 0 : DihedralGroup n) ∈ Subgroup.normalClosure {sr 0, r 1} :=
    Subgroup.subset_normalClosure (by simp)
  have hr1 : (r 1 : DihedralGroup n) ∈ Subgroup.normalClosure {sr 0, r 1} :=
    Subgroup.subset_normalClosure (by simp)
  have hr_all : ∀ i : ZMod n, r i ∈ Subgroup.normalClosure {sr 0, r 1} := fun i ↦ by
    have hi : r i = (r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) := by
      rw [r_one_zpow_eq, ZMod.intCast_zmod_cast]
    rw [hi]
    exact Subgroup.zpow_mem _ hr1 _
  rintro (i | i) _
  · exact hr_all i
  · have hmul : sr i = (sr 0 : DihedralGroup n) * r i := by rw [sr_mul_r, zero_add]
    rw [hmul]
    exact Subgroup.mul_mem _ hsr0 (hr_all i)

end Helpers

/-! ### 2. Odd Dihedral Groups ($n \ge 3$ Odd) -/

section OddCase

private lemma conjugacyDiameter_le_two_of_odd {n : ℕ} (hodd : Odd n) :
    Group.conjugacyDiameter (DihedralGroup n) ≤ 2 := by
  rw [Group.conjugacyDiameter_def]
  refine iSup₂_le fun S hS ↦ ?_
  have hgen : Group.NormallyGenerates S := (Group.mem_normalGenSets_iff.mp hS).2
  obtain ⟨i₀, hi₀⟩ := exists_sr_mem_of_normallyGenerates hgen
  obtain ⟨m, rfl⟩ := hodd
  have h2inv : (2 : ZMod (2 * m + 1)) * (m + 1 : ZMod (2 * m + 1)) = 1 := by
    have h1 : (2 : ZMod (2 * m + 1)) * (m + 1 : ZMod (2 * m + 1)) =
        ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
    rw [h1, ZMod.natCast_self, zero_add]
  have hsr_ball : ∀ k : ZMod (2 * m + 1), sr k ∈ Group.conjBall S 1 := fun k ↦ by
    let t : ZMod (2 * m + 1) := (m + 1 : ZMod (2 * m + 1)) * (k - i₀)
    have htk : i₀ + 2 * t = k := by
      dsimp only [t]
      linear_combination (k - i₀) * h2inv
    rw [← htk, ← conj_r_sr t i₀]
    exact Group.conjSymm_subset_conjBall_one S
      (Group.conjSymm_conj_mem (Group.mem_conjSymm_of_mem hi₀) (r t))
  rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl, Group.conjDiamSet_le_coe_iff hgen 2]
  have hball2 : Group.conjBall S 2 = Group.conjBall S 1 * Group.conjBall S 1 :=
    (Group.conjBall_mul_conjBall S 1 1).symm
  rintro (k | k)
  · have hrk : (r k : DihedralGroup (2 * m + 1)) = sr 0 * sr k := by rw [sr_mul_sr, sub_zero]
    rw [hrk, hball2]
    exact Set.mul_mem_mul (hsr_ball 0) (hsr_ball k)
  · exact Group.conjBall_mono_nat (by decide : 1 ≤ 2) (hsr_ball k)

/-- For every odd natural number $n \ge 3$, the conjugacy diameter of `DihedralGroup n` is $2$. -/
theorem conjugacyDiameter_eq_two_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Group.conjugacyDiameter (DihedralGroup n) = 2 := by
  apply le_antisymm (conjugacyDiameter_le_two_of_odd hodd)
  let S : Set (DihedralGroup n) := {sr 0}
  have hS_gen : Group.NormallyGenerates S := by
    obtain ⟨m, rfl⟩ := hodd
    have h2inv : (2 : ZMod (2 * m + 1)) * (m + 1 : ZMod (2 * m + 1)) = 1 := by
      have h1 : (2 : ZMod (2 * m + 1)) * (m + 1 : ZMod (2 * m + 1)) =
          ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1 := by push_cast; ring
      rw [h1, ZMod.natCast_self, zero_add]
    rw [Group.normallyGenerates_iff, eq_top_iff]
    have hsr0 : (sr 0 : DihedralGroup (2 * m + 1)) ∈ Subgroup.normalClosure S :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    have hsr_all : ∀ k : ZMod (2 * m + 1), sr k ∈ Subgroup.normalClosure S := fun k ↦ by
      let t : ZMod (2 * m + 1) := (m + 1 : ZMod (2 * m + 1)) * k
      have hconj : r (-t) * sr 0 * (r (-t))⁻¹ = (sr k : DihedralGroup (2 * m + 1)) := by
        rw [inv_r, neg_neg, ← inv_r, conj_r_sr, zero_add]
        refine congrArg sr ?_
        dsimp only [t]
        linear_combination k * h2inv
      rw [← hconj]
      exact (Subgroup.normalClosure_normal (s := S)).conj_mem (sr 0) hsr0 (r (-t))
    rintro (k | k) _
    · have hrk : (r k : DihedralGroup (2 * m + 1)) = sr 0 * sr k := by rw [sr_mul_sr, sub_zero]
      rw [hrk]
      exact Subgroup.mul_mem _ hsr0 (hsr_all k)
    · exact hsr_all k
  have hS_mem : S ∈ Group.normalGenSets (DihedralGroup n) :=
    (Group.mem_normalGenSets_iff).mpr ⟨Set.finite_singleton _, hS_gen⟩
  have hr1_not_ball1 : (r 1 : DihedralGroup n) ∉ Group.conjBall S 1 := by
    rw [Group.conjBall_one, Set.mem_insert_iff]
    rintro (hr1 | hr1_conj)
    · rw [one_def, r.injEq] at hr1
      have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using hr1)
      have hle : n ≤ 1 := Nat.le_of_dvd (by decide) hdvd
      omega
    · rw [Group.mem_conjSymm_iff] at hr1_conj
      obtain ⟨h, s, hs, heq⟩ := hr1_conj
      have hs_eq : s = sr 0 := by
        rcases hs with h1 | h2
        · exact Set.mem_singleton_iff.mp h1
        · rw [← inv_inv s, Set.mem_singleton_iff.mp h2, inv_sr]
      subst hs_eq
      have hpar := congrArg (TauCeti.dihedralReflectionParity n) heq
      rw [TauCeti.dihedralReflectionParity_r, map_mul, map_mul, map_inv,
        TauCeti.dihedralReflectionParity_sr, mul_comm _ (Multiplicative.ofAdd 1),
        mul_assoc, inv_mul_cancel, mul_one] at hpar
      exact absurd (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans hpar)) (by decide)
  have hlen : 2 ≤ Group.conjLength S (r 1) := by
    by_contra hlt
    exact hr1_not_ball1 ((Group.conjLength_le_iff hS_gen (r 1) 1).mp (by omega))
  have hdiam : (2 : ENat) ≤ Group.conjDiamSet S :=
    Group.le_conjDiamSet_of_exists ⟨r 1, Nat.cast_le.mpr hlen⟩
  rw [Group.conjugacyDiameter_def]
  exact hdiam.trans
    (le_iSup₂ (f := fun U (_ : U ∈ Group.normalGenSets (DihedralGroup n)) ↦ Group.conjDiamSet U)
      S hS_mem)

end OddCase

/-! ### 3. Even Dihedral Groups (Including $n = 0$, $n = 4$, and $n \ge 6$) -/

section EvenCase

private lemma exists_two_mul_of_castHom_eq {n : ℕ} (heven : Even n) {i k : ZMod n}
    (h : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k =
      ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i) :
    ∃ m : ZMod n, k = i + 2 * m := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (k - i)
  have hz_mod2 : (z : ZMod 2) = 0 := by
    calc (z : ZMod 2) = ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (z : ZMod n) :=
          (map_intCast _ z).symm
      _ = ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (k - i) := by rw [hz]
      _ = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz_mod2
  refine ⟨(q : ZMod n), ?_⟩
  push_cast at hz
  linear_combination -hz

private lemma sr_mem_conjBall_one_of_parity_eq {n : ℕ} (heven : Even n)
    {S : Set (DihedralGroup n)} {i₀ k : ZMod n} (hi₀ : sr i₀ ∈ S)
    (hk : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k =
      ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀) :
    sr k ∈ Group.conjBall S 1 := by
  obtain ⟨m, rfl⟩ := exists_two_mul_of_castHom_eq heven hk
  rw [← conj_r_sr m i₀]
  exact Group.conjSymm_subset_conjBall_one S
    (Group.conjSymm_conj_mem (Group.mem_conjSymm_of_mem hi₀) (r m))

private lemma r_mem_conjBall_two_of_parity_zero {n : ℕ} (heven : Even n)
    {S : Set (DihedralGroup n)} {i₀ x : ZMod n} (hi₀ : sr i₀ ∈ S)
    (hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0) :
    r x ∈ Group.conjBall S 2 := by
  have hrx : (r x : DihedralGroup n) = sr i₀ * sr (i₀ + x) := by
    rw [sr_mul_sr, add_sub_cancel_left]
  have hball2 : Group.conjBall S 2 = Group.conjBall S 1 * Group.conjBall S 1 :=
    (Group.conjBall_mul_conjBall S 1 1).symm
  rw [hrx, hball2]
  refine Set.mul_mem_mul (Group.conjSymm_subset_conjBall_one S (Group.mem_conjSymm_of_mem hi₀)) ?_
  exact sr_mem_conjBall_one_of_parity_eq heven hi₀ (by rw [map_add, hx, add_zero])

private lemma zmodTwo_ne_one_iff_eq_zero (u : ZMod 2) : u ≠ 1 ↔ u = 0 := by
  revert u; decide

private lemma zmodTwo_eq_or_eq_of_ne {a b : ZMod 2} (h : b ≠ a) (c : ZMod 2) :
    c = a ∨ c = b := by
  revert a b c h; decide

private lemma zmodTwo_sub_one_eq_of_ne {a c : ZMod 2} (h : c ≠ a) : c - 1 = a := by
  revert a c h; decide

private def parityKillHom (u₀ : Multiplicative (ZMod 2)) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) :=
  if u₀ = 1 then
    MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  else
    MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) *
      MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))

private lemma parityKillHom_self (u₀ : Multiplicative (ZMod 2)) :
    parityKillHom u₀ (u₀, Multiplicative.ofAdd 1) = 1 := by
  revert u₀; decide

private lemma parityKillHom_ofAdd_one_ne_one (u₀ : Multiplicative (ZMod 2)) :
    parityKillHom u₀ (Multiplicative.ofAdd 1, 1) ≠ 1 := by
  revert u₀; decide

private lemma exists_second_gen_of_even {n : ℕ} (heven : Even n) {S : Set (DihedralGroup n)}
    (hS : Group.NormallyGenerates S) (i₀ : ZMod n) :
    (∃ j₀ : ZMod n, sr j₀ ∈ S ∧
      ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) j₀ ≠
        ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀) ∨
      (∃ j₀ : ZMod n, r j₀ ∈ S ∧
        ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) j₀ = 1) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hno_sr, hno_r⟩
  let u₀ : Multiplicative (ZMod 2) :=
    Multiplicative.ofAdd (ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) i₀)
  let χ : DihedralGroup n →* Multiplicative (ZMod 2) :=
    (parityKillHom u₀).comp (evenParityHom heven)
  have hsub : S ⊆ (χ.ker : Set (DihedralGroup n)) := by
    rintro (j | j) hj
    · have hj0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) j = 0 :=
        (zmodTwo_ne_one_iff_eq_zero _).mp (hno_r j hj)
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      change parityKillHom u₀ (evenParityHom heven (r j)) = 1
      have h1 : evenParityHom heven (r j) = 1 := by
        simp only [evenParityHom_r, hj0, ofAdd_zero]
        rfl
      rw [h1, map_one]
    · have hjeq := hno_sr j hj
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      change parityKillHom u₀ (evenParityHom heven (sr j)) = 1
      rw [evenParityHom_sr, hjeq]
      exact parityKillHom_self u₀
  have hle : Subgroup.normalClosure S ≤ χ.ker := Subgroup.normalClosure_le_normal hsub
  rw [Group.normallyGenerates_iff.mp hS] at hle
  have hr1_ker : χ (r 1) = 1 := MonoidHom.mem_ker.mp (hle (Subgroup.mem_top (r 1)))
  change parityKillHom u₀ (evenParityHom heven (r 1)) = 1 at hr1_ker
  rw [evenParityHom_r, map_one] at hr1_ker
  exact parityKillHom_ofAdd_one_ne_one u₀ hr1_ker

private lemma sr_mem_conjBall_two_of_r_odd {n : ℕ} (heven : Even n) {S : Set (DihedralGroup n)}
    {i₀ j₀ : ZMod n} (hi₀ : sr i₀ ∈ S) (hj₀ : r j₀ ∈ S)
    (hj_odd : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) j₀ = 1) (k : ZMod n) :
    sr k ∈ Group.conjBall S 2 := by
  let π := ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2)
  by_cases hk : π k = π i₀
  · exact Group.conjBall_mono_nat (by decide : 1 ≤ 2)
      (sr_mem_conjBall_one_of_parity_eq heven hi₀ hk)
  · have hk_sub : π (k - j₀) = π i₀ := by
      dsimp only [π] at hk ⊢
      rw [map_sub, hj_odd]
      exact zmodTwo_sub_one_eq_of_ne hk
    have hsrk : (sr k : DihedralGroup n) = sr (k - j₀) * r j₀ := by
      rw [sr_mul_r, sub_add_cancel]
    have hball2 : Group.conjBall S 2 = Group.conjBall S 1 * Group.conjBall S 1 :=
      (Group.conjBall_mul_conjBall S 1 1).symm
    rw [hsrk, hball2]
    exact Set.mul_mem_mul (sr_mem_conjBall_one_of_parity_eq heven hi₀ hk_sub)
      (Group.conjSymm_subset_conjBall_one S (Group.mem_conjSymm_of_mem hj₀))

private lemma conjugacyDiameter_le_three_of_even {n : ℕ} (heven : Even n) :
    Group.conjugacyDiameter (DihedralGroup n) ≤ 3 := by
  rw [Group.conjugacyDiameter_def]
  refine iSup₂_le fun S hS ↦ ?_
  have hgen : Group.NormallyGenerates S := (Group.mem_normalGenSets_iff.mp hS).2
  obtain ⟨i₀, hi₀⟩ := exists_sr_mem_of_normallyGenerates hgen
  rw [show (3 : ENat) = ((3 : ℕ) : ENat) from rfl, Group.conjDiamSet_le_coe_iff hgen 3]
  have hball2 : Group.conjBall S 2 = Group.conjBall S 1 * Group.conjBall S 1 :=
    (Group.conjBall_mul_conjBall S 1 1).symm
  have hball3 : Group.conjBall S 3 = Group.conjBall S 2 * Group.conjBall S 1 :=
    (Group.conjBall_mul_conjBall S 2 1).symm
  rcases exists_second_gen_of_even heven hgen i₀ with ⟨j₀, hj₀, hpar⟩ | ⟨j₀, hj₀, hj_odd⟩
  · have hsr_all : ∀ k : ZMod n, sr k ∈ Group.conjBall S 1 := fun k ↦ by
      rcases zmodTwo_eq_or_eq_of_ne hpar
          (ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k) with hk | hk
      · exact sr_mem_conjBall_one_of_parity_eq heven hi₀ hk
      · exact sr_mem_conjBall_one_of_parity_eq heven hj₀ hk
    rintro (k | k)
    · have hrk : (r k : DihedralGroup n) = sr 0 * sr k := by rw [sr_mul_sr, sub_zero]
      refine Group.conjBall_mono_nat (by decide : 2 ≤ 3) ?_
      rw [hrk, hball2]
      exact Set.mul_mem_mul (hsr_all 0) (hsr_all k)
    · exact Group.conjBall_mono_nat (by decide : 1 ≤ 3) (hsr_all k)
  · rintro (k | k)
    · by_cases hk0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k = 0
      · exact Group.conjBall_mono_nat (by decide : 2 ≤ 3)
          (r_mem_conjBall_two_of_parity_zero heven hi₀ hk0)
      · have hk1 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k = 1 := by
          by_contra hne1
          exact hk0 ((zmodTwo_ne_one_iff_eq_zero _).mp hne1)
        have hsub0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (k - j₀) = 0 := by
          rw [map_sub, hk1, hj_odd, sub_self]
        have hrk : (r k : DihedralGroup n) = r (k - j₀) * r j₀ := by
          rw [r_mul_r, sub_add_cancel]
        rw [hrk, hball3]
        exact Set.mul_mem_mul (r_mem_conjBall_two_of_parity_zero heven hi₀ hsub0)
          (Group.conjSymm_subset_conjBall_one S (Group.mem_conjSymm_of_mem hj₀))
    · exact Group.conjBall_mono_nat (by decide : 2 ≤ 3)
        (sr_mem_conjBall_two_of_r_odd heven hi₀ hj₀ hj_odd k)

private lemma evenParityHom_fst_ne_snd_of_mem_conjSymm_sr_zero_r_one {n : ℕ} (heven : Even n)
    {x : DihedralGroup n} (hx : x ∈ Group.conjSymm ({sr 0, r 1} : Set (DihedralGroup n))) :
    (evenParityHom heven x).1 ≠ (evenParityHom heven x).2 := by
  let φ := evenParityHom heven
  rw [Group.mem_conjSymm_iff] at hx
  obtain ⟨h, s, hs, rfl⟩ := hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have hconj : φ (h⁻¹ * s * h) = φ s := by
    rw [map_mul, map_mul, map_inv, mul_comm (φ h)⁻¹ (φ s), mul_assoc, inv_mul_cancel, mul_one]
  change (φ (h⁻¹ * s * h)).1 ≠ (φ (h⁻¹ * s * h)).2
  rw [hconj]
  have hsinv : ∀ z : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), z⁻¹ = z := by decide
  rcases hs with (rfl | rfl) | (hs0 | hs1)
  · simp only [φ, evenParityHom_sr, map_zero, ofAdd_zero]
    decide
  · simp only [φ, evenParityHom_r, map_one]
    decide
  · rw [← hsinv (φ s), ← map_inv, hs0]
    simp only [φ, evenParityHom_sr, map_zero, ofAdd_zero]
    decide
  · rw [← hsinv (φ s), ← map_inv, hs1]
    simp only [φ, evenParityHom_r, map_one]
    decide

private lemma zmodFour_odd_eq_or_neg (j k : ZMod 4)
    (hj : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) j = 1)
    (hk : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) k = 1) :
    k = j ∨ k = -j := by
  revert j k hj hk
  decide

/-- The conjugacy diameter of `DihedralGroup 4` (the dihedral group $D_8$ of order $8$) is $2$. -/
theorem conjugacyDiameter_four :
    Group.conjugacyDiameter (DihedralGroup 4) = 2 := by
  have heven : Even 4 := by decide
  apply le_antisymm
  · rw [Group.conjugacyDiameter_def]
    refine iSup₂_le fun S hS ↦ ?_
    have hgen : Group.NormallyGenerates S := (Group.mem_normalGenSets_iff.mp hS).2
    obtain ⟨i₀, hi₀⟩ := exists_sr_mem_of_normallyGenerates hgen
    rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl, Group.conjDiamSet_le_coe_iff hgen 2]
    have hball2 : Group.conjBall S 2 = Group.conjBall S 1 * Group.conjBall S 1 :=
      (Group.conjBall_mul_conjBall S 1 1).symm
    rcases exists_second_gen_of_even heven hgen i₀ with ⟨j₀, hj₀, hpar⟩ | ⟨j₀, hj₀, hj_odd⟩
    · have hsr_all : ∀ k : ZMod 4, sr k ∈ Group.conjBall S 1 := fun k ↦ by
        rcases zmodTwo_eq_or_eq_of_ne hpar
            (ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k) with hk | hk
        · exact sr_mem_conjBall_one_of_parity_eq heven hi₀ hk
        · exact sr_mem_conjBall_one_of_parity_eq heven hj₀ hk
      rintro (k | k)
      · have hrk : (r k : DihedralGroup 4) = sr 0 * sr k := by rw [sr_mul_sr, sub_zero]
        rw [hrk, hball2]
        exact Set.mul_mem_mul (hsr_all 0) (hsr_all k)
      · exact Group.conjBall_mono_nat (by decide : 1 ≤ 2) (hsr_all k)
    · rintro (k | k)
      · by_cases hk0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k = 0
        · exact r_mem_conjBall_two_of_parity_zero heven hi₀ hk0
        · have hk1 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) k = 1 := by
            by_contra hne1
            exact hk0 ((zmodTwo_ne_one_iff_eq_zero _).mp hne1)
          rcases zmodFour_odd_eq_or_neg j₀ k hj_odd hk1 with rfl | rfl
          · exact Group.conjBall_mono_nat (by decide : 1 ≤ 2)
              (Group.conjSymm_subset_conjBall_one S (Group.mem_conjSymm_of_mem hj₀))
          · rw [← conj_sr_r (0 : ZMod 4) j₀]
            exact Group.conjBall_mono_nat (by decide : 1 ≤ 2)
              (Group.conjSymm_subset_conjBall_one S
                (Group.conjSymm_conj_mem (Group.mem_conjSymm_of_mem hj₀) (sr 0)))
      · exact sr_mem_conjBall_two_of_r_odd heven hi₀ hj₀ hj_odd k
  · let S : Set (DihedralGroup 4) := {sr 0, r 1}
    have hS_mem : S ∈ Group.normalGenSets (DihedralGroup 4) := mem_normalGenSets_sr_zero_r_one 4
    have hS_gen : Group.NormallyGenerates S := (Group.mem_normalGenSets_iff.mp hS_mem).2
    have hr2_not_ball1 : (r 2 : DihedralGroup 4) ∉ Group.conjBall S 1 := by
      rw [Group.conjBall_one, Set.mem_insert_iff]
      rintro (hr2 | hr2_conj)
      · rw [one_def, r.injEq] at hr2
        exact absurd hr2 (by decide)
      · have hne := evenParityHom_fst_ne_snd_of_mem_conjSymm_sr_zero_r_one heven hr2_conj
        have heq : (evenParityHom heven (r 2)).1 = (evenParityHom heven (r 2)).2 := by
          simp only [evenParityHom_r]
          rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by norm_num, map_natCast]
          decide
        exact hne heq
    have hlen : 2 ≤ Group.conjLength S (r 2) := by
      by_contra hlt
      exact hr2_not_ball1 ((Group.conjLength_le_iff hS_gen (r 2) 1).mp (by omega))
    have hdiam : (2 : ENat) ≤ Group.conjDiamSet S :=
      Group.le_conjDiamSet_of_exists ⟨r 2, Nat.cast_le.mpr hlen⟩
    rw [Group.conjugacyDiameter_def]
    exact hdiam.trans
      (le_iSup₂ (f := fun U (_ : U ∈ Group.normalGenSets (DihedralGroup 4)) ↦ Group.conjDiamSet U)
        S hS_mem)

private lemma three_le_conjugacyDiameter_of_even {n : ℕ} (heven : Even n) (hn : n = 0 ∨ 6 ≤ n) :
    3 ≤ Group.conjugacyDiameter (DihedralGroup n) := by
  let S : Set (DihedralGroup n) := {sr 0, r 1}
  have hS_mem : S ∈ Group.normalGenSets (DihedralGroup n) := mem_normalGenSets_sr_zero_r_one n
  have hS_gen : Group.NormallyGenerates S := (Group.mem_normalGenSets_iff.mp hS_mem).2
  have hndvd : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ¬ (n ∣ d) := by
    intro d hd1 hd4 hdvd
    rcases hn with rfl | hn6
    · rw [zero_dvd_iff] at hdvd; omega
    · have := Nat.le_of_dvd (by omega) hdvd; omega
  have hr3_not_one : (r 3 : DihedralGroup n) ≠ 1 := by
    intro h
    rw [one_def, r.injEq] at h
    have h3 : ((3 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_ofNat]; exact h
    exact hndvd 3 (by decide) (by decide) ((ZMod.natCast_eq_zero_iff 3 n).mp h3)
  have hr3_ne_r1 : (r 3 : DihedralGroup n) ≠ r 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination r.inj h
    exact hndvd 2 (by decide) (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
  have hr3_ne_rn1 : (r 3 : DihedralGroup n) ≠ r (-1) := by
    intro h
    have h4 : ((4 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination r.inj h
    exact hndvd 4 (by decide) (by decide) ((ZMod.natCast_eq_zero_iff 4 n).mp h4)
  have hr3_not_conjSymm : (r 3 : DihedralGroup n) ∉ Group.conjSymm S := by
    intro hx
    rw [Group.mem_conjSymm_iff] at hx
    obtain ⟨h, s, hs, heq⟩ := hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    have hsr0_false : s = sr 0 → False := fun hs0 ↦ by
      subst hs0
      have hpar := congrArg (TauCeti.dihedralReflectionParity n) heq
      rw [TauCeti.dihedralReflectionParity_r, map_mul, map_mul, map_inv,
        TauCeti.dihedralReflectionParity_sr, mul_comm _ (Multiplicative.ofAdd 1),
        mul_assoc, inv_mul_cancel, mul_one] at hpar
      exact absurd (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans hpar)) (by decide)
    rcases hs with (hs0 | rfl) | (hs0i | hs1i)
    · exact hsr0_false hs0
    · rcases conj_any_r h 1 with hc | hc
      · exact hr3_ne_r1 (heq.trans hc)
      · exact hr3_ne_rn1 (heq.trans hc)
    · exact hsr0_false (by rw [← inv_inv s, hs0i, inv_sr])
    · have hs_eq : s = r (-1) := by rw [← inv_inv s, hs1i, inv_r]
      subst hs_eq
      rcases conj_any_r h (-1) with hc | hc
      · exact hr3_ne_rn1 (heq.trans hc)
      · rw [neg_neg] at hc
        exact hr3_ne_r1 (heq.trans hc)
  have hr3_not_ball2 : (r 3 : DihedralGroup n) ∉ Group.conjBall S 2 := by
    have hball2 : Group.conjBall S 2 = Group.conjBall S 1 * Group.conjBall S 1 :=
      (Group.conjBall_mul_conjBall S 1 1).symm
    rw [hball2]
    rintro ⟨u, hu, v, hv, huv⟩
    dsimp only at huv
    rw [Group.conjBall_one, Set.mem_insert_iff] at hu hv
    rcases hu with rfl | hu_conj
    · rw [one_mul] at huv
      subst huv
      exact hv.elim hr3_not_one hr3_not_conjSymm
    · rcases hv with rfl | hv_conj
      · rw [mul_one] at huv
        subst huv
        exact hr3_not_conjSymm hu_conj
      · let φ := evenParityHom heven
        have hu_ne := evenParityHom_fst_ne_snd_of_mem_conjSymm_sr_zero_r_one heven hu_conj
        have hv_ne := evenParityHom_fst_ne_snd_of_mem_conjSymm_sr_zero_r_one heven hv_conj
        have hmul_eq : ∀ p q : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
            p.1 ≠ p.2 → q.1 ≠ q.2 → (p * q).1 = (p * q).2 := by decide
        have hφ3_eq : (φ (r 3)).1 = (φ (r 3)).2 := by
          rw [← huv, map_mul]
          exact hmul_eq (φ u) (φ v) hu_ne hv_ne
        have hcast3 :
            ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (3 : ZMod n) = 1 := by
          rw [show (3 : ZMod n) = ((3 : ℕ) : ZMod n) by norm_num, map_natCast]
          decide
        simp only [φ, evenParityHom_r, hcast3] at hφ3_eq
        exact absurd hφ3_eq (by decide)
  have hlen : 3 ≤ Group.conjLength S (r 3) := by
    by_contra hlt
    exact hr3_not_ball2 ((Group.conjLength_le_iff hS_gen (r 3) 2).mp (by omega))
  have hdiam : (3 : ENat) ≤ Group.conjDiamSet S :=
    Group.le_conjDiamSet_of_exists ⟨r 3, Nat.cast_le.mpr hlen⟩
  rw [Group.conjugacyDiameter_def]
  exact hdiam.trans
    (le_iSup₂ (f := fun U (_ : U ∈ Group.normalGenSets (DihedralGroup n)) ↦ Group.conjDiamSet U)
      S hS_mem)

/-- For every even natural number $n \ge 6$, the conjugacy diameter of `DihedralGroup n` is $3$. -/
theorem conjugacyDiameter_eq_three_of_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    Group.conjugacyDiameter (DihedralGroup n) = 3 :=
  le_antisymm (conjugacyDiameter_le_three_of_even heven)
    (three_le_conjugacyDiameter_of_even heven (Or.inr hn))

/-- **Conjugacy diameters of finite dihedral groups**: for every $n \ge 3$,
$\Delta(\mathrm{DihedralGroup}\ n) = 2$ if $n$ is odd or $n = 4$, and
$\Delta(\mathrm{DihedralGroup}\ n) = 3$ otherwise (when $n \ge 6$ is even). -/
theorem conjugacyDiameter_eq {n : ℕ} (hn : 3 ≤ n) :
    Group.conjugacyDiameter (DihedralGroup n) = if Odd n ∨ n = 4 then 2 else 3 := by
  by_cases h : Odd n ∨ n = 4
  · rw [ite_eq_left h]
    rcases h with hodd | rfl
    · exact conjugacyDiameter_eq_two_of_odd hn hodd
    · exact conjugacyDiameter_four
  · rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨heven, hne4⟩
    have hn6 : 6 ≤ n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    exact conjugacyDiameter_eq_three_of_even hn6 heven

/-- The conjugacy diameter of the infinite dihedral group `DihedralGroup 0` ($D_\infty$) is $3$. -/
theorem conjugacyDiameter_zero_eq :
    Group.conjugacyDiameter (DihedralGroup 0) = 3 :=
  le_antisymm (conjugacyDiameter_le_three_of_even (by decide))
    (three_le_conjugacyDiameter_of_even (by decide) (Or.inl rfl))

/-- Upper bound on the conjugacy diameter of the infinite dihedral group:
$\Delta(\mathrm{DihedralGroup}\ 0) \le 4$. -/
theorem conjugacyDiameter_zero_le_four :
    Group.conjugacyDiameter (DihedralGroup 0) ≤ 4 := by
  rw [conjugacyDiameter_zero_eq]
  decide

end EvenCase

end Dihedral

end Papers.arxiv_2401_09645

end
