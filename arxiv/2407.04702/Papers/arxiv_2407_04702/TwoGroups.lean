module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang, Shuqiang Zhu, "On the
   Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses",
   arXiv:2407.04702 (v1), https://arxiv.org/abs/2407.04702v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04702.CorsUniqueness
public import Papers.arxiv_2407_04702.KeyQuadri

/-!
# Two Groups of Equal Masses and Two Special Masses

Formalization of the two preliminary nonexistence results cited in Section `\label{sec:basic}` of
`arXiv:2407.04702v1` (originally from Tang–Zhu 2024), together with planar lifting and
mass-scaling transfer helpers for the remainder of the paper:

1. **`thm:2group-of-equal-masses`**: When positive masses take at most two values $a, b$, no
   centered co-circular central configuration exists unless all masses are equal.
2. **`thm:twounequal`**: When precisely $n - 2$ positive masses are equal (`IsTwoSpecialMasses`),
   no centered co-circular central configuration exists.

## Main declarations

- `Papers.arxiv_2407_04702.isCenteredCocircularCC_smul_mass_iff`,
  `Papers.arxiv_2407_04702.isCenteredCospherical_one_of_isCentralConfig_and_isCocircular`,
  `Papers.arxiv_2407_04702.not_isCenteredCospherical_of_forall_perm_not_cc`,
  `Papers.arxiv_2407_04702.not_isCenteredCospherical_of_pos_of_forall_perm_not_cc`:
  mass-scaling invariance and lifting lemmas from $\mathcal{CC}_0$ to planar
  `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`.
- `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_of_two_groups_ne`,
  `Papers.arxiv_2407_04702.isCenteredCocircularCC_two_groups_all_eq`,
  `Papers.arxiv_2407_04702.not_isCenteredCospherical_of_two_groups_ne`,
  `Papers.arxiv_2407_04702.isCenteredCospherical_two_groups_all_eq`,
  `Papers.arxiv_2407_04702.not_newtonian_centered_cocircular_of_two_groups_ne`:
  nonexistence for two unequal groups of equal masses (`thm:2group-of-equal-masses`).
- `Papers.arxiv_2407_04702.IsTwoSpecialMasses`,
  `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_of_two_special`,
  `Papers.arxiv_2407_04702.not_isCenteredCospherical_of_two_special`,
  `Papers.arxiv_2407_04702.not_newtonian_centered_cocircular_of_two_special`:
  nonexistence when precisely $n - 2$ masses are equal (`thm:twounequal`).

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v1`):
- Section `\label{sec:basic}` (L251–254): `\label{thm:twounequal}`.
- Section `\label{sec:basic}` (L258–261): `\label{thm:2group-of-equal-masses}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped Real

/-! ### Mass-scaling invariance and planar lifting helpers -/

section TransferHelpers

/-- Mass-scaling invariance of $\mathcal{CC}_0$: for any $s \ne 0$, `(s • m, θ)` belongs to
$\mathcal{CC}_0$ if and only if `(m, θ)` does. -/
theorem isCenteredCocircularCC_smul_mass_iff {n : ℕ} {α s : ℝ} (hs : s ≠ 0) {m : Fin n → ℝ}
    {θ : Fin n → ℝ} :
    IsCenteredCocircularCC α (s • m) θ ↔ IsCenteredCocircularCC α m θ := by
  rw [isCenteredCocircularCC_iff, isCenteredCocircularCC_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨lam, h⟩ ↦ ?_, fun ⟨lam, h⟩ ↦ ?_⟩
  · exact ⟨s⁻¹ * lam, (isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff hs).mp h⟩
  · refine ⟨s * lam, (isCenteredCosphericalPowerLawCentralConfigWith_smul_mass_iff hs).mpr ?_⟩
    simpa [inv_mul_cancel_left₀ hs] using h

/-- At $\alpha = 1$, a Newtonian planar central configuration that is cocircular around its
barycenter is a centered cospherical $1$-power-law central configuration. -/
theorem isCenteredCospherical_one_of_isCentralConfig_and_isCocircular {n : ℕ} {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hcc : IsCentralConfig m q)
    (hcoc : IsCocircularCenteredAtCircleCenter m q) :
    IsCenteredCosphericalPowerLawCentralConfig 1 m q := by
  obtain ⟨lam, hlam⟩ := isPowerLawCentralConfig_iff.mp (isPowerLawCentralConfig_one_iff.mpr hcc)
  obtain ⟨_, R, hR, hdist⟩ := isCocircularCenteredAtCircleCenter_iff.mp hcoc
  refine (isCenteredCosphericalPowerLawCentralConfig_iff).mpr ⟨barycenter m q, R, lam, ?_⟩
  refine (isCenteredCosphericalPowerLawCentralConfigWith_iff).mpr
    ⟨hR, fun k ↦ ?_, rfl, hlam⟩
  rw [dist_eq_norm]
  exact hdist k

/-- Lifting nonexistence from $\mathcal{CC}_0$ to arbitrary planar configurations for $n \ge 2$:
if no permutation of $m$ belongs to $\mathcal{CC}_0$, then $m$ admits no centered cospherical
$\alpha$-power-law central configuration. -/
theorem not_isCenteredCospherical_of_forall_perm_not_cc {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hno : ∀ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ), ¬ IsCenteredCocircularCC α (m ∘ σ) θ) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  intro hq
  obtain ⟨σ, θ, hcc⟩ := exists_perm_angleOrder_of_isCenteredCospherical hn hq
  exact hno σ θ hcc

/-- Lifting nonexistence from $\mathcal{CC}_0$ to arbitrary planar configurations for $n \ge 1$
with positive masses, discharging $n = 1$ via barycentric centering. -/
theorem not_isCenteredCospherical_of_pos_of_forall_perm_not_cc {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hno : ∀ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ), ¬ IsCenteredCocircularCC α (m ∘ σ) θ) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  by_cases hn1 : n = 1
  · subst hn1; exact not_isCenteredCosphericalPowerLawCentralConfig_fin_one hm
  · exact not_isCenteredCospherical_of_forall_perm_not_cc (by omega) hno

end TransferHelpers

/-! ### Two groups of equal masses (`thm:2group-of-equal-masses`) -/

section TwoGroupsOfEqualMasses

private lemma fin_last_add_one {n : ℕ} [NeZero n] (hn : 0 < n) :
    (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) + 1 = ⟨0, hn⟩ := by
  apply Fin.ext
  rw [Fin.val_add]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have h1val : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [h1val]
    change (n - 1 + 1) % n = 0
    rw [Nat.sub_add_cancel hn, Nat.mod_self]

private lemma fin_cast_add_one {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) {t : ℕ} (ht : t + 1 < n) :
    (⟨t, by omega⟩ : Fin n) + 1 = ⟨t + 1, ht⟩ := by
  apply Fin.ext
  rw [Fin.val_add]
  have h1val : (1 : Fin n).val = 1 := by
    change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [h1val]
  change (t + 1) % n = t + 1
  exact Nat.mod_eq_of_lt ht

private lemma fin_orderIsoOfFin_inter_Iic_card {n b : ℕ} (S : Finset (Fin n))
    (hS : S.card = b) (p : Fin b) :
    (S ∩ Finset.Iic (S.orderIsoOfFin hS p).1).card = p.val + 1 := by
  let e := S.orderIsoOfFin hS
  let s : Fin b → Fin n := fun q ↦ (e q).1
  have hs_inj : Function.Injective s := fun q₁ q₂ hq ↦
    e.injective (Subtype.ext hq)
  have hset : S ∩ Finset.Iic (s p) = (Finset.Iic p).image s := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_image]
    constructor
    · rintro ⟨hjS, hjle⟩
      refine ⟨e.symm ⟨j, hjS⟩, ?_, ?_⟩
      · have hle : e (e.symm ⟨j, hjS⟩) ≤ e p := by
          change (e (e.symm ⟨j, hjS⟩)).1 ≤ (e p).1
          rw [e.apply_symm_apply]
          exact hjle
        exact e.le_iff_le.mp hle
      · dsimp [s]; rw [e.apply_symm_apply]
    · rintro ⟨q, hqp, rfl⟩
      exact ⟨(e q).2, e.monotone hqp⟩
  rw [hset, Finset.card_image_of_injective _ hs_inj]
  let f : Fin (p.val + 1) → Fin b := fun t ↦ ⟨t.val, by omega⟩
  have hf : Function.Injective f := fun x y hxy ↦ Fin.ext (by
    have hv := congrArg Fin.val hxy
    simpa [f] using hv)
  have hIic : Finset.Iic p = Finset.image f Finset.univ := by
    ext q
    simp only [Finset.mem_Iic, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hqp ↦ ⟨⟨q.val, Nat.lt_succ_of_le hqp⟩, Fin.ext rfl⟩,
      fun ⟨t, ht⟩ ↦ by rw [← ht]; exact Nat.le_of_lt_succ t.isLt⟩
  rw [hIic, Finset.card_image_of_injective Finset.univ hf, Finset.card_fin]

private lemma sum_ite_orderIsoOfFin {n b : ℕ} (S : Finset (Fin n)) (hS : S.card = b)
    (c : ℝ) (i : Fin n) :
    (∑ p : Fin b, if i = (S.orderIsoOfFin hS p).1 then c else 0) = if i ∈ S then c else 0 := by
  let e := S.orderIsoOfFin hS
  let s : Fin b → Fin n := fun p ↦ (e p).1
  have hs_inj : Function.Injective s := fun p q h ↦ e.injective (Subtype.ext h)
  change (∑ p : Fin b, if i = s p then c else 0) = if i ∈ S then c else 0
  by_cases hi : i ∈ S
  · let p₀ : Fin b := e.symm ⟨i, hi⟩
    have hp₀ : s p₀ = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single p₀]
    · simp only [hp₀, ↓reduceIte]
    · intro p _ hne
      have hne' : i ≠ s p := fun heq ↦ hne (hs_inj (hp₀.trans heq)).symm
      simp only [hne', ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne' : i ≠ s p := fun heq ↦ hi (heq ▸ (e p).2)
    simp only [hne', ↓reduceIte]

private lemma not_isCenteredCocircularCC_of_two_groups_normalized {n : ℕ} (hn2 : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} {a b : ℝ}
    (hab : a ≠ b) (h2 : ∀ k, m k = a ∨ m k = b) (h0 : m ⟨0, by omega⟩ = a)
    (hlast : m ⟨n - 1, by omega⟩ = b) :
    ¬ IsCenteredCocircularCC α m θ := by
  classical
  intro hcc
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hθ : IsCircleAngleOrder θ := (isCenteredCocircularCC_iff.mp hcc).1
  let last : Fin n := ⟨n - 1, by omega⟩
  let U : Finset (Fin n) := Finset.univ.filter (fun i ↦ m i = a ∧ m (i + 1) = b)
  let V : Finset (Fin n) := Finset.univ.filter (fun i ↦ m i = b ∧ m (i + 1) = a)
  let ind : Fin n → ℤ := fun i ↦ if m i = b then 1 else 0
  have hind_diff : ∀ i : Fin n,
      ind (i + 1) - ind i = (if i ∈ U then (1 : ℤ) else 0) - if i ∈ V then 1 else 0 := by
    intro i
    simp only [ind, U, V, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h2 i with hi | hi <;> rcases h2 (i + 1) with hi1 | hi1 <;>
      simp [hi, hi1, hab, hab.symm]
  have hcard_eq_int : (U.card : ℤ) = (V.card : ℤ) := by
    have hsum_zero : ∑ i : Fin n, (ind (i + 1) - ind i) = 0 := by
      rw [Finset.sum_sub_distrib]
      have heq : ∑ i : Fin n, ind (i + 1) = ∑ i : Fin n, ind i :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin n)) ind
      rw [heq, sub_self]
    have hsum_uv : ∑ i : Fin n, ((if i ∈ U then (1 : ℤ) else 0) - if i ∈ V then 1 else 0) =
        (U.card : ℤ) - (V.card : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
      simp
    have hcongr : ∑ i : Fin n, (ind (i + 1) - ind i) =
        ∑ i : Fin n, ((if i ∈ U then (1 : ℤ) else 0) - if i ∈ V then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ hind_diff i
    linarith
  have hv_card : V.card = U.card := Int.ofNat.inj hcard_eq_int.symm
  have hlast_V : last ∈ V := by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, last]
    exact ⟨hlast, by rw [fin_last_add_one hn, h0]⟩
  have hb_pos : 0 < U.card := by
    rw [← hv_card]; exact Finset.card_pos.mpr ⟨last, hlast_V⟩
  have hprefix : ∀ (k : ℕ) (_hk : k < n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ k), (ind (j + 1) - ind j) =
        if hk1 : k + 1 < n then ind ⟨k + 1, hk1⟩ else 0 := by
    intro k hk
    by_cases hk1 : k + 1 < n
    · simp only [hk1, ↓reduceDIte]
      have hrange : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ k), (ind (j + 1) - ind j) =
          ∑ t : Fin (k + 1), (ind ⟨t.val + 1, by omega⟩ - ind ⟨t.val, by omega⟩) := by
        refine Finset.sum_bij'
          (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩)
          (fun t _ ↦ ⟨t.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ t.isLt⟩
        · intro _ _; exact Fin.ext rfl
        · intro _ _; exact Fin.ext rfl
        · intro j hj
          have hj1 : j.val + 1 < n := by have := (Finset.mem_filter.mp hj).2; omega
          have hj_eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.ext rfl
          have hj_add : j + 1 = ⟨j.val + 1, hj1⟩ := by
            simpa [hj_eq] using fin_cast_add_one hn2 hj1
          rw [hj_add, hj_eq]
      have htel : ∀ r (hr : r < n),
          ∑ t : Fin r, (ind ⟨t.val + 1, by omega⟩ - ind ⟨t.val, by omega⟩) =
            ind ⟨r, hr⟩ - ind ⟨0, hn⟩ := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]
          ring
      have h0'' : m ⟨0, hn⟩ = a := h0
      have hind0 : ind ⟨0, hn⟩ = 0 := by
        change (if m ⟨0, hn⟩ = b then 1 else 0) = 0
        rw [h0'']
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hab)
      rw [hrange, htel (k + 1) hk1, hind0, sub_zero]
    · simp only [hk1, ↓reduceDIte]
      have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ k) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := j.isLt; omega
      have heq : ∑ i : Fin n, ind (i + 1) = ∑ i : Fin n, ind i :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin n)) ind
      rw [huniv, Finset.sum_sub_distrib, heq, sub_self]
  have hprefix_uv : ∀ x : Fin n,
      ((U ∩ Finset.Iic x).card : ℤ) - ((V ∩ Finset.Iic x).card : ℤ) =
        if hx1 : x.val + 1 < n then ind ⟨x.val + 1, hx1⟩ else 0 := by
    intro x
    have hset : Finset.Iic x = Finset.univ.filter (fun j : Fin n ↦ j.val ≤ x.val) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hU : ((U ∩ Finset.Iic x).card : ℤ) =
        ∑ j ∈ Finset.Iic x, if j ∈ U then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
      refine congrArg (fun S : Finset (Fin n) ↦ (S.card : ℤ)) ?_
      ext j; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    have hV : ((V ∩ Finset.Iic x).card : ℤ) =
        ∑ j ∈ Finset.Iic x, if j ∈ V then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
      refine congrArg (fun S : Finset (Fin n) ↦ (S.card : ℤ)) ?_
      ext j; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hU, hV, ← Finset.sum_sub_distrib]
    have hcongr : ∑ j ∈ Finset.Iic x, ((if j ∈ U then (1 : ℤ) else 0) - if j ∈ V then 1 else 0) =
        ∑ j ∈ Finset.Iic x, (ind (j + 1) - ind j) :=
      Finset.sum_congr rfl fun j _ ↦ (hind_diff j).symm
    rw [hcongr, hset]
    exact hprefix x.val x.isLt
  let b_cnt := U.card
  let u : Fin b_cnt → Fin n := fun p ↦ (U.orderIsoOfFin rfl p).1
  let v : Fin b_cnt → Fin n := fun p ↦ (V.orderIsoOfFin hv_card p).1
  have hu_mem : ∀ p, u p ∈ U := fun p ↦ (U.orderIsoOfFin rfl p).2
  have hv_mem : ∀ p, v p ∈ V := fun p ↦ (V.orderIsoOfFin hv_card p).2
  have hu_card : ∀ p, (U ∩ Finset.Iic (u p)).card = p.val + 1 :=
    fun p ↦ fin_orderIsoOfFin_inter_Iic_card U rfl p
  have hv_card_prefix : ∀ p, (V ∩ Finset.Iic (v p)).card = p.val + 1 :=
    fun p ↦ fin_orderIsoOfFin_inter_Iic_card V hv_card p
  have huv : ∀ p : Fin b_cnt, u p < v p := by
    intro p
    have hup_mem := hu_mem p
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hup_mem
    have hne_last : u p ≠ last := by
      intro heq; rw [heq] at hup_mem
      exact hab (hlast.symm.trans hup_mem.1).symm
    have hlt_n : (u p).val + 1 < n := by
      have := (u p).isLt; have : (u p).val ≠ n - 1 := fun hv ↦ hne_last (Fin.ext hv); omega
    have hp_eq := hprefix_uv (u p)
    simp only [hlt_n, ↓reduceDIte] at hp_eq
    have hind_up : ind ⟨(u p).val + 1, hlt_n⟩ = 1 := by
      have hadd : (u p) + 1 = ⟨(u p).val + 1, hlt_n⟩ := fin_cast_add_one hn2 hlt_n
      simp only [ind, ← hadd, hup_mem.2, ↓reduceIte]
    rw [hind_up, hu_card p] at hp_eq
    have hv_lt : (V ∩ Finset.Iic (u p)).card < (V ∩ Finset.Iic (v p)).card := by
      rw [hv_card_prefix p]; omega
    by_contra hle
    have hsub : V ∩ Finset.Iic (v p) ⊆ V ∩ Finset.Iic (u p) :=
      Finset.inter_subset_inter_left (Finset.Iic_subset_Iic.mpr (not_lt.mp hle))
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hv_lt)
  have hvu : ∀ {p q : Fin b_cnt}, p < q → v p < u q := by
    intro p q hpq
    have hvp_mem := hv_mem p
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hvp_mem
    have hp_eq := hprefix_uv (v p)
    have hdiff_zero : ((U ∩ Finset.Iic (v p)).card : ℤ) -
        ((V ∩ Finset.Iic (v p)).card : ℤ) = 0 := by
      rw [hp_eq]
      split_ifs with hlt_n
      · have hadd : (v p) + 1 = ⟨(v p).val + 1, hlt_n⟩ := fin_cast_add_one hn2 hlt_n
        simp only [ind, ← hadd, hvp_mem.2, hab, ↓reduceIte]
      · rfl
    have hu_lt : (U ∩ Finset.Iic (v p)).card < (U ∩ Finset.Iic (u q)).card := by
      rw [hu_card q]
      have : (U ∩ Finset.Iic (v p)).card = p.val + 1 := by
        have := hv_card_prefix p; omega
      rw [this]; exact Nat.add_lt_add_right hpq 1
    by_contra hle
    have hsub : U ∩ Finset.Iic (u q) ⊆ U ∩ Finset.Iic (v p) :=
      Finset.inter_subset_inter_left (Finset.Iic_subset_Iic.mpr (not_lt.mp hle))
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hu_lt)
  let g : DihedralGroup n := DihedralGroup.r 1
  let c : ℝ := b - a
  have hc : c ≠ 0 := sub_ne_zero.mpr hab.symm
  have hx : ∀ i : Fin n, (dihedralMass g m - m) i =
      (∑ p : Fin b_cnt, if i = u p then c else 0) -
        ∑ p : Fin b_cnt, if i = v p then c else 0 := by
    intro i
    rw [Pi.sub_apply, dihedralMass_r_one, sum_ite_orderIsoOfFin U rfl c i,
      sum_ite_orderIsoOfFin V hv_card c i]
    simp only [U, V, Finset.mem_filter, Finset.mem_univ, true_and, c]
    rcases h2 i with hi | hi <;> rcases h2 (i + 1) with hi1 | hi1 <;>
      simp [hi, hi1, hab, hab.symm]
  have hneg := potentialQuadForm_alternating_neg hb_pos hα hθ hc u v huv hvu
    (dihedralMass g m - m) hx
  exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm g hneg hcc

/-- **Two-groups nonexistence theorem (`thm:2group-of-equal-masses`, $\mathcal{CC}_0$ form)**:
if positive masses take at most two values $a, b$ and are not all equal, then no ordered angle
configuration $\theta$ yields a centered co-circular $\alpha$-power-law central configuration. -/
theorem not_isCenteredCocircularCC_of_two_groups_ne {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (a b : ℝ)
    (h2 : ∀ k, m k = a ∨ m k = b) (hne : ∃ i j : Fin n, m i ≠ m j) :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg m h)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
    exact hi₀j₀ (Subsingleton.elim i₀ j₀)
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hab : a ≠ b := by
    intro heq
    subst heq
    have hi : m i₀ = a := (h2 i₀).elim id id
    have hj : m j₀ = a := (h2 j₀).elim id id
    exact hij (hi.trans hj.symm)
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, m k = a := by
    rcases h2 i₀ with hi | hi <;> rcases h2 j₀ with hj | hj
    · exact ⟨i₀, hi⟩
    · exact ⟨i₀, hi⟩
    · exact ⟨j₀, hj⟩
    · exact absurd (hi.trans hj.symm) hij
  obtain ⟨k₁, hk₁⟩ : ∃ k : Fin n, m k = b := by
    rcases h2 i₀ with hi | hi <;> rcases h2 j₀ with hj | hj
    · exact absurd (hi.trans hj.symm) hij
    · exact ⟨j₀, hj⟩
    · exact ⟨i₀, hi⟩
    · exact ⟨i₀, hi⟩
  obtain ⟨k_edge, hk_b, hk_a⟩ : ∃ k : Fin n, m k = b ∧ m (k + 1) = a := by
    by_contra hnone
    push Not at hnone
    have hstep : ∀ k : Fin n, m k = b → m (k + 1) = b := fun k hk ↦
      (h2 (k + 1)).elim (fun ha ↦ absurd ha (hnone k hk)) id
    have hind : ∀ t : ℕ, m (k₁ + Fin.ofNat n t) = b := by
      intro t
      induction t with
      | zero => simpa using hk₁
      | succ t ih =>
        have hs : Fin.ofNat n (t + 1) = Fin.ofNat n t + 1 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat,
            show (1 : Fin n).val = 1 % n from Fin.val_ofNat n 1, Nat.add_mod]
        rw [hs, ← add_assoc]
        exact hstep _ ih
    have hcast : Fin.ofNat n (k₀ - k₁).val = k₀ - k₁ :=
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (k₀ - k₁).isLt])
    have hk₀_b := hind (k₀ - k₁).val
    rw [hcast, add_sub_cancel] at hk₀_b
    exact hab (hk₀.symm.trans hk₀_b)
  let s_fin : Fin n := k_edge + 1
  let shift : ZMod n := (s_fin.val : ZMod n)
  let g₀ : DihedralGroup n := DihedralGroup.r shift
  have hshift_eq : (⟨shift.val, ZMod.val_lt shift⟩ : Fin n) = s_fin := by
    apply Fin.ext
    change shift.val = s_fin.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt s_fin.isLt]
  have hθ : IsCircleAngleOrder θ := (isCenteredCocircularCC_iff.mp hcc).1
  let m' := dihedralMass g₀ m
  let θ' := dihedralAngle hn g₀ θ
  have hcc' : IsCenteredCocircularCC α m' θ' :=
    (isCenteredCocircularCC_dihedral_iff hθ g₀).mpr hcc
  have hm'_eq : ∀ k : Fin n, m' k = m (k + s_fin) := fun k ↦ by
    dsimp only [m']; rw [dihedralMass_r_apply, hshift_eq]
  have hm' : ∀ k, 0 < m' k := fun k ↦ by rw [hm'_eq]; exact hm _
  have h2' : ∀ k, m' k = a ∨ m' k = b := fun k ↦ by rw [hm'_eq]; exact h2 _
  have h0' : m' ⟨0, hn⟩ = a := by
    rw [hm'_eq]
    simpa [s_fin] using hk_a
  have hlast' : m' ⟨n - 1, Nat.sub_lt hn one_pos⟩ = b := by
    rw [hm'_eq]
    have hsum : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) + s_fin = k_edge := by
      dsimp [s_fin]
      rw [add_comm k_edge 1, ← add_assoc, fin_last_add_one hn]
      exact zero_add k_edge
    rw [hsum]
    exact hk_b
  exact not_isCenteredCocircularCC_of_two_groups_normalized hn2 hα hm' hab h2' h0' hlast' hcc'

/-- Equality consequence of `thm:2group-of-equal-masses` in $\mathcal{CC}_0$: if $(m, \theta) \in
\mathcal{CC}_0$ and the masses take at most two values $a, b$, then all masses are equal. -/
theorem isCenteredCocircularCC_two_groups_all_eq {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (a b : ℝ)
    (h2 : ∀ k, m k = a ∨ m k = b) (hcc : IsCenteredCocircularCC α m θ) :
    ∀ i j : Fin n, m i = m j := by
  by_contra hne
  push Not at hne
  exact not_isCenteredCocircularCC_of_two_groups_ne hα hm a b h2 hne hcc

/-- **Two-groups nonexistence theorem (`thm:2group-of-equal-masses`, planar form)**: when positive
masses lie in $\{a, b\}$ and are not all equal, no centered cospherical $\alpha$-power-law central
configuration exists in $\mathbb{R}^2$. -/
theorem not_isCenteredCospherical_of_two_groups_ne {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {q : Fin n → EuclideanSpace ℝ (Fin 2)} (a b : ℝ)
    (h2 : ∀ k, m k = a ∨ m k = b) (hne : ∃ i j : Fin n, m i ≠ m j) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg m h)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
    exact hi₀j₀ (Subsingleton.elim i₀ j₀)
  refine not_isCenteredCospherical_of_forall_perm_not_cc hn2 fun σ θ ↦ ?_
  exact not_isCenteredCocircularCC_of_two_groups_ne hα (fun k ↦ hm (σ k)) a b
    (fun k ↦ h2 (σ k)) ⟨σ.symm i₀, σ.symm j₀, by simpa using hij⟩

/-- Equality consequence of `thm:2group-of-equal-masses` for general planar configurations: any
centered cospherical $\alpha$-power-law central configuration whose masses lie in $\{a, b\}$
has all masses equal. -/
theorem isCenteredCospherical_two_groups_all_eq {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {q : Fin n → EuclideanSpace ℝ (Fin 2)} (a b : ℝ)
    (h2 : ∀ k, m k = a ∨ m k = b) (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) :
    ∀ i j : Fin n, m i = m j := by
  by_contra hne
  push Not at hne
  exact not_isCenteredCospherical_of_two_groups_ne hα hm a b h2 hne hq

/-- Newtonian specialization ($\alpha = 1$) of `thm:2group-of-equal-masses`. -/
theorem not_newtonian_centered_cocircular_of_two_groups_ne {n : ℕ} {m : Fin n → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin n → EuclideanSpace ℝ (Fin 2)} (a b : ℝ)
    (h2 : ∀ k, m k = a ∨ m k = b) (hne : ∃ i j : Fin n, m i ≠ m j) :
    ¬ (IsCentralConfig m q ∧ IsCocircularCenteredAtCircleCenter m q) := by
  rintro ⟨hcc, hcoc⟩
  exact not_isCenteredCospherical_of_two_groups_ne one_pos hm a b h2 hne
    (isCenteredCospherical_one_of_isCentralConfig_and_isCocircular hcc hcoc)

end TwoGroupsOfEqualMasses

/-! ### Precisely $n - 2$ equal masses (`thm:twounequal`) -/

section TwoSpecialMasses

/-- Mass distribution in which precisely $n - 2$ bodies share a common mass $c$ and the
remaining two bodies have masses distinct from $c$ (and distinct from each other when $n = 2$). -/
def IsTwoSpecialMasses {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ (c : ℝ) (i₁ i₂ : Fin n),
    i₁ ≠ i₂ ∧ m i₁ ≠ c ∧ m i₂ ≠ c ∧ (∀ k, k ≠ i₁ → k ≠ i₂ → m k = c) ∧
      (3 ≤ n ∨ m i₁ ≠ m i₂)

lemma isTwoSpecialMasses_def {n : ℕ} (m : Fin n → ℝ) :
    IsTwoSpecialMasses m =
      ∃ (c : ℝ) (i₁ i₂ : Fin n),
        i₁ ≠ i₂ ∧ m i₁ ≠ c ∧ m i₂ ≠ c ∧ (∀ k, k ≠ i₁ → k ≠ i₂ → m k = c) ∧
          (3 ≤ n ∨ m i₁ ≠ m i₂) := by
  rfl

@[simp, grind =]
lemma isTwoSpecialMasses_iff {n : ℕ} {m : Fin n → ℝ} :
    IsTwoSpecialMasses m ↔
      ∃ (c : ℝ) (i₁ i₂ : Fin n),
        i₁ ≠ i₂ ∧ m i₁ ≠ c ∧ m i₂ ≠ c ∧ (∀ k, k ≠ i₁ → k ≠ i₂ → m k = c) ∧
          (3 ≤ n ∨ m i₁ ≠ m i₂) := by
  rfl

/-- Any configuration satisfying `IsTwoSpecialMasses` has at least $2$ bodies. -/
lemma IsTwoSpecialMasses.two_le_n {n : ℕ} {m : Fin n → ℝ} (h : IsTwoSpecialMasses m) : 2 ≤ n := by
  obtain ⟨_, i₁, i₂, hi12, _⟩ := (isTwoSpecialMasses_iff).mp h
  by_contra hlt
  have : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by have := x.isLt; have := y.isLt; omega)⟩
  exact hi12 (Subsingleton.elim i₁ i₂)

/-- Permutation invariance of `IsTwoSpecialMasses`. -/
lemma isTwoSpecialMasses_comp_equiv_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : Fin n → ℝ} :
    IsTwoSpecialMasses (m ∘ σ) ↔ IsTwoSpecialMasses m := by
  simp only [isTwoSpecialMasses_iff, Function.comp_apply]
  constructor
  · rintro ⟨c, i₁, i₂, hi12, hm1, hm2, hother, h3or⟩
    refine ⟨c, σ i₁, σ i₂, σ.injective.ne hi12, hm1, hm2, fun k hk1 hk2 ↦ ?_, h3or⟩
    simpa using hother (σ.symm k) (fun h ↦ hk1 (by rw [← h, σ.apply_symm_apply]))
      (fun h ↦ hk2 (by rw [← h, σ.apply_symm_apply]))
  · rintro ⟨c, i₁, i₂, hi12, hm1, hm2, hother, h3or⟩
    refine ⟨c, σ.symm i₁, σ.symm i₂, σ.symm.injective.ne hi12, by simpa using hm1,
      by simpa using hm2, fun k hk1 hk2 ↦ ?_, by simpa using h3or⟩
    exact hother (σ k) (fun h ↦ hk1 (σ.eq_symm_apply.mpr h))
      (fun h ↦ hk2 (σ.eq_symm_apply.mpr h))

/-- **Two-special-masses nonexistence theorem (`thm:twounequal`, $\mathcal{CC}_0$ form)**: when
precisely $n - 2$ positive masses are equal, no ordered angle configuration $\theta$ yields a
centered co-circular $\alpha$-power-law central configuration. -/
theorem not_isCenteredCocircularCC_of_two_special {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hspec : IsTwoSpecialMasses m) :
    ¬ IsCenteredCocircularCC α m θ := by
  have hn2 : 2 ≤ n := hspec.two_le_n
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, i₁, i₂, hi12, hm1, hm2, hother, h3or⟩ := (isTwoSpecialMasses_iff).mp hspec
  by_cases hm12 : m i₁ = m i₂
  · have hn3 : 3 ≤ n := h3or.resolve_right (not_not.mpr hm12)
    obtain ⟨k₀, hk₀₁, hk₀₂⟩ : ∃ k : Fin n, k ≠ i₁ ∧ k ≠ i₂ := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i₁, i₂} := fun k _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hk
        push Not at hk
        exact absurd (h k hk.1) hk.2
      have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_fin] at hcard
      omega
    have hk₀ : m k₀ = c := hother k₀ hk₀₁ hk₀₂
    have h2 : ∀ k, m k = c ∨ m k = m i₁ := fun k ↦ by
      by_cases hk1 : k = i₁
      · exact Or.inr (congrArg m hk1)
      · by_cases hk2 : k = i₂
        · exact Or.inr ((congrArg m hk2).trans hm12.symm)
        · exact Or.inl (hother k hk1 hk2)
    exact not_isCenteredCocircularCC_of_two_groups_ne hα hm c (m i₁) h2
      ⟨k₀, i₁, hk₀.symm ▸ hm1.symm⟩
  · intro hcc
    have hθ : IsCircleAngleOrder θ := (isCenteredCocircularCC_iff.mp hcc).1
    by_cases hn2_eq : n = 2
    · subst hn2_eq
      let g : DihedralGroup 2 := DihedralGroup.r 1
      have h01 : m 0 ≠ m 1 := by
        fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hi12
        · exact hm12
        · exact Ne.symm hm12
        · exact absurd rfl hi12
      let d : ℝ := m 1 - m 0
      have hd : d ≠ 0 := sub_ne_zero.mpr h01.symm
      have hx : ∀ i : Fin 2, (dihedralMass g m - m) i =
          (if i = 0 then d else 0) - if i = 1 then d else 0 := by
        intro i
        rw [Pi.sub_apply, dihedralMass_r_one]
        fin_cases i <;> simp [d]
      have hneg := potentialQuadForm_pair_neg (α := α) hθ hd Fin.zero_ne_one
        (dihedralMass g m - m) hx
      exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm g hneg hcc
    · have hn3 : 3 ≤ n := by omega
      let s_fin : Fin n := i₂ + 1
      let shift : ZMod n := (s_fin.val : ZMod n)
      let g₀ : DihedralGroup n := DihedralGroup.r shift
      have hshift_eq : (⟨shift.val, ZMod.val_lt shift⟩ : Fin n) = s_fin := Fin.ext (by
        change shift.val = s_fin.val; rw [ZMod.val_natCast, Nat.mod_eq_of_lt s_fin.isLt])
      let m' := dihedralMass g₀ m
      let θ' := dihedralAngle hn g₀ θ
      have hcc' : IsCenteredCocircularCC α m' θ' :=
        (isCenteredCocircularCC_dihedral_iff hθ g₀).mpr hcc
      have hθ' : IsCircleAngleOrder θ' := (isCenteredCocircularCC_iff.mp hcc').1
      have hm'_eq : ∀ k : Fin n, m' k = m (k + s_fin) := fun k ↦ by
        dsimp only [m']; rw [dihedralMass_r_apply, hshift_eq]
      have hm' : ∀ k, 0 < m' k := fun k ↦ by rw [hm'_eq]; exact hm _
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
      let l : Fin n := i₁ - s_fin
      have hl_add : l + s_fin = i₁ := sub_add_cancel i₁ s_fin
      have hlast_add : last + s_fin = i₂ := by
        dsimp [s_fin, last]
        rw [add_comm i₂ 1, ← add_assoc, fin_last_add_one hn]
        exact zero_add i₂
      have hl_ne_last : l ≠ last := fun heq ↦ hi12 (by rw [← hl_add, heq, hlast_add])
      have hl_lt : l.val + 1 < n := by
        have := l.isLt; have : l.val ≠ n - 1 := fun hv ↦ hl_ne_last (Fin.ext hv); omega
      have hm'_l : m' l = m i₁ := by rw [hm'_eq, hl_add]
      have hm'_last : m' last = m i₂ := by rw [hm'_eq, hlast_add]
      have hm'_other : ∀ k : Fin n, k ≠ l → k ≠ last → m' k = c := fun k hkl hklast ↦ by
        rw [hm'_eq]
        refine hother (k + s_fin) ?_ ?_
        · intro heq; apply hkl; rw [← hl_add] at heq; exact add_right_cancel heq
        · intro heq; apply hklast; rw [← hlast_add] at heq; exact add_right_cancel heq
      by_cases h2l : 2 * (l.val + 1) = n
      · let h_fin : Fin n := ⟨n / 2, by omega⟩
        let h_zmod : ZMod n := (h_fin.val : ZMod n)
        let g : DihedralGroup n := DihedralGroup.r h_zmod
        have hh_eq : (⟨h_zmod.val, ZMod.val_lt h_zmod⟩ : Fin n) = h_fin :=
          Fin.ext (by
            change h_zmod.val = h_fin.val; rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_fin.isLt])
        have hl_half : l + h_fin = last := Fin.ext (by
          rw [Fin.val_add]; change (l.val + n / 2) % n = n - 1
          rw [show l.val + n / 2 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)])
        have hlast_half : last + h_fin = l := Fin.ext (by
          rw [Fin.val_add]; change (n - 1 + n / 2) % n = l.val
          rw [show n - 1 + n / 2 = l.val + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt l.isLt])
        let d : ℝ := m' last - m' l
        have hd : d ≠ 0 := sub_ne_zero.mpr (by rw [hm'_last, hm'_l]; exact Ne.symm hm12)
        have hx : ∀ i : Fin n, (dihedralMass g m' - m') i =
            (if i = l then d else 0) - if i = last then d else 0 := by
          intro i
          rw [Pi.sub_apply, dihedralMass_r_apply, hh_eq]
          by_cases hil : i = l
          · subst hil; simp [hl_half, hl_ne_last, d]
          · by_cases hilast : i = last
            · subst hilast; simp [hlast_half, hl_ne_last.symm, d]
            · have h1 : i + h_fin ≠ l := fun heq ↦
                hilast (add_right_cancel (heq.trans hlast_half.symm))
              have h2 : i + h_fin ≠ last := fun heq ↦
                hil (add_right_cancel (heq.trans hl_half.symm))
              simp [hil, hilast, hm'_other i hil hilast, hm'_other (i + h_fin) h1 h2]
        have hneg := potentialQuadForm_pair_neg (α := α) hθ' hd hl_ne_last
          (dihedralMass g m' - m') hx
        exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm' g hneg hcc'
      · let g : DihedralGroup n := DihedralGroup.sr 0
        let l' : Fin n := dihedralS n hn l
        have hl'_val : l' = ⟨n - 2 - l.val, by have := l.isLt; omega⟩ :=
          dihedralS_apply_lt hn hl_lt
        have hl_ne_l' : l ≠ l' := fun heq ↦ by
          have hv := congrArg Fin.val heq; rw [hl'_val] at hv; dsimp at hv; omega
        have hl'_ne_last : l' ≠ last := fun heq ↦ by
          have hv := congrArg Fin.val heq; rw [hl'_val] at hv; dsimp [last] at hv; omega
        have hSl' : dihedralS n hn l' = l := dihedralS_sq hn l
        have hSlast : dihedralS n hn last = last := dihedralS_apply_last hn
        let d : ℝ := c - m' l
        have hd : d ≠ 0 := sub_ne_zero.mpr (by rw [hm'_l]; exact hm1.symm)
        have hx : ∀ i : Fin n, (dihedralMass g m' - m') i =
            (if i = l then d else 0) - if i = l' then d else 0 := by
          intro i
          rw [Pi.sub_apply, dihedralMass_sr_zero]
          by_cases hil : i = l
          · subst hil
            change m' l' - m' l = _
            rw [hm'_other l' hl_ne_l'.symm hl'_ne_last]
            simp [hl_ne_l', d]
          · by_cases hil' : i = l'
            · subst hil'
              rw [hSl', hm'_other l' hl_ne_l'.symm hl'_ne_last]
              simp [hl_ne_l'.symm, d]
            · by_cases hilast : i = last
              · subst hilast; rw [hSlast]; simp [hl_ne_last.symm, hl'_ne_last.symm]
              · have h1 : dihedralS n hn i ≠ l := fun heq ↦
                  hil' ((dihedralS n hn).injective (heq.trans hSl'.symm))
                have h2 : dihedralS n hn i ≠ last := fun heq ↦
                  hilast ((dihedralS n hn).injective (heq.trans hSlast.symm))
                rw [hm'_other (dihedralS n hn i) h1 h2, hm'_other i hil hilast]
                simp [hil, hil']
        have hneg := potentialQuadForm_pair_neg (α := α) hθ' hd hl_ne_l'
          (dihedralMass g m' - m') hx
        exact not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm' g hneg hcc'

/-- **Two-special-masses nonexistence theorem (`thm:twounequal`, planar form)**: when precisely
$n - 2$ positive masses are equal, no centered cospherical $\alpha$-power-law central
configuration exists in $\mathbb{R}^2$. -/
theorem not_isCenteredCospherical_of_two_special {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hspec : IsTwoSpecialMasses m) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  refine not_isCenteredCospherical_of_forall_perm_not_cc hspec.two_le_n fun σ θ ↦ ?_
  exact not_isCenteredCocircularCC_of_two_special hα (fun k ↦ hm (σ k))
    ((isTwoSpecialMasses_comp_equiv_iff σ).mpr hspec)

/-- Newtonian specialization ($\alpha = 1$) of `thm:twounequal`. -/
theorem not_newtonian_centered_cocircular_of_two_special {n : ℕ} {m : Fin n → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hspec : IsTwoSpecialMasses m) :
    ¬ (IsCentralConfig m q ∧ IsCocircularCenteredAtCircleCenter m q) := by
  rintro ⟨hcc, hcoc⟩
  exact not_isCenteredCospherical_of_two_special one_pos hm hspec
    (isCenteredCospherical_one_of_isCentralConfig_and_isCocircular hcc hcoc)

end TwoSpecialMasses

end Papers.arxiv_2407_04702
