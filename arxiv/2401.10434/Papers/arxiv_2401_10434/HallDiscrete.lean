module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrete Hall Packing Inequality on Cyclic Block Sums

This module proves the discrete packing inequality underlying R. R. Hall's Lemma (Section 4.4 of
Duren, *Harmonic Mappings in the Plane*, cited in Section 2 of Boyong Long, *"Some coefficient
estimates on complex valued kernel $\alpha$-harmonic mappings"*, `arXiv:2401.10434`):

For integers $p \ge 1$ and $q \ge 3p$, and any nonnegative weights $a_0, \dots, a_{q-1} \ge 0$
with $\sum_{i=0}^{q-1} a_i = 2\pi$, the cyclic $p$-block sums
$S_j = \sum_{r=0}^{p-1} a_{(j+r) \bmod q}$ satisfy
$$\sum_{j=0}^{q-1} \sin^2\!\left(\frac{S_j}{2}\right) \le \frac{9p}{4}.$$

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Real Set Finset

namespace Papers.arxiv_2401_10434

/-! ### Cyclic Block Sums and Discrete Hall Functional -/

/-- The cyclic $p$-block sum $S_j = \sum_{r=0}^{p-1} a_{(j + r) \bmod q}$ on `Fin q`. -/
def circularBlockSum (p q : ℕ) (a : Fin q → ℝ) (j : Fin q) : ℝ :=
  ∑ r ∈ Finset.range p, a ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩

/-- Pointwise evaluation of `circularBlockSum`. -/
@[simp, grind =]
lemma circularBlockSum_apply (p q : ℕ) (a : Fin q → ℝ) (j : Fin q) :
    circularBlockSum p q a j =
      ∑ r ∈ Finset.range p, a ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩ := by rfl

/-- Function-level unfolding of `circularBlockSum`. -/
lemma circularBlockSum_def (p q : ℕ) (a : Fin q → ℝ) :
    circularBlockSum p q a =
      fun j ↦ ∑ r ∈ Finset.range p, a ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩ := by rfl

/-- The discrete Hall objective $\sum_{j=0}^{q-1} \sin^2(S_j / 2)$. -/
def hallDiscreteObj (p q : ℕ) (a : Fin q → ℝ) : ℝ :=
  ∑ j : Fin q, (Real.sin (circularBlockSum p q a j / 2)) ^ 2

/-- Pointwise evaluation of `hallDiscreteObj`. -/
@[simp, grind =]
lemma hallDiscreteObj_apply (p q : ℕ) (a : Fin q → ℝ) :
    hallDiscreteObj p q a =
      ∑ j : Fin q, (Real.sin (circularBlockSum p q a j / 2)) ^ 2 := by rfl

/-- Function-level unfolding of `hallDiscreteObj`. -/
lemma hallDiscreteObj_def (p q : ℕ) :
    hallDiscreteObj p q =
      fun a ↦ ∑ j : Fin q, (Real.sin (circularBlockSum p q a j / 2)) ^ 2 := by rfl

private def isSepPair (p q : ℕ) (u v : Fin q) : Prop :=
  p ≤ (v.1 + q - u.1) % q ∧ p ≤ (u.1 + q - v.1) % q

private lemma isSepPair_symm {p q : ℕ} {u v : Fin q} :
    isSepPair p q u v ↔ isSepPair p q v u := by
  simp only [isSepPair, and_comm]

private lemma isSepPair_of_lt {p q : ℕ} {u v : Fin q} (huv : u.1 < v.1)
    (h1 : p ≤ v.1 - u.1) (h2 : p ≤ q - v.1 + u.1) : isSepPair p q u v := by
  have hq : u.1 < q ∧ v.1 < q := ⟨u.2, v.2⟩
  have hm1 : (v.1 + q - u.1) % q = v.1 - u.1 := by
    have heq : v.1 + q - u.1 = (v.1 - u.1) + 1 * q := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (u.1 + q - v.1) % q = q - v.1 + u.1 := by
    have hlt : u.1 + q - v.1 < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  exact ⟨by rw [hm1]; exact h1, by rw [hm2]; exact h2⟩

private def blockIdx (p q : ℕ) (j : Fin q) : Finset (Fin q) :=
  (Finset.range p).image (fun r ↦ ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩)

private lemma circularBlockSum_eq_sum_blockIdx {p q : ℕ} (hpq : p ≤ q)
    (a : Fin q → ℝ) (j : Fin q) :
    circularBlockSum p q a j = ∑ i ∈ blockIdx p q j, a i := by
  rw [circularBlockSum_apply, blockIdx, Finset.sum_image]
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have hj := j.2
  have hmod : (j.1 + r₁) % q = (j.1 + r₂) % q := congrArg Fin.val heq
  have hmod1 : (j.1 + r₁) % q = if j.1 + r₁ < q then j.1 + r₁ else j.1 + r₁ - q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
  have hmod2 : (j.1 + r₂) % q = if j.1 + r₂ < q then j.1 + r₂ else j.1 + r₂ - q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
  rw [hmod1, hmod2] at hmod
  split_ifs at hmod with h1 h2 <;> omega

private lemma disjoint_blockIdx_of_isSepPair {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u v : Fin q} (hsep : isSepPair p q u v) :
    Disjoint (blockIdx p q u) (blockIdx p q v) := by
  wlog huv : u.1 ≤ v.1 with hsymm
  · exact (hsymm hp hpq (isSepPair_symm.mp hsep) (le_of_not_ge huv)).symm
  rcases eq_or_lt_of_le huv with heq | hlt
  · exfalso
    have h0 : (v.1 + q - u.1) % q = 0 := by rw [heq]; simp
    have := hsep.1
    omega
  have hu2 := u.2
  have hv2 := v.2
  have h1 : p ≤ v.1 - u.1 := by
    have hm1 : (v.1 + q - u.1) % q = v.1 - u.1 := by
      have heq : v.1 + q - u.1 = (v.1 - u.1) + 1 * q := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [← hm1]
    exact hsep.1
  have h2 : p ≤ q - v.1 + u.1 := by
    have hm2 : (u.1 + q - v.1) % q = q - v.1 + u.1 := by
      have hlt' : u.1 + q - v.1 < q := by omega
      rw [Nat.mod_eq_of_lt hlt']
      omega
    rw [← hm2]
    exact hsep.2
  rw [Finset.disjoint_left]
  intro x hxu hxv
  rw [blockIdx, Finset.mem_image] at hxu hxv
  obtain ⟨r₁, hr₁, rfl⟩ := hxu
  obtain ⟨r₂, hr₂, hx2⟩ := hxv
  rw [Finset.mem_range] at hr₁ hr₂
  have hmod : (v.1 + r₂) % q = (u.1 + r₁) % q := congrArg Fin.val hx2
  have hu_lt : u.1 + r₁ < q := by omega
  rw [Nat.mod_eq_of_lt hu_lt] at hmod
  by_cases hv_lt : v.1 + r₂ < q
  · rw [Nat.mod_eq_of_lt hv_lt] at hmod
    omega
  · have hsub : (v.1 + r₂) % q = v.1 + r₂ - q :=
      (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [hsub] at hmod
    omega

private lemma circularBlockSum_nonneg {p q : ℕ} {a : Fin q → ℝ}
    (ha : ∀ i, 0 ≤ a i) (j : Fin q) : 0 ≤ circularBlockSum p q a j :=
  Finset.sum_nonneg fun _ _ ↦ ha _

private lemma circularBlockSum_le_total {p q : ℕ} (hpq : p ≤ q) {a : Fin q → ℝ}
    (ha : ∀ i, 0 ≤ a i) (j : Fin q) :
    circularBlockSum p q a j ≤ ∑ i : Fin q, a i := by
  rw [circularBlockSum_eq_sum_blockIdx hpq]
  exact Finset.sum_le_univ_sum_of_nonneg ha

private lemma sum_circularBlockSum {p q : ℕ} (hpq : p ≤ q) (a : Fin q → ℝ) :
    ∑ j : Fin q, circularBlockSum p q a j = (p : ℝ) * ∑ i : Fin q, a i := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have hp0 : p = 0 := by omega
    subst hp0
    simp
  have : NeZero q := ⟨hq0.ne'⟩
  simp only [circularBlockSum_apply]
  rw [Finset.sum_comm]
  have hstep : ∀ r ∈ Finset.range p,
      ∑ j : Fin q, a ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩ = ∑ i : Fin q, a i := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hrq : r < q := lt_of_lt_of_le hr hpq
    let rFin : Fin q := ⟨r, hrq⟩
    have heq : (fun j : Fin q ↦ a ⟨(j.1 + r) % q, Nat.mod_lt _ j.pos⟩) =
        fun j : Fin q ↦ a (j + rFin) := by
      ext j
      congr 1
    rw [heq]
    exact Equiv.sum_comp (Equiv.addRight rFin) a
  rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_triple_le_total {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) {a : Fin q → ℝ}
    (ha : ∀ i, 0 ≤ a i) {i j k : Fin q}
    (hij : isSepPair p q i j) (hjk : isSepPair p q j k) (hki : isSepPair p q k i) :
    circularBlockSum p q a i + circularBlockSum p q a j + circularBlockSum p q a k ≤
      ∑ m : Fin q, a m := by
  rw [circularBlockSum_eq_sum_blockIdx hpq, circularBlockSum_eq_sum_blockIdx hpq,
    circularBlockSum_eq_sum_blockIdx hpq]
  have d1 := disjoint_blockIdx_of_isSepPair hp hpq hij
  have d2 := disjoint_blockIdx_of_isSepPair hp hpq hjk
  have d3 := disjoint_blockIdx_of_isSepPair hp hpq hki.symm
  have d12 : Disjoint (blockIdx p q i ∪ blockIdx p q j) (blockIdx p q k) :=
    Finset.disjoint_union_left.mpr ⟨d3, d2⟩
  rw [← Finset.sum_union d1, ← Finset.sum_union d12]
  exact Finset.sum_le_univ_sum_of_nonneg ha

/-! ### Cycle Triple Packing Combinatorial Lemma -/

private lemma strictMono_fin_add_le {N : ℕ} {g : Fin N → ℕ}
    (hg : StrictMono g) {i j : Fin N} (hij : i ≤ j) :
    g i + (j.1 - i.1) ≤ g j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
  induction k generalizing i j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ k ih =>
    have hi1 : i.1 + 1 < N := by omega
    let i' : Fin N := ⟨i.1 + 1, hi1⟩
    have hstep : g i < g i' := hg (show i < i' from Nat.lt_succ_self _)
    have hrest : g i' + (j.1 - i'.1) ≤ g j := by
      refine ih (show i' ≤ j from Nat.succ_le_of_lt (by omega)) ?_
      change j.1 = (i.1 + 1) + k
      omega
    change g i + (j.1 - i.1) ≤ g j
    have hi'val : i'.1 = i.1 + 1 := rfl
    omega

private lemma exists_disjoint_separated_triples {p q r : ℕ} (hp : 1 ≤ p) (hq : 3 * p ≤ q)
    {K : Finset (Fin q)} (hK : K.card = 2 * p + r) (hr : r ≤ p) :
    ∃ T : Fin r → Fin 3 → Fin q,
      Function.Injective (fun x : Fin r × Fin 3 ↦ T x.1 x.2) ∧
      (∀ m t, T m t ∈ K) ∧
      (∀ m t₁ t₂, t₁ ≠ t₂ → isSepPair p q (T m t₁) (T m t₂)) := by
  have hcomp : (Finset.univ \ K).card ≥ p - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcomp
  have hdisj : Disjoint K D :=
    Finset.disjoint_right.mpr fun x hxD hxK ↦ (Finset.mem_sdiff.mp (hDsub hxD)).2 hxK
  let K' : Finset (Fin q) := K ∪ D
  have hK'card : K'.card = 3 * p := by
    rw [Finset.card_union_of_disjoint hdisj, hK, hDcard]
    omega
  let e : Fin (3 * p) ≃o K' := K'.orderIsoOfFin hK'card
  let g : Fin (3 * p) → ℕ := fun idx ↦ (e idx).1.1
  have hg_mono : StrictMono g := fun i j hij ↦ e.strictMono hij
  have hbound : ∀ (m : Fin p) (t : Fin 3), m.1 + t.1 * p < 3 * p := by
    intro m t
    have hm : m.1 < p := m.2
    have ht : t.1 ≤ 2 := Nat.lt_succ_iff.mp t.2
    have hmul : t.1 * p ≤ 2 * p := Nat.mul_le_mul_right p ht
    omega
  let trip : Fin p → Fin 3 → Fin q := fun m t ↦ (e ⟨m.1 + t.1 * p, hbound m t⟩).1
  have htrip_inj : Function.Injective (fun x : Fin p × Fin 3 ↦ trip x.1 x.2) := by
    intro ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ heq
    have he' : e ⟨m₁.1 + t₁.1 * p, hbound m₁ t₁⟩ =
        e ⟨m₂.1 + t₂.1 * p, hbound m₂ t₂⟩ := Subtype.ext heq
    have hid : m₁.1 + t₁.1 * p = m₂.1 + t₂.1 * p := congrArg Fin.val (e.injective he')
    have hm1 : m₁.1 < p := m₁.2
    have hm2 : m₂.1 < p := m₂.2
    have ht1 : t₁.1 < 3 := t₁.2
    have ht2 : t₂.1 < 3 := t₂.2
    have htm : t₁.1 = t₂.1 := by
      rcases show (t₁.1 = 0 ∨ t₁.1 = 1 ∨ t₁.1 = 2) by omega with h1 | h1 | h1 <;>
        rcases show (t₂.1 = 0 ∨ t₂.1 = 1 ∨ t₂.1 = 2) by omega with h2 | h2 | h2 <;>
        simp [h1, h2] at hid ⊢ <;> omega
    have hmm : m₁.1 = m₂.1 := by rw [htm] at hid; omega
    exact Prod.ext (Fin.ext hmm) (Fin.ext htm)
  have htrip_sep_lt : ∀ m (t₁ t₂ : Fin 3), t₁.1 < t₂.1 → isSepPair p q (trip m t₁) (trip m t₂) := by
    intro m t₁ t₂ ht_lt
    let i₁ : Fin (3 * p) := ⟨m.1 + t₁.1 * p, hbound m t₁⟩
    let i₂ : Fin (3 * p) := ⟨m.1 + t₂.1 * p, hbound m t₂⟩
    have hm : m.1 < p := m.2
    have hcases : (t₁.1 = 0 ∧ t₂.1 = 1) ∨ (t₁.1 = 0 ∧ t₂.1 = 2) ∨ (t₁.1 = 1 ∧ t₂.1 = 2) := by
      have := t₁.2; have := t₂.2; omega
    have ht12 : i₁.1 + p ≤ i₂.1 := by
      change m.1 + t₁.1 * p + p ≤ m.1 + t₂.1 * p
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> omega
    have hi_le : i₁ ≤ i₂ := by change i₁.1 ≤ i₂.1; omega
    have hi_lt : i₁ < i₂ := lt_of_le_of_ne hi_le (fun h ↦ by
      have hv := congrArg Fin.val h; omega)
    have hlt_val : (trip m t₁).1 < (trip m t₂).1 := hg_mono hi_lt
    have hgap1 : p ≤ (trip m t₂).1 - (trip m t₁).1 := by
      have h1 := strictMono_fin_add_le hg_mono hi_le
      change g i₁ + (i₂.1 - i₁.1) ≤ g i₂ at h1
      change p ≤ g i₂ - g i₁
      omega
    have hgap2 : p ≤ q - (trip m t₂).1 + (trip m t₁).1 := by
      let i₀ : Fin (3 * p) := ⟨0, by omega⟩
      let iLast : Fin (3 * p) := ⟨3 * p - 1, by omega⟩
      have hi2_last : i₂.1 ≤ 3 * p - 1 := by
        change m.1 + t₂.1 * p ≤ 3 * p - 1
        rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2] <;> omega
      have hlow := strictMono_fin_add_le hg_mono (show i₀ ≤ i₁ from Nat.zero_le _)
      have hhigh := strictMono_fin_add_le hg_mono (show i₂ ≤ iLast from hi2_last)
      have hlast_lt : g iLast < q := (e iLast).1.2
      have hspan : (3 * p - 1 - i₂.1) + i₁.1 + 1 ≥ p := by
        change (3 * p - 1 - (m.1 + t₂.1 * p)) + (m.1 + t₁.1 * p) + 1 ≥ p
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> omega
      change g i₀ + (i₁.1 - i₀.1) ≤ g i₁ at hlow
      change g i₂ + (iLast.1 - i₂.1) ≤ g iLast at hhigh
      change p ≤ q - g i₂ + g i₁
      have hi0v : i₀.1 = 0 := rfl
      have hiLv : iLast.1 = 3 * p - 1 := rfl
      omega
    exact isSepPair_of_lt hlt_val hgap1 hgap2
  have htrip_sep : ∀ m t₁ t₂, t₁ ≠ t₂ → isSepPair p q (trip m t₁) (trip m t₂) := by
    intro m t₁ t₂ hne
    rcases lt_trichotomy t₁.1 t₂.1 with h | h | h
    · exact htrip_sep_lt m t₁ t₂ h
    · exact absurd (Fin.ext h) hne
    · exact isSepPair_symm.mp (htrip_sep_lt m t₂ t₁ h)
  let bad : Finset (Fin p) := Finset.univ.filter fun m ↦ ∃ t : Fin 3, trip m t ∈ D
  have hbad_card : bad.card ≤ D.card := by
    let f : Fin p → Fin q := fun m ↦
      if h : ∃ t : Fin 3, trip m t ∈ D then trip m h.choose else ⟨0, by omega⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter] at hm
      dsimp only [f]
      split_ifs with h
      · exact h.choose_spec
      · exact absurd hm.2 h
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
      dsimp only [f] at heq
      split_ifs at heq with h₁ h₂
      · have hpair := @htrip_inj (m₁, h₁.choose) (m₂, h₂.choose) heq
        exact congrArg Prod.fst hpair
      · exact absurd hm₂.2 h₂
      · exact absurd hm₁.2 h₁
      · exact absurd hm₁.2 h₁
  let good : Finset (Fin p) := Finset.univ \ bad
  have hgood_card : r ≤ good.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_card
  let eG : Fin r ≃o G := G.orderIsoOfFin hGcard
  refine ⟨fun m t ↦ trip (eG m).1 t, ?_, ?_, ?_⟩
  · intro ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ heq
    have hmt := @htrip_inj ((eG m₁).1, t₁) ((eG m₂).1, t₂) heq
    have hm : (eG m₁).1 = (eG m₂).1 := congrArg Prod.fst hmt
    have ht : t₁ = t₂ := congrArg Prod.snd hmt
    have hm' : m₁ = m₂ := eG.injective (Subtype.ext hm)
    exact Prod.ext hm' ht
  · intro m t
    have hmG : (eG m).1 ∈ good := hGsub (eG m).2
    rw [Finset.mem_sdiff, Finset.mem_filter] at hmG
    have hnotD : trip (eG m).1 t ∉ D := fun hD ↦ hmG.2 ⟨Finset.mem_univ _, ⟨t, hD⟩⟩
    have hinK' : trip (eG m).1 t ∈ K' := (e ⟨(eG m).1.1 + t.1 * p, hbound (eG m).1 t⟩).2
    rw [Finset.mem_union] at hinK'
    exact hinK'.resolve_right hnotD
  · intro m t₁ t₂ hne
    exact htrip_sep (eG m).1 t₁ t₂ hne

/-! ### Piecewise-Linear Majorant for $D(x) = \sin^2(x/2) - \frac{9}{8\pi} x$ -/

private def hallD (x : ℝ) : ℝ :=
  (Real.sin (x / 2)) ^ 2 - 9 / (8 * Real.pi) * x

private def hallSlope0 : ℝ :=
  Real.sqrt 3 / 4 - 9 / (8 * Real.pi)

private def hallT1 (x : ℝ) : ℝ :=
  hallSlope0 * (x - 2 * Real.pi / 3)

private def hallT2 (x : ℝ) : ℝ :=
  hallD (3 * Real.pi / 4) +
    (Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi)) * (x - 3 * Real.pi / 4)

private def hallT3 (x : ℝ) : ℝ :=
  1 - 9 / (8 * Real.pi) * x

private def hallU (x : ℝ) : ℝ :=
  max (-x / (8 * Real.pi)) (min (hallT1 x) (min (hallT2 x) (hallT3 x)))

private lemma hallSlope0_pos : 0 < hallSlope0 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h3sq : (2.25 : ℝ) < 3 := by norm_num
  have hsq : 1.5 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [hallSlope0]
  have h1 : 9 / (8 * Real.pi) < 9 / (8 * 3 : ℝ) := by gcongr
  linarith

private lemma hallD_eq_cos (x : ℝ) :
    hallD x = (1 - Real.cos x) / 2 - 9 / (8 * Real.pi) * x := by
  rw [hallD, Real.sin_sq_eq_half_sub]
  ring

private lemma hasDerivAt_hallD (x : ℝ) :
    HasDerivAt hallD (Real.sin x / 2 - 9 / (8 * Real.pi)) x := by
  have hd : HasDerivAt (fun y ↦ (1 : ℝ) / 2 - Real.cos y / 2 - 9 / (8 * Real.pi) * y)
      (0 - (-Real.sin x) / 2 - 9 / (8 * Real.pi) * 1) x :=
    ((hasDerivAt_const x ((1 : ℝ) / 2)).sub ((Real.hasDerivAt_cos x).div_const 2)).sub
      ((hasDerivAt_id x).const_mul (9 / (8 * Real.pi)))
  exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by rw [hallD_eq_cos]; ring)

private lemma hasDerivAt_hallD_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin y / 2 - 9 / (8 * Real.pi)) (Real.cos x / 2) x := by
  have hs := ((Real.hasDerivAt_sin x).div_const 2).sub (hasDerivAt_const x (9 / (8 * Real.pi)))
  exact hs.congr_deriv (by ring)

private lemma hallD_le_hallT3 (x : ℝ) : hallD x ≤ hallT3 x := by
  rw [hallD, hallT3]
  linarith [Real.sin_sq_le_one (x / 2)]

private lemma hallD_le_neg_chord {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    hallD x ≤ -x / (8 * Real.pi) := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hconv : ConvexOn ℝ (Set.Icc 0 (Real.pi / 2)) hallD := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (Real.pi / 2))
      (f' := fun y ↦ Real.sin y / 2 - 9 / (8 * Real.pi))
      (f'' := fun y ↦ Real.cos y / 2) ?_ ?_ ?_ ?_
    · exact Continuous.continuousOn
        (continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_hallD y).continuousAt)
    · exact fun y _ ↦ (hasDerivAt_hallD y).hasDerivWithinAt
    · exact fun y _ ↦ (hasDerivAt_hallD_deriv y).hasDerivWithinAt
    · rw [interior_Icc]
      intro y hy
      have hcos : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1], hy.2.le⟩
      linarith
  have h0 : hallD 0 = 0 := by simp [hallD]
  have hpi2 : hallD (Real.pi / 2) = -1 / 16 := by
    rw [hallD]
    have hs : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    rw [hs]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpi0.ne']
    nlinarith [hsq2]
  let t : ℝ := x / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg hx0 (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hxpi
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 2) = x := by
    dsimp [t]
    field_simp [hpi0.ne']
    ring
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hmem1 : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have hle := hconv.2 hmem0 hmem1 h1t ht0 (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul, h0, hpi2] at hle
  refine hle.trans_eq ?_
  dsimp [t]
  field_simp [hpi0.ne']
  ring

private lemma hallD_le_tangent_on_Icc {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2))
    (hx : x ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) :
    hallD x ≤ hallD x₀ + (Real.sin x₀ / 2 - 9 / (8 * Real.pi)) * (x - x₀) := by
  let g : ℝ → ℝ := fun y ↦ hallD x₀ + (Real.sin x₀ / 2 - 9 / (8 * Real.pi)) * (y - x₀) - hallD y
  have hg_deriv : ∀ y, HasDerivAt g ((Real.sin x₀ - Real.sin y) / 2) y := by
    intro y
    have hlin : HasDerivAt
        (fun z ↦ hallD x₀ + (Real.sin x₀ / 2 - 9 / (8 * Real.pi)) * (z - x₀))
        (Real.sin x₀ / 2 - 9 / (8 * Real.pi)) y := by
      have h1 := ((hasDerivAt_id y).sub_const x₀).const_mul (Real.sin x₀ / 2 - 9 / (8 * Real.pi))
      exact ((hasDerivAt_const y (hallD x₀)).add h1).congr_deriv (by ring)
    exact (hlin.sub (hasDerivAt_hallD y)).congr_deriv (by ring)
  have hg0 : g x₀ = 0 := by simp [g]
  have hsin_anti : AntitoneOn Real.sin (Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := Real.cos) ?_ ?_ ?_
    · exact Real.continuous_sin.continuousOn
    · exact fun y _ ↦ (Real.hasDerivAt_sin y).hasDerivWithinAt
    · rw [interior_Icc]
      intro y hy
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hy.1.le (by linarith [hy.2])
  have hg_nonneg : 0 ≤ g x := by
    rcases le_total x x₀ with hle | hge
    · have hanti : AntitoneOn g (Set.Icc (Real.pi / 2) x₀) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (f' := fun y ↦ (Real.sin x₀ - Real.sin y) / 2) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun y ↦ (hg_deriv y).continuousAt).continuousOn
        · exact fun y _ ↦ (hg_deriv y).hasDerivWithinAt
        · rw [interior_Icc]
          intro y hy
          have hsin := hsin_anti ⟨hy.1.le, by linarith [hy.2, hx₀.2]⟩ hx₀ hy.2.le
          linarith
      rw [← hg0]
      exact hanti ⟨hx.1, hle⟩ ⟨hx₀.1, le_rfl⟩ hle
    · have hmono : MonotoneOn g (Set.Icc x₀ (3 * Real.pi / 2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (f' := fun y ↦ (Real.sin x₀ - Real.sin y) / 2) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun y ↦ (hg_deriv y).continuousAt).continuousOn
        · exact fun y _ ↦ (hg_deriv y).hasDerivWithinAt
        · rw [interior_Icc]
          intro y hy
          have hsin := hsin_anti hx₀ ⟨by linarith [hx₀.1, hy.1], hy.2.le⟩ hy.1.le
          linarith
      rw [← hg0]
      exact hmono ⟨le_rfl, hx₀.2⟩ ⟨hge, hx.2⟩ hge
  dsimp [g] at hg_nonneg
  linarith

private lemma hallD_le_hallT1 {x : ℝ} (hx1 : Real.pi / 2 ≤ x) :
    hallD x ≤ hallT1 x := by
  have h2pi3 : (2 * Real.pi / 3 : ℝ) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hD0 : hallD (2 * Real.pi / 3) = 0 := by
    rw [hallD]
    have hs : Real.sin (2 * Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    rw [hs]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [Real.pi_pos.ne']
    nlinarith [hsq3]
  have hsin_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hT1_eq : hallT1 x =
      hallD (2 * Real.pi / 3) +
        (Real.sin (2 * Real.pi / 3) / 2 - 9 / (8 * Real.pi)) * (x - 2 * Real.pi / 3) := by
    rw [hallT1, hallSlope0, hD0, hsin_val]
    ring
  rcases le_or_gt x (3 * Real.pi / 2) with hx_mid | hx_hi
  · rw [hT1_eq]
    exact hallD_le_tangent_on_Icc h2pi3 ⟨hx1, hx_mid⟩
  · have hD_upper : hallD x ≤ -11 / 16 := by
      rw [hallD]
      have h1 : Real.sin (x / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h2 : 9 / (8 * Real.pi) * (3 * Real.pi / 2) ≤ 9 / (8 * Real.pi) * x := by
        gcongr
      have h3 : 9 / (8 * Real.pi) * (3 * Real.pi / 2) = 27 / 16 := by
        field_simp [Real.pi_pos.ne']
        ring
      linarith
    have hT1_pos : 0 ≤ hallT1 x := by
      rw [hallT1]
      exact mul_nonneg hallSlope0_pos.le (by linarith [Real.pi_pos])
    linarith

private lemma hallD_le_hallT2 {x : ℝ} (hx1 : Real.pi / 2 ≤ x) (hx2 : x ≤ 2 * Real.pi) :
    hallD x ≤ hallT2 x := by
  have h3pi4 : (3 * Real.pi / 4 : ℝ) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases le_or_gt x (3 * Real.pi / 2) with hx_mid | hx_hi
  · exact hallD_le_tangent_on_Icc h3pi4 ⟨hx1, hx_mid⟩
  · have hD_upper : hallD x ≤ -11 / 16 := by
      rw [hallD]
      have h1 : Real.sin (x / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h2 : 9 / (8 * Real.pi) * (3 * Real.pi / 2) ≤ 9 / (8 * Real.pi) * x := by
        gcongr
      have h3 : 9 / (8 * Real.pi) * (3 * Real.pi / 2) = 27 / 16 := by
        field_simp [Real.pi_pos.ne']
        ring
      linarith
    have hsin_val : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq2_lo : 1.4 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hD34 : hallD (3 * Real.pi / 4) = (2 + Real.sqrt 2) / 4 - 27 / 32 := by
      rw [hallD]
      have hs : Real.sin (3 * Real.pi / 4 / 2) ^ 2 = (2 + Real.sqrt 2) / 4 := by
        rw [Real.sin_sq_eq_half_sub, show 2 * (3 * Real.pi / 4 / 2) = 3 * Real.pi / 4 by ring,
          show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]
        ring
      rw [hs]
      field_simp [Real.pi_pos.ne']
      ring
    have hslope_neg : Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi) < 0 := by
      rw [hsin_val]
      have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
      have h9pi2 : 9 / (8 * (3.15 : ℝ)) < 9 / (8 * Real.pi) := by gcongr
      have hsq2'' : Real.sqrt 2 < 1.42 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hT2_ge : hallT2 (2 * Real.pi) ≤ hallT2 x := by
      rw [hallT2, hallT2]
      have : (Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi)) *
            (2 * Real.pi - 3 * Real.pi / 4) ≤
          (Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi)) * (x - 3 * Real.pi / 4) := by
        exact mul_le_mul_of_nonpos_left (by linarith) hslope_neg.le
      linarith
    have hT2_2pi : -11 / 16 ≤ hallT2 (2 * Real.pi) := by
      rw [hallT2, hD34, hsin_val]
      have h2 : (Real.sqrt 2 / 2 / 2 - 9 / (8 * Real.pi)) * (2 * Real.pi - 3 * Real.pi / 4) =
          Real.sqrt 2 * Real.pi * 5 / 16 - 45 / 32 := by
        field_simp [Real.pi_pos.ne']
        ring
      rw [h2]
      have hmul : 1.4 * 3 ≤ Real.sqrt 2 * Real.pi := by gcongr
      linarith
    linarith

private lemma hallD_le_hallU {x : ℝ} (hx0 : 0 ≤ x) (hx2pi : x ≤ 2 * Real.pi) :
    hallD x ≤ hallU x := by
  rw [hallU]
  rcases le_or_gt x (Real.pi / 2) with hx_lo | hx_hi
  · exact le_max_of_le_left (hallD_le_neg_chord hx0 hx_lo)
  · refine le_max_of_le_right (le_min (hallD_le_hallT1 hx_hi.le)
      (le_min (hallD_le_hallT2 hx_hi.le hx2pi) (hallD_le_hallT3 x)))

private lemma hallU_add_le_eighth (x : ℝ) : hallU x + x / (8 * Real.pi) ≤ 1 / 8 := by
  rw [hallU, ← le_sub_iff_add_le]
  refine max_le (by rw [neg_div]; linarith) ?_
  rw [le_sub_iff_add_le]
  rcases le_or_gt x (8 * Real.pi / 9) with hle | hgt
  · have hmin2 : min (hallT1 x) (min (hallT2 x) (hallT3 x)) ≤ hallT2 x :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq2_hi : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsin_val : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hD34 : hallD (3 * Real.pi / 4) = (2 + Real.sqrt 2) / 4 - 27 / 32 := by
      rw [hallD]
      have hs : Real.sin (3 * Real.pi / 4 / 2) ^ 2 = (2 + Real.sqrt 2) / 4 := by
        rw [Real.sin_sq_eq_half_sub, show 2 * (3 * Real.pi / 4 / 2) = 3 * Real.pi / 4 by ring,
          show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]
        ring
      rw [hs]
      field_simp [hpi0.ne']
      ring
    have hslope_pos : 0 ≤ Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi) +
        1 / (8 * Real.pi) := by
      rw [hsin_val]
      have hsq2_lo : 1.4 < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h8pi : 1 / Real.pi < 1 / 3 := by gcongr
      have hcalc : Real.sqrt 2 / 2 / 2 - 9 / (8 * Real.pi) + 1 / (8 * Real.pi) =
          Real.sqrt 2 / 4 - 1 / Real.pi := by
        field_simp [hpi0.ne']
        ring
      linarith
    have hmono : hallT2 x + x / (8 * Real.pi) ≤
        hallT2 (8 * Real.pi / 9) + (8 * Real.pi / 9) / (8 * Real.pi) := by
      rw [hallT2, hallT2]
      have heq1 : ∀ y : ℝ,
          hallD (3 * Real.pi / 4) +
            (Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi)) * (y - 3 * Real.pi / 4) +
            y / (8 * Real.pi) =
          (Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi) + 1 / (8 * Real.pi)) * y +
            (hallD (3 * Real.pi / 4) -
              (Real.sin (3 * Real.pi / 4) / 2 - 9 / (8 * Real.pi)) * (3 * Real.pi / 4)) := by
        intro y; ring
      rw [heq1 x, heq1 (8 * Real.pi / 9)]
      gcongr
    have hT2_bound : hallT2 (8 * Real.pi / 9) + (8 * Real.pi / 9) / (8 * Real.pi) ≤ 1 / 8 := by
      rw [hallT2, hD34, hsin_val]
      have hsimp : (2 + Real.sqrt 2) / 4 - 27 / 32 +
          (Real.sqrt 2 / 2 / 2 - 9 / (8 * Real.pi)) * (8 * Real.pi / 9 - 3 * Real.pi / 4) +
          8 * Real.pi / 9 / (8 * Real.pi) =
          -7 / 18 + Real.sqrt 2 * (1 / 4 + 5 * Real.pi / 144) := by
        field_simp [hpi0.ne']
        ring
      rw [hsimp]
      have hmul : Real.sqrt 2 * (1 / 4 + 5 * Real.pi / 144) ≤
          1.42 * (1 / 4 + 5 * 3.15 / 144) := by
        gcongr
      linarith
    linarith
  · have hmin3 : min (hallT1 x) (min (hallT2 x) (hallT3 x)) ≤ hallT3 x :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hT3_eq : hallT3 x + x / (8 * Real.pi) = 1 - x / Real.pi := by
      rw [hallT3]
      have hpi0 : 0 < Real.pi := Real.pi_pos
      field_simp [hpi0.ne']
      ring
    have hdiv : 8 / 9 ≤ x / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    linarith

/-! ### Main Discrete Hall Inequality -/

/-- **Discrete Hall Packing Inequality**: For `1 ≤ p`, `3 * p ≤ q`, and any nonnegative weights
`a : Fin q → ℝ` summing to `2 * π`, the cyclic `p`-block sums `S j` satisfy
`∑ j : Fin q, sin (S j / 2) ^ 2 ≤ 9 * p / 4`. -/
theorem hallDiscreteObj_le {p q : ℕ} (hp : 1 ≤ p) (hq : 3 * p ≤ q)
    {a : Fin q → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i : Fin q, a i = 2 * Real.pi) :
    hallDiscreteObj p q a ≤ 9 * (p : ℝ) / 4 := by
  have hpq : p ≤ q := by omega
  let S : Fin q → ℝ := circularBlockSum p q a
  have hS_nonneg : ∀ j, 0 ≤ S j := circularBlockSum_nonneg ha_nonneg
  have hS_le : ∀ j, S j ≤ 2 * Real.pi := fun j ↦
    (circularBlockSum_le_total hpq ha_nonneg j).trans_eq ha_sum
  have hS_sum : ∑ j : Fin q, S j = 2 * Real.pi * p := by
    rw [sum_circularBlockSum hpq, ha_sum]
    ring
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hD_sum : hallDiscreteObj p q a - 9 * (p : ℝ) / 4 = ∑ j : Fin q, hallD (S j) := by
    rw [hallDiscreteObj_apply]
    have h9 : 9 * (p : ℝ) / 4 = ∑ j : Fin q, 9 / (8 * Real.pi) * S j := by
      rw [← Finset.mul_sum, hS_sum]
      field_simp [hpi0.ne']
      ring
    rw [h9, ← Finset.sum_sub_distrib]
    rfl
  suffices hU_le : ∑ j : Fin q, hallU (S j) ≤ 0 by
    have hDU : ∑ j : Fin q, hallD (S j) ≤ ∑ j : Fin q, hallU (S j) :=
      Finset.sum_le_sum fun j _ ↦ hallD_le_hallU (hS_nonneg j) (hS_le j)
    linarith
  let K : Finset (Fin q) := Finset.univ.filter fun j ↦ -S j / (8 * Real.pi) ≤ hallT1 (S j)
  have h_notK : ∀ j ∉ K, hallU (S j) = -S j / (8 * Real.pi) := by
    intro j hj
    have hlt : hallT1 (S j) < -S j / (8 * Real.pi) := by
      by_contra hle
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    have hmin : min (hallT1 (S j)) (min (hallT2 (S j)) (hallT3 (S j))) ≤ -S j / (8 * Real.pi) :=
      (min_le_left _ _).trans hlt.le
    exact max_eq_left hmin
  have h_inK : ∀ j ∈ K, hallU (S j) ≤ hallT1 (S j) := by
    intro j hj
    have hle : -S j / (8 * Real.pi) ≤ hallT1 (S j) := (Finset.mem_filter.mp hj).2
    exact max_le hle (min_le_left _ _)
  rcases le_or_gt (3 * p) K.card with hge3p | hlt3p
  · calc ∑ j : Fin q, hallU (S j)
        = ∑ j ∈ K, hallU (S j) + ∑ j ∈ Finset.univ \ K, hallU (S j) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ K), add_comm]
      _ ≤ ∑ j ∈ K, hallT1 (S j) + ∑ j ∈ Finset.univ \ K, (-S j / (8 * Real.pi)) := by
          gcongr with j hj j hj
          · exact h_inK j hj
          · rw [Finset.mem_sdiff] at hj
            exact le_of_eq (h_notK j hj.2)
      _ ≤ ∑ j ∈ K, hallSlope0 * (S j - 2 * Real.pi / 3) + 0 := by
          refine add_le_add (le_of_eq rfl) (Finset.sum_nonpos fun j _ ↦ ?_)
          have : 0 ≤ S j := hS_nonneg j
          have : 0 ≤ 8 * Real.pi := by positivity
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ‹0 ≤ S j›) ‹0 ≤ 8 * Real.pi›
      _ = hallSlope0 * (∑ j ∈ K, S j - (K.card : ℝ) * (2 * Real.pi / 3)) := by
          rw [add_zero, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 0 := by
          have hSK : ∑ j ∈ K, S j ≤ 2 * Real.pi * p :=
            (Finset.sum_le_univ_sum_of_nonneg hS_nonneg).trans_eq hS_sum
          have hKcard : ((3 * p : ℕ) : ℝ) ≤ (K.card : ℝ) := Nat.cast_le.mpr hge3p
          have hpar : 2 * Real.pi * p ≤ (K.card : ℝ) * (2 * Real.pi / 3) := by
            push_cast at hKcard
            calc 2 * Real.pi * p = (3 * (p : ℝ)) * (2 * Real.pi / 3) := by ring
              _ ≤ (K.card : ℝ) * (2 * Real.pi / 3) :=
                mul_le_mul_of_nonneg_right hKcard (by positivity)
          exact mul_nonpos_of_nonneg_of_nonpos hallSlope0_pos.le (by linarith)
  · rcases le_or_gt K.card (2 * p) with hle2p | hgt2p
    · have hsum_split : ∑ j : Fin q, hallU (S j) =
          ∑ j ∈ K, (hallU (S j) + S j / (8 * Real.pi)) - (p : ℝ) / 4 := by
        have hS_total : ∑ j : Fin q, S j / (8 * Real.pi) = (p : ℝ) / 4 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, hS_sum]
          field_simp [hpi0.ne']
          ring
        rw [← hS_total, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
          ← Finset.sum_sdiff (Finset.subset_univ K), add_comm (∑ j ∈ Finset.univ \ K, _)]
        refine add_eq_left.mpr (Finset.sum_eq_zero fun j hj ↦ ?_)
        rw [Finset.mem_sdiff] at hj
        rw [h_notK j hj.2]
        ring
      rw [hsum_split]
      have hK_le : ∑ j ∈ K, (hallU (S j) + S j / (8 * Real.pi)) ≤ (K.card : ℝ) * (1 / 8) := by
        calc ∑ j ∈ K, (hallU (S j) + S j / (8 * Real.pi))
            ≤ ∑ _j ∈ K, (1 / 8 : ℝ) := Finset.sum_le_sum fun j _ ↦ hallU_add_le_eighth (S j)
          _ = (K.card : ℝ) * (1 / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hKc : (K.card : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hle2p
      linarith
    · let r := K.card - 2 * p
      have hKr : K.card = 2 * p + r := by omega
      have hr : r ≤ p := by omega
      obtain ⟨T, hT_inj, hT_mem, hT_sep⟩ := exists_disjoint_separated_triples hp hq hKr hr
      let U : Finset (Fin q) := Finset.univ.image (fun x : Fin r × Fin 3 ↦ T x.1 x.2)
      have hU_sub : U ⊆ K := by
        intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨x, _, rfl⟩ := hj
        exact hT_mem x.1 x.2
      let R : Finset (Fin q) := K \ U
      have hR_card : R.card = 2 * (p - r) := by
        have hU_card : U.card = 3 * r := by
          rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
          ring
        rw [Finset.card_sdiff_of_subset hU_sub, hKr, hU_card]
        omega
      have hU_sum : ∑ j ∈ U, (hallU (S j) + S j / (8 * Real.pi)) ≤ (r : ℝ) / 4 := by
        have hU_eq : ∀ f : Fin q → ℝ,
            ∑ j ∈ U, f j = ∑ m : Fin r, (f (T m 0) + f (T m 1) + f (T m 2)) := by
          intro f
          rw [Finset.sum_image (fun x _ y _ h ↦ hT_inj h), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Fin.sum_univ_three]
        rw [hU_eq (fun j ↦ hallU (S j) + S j / (8 * Real.pi))]
        have htriple_le : ∀ m : Fin r,
            (hallU (S (T m 0)) + S (T m 0) / (8 * Real.pi)) +
            (hallU (S (T m 1)) + S (T m 1) / (8 * Real.pi)) +
            (hallU (S (T m 2)) + S (T m 2) / (8 * Real.pi)) ≤ 1 / 4 := by
          intro m
          have hT1_0 := h_inK (T m 0) (hT_mem m 0)
          have hT1_1 := h_inK (T m 1) (hT_mem m 1)
          have hT1_2 := h_inK (T m 2) (hT_mem m 2)
          have hs01 := hT_sep m 0 1 (by decide)
          have hs12 := hT_sep m 1 2 (by decide)
          have hs20 := hT_sep m 2 0 (by decide)
          have hS_trip : S (T m 0) + S (T m 1) + S (T m 2) ≤ 2 * Real.pi :=
            (sum_triple_le_total hp hpq ha_nonneg hs01 hs12 hs20).trans_eq ha_sum
          have hlin : hallT1 (S (T m 0)) + S (T m 0) / (8 * Real.pi) +
              (hallT1 (S (T m 1)) + S (T m 1) / (8 * Real.pi)) +
              (hallT1 (S (T m 2)) + S (T m 2) / (8 * Real.pi)) =
              (hallSlope0 + 1 / (8 * Real.pi)) * (S (T m 0) + S (T m 1) + S (T m 2) - 2 * Real.pi) +
                1 / 4 := by
            simp only [hallT1]
            field_simp [hpi0.ne']
            ring
          have hslope : 0 ≤ hallSlope0 + 1 / (8 * Real.pi) :=
            add_nonneg hallSlope0_pos.le (by positivity)
          have hneg : (hallSlope0 + 1 / (8 * Real.pi)) *
              (S (T m 0) + S (T m 1) + S (T m 2) - 2 * Real.pi) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hslope (by linarith)
          linarith
        calc ∑ m : Fin r, _ ≤ ∑ _m : Fin r, (1 / 4 : ℝ) := Finset.sum_le_sum fun m _ ↦ htriple_le m
          _ = (r : ℝ) / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      have hR_sum : ∑ j ∈ R, (hallU (S j) + S j / (8 * Real.pi)) ≤ ((p - r : ℕ) : ℝ) / 4 := by
        calc ∑ j ∈ R, (hallU (S j) + S j / (8 * Real.pi))
            ≤ ∑ _j ∈ R, (1 / 8 : ℝ) := Finset.sum_le_sum fun j _ ↦ hallU_add_le_eighth (S j)
          _ = (R.card : ℝ) * (1 / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((p - r : ℕ) : ℝ) / 4 := by
            rw [hR_card]
            push_cast
            ring
      have hsum_split : ∑ j : Fin q, hallU (S j) =
          ∑ j ∈ U, (hallU (S j) + S j / (8 * Real.pi)) +
          ∑ j ∈ R, (hallU (S j) + S j / (8 * Real.pi)) - (p : ℝ) / 4 := by
        have hK_split : ∑ j ∈ K, (hallU (S j) + S j / (8 * Real.pi)) =
            ∑ j ∈ U, (hallU (S j) + S j / (8 * Real.pi)) +
            ∑ j ∈ R, (hallU (S j) + S j / (8 * Real.pi)) := by
          rw [add_comm, Finset.sum_sdiff hU_sub]
        have hS_total : ∑ j : Fin q, S j / (8 * Real.pi) = (p : ℝ) / 4 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, hS_sum]
          field_simp [hpi0.ne']
          ring
        rw [← hK_split, ← hS_total, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
          ← Finset.sum_sdiff (Finset.subset_univ K), add_comm (∑ j ∈ Finset.univ \ K, _)]
        refine add_eq_left.mpr (Finset.sum_eq_zero fun j hj ↦ ?_)
        rw [Finset.mem_sdiff] at hj
        rw [h_notK j hj.2]
        ring
      rw [hsum_split]
      have hpr_cast : (r : ℝ) + ((p - r : ℕ) : ℝ) = (p : ℝ) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hr]
      linarith

end Papers.arxiv_2401_10434
