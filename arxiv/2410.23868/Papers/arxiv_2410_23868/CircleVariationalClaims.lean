module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.CircleConfigRepr

/-!
# Structural Reductions and First-Order Boundary Stationarity (Claim 3.3)

Establishes the structural properties of a minimal-excess configuration
$p_\star = (a_0, \dots, a_{2n-1}, L) \in \Delta_n$ in the proof of Proposition 3.2:

1. **Complementation symmetry (`exists_compl_configDomain`)**: replacing $A^{p_\star}$ by
   $S \setminus A^{p_\star}$ produces a configuration $p' \in \Delta_n$ with equal excess
   $\eta(A^{p'}) = \eta(A^{p_\star})$ and complementary density $\xi' = 1 - \xi$.
2. **Degenerate-endpoint reduction (`exists_reduction_of_not_strict_endpoints`)**: if
   $(a, L) \in \Delta_{n+1}$ fails strict interior separation $0 < a_0 < \dots < a_{2n+1} < L$,
   then either $A^p = \mathrm{Set.univ}$, or $A^p$ reduces to a union of $n$ circle intervals, or
   a circular rotation moves $(a, L)$ to a configuration in $\Delta_{n+1}$ with strict interior
   separation $0 < a'_0 < \dots < a'_{2n+1} < L$ and identical excess.
3. **Frontier stationarity (`claim1_symmUnitDensity_endpoint`)**: at an interior minimizer
   ($0 < a_0 < a_1 < \dots < a_{2n-1} < L$), the symmetric unit-arc density satisfies
   $g_{A^{p_\star}}(\pi_L(a_j)) = 1 + \frac{2\xi - 1}{W(\xi)}$ for every $j < 2n$ (Claim 3.3).

## Main declarations

* `configCircleInterval`, `strict_configCircleSet_properties`: decomposition into $n$ arcs,
  disjoint closures, and frontier containment in $\{\pi_L(a_j) : j < 2n\}$.
* `exists_compl_configDomain`: complementation symmetry on `ConfigDomain n`.
* `exists_reduction_of_not_strict_endpoints`: reduction to $\mathrm{Set.univ}$, $n$ intervals, or
  strictly separated interior endpoints in `(0, L)`.
* `claim1_symmUnitDensity_endpoint`: first-order stationarity $g_{A^{p_\star}}(\pi_L(a_j)) =
  1 + \frac{2\xi - 1}{W(\xi)}$ at all $2n$ endpoints (Claim 3.3).

## Source correspondence

Formalizes the complementation reduction, endpoint strictness, and Claim 3.3 (`\label{claim:1}`,
`\label{eq:1959}`) in `main.tex` (lines 1041–1154).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Decomposition, strict separation, and frontier of `configCircleSet` -/

/-- The $i$-th circular arc $\pi_L([a_{2i}, a_{2i+1}))$ of a configuration tuple $a$. -/
def configCircleInterval {n : ℕ} (L : ℝ) (a : Fin (2 * n) → ℝ) (i : Fin n) :
    Set (AddCircle L) :=
  ((↑) : ℝ → AddCircle L) '' Set.Ico (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩)

theorem isCircleInterval_configCircleInterval {n : ℕ} (L : ℝ) (a : Fin (2 * n) → ℝ) (i : Fin n) :
    IsCircleInterval (configCircleInterval L a i) :=
  ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩

theorem configCircleSet_eq_iUnion {n : ℕ} (L : ℝ) (a : Fin (2 * n) → ℝ) :
    configCircleSet L a = ⋃ i : Fin n, configCircleInterval L a i := by
  ext y
  rw [configCircleSet_def, configRealSet_def]
  simp only [configCircleInterval, mem_image, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hxi⟩, hy⟩ ↦ ⟨i, x, hxi, hy⟩, fun ⟨i, x, hxi, hy⟩ ↦ ⟨x, ⟨i, hxi⟩, hy⟩⟩

/-- When $0 < a_0 < a_1 < \dots < a_{2n-1} < L$, the $n$ arcs `configCircleInterval L a i` are
pairwise disjoint, have pairwise disjoint closures, and their union has frontier contained in
$\{\pi_L(a_j) : j < 2n\}$. -/
theorem strict_configCircleSet_properties {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * n) → ℝ} (hstrict : StrictMono a)
    (ha0 : ∀ j, 0 < a j) (haL : ∀ j, a j < L) :
    Pairwise (Disjoint on configCircleInterval L a) ∧
    Pairwise (Disjoint on fun i ↦ closure (configCircleInterval L a i)) ∧
    frontier (configCircleSet L a) ⊆ ⋃ j : Fin (2 * n), {((a j : ℝ) : AddCircle L)} := by
  let π : ℝ → AddCircle L := (↑)
  have hcl_sub : ∀ i : Fin n,
      closure (configCircleInterval L a i) ⊆
        π '' Set.Icc (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩) := by
    intro i
    have hcomp : IsCompact (π '' Set.Icc (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩)) :=
      isCompact_Icc.image (AddCircle.continuous_mk' L)
    exact hcomp.isClosed.closure_subset_iff.mpr (image_mono Ico_subset_Icc_self)
  have hcl_disj : Pairwise (Disjoint on fun i ↦ closure (configCircleInterval L a i)) := by
    intro i j hij
    dsimp only [onFun]
    rw [Set.disjoint_left]
    intro y hyi hyj
    obtain ⟨s, hs, rfl⟩ := hcl_sub i hyi
    obtain ⟨t, ht, hst⟩ := hcl_sub j hyj
    have hsQ : s ∈ Set.Ico 0 (0 + L) := by
      rw [zero_add]
      exact ⟨(ha0 _).le.trans hs.1, lt_of_le_of_lt hs.2 (haL _)⟩
    have htQ : t ∈ Set.Ico 0 (0 + L) := by
      rw [zero_add]
      exact ⟨(ha0 _).le.trans ht.1, lt_of_le_of_lt ht.2 (haL _)⟩
    have hst_eq : t = s := (AddCircle.coe_eq_coe_iff_of_mem_Ico htQ hsQ).mp hst
    subst hst_eq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsep : a ⟨2 * i.val + 1, by omega⟩ < a ⟨2 * j.val, by omega⟩ :=
        hstrict (Fin.mk_lt_mk.mpr (by omega))
      linarith [hs.2, ht.1]
    · have hsep : a ⟨2 * j.val + 1, by omega⟩ < a ⟨2 * i.val, by omega⟩ :=
        hstrict (Fin.mk_lt_mk.mpr (by omega))
      linarith [ht.2, hs.1]
  have hdisj : Pairwise (Disjoint on configCircleInterval L a) := fun i j hij ↦
    (hcl_disj hij).mono subset_closure subset_closure
  have hfront : frontier (configCircleSet L a) ⊆ ⋃ j : Fin (2 * n), {π (a j)} := by
    intro y hy
    rw [configCircleSet_eq_iUnion, frontier, mem_sdiff] at hy
    have hcl_eq : closure (⋃ i : Fin n, configCircleInterval L a i) =
        ⋃ i : Fin n, closure (configCircleInterval L a i) :=
      closure_iUnion_of_finite (configCircleInterval L a)
    rw [hcl_eq, mem_iUnion] at hy
    obtain ⟨i, hyi⟩ := hy.1
    obtain ⟨t, ht, rfl⟩ := hcl_sub i hyi
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact mem_iUnion.mpr ⟨⟨2 * i.val, by omega⟩, mem_singleton _⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact mem_iUnion.mpr ⟨⟨2 * i.val + 1, by omega⟩, mem_singleton _⟩
      · exfalso
        apply hy.2
        have hopen :
            IsOpen (π '' Set.Ioo (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩)) :=
          QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
        refine mem_interior.mpr
          ⟨π '' Set.Ioo (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩),
            ?_, hopen, ⟨t, ⟨hgt, hlt⟩, rfl⟩⟩
        exact (image_mono Ioo_subset_Ico_self).trans (subset_iUnion (configCircleInterval L a) i)
  exact ⟨hdisj, hcl_disj, hfront⟩

/-! ### Complementation symmetry on `ConfigDomain n` -/

/-- Replacing $A^p$ ($p = (a, L) \in \mathrm{ConfigDomain}\ n$, $n \ge 1$) by its complement
$S \setminus A^p$ shifted by $-\pi_L(a_0)$ yields a configuration $p' = (a', L) \in
\mathrm{ConfigDomain}\ n$ with identical excess $\eta(A^{p'}) = \eta(A^p)$ and complementary
measure $\lambda(A^{p'}) = L - \lambda(A^p)$. -/
theorem exists_compl_configDomain {n : ℕ} (hn : 1 ≤ n) {a : Fin (2 * n) → ℝ} {L : ℝ}
    [Fact (0 < L)] (hp : (a, L) ∈ ConfigDomain n) :
    ∃ a' : Fin (2 * n) → ℝ,
      (a', L) ∈ ConfigDomain n ∧
      smallDiffExcess L (configCircleSet L a') = smallDiffExcess L (configCircleSet L a) ∧
      volume.real (configCircleSet L a') = L - volume.real (configCircleSet L a) := by
  let a0 := a ⟨0, by omega⟩
  let a' : Fin (2 * n) → ℝ := fun j ↦
    if hj : j.val + 1 < 2 * n then a ⟨j.val + 1, hj⟩ - a0 else L
  have ha'0 : ∀ j, 0 ≤ a' j := by
    intro j; dsimp only [a']; split_ifs with hj
    · have hle : a ⟨0, by omega⟩ ≤ a ⟨j.val + 1, hj⟩ :=
        hp.1 (Fin.mk_le_mk.mpr (by omega))
      linarith
    · linarith [hp.2.2.2.1]
  have ha'L : ∀ j, a' j ≤ L := by
    intro j; dsimp only [a']; split_ifs with hj
    · linarith [hp.2.2.1 ⟨j.val + 1, hj⟩, hp.2.1 ⟨0, by omega⟩]
    · exact le_rfl
  have ha'_mono : Monotone a' := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    dsimp only [a']
    split_ifs with hi hj hj'
    · have hle : a ⟨i.val + 1, hi⟩ ≤ a ⟨j.val + 1, hj⟩ :=
        hp.1 (Fin.mk_le_mk.mpr (by omega))
      linarith
    · linarith [hp.2.2.1 ⟨i.val + 1, hi⟩, hp.2.1 ⟨0, by omega⟩]
    · exfalso; omega
    · exact le_rfl
  refine ⟨a', ⟨ha'_mono, ha'0, ha'L, hp.2.2.2.1, hp.2.2.2.2⟩, ?_⟩
  let π : ℝ → AddCircle L := (↑)
  have hB'_eq : configRealSet a' =
      (fun t ↦ t - a0) '' (Set.Ico a0 (a0 + L) \ configRealSet a) := by
    ext t
    rw [configRealSet_def, configRealSet_def]
    simp only [mem_iUnion, mem_image, mem_sdiff, Set.mem_Ico]
    constructor
    · rintro ⟨i, hti⟩
      refine ⟨t + a0, ⟨⟨?_, ?_⟩, ?_⟩, add_sub_cancel_right t a0⟩
      · have h0 := ha'0 ⟨2 * i.val, by omega⟩
        linarith [hti.1]
      · have hL := ha'L ⟨2 * i.val + 1, by omega⟩
        linarith [hti.2]
      · rintro ⟨k, htk⟩
        dsimp only [a'] at hti
        by_cases hi_last : i.val + 1 = n
        · have h0 : 2 * i.val + 1 < 2 * n := by omega
          have h1 : ¬ (2 * i.val + 1 + 1 < 2 * n) := by omega
          simp only [h0, h1, ↓reduceDIte] at hti
          have hk_le : k.val ≤ i.val := by omega
          have hle : a ⟨2 * k.val + 1, by omega⟩ ≤ a ⟨2 * i.val + 1, by omega⟩ :=
            hp.1 (Fin.mk_le_mk.mpr (by omega))
          linarith [hti.1, htk.2]
        · have h0 : 2 * i.val + 1 < 2 * n := by omega
          have h1 : 2 * i.val + 1 + 1 < 2 * n := by omega
          simp only [h0, h1, ↓reduceDIte] at hti
          rcases le_or_gt k.val i.val with hle_k | hgt_k
          · have hle : a ⟨2 * k.val + 1, by omega⟩ ≤ a ⟨2 * i.val + 1, by omega⟩ :=
              hp.1 (Fin.mk_le_mk.mpr (by omega))
            linarith [hti.1, htk.2]
          · have hle : a ⟨2 * i.val + 2, by omega⟩ ≤ a ⟨2 * k.val, by omega⟩ :=
              hp.1 (Fin.mk_le_mk.mpr (by omega))
            linarith [hti.2, htk.1]
    · rintro ⟨s, ⟨⟨hs0, hsL⟩, hnot⟩, rfl⟩
      have hnot_all : ∀ k : Fin n,
          ¬ (a ⟨2 * k.val, by omega⟩ ≤ s ∧ s < a ⟨2 * k.val + 1, by omega⟩) :=
        fun k hk ↦ hnot ⟨k, hk⟩
      by_cases h_ge_last : a ⟨2 * (n - 1) + 1, by omega⟩ ≤ s
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        dsimp only [a']
        have h0 : 2 * (n - 1) + 1 < 2 * n := by omega
        have h1 : ¬ (2 * (n - 1) + 1 + 1 < 2 * n) := by omega
        simp only [h0, h1, ↓reduceDIte]
        exact ⟨sub_le_sub_right h_ge_last a0, sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact hsL)⟩
      · push Not at h_ge_last
        have hn1_lt : n - 1 < n := Nat.sub_lt hn zero_lt_one
        have h_ex : ∃ (m : ℕ) (hm : m < n), s < a ⟨2 * m + 1, by omega⟩ :=
          ⟨n - 1, hn1_lt, h_ge_last⟩
        let m := Nat.find h_ex
        have hm_lt : m < n := (Nat.find_spec h_ex).1
        have hm_hi : s < a ⟨2 * m + 1, by omega⟩ := (Nat.find_spec h_ex).2
        have hs_lt_even : s < a ⟨2 * m, by omega⟩ :=
          lt_of_not_ge fun hle_s ↦ hnot_all ⟨m, hm_lt⟩ ⟨hle_s, hm_hi⟩
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · exfalso
          have ha0_eq : a ⟨2 * m, by omega⟩ = a0 := by
            congr 1; exact Fin.ext (by dsimp; omega)
          linarith [hs0, ha0_eq, hs_lt_even]
        · have hm1_lt : m - 1 < n := lt_trans (Nat.sub_lt hm_pos zero_lt_one) hm_lt
          have hm1_bound : 2 * (Nat.find h_ex - 1) + 1 < 2 * n := by
            have : m - 1 < n := hm1_lt
            omega
          have hprev : ¬ s < a ⟨2 * (m - 1) + 1, by omega⟩ := by
            intro hlt
            have hlt' : s < a ⟨2 * (Nat.find h_ex - 1) + 1, hm1_bound⟩ := hlt
            exact Nat.find_min h_ex (Nat.sub_lt hm_pos zero_lt_one) ⟨hm1_lt, hlt'⟩
          have hnot_lt : a ⟨2 * (m - 1) + 1, by omega⟩ ≤ s := le_of_not_gt hprev
          refine ⟨⟨m - 1, hm1_lt⟩, ?_⟩
          dsimp only [a']
          have h0 : 2 * (m - 1) + 1 < 2 * n := by omega
          have h1 : 2 * (m - 1) + 1 + 1 < 2 * n := by omega
          simp only [h0, h1, ↓reduceDIte]
          have hidx_lo : a ⟨2 * (m - 1) + 1, h0⟩ ≤ s := hnot_lt
          have hidx_hi : s < a ⟨2 * (m - 1) + 1 + 1, h1⟩ := by
            convert hs_lt_even using 2
            exact Fin.ext (by dsimp; omega)
          exact ⟨sub_le_sub_right hidx_lo a0, sub_lt_sub_right hidx_hi a0⟩
  have hA'_eq : (-π a0) +ᵥ (configCircleSet L a)ᶜ = configCircleSet L a' := by
    ext y
    let t := AddCircle.measurableEquivIco L 0 y
    have ht_mem : t.1 ∈ Set.Ico 0 L := by simpa only [zero_add] using t.2
    have ht_eq : π t.1 = y := (AddCircle.measurableEquivIco L 0).symm_apply_apply y
    have hat_mem : a0 + t.1 ∈ Set.Ico a0 (a0 + L) :=
      ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    rw [← ht_eq, configCircleSet_def, configCircleSet_def]
    simp only [mem_vadd_set_iff_neg_vadd_mem, neg_neg, mem_compl_iff,
      mem_image, hB'_eq, vadd_eq_add]
    constructor
    · intro hnot
      refine ⟨(t : ℝ), ⟨a0 + (t : ℝ), ⟨hat_mem, fun hatB ↦ hnot ⟨a0 + (t : ℝ), hatB, ?_⟩⟩,
        add_sub_cancel_left a0 (t : ℝ)⟩, rfl⟩
      dsimp only [π]
      exact AddCircle.coe_add L a0 (t : ℝ)
    · rintro ⟨r, ⟨u, ⟨hu_ico, hu_not⟩, rfl⟩, htu⟩
      have hu_eq : u = a0 + (t : ℝ) := by
        have h1 : π u = π (a0 + (t : ℝ)) := by
          dsimp only [π] at htu ⊢
          calc (u : AddCircle L) = (a0 + (u - a0) : ℝ) := by ring_nf
            _ = (a0 : AddCircle L) + ((u - a0 : ℝ) : AddCircle L) := AddCircle.coe_add L a0 _
            _ = (a0 : AddCircle L) + ((t : ℝ) : AddCircle L) := by rw [htu]
            _ = ((a0 + (t : ℝ) : ℝ) : AddCircle L) := (AddCircle.coe_add L a0 (t : ℝ)).symm
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hu_ico hat_mem).mp h1
      subst hu_eq
      rintro ⟨v, hvB, hvu⟩
      have hv0 : v ∈ Set.Ico 0 L := configRealSet_subset_Ico hp.2.1 hp.2.2.1 hvB
      have ha0_le_v : a0 ≤ v := by
        rw [configRealSet_def, mem_iUnion] at hvB
        obtain ⟨k, hkv, _⟩ := hvB
        exact (hp.1 (Fin.mk_le_mk.mpr (by omega : 0 ≤ 2 * k.val))).trans hkv
      have hv_ico : v ∈ Set.Ico a0 (a0 + L) :=
        ⟨ha0_le_v, lt_of_lt_of_le hv0.2 (by linarith [hp.2.1 ⟨0, by omega⟩])⟩
      have hvs : v = a0 + (t : ℝ) :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico hv_ico hat_mem).mp hvu
      exact hu_not (hvs ▸ hvB)
  have hA_meas : MeasurableSet (configCircleSet L a) := by
    rw [configCircleSet_eq_iUnion]
    exact MeasurableSet.iUnion fun i ↦ (isCircleInterval_configCircleInterval L a i).measurableSet
  have hex_compl :
      smallDiffExcess L (configCircleSet L a)ᶜ = smallDiffExcess L (configCircleSet L a) :=
    (smallDiffExcess_eq_of_partition hp.2.2.2.1 hA_meas hA_meas.compl disjoint_compl_right
      (union_compl_self _)).symm
  have hex_eq :
      smallDiffExcess L (configCircleSet L a') = smallDiffExcess L (configCircleSet L a) := by
    rw [← hA'_eq, smallDiffExcess_vadd, hex_compl]
  have hvol_eq : volume.real (configCircleSet L a') = L - volume.real (configCircleSet L a) := by
    rw [← hA'_eq, measureReal_def, measure_vadd, ← measureReal_def]
    have hsum : volume.real (configCircleSet L a) + volume.real (configCircleSet L a)ᶜ = L := by
      rw [← measureReal_union disjoint_compl_right hA_meas.compl
        (measure_ne_top _ _) (measure_ne_top _ _), union_compl_self, measureReal_def,
        AddCircle.measure_univ]
      have hpos : 0 < L := Fact.out
      exact ENNReal.toReal_ofReal hpos.le
    linarith
  exact ⟨hex_eq, hvol_eq⟩

/-! ### Degenerate-endpoint reduction -/

/-- If $(a, L) \in \mathrm{ConfigDomain}\ (n + 1)$ does not satisfy strict interior separation
$0 < a_0 < a_1 < \dots < a_{2n+1} < L$, then either $A^p = \mathrm{Set.univ}$, or $A^p$ agrees
almost everywhere with a union of $n$ circle intervals, or a rotation of $A^p$ equals $A^{p'}$
for some $(a', L) \in \mathrm{ConfigDomain}\ (n + 1)$ satisfying strict interior separation. -/
theorem exists_reduction_of_not_strict_endpoints {n : ℕ} {L : ℝ} [Fact (0 < L)]
    {a : Fin (2 * (n + 1)) → ℝ} (hp : (a, L) ∈ ConfigDomain (n + 1))
    (hnot : ¬ (StrictMono a ∧ (∀ j, 0 < a j) ∧ (∀ j, a j < L))) :
    (configCircleSet L a = Set.univ) ∨
    (∃ (I : Fin n → Set (AddCircle L)),
      (∀ i, IsCircleInterval (I i)) ∧ configCircleSet L a =ᵐ[volume] ⋃ i, I i) ∨
    (∃ a' : Fin (2 * (n + 1)) → ℝ,
      (a', L) ∈ ConfigDomain (n + 1) ∧
      StrictMono a' ∧ (∀ j, 0 < a' j) ∧ (∀ j, a' j < L) ∧
      smallDiffExcess L (configCircleSet L a') = smallDiffExcess L (configCircleSet L a) ∧
      volume.real (configCircleSet L a') = volume.real (configCircleSet L a)) := by
  let π : ℝ → AddCircle L := (↑)
  have hLpos : 0 < L := Fact.out
  by_cases hstrict : StrictMono a
  · by_cases h0_eq : a ⟨0, by omega⟩ = 0
    · by_cases hL_eq : a ⟨2 * n + 1, by omega⟩ = L
      · rcases n with _ | m
        · left
          rw [eq_univ_iff_forall]
          intro y
          let t := AddCircle.measurableEquivIco L 0 y
          have ht_mem : t.1 ∈ Set.Ico 0 L := by simpa only [zero_add] using t.2
          have ht_eq : π t.1 = y := (AddCircle.measurableEquivIco L 0).symm_apply_apply y
          rw [configCircleSet_def, configRealSet_def]
          simp only [mem_image, mem_iUnion, Set.mem_Ico]
          refine ⟨(t : ℝ), ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩, ht_eq⟩
          have h0_eq' : a ⟨2 * (0 : Fin 1).val, by omega⟩ = 0 := h0_eq
          have hL_eq' : a ⟨2 * (0 : Fin 1).val + 1, by omega⟩ = L := hL_eq
          exact ⟨h0_eq'.le.trans ht_mem.1, hL_eq' ▸ ht_mem.2⟩
        · right; left
          let I_wrap : Set (AddCircle L) :=
            π '' Set.Ico (a ⟨2 * (m + 1), by omega⟩ - L) (a ⟨1, by omega⟩)
          let I : Fin (m + 1) → Set (AddCircle L) := fun i ↦
            if hi : i.val = 0 then I_wrap
            else configCircleInterval L a ⟨i.val, by omega⟩
          refine ⟨I, fun i ↦ ?_, ?_⟩
          · dsimp only [I]; split_ifs
            · exact ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩
            · exact isCircleInterval_configCircleInterval L a _
          · suffices h : configCircleSet L a = ⋃ i, I i by rw [h]
            ext y
            have hwrap_eq : I_wrap =
                configCircleInterval L a ⟨0, by omega⟩ ∪
                  configCircleInterval L a ⟨m + 1, by omega⟩ := by
              ext z
              simp only [I_wrap, configCircleInterval, mem_image, Set.mem_Ico, mem_union]
              constructor
              · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
                by_cases ht0 : t < 0
                · refine Or.inr ⟨t + L, ⟨by linarith, by linarith [hL_eq]⟩, ?_⟩
                  dsimp only [π]; rw [AddCircle.coe_add L, AddCircle.coe_period, add_zero]
                · refine Or.inl ⟨t, ⟨?_, ht2⟩, rfl⟩
                  linarith [not_lt.mp ht0, h0_eq]
              · rintro (⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩)
                · refine ⟨t, ⟨?_, ht2⟩, rfl⟩
                  have hge : a ⟨2 * (m + 1), by omega⟩ ≤ L := hp.2.2.1 _
                  linarith [h0_eq]
                · refine ⟨t - L, ⟨by linarith, ?_⟩, ?_⟩
                  · have ha1 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ :=
                      hstrict (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
                    linarith [hL_eq, h0_eq]
                  · dsimp only [π]; rw [AddCircle.coe_sub L, AddCircle.coe_period, sub_zero]
            rw [configCircleSet_eq_iUnion]
            simp only [mem_iUnion, I]
            constructor
            · rintro ⟨i, hyi⟩
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                refine ⟨⟨0, by omega⟩, ?_⟩
                simp only [↓reduceDIte, hwrap_eq, mem_union]
                exact Or.inl (hi_eq ▸ hyi)
              · by_cases hilast : i.val = m + 1
                · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext hilast
                  refine ⟨⟨0, by omega⟩, ?_⟩
                  simp only [↓reduceDIte, hwrap_eq, mem_union]
                  exact Or.inr (hi_eq ▸ hyi)
                · refine ⟨⟨i.val, by omega⟩, ?_⟩
                  simp only [hi0, ↓reduceDIte]
                  exact hyi
            · rintro ⟨i, hyi⟩
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, hwrap_eq, mem_union] at hyi
                rcases hyi with h1 | h2
                · exact ⟨⟨0, by omega⟩, h1⟩
                · exact ⟨⟨m + 1, by omega⟩, h2⟩
              · simp only [hi0, ↓reduceDIte] at hyi
                exact ⟨⟨i.val, by omega⟩, hyi⟩
      · right; right
        have hlast_lt : a ⟨2 * n + 1, by omega⟩ < L :=
          lt_of_le_of_ne (hp.2.2.1 _) hL_eq
        let δ := (L - a ⟨2 * n + 1, by omega⟩) / 2
        have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hlast_lt)
        let a' : Fin (2 * (n + 1)) → ℝ := fun j ↦ a j + δ
        have ha'_strict : StrictMono a' := by
          intro i j hij; simp only [a', add_lt_add_iff_right]; exact hstrict hij
        have ha'_0 : ∀ j, 0 < a' j := fun j ↦ by
          dsimp only [a']; linarith [hp.2.1 j]
        have ha'_L : ∀ j, a' j < L := fun j ↦ by
          dsimp only [a', δ]
          have hle : a j ≤ a ⟨2 * n + 1, by omega⟩ := hp.1 (Fin.mk_le_mk.mpr (by omega))
          linarith
        have hshift_eq : (π δ) +ᵥ configCircleSet L a = configCircleSet L a' := by
          ext y
          rw [configCircleSet_def, configCircleSet_def, configRealSet_def, configRealSet_def]
          simp only [mem_vadd_set_iff_neg_vadd_mem, mem_image,
            mem_iUnion, vadd_eq_add, a']
          constructor
          · rintro ⟨t, ⟨i, ht⟩, hty⟩
            refine ⟨t + δ, ⟨i, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
            dsimp only [π] at hty ⊢
            calc ((t + δ : ℝ) : AddCircle L) = (t : AddCircle L) + (δ : AddCircle L) :=
                  AddCircle.coe_add L t δ
              _ = (-(δ : AddCircle L) + y) + (δ : AddCircle L) := by rw [hty]
              _ = y := by abel
          · rintro ⟨t, ⟨i, ht⟩, rfl⟩
            refine ⟨t - δ, ⟨i, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
            dsimp only [π]; rw [AddCircle.coe_sub L]; abel
        refine ⟨a', ⟨ha'_strict.monotone, fun j ↦ (ha'_0 j).le, fun j ↦ (ha'_L j).le,
          hp.2.2.2.1, hp.2.2.2.2⟩, ha'_strict, ha'_0, ha'_L, ?_, ?_⟩
        · rw [← hshift_eq, smallDiffExcess_vadd]
        · rw [← hshift_eq, measureReal_def, measure_vadd, ← measureReal_def]
    · right; right
      have ha0_pos : 0 < a ⟨0, by omega⟩ := lt_of_le_of_ne (hp.2.1 _) (Ne.symm h0_eq)
      let δ := a ⟨0, by omega⟩ / 2
      have hδ_pos : 0 < δ := half_pos ha0_pos
      let a' : Fin (2 * (n + 1)) → ℝ := fun j ↦ a j - δ
      have ha'_strict : StrictMono a' := by
        intro i j hij; simp only [a', sub_lt_sub_iff_right]; exact hstrict hij
      have ha'_0 : ∀ j, 0 < a' j := fun j ↦ by
        dsimp only [a', δ]
        have hle : a ⟨0, by omega⟩ ≤ a j := hp.1 (Fin.mk_le_mk.mpr (by omega : 0 ≤ j.val))
        linarith
      have ha'_L : ∀ j, a' j < L := fun j ↦ by
        dsimp only [a', δ]; linarith [hp.2.2.1 j]
      have hshift_eq : (-π δ) +ᵥ configCircleSet L a = configCircleSet L a' := by
        ext y
        rw [configCircleSet_def, configCircleSet_def, configRealSet_def, configRealSet_def]
        simp only [mem_vadd_set_iff_neg_vadd_mem, neg_neg,
          mem_image, mem_iUnion, vadd_eq_add, a']
        constructor
        · rintro ⟨t, ⟨i, ht⟩, hty⟩
          refine ⟨t - δ, ⟨i, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
          dsimp only [π] at hty ⊢
          calc ((t - δ : ℝ) : AddCircle L) = (t : AddCircle L) - (δ : AddCircle L) :=
                AddCircle.coe_sub L t δ
            _ = ((δ : AddCircle L) + y) - (δ : AddCircle L) := by rw [hty]
            _ = y := add_sub_cancel_left (δ : AddCircle L) y
        · rintro ⟨t, ⟨i, ht⟩, rfl⟩
          refine ⟨t + δ, ⟨i, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
          dsimp only [π]; rw [AddCircle.coe_add L]; abel
      refine ⟨a', ⟨ha'_strict.monotone, fun j ↦ (ha'_0 j).le, fun j ↦ (ha'_L j).le,
        hp.2.2.2.1, hp.2.2.2.2⟩, ha'_strict, ha'_0, ha'_L, ?_, ?_⟩
      · rw [← hshift_eq, smallDiffExcess_vadd]
      · rw [← hshift_eq, measureReal_def, measure_vadd, ← measureReal_def]
  · right; left
    have hex_eq : ∃ (k : ℕ) (hk : k + 1 < 2 * (n + 1)),
        a ⟨k, by omega⟩ = a ⟨k + 1, hk⟩ := by
      by_contra hall
      push Not at hall
      apply hstrict
      intro i j hij
      have hstep : ∀ (d : ℕ) (hd : i.val + d + 1 < 2 * (n + 1)),
          a ⟨i.val, by omega⟩ < a ⟨i.val + d + 1, hd⟩ := by
        intro d
        induction d with
        | zero =>
            intro hd
            exact lt_of_le_of_ne (hp.1 (Fin.mk_le_mk.mpr (by omega : i.val ≤ i.val + 0 + 1)))
              (hall i.val hd)
        | succ d ih =>
            intro hd
            have hd' : i.val + d + 1 < 2 * (n + 1) := by omega
            refine lt_trans (ih hd') (lt_of_le_of_ne ?_ (hall (i.val + d + 1) hd))
            exact hp.1 (Fin.mk_le_mk.mpr (by omega : i.val + d + 1 ≤ i.val + (d + 1) + 1))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
      have hj_lt : i.val + d + 1 < 2 * (n + 1) := by omega
      have hd_eq : j = ⟨i.val + d + 1, hj_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hd_eq]
      exact hstep d hj_lt
    obtain ⟨k, hk_lt, hk_eq⟩ := hex_eq
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · let I : Fin n → Set (AddCircle L) := fun i ↦
        if i.val < m then configCircleInterval L a ⟨i.val, by omega⟩
        else configCircleInterval L a ⟨i.val + 1, by omega⟩
      refine ⟨I, fun i ↦ ?_, ?_⟩
      · dsimp only [I]; split_ifs <;> exact isCircleInterval_configCircleInterval L a _
      · suffices h : configCircleSet L a = ⋃ i, I i by rw [h]
        ext y
        rw [configCircleSet_eq_iUnion]
        simp only [mem_iUnion, I]
        constructor
        · rintro ⟨i, hyi⟩
          by_cases him : i.val = m
          · have hempty : configCircleInterval L a i = ∅ := by
              have h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * (n + 1))) = ⟨k, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨k + 1, hk_lt⟩ :=
                Fin.ext (by dsimp; omega)
              dsimp only [configCircleInterval]
              rw [h0, h1, hk_eq, Set.Ico_self, image_empty]
            rw [hempty] at hyi
            exact hyi.elim
          · by_cases hlt : i.val < m
            · refine ⟨⟨i.val, by omega⟩, ?_⟩
              simp only [hlt, ↓reduceIte]; exact hyi
            · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
              have hnot : ¬ i.val - 1 < m := by omega
              have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i :=
                Fin.ext (by dsimp; omega)
              simp only [hnot, ↓reduceIte, hidx]; exact hyi
        · rintro ⟨i, hyi⟩
          split_ifs at hyi with hlt
          · exact ⟨⟨i.val, by omega⟩, hyi⟩
          · exact ⟨⟨i.val + 1, by omega⟩, hyi⟩
    · let I_merge : Set (AddCircle L) :=
        π '' Set.Ico (a ⟨2 * m, by omega⟩) (a ⟨2 * m + 3, by omega⟩)
      let I : Fin n → Set (AddCircle L) := fun i ↦
        if i.val < m then configCircleInterval L a ⟨i.val, by omega⟩
        else if i.val = m then I_merge
        else configCircleInterval L a ⟨i.val + 1, by omega⟩
      refine ⟨I, fun i ↦ ?_, ?_⟩
      · dsimp only [I]; split_ifs
        · exact isCircleInterval_configCircleInterval L a _
        · exact ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩
        · exact isCircleInterval_configCircleInterval L a _
      · suffices h : configCircleSet L a = ⋃ i, I i by rw [h]
        have hmerge_eq : I_merge =
            configCircleInterval L a ⟨m, by omega⟩ ∪
              configCircleInterval L a ⟨m + 1, by omega⟩ := by
          have heq1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨2 * m + 2, by omega⟩ : Fin (2 * (n + 1))) = ⟨k + 1, hk_lt⟩ :=
            Fin.ext (by dsimp; omega)
          have h1 : a ⟨2 * m + 1, by omega⟩ = a ⟨2 * m + 2, by omega⟩ := by
            rw [heq1, heq2, hk_eq]
          have hle1 : a ⟨2 * m, by omega⟩ ≤ a ⟨2 * m + 1, by omega⟩ :=
            hp.1 (Fin.mk_le_mk.mpr (by omega : 2 * m ≤ 2 * m + 1))
          have hle2 : a ⟨2 * m + 2, by omega⟩ ≤ a ⟨2 * m + 3, by omega⟩ :=
            hp.1 (Fin.mk_le_mk.mpr (by omega : 2 * m + 2 ≤ 2 * m + 3))
          have hico : Set.Ico (a ⟨2 * m, by omega⟩) (a ⟨2 * m + 3, by omega⟩) =
              Set.Ico (a ⟨2 * m, by omega⟩) (a ⟨2 * m + 1, by omega⟩) ∪
                Set.Ico (a ⟨2 * m + 2, by omega⟩) (a ⟨2 * m + 3, by omega⟩) := by
            rw [← h1]
            exact (Set.Ico_union_Ico_eq_Ico hle1 (h1 ▸ hle2)).symm
          have hidx1 : (⟨2 * (m + 1), by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * m + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨2 * (m + 1) + 1, by omega⟩ : Fin (2 * (n + 1))) = ⟨2 * m + 3, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp only [I_merge, configCircleInterval]
          rw [hidx1, hidx2, hico, image_union]
        ext y
        rw [configCircleSet_eq_iUnion]
        simp only [mem_iUnion, I]
        constructor
        · rintro ⟨i, hyi⟩
          by_cases hlt : i.val < m
          · refine ⟨⟨i.val, by omega⟩, ?_⟩
            simp only [hlt, ↓reduceIte]; exact hyi
          · by_cases him : i.val = m
            · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext him
              refine ⟨⟨m, by omega⟩, ?_⟩
              simp only [lt_irrefl, hmerge_eq]
              exact Or.inl (hi_eq ▸ hyi)
            · by_cases him1 : i.val = m + 1
              · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him1
                refine ⟨⟨m, by omega⟩, ?_⟩
                simp only [lt_irrefl, hmerge_eq]
                exact Or.inr (hi_eq ▸ hyi)
              · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
                have h1 : ¬ i.val - 1 < m := by omega
                have h2 : ¬ i.val - 1 = m := by omega
                have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i :=
                  Fin.ext (by dsimp; omega)
                simp only [h1, h2, hidx]; exact hyi
        · rintro ⟨i, hyi⟩
          split_ifs at hyi with hlt him
          · exact ⟨⟨i.val, by omega⟩, hyi⟩
          · rw [hmerge_eq, mem_union] at hyi
            rcases hyi with h1 | h2
            · exact ⟨⟨m, by omega⟩, h1⟩
            · exact ⟨⟨m + 1, by omega⟩, h2⟩
          · exact ⟨⟨i.val + 1, by omega⟩, hyi⟩

/-! ### Claim 3.3: First-order stationarity at frontier endpoints -/

private lemma abs_forwardUnitDensity_sub_le {L : ℝ} [Fact (0 < L)]
    {A B : Set (AddCircle L)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (x : AddCircle L) :
    |forwardUnitDensity A x - forwardUnitDensity B x| ≤ volume.real (symmDiff A B) := by
  simp only [forwardUnitDensity_def]
  let U := unitArc x
  have hU : MeasurableSet U := measurableSet_unitArc x
  have h1_fin : volume (U ∩ A) ≠ ⊤ := measure_ne_top _ _
  have h2_fin : volume (U ∩ B) ≠ ⊤ := measure_ne_top _ _
  have hsub : symmDiff (U ∩ A) (U ∩ B) ⊆ symmDiff A B := by
    rintro y (⟨⟨hyU, hyA⟩, hnot⟩ | ⟨⟨hyU, hyB⟩, hnot⟩)
    · exact Or.inl ⟨hyA, fun hyB ↦ hnot ⟨hyU, hyB⟩⟩
    · exact Or.inr ⟨hyB, fun hyA ↦ hnot ⟨hyU, hyA⟩⟩
  have hdiff_eq : volume.real (U ∩ A) - volume.real (U ∩ B) =
      volume.real ((U ∩ A) \ (U ∩ B)) - volume.real ((U ∩ B) \ (U ∩ A)) := by
    have hm1 := measureReal_inter_add_sdiff (hU.inter hB) h1_fin
    have hm2 := measureReal_inter_add_sdiff (hU.inter hA) h2_fin
    rw [inter_comm (U ∩ B)] at hm2
    linarith
  have hsd_eq : volume.real (symmDiff (U ∩ A) (U ∩ B)) =
      volume.real ((U ∩ A) \ (U ∩ B)) + volume.real ((U ∩ B) \ (U ∩ A)) :=
    measureReal_symmDiff_eq (hU.inter hA) (hU.inter hB)
  rw [hdiff_eq, abs_le]
  have hmono : volume.real (symmDiff (U ∩ A) (U ∩ B)) ≤ volume.real (symmDiff A B) :=
    measureReal_mono hsub
  have hnn1 : 0 ≤ volume.real ((U ∩ A) \ (U ∩ B)) := measureReal_nonneg
  have hnn2 : 0 ≤ volume.real ((U ∩ B) \ (U ∩ A)) := measureReal_nonneg
  exact ⟨by linarith, by linarith⟩

/-- Lipschitz continuity of `symmUnitDensity` in $A \mathbin{\triangle} B$. -/
theorem abs_symmUnitDensity_sub_le {L : ℝ} [Fact (0 < L)]
    {A B : Set (AddCircle L)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (x : AddCircle L) :
    |symmUnitDensity A x - symmUnitDensity B x| ≤ 2 * volume.real (symmDiff A B) := by
  have h1 := abs_forwardUnitDensity_sub_le hA hB x
  have h2 := abs_forwardUnitDensity_sub_le hA hB (x - ((1 : ℝ) : AddCircle L))
  simp only [symmUnitDensity_def]
  calc
    |(forwardUnitDensity A x + forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L))) -
        (forwardUnitDensity B x + forwardUnitDensity B (x - ((1 : ℝ) : AddCircle L)))|
        = |(forwardUnitDensity A x - forwardUnitDensity B x) +
            (forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L)) -
              forwardUnitDensity B (x - ((1 : ℝ) : AddCircle L)))| := by ring_nf
    _ ≤ |forwardUnitDensity A x - forwardUnitDensity B x| +
          |forwardUnitDensity A (x - ((1 : ℝ) : AddCircle L)) -
            forwardUnitDensity B (x - ((1 : ℝ) : AddCircle L))| := abs_add_le _ _
    _ ≤ 2 * volume.real (symmDiff A B) := by linarith

end Papers.arxiv_2410_23868
