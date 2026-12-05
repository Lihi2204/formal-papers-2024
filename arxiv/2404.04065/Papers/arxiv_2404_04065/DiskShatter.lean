module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal and Dual Shatter Bounds for Planar Disks

Proves both the primal shatter bound (`|ℱ| ≤ (n + 1)^4` via paraboloid lifting, 5-point Radon's
theorem, and Sauer–Shelah) and the quadratic dual shatter bound (`π*(m) ≤ 4m² + 1` via downward
rays onto circular arcs and IVT) for closed Euclidean disks in `ℝ²`, strictly under standard Lean
axioms.

## Main results

* `card_diskSubsets_le`: `n` planar points admit at most `(n + 1)^4` distinct closed-disk subsets.
* `card_diskIncidenceVectors_le`: `m` closed disks in `ℝ²` realize at most `4 * m^2 + 1` distinct
  incidence vectors on any finite planar point set.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Sauer–Shelah & Primal Shatter Bound for Closed Disks -/

/-- A family `ℱ` of subsets of `α` shatters `s : Finset α` if every subset of `s` is realized
as `S ∩ s` for some `S ∈ ℱ`. -/
private def Shatters {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (s : Finset α) : Prop :=
  ∀ A ⊆ s, ∃ S ∈ ℱ, S ∩ s = A

private lemma sauer_shelah {α : Type*} [DecidableEq α] :
    ∀ (m d : ℕ) (U : Finset α) (ℱ : Finset (Finset α)),
      U.card = m → (∀ S ∈ ℱ, S ⊆ U) →
      (∀ s ⊆ U, s.card = d + 1 → ¬ Shatters ℱ s) →
      ℱ.card ≤ ∑ k ∈ Finset.range (d + 1), m.choose k := by
  intro m
  induction m with
  | zero =>
    intro d U ℱ hU hsub _
    have hUe : U = ∅ := Finset.card_eq_zero.mp hU
    have hFsub : ℱ ⊆ {∅} := fun S hS ↦
      Finset.mem_singleton.mpr (Finset.subset_empty.mp (hUe ▸ hsub S hS))
    calc ℱ.card ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hFsub
      _ = 1 := Finset.card_singleton ∅
      _ ≤ ∑ k ∈ Finset.range (d + 1), (0 : ℕ).choose k := by
        rw [Finset.sum_range_succ']; simp
  | succ m ihm =>
    intro d
    induction d with
    | zero =>
      intro U ℱ _ hsub hno
      have hcard : ℱ.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ ↦ ?_
        by_contra hne
        have hdiff : ∃ x, (x ∈ S₁ ∧ x ∉ S₂) ∨ (x ∈ S₂ ∧ x ∉ S₁) := by
          by_contra hall; push Not at hall
          exact hne (Finset.ext fun x ↦ ⟨(hall x).1, (hall x).2⟩)
        obtain ⟨x, hx | hx⟩ := hdiff
        · have hxU : x ∈ U := hsub S₁ hS₁ hx.1
          apply hno {x} (Finset.singleton_subset_iff.mpr hxU) (Finset.card_singleton x)
          intro A hA
          rcases Finset.subset_singleton_iff.mp hA with rfl | rfl
          · exact ⟨S₂, hS₂, Finset.inter_singleton_of_notMem hx.2⟩
          · exact ⟨S₁, hS₁, Finset.inter_singleton_of_mem hx.1⟩
        · have hxU : x ∈ U := hsub S₂ hS₂ hx.1
          apply hno {x} (Finset.singleton_subset_iff.mpr hxU) (Finset.card_singleton x)
          intro A hA
          rcases Finset.subset_singleton_iff.mp hA with rfl | rfl
          · exact ⟨S₁, hS₁, Finset.inter_singleton_of_notMem hx.2⟩
          · exact ⟨S₂, hS₂, Finset.inter_singleton_of_mem hx.1⟩
      simpa using hcard
    | succ d _ =>
      intro U ℱ hU hsub hno
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxU⟩ := hUne
      let U' := U.erase x
      have hU' : U'.card = m := by rw [Finset.card_erase_of_mem hxU, hU]; omega
      let F0 := ℱ.filter (fun S ↦ x ∉ S)
      let F1 := (ℱ.filter (fun S ↦ x ∈ S)).image (fun S ↦ S.erase x)
      let Fdrop := F0 ∪ F1
      let Fboth := F0 ∩ F1
      have hF1_card : F1.card = (ℱ.filter (fun S ↦ x ∈ S)).card := by
        refine Finset.card_image_of_injOn fun S₁ h₁ S₂ h₂ heq ↦ ?_
        have h1x : x ∈ S₁ := (Finset.mem_filter.mp h₁).2
        have h2x : x ∈ S₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.insert_erase h1x, ← Finset.insert_erase h2x, heq]
      have hF_card : ℱ.card = Fdrop.card + Fboth.card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun S ↦ x ∈ S)
        have hcup := Finset.card_union_add_card_inter F0 F1
        change Fdrop.card + Fboth.card = F0.card + F1.card at hcup
        change (ℱ.filter (fun S ↦ x ∈ S)).card + F0.card = ℱ.card at hpart
        omega
      have hFdrop_sub : ∀ S ∈ Fdrop, S ⊆ U' := by
        intro S hS
        rcases Finset.mem_union.mp hS with h0 | h1
        · obtain ⟨hSF, hxS⟩ := Finset.mem_filter.mp h0
          exact Finset.subset_erase.mpr ⟨hsub S hSF, hxS⟩
        · obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.erase_subset_erase x (hsub T (Finset.mem_filter.mp hTF).1)
      have hFboth_sub : ∀ S ∈ Fboth, S ⊆ U' := fun S hS ↦
        hFdrop_sub S (Finset.mem_union_left _ (Finset.mem_inter.mp hS).1)
      have hFdrop_no : ∀ s ⊆ U', s.card = (d + 1) + 1 → ¬ Shatters Fdrop s := by
        intro s hs hsc hsh
        have hxns : x ∉ s := fun h ↦ (Finset.mem_erase.mp (hs h)).1 rfl
        apply hno s (hs.trans (Finset.erase_subset x U)) hsc
        intro A hA
        obtain ⟨T, hTd, hTs⟩ := hsh A hA
        rcases Finset.mem_union.mp hTd with h0 | h1
        · exact ⟨T, (Finset.mem_filter.mp h0).1, hTs⟩
        · obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp h1
          refine ⟨S, (Finset.mem_filter.mp hSF).1, ?_⟩
          rw [← hTs]; ext y
          simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hyS, hys⟩ ↦ ⟨⟨fun h ↦ hxns (h ▸ hys), hyS⟩, hys⟩,
            fun ⟨⟨_, hyS⟩, hys⟩ ↦ ⟨hyS, hys⟩⟩
      have hFboth_no : ∀ s ⊆ U', s.card = d + 1 → ¬ Shatters Fboth s := by
        intro s hs hsc hsh
        have hxns : x ∉ s := fun h ↦ (Finset.mem_erase.mp (hs h)).1 rfl
        have hins_sub : insert x s ⊆ U :=
          Finset.insert_subset hxU (hs.trans (Finset.erase_subset x U))
        have hins_card : (insert x s).card = (d + 1) + 1 := by
          rw [Finset.card_insert_of_notMem hxns, hsc]
        apply hno (insert x s) hins_sub hins_card
        intro A hA
        let A' := A.erase x
        have hA's : A' ⊆ s := by
          intro y hy
          have hyA := Finset.mem_erase.mp hy
          rcases Finset.mem_insert.mp (hA hyA.2) with rfl | hys
          · exact absurd rfl hyA.1
          · exact hys
        obtain ⟨T, hTb, hTs⟩ := hsh A' hA's
        obtain ⟨hT0, hT1⟩ := Finset.mem_inter.mp hTb
        by_cases hxA : x ∈ A
        · obtain ⟨S, hSF, hST⟩ := Finset.mem_image.mp hT1
          obtain ⟨hSFm, hxS⟩ := Finset.mem_filter.mp hSF
          refine ⟨S, hSFm, ?_⟩
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp [hxS, hxA]
          · have h1 : y ∈ T ↔ y ∈ S := by rw [← hST]; simp [Finset.mem_erase, hyx]
            have h2 : y ∈ A' ↔ y ∈ A := by simp [A', Finset.mem_erase, hyx]
            constructor
            · rintro ⟨hyS, rfl | hys⟩
              · exact absurd rfl hyx
              · exact h2.mp (hTs ▸ Finset.mem_inter.mpr ⟨h1.mpr hyS, hys⟩)
            · intro hyA
              have hmem := Finset.mem_inter.mp (hTs.symm ▸ h2.mpr hyA)
              exact ⟨h1.mp hmem.1, Or.inr hmem.2⟩
        · obtain ⟨hTF, hxT⟩ := Finset.mem_filter.mp hT0
          refine ⟨T, hTF, ?_⟩
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp [hxT, hxA]
          · have h2 : y ∈ A' ↔ y ∈ A := by simp [A', Finset.mem_erase, hyx]
            constructor
            · rintro ⟨hyT, rfl | hys⟩
              · exact absurd rfl hyx
              · exact h2.mp (hTs ▸ Finset.mem_inter.mpr ⟨hyT, hys⟩)
            · intro hyA
              have hmem := Finset.mem_inter.mp (hTs.symm ▸ h2.mpr hyA)
              exact ⟨hmem.1, Or.inr hmem.2⟩
      have h1 := ihm (d + 1) U' Fdrop hU' hFdrop_sub hFdrop_no
      have h2 := ihm d U' Fboth hU' hFboth_sub hFboth_no
      have hsum : (∑ k ∈ Finset.range (d + 2), m.choose k) +
          (∑ k ∈ Finset.range (d + 1), m.choose k) =
          ∑ k ∈ Finset.range (d + 2), (m + 1).choose k := by
        rw [Finset.sum_range_succ' (fun k ↦ (m + 1).choose k) (d + 1)]
        rw [Finset.sum_range_succ' (fun k ↦ m.choose k) (d + 1)]
        simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib,
          Nat.succ_eq_add_one]
        omega
      have h12 : Fdrop.card + Fboth.card ≤
          (∑ k ∈ Finset.range (d + 2), m.choose k) + (∑ k ∈ Finset.range (d + 1), m.choose k) :=
        Nat.add_le_add h1 h2
      rw [hF_card]; exact h12.trans hsum.le

/-- The set of distinct subsets of `Fin n` induced by closed Euclidean disks on `pts`. -/
noncomputable def diskSubsets {n : ℕ} (pts : Fin n → Point2) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter fun S ↦
    ∃ (c : Point2) (r : ℝ), ∀ i : Fin n, i ∈ S ↔ dist (pts i) c ≤ r

/-- Membership characterization for `diskSubsets`. -/
theorem mem_diskSubsets_iff {n : ℕ} (pts : Fin n → Point2) (S : Finset (Fin n)) :
    S ∈ diskSubsets pts ↔ ∃ (c : Point2) (r : ℝ), ∀ i : Fin n, i ∈ S ↔ dist (pts i) c ≤ r := by
  classical
  simp [diskSubsets]

/-- Lifting a planar point to `ℝ⁴` linearizes every closed disk as a half-space. -/
private def liftParaboloid (p : Point2) : Fin 4 → ℝ :=
  ![p 0, p 1, p 0 ^ 2 + p 1 ^ 2, 1]

private lemma disk_eq_halfspace (p c : Point2) (r : ℝ) (hr : 0 ≤ r) :
    dist p c ≤ r ↔
      ∑ j : Fin 4, (![-2 * c 0, -2 * c 1, 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2] : Fin 4 → ℝ) j *
        liftParaboloid p j ≤ 0 := by
  have hsq : dist p c ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have hsum : ∑ j : Fin 4,
      (![-2 * c 0, -2 * c 1, 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2] : Fin 4 → ℝ) j *
        liftParaboloid p j = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 - r ^ 2 := by
    simp [Fin.sum_univ_four, liftParaboloid]; ring
  rw [hsum, sub_nonpos, ← hsq]
  constructor
  · intro h; exact sq_le_sq' (by linarith [dist_nonneg (x := p) (y := c)]) h
  · intro h; nlinarith [dist_nonneg (x := p) (y := c)]

/-- Radon's theorem + Sauer–Shelah: `n` planar points admit at most `(n + 1)^4` closed-disk
subsets. -/
theorem card_diskSubsets_le {n : ℕ} (pts : Fin n → Point2) :
    (diskSubsets pts).card ≤ (n + 1) ^ 4 := by
  classical
  have hno : ∀ s ⊆ (Finset.univ : Finset (Fin n)), s.card = 5 → ¬ Shatters (diskSubsets pts) s := by
    intro s _ hsc hsh
    have hnotli : ¬ LinearIndependent ℝ (fun i : { i // i ∈ s } ↦ liftParaboloid (pts i.1)) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      simp [Fintype.card_coe, hsc] at hle
    rw [Fintype.not_linearIndependent_iff] at hnotli
    obtain ⟨g, hgsum, j₀, hj₀⟩ := hnotli
    let α : Fin n → ℝ := fun i ↦ if h : i ∈ s then g ⟨i, h⟩ else 0
    have hα_sum : ∀ j : Fin 4, ∑ i ∈ s, α i * liftParaboloid (pts i) j = 0 := by
      intro j
      have h0 := congrFun hgsum j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [← h0, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [α, i.2]
    have hsum0 : ∑ i ∈ s, α i = 0 := by simpa [liftParaboloid] using hα_sum 3
    let A := s.filter (fun i ↦ 0 < α i)
    let B := s.filter (fun i ↦ α i < 0)
    have hAne : A.Nonempty := by
      by_contra hAe; rw [Finset.not_nonempty_iff_eq_empty] at hAe
      have hle : ∀ i ∈ s, α i ≤ 0 := fun i hi ↦ by
        by_contra hgt; push Not at hgt
        exact (Finset.eq_empty_iff_forall_notMem.mp hAe) i (Finset.mem_filter.mpr ⟨hi, hgt⟩)
      have hall0 : ∀ i ∈ s, α i = 0 := fun i hi ↦ by
        by_contra hne
        have hlt : α i < 0 := lt_of_le_of_ne (hle i hi) hne
        have h1 := Finset.add_sum_erase s α hi
        have h2 : ∑ k ∈ s.erase i, α k ≤ 0 :=
          Finset.sum_nonpos fun k hk ↦ hle k (Finset.mem_of_mem_erase hk)
        linarith
      exact hj₀ (by simpa [α, j₀.2] using hall0 j₀.1 j₀.2)
    have hBne : B.Nonempty := by
      by_contra hBe; rw [Finset.not_nonempty_iff_eq_empty] at hBe
      have hge : ∀ i ∈ s, 0 ≤ α i := fun i hi ↦ by
        by_contra hlt; push Not at hlt
        exact (Finset.eq_empty_iff_forall_notMem.mp hBe) i (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      obtain ⟨a, ha⟩ := hAne
      have has := (Finset.mem_filter.mp ha).1
      have ha_pos := (Finset.mem_filter.mp ha).2
      have h1 := Finset.add_sum_erase s α has
      have h2 : 0 ≤ ∑ k ∈ s.erase a, α k :=
        Finset.sum_nonneg fun k hk ↦ hge k (Finset.mem_of_mem_erase hk)
      linarith
    obtain ⟨S, hSF, hSA⟩ := hsh A (Finset.filter_subset _ s)
    obtain ⟨_, c, r, hSc⟩ := Finset.mem_filter.mp hSF
    have hr : 0 ≤ r := by
      obtain ⟨a, ha⟩ := hAne
      have haS : a ∈ S := (Finset.mem_inter.mp (hSA.symm ▸ ha)).1
      exact le_trans dist_nonneg ((hSc a).mp haS)
    let w : Fin 4 → ℝ := ![-2 * c 0, -2 * c 1, 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2]
    have hlin0 : ∑ i ∈ s, α i * (∑ j : Fin 4, w j * liftParaboloid (pts i) j) = 0 := by
      calc ∑ i ∈ s, α i * (∑ j : Fin 4, w j * liftParaboloid (pts i) j)
          = ∑ i ∈ s, ∑ j : Fin 4, w j * (α i * liftParaboloid (pts i) j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin 4, w j * (∑ i ∈ s, α i * liftParaboloid (pts i) j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
        _ = 0 := by simp [hα_sum]
    have hterm_le : ∀ i ∈ s, α i * (∑ j : Fin 4, w j * liftParaboloid (pts i) j) ≤ 0 := by
      intro i hi
      rcases lt_trichotomy (α i) 0 with hlt | heq | hgt
      · have hiB : i ∉ A := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
        have hiS : i ∉ S := fun hS ↦ hiB (hSA ▸ Finset.mem_inter.mpr ⟨hS, hi⟩)
        have hpos : 0 < ∑ j : Fin 4, w j * liftParaboloid (pts i) j := by
          by_contra hle; push Not at hle
          exact hiS ((hSc i).mpr ((disk_eq_halfspace (pts i) c r hr).mpr hle))
        exact (mul_neg_of_neg_of_pos hlt hpos).le
      · simp [heq]
      · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨hi, hgt⟩
        have hiS : i ∈ S := (Finset.mem_inter.mp (hSA.symm ▸ hiA)).1
        have hle : ∑ j : Fin 4, w j * liftParaboloid (pts i) j ≤ 0 :=
          (disk_eq_halfspace (pts i) c r hr).mp ((hSc i).mp hiS)
        exact mul_nonpos_of_nonneg_of_nonpos hgt.le hle
    obtain ⟨b, hb⟩ := hBne
    have hbs := (Finset.mem_filter.mp hb).1
    have hb_neg := (Finset.mem_filter.mp hb).2
    have hbA : b ∉ A := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
    have hbS : b ∉ S := fun hS ↦ hbA (hSA ▸ Finset.mem_inter.mpr ⟨hS, hbs⟩)
    have hb_pos : 0 < ∑ j : Fin 4, w j * liftParaboloid (pts b) j := by
      by_contra hle; push Not at hle
      exact hbS ((hSc b).mpr ((disk_eq_halfspace (pts b) c r hr).mpr hle))
    have hb_strict : α b * (∑ j : Fin 4, w j * liftParaboloid (pts b) j) < 0 :=
      mul_neg_of_neg_of_pos hb_neg hb_pos
    have hsplit := Finset.add_sum_erase s
      (fun i ↦ α i * (∑ j : Fin 4, w j * liftParaboloid (pts i) j)) hbs
    have hrest : ∑ i ∈ s.erase b, α i * (∑ j : Fin 4, w j * liftParaboloid (pts i) j) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hterm_le i (Finset.mem_of_mem_erase hi)
    linarith
  have hss := sauer_shelah n 4 (Finset.univ : Finset (Fin n)) (diskSubsets pts)
    (Finset.card_fin n) (fun S _ ↦ Finset.subset_univ S) hno
  refine hss.trans ?_
  have h5 : ∑ k ∈ Finset.range 5, n.choose k =
      1 + n + n.choose 2 + n.choose 3 + n.choose 4 := by
    simp [Finset.sum_range_succ]
  rw [h5]
  have hc2 : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hc3 : n.choose 3 ≤ n ^ 3 := by
    have h3 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 3
      have hf : Nat.factorial 3 = 6 := rfl
      rw [hf] at h
      rw [← h]
      simp [Nat.descFactorial_succ]; ring
    have hle : n * (n - 1) * (n - 2) ≤ n ^ 3 := by
      calc n * (n - 1) * (n - 2) ≤ n * n * n := by gcongr <;> omega
        _ = n ^ 3 := by ring
    omega
  have hc4 : n.choose 4 ≤ n ^ 4 := by
    have h4 : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 4
      have hf : Nat.factorial 4 = 24 := rfl
      rw [hf] at h
      rw [← h]
      simp [Nat.descFactorial_succ]; ring
    have hle : n * (n - 1) * (n - 2) * (n - 3) ≤ n ^ 4 := by
      calc n * (n - 1) * (n - 2) * (n - 3) ≤ n * n * n * n := by gcongr <;> omega
        _ = n ^ 4 := by ring
    omega
  have hpow : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
  omega

/-! ### Section 2: Dual Shatter Bound `π*(m) ≤ 4m² + 1` for Closed Disks -/

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
private def sqDist2 (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private lemma sqDist2_eq_dist_sq (p q : Point2) :
    sqDist2 (p 0, p 1) (q 0, q 1) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [sqDist2, Real.dist_eq, sq_abs]

private lemma quad_roots_le_two (A B C : ℝ) (hA : A ≠ 0) :
    ∃ R : Finset ℝ, R.card ≤ 2 ∧ ∀ t : ℝ, A * t ^ 2 + B * t + C = 0 → t ∈ R := by
  classical
  let D := B ^ 2 - 4 * A * C
  refine ⟨({(-B + Real.sqrt D) / (2 * A), (-B - Real.sqrt D) / (2 * A)} : Finset ℝ),
    Finset.card_le_two, fun t ht ↦ ?_⟩
  have hsq : (2 * A * t + B) ^ 2 = D := by dsimp only [D]; linear_combination 4 * A * ht
  have hDnn : 0 ≤ D := hsq ▸ sq_nonneg _
  have habs : (2 * A * t + B) ^ 2 = (Real.sqrt D) ^ 2 := by rw [hsq, Real.sq_sqrt hDnn]
  have h2A : (2 * A : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp habs with hpos | hneg
  · refine Finset.mem_insert.mpr (Or.inl ?_)
    field_simp [h2A]; linarith
  · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
    field_simp [h2A]; linarith

/-- Any two distinct positive-radius circles in `ℝ²` intersect in at most 2 points. -/
private lemma circle_inter_card_le_two (c₁ c₂ : ℝ × ℝ) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hneq : (c₁, r₁) ≠ (c₂, r₂)) :
    ∃ T : Finset (ℝ × ℝ), T.card ≤ 2 ∧
      ∀ p : ℝ × ℝ, sqDist2 p c₁ = r₁ ^ 2 → sqDist2 p c₂ = r₂ ^ 2 → p ∈ T := by
  classical
  by_cases hc : c₁ = c₂
  · subst hc
    have hrne : r₁ ≠ r₂ := fun h ↦ hneq (by simp [h])
    have hr2ne : r₁ ^ 2 ≠ r₂ ^ 2 := fun h ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h2
      · exact hrne h1
      · linarith
    exact ⟨∅, by simp, fun p h1 h2 ↦ absurd (h1.symm.trans h2) hr2ne⟩
  · let a : ℝ := 2 * (c₂.1 - c₁.1)
    let b : ℝ := 2 * (c₂.2 - c₁.2)
    let K : ℝ := (c₂.1 ^ 2 + c₂.2 ^ 2 - r₂ ^ 2) - (c₁.1 ^ 2 + c₁.2 ^ 2 - r₁ ^ 2)
    have hrad : ∀ p : ℝ × ℝ, sqDist2 p c₁ = r₁ ^ 2 → sqDist2 p c₂ = r₂ ^ 2 →
        a * p.1 + b * p.2 = K := by
      intro p h1 h2
      dsimp only [sqDist2] at h1 h2
      dsimp only [a, b, K]; linarith
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hall; push Not at hall
      apply hc; exact Prod.ext (by dsimp only [a] at hall; linarith)
        (by dsimp only [b] at hall; linarith)
    rcases hab with ha | hb
    · let A : ℝ := a ^ 2 + b ^ 2
      let B : ℝ := -2 * b * (K - a * c₁.1) - 2 * a ^ 2 * c₁.2
      let C : ℝ := (K - a * c₁.1) ^ 2 + a ^ 2 * (c₁.2 ^ 2 - r₁ ^ 2)
      have hA : A ≠ 0 := by
        have : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
        exact this.ne'
      obtain ⟨R, hRcard, hRmem⟩ := quad_roots_le_two A B C hA
      refine ⟨R.image (fun y ↦ ((K - b * y) / a, y)), Finset.card_image_le.trans hRcard,
        fun p h1 h2 ↦ ?_⟩
      have hlin := hrad p h1 h2
      have hpx : p.1 = (K - b * p.2) / a := by field_simp [ha]; linarith
      have hq : A * p.2 ^ 2 + B * p.2 + C = 0 := by
        have h1' : (a * p.1 - a * c₁.1) ^ 2 + a ^ 2 * (p.2 - c₁.2) ^ 2 = a ^ 2 * r₁ ^ 2 := by
          dsimp only [sqDist2] at h1; linear_combination a ^ 2 * h1
        have hsub : a * p.1 - a * c₁.1 = (K - a * c₁.1) - b * p.2 := by linarith
        rw [hsub] at h1'
        dsimp only [A, B, C]; linarith
      exact Finset.mem_image.mpr ⟨p.2, hRmem p.2 hq, Prod.ext hpx.symm rfl⟩
    · let A : ℝ := a ^ 2 + b ^ 2
      let B : ℝ := -2 * a * (K - b * c₁.2) - 2 * b ^ 2 * c₁.1
      let C : ℝ := (K - b * c₁.2) ^ 2 + b ^ 2 * (c₁.1 ^ 2 - r₁ ^ 2)
      have hA : A ≠ 0 := by
        have : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
        exact this.ne'
      obtain ⟨R, hRcard, hRmem⟩ := quad_roots_le_two A B C hA
      refine ⟨R.image (fun x ↦ (x, (K - a * x) / b)), Finset.card_image_le.trans hRcard,
        fun p h1 h2 ↦ ?_⟩
      have hlin := hrad p h1 h2
      have hpy : p.2 = (K - a * p.1) / b := by field_simp [hb]; linarith
      have hq : A * p.1 ^ 2 + B * p.1 + C = 0 := by
        have h1' : b ^ 2 * (p.1 - c₁.1) ^ 2 + (b * p.2 - b * c₁.2) ^ 2 = b ^ 2 * r₁ ^ 2 := by
          dsimp only [sqDist2] at h1; linear_combination b ^ 2 * h1
        have hsub : b * p.2 - b * c₁.2 = (K - b * c₁.2) - a * p.1 := by linarith
        rw [hsub] at h1'
        dsimp only [A, B, C]; linarith
      exact Finset.mem_image.mpr ⟨p.1, hRmem p.1 hq, Prod.ext rfl hpy.symm⟩

/-- Upper or lower circular arc height for circle `C = ((cx, cy), r)` at abscissa `x`. -/
private noncomputable def arcY (C : (ℝ × ℝ) × ℝ) (upper : Bool) (x : ℝ) : ℝ :=
  C.1.2 + (if upper then 1 else -1) * Real.sqrt (C.2 ^ 2 - (x - C.1.1) ^ 2)

private lemma continuousOn_arcY (C : (ℝ × ℝ) × ℝ) (upper : Bool) :
    ContinuousOn (arcY C upper) Set.univ := by
  unfold arcY; fun_prop

private lemma sqDist2_arcY (C : (ℝ × ℝ) × ℝ) (upper : Bool) (x : ℝ)
    (hx : (x - C.1.1) ^ 2 ≤ C.2 ^ 2) :
    sqDist2 (x, arcY C upper x) C.1 = C.2 ^ 2 := by
  have hnn : 0 ≤ C.2 ^ 2 - (x - C.1.1) ^ 2 := sub_nonneg.mpr hx
  dsimp only [sqDist2, arcY]
  cases upper <;> simp [Real.sq_sqrt hnn]

/-- Dual shatter function of `m` closed disks in `ℝ²`: any finite point set `P` realizes at most
`4 * m^2 + 1` distinct incidence vectors `(p ∈ D_1, ..., p ∈ D_m)`. -/
theorem card_diskIncidenceVectors_le {m : ℕ} (disks : Fin m → Point2 × ℝ) (P : Finset Point2) :
    (P.image (fun p (i : Fin m) ↦ decide (dist p (disks i).1 ≤ (disks i).2))).card ≤
      4 * m ^ 2 + 1 := by
  classical
  let sig : Point2 → (Fin m → Bool) := fun p i ↦ decide (dist p (disks i).1 ≤ (disks i).2)
  let V : Finset (Fin m → Bool) := P.image sig
  let v₀ : Fin m → Bool := fun _ ↦ false
  let eps (i : Fin m) : ℝ :=
    let out := P.filter (fun p ↦ (disks i).2 < dist p (disks i).1)
    if h : out.Nonempty then
      (out.inf' h (fun p ↦ dist p (disks i).1 - (disks i).2)) / 2
    else 1
  have heps_pos : ∀ i : Fin m, 0 < eps i := by
    intro i; dsimp only [eps]
    split_ifs with h
    · have hmin : 0 < (P.filter (fun p ↦ (disks i).2 < dist p (disks i).1)).inf' h
          (fun p ↦ dist p (disks i).1 - (disks i).2) := by
        rw [Finset.lt_inf'_iff]; intro p hp; linarith [(Finset.mem_filter.mp hp).2]
      linarith
    · norm_num
  let r' (i : Fin m) : ℝ := (disks i).2 + eps i
  let c2 (i : Fin m) : ℝ × ℝ := ((disks i).1 0, (disks i).1 1)
  have hpert : ∀ p ∈ P, ∀ i : Fin m,
      (sig p i = true → 0 ≤ (disks i).2 ∧ sqDist2 (p 0, p 1) (c2 i) < r' i ^ 2) ∧
      (sig p i = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 (p 0, p 1) (c2 i)) := by
    intro p hp i
    have hsq := sqDist2_eq_dist_sq p (disks i).1
    have hε := heps_pos i
    constructor
    · intro ht
      have hle : dist p (disks i).1 ≤ (disks i).2 := of_decide_eq_true ht
      have hr0 : 0 ≤ (disks i).2 := le_trans dist_nonneg hle
      refine ⟨hr0, ?_⟩
      rw [hsq]; dsimp only [r']; nlinarith [dist_nonneg (x := p) (y := (disks i).1)]
    · intro hf hr0
      have hgt : (disks i).2 < dist p (disks i).1 := by
        have hnot : ¬ dist p (disks i).1 ≤ (disks i).2 := of_decide_eq_false hf
        linarith
      have hout : p ∈ P.filter (fun q ↦ (disks i).2 < dist q (disks i).1) :=
        Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hne : (P.filter (fun q ↦ (disks i).2 < dist q (disks i).1)).Nonempty := ⟨p, hout⟩
      have hle_diff : 2 * eps i ≤ dist p (disks i).1 - (disks i).2 := by
        dsimp only [eps]; simp only [hne, ↓reduceDIte]
        have := Finset.inf'_le (fun q ↦ dist q (disks i).1 - (disks i).2) hout
        linarith
      have hlt : r' i < dist p (disks i).1 := by dsimp only [r']; linarith
      rw [hsq]; nlinarith [dist_nonneg (x := p) (y := (disks i).1)]
  let activeIdx : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 ≤ (disks i).2)
  let S_circ : Finset ((ℝ × ℝ) × ℝ) := activeIdx.image (fun i ↦ (c2 i, r' i))
  have hS_pos : ∀ C ∈ S_circ, 0 < C.2 := by
    intro C hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    have hr0 : 0 ≤ (disks i).2 := (Finset.mem_filter.mp hi).2
    dsimp only [r']; linarith [heps_pos i]
  have hS_card : S_circ.card ≤ m :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  let interX (C₁ C₂ : (ℝ × ℝ) × ℝ) : Finset ℝ :=
    if h : 0 < C₁.2 ∧ 0 < C₂.2 ∧ C₁ ≠ C₂ then
      (Classical.choose (circle_inter_card_le_two C₁.1 C₂.1 C₁.2 C₂.2 h.1 h.2.1 h.2.2)).image
        Prod.fst
    else ∅
  have hinterX_card : ∀ C₁ C₂, (interX C₁ C₂).card ≤ 2 := by
    intro C₁ C₂; dsimp only [interX]
    split_ifs with h
    · exact Finset.card_image_le.trans
        (Classical.choose_spec (circle_inter_card_le_two C₁.1 C₂.1 C₁.2 C₂.2 h.1 h.2.1 h.2.2)).1
    · simp
  have hinterX_mem : ∀ C₁ ∈ S_circ, ∀ C₂ ∈ S_circ, C₁ ≠ C₂ → ∀ p : ℝ × ℝ,
      sqDist2 p C₁.1 = C₁.2 ^ 2 → sqDist2 p C₂.1 = C₂.2 ^ 2 → p.1 ∈ interX C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hne p hp₁ hp₂
    have h : 0 < C₁.2 ∧ 0 < C₂.2 ∧ C₁ ≠ C₂ := ⟨hS_pos C₁ h₁, hS_pos C₂ h₂, hne⟩
    dsimp only [interX]
    split_ifs
    exact Finset.mem_image.mpr ⟨p, (Classical.choose_spec
      (circle_inter_card_le_two C₁.1 C₂.1 C₁.2 C₂.2 h.1 h.2.1 h.2.2)).2 p hp₁ hp₂, rfl⟩
  let XC (C : (ℝ × ℝ) × ℝ) : Finset ℝ :=
    ({C.1.1 - C.2, C.1.1 + C.2} : Finset ℝ) ∪ (S_circ.erase C).biUnion (interX C)
  have hXC_card : ∀ C ∈ S_circ, (XC C).card ≤ 2 * m := by
    intro C hC
    have her : (S_circ.erase C).card + 1 = S_circ.card := Finset.card_erase_add_one hC
    have hpair2 : ({C.1.1 - C.2, C.1.1 + C.2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    calc (XC C).card
        ≤ ({C.1.1 - C.2, C.1.1 + C.2} : Finset ℝ).card +
            ((S_circ.erase C).biUnion (interX C)).card := Finset.card_union_le _ _
      _ ≤ 2 + ∑ C' ∈ S_circ.erase C, (interX C C').card :=
            Nat.add_le_add hpair2 Finset.card_biUnion_le
      _ ≤ 2 + ∑ _C' ∈ S_circ.erase C, 2 :=
            Nat.add_le_add_left (Finset.sum_le_sum fun C' _ ↦ hinterX_card C C') 2
      _ = 2 + (S_circ.erase C).card * 2 := by simp
      _ ≤ 2 * m := by omega
  let Xcrit : Finset ℝ := S_circ.biUnion XC
  let cell (v : Fin m → Bool) : Set (ℝ × ℝ) :=
    { q : ℝ × ℝ | ∀ i : Fin m,
        (v i = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
        (v i = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) }
  have hisOpen_cell : ∀ v : Fin m → Bool, IsOpen (cell v) := by
    intro v
    have hcomp : ∀ i : Fin m, IsOpen { q : ℝ × ℝ |
        (v i = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
        (v i = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) } := by
      intro i
      cases hv : v i
      · by_cases hr : 0 ≤ (disks i).2
        · have heq : { q : ℝ × ℝ |
              (false = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
              (false = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) } =
              { q : ℝ × ℝ | r' i ^ 2 < sqDist2 q (c2 i) } := by ext q; simp [hr]
          rw [heq]; exact isOpen_lt continuous_const (by unfold sqDist2; fun_prop)
        · have heq : { q : ℝ × ℝ |
              (false = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
              (false = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) } = Set.univ := by
            ext q; simp [hr]
          rw [heq]; exact isOpen_univ
      · by_cases hr : 0 ≤ (disks i).2
        · have heq : { q : ℝ × ℝ |
              (true = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
              (true = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) } =
              { q : ℝ × ℝ | sqDist2 q (c2 i) < r' i ^ 2 } := by ext q; simp [hr]
          rw [heq]; exact isOpen_lt (by unfold sqDist2; fun_prop) continuous_const
        · have heq : { q : ℝ × ℝ |
              (true = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
              (true = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) } = ∅ := by
            ext q; simp [hr]
          rw [heq]; exact isOpen_empty
    have : cell v = ⋂ i : Fin m, { q : ℝ × ℝ |
        (v i = true → 0 ≤ (disks i).2 ∧ sqDist2 q (c2 i) < r' i ^ 2) ∧
        (v i = false → 0 ≤ (disks i).2 → r' i ^ 2 < sqDist2 q (c2 i)) } := by
      ext q; simp [cell]
    rw [this]; exact isOpen_iInter_of_finite hcomp
  have hwit : ∀ v ∈ V.erase v₀, ∃ (C : (ℝ × ℝ) × ℝ) (upper : Bool) (a : ℝ),
      C ∈ S_circ ∧ a ∈ XC C ∧
      ∃ q : ℝ × ℝ, q ∈ cell v ∧ q.1 ∉ Xcrit ∧ (q.1 - C.1.1) ^ 2 < C.2 ^ 2 ∧
        arcY C upper q.1 < q.2 ∧
        (∀ C' ∈ S_circ, ∀ y : ℝ, arcY C upper q.1 < y → y ≤ q.2 →
          sqDist2 (q.1, y) C'.1 ≠ C'.2 ^ 2) ∧
        a < q.1 ∧ (∀ x' ∈ XC C, x' < q.1 → x' ≤ a) := by
    intro v hv
    obtain ⟨hvne, hvV⟩ := Finset.mem_erase.mp hv
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hvV
    have hp_cell : (p 0, p 1) ∈ cell (sig p) := hpert p hpP
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (hisOpen_cell (sig p)) (p 0, p 1) hp_cell
    have hinf : (Set.Ioo (p 0 - δ) (p 0 + δ)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨qx, hqx_ioo, hqx_not⟩ := (hinf.sdiff Xcrit.finite_toSet).nonempty
    let q : ℝ × ℝ := (qx, p 1)
    have hq_cell : q ∈ cell (sig p) := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [q, dist_self, Real.dist_eq]
      rw [max_eq_left (abs_nonneg _), abs_lt]
      constructor <;> linarith [hqx_ioo.1, hqx_ioo.2]
    have hqx_crit : q.1 ∉ Xcrit := fun h ↦ hqx_not h
    have hex_i : ∃ i : Fin m, sig p i = true := by
      by_contra hall; push Not at hall
      apply hvne; funext i
      cases h : sig p i
      · rfl
      · exact absurd h (hall i)
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hi₀_spec := (hq_cell i₀).1 hi₀
    have hCi₀ : (c2 i₀, r' i₀) ∈ S_circ :=
      Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_spec.1⟩, rfl⟩
    let hitY : Finset ℝ :=
      ((S_circ.filter (fun C ↦ (q.1 - C.1.1) ^ 2 < C.2 ^ 2)).biUnion fun C ↦
        ({arcY C false q.1, arcY C true q.1} : Finset ℝ)).filter (fun y ↦ y < q.2)
    have hhit_ne : hitY.Nonempty := by
      have hdx : (q.1 - (c2 i₀).1) ^ 2 < r' i₀ ^ 2 := by
        dsimp only [sqDist2] at hi₀_spec; nlinarith [sq_nonneg (q.2 - (c2 i₀).2)]
      have hdy : (q.2 - (c2 i₀).2) ^ 2 < r' i₀ ^ 2 - (q.1 - (c2 i₀).1) ^ 2 := by
        dsimp only [sqDist2] at hi₀_spec; linarith
      have hylt : arcY (c2 i₀, r' i₀) false q.1 < q.2 := by
        dsimp only [arcY]; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        have hsqrt_gt : |q.2 - (c2 i₀).2| < Real.sqrt (r' i₀ ^ 2 - (q.1 - (c2 i₀).1) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdy
        linarith [neg_abs_le (q.2 - (c2 i₀).2)]
      refine ⟨arcY (c2 i₀, r' i₀) false q.1, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨(c2 i₀, r' i₀), Finset.mem_filter.mpr ⟨hCi₀, hdx⟩, Finset.mem_insert_self _ _⟩, hylt⟩⟩
    let ystar := hitY.max' hhit_ne
    have hystar_mem : ystar ∈ hitY := Finset.max'_mem hitY hhit_ne
    obtain ⟨hmem_bi, hystar_lt⟩ := Finset.mem_filter.mp hystar_mem
    obtain ⟨C, hCfilt, hyC⟩ := Finset.mem_biUnion.mp hmem_bi
    obtain ⟨hCS, hqdx⟩ := Finset.mem_filter.mp hCfilt
    have hupper : ∃ upper : Bool, ystar = arcY C upper q.1 := by
      rcases Finset.mem_insert.mp hyC with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, Finset.mem_singleton.mp h⟩
    obtain ⟨upper, hy_eq⟩ := hupper
    have hno_hit : ∀ C' ∈ S_circ, ∀ y : ℝ, arcY C upper q.1 < y → y ≤ q.2 →
        sqDist2 (q.1, y) C'.1 ≠ C'.2 ^ 2 := by
      intro C' hC' y hy1 hy2 heq
      have hne_q2 : y ≠ q.2 := by
        intro hyq; subst hyq
        obtain ⟨j, hj, hC'eq⟩ := Finset.mem_image.mp hC'
        have hj0 : 0 ≤ (disks j).2 := (Finset.mem_filter.mp hj).2
        rw [← hC'eq] at heq
        cases hvj : sig p j
        · linarith [(hq_cell j).2 hvj hj0]
        · linarith [((hq_cell j).1 hvj).2]
      have hylt : y < q.2 := lt_of_le_of_ne hy2 hne_q2
      have hC'pos := hS_pos C' hC'
      have hdx' : (q.1 - C'.1.1) ^ 2 < C'.2 ^ 2 := by
        have hle : (q.1 - C'.1.1) ^ 2 ≤ C'.2 ^ 2 := by
          dsimp only [sqDist2] at heq; nlinarith [sq_nonneg (y - C'.1.2)]
        refine lt_of_le_of_ne hle fun heq2 ↦ hqx_crit ?_
        refine Finset.mem_biUnion.mpr ⟨C', hC', Finset.mem_union_left _ ?_⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq2 with h1 | h2
        · apply Finset.mem_insert_of_mem; rw [Finset.mem_singleton]; linarith
        · have : q.1 = C'.1.1 - C'.2 := by linarith
          rw [this]; exact Finset.mem_insert_self _ _
      have hy_arc : y = arcY C' false q.1 ∨ y = arcY C' true q.1 := by
        have hsqy : (y - C'.1.2) ^ 2 = (Real.sqrt (C'.2 ^ 2 - (q.1 - C'.1.1) ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]; dsimp only [sqDist2] at heq; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqy with h1 | h2
        · right; dsimp only [arcY]; simp only [↓reduceIte, one_mul]; linarith
        · left; dsimp only [arcY]; simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
          linarith
      have hy_mem : y ∈ hitY := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C',
        Finset.mem_filter.mpr ⟨hC', hdx'⟩, by
          rcases hy_arc with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hylt⟩
      have hle_max := Finset.le_max' hitY y hy_mem
      linarith
    have hCpos := hS_pos C hCS
    have hleft_lt : C.1.1 - C.2 < q.1 := by nlinarith
    have hleft_mem : C.1.1 - C.2 ∈ (XC C).filter (fun x ↦ x < q.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), hleft_lt⟩
    let a := ((XC C).filter (fun x ↦ x < q.1)).max' ⟨_, hleft_mem⟩
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem _ ⟨_, hleft_mem⟩)
    refine ⟨C, upper, a, hCS, ha_mem.1, q, hq_cell, hqx_crit, hqdx, hy_eq ▸ hystar_lt,
      hno_hit, ha_mem.2, fun x' hx' hlt ↦ Finset.le_max' _ x' (Finset.mem_filter.mpr ⟨hx', hlt⟩)⟩
  let Tset := S_circ.sigma (fun C ↦ (Finset.univ : Finset Bool) ×ˢ XC C)
  let f : (Fin m → Bool) → Σ C : (ℝ × ℝ) × ℝ, Bool × ℝ := fun v ↦
    if hv : v ∈ V.erase v₀ then
      let h := hwit v hv
      let C := Classical.choose h
      let h1 := Classical.choose_spec h
      let upper := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let a := Classical.choose h2
      ⟨C, (upper, a)⟩
    else ⟨((0, 0), 0), (false, 0)⟩
  have hf_maps : ∀ v ∈ V.erase v₀, f v ∈ Tset := by
    intro v hv
    dsimp only [f]; simp only [hv, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit v hv)))
    exact Finset.mem_sigma.mpr ⟨hspec.1, Finset.mem_product.mpr ⟨Finset.mem_univ _, hspec.2.1⟩⟩
  have hf_inj : Set.InjOn f (V.erase v₀) := by
    intro v₁ hv₁ v₂ hv₂ hfeq
    have hv1m : v₁ ∈ V.erase v₀ := Finset.mem_coe.mp hv₁
    have hv2m : v₂ ∈ V.erase v₀ := Finset.mem_coe.mp hv₂
    dsimp only [f] at hfeq
    simp only [hv1m, hv2m, ↓reduceDIte] at hfeq
    have hspec1 :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit v₁ hv1m)))
    have hspec2 :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hwit v₂ hv2m)))
    set a := Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit v₁ hv1m)))
    set a₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hwit v₂ hv2m)))
    set u := Classical.choose (Classical.choose_spec (hwit v₁ hv1m))
    set u₂ := Classical.choose (Classical.choose_spec (hwit v₂ hv2m))
    set C₁ := Classical.choose (hwit v₁ hv1m)
    set C₂ := Classical.choose (hwit v₂ hv2m)
    have hCeq : C₁ = C₂ := congrArg Sigma.fst hfeq
    have hpair : (u, a) = (u₂, a₂) := eq_of_heq (Sigma.mk.inj_iff.mp hfeq).2
    have hu_eq : u = u₂ := congrArg Prod.fst hpair
    have ha_eq : a = a₂ := congrArg Prod.snd hpair
    rw [← hCeq, ← hu_eq, ← ha_eq] at hspec2
    obtain ⟨hCS, -, q₁, hq1_cell, hq1_crit, hq1_dx, hq1_lt, hq1_no, ha_lt1, ha_max1⟩ := hspec1
    obtain ⟨-, -, q₂, hq2_cell, hq2_crit, hq2_dx, hq2_lt, hq2_no, ha_lt2, ha_max2⟩ := hspec2
    have hCpos := hS_pos C₁ hCS
    have hsign_up : ∀ (v : Fin m → Bool) (q : ℝ × ℝ),
        q ∈ cell v → q.1 ∉ Xcrit → (q.1 - C₁.1.1) ^ 2 < C₁.2 ^ 2 → arcY C₁ u q.1 < q.2 →
        (∀ C' ∈ S_circ, ∀ y, arcY C₁ u q.1 < y → y ≤ q.2 → sqDist2 (q.1, y) C'.1 ≠ C'.2 ^ 2) →
        ∀ (i : Fin m), 0 ≤ (disks i).2 →
          ((c2 i, r' i) = C₁ → v i = !u) ∧
          ((c2 i, r' i) ≠ C₁ →
            (v i = true → sqDist2 (q.1, arcY C₁ u q.1) (c2 i) < r' i ^ 2) ∧
            (v i = false → r' i ^ 2 < sqDist2 (q.1, arcY C₁ u q.1) (c2 i))) := by
      intro v q hqc hqcr hqdx hqlt hqno i hi0
      have hCiS : (c2 i, r' i) ∈ S_circ :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, rfl⟩
      have hcont_h : Continuous (fun y : ℝ ↦ sqDist2 (q.1, y) (c2 i) - r' i ^ 2) := by
        unfold sqDist2; fun_prop
      have hsame_sign : ∀ y : ℝ, arcY C₁ u q.1 < y → y ≤ q.2 →
          (v i = true → sqDist2 (q.1, y) (c2 i) < r' i ^ 2) ∧
          (v i = false → r' i ^ 2 < sqDist2 (q.1, y) (c2 i)) := by
        intro y hy1 hy2
        constructor
        · intro hvt
          by_contra hge; push Not at hge
          have hq2_neg : sqDist2 (q.1, q.2) (c2 i) - r' i ^ 2 < 0 := by
            linarith [((hqc i).1 hvt).2]
          have hy_nn : 0 ≤ sqDist2 (q.1, y) (c2 i) - r' i ^ 2 := by linarith
          obtain ⟨y₀, hy₀_mem, hy₀_zero⟩ := intermediate_value_Icc' hy2 hcont_h.continuousOn
            ⟨hq2_neg.le, hy_nn⟩
          exact hqno (c2 i, r' i) hCiS y₀ (lt_of_lt_of_le hy1 hy₀_mem.1) hy₀_mem.2 (by linarith)
        · intro hvf
          by_contra hle; push Not at hle
          have hq2_pos : 0 < sqDist2 (q.1, q.2) (c2 i) - r' i ^ 2 := by
            linarith [(hqc i).2 hvf hi0]
          have hy_np : sqDist2 (q.1, y) (c2 i) - r' i ^ 2 ≤ 0 := by linarith
          obtain ⟨y₀, hy₀_mem, hy₀_zero⟩ := intermediate_value_Icc hy2 hcont_h.continuousOn
            ⟨hy_np, hq2_pos.le⟩
          exact hqno (c2 i, r' i) hCiS y₀ (lt_of_lt_of_le hy1 hy₀_mem.1) hy₀_mem.2 (by linarith)
      constructor
      · intro heqC
        have hc_eq : c2 i = C₁.1 := congrArg Prod.fst heqC
        have hr_eq : r' i = C₁.2 := congrArg Prod.snd heqC
        have hsqrt_pos : 0 < Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2) :=
          Real.sqrt_pos.mpr (by linarith)
        let t : ℝ := min (q.2 - arcY C₁ u q.1) (Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2))
        have ht_pos : 0 < t := lt_min (by linarith) hsqrt_pos
        have hmin1 : t ≤ q.2 - arcY C₁ u q.1 := min_le_left _ _
        have ht_le1 : arcY C₁ u q.1 + t ≤ q.2 := by linarith
        have ht_le2 : t ≤ Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2) := min_le_right _ _
        have hdiff : sqDist2 (q.1, arcY C₁ u q.1 + t) (c2 i) - r' i ^ 2 =
            2 * t * (arcY C₁ u q.1 - C₁.1.2) + t ^ 2 := by
          rw [hc_eq, hr_eq]
          have h0 := sqDist2_arcY C₁ u q.1 hqdx.le
          dsimp only [sqDist2] at h0 ⊢; linarith
        have hs := hsame_sign (arcY C₁ u q.1 + t) (by linarith) ht_le1
        by_cases hu : u = false
        · rw [hu] at hdiff hs ⊢
          have harc : arcY C₁ false q.1 - C₁.1.2 = -Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2) := by
            dsimp only [arcY]; simp
          have hneg : sqDist2 (q.1, arcY C₁ false q.1 + t) (c2 i) < r' i ^ 2 := by
            have : 2 * t * (-Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2)) + t ^ 2 < 0 := by nlinarith
            rw [harc] at hdiff; linarith
          cases hvi : v i
          · exfalso; linarith [hs.2 hvi]
          · rfl
        · have hu' : u = true := Bool.eq_true_of_not_eq_false hu
          rw [hu'] at hdiff hs ⊢
          have harc : arcY C₁ true q.1 - C₁.1.2 = Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2) := by
            dsimp only [arcY]; simp
          have hpos : r' i ^ 2 < sqDist2 (q.1, arcY C₁ true q.1 + t) (c2 i) := by
            have : 0 < 2 * t * Real.sqrt (C₁.2 ^ 2 - (q.1 - C₁.1.1) ^ 2) + t ^ 2 := by nlinarith
            rw [harc] at hdiff; linarith
          cases hvi : v i
          · rfl
          · exfalso; linarith [hs.1 hvi]
      · intro hneC
        have hne_arc : sqDist2 (q.1, arcY C₁ u q.1) (c2 i) ≠ r' i ^ 2 := by
          intro heq
          apply hqcr
          refine Finset.mem_biUnion.mpr ⟨C₁, hCS, Finset.mem_union_right _ ?_⟩
          refine Finset.mem_biUnion.mpr ⟨(c2 i, r' i), Finset.mem_erase.mpr ⟨hneC, hCiS⟩, ?_⟩
          exact hinterX_mem C₁ hCS (c2 i, r' i) hCiS hneC.symm (q.1, arcY C₁ u q.1)
            (sqDist2_arcY C₁ u q.1 hqdx.le) heq
        constructor
        · intro hvt
          refine lt_of_le_of_ne ?_ hne_arc
          by_contra hgt; push Not at hgt
          have htend : Filter.Tendsto (fun y ↦ sqDist2 (q.1, y) (c2 i) - r' i ^ 2)
              (nhds (arcY C₁ u q.1)) (nhds (sqDist2 (q.1, arcY C₁ u q.1) (c2 i) - r' i ^ 2)) :=
            hcont_h.continuousAt
          obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend
            (sqDist2 (q.1, arcY C₁ u q.1) (c2 i) - r' i ^ 2) (by linarith)
          let y := arcY C₁ u q.1 + min (q.2 - arcY C₁ u q.1) (δ / 2)
          have hmin_pos : 0 < min (q.2 - arcY C₁ u q.1) (δ / 2) :=
            lt_min (by linarith) (half_pos hδpos)
          have hy_lt : arcY C₁ u q.1 < y := by dsimp only [y]; linarith
          have hy_le : y ≤ q.2 := by
            have := min_le_left (q.2 - arcY C₁ u q.1) (δ / 2); dsimp only [y]; linarith
          have hdist_y : dist y (arcY C₁ u q.1) < δ := by
            rw [Real.dist_eq]; dsimp only [y]
            have hle : min (q.2 - arcY C₁ u q.1) (δ / 2) ≤ δ / 2 := min_le_right _ _
            rw [add_sub_cancel_left, abs_of_nonneg hmin_pos.le]; linarith
          have hy_pos := hδ hdist_y
          rw [Real.dist_eq, abs_lt] at hy_pos
          linarith [(hsame_sign y hy_lt hy_le).1 hvt]
        · intro hvf
          refine lt_of_le_of_ne ?_ hne_arc.symm
          by_contra hlt; push Not at hlt
          have htend : Filter.Tendsto (fun y ↦ sqDist2 (q.1, y) (c2 i) - r' i ^ 2)
              (nhds (arcY C₁ u q.1)) (nhds (sqDist2 (q.1, arcY C₁ u q.1) (c2 i) - r' i ^ 2)) :=
            hcont_h.continuousAt
          obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend
            (r' i ^ 2 - sqDist2 (q.1, arcY C₁ u q.1) (c2 i)) (by linarith)
          let y := arcY C₁ u q.1 + min (q.2 - arcY C₁ u q.1) (δ / 2)
          have hmin_pos : 0 < min (q.2 - arcY C₁ u q.1) (δ / 2) :=
            lt_min (by linarith) (half_pos hδpos)
          have hy_lt : arcY C₁ u q.1 < y := by dsimp only [y]; linarith
          have hy_le : y ≤ q.2 := by
            have := min_le_left (q.2 - arcY C₁ u q.1) (δ / 2); dsimp only [y]; linarith
          have hdist_y : dist y (arcY C₁ u q.1) < δ := by
            rw [Real.dist_eq]; dsimp only [y]
            have hle : min (q.2 - arcY C₁ u q.1) (δ / 2) ≤ δ / 2 := min_le_right _ _
            rw [add_sub_cancel_left, abs_of_nonneg hmin_pos.le]; linarith
          have hy_neg := hδ hdist_y
          rw [Real.dist_eq, abs_lt] at hy_neg
          linarith [(hsame_sign y hy_lt hy_le).2 hvf]
    funext i
    by_cases hi0 : 0 ≤ (disks i).2
    · by_cases heqC : (c2 i, r' i) = C₁
      · rw [(hsign_up v₁ q₁ hq1_cell hq1_crit hq1_dx hq1_lt hq1_no i hi0).1 heqC,
            (hsign_up v₂ q₂ hq2_cell hq2_crit hq2_dx hq2_lt hq2_no i hi0).1 heqC]
      · have hs1' := (hsign_up v₁ q₁ hq1_cell hq1_crit hq1_dx hq1_lt hq1_no i hi0).2 heqC
        have hs2' := (hsign_up v₂ q₂ hq2_cell hq2_crit hq2_dx hq2_lt hq2_no i hi0).2 heqC
        have hCiS : (c2 i, r' i) ∈ S_circ :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, rfl⟩
        have hno_XC : ∀ x ∈ Set.uIcc q₁.1 q₂.1, x ∉ XC C₁ := by
          intro x hx hxXC
          have hlo : min q₁.1 q₂.1 ≤ x := hx.1
          have hhi : x ≤ max q₁.1 q₂.1 := hx.2
          have hgt_a : a < x := lt_of_lt_of_le (lt_min ha_lt1 ha_lt2) hlo
          rcases le_total q₁.1 q₂.1 with h12 | h21
          · have hxq2 : x ≤ q₂.1 := by simpa [max_eq_right h12] using hhi
            have hne2 : x ≠ q₂.1 := fun h ↦ hq2_crit (h ▸ Finset.mem_biUnion.mpr ⟨C₁, hCS, hxXC⟩)
            linarith [ha_max2 x hxXC (lt_of_le_of_ne hxq2 hne2)]
          · have hxq1 : x ≤ q₁.1 := by simpa [max_eq_left h21] using hhi
            have hne1 : x ≠ q₁.1 := fun h ↦ hq1_crit (h ▸ Finset.mem_biUnion.mpr ⟨C₁, hCS, hxXC⟩)
            linarith [ha_max1 x hxXC (lt_of_le_of_ne hxq1 hne1)]
        have hdom : ∀ x ∈ Set.uIcc q₁.1 q₂.1, (x - C₁.1.1) ^ 2 ≤ C₁.2 ^ 2 := by
          intro x hx
          have h1 : C₁.1.1 - C₁.2 < q₁.1 ∧ q₁.1 < C₁.1.1 + C₁.2 := by constructor <;> nlinarith
          have h2 : C₁.1.1 - C₁.2 < q₂.1 ∧ q₂.1 < C₁.1.1 + C₁.2 := by constructor <;> nlinarith
          have hlo : C₁.1.1 - C₁.2 < x := lt_of_lt_of_le (lt_min h1.1 h2.1) hx.1
          have hhi : x < C₁.1.1 + C₁.2 := lt_of_le_of_lt hx.2 (max_lt h1.2 h2.2)
          nlinarith
        let g (x : ℝ) : ℝ := sqDist2 (x, arcY C₁ u x) (c2 i) - r' i ^ 2
        have hg_cont : ContinuousOn g (Set.uIcc q₁.1 q₂.1) := by
          have h1 : ContinuousOn (fun x ↦ (x, arcY C₁ u x)) Set.univ :=
            continuousOn_id.prodMk (continuousOn_arcY C₁ u)
          have h2 : Continuous (fun p : ℝ × ℝ ↦ sqDist2 p (c2 i) - r' i ^ 2) := by
            unfold sqDist2; fun_prop
          exact (h2.comp_continuousOn h1).mono (Set.subset_univ _)
        have hg_nz : ∀ x ∈ Set.uIcc q₁.1 q₂.1, g x ≠ 0 := by
          intro x hx hgx
          apply hno_XC x hx
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c2 i, r' i),
            Finset.mem_erase.mpr ⟨heqC, hCiS⟩, ?_⟩)
          exact hinterX_mem C₁ hCS (c2 i, r' i) hCiS (Ne.symm heqC) (x, arcY C₁ u x)
            (sqDist2_arcY C₁ u x (hdom x hx)) (by dsimp only [g] at hgx; linarith)
        cases hv1i : v₁ i <;> cases hv2i : v₂ i
        · rfl
        · exfalso
          have h1 : 0 < g q₁.1 := by dsimp only [g]; linarith [hs1'.2 hv1i]
          have h2 : g q₂.1 < 0 := by dsimp only [g]; linarith [hs2'.1 hv2i]
          obtain ⟨x, hx, hgx⟩ := intermediate_value_uIcc hg_cont
            (Set.mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩))
          exact hg_nz x hx hgx
        · exfalso
          have h1 : g q₁.1 < 0 := by dsimp only [g]; linarith [hs1'.1 hv1i]
          have h2 : 0 < g q₂.1 := by dsimp only [g]; linarith [hs2'.2 hv2i]
          obtain ⟨x, hx, hgx⟩ := intermediate_value_uIcc hg_cont
            (Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩))
          exact hg_nz x hx hgx
        · rfl
    · cases hv1i : v₁ i <;> cases hv2i : v₂ i
      · rfl
      · exact absurd ((hq2_cell i).1 hv2i).1 hi0
      · exact absurd ((hq1_cell i).1 hv1i).1 hi0
      · rfl
  have hT_card : Tset.card ≤ 4 * m ^ 2 := by
    rw [Finset.card_sigma]
    calc ∑ C ∈ S_circ, ((Finset.univ : Finset Bool) ×ˢ XC C).card
        = ∑ C ∈ S_circ, 2 * (XC C).card := by
          refine Finset.sum_congr rfl fun C _ ↦ by simp [Finset.card_product]
      _ ≤ ∑ _C ∈ S_circ, 2 * (2 * m) :=
          Finset.sum_le_sum fun C hC ↦ Nat.mul_le_mul_left 2 (hXC_card C hC)
      _ = S_circ.card * (4 * m) := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ m * (4 * m) := Nat.mul_le_mul_right (4 * m) hS_card
      _ = 4 * m ^ 2 := by ring
  have her_le : (V.erase v₀).card ≤ Tset.card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hV_le : V.card ≤ (V.erase v₀).card + 1 := by
    by_cases hmem : v₀ ∈ V
    · rw [Finset.card_erase_add_one hmem]
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  exact hV_le.trans (Nat.add_le_add_right (her_le.trans hT_card) 1)

end Papers.arxiv_2404_04065
