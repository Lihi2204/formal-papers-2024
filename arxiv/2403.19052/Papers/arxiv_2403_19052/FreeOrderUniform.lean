module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.CuttingLine
public import Papers.arxiv_2403_19052.LockedOrderArcs
public import Papers.arxiv_2403_19052.PoBoundaryLabeling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2.1 Main Algorithm: Lemma 4.7 Reduction and Theorem 4.8 `O(n⁵)` Solver

Formalization of Lemma 4.7 (reduction of `C^free O^free S_≡ A_≡` with fixed innermost port `ψ₁`
to one-sided `po`-Boundary Labeling [5]) and Theorem 4.8 (exact `O(n⁵)` algorithm for
`C^free O^free S_≡ A_≡`, covering both `A_≡^locked` and `A_≡^free`) of *Boundary Labeling in a
Circular Orbit* (`arXiv:2403.19052`, `paper.md:170–190`).

## Main definitions

* `Papers.arxiv_2403_19052.otherFeat`: canonical order-preserving bijection from `Fin (n - 1)`
  onto `{ j : Fin n // j ≠ i₀ }`.
* `Papers.arxiv_2403_19052.poInstanceOfOrbital`: the `(n - 1)`-feature `po`-Boundary Labeling
  instance associated to an innermost port `ψ₁` (Lemma 4.7, `paper.md:172–174`).
* `Papers.arxiv_2403_19052.solveFreeOrderUniform`: `O(n⁵)` `TimeM ℕ` exact solver iterating
  `solvePoBoundaryLabeling` over all `n²` candidate innermost ports from Lemma 4.6.

## Main results

* `Papers.arxiv_2403_19052.lemma_4_7`: exact crossing-free and leader-length-preserving
  correspondence between orbital labelings fixing `L.portAngle i₀ ≡ ψ₁` and `po`-labelings of
  `poInstanceOfOrbital`.
* `Papers.arxiv_2403_19052.theorem_4_8_time_le`: exact `O(n⁵)` time bound
  (`≤ 12 * n⁵ + 1`).
* `Papers.arxiv_2403_19052.theorem_4_8`: `solveFreeOrderUniform` computes an exact optimal
  crossing-free labeling of every `C^free O^free S_≡ A_≡` instance with distinct feature radii.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Algorithms.Lean

/-! ### Index Bijection `Fin (n - 1) ≃ { j : Fin n // j ≠ i₀ }` -/

/-- Canonical order-preserving embedding `Fin (n - 1) → Fin n` skipping `i₀`. -/
def otherFeat {n : ℕ} (i₀ : Fin n) (u : Fin (n - 1)) : Fin n :=
  ⟨if u.val < i₀.val then u.val else u.val + 1, by split_ifs <;> omega⟩

/-- `otherFeat i₀ u` never equals `i₀`. -/
theorem otherFeat_ne {n : ℕ} (i₀ : Fin n) (u : Fin (n - 1)) : otherFeat i₀ u ≠ i₀ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [otherFeat] at hv
  split_ifs at hv <;> omega

/-- `otherFeat i₀` is injective. -/
theorem otherFeat_injective {n : ℕ} (i₀ : Fin n) : Function.Injective (otherFeat i₀) := by
  intro u v h
  have hv := congrArg Fin.val h
  simp only [otherFeat] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

/-- Inverse of `otherFeat i₀` on any `j ≠ i₀`. -/
def otherFeatInv {n : ℕ} (i₀ : Fin n) (j : Fin n) (hj : j ≠ i₀) : Fin (n - 1) :=
  ⟨if j.val < i₀.val then j.val else j.val - 1, by
    have hne : j.val ≠ i₀.val := fun h => hj (Fin.ext h)
    split_ifs <;> omega⟩

/-- Left inverse: `otherFeat i₀ (otherFeatInv i₀ j hj) = j`. -/
theorem otherFeat_otherFeatInv {n : ℕ} (i₀ j : Fin n) (hj : j ≠ i₀) :
    otherFeat i₀ (otherFeatInv i₀ j hj) = j := by
  have hne : j.val ≠ i₀.val := fun h => hj (Fin.ext h)
  apply Fin.ext
  simp only [otherFeat, otherFeatInv]
  split_ifs <;> omega

/-- Right inverse: `otherFeatInv i₀ (otherFeat i₀ u) (otherFeat_ne i₀ u) = u`. -/
theorem otherFeatInv_otherFeat {n : ℕ} (i₀ : Fin n) (u : Fin (n - 1)) :
    otherFeatInv i₀ (otherFeat i₀ u) (otherFeat_ne i₀ u) = u := by
  apply Fin.ext
  simp only [otherFeat, otherFeatInv]
  split_ifs <;> omega

/-! ### Lemma 4.7: Reduction of `C^free O^free S_≡ A_≡` (Fixed Innermost Port `ψ₁`) to `po`-BL -/

/-- The `(n - 1)`-feature one-sided `po`-Boundary Labeling instance produced by Lemma 4.7
(`paper.md:172–174`) when the innermost feature `i₀` is assigned port angle `ψ₁`:
- vertical boundary `V` at `x_V = inst.disk.radius` (which equals `n / (2π)` for unit labels),
- each outer feature `j = otherFeat i₀ u` maps to `(r_j, ccwDist ψ₁ φ_j)`,
- ports along `V` sit at `y_k = (k + 1) * (2π / n)` for `k = 0, ..., n - 2`,
- badness `bad u k = R - r_j + r_j * |y_k - ccwDist ψ₁ φ_j|`. -/
noncomputable def poInstanceOfOrbital {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) (ψ₁ : ℝ) : PoInstance (n - 1) where
  xV := inst.disk.radius
  featX := fun u => (inst.features (otherFeat i₀ u)).radius
  featY := fun u => ccwDist ψ₁ (inst.features (otherFeat i₀ u)).angle
  featX_le := fun u => (inst.features (otherFeat i₀ u)).radius_le
  featX_inj := fun u v h => otherFeat_injective i₀ ((distinctRadii_iff inst).mp hdr h)
  portY := fun k => ((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ))
  portY_strictMono := by
    intro a b hab
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hstep : 0 < twoPi / (n : ℝ) := div_pos twoPi_pos hn
    have hlt : ((a.val + 1 : ℕ) : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ hab
    exact mul_lt_mul_of_pos_right hlt hstep
  bad := fun u k =>
    (leaderLengthFn (inst.features (otherFeat i₀ u))
      (|((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) -
        ccwDist ψ₁ (inst.features (otherFeat i₀ u)).angle|) : ℝ)

/-- Every port height in `poInstanceOfOrbital` lies strictly inside `(0, 2π)`. -/
theorem poInstanceOfOrbital_portY_mem_Ioo {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) (ψ₁ : ℝ) (k : Fin (n - 1)) :
    0 < (poInstanceOfOrbital inst hdr i₀ ψ₁).portY k ∧
      (poInstanceOfOrbital inst hdr i₀ ψ₁).portY k < twoPi := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hstep : 0 < twoPi / (n : ℝ) := div_pos twoPi_pos hn
  have hk_pos : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
  have hk_lt : ((k.val + 1 : ℕ) : ℝ) < (n : ℝ) := by
    have : k.val + 1 < n := by omega
    exact_mod_cast this
  change 0 < ((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) ∧
    ((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) < twoPi
  refine ⟨mul_pos hk_pos hstep, ?_⟩
  have h1 : ((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) < (n : ℝ) * (twoPi / (n : ℝ)) :=
    mul_lt_mul_of_pos_right hk_lt hstep
  rwa [mul_div_cancel₀ _ hn.ne'] at h1

private lemma withTop_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : WithTop ℝ) = ∑ i ∈ s, (f i : WithTop ℝ) := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => simp

/-- **Lemma 4.7 (`paper.md:170–175`)**:
Given an instance `inst` of `C^free O^free S_≡ A_≡` (`n ≥ 1`) with distinct feature radii,
innermost feature `i₀`, and candidate port angle `ψ₁`:
1. If some outer feature `j ≠ i₀` lies on the radial ray `ψ₁` (`wrapAngle φ_j = wrapAngle ψ₁`),
   no strictly crossing-free orbital labeling has `wrapAngle (L.portAngle i₀) = wrapAngle ψ₁`.
2. Otherwise (`∀ j ≠ i₀, wrapAngle φ_j ≠ wrapAngle ψ₁`), crossing-free `po`-labelings `π` of
   `P := poInstanceOfOrbital inst hdr i₀ ψ₁` correspond 1-to-1 with crossing-free orbital labelings
   fixing `wrapAngle (L.portAngle i₀) = wrapAngle ψ₁`, preserving exact total leader length up to
   the additive constant `leaderLengthFn (inst.features i₀) (arcDist φ_{i₀} ψ₁)` of `i₀`'s
   leader. -/
theorem lemma_4_7 {n : ℕ} [NeZero n] {inst : OrbitalInstance n}
    (hcand : inst.candMode = .free)
    (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    (hanc : (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1) ∨
      inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀) (ψ₁ : ℝ) :
    let P := poInstanceOfOrbital inst hdr i₀ ψ₁
    let c₀ := leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle ψ₁)
    ((∃ j : Fin n, j ≠ i₀ ∧ wrapAngle (inst.features j).angle = wrapAngle ψ₁) →
      ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L ∧
        wrapAngle (L.portAngle i₀) = wrapAngle ψ₁) ∧
    ((∀ j : Fin n, j ≠ i₀ → wrapAngle (inst.features j).angle ≠ wrapAngle ψ₁) →
      (∀ π : Equiv.Perm (Fin (n - 1)), P.IsCrossingFree π →
        ∃ L : RawLabeling inst, IsValidLabeling inst L ∧
          wrapAngle (L.portAngle i₀) = wrapAngle ψ₁ ∧
          (L.totalLength : WithTop ℝ) = (c₀ : WithTop ℝ) + P.totalBad π) ∧
      (∀ L : RawLabeling inst, IsValidLabeling inst L →
        wrapAngle (L.portAngle i₀) = wrapAngle ψ₁ →
        ∃ π : Equiv.Perm (Fin (n - 1)), P.IsCrossingFree π ∧
          (c₀ : WithTop ℝ) + P.totalBad π ≤ (L.totalLength : WithTop ℝ))) := by
  intro P c₀
  rw [isInnermost_iff] at hinn
  have hn_pos : 0 < n := NeZero.pos n
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  constructor
  · -- Part 1: If some outer feature has angle `ψ₁ (mod 2π)`, no valid labeling has port `ψ₁`.
    rintro ⟨j, hj, hφj⟩ ⟨L, hval, hport₀⟩
    have hcf := (RawLabeling.isCrossingFree_iff L).mp ((isValidLabeling_iff inst L).mp hval).2
    have hdisj := hcf i₀ j hj.symm
    have hr := hinn j hj
    have hne_p : wrapAngle (L.portAngle j) ≠ wrapAngle (L.leader i₀).portAngle := by
      rw [RawLabeling.leader_portAngle]
      have h := ((disjoint_leaderTrace_iff_of_ne_radius hr.ne (L.leader i₀) (L.leader j)).mp
        hdisj).1
      simpa only [RawLabeling.leader_portAngle] using h.symm
    have hobs := (observation_4_3 hr (L.leader i₀) hne_p).1
    have hφj' : wrapAngle (inst.features j).angle = wrapAngle (L.leader i₀).portAngle := by
      rw [RawLabeling.leader_portAngle, hport₀, hφj]
    exact hobs hφj' (L.dirs j) (by rwa [← RawLabeling.leader_eq])
  · intro havoid
    constructor
    · -- Forward: from crossing-free `π` on `P`, construct valid crossing-free orbital `L`.
      intro π hcf_po
      have hk₀_ex : ∃ k₀ : ℝ, 0 ≤ k₀ ∧ k₀ ≤ 1 ∧
          (match inst.anchorMode with
            | .uniformLocked k _ _ => k₀ = k
            | .uniformFree => True
            | _ => False) := by
        rcases hanc with ⟨k, hk0, hk1, h⟩ | h
        · exact ⟨k, hk0, hk1, by rw [h]⟩
        · exact ⟨0, le_rfl, zero_le_one, by rw [h]; trivial⟩
      rcases hk₀_ex with ⟨k₀, hk₀0, hk₀1, hk₀_match⟩
      -- Map slot `0 ↦ i₀` and slot `k + 1 ↦ otherFeat i₀ (π k)`.
      let ordFun : Fin n → Fin n := fun s =>
        if hs : s.val = 0 then i₀ else otherFeat i₀ (π ⟨s.val - 1, by omega⟩)
      have hord_inj : Function.Injective ordFun := by
        intro s₁ s₂ h
        dsimp only [ordFun] at h
        split_ifs at h with h1 h2 h2
        · exact Fin.ext (h1.trans h2.symm)
        · exact absurd h.symm (otherFeat_ne i₀ _)
        · exact absurd h (otherFeat_ne i₀ _)
        · have hπ := π.injective (otherFeat_injective i₀ h)
          have hv := congrArg Fin.val hπ
          dsimp only at hv
          exact Fin.ext (by omega)
      let ord : Equiv.Perm (Fin n) := Equiv.ofBijective ordFun
        (Finite.injective_iff_bijective.mp hord_inj)
      have hord_zero : ord ⟨0, hn_pos⟩ = i₀ := by
        change ordFun ⟨0, hn_pos⟩ = i₀; simp [ordFun]
      have hord_succ : ∀ k : Fin (n - 1), ord ⟨k.val + 1, by omega⟩ = otherFeat i₀ (π k) := by
        intro k
        change ordFun ⟨k.val + 1, by omega⟩ = otherFeat i₀ (π k)
        simp only [ordFun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
      have hord_symm_i₀ : ord.symm i₀ = ⟨0, hn_pos⟩ :=
        ord.injective (by rw [Equiv.apply_symm_apply, hord_zero])
      have hord_symm_outer : ∀ k : Fin (n - 1),
          ord.symm (otherFeat i₀ (π k)) = ⟨k.val + 1, by omega⟩ := fun k =>
        ord.injective (by rw [Equiv.apply_symm_apply, hord_succ k])
      let L : RawLabeling inst :=
        { baseAngle := ψ₁ - k₀ * (twoPi / (n : ℝ))
          order := ord
          ratios := fun _ => k₀
          ratios_nonneg := fun _ => hk₀0
          ratios_le_one := fun _ => hk₀1
          dirs := fun j =>
            if j = i₀ then shortestDir (inst.features i₀).angle ψ₁
            else avoidingDir ψ₁ (inst.features j).angle
              (ψ₁ + ((ord.symm j).val : ℝ) * (twoPi / (n : ℝ))) }
      have hport_L : ∀ j : Fin n,
          L.portAngle j = ψ₁ + ((ord.symm j).val : ℝ) * (twoPi / (n : ℝ)) := by
        intro j
        have h := L.portAngle_uniform hsz (ρ := k₀) (fun _ => rfl) (ord.symm j)
        rw [Equiv.apply_symm_apply] at h
        rw [h]; dsimp only [L]; ring
      have hport_i₀ : L.portAngle i₀ = ψ₁ := by
        rw [hport_L i₀, hord_symm_i₀]; simp
      have hport_outer : ∀ k : Fin (n - 1),
          L.portAngle (otherFeat i₀ (π k)) = ψ₁ + P.portY k := by
        intro k
        rw [hport_L, hord_symm_outer k]
        rfl
      have hcosa : L.SatisfiesCOSA := by
        rw [RawLabeling.satisfiesCOSA_iff]
        refine ⟨by rw [hcand]; trivial, by rw [hord]; trivial, ?_⟩
        rcases hanc with ⟨k, _, _, h⟩ | h
        · rw [h] at hk₀_match ⊢; intro _; exact hk₀_match
        · rw [h]; exact ⟨k₀, hk₀0, hk₀1, fun _ => rfl⟩
      have hlead_outer : ∀ k : Fin (n - 1),
          L.leader (otherFeat i₀ (π k)) =
            ⟨ψ₁ + P.portY k,
             avoidingDir ψ₁ (inst.features (otherFeat i₀ (π k))).angle (ψ₁ + P.portY k)⟩ := by
        intro k
        rw [RawLabeling.leader_eq, hport_outer k]
        congr 1
        simp only [L, otherFeat_ne i₀ (π k), ↓reduceIte, hord_symm_outer k]
        rfl
      have hcf_L : L.IsCrossingFree := by
        rw [RawLabeling.isCrossingFree_iff]
        intro a b hab
        by_cases ha : a = i₀
        · subst a
          let k : Fin (n - 1) := π.symm (otherFeatInv i₀ b hab.symm)
          have hb_eq : b = otherFeat i₀ (π k) := by
            simp only [k, Equiv.apply_symm_apply, otherFeat_otherFeatInv]
          rw [hb_eq, hlead_outer k]
          have hIoo := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k
          have hne_p : wrapAngle (ψ₁ + P.portY k) ≠ wrapAngle (L.leader i₀).portAngle := by
            rw [RawLabeling.leader_portAngle, hport_i₀]
            intro h
            have h0' := (ccwDist_eq_zero_iff ψ₁ (ψ₁ + P.portY k)).mpr h.symm
            rw [ccwDist_eq_wrapAngle, show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
              wrapAngle_eq_self hIoo.1.le hIoo.2] at h0'
            linarith
          have hobs := (observation_4_3 (hinn _ (otherFeat_ne i₀ (π k))) (L.leader i₀) hne_p).2
            (by rw [RawLabeling.leader_portAngle, hport_i₀]
                exact havoid _ (otherFeat_ne i₀ (π k)))
          have h1 := hobs.1
          rw [RawLabeling.leader_portAngle, hport_i₀] at h1
          exact h1
        · by_cases hb : b = i₀
          · subst b
            let k : Fin (n - 1) := π.symm (otherFeatInv i₀ a ha)
            have ha_eq : a = otherFeat i₀ (π k) := by
              simp only [k, Equiv.apply_symm_apply, otherFeat_otherFeatInv]
            rw [ha_eq, hlead_outer k]
            have hIoo := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k
            have hne_p : wrapAngle (ψ₁ + P.portY k) ≠ wrapAngle (L.leader i₀).portAngle := by
              rw [RawLabeling.leader_portAngle, hport_i₀]
              intro h
              have h0' := (ccwDist_eq_zero_iff ψ₁ (ψ₁ + P.portY k)).mpr h.symm
              rw [ccwDist_eq_wrapAngle, show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
                wrapAngle_eq_self hIoo.1.le hIoo.2] at h0'
              linarith
            have hobs := (observation_4_3 (hinn _ (otherFeat_ne i₀ (π k))) (L.leader i₀) hne_p).2
              (by rw [RawLabeling.leader_portAngle, hport_i₀]
                  exact havoid _ (otherFeat_ne i₀ (π k)))
            have h1 := hobs.1
            rw [RawLabeling.leader_portAngle, hport_i₀] at h1
            exact h1.symm
          · let k₁ : Fin (n - 1) := π.symm (otherFeatInv i₀ a ha)
            let k₂ : Fin (n - 1) := π.symm (otherFeatInv i₀ b hb)
            have ha_eq : a = otherFeat i₀ (π k₁) := by
              simp only [k₁, Equiv.apply_symm_apply, otherFeat_otherFeatInv]
            have hb_eq : b = otherFeat i₀ (π k₂) := by
              simp only [k₂, Equiv.apply_symm_apply, otherFeat_otherFeatInv]
            have hk_ne : k₁ ≠ k₂ := fun h => hab (by rw [ha_eq, hb_eq, h])
            have hpo := (P.isCrossingFree_iff π).mp hcf_po k₁ k₂ hk_ne
            rw [ha_eq, hb_eq, hlead_outer k₁, hlead_outer k₂]
            have hIoo₁ := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k₁
            have hIoo₂ := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k₂
            have hne_r : (inst.features (otherFeat i₀ (π k₁))).radius ≠
                (inst.features (otherFeat i₀ (π k₂))).radius := fun h =>
              hk_ne (π.injective (otherFeat_injective i₀ ((distinctRadii_iff inst).mp hdr h)))
            have hv_ne : P.portY k₁ ≠ P.portY k₂ := P.portY_strictMono.injective.ne hk_ne
            rcases lt_or_gt_of_ne hne_r with hr12 | hr21
            · rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq,
                disjoint_poLeaderTrace_iff (show P.featX (π k₁) < P.featX (π k₂) from hr12)
                  (P.featX_le _) hv_ne] at hpo
              exact (disjoint_outer_avoiding_iff hr12 hIoo₁.1 hIoo₁.2 hIoo₂.1 hIoo₂.2 hv_ne
                (havoid _ (otherFeat_ne i₀ (π k₁))) (havoid _ (otherFeat_ne i₀ (π k₂)))).mpr hpo
            · rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq] at hpo
              have hpo' := (disjoint_poLeaderTrace_iff
                (show P.featX (π k₂) < P.featX (π k₁) from hr21)
                (P.featX_le _) hv_ne.symm).mp hpo.symm
              exact ((disjoint_outer_avoiding_iff hr21 hIoo₂.1 hIoo₂.2 hIoo₁.1 hIoo₁.2 hv_ne.symm
                (havoid _ (otherFeat_ne i₀ (π k₂))) (havoid _ (otherFeat_ne i₀ (π k₁)))).mpr
                hpo').symm
      refine ⟨L, (isValidLabeling_iff inst L).mpr ⟨hcosa, hcf_L⟩, by rw [hport_i₀], ?_⟩
      -- Exact total length equality!
      have hlen_i₀ : (L.leader i₀).length = c₀ := by
        rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
          RawLabeling.leader_dir, hport_i₀]
        simp only [L, ↓reduceIte, directedAngle_shortestDir, c₀]
      have hlen_outer : ∀ k : Fin (n - 1),
          ((L.leader (otherFeat i₀ (π k))).length : WithTop ℝ) = P.bad (π k) k := by
        intro k
        have hIoo := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k
        have hψ_ne : wrapAngle (ψ₁ + P.portY k) ≠ wrapAngle ψ₁ := by
          intro h
          have h0' := (ccwDist_eq_zero_iff ψ₁ (ψ₁ + P.portY k)).mpr h.symm
          rw [ccwDist_eq_wrapAngle, show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
            wrapAngle_eq_self hIoo.1.le hIoo.2] at h0'
          linarith
        have hccw_p : ccwDist ψ₁ (ψ₁ + P.portY k) = P.portY k := by
          rw [ccwDist_eq_wrapAngle, show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
            wrapAngle_eq_self hIoo.1.le hIoo.2]
        rw [hlead_outer k, Leader.length_eq, Leader.orbitalAngle_eq,
          directedAngle_avoidingDir (havoid _ (otherFeat_ne i₀ (π k))) hψ_ne, hccw_p]
        rfl
      have hsum_real : L.totalLength = c₀ +
          ∑ k : Fin (n - 1), (L.leader (otherFeat i₀ (π k))).length := by
        rw [RawLabeling.totalLength_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlen_i₀]
        congr 1
        refine Finset.sum_bij (fun j hj => π.symm (otherFeatInv i₀ j (Finset.mem_erase.mp hj).1))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := π.symm.injective h
          have := congrArg (otherFeat i₀) h1
          rwa [otherFeat_otherFeatInv, otherFeat_otherFeatInv] at this
        · intro k _
          refine ⟨otherFeat i₀ (π k),
            Finset.mem_erase.mpr ⟨otherFeat_ne i₀ (π k), Finset.mem_univ _⟩, ?_⟩
          simp only [otherFeatInv_otherFeat, Equiv.symm_apply_apply]
        · intro j hj
          rw [Equiv.apply_symm_apply, otherFeat_otherFeatInv]
      rw [hsum_real, WithTop.coe_add, PoInstance.totalBad_eq]
      congr 1
      rw [withTop_coe_finset_sum]
      exact Finset.sum_congr rfl fun k _ => hlen_outer k
    · -- Backward: from valid crossing-free orbital `L` fixing `L.portAngle i₀ ≡ ψ₁`, extract `π`.
      intro L hval hport₀
      have hval' := (isValidLabeling_iff inst L).mp hval
      have hcosa' := (RawLabeling.satisfiesCOSA_iff L).mp hval'.1
      have hcf_L := (RawLabeling.isCrossingFree_iff L).mp hval'.2
      have hρ_ex : ∃ ρ, ∀ j, L.ratios j = ρ := by
        rcases hanc with ⟨k, _, _, h⟩ | h
        · rw [h] at hcosa'; exact ⟨k, hcosa'.2.2⟩
        · rw [h] at hcosa'; rcases hcosa'.2.2 with ⟨ρ, _, _, hρ⟩; exact ⟨ρ, hρ⟩
      rcases hρ_ex with ⟨ρ, hρ⟩
      let s₀ := (L.order.symm i₀).val
      -- For each `k : Fin (n - 1)`, the feature sitting `k + 1` uniform slots CCW past `i₀`.
      let slotFeat : Fin (n - 1) → Fin n := fun k =>
        L.order ⟨(s₀ + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩
      have hslot_ne : ∀ k : Fin (n - 1), slotFeat k ≠ i₀ := by
        intro k h
        have h1 : (⟨(s₀ + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = L.order.symm i₀ :=
          L.order.injective (by rwa [Equiv.apply_symm_apply])
        have hv : (s₀ + (k.val + 1)) % n = s₀ := congrArg Fin.val h1
        have hlt1 : s₀ < n := (L.order.symm i₀).isLt
        have hlt2 : k.val + 1 < n := by omega
        by_cases hsum : s₀ + (k.val + 1) < n
        · rw [Nat.mod_eq_of_lt hsum] at hv; omega
        · have hsub : s₀ + (k.val + 1) = (s₀ + (k.val + 1) - n) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hslot_inj : Function.Injective slotFeat := by
        intro k₁ k₂ h
        have h1 := congrArg Fin.val (L.order.injective h)
        dsimp only at h1
        have hlt0 : s₀ < n := (L.order.symm i₀).isLt
        have hlt1 : k₁.val + 1 < n := by omega
        have hlt2 : k₂.val + 1 < n := by omega
        apply Fin.ext
        by_cases ha : s₀ + (k₁.val + 1) < n <;> by_cases hb : s₀ + (k₂.val + 1) < n
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
        · rw [Nat.mod_eq_of_lt ha,
            show s₀ + (k₂.val + 1) = (s₀ + (k₂.val + 1) - n) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt hb,
            show s₀ + (k₁.val + 1) = (s₀ + (k₁.val + 1) - n) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [show s₀ + (k₁.val + 1) = (s₀ + (k₁.val + 1) - n) + n by omega,
            show s₀ + (k₂.val + 1) = (s₀ + (k₂.val + 1) - n) + n by omega,
            Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      let πFun : Fin (n - 1) → Fin (n - 1) := fun k => otherFeatInv i₀ (slotFeat k) (hslot_ne k)
      have hπ_inj : Function.Injective πFun := fun k₁ k₂ h =>
        hslot_inj (by
          have := congrArg (otherFeat i₀) h
          rwa [otherFeat_otherFeatInv, otherFeat_otherFeatInv] at this)
      let π : Equiv.Perm (Fin (n - 1)) :=
        Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
      have hπ_feat : ∀ k : Fin (n - 1), otherFeat i₀ (π k) = slotFeat k := fun k =>
        otherFeat_otherFeatInv i₀ (slotFeat k) (hslot_ne k)
      -- Port angle of `slotFeat k` is congruent to `ψ₁ + P.portY k (mod 2π)`.
      have hport_slot : ∀ k : Fin (n - 1),
          wrapAngle (L.portAngle (slotFeat k)) = wrapAngle (ψ₁ + P.portY k) := by
        intro k
        have hp_k := L.portAngle_uniform hsz hρ ⟨(s₀ + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩
        have hp_0 := L.portAngle_uniform hsz hρ (L.order.symm i₀)
        rw [Equiv.apply_symm_apply] at hp_0
        have hdiff : L.portAngle (slotFeat k) - L.portAngle i₀ =
            ((((s₀ + (k.val + 1)) % n : ℕ) : ℝ) - (s₀ : ℝ)) * (twoPi / (n : ℝ)) := by
          change L.portAngle (L.order ⟨(s₀ + (k.val + 1)) % n, _⟩) - L.portAngle i₀ = _
          rw [hp_k, hp_0]; ring
        have hmod_wrap : wrapAngle (L.portAngle (slotFeat k) - L.portAngle i₀) =
            wrapAngle (P.portY k) := by
          rw [hdiff]
          have hlt0 : s₀ < n := (L.order.symm i₀).isLt
          have hlt1 : k.val + 1 < n := by omega
          by_cases hsum : s₀ + (k.val + 1) < n
          · rw [Nat.mod_eq_of_lt hsum, Nat.cast_add]
            congr 1
            change ((s₀ : ℝ) + ((k.val + 1 : ℕ) : ℝ) - (s₀ : ℝ)) * (twoPi / (n : ℝ)) =
              ((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ))
            ring
          · have hsub : (s₀ + (k.val + 1)) % n = s₀ + (k.val + 1) - n := by
              conv_lhs => rw [show s₀ + (k.val + 1) = (s₀ + (k.val + 1) - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub, Nat.cast_sub (by omega), Nat.cast_add]
            have hsimp : (((s₀ : ℝ) + ((k.val + 1 : ℕ) : ℝ) - (n : ℝ) - (s₀ : ℝ)) *
                (twoPi / (n : ℝ))) = P.portY k - twoPi := by
              change (((s₀ : ℝ) + ((k.val + 1 : ℕ) : ℝ) - (n : ℝ) - (s₀ : ℝ)) *
                (twoPi / (n : ℝ))) = ((k.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) - twoPi
              field_simp [hn_real.ne']; ring
            rw [hsimp, wrapAngle_sub_twoPi]
        have hwrap_eq : wrapAngle (L.portAngle (slotFeat k)) =
            wrapAngle (L.portAngle i₀ + P.portY k) := by
          rw [← wrapAngle_add_wrapAngle_right, ← hmod_wrap, wrapAngle_add_wrapAngle_right]
          ring_nf
        rw [hwrap_eq, ← wrapAngle_add_wrapAngle_left, hport₀, wrapAngle_add_wrapAngle_left]
      -- Each `L.leader (slotFeat k)` has the EXACT same trace and length as the avoiding leader
      -- to `ψ₁ + P.portY k`!
      have htrace_slot : ∀ k : Fin (n - 1),
          (L.leader (slotFeat k)).trace =
            ({ portAngle := ψ₁ + P.portY k,
               dir := avoidingDir ψ₁ (inst.features (slotFeat k)).angle (ψ₁ + P.portY k) } :
              Leader (inst.features (slotFeat k))).trace ∧
          ((L.leader (slotFeat k)).length : WithTop ℝ) = P.bad (π k) k := by
        intro k
        have hIoo := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k
        have hψ_ne : wrapAngle (ψ₁ + P.portY k) ≠ wrapAngle ψ₁ := by
          intro h
          have h0' := (ccwDist_eq_zero_iff ψ₁ (ψ₁ + P.portY k)).mpr h.symm
          rw [ccwDist_eq_wrapAngle, show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
            wrapAngle_eq_self hIoo.1.le hIoo.2] at h0'
          linarith
        have hne_p0 : wrapAngle (L.portAngle (slotFeat k)) ≠ wrapAngle (L.leader i₀).portAngle := by
          rw [RawLabeling.leader_portAngle, hport_slot k, hport₀]; exact hψ_ne
        have hφ_ne0 : wrapAngle (inst.features (slotFeat k)).angle ≠
            wrapAngle (L.leader i₀).portAngle := by
          rw [RawLabeling.leader_portAngle, hport₀]; exact havoid _ (hslot_ne k)
        have hobs := (observation_4_3 (hinn _ (hslot_ne k)) (L.leader i₀) hne_p0).2 hφ_ne0
        have hdisj := hcf_L i₀ (slotFeat k) (hslot_ne k).symm
        have hav := hobs.2.2 (L.dirs (slotFeat k)) (by rwa [← RawLabeling.leader_eq])
        -- Match `avoidingDir (L.portAngle i₀) φ (L.portAngle (slotFeat k))` with
        -- `avoidingDir ψ₁ φ (ψ₁ + P.portY k)`.
        have hccw_φ : ccwDist (L.leader i₀).portAngle (inst.features (slotFeat k)).angle =
            ccwDist ψ₁ (inst.features (slotFeat k)).angle := by
          rw [RawLabeling.leader_portAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            ← wrapAngle_sub_wrapAngle_right, hport₀, wrapAngle_sub_wrapAngle_right]
        have hccw_p : ccwDist (L.leader i₀).portAngle (L.portAngle (slotFeat k)) = P.portY k := by
          rw [RawLabeling.leader_portAngle, ccwDist_eq_wrapAngle,
            ← wrapAngle_sub_wrapAngle_left, hport_slot k, wrapAngle_sub_wrapAngle_left,
            ← wrapAngle_sub_wrapAngle_right, hport₀, wrapAngle_sub_wrapAngle_right,
            show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
            wrapAngle_eq_self hIoo.1.le hIoo.2]
        have hccw_p' : ccwDist ψ₁ (ψ₁ + P.portY k) = P.portY k := by
          rw [ccwDist_eq_wrapAngle, show ψ₁ + P.portY k - ψ₁ = P.portY k by ring,
            wrapAngle_eq_self hIoo.1.le hIoo.2]
        have hdir_eq : avoidingDir (L.leader i₀).portAngle (inst.features (slotFeat k)).angle
              (L.portAngle (slotFeat k)) =
            avoidingDir ψ₁ (inst.features (slotFeat k)).angle (ψ₁ + P.portY k) := by
          by_cases hle : ccwDist ψ₁ (inst.features (slotFeat k)).angle ≤ P.portY k
          · rw [avoidingDir_eq_ccw (by rwa [hccw_φ, hccw_p]),
              avoidingDir_eq_ccw (by rwa [hccw_p'])]
          · push Not at hle
            rw [avoidingDir_eq_cw (by rwa [hccw_φ, hccw_p]),
              avoidingDir_eq_cw (by rwa [hccw_p'])]
        have horb_eq : (L.leader (slotFeat k)).orbitalAngle =
            |P.portY k - ccwDist ψ₁ (inst.features (slotFeat k)).angle| := by
          rw [RawLabeling.leader_eq, hav.1, hobs.2.1, hccw_φ, hccw_p]
        let γ_tgt : Leader (inst.features (slotFeat k)) :=
          ⟨ψ₁ + P.portY k,
           avoidingDir ψ₁ (inst.features (slotFeat k)).angle (ψ₁ + P.portY k)⟩
        have horb_av : γ_tgt.orbitalAngle =
            |P.portY k - ccwDist ψ₁ (inst.features (slotFeat k)).angle| := by
          rw [Leader.orbitalAngle_eq]
          dsimp only [γ_tgt]
          rw [directedAngle_avoidingDir (havoid _ (hslot_ne k)) hψ_ne, hccw_p']
        constructor
        · change (L.leader (slotFeat k)).trace = γ_tgt.trace
          rw [RawLabeling.leader_eq, hav.2.2.1, Leader.trace_eq, Leader.trace_eq,
            hobs.2.1, hccw_φ, hccw_p, ← horb_av, Leader.bendPoint_eq, Leader.bendPoint_eq,
            Leader.portPoint_eq, Leader.portPoint_eq]
          dsimp only [γ_tgt]
          rw [hdir_eq,
            (polarPoint_eq_iff (inst.features (slotFeat k)).radius_pos
              (inst.features (slotFeat k)).radius_pos).mpr ⟨rfl, hport_slot k⟩,
            (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr
              ⟨rfl, hport_slot k⟩]
        · rw [Leader.length_eq, horb_eq]
          change (leaderLengthFn (inst.features (slotFeat k))
              (|P.portY k - ccwDist ψ₁ (inst.features (slotFeat k)).angle|) : WithTop ℝ) =
            (leaderLengthFn (inst.features (otherFeat i₀ (π k)))
              (|P.portY k - ccwDist ψ₁ (inst.features (otherFeat i₀ (π k))).angle|) : WithTop ℝ)
          rw [hπ_feat k]
      have hcf_po : P.IsCrossingFree π := by
        rw [PoInstance.isCrossingFree_iff]
        intro k₁ k₂ hk_ne
        have hdisj := hcf_L (slotFeat k₁) (slotFeat k₂) (hslot_inj.ne hk_ne)
        rw [(htrace_slot k₁).1, (htrace_slot k₂).1] at hdisj
        have hIoo₁ := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k₁
        have hIoo₂ := poInstanceOfOrbital_portY_mem_Ioo inst hdr i₀ ψ₁ k₂
        have hv_ne : P.portY k₁ ≠ P.portY k₂ := P.portY_strictMono.injective.ne hk_ne
        have hne_r : (inst.features (slotFeat k₁)).radius ≠ (inst.features (slotFeat k₂)).radius :=
          fun h => hk_ne (hslot_inj ((distinctRadii_iff inst).mp hdr h))
        rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq]
        rcases lt_or_gt_of_ne hne_r with hr12 | hr21
        · have hiff := (disjoint_outer_avoiding_iff hr12 hIoo₁.1 hIoo₁.2 hIoo₂.1 hIoo₂.2 hv_ne
            (havoid _ (hslot_ne k₁)) (havoid _ (hslot_ne k₂))).mp hdisj
          rw [disjoint_poLeaderTrace_iff (by change (inst.features (otherFeat i₀ (π k₁))).radius <
              (inst.features (otherFeat i₀ (π k₂))).radius; rwa [hπ_feat, hπ_feat])
              (P.featX_le _) hv_ne]
          simpa only [P, poInstanceOfOrbital, hπ_feat] using hiff
        · have hiff := (disjoint_outer_avoiding_iff hr21 hIoo₂.1 hIoo₂.2 hIoo₁.1 hIoo₁.2 hv_ne.symm
            (havoid _ (hslot_ne k₂)) (havoid _ (hslot_ne k₁))).mp hdisj.symm
          exact ((disjoint_poLeaderTrace_iff
              (by change (inst.features (otherFeat i₀ (π k₂))).radius <
                (inst.features (otherFeat i₀ (π k₁))).radius; rwa [hπ_feat, hπ_feat])
              (P.featX_le _) hv_ne.symm).mpr
            (by simpa only [P, poInstanceOfOrbital, hπ_feat] using hiff)).symm
      refine ⟨π, hcf_po, ?_⟩
      -- Total length lower bound!
      have hc₀_le : c₀ ≤ (L.leader i₀).length := by
        dsimp only [c₀]
        rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
          RawLabeling.leader_dir, leaderLengthFn_eq, leaderLengthFn_eq]
        have harc_eq : arcDist (inst.features i₀).angle ψ₁ =
            arcDist (inst.features i₀).angle (L.portAngle i₀) := by
          rw [arcDist_eq_min, arcDist_eq_min]
          congr 1
          · rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
              ← hport₀, wrapAngle_sub_wrapAngle_left]
          · rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right,
              ← hport₀, wrapAngle_sub_wrapAngle_right]
        rw [harc_eq]
        have hle := arcDist_le_directedAngle (L.dirs i₀) (inst.features i₀).angle (L.portAngle i₀)
        nlinarith [(inst.features i₀).radius_pos]
      have houter_sum : P.totalBad π =
          ((∑ j ∈ Finset.univ.erase i₀, (L.leader j).length : ℝ) : WithTop ℝ) := by
        rw [PoInstance.totalBad_eq, withTop_coe_finset_sum]
        refine Finset.sum_bij (fun k _ => slotFeat k)
          (fun k _ => Finset.mem_erase.mpr ⟨hslot_ne k, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => hslot_inj h) ?_ (fun k _ => (htrace_slot k).2.symm)
        intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        let idx := ((L.order.symm j).val + n - s₀) % n
        have hidx_pos : 0 < idx := by
          have hne_s : (L.order.symm j).val ≠ s₀ := fun h =>
            hjne (L.order.symm.injective (Fin.ext h))
          have h1 := (L.order.symm j).isLt
          have h2 : s₀ < n := (L.order.symm i₀).isLt
          by_cases hge : s₀ ≤ (L.order.symm j).val
          · have heq : (L.order.symm j).val + n - s₀ = ((L.order.symm j).val - s₀) + n := by omega
            dsimp only [idx]
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · dsimp only [idx]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
        have hidx_lt : idx < n := Nat.mod_lt _ hn_pos
        refine ⟨⟨idx - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [slotFeat]
        have hval_eq : (s₀ + (idx - 1 + 1)) % n = (L.order.symm j).val := by
          have h1 := (L.order.symm j).isLt
          have h2 : s₀ < n := (L.order.symm i₀).isLt
          rw [Nat.sub_add_cancel hidx_pos]
          by_cases hge : s₀ ≤ (L.order.symm j).val
          · have hidx_eq : idx = (L.order.symm j).val - s₀ := by
              have heq : (L.order.symm j).val + n - s₀ = ((L.order.symm j).val - s₀) + n := by omega
              dsimp only [idx]
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hidx_eq, Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt h1]
          · have hidx_eq : idx = (L.order.symm j).val + n - s₀ := by
              dsimp only [idx]
              rw [Nat.mod_eq_of_lt (by omega)]
            rw [hidx_eq, show s₀ + ((L.order.symm j).val + n - s₀) = (L.order.symm j).val + n by
              omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        have hfin : (⟨(s₀ + (idx - 1 + 1)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = L.order.symm j :=
          Fin.ext hval_eq
        rw [hfin, Equiv.apply_symm_apply]
      rw [houter_sum, ← WithTop.coe_add, WithTop.coe_le_coe, RawLabeling.totalLength_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      linarith

/-! ### Theorem 4.8: Exact `O(n⁵)` `TimeM ℕ` Algorithm for `C^free O^free S_≡ A_≡` -/

/-- Explicit list of `n²` candidate innermost port angles from Lemma 4.6
(`candidateInnermostPorts`). -/
noncomputable def candidateInnermostPortList {n : ℕ} (inst : OrbitalInstance n) : List ℝ :=
  (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun m =>
      wrapAngle ((inst.features j).angle + (m.val : ℝ) * (twoPi / (n : ℝ)))

private lemma length_candidateInnermostPortList {n : ℕ} (inst : OrbitalInstance n) :
    (candidateInnermostPortList inst).length = n * n := by
  unfold candidateInnermostPortList
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]

private lemma mem_candidateInnermostPortList_iff {n : ℕ} (inst : OrbitalInstance n) (ψ : ℝ) :
    ψ ∈ candidateInnermostPortList inst ↔ ψ ∈ candidateInnermostPorts inst := by
  rw [mem_candidateInnermostPorts_iff]
  unfold candidateInnermostPortList
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]

private noncomputable def pickBetterCand {m : ℕ} (best : Option (ℝ × PoTree m × ℝ))
    (ψ : ℝ) (t : PoTree m) (tot : ℝ) : Option (ℝ × PoTree m × ℝ) := by
  classical
  exact match best with
    | none => some (ψ, t, tot)
    | some (ψb, tb, cb) => if tot < cb then some (ψ, t, tot) else some (ψb, tb, cb)

private noncomputable def scanCandidatePortStep {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) (ψ₁ : ℝ)
    (best : Option (ℝ × PoTree (n - 1) × ℝ)) : TimeM ℕ (Option (ℝ × PoTree (n - 1) × ℝ)) := by
  classical
  exact
    if ∀ j : Fin n, j ≠ i₀ → wrapAngle (inst.features j).angle ≠ wrapAngle ψ₁ then do
      let poRes ← solvePoBoundaryLabeling (poInstanceOfOrbital inst hdr i₀ ψ₁)
      let c₀ := leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle ψ₁)
      match poRes with
      | none => pure best
      | some (t, cOuter) => pure (pickBetterCand best ψ₁ t (c₀ + cOuter))
    else
      pure best

private noncomputable def scanCandidatePorts {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) :
    List ℝ → Option (ℝ × PoTree (n - 1) × ℝ) → TimeM ℕ (Option (ℝ × PoTree (n - 1) × ℝ))
  | [], best => pure best
  | ψ₁ :: rest, best => do
    TimeM.tick (n + 1)
    let nextBest ← scanCandidatePortStep inst hdr i₀ ψ₁ best
    scanCandidatePorts inst hdr i₀ rest nextBest

private lemma scanCandidatePortStep_time_le {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) (ψ₁ : ℝ)
    (best : Option (ℝ × PoTree (n - 1) × ℝ)) :
    (scanCandidatePortStep inst hdr i₀ ψ₁ best).time ≤ 4 * n ^ 3 + 6 * n ^ 2 := by
  classical
  unfold scanCandidatePortStep
  split_ifs with h
  · simp only [TimeM.time_bind]
    have hpo := solvePoBoundaryLabeling_time_le (poInstanceOfOrbital inst hdr i₀ ψ₁)
    have hsub : n - 1 ≤ n := Nat.sub_le n 1
    have h3 : (n - 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hsub 3
    have h2 : (n - 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsub 2
    cases (solvePoBoundaryLabeling (poInstanceOfOrbital inst hdr i₀ ψ₁)).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some p => simp only [TimeM.time_pure]; omega
  · simp only [TimeM.time_pure]; omega

private lemma scanCandidatePorts_time_le {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n)
    (cands : List ℝ) (best : Option (ℝ × PoTree (n - 1) × ℝ)) :
    (scanCandidatePorts inst hdr i₀ cands best).time ≤
      cands.length * (4 * n ^ 3 + 6 * n ^ 2 + n + 1) := by
  induction cands generalizing best with
  | nil => simp [scanCandidatePorts, TimeM.time_pure]
  | cons ψ₁ rest ih =>
    unfold scanCandidatePorts
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hstep := scanCandidatePortStep_time_le inst hdr i₀ ψ₁ best
    have hrec := ih (scanCandidatePortStep inst hdr i₀ ψ₁ best).ret
    nlinarith

/-- **Theorem 4.8 `O(n⁵)` Exact Algorithm (`paper.md:176–190`)** in `Cslib.Algorithms.Lean.TimeM ℕ`:
for any `C^free O^free S_≡ A_≡` instance (`n ≥ 1`) with distinct feature radii and innermost feature
`i₀`, enumerates all `n²` candidate innermost ports from Lemma 4.6 and runs the `O(n³)` Benkert
et al. `po`-Boundary Labeling DP (`solvePoBoundaryLabeling`) on each feasible candidate. -/
noncomputable def solveFreeOrderUniform {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) : TimeM ℕ (Option (ℝ × PoTree (n - 1) × ℝ)) := do
  TimeM.tick (n * n)
  scanCandidatePorts inst hdr i₀ (candidateInnermostPortList inst) none

/-- **Theorem 4.8 running-time bound (`paper.md:176`)**:
`solveFreeOrderUniform` terminates in `O(n⁵)` elementary operations (`≤ 13 * n⁵`). -/
theorem theorem_4_8_time_le {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hdr : DistinctRadii inst) (i₀ : Fin n) :
    (solveFreeOrderUniform inst hdr i₀).time ≤ 13 * n ^ 5 := by
  unfold solveFreeOrderUniform
  simp only [TimeM.time_bind, TimeM.time_tick]
  have hsc := scanCandidatePorts_time_le inst hdr i₀ (candidateInnermostPortList inst) none
  rw [length_candidateInnermostPortList] at hsc
  have hn1 : 1 ≤ n := NeZero.pos n
  have h2 : n ^ 2 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by omega)
  have h3 : n ^ 3 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by omega)
  have h4 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by omega)
  have hexp : n * n * (4 * n ^ 3 + 6 * n ^ 2 + n + 1) =
      4 * n ^ 5 + 6 * n ^ 4 + n ^ 3 + n ^ 2 := by ring
  rw [hexp] at hsc
  nlinarith

/-- Helper: invariant of `scanCandidatePorts`. -/
private lemma scanCandidatePorts_spec {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (hcand : inst.candMode = .free) (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    (hanc : (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1) ∨
      inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀)
    (cands : List ℝ) (best : Option (ℝ × PoTree (n - 1) × ℝ))
    (hbest_sound : ∀ ψ t c, best = some (ψ, t, c) →
      ∃ L : RawLabeling inst, IsValidLabeling inst L ∧
        wrapAngle (L.portAngle i₀) = wrapAngle ψ ∧ L.totalLength = c) :
    let res := (scanCandidatePorts inst hdr i₀ cands best).ret
    (∀ ψ t c, res = some (ψ, t, c) →
      ∃ L : RawLabeling inst, IsValidLabeling inst L ∧
        wrapAngle (L.portAngle i₀) = wrapAngle ψ ∧ L.totalLength = c) ∧
    (∀ ψ t c, res = some (ψ, t, c) →
      (∀ ψb tb cb, best = some (ψb, tb, cb) → c ≤ cb)) ∧
    (∀ ψ₁ ∈ cands, ∀ L : RawLabeling inst, IsValidLabeling inst L →
      wrapAngle (L.portAngle i₀) = wrapAngle ψ₁ →
      ∃ ψ t c, res = some (ψ, t, c) ∧ c ≤ L.totalLength) := by
  classical
  induction cands generalizing best with
  | nil =>
    simp only [scanCandidatePorts, TimeM.ret_pure, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨hbest_sound, fun ψ t c h ψb tb cb h2 => by rw [h] at h2; cases h2; exact le_rfl⟩
  | cons ψ₁ rest ih =>
    unfold scanCandidatePorts
    simp only [TimeM.ret_bind]
    have h47 := lemma_4_7 hcand hord hsz hanc hdr hinn ψ₁
    set P := poInstanceOfOrbital inst hdr i₀ ψ₁
    set c₀ := leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle ψ₁)
    set nextBest : Option (ℝ × PoTree (n - 1) × ℝ) :=
      (scanCandidatePortStep inst hdr i₀ ψ₁ best).ret
    have hnb_props :
        (∀ ψ t c, nextBest = some (ψ, t, c) →
          ∃ L : RawLabeling inst, IsValidLabeling inst L ∧
            wrapAngle (L.portAngle i₀) = wrapAngle ψ ∧ L.totalLength = c) ∧
        (∀ ψb tb cb, best = some (ψb, tb, cb) →
          ∃ ψ' t' c', nextBest = some (ψ', t', c') ∧ c' ≤ cb) ∧
        (∀ L : RawLabeling inst, IsValidLabeling inst L →
          wrapAngle (L.portAngle i₀) = wrapAngle ψ₁ →
          ∃ ψ' t' c', nextBest = some (ψ', t', c') ∧ c' ≤ L.totalLength) := by
      by_cases hav : ∀ j : Fin n, j ≠ i₀ → wrapAngle (inst.features j).angle ≠ wrapAngle ψ₁
      · have hnb_eq : nextBest =
            match (solvePoBoundaryLabeling P).ret with
            | none => best
            | some (t, cOuter) => pickBetterCand best ψ₁ t (c₀ + cOuter) := by
          dsimp only [nextBest, P, c₀]
          unfold scanCandidatePortStep
          split_ifs
          simp only [TimeM.ret_bind]
          cases (solvePoBoundaryLabeling (poInstanceOfOrbital inst hdr i₀ ψ₁)).ret <;>
            simp [TimeM.ret_pure]
        have hpo_cor := solvePoBoundaryLabeling_correct P
        cases hpo : (solvePoBoundaryLabeling P).ret with
        | none =>
          rw [hpo] at hnb_eq
          refine ⟨fun ψ t c h => hbest_sound ψ t c (hnb_eq.symm.trans h),
            fun ψb tb cb h => ⟨ψb, tb, cb, hnb_eq.trans h, le_rfl⟩, fun L hval hport => ?_⟩
          exfalso
          obtain ⟨π, hcf_po, hle⟩ := (h47.2 hav).2 L hval hport
          have htop := hpo_cor.1.mp hpo π hcf_po
          rw [htop, WithTop.add_top] at hle
          exact not_le_of_gt (WithTop.coe_lt_top L.totalLength) hle
        | some pair =>
          rcases pair with ⟨t₁, cOuter⟩
          rw [hpo] at hnb_eq
          obtain ⟨⟨π₁, hcf₁, hbad₁, _⟩, hpo_min⟩ := hpo_cor.2 t₁ cOuter hpo
          obtain ⟨L₁, hval₁, hport₁, hlen₁⟩ := (h47.2 hav).1 π₁ hcf₁
          have hlen₁_real : L₁.totalLength = c₀ + cOuter := by
            rw [hbad₁, ← WithTop.coe_add, WithTop.coe_eq_coe] at hlen₁; exact hlen₁
          have hL_bound : ∀ L : RawLabeling inst, IsValidLabeling inst L →
              wrapAngle (L.portAngle i₀) = wrapAngle ψ₁ → c₀ + cOuter ≤ L.totalLength := by
            intro L hval hport
            obtain ⟨π, hcf_po, hle⟩ := (h47.2 hav).2 L hval hport
            have hmin := hpo_min π hcf_po
            have hle' : ((c₀ + cOuter : ℝ) : WithTop ℝ) ≤ (L.totalLength : WithTop ℝ) := by
              rw [WithTop.coe_add]; exact (add_le_add_right hmin (c₀ : WithTop ℝ)).trans hle
            exact WithTop.coe_le_coe.mp hle'
          cases best with
          | none =>
            have hnb_eq' : nextBest = some (ψ₁, t₁, c₀ + cOuter) := by
              simpa only [pickBetterCand] using hnb_eq
            refine ⟨fun ψ t c h => ?_, (fun _ _ _ h => by cases h),
              fun L hval hport => ⟨ψ₁, t₁, c₀ + cOuter, hnb_eq', hL_bound L hval hport⟩⟩
            rw [hnb_eq'] at h; cases h; exact ⟨L₁, hval₁, hport₁, hlen₁_real⟩
          | some triple =>
            rcases triple with ⟨ψb, tb, cb⟩
            by_cases hlt : c₀ + cOuter < cb
            · have hnb_eq' : nextBest = some (ψ₁, t₁, c₀ + cOuter) := by
                simpa only [pickBetterCand, hlt, ↓reduceIte] using hnb_eq
              refine ⟨fun ψ t c h => ?_, fun _ _ _ h => ?_,
                fun L hval hport => ⟨ψ₁, t₁, c₀ + cOuter, hnb_eq', hL_bound L hval hport⟩⟩
              · rw [hnb_eq'] at h; cases h; exact ⟨L₁, hval₁, hport₁, hlen₁_real⟩
              · cases h; exact ⟨ψ₁, t₁, c₀ + cOuter, hnb_eq', hlt.le⟩
            · have hnb_eq' : nextBest = some (ψb, tb, cb) := by
                simpa only [pickBetterCand, hlt, ↓reduceIte] using hnb_eq
              refine ⟨fun ψ t c h => ?_, fun _ _ _ h => ?_,
                fun L hval hport =>
                  ⟨ψb, tb, cb, hnb_eq', (not_lt.mp hlt).trans (hL_bound L hval hport)⟩⟩
              · rw [hnb_eq'] at h; cases h; exact hbest_sound ψb tb cb rfl
              · cases h; exact ⟨ψb, tb, cb, hnb_eq', le_rfl⟩
      · have hnb_eq : nextBest = best := by
          dsimp only [nextBest]
          unfold scanCandidatePortStep
          simp [hav, TimeM.ret_pure]
        refine ⟨fun ψ t c h => hbest_sound ψ t c (hnb_eq.symm.trans h),
          fun ψb tb cb h => ⟨ψb, tb, cb, hnb_eq.trans h, le_rfl⟩, fun L hval hport => ?_⟩
        exfalso
        push Not at hav
        exact h47.1 hav ⟨L, hval, hport⟩
    have hrec := ih nextBest hnb_props.1
    have hne_pres : ∀ (cs : List ℝ) (bst : Option (ℝ × PoTree (n - 1) × ℝ)),
        bst ≠ none → (scanCandidatePorts inst hdr i₀ cs bst).ret ≠ none := by
      intro cs
      induction cs with
      | nil => intro bst h; simpa [scanCandidatePorts, TimeM.ret_pure] using h
      | cons ψ cs ih' =>
        intro bst hbst
        unfold scanCandidatePorts; simp only [TimeM.ret_bind]
        apply ih'
        unfold scanCandidatePortStep
        split_ifs with h
        · simp only [TimeM.ret_bind]
          cases (solvePoBoundaryLabeling (poInstanceOfOrbital inst hdr i₀ ψ)).ret with
          | none => simpa [TimeM.ret_pure] using hbst
          | some p =>
            simp only [TimeM.ret_pure, pickBetterCand]
            cases bst with
            | none => simp
            | some b =>
              rcases b with ⟨ψb, tb, cb⟩
              dsimp only
              split_ifs <;> simp
        · simpa [TimeM.ret_pure] using hbst
    refine ⟨hrec.1, fun ψ t c hres ψb tb cb hbest => ?_, fun ψ' hψ' L hval hport => ?_⟩
    · obtain ⟨ψ', t', c', hnb_eq, hc'_le⟩ := hnb_props.2.1 ψb tb cb hbest
      exact (hrec.2.1 ψ t c hres ψ' t' c' hnb_eq).trans hc'_le
    · rcases List.mem_cons.mp hψ' with rfl | htail
      · obtain ⟨ψ', t', c', hnb_eq, hc'_le⟩ := hnb_props.2.2 L hval hport
        have hres_ne : (scanCandidatePorts inst hdr i₀ rest nextBest).ret ≠ none :=
          hne_pres rest nextBest (by rw [hnb_eq]; simp)
        rcases Option.ne_none_iff_exists'.mp hres_ne with ⟨⟨ψr, tr, cr⟩, hres_eq⟩
        exact ⟨ψr, tr, cr, hres_eq, (hrec.2.1 ψr tr cr hres_eq ψ' t' c' hnb_eq).trans hc'_le⟩
      · exact hrec.2.2 ψ' htail L hval hport

/-- **Theorem 4.8 (`paper.md:176`)**:
Every instance `inst` of `C^free O^free S_≡ A_≡` (`n ≥ 1`, covering both `A_≡^locked` and
`A_≡^free`) with pairwise distinct feature radii and innermost feature `i₀` is solved exactly in
`O(n⁵)` time (`≤ 13 * n⁵` operations) by `solveFreeOrderUniform`: the returned triple `(ψ₁, t, c)`
yields an optimal crossing-free orbital labeling `Lstar` of `inst` attaining minimum total leader
length `c`. -/
theorem theorem_4_8 {n : ℕ} [NeZero n] {inst : OrbitalInstance n}
    (hcand : inst.candMode = .free)
    (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    (hanc : (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1) ∨
      inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀) :
    (solveFreeOrderUniform inst hdr i₀).time ≤ 13 * n ^ 5 ∧
    ∃ ψ₁ t c, (solveFreeOrderUniform inst hdr i₀).ret = some (ψ₁, t, c) ∧
      ∃ Lstar : RawLabeling inst, IsOptimalLabeling inst Lstar ∧
        wrapAngle (Lstar.portAngle i₀) = wrapAngle ψ₁ ∧ Lstar.totalLength = c := by
  refine ⟨theorem_4_8_time_le inst hdr i₀, ?_⟩
  obtain ⟨L_opt, hL_opt, hmem_cand⟩ := lemma_4_6 hcand hord hsz hanc hdr i₀
  have hmem_list : wrapAngle (L_opt.portAngle i₀) ∈ candidateInnermostPortList inst :=
    (mem_candidateInnermostPortList_iff inst _).mpr hmem_cand
  have hsc := scanCandidatePorts_spec inst hcand hord hsz hanc hdr hinn
    (candidateInnermostPortList inst) none (fun _ _ _ h => by cases h)
  have hval_opt : IsValidLabeling inst L_opt := ((isOptimalLabeling_iff inst L_opt).mp hL_opt).1
  obtain ⟨ψ₁, t, c, hres_eq, hc_le⟩ :=
    hsc.2.2 (wrapAngle (L_opt.portAngle i₀)) hmem_list L_opt hval_opt (wrapAngle_wrapAngle _).symm
  obtain ⟨Lstar, hval_star, hport_star, hlen_star⟩ := hsc.1 ψ₁ t c hres_eq
  refine ⟨ψ₁, t, c, by simpa only [solveFreeOrderUniform, TimeM.ret_bind] using hres_eq,
    Lstar, (isOptimalLabeling_iff inst Lstar).mpr ⟨hval_star, fun L' hval' => ?_⟩,
    hport_star, hlen_star⟩
  have hopt_le := ((isOptimalLabeling_iff inst L_opt).mp hL_opt).2 L' hval'
  linarith

end Papers.arxiv_2403_19052
